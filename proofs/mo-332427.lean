import OMAStatements.S_mo_332427

/-
Crux. Internal pairing for infinite cardinals of a limit level.

∀ (lam ρ : Ordinal.{u}), Order.IsSuccLimit lam → ρ < lam →
  Ordinal.omega0 ≤ ρ → IsCardinalAt lam ρ →
  ∃ P ∈ constructibleLevel lam,
    ∀ a ∈ ρ.toZFSet, ∀ b ∈ ρ.toZFSet, ∃ i ∈ ρ.toZFSet,
      ∀ x y : ZFSet.{u}, ZFSet.pair i (ZFSet.pair x y) ∈ P ↔ x = a ∧ y = b.

Order the pairs lexicographically by their maximum and then by both
coordinates. The invariant for each enumeration prefix describes every
entry by its exact set of predecessors. Restricting to a smaller square
preserves the invariant up to each entry of that square. By induction on
ρ the smaller squares have small indices in L_lam. If a prefix reached
index ρ, its restriction would give a forbidden surjection onto ρ.
-/

namespace OMA.Mo332427

open FirstOrder S_mo_332427
universe u

private def memF {A : Type} (a b : A) : membershipLanguage.Formula A :=
  Language.Relations.formula MembershipSymbol.mem (Fin.cons (.var a) (Fin.cons (.var b) Fin.elim0))

private theorem realize_memF {A : Type} {s : ZFSet.{u}} (v : A → s) (a b : A) :
    (memF a b).Realize v ↔ (v a).val ∈ (v b).val := by
  rfl

private def eqF {A : Type} (a b : A) : membershipLanguage.Formula A :=
  Language.Term.equal (.var a) (.var b)

private theorem realize_eqF {A : Type} {s : ZFSet.{u}} (v : A → s) (a b : A) :
    (eqF a b).Realize v ↔ v a = v b := by
  rw [eqF, Language.Formula.realize_equal]
  rfl

private def allF {A : Type} (φ : membershipLanguage.Formula (Option A)) :
    membershipLanguage.Formula A :=
  (Language.BoundedFormula.relabel (fun i : Option A => match i with
    | none => Sum.inr (0 : Fin 1)
    | some i => Sum.inl i) φ).all

private theorem realize_allF {A : Type} {s : ZFSet.{u}} (v : A → s)
    (φ : membershipLanguage.Formula (Option A)) :
    (allF φ).Realize v ↔ ∀ x : s, φ.Realize (fun i => i.elim x v) := by
  rw [allF, Language.Formula.Realize, Language.BoundedFormula.realize_all]
  apply forall_congr'
  intro x
  rw [Language.BoundedFormula.realize_relabel]
  have hv : (Sum.elim v (Fin.snoc (default : Fin 0 → s) x ∘ Fin.castAdd 0) ∘
      (fun i : Option A => match i with
        | none => Sum.inr (0 : Fin 1)
        | some j => Sum.inl j)) = fun i => i.elim x v := by
    funext i
    cases i <;> rfl
  rw [hv]
  exact Language.Formula.boundedFormula_realize_eq_realize _ _ _

private def exF {A : Type} (φ : membershipLanguage.Formula (Option A)) :
    membershipLanguage.Formula A :=
  (allF φ.not).not

private theorem realize_exF {A : Type} {s : ZFSet.{u}} (v : A → s)
    (φ : membershipLanguage.Formula (Option A)) :
    (exF φ).Realize v ↔ ∃ x : s, φ.Realize (fun i => i.elim x v) := by
  simp [exF, realize_allF, Language.Formula.realize_not]

private theorem definable_of {s t : ZFSet.{u}} (hst : t ⊆ s) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin (n + 1))) (p : Fin n → s)
    (h : ∀ x : s, x.val ∈ t ↔ φ.Realize (Fin.cons x p)) :
    t ∈ definableSubsets s :=
  ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 hst, n, φ, p, h⟩

private theorem def_subset {s t : ZFSet.{u}} (ht : t ∈ definableSubsets s) : t ⊆ s :=
  ZFSet.mem_powerset.1 (ZFSet.mem_sep.1 ht).1

private theorem subset_def {s : ZFSet.{u}} (hs : s.IsTransitive) : s ⊆ definableSubsets s := by
  intro t ht
  refine definable_of (hs t ht) (n := 1) (memF 0 1) (fun _ => ⟨t, ht⟩) ?_
  intro x
  rw [realize_memF]
  rfl

private theorem level_zero : constructibleLevel (0 : Ordinal.{u}) = ∅ := by
  rw [constructibleLevel, Ordinal.limitRecOn_zero]

private theorem level_succ (α : Ordinal.{u}) :
    constructibleLevel (Order.succ α) = definableSubsets (constructibleLevel α) := by
  rw [Order.succ_eq_add_one, constructibleLevel, Ordinal.limitRecOn_add_one]
  rfl

private theorem level_limit {α : Ordinal.{u}} (h : Order.IsSuccLimit α) :
    constructibleLevel α =
      ZFSet.iUnion (fun β : Set.Iio α => constructibleLevel (β : Ordinal)) := by
  rw [constructibleLevel, Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

private theorem level_transitive (α : Ordinal.{u}) : (constructibleLevel α).IsTransitive := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa only [level_zero] using ZFSet.isTransitive_empty
  | add_one α ih =>
    rw [← Order.succ_eq_add_one, level_succ]
    intro t ht x hx
    exact subset_def ih (def_subset ht hx)
  | limit α h ih =>
    rw [level_limit h]
    exact ZFSet.IsTransitive.iUnion (fun β => ih β.val β.property)

private theorem level_mono : Monotone constructibleLevel.{u} := by
  intro α β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro h
    obtain rfl : α = 0 := le_antisymm h zero_le
    exact fun _ hx => hx
  | add_one β ih =>
    intro h
    rcases h.lt_or_eq with h | rfl
    · rw [← Order.succ_eq_add_one] at h ⊢
      rw [level_succ]
      exact fun _ hx => subset_def (level_transitive β) (ih (Order.lt_succ_iff.1 h) hx)
    · exact fun _ hx => hx
  | limit β h _ =>
    intro hα
    rcases hα.lt_or_eq with hα | rfl
    · rw [level_limit h]
      exact fun _ hx => ZFSet.mem_iUnion.2 ⟨⟨α, hα⟩, hx⟩
    · exact fun _ hx => hx

private theorem level_self_mem (α : Ordinal.{u}) :
    constructibleLevel α ∈ constructibleLevel (Order.succ α) := by
  rw [level_succ]
  refine definable_of (fun _ h => h) (n := 0) (eqF 0 0) Fin.elim0 ?_
  intro x
  rw [realize_eqF]
  exact iff_of_true x.property rfl

private def transF {A : Type} (a : A) : membershipLanguage.Formula A :=
  allF (allF ((memF none (some none) ⊓ memF (some none) (some (some a))).imp
    (memF none (some (some a)))))

private theorem realize_transF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (a : A) : (transF a).Realize v ↔ (v a).val.IsTransitive := by
  simp only [transF, realize_allF, Language.Formula.realize_imp, Language.Formula.realize_inf,
    realize_memF, Option.elim]
  constructor
  · intro h y hy z hz
    exact h ⟨y, hs.mem_trans hy (v a).property⟩
      ⟨z, hs.mem_trans hz (hs.mem_trans hy (v a).property)⟩ ⟨hz, hy⟩
  · intro h y z hz
    exact h y.val hz.2 hz.1

private def ordinalF : membershipLanguage.Formula (Fin 1) :=
  transF 0 ⊓ allF ((memF none (some 0)).imp (transF none))

private theorem realize_ordinalF {s : ZFSet.{u}} (hs : s.IsTransitive) (v : Fin 1 → s) :
    ordinalF.Realize v ↔ (v 0).val.IsOrdinal := by
  simp only [ordinalF, Language.Formula.realize_inf, realize_transF hs, realize_allF,
    Language.Formula.realize_imp, realize_memF, Option.elim,
    ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · rintro ⟨h, hall⟩
    exact ⟨h, fun y hy => hall ⟨y, hs.mem_trans hy (v 0).property⟩ hy⟩
  · rintro ⟨h, hall⟩
    exact ⟨h, fun y hy => hall y.val hy⟩

private theorem rank_lt_of_mem_level {α : Ordinal.{u}} {x : ZFSet.{u}}
    (hx : x ∈ constructibleLevel α) : x.rank < α := by
  induction α using Ordinal.limitRecOn generalizing x with
  | zero => exact (ZFSet.notMem_empty x (level_zero ▸ hx)).elim
  | add_one α ih =>
    rw [← Order.succ_eq_add_one, level_succ] at hx
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff]
    exact ZFSet.rank_le_iff.2 fun y hy => by
      have hy' := def_subset hx hy
      exact ih hy'
  | limit α h ih =>
    rw [level_limit h, ZFSet.mem_iUnion] at hx
    obtain ⟨β, hβ⟩ := hx
    exact (ih β.val β.property hβ).trans β.property

private theorem ordinal_mem_level {α β : Ordinal.{u}} :
    β.toZFSet ∈ constructibleLevel α ↔ β < α := by
  refine ⟨fun h => by simpa using rank_lt_of_mem_level h, ?_⟩
  induction α using Ordinal.limitRecOn generalizing β with
  | zero => exact fun h => (not_lt_of_ge zero_le h).elim
  | add_one α ih =>
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff]
    intro h
    rcases h.lt_or_eq with h | rfl
    · exact level_mono (Order.le_succ α) (ih h)
    · rw [level_succ]
      refine definable_of (fun x hx => ?_) (n := 0) ordinalF Fin.elim0 ?_
      · obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
        exact ih hξ
      · intro x
        rw [realize_ordinalF (level_transitive β), Fin.cons_zero]
        constructor
        · exact (ZFSet.isOrdinal_toZFSet β).mem
        · intro ho
          refine Ordinal.mem_toZFSet_iff.2 ⟨x.val.rank, rank_lt_of_mem_level x.property, ?_⟩
          exact ho.toZFSet_rank_eq
  | limit α h ih =>
    intro hβ
    rw [level_limit h, ZFSet.mem_iUnion]
    exact ⟨⟨Order.succ β, h.succ_lt hβ⟩, ih _ (h.succ_lt hβ) (Order.lt_succ β)⟩

private def includeLevel {α β : Ordinal.{u}} (h : α ≤ β)
    (x : constructibleLevel α) : constructibleLevel β :=
  ⟨x.val, level_mono h x.property⟩

private theorem local_tuple {μ : Ordinal.{u}} (hμ : Order.IsSuccLimit μ) {n : ℕ}
    (v : Fin n → constructibleLevel μ) :
    ∃ α < μ, ∀ i, (v i).val ∈ constructibleLevel α := by
  classical
  have hv (i : Fin n) : ∃ α < μ, (v i).val ∈ constructibleLevel α := by
    let x : ZFSet := (v i).val
    have hi : x ∈ constructibleLevel μ := (v i).property
    rw [level_limit hμ, ZFSet.mem_iUnion] at hi
    obtain ⟨α, hα⟩ := hi
    exact ⟨α.val, α.property, hα⟩
  choose f hlt hmem using hv
  refine ⟨Finset.univ.sup f, (Finset.sup_lt_iff hμ.bot_lt).2 (fun i _ => hlt i), ?_⟩
  intro i
  exact level_mono (Finset.le_sup (Finset.mem_univ i)) (hmem i)

private theorem definable_of_finite {P : Type} [Finite P] {s t : ZFSet.{u}}
    (hst : t ⊆ s) (φ : membershipLanguage.Formula (Option P)) (p : P → s)
    (h : ∀ x : s, x.val ∈ t ↔ φ.Realize (fun i => i.elim x p)) :
    t ∈ definableSubsets s := by
  classical
  let := Fintype.ofFinite P
  let e := Fintype.equivFin P
  refine definable_of hst (φ.relabel (fun i => i.elim 0 fun j => (e j).succ))
    (p ∘ e.symm) ?_
  intro x
  rw [Language.Formula.realize_relabel, h x]
  have he : (Fin.cons x (p ∘ e.symm) ∘ fun i : Option P =>
      i.elim 0 fun j => (e j).succ) = fun i => i.elim x p := by
    funext i
    cases i <;> simp [Function.comp_def]
  rw [he]

private theorem ext_in {s a b : ZFSet.{u}} (ha : a ⊆ s) (hb : b ⊆ s)
    (h : ∀ x : s, x.val ∈ a ↔ x.val ∈ b) : a = b := by
  ext x
  exact ⟨fun hx => (h ⟨x, ha hx⟩).1 hx, fun hx => (h ⟨x, hb hx⟩).2 hx⟩

private theorem unordered_mem_succ {α : Ordinal.{u}} {a b : ZFSet.{u}}
    (ha : a ∈ constructibleLevel α) (hb : b ∈ constructibleLevel α) :
    ({a, b} : ZFSet) ∈ constructibleLevel (Order.succ α) := by
  rw [level_succ]
  refine definable_of (fun x hx => ?_) (n := 2) (eqF 0 1 ⊔ eqF 0 2)
    (Fin.cons ⟨a, ha⟩ (Fin.cons ⟨b, hb⟩ Fin.elim0)) ?_
  · rcases ZFSet.mem_pair.1 hx with rfl | rfl
    · exact ha
    · exact hb
  · intro x
    simp only [Language.Formula.realize_sup, realize_eqF, ZFSet.mem_pair, Subtype.ext_iff]
    rfl

private theorem pair_mem_succ_succ {α : Ordinal.{u}} {a b : ZFSet.{u}}
    (ha : a ∈ constructibleLevel α) (hb : b ∈ constructibleLevel α) :
    ZFSet.pair a b ∈ constructibleLevel (Order.succ (Order.succ α)) := by
  exact unordered_mem_succ (by simpa only [ZFSet.pair_eq_singleton] using unordered_mem_succ ha ha) (unordered_mem_succ ha hb)

private def unorderedF {A : Type} (c a b : A) : membershipLanguage.Formula A :=
  allF ((memF none (some c)).iff (eqF none (some a) ⊔ eqF none (some b)))

private theorem realize_unorderedF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (c a b : A) :
    (unorderedF c a b).Realize v ↔ (v c).val = {(v a).val, (v b).val} := by
  simp only [unorderedF, realize_allF, Language.Formula.realize_iff,
    Language.Formula.realize_sup, realize_memF, realize_eqF, Option.elim, Subtype.ext_iff,
    ← ZFSet.mem_pair]
  exact ⟨fun h => ext_in (hs _ (v c).property) (fun z hz => by
    rcases ZFSet.mem_pair.1 hz with rfl | rfl
    · exact (v a).property
    · exact (v b).property) h, fun h x => by rw [h]⟩

private def pairF {A : Type} (c a b : A) : membershipLanguage.Formula A :=
  exF (exF (unorderedF (some none) (some (some a)) (some (some a)) ⊓
    unorderedF none (some (some a)) (some (some b)) ⊓
    unorderedF (some (some c)) (some none) none))

private theorem realize_pairF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (c a b : A) :
    (pairF c a b).Realize v ↔ (v c).val = ZFSet.pair (v a).val (v b).val := by
  simp only [pairF, realize_exF, Language.Formula.realize_inf,
    realize_unorderedF hs, Option.elim, ZFSet.pair, ZFSet.pair_eq_singleton]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, hc⟩
    rw [hc, hx, hy]
  · intro h
    have h₁ : ({(v a).val} : ZFSet) ∈ s := hs.mem_trans
      (by rw [h]; exact ZFSet.mem_pair.2 (Or.inl rfl)) (v c).property
    have h₂ : ({(v a).val, (v b).val} : ZFSet) ∈ s := hs.mem_trans
      (by rw [h]; exact ZFSet.mem_pair.2 (Or.inr rfl)) (v c).property
    exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨rfl, rfl⟩, h⟩

private def succF {A : Type} (c a : A) : membershipLanguage.Formula A :=
  allF ((memF none (some c)).iff (eqF none (some a) ⊔ memF none (some a)))

private theorem realize_succF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (c a : A) :
    (succF c a).Realize v ↔ (v c).val = insert (v a).val (v a).val := by
  simp only [succF, realize_allF, Language.Formula.realize_iff, Language.Formula.realize_sup,
    realize_memF, realize_eqF, Option.elim, Subtype.ext_iff, ← ZFSet.mem_insert_iff]
  exact ⟨fun h => ext_in (hs _ (v c).property) (fun z hz => by
    rcases ZFSet.mem_insert_iff.1 hz with rfl | hz
    · exact (v a).property
    · exact hs.mem_trans hz (v a).property) h, fun h x => by rw [h]⟩

private theorem card_le_of_graph {ξ α : Ordinal.{u}} {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc ξ.toZFSet α.toZFSet f)
    (hs : ∀ y ∈ α.toZFSet, ∃ x ∈ ξ.toZFSet, ZFSet.pair x y ∈ f) :
    α.card ≤ ξ.card := by
  classical
  choose g hg _ using fun x : ξ.toZFSet => hf.2 x.val x.property
  let G (x : ξ.toZFSet) : α.toZFSet :=
    ⟨g x, (ZFSet.pair_mem_prod.1 (hf.1 (hg x))).2⟩
  have hG : Function.Surjective G := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hs y.val y.property
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change g ⟨x, hx⟩ = y.val
    exact (ExistsUnique.unique (hf.2 x hx) (hg ⟨x, hx⟩) hxy)
  have hcard := Cardinal.mk_le_of_surjective hG
  simpa only [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, Cardinal.lift_le] using hcard

private theorem finite_cardinal (lam : Ordinal.{u}) (n : ℕ) : IsCardinalAt lam n := by
  rintro ξ hξ ⟨f, _, hf, hs⟩
  exact hξ.not_ge (Ordinal.nat_le_card.1
    ((Ordinal.nat_le_card.2 (le_refl (n : Ordinal))).trans (card_le_of_graph hf hs)))

private theorem omega_lt_of_succ_cardinal {lam μ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ μ)
    (hcard : IsSuccessorCardinalAt lam μ) : Ordinal.omega0 < μ := by
  rcases hω.lt_or_eq with h | rfl
  · exact h
  obtain ⟨κ, hκ, _, hmax⟩ := hcard.2
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hκ
  exact (hmax ((n + 1 : ℕ) : Ordinal) (by
    exact_mod_cast Nat.lt_succ_self n)
    (Ordinal.natCast_lt_omega0 _) (finite_cardinal lam _)).elim

private theorem ordinal_succ_repr (α : Ordinal.{u}) :
    (Order.succ α).toZFSet = insert α.toZFSet α.toZFSet := by
  rw [Order.succ_eq_add_one, Ordinal.toZFSet_add_one]

private def shiftRel (δ : Ordinal.{u}) (x y : ZFSet.{u}) : Prop :=
  (x = ∅ ∧ y = δ.toZFSet) ∨
    (x ∈ Ordinal.omega0.toZFSet ∧ x = insert y y) ∨
    (x ∉ Ordinal.omega0.toZFSet ∧ x = y)

private noncomputable def shiftGraph (δ : Ordinal.{u}) : ZFSet.{u} :=
  (ZFSet.prod δ.toZFSet (Order.succ δ).toZFSet).sep
    (fun z => ∃ x y, z = ZFSet.pair x y ∧ shiftRel δ x y)

private theorem mem_shiftGraph {δ : Ordinal.{u}} {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ shiftGraph δ ↔
      x ∈ δ.toZFSet ∧ y ∈ (Order.succ δ).toZFSet ∧ shiftRel δ x y := by
  rw [shiftGraph, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  simp [ZFSet.pair_inj, and_assoc]

private theorem shiftRel_ordinal {δ x y : Ordinal.{u}} :
    shiftRel δ x.toZFSet y.toZFSet ↔
      (x = 0 ∧ y = δ) ∨ (x < Ordinal.omega0 ∧ x = Order.succ y) ∨
        (¬x < Ordinal.omega0 ∧ x = y) := by
  simp only [shiftRel, ← Ordinal.toZFSet_zero, ← ordinal_succ_repr,
    Ordinal.toZFSet_injective.eq_iff, Ordinal.toZFSet_mem_toZFSet_iff]

private theorem shiftRel_existsUnique {δ x : Ordinal.{u}}
    (hx : x < δ) : ∃! y, y < Order.succ δ ∧ shiftRel δ x.toZFSet y.toZFSet := by
  have hω0 : (0 : Ordinal.{u}) < Ordinal.omega0 := Ordinal.omega0_pos
  simp only [shiftRel_ordinal]
  by_cases h0 : x = 0
  · subst x
    refine ⟨δ, ⟨Order.lt_succ δ, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro y ⟨_, h | h | h⟩
    · exact h.2
    · exact (not_lt_of_ge (zero_le : 0 ≤ y) (h.2 ▸ Order.lt_succ y)).elim
    · exact (h.1 hω0).elim
  by_cases hω : x < Ordinal.omega0
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hω
    cases n with
    | zero => exact (h0 (by simp)).elim
    | succ n =>
      have he : (↑(n + 1) : Ordinal.{u}) = Order.succ (n : Ordinal) := by
        simp [Nat.cast_add_one]
      rw [show (↑(n.succ) : Ordinal.{u}) = Order.succ (n : Ordinal) from he] at *
      refine ⟨n, ⟨(Order.lt_succ _).trans (hx.trans (Order.lt_succ δ)),
        Or.inr (Or.inl ⟨hω, rfl⟩)⟩, ?_⟩
      rintro y ⟨_, h | h | h⟩
      · exact (h0 h.1).elim
      · exact Order.succ_injective h.2.symm
      · exact (h.1 hω).elim
  · refine ⟨x, ⟨hx.trans (Order.lt_succ δ), Or.inr (Or.inr ⟨hω, rfl⟩)⟩, ?_⟩
    rintro y ⟨_, h | h | h⟩
    · exact (h0 h.1).elim
    · exact (hω h.1).elim
    · exact h.2.symm

private theorem shiftGraph_isFunc (δ : Ordinal.{u}) :
    ZFSet.IsFunc δ.toZFSet (Order.succ δ).toZFSet (shiftGraph δ) := by
  refine ⟨fun z hz => (ZFSet.mem_sep.1 hz).1, ?_⟩
  intro x hx
  obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
  obtain ⟨η, hη, huniq⟩ := shiftRel_existsUnique hξ
  refine ⟨η.toZFSet, mem_shiftGraph.2
    ⟨hx, Ordinal.toZFSet_mem_toZFSet_iff.2 hη.1, hη.2⟩, ?_⟩
  intro y hy
  obtain ⟨_, hym, hrel⟩ := mem_shiftGraph.1 hy
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hym
  exact congrArg Ordinal.toZFSet (huniq β ⟨hβ, hrel⟩)

private theorem shiftGraph_surjective {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ) :
    ∀ y ∈ (Order.succ δ).toZFSet, ∃ x ∈ δ.toZFSet, ZFSet.pair x y ∈ shiftGraph δ := by
  intro y hy
  obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
  rcases (Order.lt_succ_iff.1 hη).lt_or_eq with h | rfl
  · by_cases hω : η < Ordinal.omega0
    · have hω' := Ordinal.isSuccLimit_omega0.succ_lt hω
      have hξ := Ordinal.toZFSet_mem_toZFSet_iff.2 (hω'.trans_le hδ)
      exact ⟨(Order.succ η).toZFSet, hξ, mem_shiftGraph.2
        ⟨hξ, hy, shiftRel_ordinal.2 (Or.inr (Or.inl ⟨hω', rfl⟩))⟩⟩
    · have hξ := Ordinal.toZFSet_mem_toZFSet_iff.2 h
      exact ⟨η.toZFSet, hξ, mem_shiftGraph.2
        ⟨hξ, hy, shiftRel_ordinal.2 (Or.inr (Or.inr ⟨hω, rfl⟩))⟩⟩
  · have hξ := Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.omega0_pos.trans_le hδ)
    exact ⟨(0 : Ordinal).toZFSet, hξ, mem_shiftGraph.2
      ⟨hξ, hy, shiftRel_ordinal.2 (Or.inl ⟨rfl, rfl⟩)⟩⟩

private def shiftGraphF : membershipLanguage.Formula (Option (Fin 4)) :=
  exF (exF (
    pairF (some (some none)) (some none) none ⊓
    memF (some none) (some (some (some 0))) ⊓
    memF none (some (some (some 1))) ⊓
    ((eqF (some none) (some (some (some 3))) ⊓
        eqF none (some (some (some 0)))) ⊔
      (memF (some none) (some (some (some 2))) ⊓ succF (some none) none) ⊔
      ((memF (some none) (some (some (some 2)))).not ⊓ eqF (some none) none))))

private theorem shiftGraph_mem {δ lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hlt : Order.succ δ < lam) (hδ : Ordinal.omega0 ≤ δ) :
    shiftGraph δ ∈ constructibleLevel lam := by
  let γ := Order.succ (Order.succ (Order.succ δ))
  have hγ : Order.succ γ < lam := hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hlt))
  apply level_mono hγ.le
  rw [level_succ]
  have h1 : Order.succ δ < γ := (Order.lt_succ _).trans (Order.lt_succ _)
  have h0 : δ < γ := (Order.lt_succ _).trans h1
  have h2 : Ordinal.omega0 < γ := hδ.trans_lt h0
  have h3 : 0 < γ := Ordinal.omega0_pos.trans h2
  let p : Fin 4 → constructibleLevel γ := ![
    ⟨δ.toZFSet, ordinal_mem_level.2 h0⟩,
    ⟨(Order.succ δ).toZFSet, ordinal_mem_level.2 h1⟩,
    ⟨Ordinal.omega0.toZFSet, ordinal_mem_level.2 h2⟩,
    ⟨∅, by simpa only [Ordinal.toZFSet_zero] using ordinal_mem_level.2 h3⟩]
  refine definable_of_finite (p := p) (φ := shiftGraphF) ?_ ?_
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    exact pair_mem_succ_succ (ordinal_mem_level.2 (hξ.trans (Order.lt_succ δ)))
      (ordinal_mem_level.2 hη)
  · intro z
    have hs := level_transitive γ
    simp only [shiftGraphF, realize_exF, Language.Formula.realize_inf,
      Language.Formula.realize_sup, Language.Formula.realize_not, realize_pairF hs,
      realize_memF, realize_eqF, realize_succF hs, Option.elim, Subtype.ext_iff, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, he⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
      have hm := mem_shiftGraph.1 (he ▸ hz)
      rcases hm.2.2 with hr | hr | hr
      · exact ⟨⟨x, hs.mem_trans hx (p 0).property⟩, ⟨y, hs.mem_trans hy (p 1).property⟩,
          ⟨⟨⟨he, hx⟩, hy⟩, Or.inl (Or.inl hr)⟩⟩
      · exact ⟨⟨x, hs.mem_trans hx (p 0).property⟩, ⟨y, hs.mem_trans hy (p 1).property⟩,
          ⟨⟨⟨he, hx⟩, hy⟩, Or.inl (Or.inr hr)⟩⟩
      · exact ⟨⟨x, hs.mem_trans hx (p 0).property⟩, ⟨y, hs.mem_trans hy (p 1).property⟩,
          ⟨⟨⟨he, hx⟩, hy⟩, Or.inr hr⟩⟩
    · rintro ⟨x, y, ⟨⟨⟨he, hx⟩, hy⟩, hr⟩⟩
      rw [he]
      exact mem_shiftGraph.2 ⟨hx, hy, hr.elim
        (fun h => h.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)⟩

private theorem limit_of_succ_cardinal {lam μ : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hlt : μ < lam) (hω : Ordinal.omega0 < μ) (hcard : IsCardinalAt lam μ) :
    Order.IsSuccLimit μ := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit μ with h | ⟨δ, rfl⟩ | h
  · exact (not_lt_of_ge (zero_le : 0 ≤ Ordinal.omega0) (h ▸ hω)).elim
  · have hδ : Ordinal.omega0 ≤ δ := Order.lt_succ_iff.1 hω
    exact (hcard δ (Order.lt_succ δ)
      ⟨shiftGraph δ, shiftGraph_mem hlam hlt hδ, shiftGraph_isFunc δ,
        shiftGraph_surjective hδ⟩).elim
  · exact h

private def renameB {A B : Type} {n : ℕ} (f : A → B)
    (φ : membershipLanguage.BoundedFormula A n) : membershipLanguage.BoundedFormula B n :=
  φ.subst (Language.Term.var ∘ f)

private theorem realize_renameB {A B : Type} {s : ZFSet.{u}} {n : ℕ}
    (f : A → B) (φ : membershipLanguage.BoundedFormula A n) (v : B → s)
    (xs : Fin n → s) :
    (renameB f φ).Realize v xs ↔ φ.Realize (v ∘ f) xs := by
  rw [renameB, Language.BoundedFormula.realize_subst]; rfl

private def memB {A : Type} {n : ℕ} (a b : A ⊕ Fin n) :
    membershipLanguage.BoundedFormula A n :=
  Language.Relations.boundedFormula MembershipSymbol.mem
    (Fin.cons (.var a) (Fin.cons (.var b) Fin.elim0))

private theorem realize_memB {A : Type} {s : ZFSet.{u}} {n : ℕ}
    (v : A → s) (xs : Fin n → s) (a b : A ⊕ Fin n) :
    (memB a b).Realize v xs ↔ (Sum.elim v xs a).val ∈ (Sum.elim v xs b).val := by
  rfl

private theorem realize_term_congr {A : Type} {s t : ZFSet.{u}}
    (v : A → s) (w : A → t) (h : ∀ a, (v a).val = (w a).val)
    (τ : membershipLanguage.Term A) : (τ.realize v).val = (τ.realize w).val := by
  cases τ with
  | var i => exact h i
  | func f => nomatch f

/-
For each fixed formula and earlier level, one larger level below μ
contains witnesses for all parameter tuples from the earlier level.
This bound lets us trace truth in L_μ by induction on formulas, and
then construct the sets required by separation and replacement.
-/

private def BoundedWitnesses (μ : Ordinal.{u}) : Prop :=
  ∀ (α : Ordinal.{u}) (hα : α < μ) (A : Type) [Finite A] (n : ℕ)
    (φ : membershipLanguage.BoundedFormula A (n + 1)),
    ∃ (β : Ordinal.{u}) (hβ : β < μ), α ≤ β ∧
      ∀ (v : A → constructibleLevel α) (xs : Fin n → constructibleLevel α),
        (∃ y : constructibleLevel μ,
          φ.Realize (includeLevel hα.le ∘ v) (Fin.snoc (includeLevel hα.le ∘ xs) y)) →
        ∃ y : constructibleLevel β,
          φ.Realize (includeLevel hα.le ∘ v)
            (Fin.snoc (includeLevel hα.le ∘ xs) (includeLevel hβ.le y))

private def HasTrace {A : Type} {n : ℕ} (φ : membershipLanguage.BoundedFormula A n)
    {α μ : Ordinal.{u}} (hα : α ≤ μ) : Prop :=
  ∃ (δ : Ordinal.{u}) (_ : δ < μ) (P : Type) (_ : Finite P)
    (p : P → constructibleLevel δ) (ψ : membershipLanguage.BoundedFormula (A ⊕ P) n),
    ∀ (γ : Ordinal.{u}) (hδγ : δ ≤ γ) (hαγ : α ≤ γ)
      (v : A → constructibleLevel α) (xs : Fin n → constructibleLevel α),
      ψ.Realize (Sum.elim (includeLevel hαγ ∘ v) (includeLevel hδγ ∘ p))
          (includeLevel hαγ ∘ xs) ↔
        φ.Realize (includeLevel hα ∘ v) (includeLevel hα ∘ xs)

private theorem trace_equal {A : Type} {n : ℕ}
    (t₁ t₂ : membershipLanguage.Term (A ⊕ Fin n))
    {α μ : Ordinal.{u}} (hα : α < μ) :
    HasTrace (Language.BoundedFormula.equal t₁ t₂) hα.le := by
  refine ⟨α, hα, Empty, inferInstance, Empty.elim, renameB Sum.inl (.equal t₁ t₂), ?_⟩
  intro γ hδγ hαγ v xs
  rw [realize_renameB]
  have hv (i : A ⊕ Fin n) :
      (Sum.elim (includeLevel hαγ ∘ v) (includeLevel hαγ ∘ xs) i).val =
        (Sum.elim (includeLevel hα.le ∘ v) (includeLevel hα.le ∘ xs) i).val := by
    cases i <;> rfl
  simp only [Sum.elim_comp_inl, Language.BoundedFormula.Realize, Subtype.ext_iff,
    realize_term_congr _ _ hv t₁, realize_term_congr _ _ hv t₂]

private theorem trace_rel {A : Type} {n k : ℕ} (R : membershipLanguage.Relations k)
    (ts : Fin k → membershipLanguage.Term (A ⊕ Fin n))
    {α μ : Ordinal.{u}} (hα : α < μ) :
    HasTrace (Language.BoundedFormula.rel R ts) hα.le := by
  change MembershipSymbol k at R
  cases R
  refine ⟨α, hα, Empty, inferInstance, Empty.elim, renameB Sum.inl (.rel .mem ts), ?_⟩
  intro γ hδγ hαγ v xs
  rw [realize_renameB]
  have hv (i : A ⊕ Fin n) :
      (Sum.elim (includeLevel hαγ ∘ v) (includeLevel hαγ ∘ xs) i).val =
        (Sum.elim (includeLevel hα.le ∘ v) (includeLevel hα.le ∘ xs) i).val := by
    cases i <;> rfl
  change ((ts 0).realize (Sum.elim (includeLevel hαγ ∘ v) (includeLevel hαγ ∘ xs))).val ∈
      ((ts 1).realize (Sum.elim (includeLevel hαγ ∘ v) (includeLevel hαγ ∘ xs))).val ↔
    ((ts 0).realize (Sum.elim (includeLevel hα.le ∘ v) (includeLevel hα.le ∘ xs))).val ∈
      ((ts 1).realize (Sum.elim (includeLevel hα.le ∘ v) (includeLevel hα.le ∘ xs))).val
  rw [realize_term_congr _ _ hv (ts 0), realize_term_congr _ _ hv (ts 1)]

private theorem trace_imp {A : Type} {n : ℕ} {α μ : Ordinal.{u}} {hα : α ≤ μ}
    {χ φ : membershipLanguage.BoundedFormula A n}
    (hχ : HasTrace χ hα) (hφ : HasTrace φ hα) : HasTrace (χ.imp φ) hα := by
  obtain ⟨δ₁, hδ₁, P, hP, p, ψ₁, h₁⟩ := hχ
  obtain ⟨δ₂, hδ₂, Q, hQ, q, ψ₂, h₂⟩ := hφ
  let := hP
  let := hQ
  let j₁ : A ⊕ P → A ⊕ (P ⊕ Q) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let j₂ : A ⊕ Q → A ⊕ (P ⊕ Q) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  refine ⟨max δ₁ δ₂, max_lt hδ₁ hδ₂, P ⊕ Q, inferInstance,
    Sum.elim (includeLevel (le_max_left _ _) ∘ p) (includeLevel (le_max_right _ _) ∘ q),
    (renameB j₁ ψ₁).imp (renameB j₂ ψ₂), ?_⟩
  intro γ hδγ hαγ v xs
  simp only [Language.BoundedFormula.realize_imp, realize_renameB]
  let w := Sum.elim (includeLevel hαγ ∘ v)
    (includeLevel hδγ ∘ Sum.elim (includeLevel (le_max_left _ _) ∘ p)
      (includeLevel (le_max_right _ _) ∘ q))
  have hw₁ : w ∘ j₁ =
      Sum.elim (includeLevel hαγ ∘ v) (includeLevel ((le_max_left _ _).trans hδγ) ∘ p) := by
    funext i
    cases i <;> rfl
  have hw₂ : w ∘ j₂ =
      Sum.elim (includeLevel hαγ ∘ v) (includeLevel ((le_max_right _ _).trans hδγ) ∘ q) := by
    funext i
    cases i <;> rfl
  change (ψ₁.Realize (w ∘ j₁) _ → ψ₂.Realize (w ∘ j₂) _) ↔ _
  rw [hw₁, hw₂, h₁, h₂]

private theorem include_snoc {α β : Ordinal.{u}} (h : α ≤ β) {n : ℕ}
    (xs : Fin n → constructibleLevel α) (x : constructibleLevel α) :
    (includeLevel h ∘ Fin.snoc xs x) =
      Fin.snoc (includeLevel h ∘ xs) (includeLevel h x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.snoc_castSucc]

private theorem trace_all {A : Type} [Finite A] {n : ℕ} {α μ : Ordinal.{u}} (hα : α < μ)
    (hμ : Order.IsSuccLimit μ) (hw : BoundedWitnesses μ)
    (φ : membershipLanguage.BoundedFormula A (n + 1))
    (ih : ∀ {β : Ordinal.{u}} (hβ : β < μ), HasTrace φ hβ.le) :
    HasTrace φ.all hα.le := by
  classical
  obtain ⟨β, hβ, hαβ, hβw⟩ := hw α hα A n φ.not
  obtain ⟨δ, hδ, P, hP, p, ψ, hp⟩ := ih hβ
  let := hP
  let δ' := max δ (Order.succ β)
  let j : A ⊕ P → A ⊕ (P ⊕ Unit) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let p' : P ⊕ Unit → constructibleLevel δ' :=
    Sum.elim (includeLevel (le_max_left _ _) ∘ p) (fun _ =>
      ⟨constructibleLevel β, level_mono (le_max_right _ _) (level_self_mem β)⟩)
  let guard : membershipLanguage.BoundedFormula (A ⊕ (P ⊕ Unit)) (n + 1) :=
    memB (.inr (Fin.last n)) (.inl (.inr (.inr ())))
  refine ⟨δ', max_lt hδ (hμ.succ_lt hβ), P ⊕ Unit, inferInstance,
    p', (guard.imp (renameB j ψ)).all, ?_⟩
  intro γ hδ'γ hαγ v xs
  let w := Sum.elim (includeLevel hαγ ∘ v) (includeLevel hδ'γ ∘ p')
  have hδγ : δ ≤ γ := (le_max_left _ _).trans hδ'γ
  have hβγ : β ≤ γ := (Order.le_succ β).trans ((le_max_right _ _).trans hδ'γ)
  have hwj : w ∘ j =
      Sum.elim (includeLevel hαγ ∘ v) (includeLevel hδγ ∘ p) := by
    funext i
    cases i <;> rfl
  have hguard (y : constructibleLevel γ) :
      guard.Realize w (Fin.snoc (includeLevel hαγ ∘ xs) y) ↔ y.val ∈ constructibleLevel β := by
    simp only [guard, realize_memB, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
    rfl
  have hcompare (y : constructibleLevel β) :
      (renameB j ψ).Realize w (Fin.snoc (includeLevel hαγ ∘ xs) (includeLevel hβγ y)) ↔
        φ.Realize (includeLevel hα.le ∘ v)
          (Fin.snoc (includeLevel hα.le ∘ xs) (includeLevel hβ.le y)) := by
    rw [realize_renameB, hwj]
    have h := hp γ hδγ hβγ (includeLevel hαβ ∘ v)
      (Fin.snoc (includeLevel hαβ ∘ xs) y)
    rw [include_snoc, include_snoc] at h
    exact h
  change (guard.imp (renameB j ψ)).all.Realize w (includeLevel hαγ ∘ xs) ↔ _
  simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp, hguard]
  constructor
  · intro h y
    by_contra hn
    obtain ⟨z, hz⟩ := hβw v xs ⟨y, hn⟩
    exact hz ((hcompare z).1 (h (includeLevel hβγ z) z.property))
  · intro h y hy
    let z : constructibleLevel β := ⟨y.val, hy⟩
    exact (hcompare z).2 (h (includeLevel hβ.le z))

private theorem exists_trace {A : Type} [Finite A] {n : ℕ}
    (φ : membershipLanguage.BoundedFormula A n) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccLimit μ) (hw : BoundedWitnesses μ) {α : Ordinal.{u}} (hα : α < μ) :
    HasTrace φ hα.le := by
  induction φ generalizing α with
  | falsum =>
    exact ⟨α, hα, Empty, inferInstance, Empty.elim, .falsum,
      fun _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ => exact trace_equal t₁ t₂ hα
  | rel R ts => exact trace_rel R ts hα
  | imp χ φ ihχ ihφ => exact trace_imp (ihχ hα) (ihφ hα)
  | all φ ih => exact trace_all hα hμ hw φ ih

private theorem local_member {μ : Ordinal.{u}} (hμ : Order.IsSuccLimit μ)
    {x : ZFSet.{u}} (hx : x ∈ constructibleLevel μ) :
    ∃ α < μ, x ∈ constructibleLevel α := by
  rw [level_limit hμ, ZFSet.mem_iUnion] at hx
  obtain ⟨α, hα⟩ := hx
  exact ⟨α.val, α.property, hα⟩

private theorem pair_mem_level {μ : Ordinal.{u}} (hμ : Order.IsSuccLimit μ)
    {a b : ZFSet.{u}} (ha : a ∈ constructibleLevel μ) (hb : b ∈ constructibleLevel μ) :
    ({a, b} : ZFSet) ∈ constructibleLevel μ := by
  obtain ⟨α, hα, ha⟩ := local_member hμ ha
  obtain ⟨β, hβ, hb⟩ := local_member hμ hb
  exact level_mono (hμ.succ_lt (max_lt hα hβ)).le
    (unordered_mem_succ (level_mono (le_max_left _ _) ha) (level_mono (le_max_right _ _) hb))

private def unionF : membershipLanguage.Formula (Fin 2) :=
  exF (memF (some 0) none ⊓ memF none (some 1))

private theorem union_mem_level {μ : Ordinal.{u}} (hμ : Order.IsSuccLimit μ) {a : ZFSet.{u}}
    (ha : a ∈ constructibleLevel μ) : a.sUnion ∈ constructibleLevel μ := by
  obtain ⟨α, hα, ha⟩ := local_member hμ ha
  have hs := level_transitive α
  apply level_mono (hμ.succ_lt hα).le
  rw [level_succ]
  refine definable_of (fun z hz => ?_) (n := 1) unionF (fun _ => ⟨a, ha⟩) ?_
  · obtain ⟨y, hy, hz⟩ := ZFSet.mem_sUnion.1 hz
    exact hs.mem_trans hz (hs.mem_trans hy ha)
  · intro x
    simp only [unionF, realize_exF, Language.Formula.realize_inf, realize_memF, Option.elim,
      ZFSet.mem_sUnion]
    change (∃ y ∈ a, x.val ∈ y) ↔ ∃ y : constructibleLevel α, x.val ∈ y.val ∧ y.val ∈ a
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨⟨y, hs.mem_trans hy ha⟩, hz, hy⟩,
      fun ⟨y, hz, hy⟩ => ⟨y.val, hy, hz⟩⟩

private theorem empty_mem_level_of_pos {μ : Ordinal.{u}} (hμ : 0 < μ) :
    (∅ : ZFSet.{u}) ∈ constructibleLevel μ := by
  rw [← Ordinal.toZFSet_zero, ordinal_mem_level]
  exact hμ

private theorem level_infinity {μ : Ordinal.{u}} (hω : Ordinal.omega0 < μ) :
    ∃ a : constructibleLevel μ,
      (∃ e : constructibleLevel μ, e.val ∈ a.val ∧
        ∀ z : constructibleLevel μ, z.val ∉ e.val) ∧
      ∀ x : constructibleLevel μ, x.val ∈ a.val → ∃ y : constructibleLevel μ, y.val ∈ a.val ∧
        ∀ z : constructibleLevel μ, z.val ∈ y.val ↔ z.val ∈ x.val ∨ z = x := by
  refine ⟨⟨Ordinal.omega0.toZFSet, ordinal_mem_level.2 hω⟩, ?_, ?_⟩
  · have h0 : (0 : Ordinal.{u}) < Ordinal.omega0 := Ordinal.omega0_pos
    have he : (0 : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.2 h0
    exact ⟨⟨(0 : Ordinal).toZFSet, ordinal_mem_level.2 (h0.trans hω)⟩,
      he, fun z => by simpa only [Ordinal.toZFSet_zero] using ZFSet.notMem_empty z.val⟩
  · intro x hx
    obtain ⟨ξ, hξ, he⟩ := Ordinal.mem_toZFSet_iff.1 hx
    have hξ' := Ordinal.isSuccLimit_omega0.succ_lt hξ
    refine ⟨⟨(Order.succ ξ).toZFSet, ordinal_mem_level.2 (hξ'.trans hω)⟩,
      Ordinal.toZFSet_mem_toZFSet_iff.2 hξ', ?_⟩
    intro z
    change z.val ∈ (Order.succ ξ).toZFSet ↔ z.val ∈ x.val ∨ z = x
    rw [ordinal_succ_repr, ZFSet.mem_insert_iff, he, Subtype.ext_iff, or_comm]

private theorem level_foundation {μ : Ordinal.{u}} (a : constructibleLevel μ)
    (ha : ∃ x : constructibleLevel μ, x.val ∈ a.val) :
    ∃ b : constructibleLevel μ, b.val ∈ a.val ∧
      ∀ x : constructibleLevel μ, x.val ∈ a.val → x.val ∉ b.val := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨b, hb, hmin⟩ := ZFSet.mem_wf.has_min {z | z ∈ a.val} ⟨x.val, hx⟩
  exact ⟨⟨b, (level_transitive μ).mem_trans hb a.property⟩, hb, fun z hz => hmin z.val hz⟩

private theorem include_cons {α β : Ordinal.{u}} (h : α ≤ β) {n : ℕ}
    (x : constructibleLevel α) (p : Fin n → constructibleLevel α) :
    includeLevel h ∘ Fin.cons x p = Fin.cons (includeLevel h x) (includeLevel h ∘ p) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.cons_zero]
  · simp only [Function.comp_apply, Fin.cons_succ]

private theorem bounded_separation {μ α : Ordinal.{u}} (hμ : Order.IsSuccLimit μ)
    (hw : BoundedWitnesses μ) (hα : α < μ) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin (n + 1)))
    (p : Fin n → constructibleLevel α) :
    ∃ b : constructibleLevel μ, ∀ x : constructibleLevel μ,
      x.val ∈ b.val ↔ x.val ∈ constructibleLevel α ∧
        φ.Realize (Fin.cons x (includeLevel hα.le ∘ p)) := by
  obtain ⟨δ, hδ, P, hP, q, ψ, ht⟩ := exists_trace φ hμ hw hα
  let := hP
  let γ := max δ (Order.succ α)
  have hγ : γ < μ := max_lt hδ (hμ.succ_lt hα)
  have hδγ : δ ≤ γ := le_max_left _ _
  have hαγ : α ≤ γ := (Order.le_succ α).trans (le_max_right _ _)
  let r : Option (Fin n ⊕ P) → constructibleLevel γ :=
    fun i => i.elim ⟨constructibleLevel α, level_mono (le_max_right _ _) (level_self_mem α)⟩
      (Sum.elim (includeLevel hαγ ∘ p) (includeLevel hδγ ∘ q))
  let j : Fin (n + 1) ⊕ P → Option (Option (Fin n ⊕ P)) :=
    Sum.elim (Fin.cases none (fun i => some (some (.inl i)))) (fun i => some (some (.inr i)))
  let χ : membershipLanguage.Formula (Option (Option (Fin n ⊕ P))) :=
    memF none (some none) ⊓ Language.Formula.relabel j ψ
  let t := (constructibleLevel α).sep (fun z =>
    ∃ x : constructibleLevel μ, x.val = z ∧
      φ.Realize (Fin.cons x (includeLevel hα.le ∘ p)))
  have hcorrect (z : ZFSet.{u}) :
      z ∈ t ↔ ∃ h : z ∈ constructibleLevel α,
        φ.Realize (Fin.cons (includeLevel hα.le ⟨z, h⟩) (includeLevel hα.le ∘ p)) := by
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hz, x, rfl, hx⟩
      exact ⟨hz, hx⟩
    · rintro ⟨hz, hx⟩
      exact ⟨hz, includeLevel hα.le ⟨z, hz⟩, rfl, hx⟩
  have hs : t ∈ constructibleLevel (Order.succ γ) := by
    rw [level_succ]
    refine definable_of_finite (fun z hz => level_mono hαγ ((hcorrect z).1 hz).1) χ r ?_
    intro z
    simp only [χ, Language.Formula.realize_inf, realize_memF, Language.Formula.realize_relabel,
      Option.elim]
    change z.val ∈ t ↔ z.val ∈ constructibleLevel α ∧
      Language.Formula.Realize ψ ((fun i => i.elim z r) ∘ j)
    have hv : ((fun i => i.elim z r) ∘ j) =
        Sum.elim (Fin.cons z (includeLevel hαγ ∘ p)) (includeLevel hδγ ∘ q) := by
      funext i
      rcases i with i | i
      · exact Fin.cases rfl (fun _ => rfl) i
      · rfl
    rw [hv]
    have hcomp (hz : z.val ∈ constructibleLevel α) :
        Language.Formula.Realize ψ (Sum.elim (Fin.cons z (includeLevel hαγ ∘ p))
          (includeLevel hδγ ∘ q)) ↔
        φ.Realize (Fin.cons (includeLevel hα.le ⟨z.val, hz⟩) (includeLevel hα.le ∘ p)) := by
      have h := ht γ hδγ hαγ (Fin.cons (⟨z.val, hz⟩ : constructibleLevel α) p) Fin.elim0
      rw [Language.Formula.boundedFormula_realize_eq_realize,
        Language.Formula.boundedFormula_realize_eq_realize, include_cons, include_cons] at h
      exact h
    rw [hcorrect]
    exact ⟨fun ⟨hz, hφ⟩ => ⟨hz, (hcomp hz).2 hφ⟩,
      fun ⟨hz, hψ⟩ => ⟨hz, (hcomp hz).1 hψ⟩⟩
  use ⟨t, level_mono (hμ.succ_lt hγ).le hs⟩
  intro x
  change x.val ∈ t ↔ _
  rw [hcorrect]
  exact ⟨fun ⟨hx, hh⟩ => ⟨hx, hh⟩, fun ⟨hx, hh⟩ => ⟨hx, hh⟩⟩

private def sepF {n : ℕ} (φ : membershipLanguage.Formula (Fin (n + 1))) :
    membershipLanguage.Formula (Fin (n + 2)) :=
  memF 0 1 ⊓ φ.relabel (Fin.cases 0 fun i => i.succ.succ)

private theorem realize_sepF {n : ℕ} {s : ZFSet.{u}}
    (φ : membershipLanguage.Formula (Fin (n + 1))) (x a : s) (p : Fin n → s) :
    (sepF φ).Realize (Fin.cons x (Fin.cons a p)) ↔
      x.val ∈ a.val ∧ φ.Realize (Fin.cons x p) := by
  simp only [sepF, Language.Formula.realize_inf, realize_memF, Language.Formula.realize_relabel]
  have h : (Fin.cons x (Fin.cons a p) ∘ Fin.cases 0 (fun i => i.succ.succ)) =
      Fin.cons x p := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [h]
  rfl

private theorem level_separation {μ : Ordinal.{u}} (hμ : Order.IsSuccLimit μ)
    (hw : BoundedWitnesses μ) (a : constructibleLevel μ) (n : ℕ)
    (φ : membershipLanguage.Formula (Fin (n + 1))) (p : Fin n → constructibleLevel μ) :
    ∃ b : constructibleLevel μ, ∀ x : constructibleLevel μ,
      x.val ∈ b.val ↔ x.val ∈ a.val ∧ φ.Realize (Fin.cons x p) := by
  obtain ⟨α, hα, hp⟩ := local_tuple hμ (Fin.cons a p)
  let q : Fin (n + 1) → constructibleLevel α :=
    fun i => ⟨((Fin.cons a p : Fin (n + 1) → constructibleLevel μ) i).val, hp i⟩
  have hq : includeLevel hα.le ∘ q = Fin.cons a p := by funext i; rfl
  obtain ⟨b, hb⟩ := bounded_separation hμ hw hα (sepF φ) q
  use b
  intro x
  rw [hb, hq, realize_sepF]
  exact ⟨fun h => h.2, fun h => ⟨(level_transitive α).mem_trans h.1 (hp 0), h⟩⟩

private def bindSecond {n : ℕ} (φ : membershipLanguage.Formula (Fin (n + 2))) :
    membershipLanguage.BoundedFormula (Fin (n + 1)) 1 :=
  Language.BoundedFormula.relabel
    (Fin.cases (Sum.inl 0) (Fin.cases (Sum.inr (0 : Fin 1)) fun i => Sum.inl i.succ)) φ

private theorem realize_bindSecond {n : ℕ} {s : ZFSet.{u}}
    (φ : membershipLanguage.Formula (Fin (n + 2))) (x y : s) (p : Fin n → s) :
    (bindSecond φ).Realize (Fin.cons x p) (Fin.snoc Fin.elim0 y) ↔
      φ.Realize (Fin.cons x (Fin.cons y p)) := by
  rw [bindSecond, Language.BoundedFormula.realize_relabel,
    Language.Formula.boundedFormula_realize_eq_realize]
  have he : (Sum.elim (Fin.cons x p) (Fin.snoc Fin.elim0 y ∘ Fin.castAdd 0) ∘
      (Fin.cases (Sum.inl 0) (Fin.cases (Sum.inr 0) fun i => Sum.inl i.succ))) =
      Fin.cons x (Fin.cons y p) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  rw [he]

private def rangeF {n : ℕ} (φ : membershipLanguage.Formula (Fin (n + 2))) :
    membershipLanguage.Formula (Fin (n + 2)) :=
  exF (memF none (some 1) ⊓
    φ.relabel (Fin.cases none (Fin.cases (some 0) fun i => some i.succ.succ)))

private theorem realize_rangeF {n : ℕ} {s : ZFSet.{u}}
    (φ : membershipLanguage.Formula (Fin (n + 2))) (a y : s) (p : Fin n → s) :
    (rangeF φ).Realize (Fin.cons y (Fin.cons a p)) ↔
      ∃ x : s, x.val ∈ a.val ∧ φ.Realize (Fin.cons x (Fin.cons y p)) := by
  simp only [rangeF, realize_exF, Language.Formula.realize_inf, realize_memF,
    Language.Formula.realize_relabel, Option.elim]
  apply exists_congr
  intro x
  have he : ((fun i => i.elim x (Fin.cons y (Fin.cons a p))) ∘
      (Fin.cases none (Fin.cases (some 0) fun i => some i.succ.succ))) =
      Fin.cons x (Fin.cons y p) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  simp only [Option.elim] at he
  rw [he]
  rfl

private theorem level_replacement {μ : Ordinal.{u}} (hμ : Order.IsSuccLimit μ)
    (hw : BoundedWitnesses μ) (a : constructibleLevel μ) (n : ℕ)
    (φ : membershipLanguage.Formula (Fin (n + 2))) (p : Fin n → constructibleLevel μ)
    (huniq : ∀ x : constructibleLevel μ, x.val ∈ a.val →
      ∃! y : constructibleLevel μ, φ.Realize (Fin.cons x (Fin.cons y p))) :
    ∃ b : constructibleLevel μ, ∀ y : constructibleLevel μ,
      y.val ∈ b.val ↔ ∃ x : constructibleLevel μ, x.val ∈ a.val ∧
        φ.Realize (Fin.cons x (Fin.cons y p)) := by
  obtain ⟨α, hα, hp⟩ := local_tuple hμ (Fin.cons a p)
  let q : Fin n → constructibleLevel α := fun i => ⟨(p i).val, hp i.succ⟩
  have hq : includeLevel hα.le ∘ q = p := by funext i; rfl
  obtain ⟨β, hβ, hαβ, hbound⟩ := hw α hα (Fin (n + 1)) 0 (bindSecond φ)
  let r : Fin (n + 1) → constructibleLevel β :=
    fun i => ⟨((Fin.cons a p : Fin (n + 1) → constructibleLevel μ) i).val,
      level_mono hαβ (hp i)⟩
  have hr : includeLevel hβ.le ∘ r = Fin.cons a p := by funext i; rfl
  obtain ⟨b, hb⟩ := bounded_separation hμ hw hβ (rangeF φ) r
  use b
  intro y
  rw [hb, hr, realize_rangeF]
  refine ⟨fun h => h.2, fun ⟨x, hx, hxy⟩ => ⟨?_, x, hx, hxy⟩⟩
  let x₀ : constructibleLevel α := ⟨x.val, (level_transitive α).mem_trans hx (hp 0)⟩
  have hv : includeLevel hα.le ∘ Fin.cons x₀ q = Fin.cons x p := by
    rw [include_cons, hq]
    rfl
  obtain ⟨z, hz⟩ := hbound (Fin.cons x₀ q) Fin.elim0 ⟨y, by
    rw [hv]
    exact (realize_bindSecond φ x y p).2 hxy⟩
  rw [hv] at hz
  have hz' := (realize_bindSecond φ x (includeLevel hβ.le z) p).1 hz
  have he := ExistsUnique.unique (huniq x hx) hxy hz'
  rw [he]
  exact z.property

private def relativizeB {A : Type} :
    ∀ {n : ℕ}, membershipLanguage.BoundedFormula A n →
      membershipLanguage.BoundedFormula (Option A) n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => renameB some (.equal t₁ t₂)
  | _, .rel R ts => renameB some (.rel R ts)
  | _, .imp φ ψ => (relativizeB φ).imp (relativizeB ψ)
  | n, .all φ => ((memB (.inr (Fin.last n)) (.inl none)).imp (relativizeB φ)).all

private theorem realize_relativizeB {A : Type} {n : ℕ}
    (φ : membershipLanguage.BoundedFormula A n) {s t : ZFSet.{u}}
    (hs : s ∈ t) (hst : s ⊆ t) (v : A → s) (xs : Fin n → s) :
    (relativizeB φ).Realize
        (fun i => i.elim (⟨s, hs⟩ : t) (fun a => ⟨(v a).val, hst (v a).property⟩))
        (fun i => ⟨(xs i).val, hst (xs i).property⟩) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | @equal k t₁ t₂ =>
    rw [relativizeB, realize_renameB]
    let inc : s → t := fun a => ⟨a.val, hst a.property⟩
    have hv (i : A ⊕ Fin k) : (Sum.elim (inc ∘ v) (inc ∘ xs) i).val =
        (Sum.elim v xs i).val := by
      cases i <;> rfl
    change t₁.realize (Sum.elim (inc ∘ v) (inc ∘ xs)) =
        t₂.realize (Sum.elim (inc ∘ v) (inc ∘ xs)) ↔ _
    simp only [Language.BoundedFormula.Realize, Subtype.ext_iff,
      realize_term_congr _ _ hv t₁, realize_term_congr _ _ hv t₂]
  | @rel k l R ts =>
    rw [relativizeB, realize_renameB]
    let inc : s → t := fun a => ⟨a.val, hst a.property⟩
    have hv (i : A ⊕ Fin k) : (Sum.elim (inc ∘ v) (inc ∘ xs) i).val =
        (Sum.elim v xs i).val := by
      cases i <;> rfl
    change MembershipSymbol _ at R
    cases R
    change ((ts 0).realize (Sum.elim (inc ∘ v) (inc ∘ xs))).val ∈
        ((ts 1).realize (Sum.elim (inc ∘ v) (inc ∘ xs))).val ↔
      ((ts 0).realize (Sum.elim v xs)).val ∈ ((ts 1).realize (Sum.elim v xs)).val
    rw [realize_term_congr _ _ hv (ts 0), realize_term_congr _ _ hv (ts 1)]
  | imp φ ψ ihφ ihψ =>
    simp only [relativizeB, Language.BoundedFormula.realize_imp, ihφ, ihψ]
  | @all n φ ih =>
    let inc : s → t := fun a => ⟨a.val, hst a.property⟩
    let w : Option A → t := fun i => i.elim ⟨s, hs⟩ (inc ∘ v)
    have hguard (y : t) :
        (memB (.inr (Fin.last n)) (.inl none)).Realize w (Fin.snoc (inc ∘ xs) y) ↔
          y.val ∈ s := by
      simp only [realize_memB, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
      rfl
    change ((memB (.inr (Fin.last n)) (.inl none)).imp (relativizeB φ)).all.Realize
      w (inc ∘ xs) ↔ _
    simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp, hguard]
    have hsnoc (y : s) : inc ∘ Fin.snoc xs y = Fin.snoc (inc ∘ xs) (inc y) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
    have hcompare (y : s) :
        (relativizeB φ).Realize w (Fin.snoc (inc ∘ xs) (inc y)) ↔
          φ.Realize v (Fin.snoc xs y) := by
      rw [← hsnoc]
      exact ih (Fin.snoc xs y)
    exact ⟨fun h y => (hcompare y).1 (h (inc y) y.property),
      fun h y hy => (hcompare ⟨y.val, hy⟩).2 (h ⟨y.val, hy⟩)⟩

private def relativizeF {A : Type} (φ : membershipLanguage.Formula A) :
    membershipLanguage.Formula (Option A) :=
  relativizeB φ

private theorem realize_relativizeF {A : Type} (φ : membershipLanguage.Formula A)
    {s t : ZFSet.{u}} (hs : s ∈ t) (hst : s ⊆ t) (v : A → s) :
    (relativizeF φ).Realize
        (fun i => i.elim (⟨s, hs⟩ : t) (fun a => ⟨(v a).val, hst (v a).property⟩)) ↔
      φ.Realize v := by
  simpa only [Language.Formula.boundedFormula_realize_eq_realize, relativizeF] using
    realize_relativizeB φ hs hst v Fin.elim0

private def evalAtF {A : Type} (graph x y : A) : membershipLanguage.Formula A :=
  exF (memF none (some graph) ⊓ pairF none (some x) (some y))

private theorem realize_evalAtF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (graph x y : A) :
    (evalAtF graph x y).Realize v ↔ ZFSet.pair (v x).val (v y).val ∈ (v graph).val := by
  simp only [evalAtF, realize_exF, Language.Formula.realize_inf, realize_memF, realize_pairF hs,
    Option.elim]
  exact ⟨fun ⟨z, hz, he⟩ => he ▸ hz,
    fun h => ⟨⟨_, hs.mem_trans h (v graph).property⟩, h, rfl⟩⟩

private noncomputable def relationGraph {P : Type} {s : ZFSet.{u}} (p : P → s)
    (φ : membershipLanguage.Formula (P ⊕ Fin 2)) : ZFSet.{u} :=
  (s.prod s).sep fun z => ∃ a : Fin 2 → s,
    z = ZFSet.pair (a 0).val (a 1).val ∧ φ.Realize (Sum.elim p a)

private theorem pair_mem_relationGraph {P : Type} {s : ZFSet.{u}} (p : P → s)
    (φ : membershipLanguage.Formula (P ⊕ Fin 2)) (x y : s) :
    ZFSet.pair x.val y.val ∈ relationGraph p φ ↔
      φ.Realize (Sum.elim p (Fin.cons x (Fin.cons y Fin.elim0))) := by
  rw [relationGraph, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, a, he, hφ⟩
    obtain ⟨h₀, h₁⟩ := ZFSet.pair_inj.1 he
    have ha : a = Fin.cons x (Fin.cons y Fin.elim0) := by
      funext i
      refine Fin.cases (Subtype.ext h₀.symm) (fun j => ?_) i
      exact Fin.cases (Subtype.ext h₁.symm) (fun k => k.elim0) j
    rwa [ha] at hφ
  · intro hφ
    exact ⟨ZFSet.pair_mem_prod.2 ⟨x.property, y.property⟩, _, rfl, hφ⟩

private theorem relationGraph_mem {P : Type} [Finite P] {α : Ordinal.{u}}
    (p : P → constructibleLevel α) (φ : membershipLanguage.Formula (P ⊕ Fin 2)) :
    relationGraph p φ ∈ constructibleLevel (Order.succ (Order.succ (Order.succ α))) := by
  let β := Order.succ (Order.succ α)
  let s := constructibleLevel α
  let t := constructibleLevel β
  have hαβ : α ≤ β := (Order.le_succ α).trans (Order.le_succ (Order.succ α))
  have hs : s ∈ t := level_mono (Order.le_succ (Order.succ α)) (level_self_mem α)
  have hst : s ⊆ t := level_mono hαβ
  have ht := level_transitive β
  let r : P ⊕ Unit → t := Sum.elim (includeLevel hαβ ∘ p) (fun _ => ⟨s, hs⟩)
  let j : Option (P ⊕ Fin 2) → Option (P ⊕ Unit) ⊕ Fin 2 :=
    fun i => i.elim (.inl (some (.inr ()))) (Sum.elim (fun k => .inl (some (.inl k))) Sum.inr)
  let χ : membershipLanguage.Formula (Option (P ⊕ Unit) ⊕ Fin 2) :=
    pairF (.inl none) (.inr 0) (.inr 1) ⊓
      (memF (.inr 0) (.inl (some (.inr ()))) ⊓
      (memF (.inr 1) (.inl (some (.inr ()))) ⊓ (relativizeF φ).relabel j))
  change relationGraph p φ ∈ constructibleLevel (Order.succ β)
  rw [level_succ]
  refine definable_of_finite (fun z hz => ?_) (χ.iExs (Fin 2)) r ?_
  · obtain ⟨_, a, rfl, _⟩ := ZFSet.mem_sep.1 hz
    exact pair_mem_succ_succ (a 0).property (a 1).property
  · intro z
    simp only [Language.Formula.realize_iExs, χ, Language.Formula.realize_inf,
      realize_pairF ht, realize_memF, Language.Formula.realize_relabel]
    have hcompare (a : Fin 2 → s) :
        (relativizeF φ).Realize ((Sum.elim (fun i => i.elim z r)
          (includeLevel hαβ ∘ a)) ∘ j) ↔ φ.Realize (Sum.elim p a) := by
      have hval : ((Sum.elim (fun i => i.elim z r) (includeLevel hαβ ∘ a)) ∘ j) =
          (fun i => i.elim ⟨s, hs⟩ (includeLevel hαβ ∘ Sum.elim p a)) := by
        funext i
        rcases i with _ | i
        · rfl
        · cases i <;> rfl
      rw [hval]
      exact realize_relativizeF φ hs hst (Sum.elim p a)
    change (z.val ∈ relationGraph p φ) ↔
      ∃ a : Fin 2 → t, z.val = ZFSet.pair (a 0).val (a 1).val ∧
        (a 0).val ∈ s ∧ (a 1).val ∈ s ∧
          (relativizeF φ).Realize ((Sum.elim (fun i => i.elim z r) a) ∘ j)
    constructor
    · intro hz
      obtain ⟨_, a, he, ha⟩ := ZFSet.mem_sep.1 hz
      exact ⟨includeLevel hαβ ∘ a, he, (a 0).property, (a 1).property, (hcompare a).2 ha⟩
    · rintro ⟨a, he, h₀, h₁, ha⟩
      let a' : Fin 2 → s := Fin.cons ⟨(a 0).val, h₀⟩ (Fin.cons ⟨(a 1).val, h₁⟩ Fin.elim0)
      have hae : includeLevel hαβ ∘ a' = a := by
        funext i
        exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
      rw [← hae] at ha
      exact ZFSet.mem_sep.2
        ⟨he ▸ ZFSet.pair_mem_prod.2 ⟨h₀, h₁⟩, a', he, (hcompare a').1 ha⟩

private def IsLevelSequence (μ : Ordinal.{u}) (H : ZFSet.{u}) : Prop :=
  ∀ ξ < μ, ∀ s : ZFSet.{u},
    ZFSet.pair ξ.toZFSet s ∈ H ↔ s = constructibleLevel ξ

private def witnessAtStageRelabel {A : Type} {n : ℕ} :
    Option (A ⊕ Fin (n + 1)) → ((A ⊕ Fin n) ⊕ Fin 3) ⊕ Fin 2
  | none => .inl (.inr 1)
  | some (.inl a) => .inl (.inl (.inl a))
  | some (.inr i) => Fin.lastCases (.inr 1) (fun j => .inl (.inl (.inr j))) i

private noncomputable def witnessAtStageF {A : Type} {n : ℕ}
    (φ : membershipLanguage.BoundedFormula A (n + 1)) :
    membershipLanguage.Formula ((A ⊕ Fin n) ⊕ Fin 3) :=
  (evalAtF (.inl (.inr 0)) (.inl (.inr 2)) (.inr 0) ⊓
    (memF (.inr 1) (.inr 0) ⊓
      (relativizeF φ.toFormula).relabel witnessAtStageRelabel)).iExs (Fin 2)

private def tuple2 {S : Type*} (a b : S) : Fin 2 → S :=
  Fin.cons a (Fin.cons b Fin.elim0)

private def tuple3 {S : Type*} (a b c : S) : Fin 3 → S :=
  Fin.cons a (tuple2 b c)

private theorem realize_witnessAtStageF {A : Type} {n : ℕ}
    (φ : membershipLanguage.BoundedFormula A (n + 1))
    {μ τ ξ : Ordinal.{u}} {H : ZFSet.{u}} (hH : IsLevelSequence μ H)
    (hξ : ξ < μ) (hμτ : μ ≤ τ) (hμ : constructibleLevel μ ∈ constructibleLevel τ)
    (hHt : H ∈ constructibleLevel τ) (v : A → constructibleLevel μ)
    (xs : Fin n → constructibleLevel μ) :
    (witnessAtStageF φ).Realize
        (Sum.elim (includeLevel hμτ ∘ Sum.elim v xs)
          (tuple3 ⟨H, hHt⟩ ⟨constructibleLevel μ, hμ⟩
            ⟨ξ.toZFSet, ordinal_mem_level.2 (hξ.trans_le hμτ)⟩)) ↔
      ∃ y : constructibleLevel ξ, φ.Realize v (Fin.snoc xs (includeLevel hξ.le y)) := by
  let t := constructibleLevel τ
  let s := constructibleLevel μ
  let v₀ : ((A ⊕ Fin n) ⊕ Fin 3) → t :=
    Sum.elim (includeLevel hμτ ∘ Sum.elim v xs) (tuple3 ⟨H, hHt⟩ ⟨s, hμ⟩
      ⟨ξ.toZFSet, ordinal_mem_level.2 (hξ.trans_le hμτ)⟩)
  have hcomp (a : Fin 2 → t) (ha : (a 1).val ∈ s) :
      (relativizeF φ.toFormula).Realize ((Sum.elim v₀ a) ∘ witnessAtStageRelabel) ↔
        φ.Realize v (Fin.snoc xs (⟨(a 1).val, ha⟩ : s)) := by
    let z : s := ⟨(a 1).val, ha⟩
    let vals := Sum.elim v (Fin.snoc xs z)
    have he : ((Sum.elim v₀ a) ∘ witnessAtStageRelabel) =
        (fun i => i.elim ⟨s, hμ⟩ (includeLevel hμτ ∘ vals)) := by
      funext i
      rcases i with _ | (i | i)
      · rfl
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [witnessAtStageRelabel, Function.comp_apply, Fin.lastCases_last,
            Sum.elim_inr, Option.elim, Fin.snoc_last, vals, z, includeLevel]
          rfl
        · simp only [witnessAtStageRelabel, Function.comp_apply, Fin.lastCases_castSucc,
            Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.snoc_castSucc, v₀, vals]
    rw [he]
    exact (realize_relativizeF φ.toFormula hμ (level_mono hμτ) vals).trans
      (Language.BoundedFormula.realize_toFormula _ _)
  change (witnessAtStageF φ).Realize v₀ ↔ _
  simp only [witnessAtStageF, Language.Formula.realize_iExs, Language.Formula.realize_inf,
    realize_evalAtF (level_transitive τ), realize_memF, Language.Formula.realize_relabel,
    Sum.elim_inl, Sum.elim_inr]
  change (∃ a : Fin 2 → t, (ZFSet.pair ξ.toZFSet (a 0).val ∈ H) ∧
      (a 1).val ∈ (a 0).val ∧ (relativizeF φ.toFormula).Realize
        ((Sum.elim v₀ a) ∘ witnessAtStageRelabel)) ↔ _
  constructor
  · rintro ⟨a, hgraph, ha, hφ⟩
    have he := (hH ξ hξ _).1 hgraph
    have hz : (a 1).val ∈ constructibleLevel ξ := he ▸ ha
    exact ⟨⟨(a 1).val, hz⟩, (hcomp a (level_mono hξ.le hz)).1 hφ⟩
  · rintro ⟨y, hy⟩
    have hx : constructibleLevel ξ ∈ t :=
      level_mono ((Order.succ_le_of_lt hξ).trans hμτ) (level_self_mem ξ)
    let a : Fin 2 → t := tuple2 ⟨constructibleLevel ξ, hx⟩
      (includeLevel (hξ.le.trans hμτ) y)
    exact ⟨a, (hH ξ hξ _).2 rfl, y.property, (hcomp a (level_mono hξ.le y.property)).2 hy⟩

private def OrdinalGraphsBounded (lam μ : Ordinal.{u}) : Prop :=
  ∀ η < μ, ∀ f ∈ constructibleLevel lam,
    ZFSet.IsFunc η.toZFSet μ.toZFSet f →
    ∃ β < μ, ∀ x ∈ η.toZFSet, ∀ y ∈ μ.toZFSet,
      ZFSet.pair x y ∈ f → y ∈ β.toZFSet

private def binaryRealize {P : Type} {s : ZFSet.{u}} (p : P → s)
    (φ : membershipLanguage.Formula (P ⊕ Fin 2)) (x y : s) : Prop :=
  φ.Realize (Sum.elim p (tuple2 x y))

private def leastOrZeroF {P : Type} (φ : membershipLanguage.Formula (P ⊕ Fin 2)) :
    membershipLanguage.Formula ((P ⊕ Fin 3) ⊕ Fin 2) :=
  let j : P ⊕ Fin 2 → (P ⊕ Fin 3) ⊕ Fin 2 := Sum.map Sum.inl id
  let j' : P ⊕ Fin 2 → Option ((P ⊕ Fin 3) ⊕ Fin 2) :=
    Sum.elim (some ∘ Sum.inl ∘ Sum.inl) (Fin.cases (some (.inr 0)) (fun _ => none))
  let noWitness := fun a : (P ⊕ Fin 3) ⊕ Fin 2 =>
    allF ((memF none (some a)).imp (φ.relabel j').not)
  memF (.inr 0) (.inl (.inr 0)) ⊓
    (memF (.inr 1) (.inl (.inr 1)) ⊓
      ((φ.relabel j ⊓ noWitness (.inr 1)) ⊔
        (eqF (.inr 1) (.inl (.inr 2)) ⊓ noWitness (.inl (.inr 1)))))

private theorem realize_leastOrZeroF {P : Type} {s : ZFSet.{u}} (p : P → s)
    (φ : membershipLanguage.Formula (P ⊕ Fin 2)) (d c e x y : s) :
    binaryRealize (Sum.elim p (tuple3 d c e)) (leastOrZeroF φ) x y ↔
      x.val ∈ d.val ∧ y.val ∈ c.val ∧
        ((binaryRealize p φ x y ∧ ∀ z : s, z.val ∈ y.val → ¬ binaryRealize p φ x z) ∨
          (y = e ∧ ∀ z : s, z.val ∈ c.val → ¬ binaryRealize p φ x z)) := by
  let v := Sum.elim (Sum.elim p (tuple3 d c e)) (tuple2 x y)
  have h₁ : v ∘ Sum.map Sum.inl id = Sum.elim p (tuple2 x y) := by
    funext i
    cases i <;> rfl
  have h₂ (z : s) :
      ((fun i => i.elim z v) ∘
        Sum.elim (some ∘ Sum.inl ∘ Sum.inl) (Fin.cases (some (.inr 0)) (fun _ => none))) =
        Sum.elim p (tuple2 x z) := by
    funext i
    rcases i with _ | i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  change (leastOrZeroF φ).Realize v ↔ _
  simp only [leastOrZeroF, Language.Formula.realize_inf, Language.Formula.realize_sup,
    Language.Formula.realize_relabel, realize_allF, Language.Formula.realize_imp,
    Language.Formula.realize_not, realize_eqF, realize_memF, h₁, h₂]
  rfl

private def ordinalElement {τ α : Ordinal.{u}} (h : α < τ) (x : α.toZFSet) :
    constructibleLevel τ :=
  ⟨x.val, by
    obtain ⟨ξ, hξ, he⟩ := Ordinal.mem_toZFSet_iff.1 x.property
    rw [← he]
    exact ordinal_mem_level.2 (hξ.trans h)⟩

private theorem graph_of_ordinal_formula {P : Type} [Finite P] {lam μ η τ : Ordinal.{u}}
    (h0 : 0 < μ) (hητ : η < τ) (hμτ : μ < τ)
    (hτ : Order.succ (Order.succ (Order.succ τ)) < lam)
    (p : P → constructibleLevel τ) (φ : membershipLanguage.Formula (P ⊕ Fin 2)) :
    ∃ g ∈ constructibleLevel lam, ZFSet.IsFunc η.toZFSet μ.toZFSet g ∧
      ∀ (x : η.toZFSet) (y : μ.toZFSet), ZFSet.pair x.val y.val ∈ g →
      (∃ y : μ.toZFSet, binaryRealize p φ (ordinalElement hητ x)
        (ordinalElement hμτ y)) →
      binaryRealize p φ (ordinalElement hητ x) (ordinalElement hμτ y) := by
  classical
  let t := constructibleLevel τ
  let d : t := ⟨η.toZFSet, ordinal_mem_level.2 hητ⟩
  let c : t := ⟨μ.toZFSet, ordinal_mem_level.2 hμτ⟩
  let e : t := ⟨(0 : Ordinal).toZFSet, ordinal_mem_level.2 (h0.trans hμτ)⟩
  let p' := Sum.elim p (tuple3 d c e)
  let g := relationGraph p' (leastOrZeroF φ)
  let R := binaryRealize p φ
  have hg : g ∈ constructibleLevel lam :=
    level_mono hτ.le (relationGraph_mem p' (leastOrZeroF φ))
  have hspec (x y : t) : ZFSet.pair x.val y.val ∈ g ↔
      x.val ∈ η.toZFSet ∧ y.val ∈ μ.toZFSet ∧
        ((R x y ∧ ∀ z : t, z.val ∈ y.val → ¬ R x z) ∨
          (y = e ∧ ∀ z : t, z.val ∈ μ.toZFSet → ¬ R x z)) :=
    (pair_mem_relationGraph p' (leastOrZeroF φ) x y).trans
      (realize_leastOrZeroF p φ d c e x y)
  have hsub : g ⊆ η.toZFSet.prod μ.toZFSet := by
    intro w hw
    obtain ⟨_, a, he, _⟩ := ZFSet.mem_sep.1 hw
    have hpair : ZFSet.pair (a 0).val (a 1).val ∈ g := he ▸ hw
    obtain ⟨hx, hy, _⟩ := (hspec (a 0) (a 1)).1 hpair
    exact he ▸ ZFSet.pair_mem_prod.2 ⟨hx, hy⟩
  have htot (x : t) (hx : x.val ∈ η.toZFSet) :
      ∃ y : t, ZFSet.pair x.val y.val ∈ g := by
    by_cases h : ∃ y : t, y.val ∈ μ.toZFSet ∧ R x y
    · let S : Set ZFSet := {z | ∃ y : t, y.val = z ∧ y.val ∈ μ.toZFSet ∧ R x y}
      have hn : S.Nonempty := by
        obtain ⟨y, hy, hyr⟩ := h
        exact ⟨y.val, y, rfl, hy, hyr⟩
      obtain ⟨z, ⟨y, rfl, hy, hyr⟩, hmin⟩ := ZFSet.mem_wf.has_min S hn
      refine ⟨y, (hspec x y).2 ⟨hx, hy, Or.inl ⟨hyr, ?_⟩⟩⟩
      intro z hz hzr
      exact hmin z.val ⟨z, rfl, (ZFSet.isOrdinal_toZFSet μ).isTransitive.mem_trans hz hy, hzr⟩ hz
    · exact ⟨e, (hspec x e).2 ⟨hx, Ordinal.toZFSet_mem_toZFSet_iff.2 h0,
        Or.inr ⟨rfl, fun z hz hzr => h ⟨z, hz, hzr⟩⟩⟩⟩
  have huniq (x y z : t) (hy : ZFSet.pair x.val y.val ∈ g)
      (hz : ZFSet.pair x.val z.val ∈ g) : y = z := by
    obtain ⟨_, hy, h₁⟩ := (hspec x y).1 hy
    obtain ⟨_, hz, h₂⟩ := (hspec x z).1 hz
    rcases h₁ with ⟨hry, h₁⟩ | ⟨rfl, h₁⟩
    · rcases h₂ with ⟨hrz, h₂⟩ | ⟨rfl, h₂⟩
      · rcases ZFSet.IsOrdinal.mem_trichotomous ((ZFSet.isOrdinal_toZFSet μ).mem hy)
          ((ZFSet.isOrdinal_toZFSet μ).mem hz) with h | h | h
        · exact (h₂ y h hry).elim
        · exact Subtype.ext h
        · exact (h₁ z h hrz).elim
      · exact (h₂ y hy hry).elim
    · rcases h₂ with ⟨hrz, _⟩ | ⟨rfl, _⟩
      · exact (h₁ z hz hrz).elim
      · rfl
  have hfun : ZFSet.IsFunc η.toZFSet μ.toZFSet g := by
    refine ⟨hsub, fun x hx => ?_⟩
    let x' := ordinalElement hητ ⟨x, hx⟩
    obtain ⟨y, hy⟩ := htot x' hx
    refine ⟨y.val, hy, fun z hz => ?_⟩
    have hzμ := (ZFSet.pair_mem_prod.1 (hsub hz)).2
    let z' := ordinalElement hμτ ⟨z, hzμ⟩
    exact congrArg Subtype.val (huniq x' z' y hz hy)
  refine ⟨g, hg, hfun, fun x y hy hex => ?_⟩
  let x' := ordinalElement hητ x
  obtain ⟨_, _, hle⟩ := (hspec x' (ordinalElement hμτ y)).1 hy
  rcases hle with ⟨h, _⟩ | ⟨_, h⟩
  · exact h
  · obtain ⟨z, hz⟩ := hex
    exact (h (ordinalElement hμτ z) z.property hz).elim

private theorem bounded_ordinal_formula {P : Type} [Finite P] {lam μ η τ : Ordinal.{u}}
    (hp : OrdinalGraphsBounded lam μ) (h0 : 0 < μ) (hη : η < μ) (hμτ : μ < τ)
    (hτ : Order.succ (Order.succ (Order.succ τ)) < lam)
    (p : P → constructibleLevel τ) (φ : membershipLanguage.Formula (P ⊕ Fin 2)) :
    ∃ β < μ, ∀ x : η.toZFSet,
      (∃ y : μ.toZFSet, binaryRealize p φ (ordinalElement (hη.trans hμτ) x)
        (ordinalElement hμτ y)) →
      ∃ y : μ.toZFSet, y.val ∈ β.toZFSet ∧
        binaryRealize p φ (ordinalElement (hη.trans hμτ) x) (ordinalElement hμτ y) := by
  obtain ⟨g, hg, hfun, hcorrect⟩ := graph_of_ordinal_formula h0 (hη.trans hμτ) hμτ hτ p φ
  obtain ⟨β, hβ, hb⟩ := hp η hη g hg hfun
  refine ⟨β, hβ, fun x hex => ?_⟩
  obtain ⟨y, hy, _⟩ := hfun.2 x.val x.property
  have hym := (ZFSet.pair_mem_prod.1 (hfun.1 hy)).2
  exact ⟨⟨y, hym⟩, hb x.val x.property y hym hy, hcorrect x ⟨y, hym⟩ hy hex⟩

private def JointOrdinalIndex {I : Type} {τ : Ordinal.{u}} (α η : Ordinal.{u})
    (g : I → constructibleLevel τ) : Prop :=
  (∀ (i : I) (x : η.toZFSet), ∃! y : constructibleLevel α,
    ZFSet.pair x.val y.val ∈ (g i).val) ∧
  ∀ a : I → constructibleLevel α, ∃ x : η.toZFSet,
    ∀ i, ZFSet.pair x.val (a i).val ∈ (g i).val

private noncomputable def indexedWitnessF {A : Type} {n : ℕ} [Finite A]
    (φ : membershipLanguage.BoundedFormula A (n + 1)) :
    membershipLanguage.Formula ((((A ⊕ Fin n) ⊕ Fin 3) ⊕ Fin 2)) :=
  let I := A ⊕ Fin n
  let j : I ⊕ Fin 3 → (((I ⊕ Fin 3) ⊕ Fin 2) ⊕ I) :=
    Sum.elim Sum.inr (Fin.cases (.inl (.inl (.inr 0)))
      (Fin.cases (.inl (.inl (.inr 1))) (fun _ => .inl (.inr 1))))
  let coords : membershipLanguage.Formula ((((I ⊕ Fin 3) ⊕ Fin 2) ⊕ I)) :=
    Language.Formula.iInf (fun i : I =>
      memF (.inr i) (.inl (.inl (.inr 2))) ⊓
        evalAtF (.inl (.inl (.inl i))) (.inl (.inr 0)) (.inr i))
  (coords ⊓ (witnessAtStageF φ).relabel j).iExs I

private theorem realize_indexedWitnessF {A : Type} [Finite A] {n : ℕ}
    (φ : membershipLanguage.BoundedFormula A (n + 1))
    {α μ τ ξ : Ordinal.{u}} {H : ZFSet.{u}} (hH : IsLevelSequence μ H)
    (hξ : ξ < μ) (hα : α < μ) (hμτ : μ < τ) (hHt : H ∈ constructibleLevel τ)
    (hμt : constructibleLevel μ ∈ constructibleLevel τ)
    (hαt : constructibleLevel α ∈ constructibleLevel τ)
    (g : (A ⊕ Fin n) → constructibleLevel τ) (x : constructibleLevel τ) :
    binaryRealize (Sum.elim g (tuple3 ⟨H, hHt⟩ ⟨constructibleLevel μ, hμt⟩
        ⟨constructibleLevel α, hαt⟩)) (indexedWitnessF φ) x
        ⟨ξ.toZFSet, ordinal_mem_level.2 (hξ.trans hμτ)⟩ ↔
      ∃ a : (A ⊕ Fin n) → constructibleLevel α,
        (∀ i, ZFSet.pair x.val (a i).val ∈ (g i).val) ∧
        ∃ y : constructibleLevel ξ,
          φ.Realize (includeLevel hα.le ∘ a ∘ Sum.inl)
            (Fin.snoc (includeLevel hα.le ∘ a ∘ Sum.inr) (includeLevel hξ.le y)) := by
  let I := A ⊕ Fin n
  let t := constructibleLevel τ
  let p : I ⊕ Fin 3 → t := Sum.elim g
    (tuple3 ⟨H, hHt⟩ ⟨constructibleLevel μ, hμt⟩ ⟨constructibleLevel α, hαt⟩)
  let b : t := ⟨ξ.toZFSet, ordinal_mem_level.2 (hξ.trans hμτ)⟩
  let j : I ⊕ Fin 3 → (((I ⊕ Fin 3) ⊕ Fin 2) ⊕ I) :=
    Sum.elim Sum.inr (Fin.cases (.inl (.inl (.inr 0)))
      (Fin.cases (.inl (.inl (.inr 1))) (fun _ => .inl (.inr 1))))
  let w := Sum.elim p (tuple2 x b)
  have hrel (a : I → constructibleLevel α) :
      (witnessAtStageF φ).Realize ((Sum.elim w (includeLevel (hα.trans hμτ).le ∘ a)) ∘ j) ↔
        ∃ y : constructibleLevel ξ,
          φ.Realize (includeLevel hα.le ∘ a ∘ Sum.inl)
            (Fin.snoc (includeLevel hα.le ∘ a ∘ Sum.inr) (includeLevel hξ.le y)) := by
    let v := includeLevel hα.le ∘ a ∘ Sum.inl
    let vs := includeLevel hα.le ∘ a ∘ Sum.inr
    have hv : ((Sum.elim w (includeLevel (hα.trans hμτ).le ∘ a)) ∘ j) =
        Sum.elim (includeLevel hμτ.le ∘ Sum.elim v vs)
          (tuple3 ⟨H, hHt⟩ ⟨constructibleLevel μ, hμt⟩ b) := by
      funext i
      rcases i with i | i
      · cases i <;> rfl
      · exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j)) i
    rw [hv]
    exact realize_witnessAtStageF φ hH hξ hμτ.le hμt hHt v vs
  change (indexedWitnessF φ).Realize w ↔ _
  simp only [indexedWitnessF, Language.Formula.realize_iExs, Language.Formula.realize_inf,
    Language.Formula.realize_iInf, realize_memF, realize_evalAtF (level_transitive τ),
    Language.Formula.realize_relabel]
  change (∃ a : I → t,
    (∀ i, (a i).val ∈ constructibleLevel α ∧ ZFSet.pair x.val (a i).val ∈ (g i).val) ∧
    (witnessAtStageF φ).Realize ((Sum.elim w a) ∘ j)) ↔ _
  constructor
  · rintro ⟨a, ha, hw⟩
    let a' : I → constructibleLevel α := fun i => ⟨(a i).val, (ha i).1⟩
    exact ⟨a', fun i => (ha i).2, (hrel a').1 hw⟩
  · rintro ⟨a, ha, hw⟩
    exact ⟨includeLevel (hα.trans hμτ).le ∘ a, fun i => ⟨(a i).property, ha i⟩, (hrel a).2 hw⟩

private theorem local_finite {I : Type} [Finite I] {lam : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (g : I → constructibleLevel lam) :
    ∃ δ < lam, ∀ i, (g i).val ∈ constructibleLevel δ := by
  classical
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  obtain ⟨δ, hδ, hg⟩ := local_tuple hlam (g ∘ e.symm)
  exact ⟨δ, hδ, fun i => by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hg (e i)⟩

private def HasOrdinalIndices (lam μ : Ordinal.{u}) : Prop :=
  ∀ α < μ, ∀ (I : Type) [Finite I], ∃ η < μ,
    ∃ g : I → constructibleLevel lam, JointOrdinalIndex α η g

/-
Index the tuples by a small ordinal. For each index with a witness,
take the least level containing one. Boundedness of ordinal graphs
in L_lam gives a common upper bound below μ.
-/

private theorem witnesses_of_internal_data {lam μ : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hμ : Order.IsSuccLimit μ) (hμlam : μ < lam)
    (hseq : ∃ H ∈ constructibleLevel lam, IsLevelSequence μ H)
    (hindex : HasOrdinalIndices lam μ) (hregular : OrdinalGraphsBounded lam μ) :
    BoundedWitnesses μ := by
  classical
  intro α hα A _ n φ
  let I := A ⊕ Fin n
  obtain ⟨H, hHlam, hH⟩ := hseq
  obtain ⟨η, hη, g, hg⟩ := hindex α hα I
  obtain ⟨δ, hδ, hd⟩ := local_finite hlam (fun i : Option I => i.elim ⟨H, hHlam⟩ g)
  let τ := max δ (Order.succ μ)
  have hδτ : δ ≤ τ := le_max_left _ _
  have hμτ : μ < τ := (Order.lt_succ μ).trans_le (le_max_right _ _)
  have hτ : τ < lam := max_lt hδ (hlam.succ_lt hμlam)
  have hHτ : H ∈ constructibleLevel τ := level_mono hδτ (hd none)
  have hμt : constructibleLevel μ ∈ constructibleLevel τ :=
    level_mono (le_max_right _ _) (level_self_mem μ)
  have hαt : constructibleLevel α ∈ constructibleLevel τ :=
    level_mono ((Order.succ_le_of_lt hα).trans hμτ.le) (level_self_mem α)
  let g' : I → constructibleLevel τ := fun i => ⟨(g i).val, level_mono hδτ (hd (some i))⟩
  let p : I ⊕ Fin 3 → constructibleLevel τ :=
    Sum.elim g' (tuple3 ⟨H, hHτ⟩ ⟨constructibleLevel μ, hμt⟩ ⟨constructibleLevel α, hαt⟩)
  have h3 := hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hτ))
  obtain ⟨β, hβ, hb⟩ := bounded_ordinal_formula hregular hμ.bot_lt hη hμτ h3 p (indexedWitnessF φ)
  refine ⟨max α β, max_lt hα hβ, le_max_left _ _, fun v xs hw => ?_⟩
  let a : I → constructibleLevel α := Sum.elim v xs
  obtain ⟨x, hx⟩ := hg.2 a
  let x' := ordinalElement (hη.trans hμτ) x
  obtain ⟨z, hz⟩ := hw
  obtain ⟨ξ, hξ, hzξ⟩ := local_member hμ z.property
  let ξ' : μ.toZFSet := ⟨ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hξ⟩
  have hf : binaryRealize p (indexedWitnessF φ) x' (ordinalElement hμτ ξ') :=
    (realize_indexedWitnessF φ hH hξ hα hμτ hHτ hμt hαt g' x').2
      ⟨a, hx, ⟨z.val, hzξ⟩, hz⟩
  obtain ⟨w, hwβ, hw⟩ := hb x ⟨ξ', hf⟩
  obtain ⟨ν, hνβ, hν⟩ := Ordinal.mem_toZFSet_iff.1 hwβ
  have hνμ := hνβ.trans hβ
  have he : ordinalElement hμτ w =
      (⟨ν.toZFSet, ordinal_mem_level.2 (hνμ.trans hμτ)⟩ : constructibleLevel τ) :=
    Subtype.ext hν.symm
  rw [he] at hw
  obtain ⟨a', ha', y, hy⟩ :=
    (realize_indexedWitnessF φ hH hνμ hα hμτ hHτ hμt hαt g' x').1 hw
  have ha : a' = a := funext fun i => ExistsUnique.unique (hg.1 i x) (ha' i) (hx i)
  rw [ha] at hy
  exact ⟨includeLevel (hνβ.le.trans (le_max_right _ _)) y, hy⟩

private def UniformOrdinalEnumerations (κ μ : Ordinal.{u}) (E : ZFSet.{u}) : Prop :=
  (∀ (δ : μ.toZFSet) (z : κ.toZFSet), ∃! y : μ.toZFSet,
    ZFSet.pair (ZFSet.pair δ.val z.val) y.val ∈ E) ∧
  ∀ (δ : μ.toZFSet) (y : ZFSet.{u}), y ∈ δ.val → ∃ z : κ.toZFSet,
    ZFSet.pair (ZFSet.pair δ.val z.val) y ∈ E

private noncomputable def compressionF : membershipLanguage.Formula (Fin 7 ⊕ Fin 2) :=
  let p (i : Fin 7) : (Fin 7 ⊕ Fin 2) ⊕ Fin 4 := .inl (.inl i)
  let x : (Fin 7 ⊕ Fin 2) ⊕ Fin 4 := .inl (.inr 0)
  let y : (Fin 7 ⊕ Fin 2) ⊕ Fin 4 := .inl (.inr 1)
  let a : (Fin 7 ⊕ Fin 2) ⊕ Fin 4 := .inr 0
  let b : (Fin 7 ⊕ Fin 2) ⊕ Fin 4 := .inr 1
  let d : (Fin 7 ⊕ Fin 2) ⊕ Fin 4 := .inr 2
  let q : (Fin 7 ⊕ Fin 2) ⊕ Fin 4 := .inr 3
  (memF a (p 4) ⊓ (memF b (p 5) ⊓ (memF d (p 6) ⊓
    (evalAtF (p 0) x a ⊓ (evalAtF (p 1) x b ⊓
      (evalAtF (p 2) a d ⊓ (pairF q d b ⊓ evalAtF (p 3) q y))))))).iExs (Fin 4)

private theorem realize_compressionF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (p : Fin 7 → s) (x y : s) :
    binaryRealize p compressionF x y ↔
      ∃ a b d : s, a.val ∈ (p 4).val ∧ b.val ∈ (p 5).val ∧ d.val ∈ (p 6).val ∧
        ZFSet.pair x.val a.val ∈ (p 0).val ∧ ZFSet.pair x.val b.val ∈ (p 1).val ∧
        ZFSet.pair a.val d.val ∈ (p 2).val ∧
        ZFSet.pair (ZFSet.pair d.val b.val) y.val ∈ (p 3).val := by
  simp only [binaryRealize, compressionF, Language.Formula.realize_iExs,
    Language.Formula.realize_inf, realize_memF, realize_evalAtF hs, realize_pairF hs,
    Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨v, ha, hb, hd, hxa, hxb, had, he, hdy⟩
    exact ⟨v 0, v 1, v 2, ha, hb, hd, hxa, hxb, had, he ▸ hdy⟩
  · rintro ⟨a, b, d, ha, hb, hd, hxa, hxb, had, hdy⟩
    let q := ZFSet.pair d.val b.val
    have hqs : q ∈ s := by
      have hq : q ∈ ({q} : ZFSet) := ZFSet.mem_singleton.2 rfl
      have hqp : ({q} : ZFSet) ∈ ZFSet.pair q y.val := by
        rw [ZFSet.pair]
        exact ZFSet.mem_pair.2 (Or.inl rfl)
      exact hs.mem_trans hq (hs.mem_trans hqp (hs.mem_trans hdy (p 3).property))
    let v : Fin 4 → s := Fin.cons a (tuple3 b d ⟨q, hqs⟩)
    exact ⟨v, ha, hb, hd, hxa, hxb, had, rfl, hdy⟩

set_option maxHeartbeats 1000000 in
private theorem regular_of_uniform_enumerations {lam μ κ : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (hμ : Order.IsSuccLimit μ) (hμlam : μ < lam)
    (hcard : IsCardinalAt lam μ) (hκ : κ < μ) (hindex : HasOrdinalIndices lam μ)
    {E : ZFSet.{u}} (hElam : E ∈ constructibleLevel lam) (hE : UniformOrdinalEnumerations κ μ E) :
    OrdinalGraphsBounded lam μ := by
  classical
  intro η hη f hflam hf
  by_contra hbad
  let α := Order.succ (max η κ)
  have hα : α < μ := hμ.succ_lt (max_lt hη hκ)
  have hηα : η < α := (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hκα : κ < α := (le_max_right _ _).trans_lt (Order.lt_succ _)
  obtain ⟨ξ, hξ, g, hg⟩ := hindex α hα (Fin 2)
  let q : Fin 4 → constructibleLevel lam := Fin.cons ⟨E, hElam⟩ (Fin.cons ⟨f, hflam⟩ g)
  obtain ⟨δ, hδ, hq⟩ := local_tuple hlam q
  let τ := max δ (Order.succ μ)
  have hδτ : δ ≤ τ := le_max_left _ _
  have hμτ : μ < τ := (Order.lt_succ μ).trans_le (le_max_right _ _)
  have hτ : τ < lam := max_lt hδ (hlam.succ_lt hμlam)
  have h3 := hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hτ))
  let s := constructibleLevel τ
  let p : Fin 7 → s :=
    Fin.cons ⟨(g 0).val, level_mono hδτ (hq 2)⟩
      (Fin.cons ⟨(g 1).val, level_mono hδτ (hq 3)⟩
        (Fin.cons ⟨f, level_mono hδτ (hq 1)⟩
          (Fin.cons ⟨E, level_mono hδτ (hq 0)⟩
            (tuple3 ⟨η.toZFSet, ordinal_mem_level.2 (hη.trans hμτ)⟩
              ⟨κ.toZFSet, ordinal_mem_level.2 (hκ.trans hμτ)⟩
              ⟨μ.toZFSet, ordinal_mem_level.2 hμτ⟩))))
  let R (z : ξ.toZFSet) (y : μ.toZFSet) :=
    binaryRealize p compressionF (ordinalElement (hξ.trans hμτ) z) (ordinalElement hμτ y)
  have hrel (z : ξ.toZFSet) (y : μ.toZFSet) :
      R z y ↔
        ∃ (a : η.toZFSet) (b : κ.toZFSet) (d : μ.toZFSet),
          ZFSet.pair z.val a.val ∈ (g 0).val ∧ ZFSet.pair z.val b.val ∈ (g 1).val ∧
          ZFSet.pair a.val d.val ∈ f ∧ ZFSet.pair (ZFSet.pair d.val b.val) y.val ∈ E := by
    change binaryRealize p compressionF (ordinalElement (hξ.trans hμτ) z)
      (ordinalElement hμτ y) ↔ _
    rw [realize_compressionF (level_transitive τ)]
    exact ⟨fun ⟨a, b, d, ha, hb, hd, hza, hzb, had, hdy⟩ =>
        ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩, ⟨d.val, hd⟩, hza, hzb, had, hdy⟩,
      fun ⟨a, b, d, hza, hzb, had, hdy⟩ =>
        ⟨ordinalElement (hη.trans hμτ) a, ordinalElement (hκ.trans hμτ) b, ordinalElement hμτ d,
          a.property, b.property, d.property, hza, hzb, had, hdy⟩⟩
  have huniq (z : ξ.toZFSet) (y y' : μ.toZFSet) (hy : R z y) (hy' : R z y') : y = y' := by
    obtain ⟨a, b, d, ha, hb, hd, hy⟩ := (hrel z y).1 hy
    obtain ⟨a', b', d', ha', hb', hd', hy'⟩ := (hrel z y').1 hy'
    have ea := ExistsUnique.unique (hg.1 0 z)
      (y₁ := ordinalElement hηα a) (y₂ := ordinalElement hηα a') ha ha'
    have eb := ExistsUnique.unique (hg.1 1 z)
      (y₁ := ordinalElement hκα b) (y₂ := ordinalElement hκα b') hb hb'
    have ea' : a = a' := Subtype.ext (congrArg (fun v : constructibleLevel α => v.val) ea)
    have eb' : b = b' := Subtype.ext (congrArg (fun v : constructibleLevel α => v.val) eb)
    subst a'
    subst b'
    have ed : d = d' := Subtype.ext (ExistsUnique.unique (hf.2 a.val a.property) hd hd')
    subst d'
    exact ExistsUnique.unique (hE.1 d b) hy hy'
  have hcof (β : Ordinal.{u}) (hβ : β < μ) :
      ∃ a : η.toZFSet, ∃ d : μ.toZFSet, ZFSet.pair a.val d.val ∈ f ∧ d.val ∉ β.toZFSet := by
    by_contra! h
    exact hbad ⟨β, hβ, fun a ha d hd hf' => h ⟨a, ha⟩ ⟨d, hd⟩ hf'⟩
  obtain ⟨F, hF, hfun, hselect⟩ := graph_of_ordinal_formula hμ.bot_lt (hξ.trans hμτ) hμτ h3 p compressionF
  apply hcard ξ hξ
  refine ⟨F, hF, hfun, fun y hy => ?_⟩
  obtain ⟨ν, hν, hye⟩ := Ordinal.mem_toZFSet_iff.1 hy
  obtain ⟨a, d, had, hdn⟩ := hcof (Order.succ ν) (hμ.succ_lt hν)
  obtain ⟨ρ, _, hr⟩ := Ordinal.mem_toZFSet_iff.1 d.property
  have hd : y ∈ d.val := by
    rw [← hye, ← hr, Ordinal.toZFSet_mem_toZFSet_iff]
    exact (Order.lt_succ ν).trans_le (le_of_not_gt (fun h =>
      hdn (hr ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 h)))
  obtain ⟨b, hdy⟩ := hE.2 d y hd
  obtain ⟨z, hz⟩ := hg.2 (tuple2 (ordinalElement hηα a) (ordinalElement hκα b))
  let y' : μ.toZFSet := ⟨y, hy⟩
  have hRy : R z y' := (hrel z y').2 ⟨a, b, d, hz 0, hz 1, had, hdy⟩
  obtain ⟨w, hw, _⟩ := hfun.2 z.val z.property
  have hwμ := (ZFSet.pair_mem_prod.1 (hfun.1 hw)).2
  let w' : μ.toZFSet := ⟨w, hwμ⟩
  have eq := huniq z w' y' (hselect z w' hw ⟨y', hRy⟩) hRy
  have he : w = y := congrArg Subtype.val eq
  exact ⟨z.val, z.property, he ▸ hw⟩

private theorem finite_range_mem_succ {I : Type} [Finite I] {α : Ordinal.{u}}
    (a : I → constructibleLevel α) :
    ZFSet.range (fun i => (a i).val) ∈ constructibleLevel (Order.succ α) := by
  classical
  rw [level_succ]
  let φ : membershipLanguage.Formula (Option I) :=
    (Language.Formula.iInf fun i : I => (eqF none (some i)).not).not
  refine definable_of_finite (fun x hx => ?_) φ a ?_
  · obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hx
    exact (a i).property
  · intro x
    simp only [φ, Language.Formula.realize_not, Language.Formula.realize_iInf, realize_eqF,
      Option.elim, Subtype.ext_iff, ZFSet.mem_range, not_forall, not_not]
    exact exists_congr fun _ => eq_comm

private noncomputable def tupleGraph {I : Type} (key : I → ZFSet.{u}) {α : Ordinal.{u}}
    (a : I → constructibleLevel α) : ZFSet.{u} :=
  ZFSet.range (fun i => ZFSet.pair (key i) (a i).val)

private theorem tupleGraph_mem {I : Type} [Finite I] (key : I → ZFSet.{u})
    {α β : Ordinal.{u}} (hαβ : α ≤ β) (hkey : ∀ i, key i ∈ constructibleLevel β)
    (a : I → constructibleLevel α) :
    tupleGraph key a ∈ constructibleLevel (Order.succ (Order.succ (Order.succ β))) :=
  finite_range_mem_succ (fun i =>
    ⟨ZFSet.pair (key i) (a i).val, pair_mem_succ_succ (hkey i) (level_mono hαβ (a i).property)⟩)

private theorem pair_mem_tupleGraph {I : Type} {key : I → ZFSet.{u}}
    (hk : Function.Injective key) {α : Ordinal.{u}} (a : I → constructibleLevel α)
    (i : I) (y : ZFSet.{u}) :
    ZFSet.pair (key i) y ∈ tupleGraph key a ↔ y = (a i).val := by
  rw [tupleGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨h₁, h₂⟩ := ZFSet.pair_inj.1 h
    rw [hk h₁] at h₂
    exact h₂.symm
  · rintro rfl
    exact ⟨i, rfl⟩

private def uniqueOrDefaultF {P : Type} (φ : membershipLanguage.Formula (P ⊕ Fin 2)) :
    membershipLanguage.Formula ((P ⊕ Unit) ⊕ Fin 2) :=
  let j : P ⊕ Fin 2 → (P ⊕ Unit) ⊕ Fin 2 := Sum.map Sum.inl id
  let k : ((P ⊕ Unit) ⊕ Fin 2) → Option ((P ⊕ Unit) ⊕ Fin 2) :=
    Sum.elim (some ∘ Sum.inl) (Fin.cases (some (.inr 0)) (fun _ => none))
  let ψ := (φ.relabel j) ⊓
    allF (((φ.relabel j).relabel k).imp (eqF none (some (.inr 1))))
  ψ ⊔ (eqF (.inr 1) (.inl (.inr ())) ⊓ (exF (ψ.relabel k)).not)

private theorem realize_uniqueOrDefaultF {P : Type} {s : ZFSet.{u}} (p : P → s)
    (φ : membershipLanguage.Formula (P ⊕ Fin 2)) (e x y : s) :
    binaryRealize (Sum.elim p (fun _ : Unit => e)) (uniqueOrDefaultF φ) x y ↔
      (binaryRealize p φ x y ∧ ∀ z : s, binaryRealize p φ x z → z = y) ∨
        (y = e ∧ ¬ ∃! z : s, binaryRealize p φ x z) := by
  let p' : P ⊕ Unit → s := Sum.elim p (fun _ => e)
  let j : P ⊕ Fin 2 → (P ⊕ Unit) ⊕ Fin 2 := Sum.map Sum.inl id
  let k : ((P ⊕ Unit) ⊕ Fin 2) → Option ((P ⊕ Unit) ⊕ Fin 2) :=
    Sum.elim (some ∘ Sum.inl) (Fin.cases (some (.inr 0)) (fun _ => none))
  let ψ := (φ.relabel j) ⊓
    allF (((φ.relabel j).relabel k).imp (eqF none (some (.inr 1))))
  let v (z : s) := Sum.elim p' (tuple2 x z)
  have h₁ (z : s) : v z ∘ j = Sum.elim p (tuple2 x z) := by
    funext i
    cases i <;> rfl
  have h₂ (z w : s) : ((fun i => i.elim w (v z)) ∘ k) = v w := by
    funext i
    rcases i with _ | i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have hu (z : s) :
      ψ.Realize (v z) ↔ binaryRealize p φ x z ∧
        ∀ w : s, binaryRealize p φ x w → w = z := by
    simp only [ψ, Language.Formula.realize_inf, Language.Formula.realize_relabel, realize_allF,
      Language.Formula.realize_imp, realize_eqF, h₁, h₂]; rfl
  change (ψ ⊔ (eqF (.inr 1) (.inl (.inr ())) ⊓ (exF (ψ.relabel k)).not)).Realize (v y) ↔ _
  simp only [Language.Formula.realize_inf, Language.Formula.realize_sup,
    Language.Formula.realize_not, realize_eqF, realize_exF, Language.Formula.realize_relabel,
    h₂, hu, ExistsUnique]; rfl

private def tupleCoordinateF : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
  memF (.inr 1) (.inl 2) ⊓ exF
    (evalAtF (some (.inl 0)) (some (.inr 0)) none ⊓
      evalAtF none (some (.inl 1)) (some (.inr 1)))

private theorem realize_tupleCoordinateF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (f k d x y : s) :
    binaryRealize (tuple3 f k d) tupleCoordinateF x y ↔
      y.val ∈ d.val ∧ ∃ z : s, ZFSet.pair x.val z.val ∈ f.val ∧
        ZFSet.pair k.val y.val ∈ z.val := by
  simp only [binaryRealize, tupleCoordinateF, Language.Formula.realize_inf, realize_memF,
    realize_exF, realize_evalAtF hs]
  rfl

private def HasSmallLevelSurjections (lam μ : Ordinal.{u}) : Prop :=
  ∀ α < μ, ∃ η < μ, ∃ f ∈ constructibleLevel lam,
    ZFSet.IsFunc η.toZFSet (constructibleLevel α) f ∧
      ∀ y ∈ constructibleLevel α, ∃ x ∈ η.toZFSet, ZFSet.pair x y ∈ f

set_option maxHeartbeats 1500000 in
private theorem indices_of_level_surjections {lam μ : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hμ : Order.IsSuccLimit μ) (hμlam : μ < lam) (hω : Ordinal.omega0 < μ)
    (hsurj : HasSmallLevelSurjections lam μ) :
    HasOrdinalIndices lam μ := by
  classical
  intro α hα I _
  by_cases hz : α = 0
  · subst α
    let e : constructibleLevel lam := ⟨∅, empty_mem_level_of_pos (hμ.bot_lt.trans hμlam)⟩
    by_cases hI : Nonempty I
    · refine ⟨0, hμ.bot_lt, fun _ => e, ?_, ?_⟩
      · intro i x
        exact (ZFSet.notMem_empty _ (by simpa only [Ordinal.toZFSet_zero] using x.property)).elim
      · intro a
        obtain ⟨i⟩ := hI
        exact (ZFSet.notMem_empty _ (by simpa only [level_zero] using (a i).property)).elim
    · have : IsEmpty I := ⟨fun i => hI ⟨i⟩⟩
      refine ⟨1, by simpa only [Nat.cast_one] using (Ordinal.natCast_lt_omega0 1).trans hω, fun _ => e,
        fun i => isEmptyElim i, fun _ => ?_⟩
      exact ⟨⟨(0 : Ordinal).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 zero_lt_one⟩,
        fun i => isEmptyElim i⟩
  have hα0 : 0 < α := pos_iff_ne_zero.2 hz
  let β := max Ordinal.omega0 α
  let σ := Order.succ (Order.succ (Order.succ β))
  have hσ : σ < μ := hμ.succ_lt (hμ.succ_lt (hμ.succ_lt (max_lt hω hα)))
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let K (i : I) : Ordinal.{u} := (e i).val
  let key (i : I) := (K i).toZFSet
  have hklt (i : I) : K i < Ordinal.omega0 := Ordinal.natCast_lt_omega0 _
  have hkey : Function.Injective key := by
    intro i j he
    apply e.injective
    apply Fin.ext
    have h : ((e i).val : Ordinal.{u}) = (e j).val := Ordinal.toZFSet_injective he
    exact Nat.cast_injective h
  obtain ⟨η, hη, f, hflam, hfun, honto⟩ := hsurj σ hσ
  obtain ⟨δ, hδ, hfδ⟩ := local_member hlam hflam
  let τ := max δ (Order.succ μ)
  have hμτ : μ < τ := (Order.lt_succ μ).trans_le (le_max_right _ _)
  have hτ : τ < lam := max_lt hδ (hlam.succ_lt hμlam)
  have h3 := hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hτ))
  let s := constructibleLevel τ
  let f' : s := ⟨f, level_mono (le_max_left _ _) hfδ⟩
  let d : s := ⟨constructibleLevel α,
    level_mono ((Order.succ_le_of_lt hα).trans hμτ.le) (level_self_mem α)⟩
  let empty : s := ⟨∅, empty_mem_level_of_pos (hμ.bot_lt.trans hμτ)⟩
  let p (i : I) : Fin 3 → s :=
    tuple3 f' ⟨key i, ordinal_mem_level.2 ((hklt i).trans (hω.trans hμτ))⟩ d
  let p' (i : I) : Fin 3 ⊕ Unit → s := Sum.elim (p i) (fun _ => empty)
  let g (i : I) : constructibleLevel lam :=
    ⟨relationGraph (p' i) (uniqueOrDefaultF tupleCoordinateF),
      level_mono h3.le (relationGraph_mem (p' i) (uniqueOrDefaultF tupleCoordinateF))⟩
  let R (i : I) := binaryRealize (p i) tupleCoordinateF
  have hrel (i : I) (x y : s) :
      R i x y ↔ y.val ∈ constructibleLevel α ∧
        ∃ z : s, ZFSet.pair x.val z.val ∈ f ∧ ZFSet.pair (key i) y.val ∈ z.val :=
    realize_tupleCoordinateF (level_transitive τ) f' ((p i) 1) d x y
  have hg (i : I) (x y : s) :
      ZFSet.pair x.val y.val ∈ (g i).val ↔
        (R i x y ∧ ∀ z : s, R i x z → z = y) ∨ (y = empty ∧ ¬ ∃! z : s, R i x z) :=
    (pair_mem_relationGraph (p' i) (uniqueOrDefaultF tupleCoordinateF) x y).trans
      (realize_uniqueOrDefaultF (p i) tupleCoordinateF empty x y)
  refine ⟨η, hη, g, ?_, ?_⟩
  · intro i x
    let x' := ordinalElement (hη.trans hμτ) x
    let inc := includeLevel (hα.trans hμτ).le
    by_cases h : ∃! z, R i x' z
    · obtain ⟨y, hy, hy'⟩ := h
      let y' : constructibleLevel α := ⟨y.val, ((hrel i x' y).1 hy).1⟩
      refine ⟨y', (hg i x' y).2 (Or.inl ⟨hy, hy'⟩), fun z hz => ?_⟩
      rcases (hg i x' (inc z)).1 hz with ⟨hz', _⟩ | ⟨_, hn⟩
      · exact Subtype.ext (congrArg (fun v : s => v.val) (hy' (inc z) hz'))
      · exact (hn ⟨y, hy, hy'⟩).elim
    · let y : constructibleLevel α := ⟨∅, empty_mem_level_of_pos hα0⟩
      refine ⟨y, (hg i x' empty).2 (Or.inr ⟨rfl, h⟩), fun z hz => ?_⟩
      rcases (hg i x' (inc z)).1 hz with he | ⟨he, _⟩
      · exact (h ⟨inc z, he⟩).elim
      · exact Subtype.ext (congrArg (fun v : s => v.val) he)
  · intro a
    let code := tupleGraph key a
    have hcode : code ∈ constructibleLevel σ :=
      tupleGraph_mem key (le_max_right _ _) (fun i =>
        ordinal_mem_level.2 ((hklt i).trans_le (le_max_left _ _))) a
    obtain ⟨x, hx, hxc⟩ := honto code hcode
    let x' := ordinalElement (hη.trans hμτ) ⟨x, hx⟩
    let c : s := ⟨code, level_mono (hσ.trans hμτ).le hcode⟩
    refine ⟨⟨x, hx⟩, fun i => ?_⟩
    let y := includeLevel (hα.trans hμτ).le (a i)
    refine (hg i x' y).2 (Or.inl ⟨?_, ?_⟩)
    · exact (hrel i x' y).2 ⟨(a i).property, c, hxc, (pair_mem_tupleGraph hkey a i _).2 rfl⟩
    · intro z hz
      obtain ⟨_, t, ht, hzt⟩ := (hrel i x' z).1 hz
      have he := ExistsUnique.unique (hfun.2 x hx) ht hxc
      rw [he] at hzt
      exact Subtype.ext ((pair_mem_tupleGraph hkey a i _).1 hzt)

private def OrdinalOntoAt (lam η α : Ordinal.{u}) : Prop :=
  ∃ f ∈ constructibleLevel lam, ZFSet.IsFunc η.toZFSet α.toZFSet f ∧
    ∀ y ∈ α.toZFSet, ∃ x ∈ η.toZFSet, ZFSet.pair x y ∈ f

private theorem onto_of_formula {P : Type} [Finite P] {lam η α τ : Ordinal.{u}}
    (hα0 : 0 < α) (hητ : η < τ) (hατ : α < τ)
    (hτ : Order.succ (Order.succ (Order.succ τ)) < lam)
    (p : P → constructibleLevel τ) (φ : membershipLanguage.Formula (P ⊕ Fin 2))
    (hfun : ∀ x : η.toZFSet, ∃! y : α.toZFSet,
      binaryRealize p φ (ordinalElement hητ x) (ordinalElement hατ y))
    (honto : ∀ y : α.toZFSet, ∃ x : η.toZFSet,
      binaryRealize p φ (ordinalElement hητ x) (ordinalElement hατ y)) :
    OrdinalOntoAt lam η α := by
  obtain ⟨g, hg, hgraph, hselect⟩ := graph_of_ordinal_formula hα0 hητ hατ hτ p φ
  refine ⟨g, hg, hgraph, fun y hy => ?_⟩
  let y' : α.toZFSet := ⟨y, hy⟩
  obtain ⟨x, hx⟩ := honto y'
  obtain ⟨z, hz, _⟩ := hgraph.2 x.val x.property
  let z' : α.toZFSet := ⟨z, (ZFSet.pair_mem_prod.1 (hgraph.1 hz)).2⟩
  have he := ExistsUnique.unique (hfun x) (hselect x z' hz ⟨y', hx⟩) hx
  have he' : z = y := congrArg Subtype.val he
  exact ⟨x.val, x.property, he' ▸ hz⟩

private def truncateOrdinalF : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
  (memF (.inr 0) (.inl 0) ⊓ eqF (.inr 0) (.inr 1)) ⊔
    ((memF (.inr 0) (.inl 0)).not ⊓ eqF (.inr 1) (.inl 1))

private theorem ordinal_truncation {lam η α : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hη : η < lam) (hα : α ≤ η) (h0 : 0 < α) : OrdinalOntoAt lam η α := by
  let τ := Order.succ η
  have hητ : η < τ := Order.lt_succ η
  have hατ : α < τ := hα.trans_lt hητ
  have h3 := hlam.succ_lt (hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hη)))
  let p : Fin 2 → constructibleLevel τ := tuple2
    ⟨α.toZFSet, ordinal_mem_level.2 hατ⟩
    ⟨(0 : Ordinal).toZFSet, ordinal_mem_level.2 (h0.trans hατ)⟩
  let zero : α.toZFSet := ⟨(0 : Ordinal).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 h0⟩
  have hrel (x : η.toZFSet) (y : α.toZFSet) :
      binaryRealize p truncateOrdinalF (ordinalElement hητ x) (ordinalElement hατ y) ↔
        (x.val ∈ α.toZFSet ∧ x.val = y.val) ∨
          (x.val ∉ α.toZFSet ∧ y.val = zero.val) := by
    simp only [truncateOrdinalF, binaryRealize, Language.Formula.realize_sup,
      Language.Formula.realize_inf, Language.Formula.realize_not, realize_memF,
      realize_eqF, Subtype.ext_iff]
    rfl
  refine onto_of_formula h0 hητ hατ h3 p truncateOrdinalF (fun x => ?_) (fun y => ?_)
  · by_cases hx : x.val ∈ α.toZFSet
    · refine ⟨⟨x.val, hx⟩, (hrel x _).2 (Or.inl ⟨hx, rfl⟩), fun y hy => ?_⟩
      exact Subtype.ext (((hrel x y).1 hy).elim (fun h => h.2.symm) (fun h => (h.1 hx).elim))
    · refine ⟨zero, (hrel x _).2 (Or.inr ⟨hx, rfl⟩), fun y hy => ?_⟩
      exact Subtype.ext (((hrel x y).1 hy).elim (fun h => (hx h.1).elim) And.right)
  · obtain ⟨β, hβ, he⟩ := Ordinal.mem_toZFSet_iff.1 y.property
    let x : η.toZFSet := ⟨y.val, he ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (hβ.trans_le hα)⟩
    exact ⟨x, (hrel x y).2 (Or.inl ⟨y.property, rfl⟩)⟩

private def compositionF : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
  exF (memF none (some (.inl 2)) ⊓ (evalAtF (some (.inl 0)) (some (.inr 0)) none ⊓
    evalAtF (some (.inl 1)) none (some (.inr 1))))

set_option maxHeartbeats 1000000 in
private theorem ordinal_onto_compose {lam η β α : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hη : η < lam) (hβ : β < lam) (hα : α < lam) (hα0 : 0 < α)
    (hf : OrdinalOntoAt lam η β) (hg : OrdinalOntoAt lam β α) : OrdinalOntoAt lam η α := by
  obtain ⟨f, hflam, hf, hfonto⟩ := hf
  obtain ⟨g, hglam, hg, hgonto⟩ := hg
  obtain ⟨δ, hδ, hd⟩ := local_tuple hlam (tuple2 ⟨f, hflam⟩ ⟨g, hglam⟩)
  let γ := max η (max β α)
  let τ := max δ (Order.succ γ)
  have hγτ : γ < τ := (Order.lt_succ γ).trans_le (le_max_right _ _)
  have hητ : η < τ := (le_max_left _ _).trans_lt hγτ
  have hβτ : β < τ := ((le_max_left β α).trans (le_max_right η _)).trans_lt hγτ
  have hατ : α < τ := ((le_max_right β α).trans (le_max_right η _)).trans_lt hγτ
  have hτ : τ < lam := max_lt hδ (hlam.succ_lt (max_lt hη (max_lt hβ hα)))
  have h3 := hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hτ))
  let p : Fin 3 → constructibleLevel τ := tuple3
    ⟨f, level_mono (le_max_left _ _) (hd 0)⟩ ⟨g, level_mono (le_max_left _ _) (hd 1)⟩
    ⟨β.toZFSet, ordinal_mem_level.2 hβτ⟩
  have hrel (x : η.toZFSet) (y : α.toZFSet) :
      binaryRealize p compositionF (ordinalElement hητ x) (ordinalElement hατ y) ↔
        ∃ z : β.toZFSet, ZFSet.pair x.val z.val ∈ f ∧ ZFSet.pair z.val y.val ∈ g := by
    simp only [binaryRealize, compositionF, realize_exF, Language.Formula.realize_inf,
      realize_memF, realize_evalAtF (level_transitive τ)]
    exact ⟨fun ⟨z, hz, hx, hy⟩ => ⟨⟨z.val, hz⟩, hx, hy⟩,
      fun ⟨z, hx, hy⟩ => ⟨ordinalElement hβτ z, z.property, hx, hy⟩⟩
  refine onto_of_formula hα0 hητ hατ h3 p compositionF (fun x => ?_) (fun y => ?_)
  · obtain ⟨z, hz, _⟩ := hf.2 x.val x.property
    have hzβ := (ZFSet.pair_mem_prod.1 (hf.1 hz)).2
    obtain ⟨y, hy, _⟩ := hg.2 z hzβ
    have hyα := (ZFSet.pair_mem_prod.1 (hg.1 hy)).2
    refine ⟨⟨y, hyα⟩, (hrel x _).2 ⟨⟨z, hzβ⟩, hz, hy⟩, fun w hw => ?_⟩
    obtain ⟨z', hz', hw'⟩ := (hrel x w).1 hw
    have he := ExistsUnique.unique (hf.2 x.val x.property) hz' hz
    rw [he] at hw'
    exact Subtype.ext (ExistsUnique.unique (hg.2 z hzβ) hw' hy)
  · obtain ⟨z, hz, hy⟩ := hgonto y.val y.property
    obtain ⟨x, hx, hxz⟩ := hfonto z hz
    exact ⟨⟨x, hx⟩, (hrel _ y).2 ⟨⟨z, hz⟩, hxz, hy⟩⟩

private theorem successor_cardinal_pointwise_surjections {lam κ μ : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (hμlam : μ < lam) (hκ : κ < μ)
    (hmax : ∀ α, κ < α → α < μ → ¬ IsCardinalAt lam α) :
    ∀ α < μ, 0 < α → OrdinalOntoAt lam κ α := by
  classical
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα h0
    by_cases hακ : α ≤ κ
    · exact ordinal_truncation hlam (hκ.trans hμlam) hακ h0
    have hbad := hmax α (lt_of_not_ge hακ) hα
    simp only [IsCardinalAt, not_forall, not_not] at hbad
    obtain ⟨β, hβα, h⟩ := hbad
    have honto : OrdinalOntoAt lam β α := h
    have hβ0 : 0 < β := by
      by_contra! hn
      obtain rfl := le_antisymm hn (zero_le : 0 ≤ β)
      obtain ⟨f, _, _, hf⟩ := honto
      obtain ⟨x, hx, _⟩ := hf (0 : Ordinal).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.2 h0)
      exact ZFSet.notMem_empty x (by simpa only [Ordinal.toZFSet_zero] using hx)
    have hβ := hβα.trans hα
    exact ordinal_onto_compose hlam (hκ.trans hμlam) (hβ.trans hμlam) (hα.trans hμlam)
      h0 (ih β hβα hβ hβ0) honto

private def guardedOntoF {A : Type} (f k d : A) : membershipLanguage.Formula A :=
  allF ((memF none (some k)).imp (exF
    (memF none (some (some d)) ⊓ (evalAtF (some (some f)) (some none) none ⊓
      allF ((memF none (some (some (some d))) ⊓
        evalAtF (some (some (some f))) (some (some none)) none).imp
        (eqF none (some none))))))) ⊓
  allF ((memF none (some d)).imp (exF
    (memF none (some (some k)) ⊓ evalAtF (some (some f)) none (some none))))

private def CoversIn {s : ZFSet.{u}} (f k d : s) : Prop :=
  (∀ x : s, x.val ∈ k.val → ∃ y : s, y.val ∈ d.val ∧
    ZFSet.pair x.val y.val ∈ f.val ∧
      ∀ z : s, z.val ∈ d.val → ZFSet.pair x.val z.val ∈ f.val → z = y) ∧
  ∀ y : s, y.val ∈ d.val → ∃ x : s, x.val ∈ k.val ∧ ZFSet.pair x.val y.val ∈ f.val

private theorem realize_guardedOntoF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (f k d : A) :
    (guardedOntoF f k d).Realize v ↔ CoversIn (v f) (v k) (v d) := by
  simp only [guardedOntoF, CoversIn, Language.Formula.realize_inf, realize_allF,
    Language.Formula.realize_imp, realize_memF, realize_exF, realize_evalAtF hs, realize_eqF,
    Option.elim, and_imp]

private def earlierOntoF {A : Type} (f k d U W : A) : membershipLanguage.Formula A :=
  memF f U ⊓ (guardedOntoF f k d ⊓ (exF (memF none (some U) ⊓
    (evalAtF (some W) none (some f) ⊓ guardedOntoF none (some k) (some d)))).not)

private def FirstCoverIn {s : ZFSet.{u}} (f k d U W : s) : Prop :=
  f.val ∈ U.val ∧ CoversIn f k d ∧
    ¬ ∃ g : s, g.val ∈ U.val ∧ ZFSet.pair g.val f.val ∈ W.val ∧ CoversIn g k d

private theorem realize_earlierOntoF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (f k d U W : A) :
    (earlierOntoF f k d U W).Realize v ↔ FirstCoverIn (v f) (v k) (v d) (v U) (v W) := by
  simp only [earlierOntoF, FirstCoverIn, Language.Formula.realize_inf,
    Language.Formula.realize_not, realize_memF, realize_guardedOntoF hs, realize_exF,
    realize_evalAtF hs, Option.elim]

private noncomputable def uniformEnumerationsF : membershipLanguage.Formula (Fin 5 ⊕ Fin 2) :=
  let p (i : Fin 5) : (Fin 5 ⊕ Fin 2) ⊕ Fin 3 := .inl (.inl i)
  let x : (Fin 5 ⊕ Fin 2) ⊕ Fin 3 := .inl (.inr 0)
  let y : (Fin 5 ⊕ Fin 2) ⊕ Fin 3 := .inl (.inr 1)
  let d : (Fin 5 ⊕ Fin 2) ⊕ Fin 3 := .inr 0
  let t : (Fin 5 ⊕ Fin 2) ⊕ Fin 3 := .inr 1
  let f : (Fin 5 ⊕ Fin 2) ⊕ Fin 3 := .inr 2
  (pairF x d t ⊓ (memF d (p 0) ⊓ (memF t (p 1) ⊓
    ((eqF d (p 4) ⊓ eqF y (p 4)) ⊔ (memF y d ⊓
      (earlierOntoF f (p 1) d (p 2) (p 3) ⊓ evalAtF f t y)))))).iExs (Fin 3)

private theorem realize_uniformEnumerationsF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (p : Fin 5 → s) (x y : s) :
    binaryRealize p uniformEnumerationsF x y ↔ ∃ d t : s,
      x.val = ZFSet.pair d.val t.val ∧ d.val ∈ (p 0).val ∧ t.val ∈ (p 1).val ∧
        ((d = p 4 ∧ y = p 4) ∨ (y.val ∈ d.val ∧
          ∃ f : s, FirstCoverIn f (p 1) d (p 2) (p 3) ∧
            ZFSet.pair t.val y.val ∈ f.val)) := by
  simp only [binaryRealize, uniformEnumerationsF, Language.Formula.realize_iExs,
    Language.Formula.realize_inf, Language.Formula.realize_sup, realize_pairF hs,
    realize_memF, realize_eqF, realize_earlierOntoF hs, realize_evalAtF hs,
    Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨v, he, hd, ht, h | ⟨hy, hf, hxy⟩⟩
    · exact ⟨v 0, v 1, he, hd, ht, Or.inl h⟩
    · exact ⟨v 0, v 1, he, hd, ht, Or.inr ⟨hy, v 2, hf, hxy⟩⟩
  · rintro ⟨d, t, he, hd, ht, h | ⟨hy, f, hf, hxy⟩⟩
    · exact ⟨tuple3 d t (p 4), he, hd, ht, Or.inl h⟩
    · exact ⟨tuple3 d t f, he, hd, ht, Or.inr ⟨hy, hf, hxy⟩⟩

private theorem cover_of_func {s : ZFSet.{u}} (hs : s.IsTransitive)
    (f k d : s) (hf : ZFSet.IsFunc k.val d.val f.val)
    (ho : ∀ y ∈ d.val, ∃ x ∈ k.val, ZFSet.pair x y ∈ f.val) : CoversIn f k d := by
  constructor
  · intro x hx
    obtain ⟨y, hy, he⟩ := hf.2 x.val hx
    have hyd := (ZFSet.pair_mem_prod.1 (hf.1 hy)).2
    exact ⟨⟨y, hs.mem_trans hyd d.property⟩, hyd, hy, fun z _ hz => Subtype.ext (he z.val hz)⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := ho y.val hy
    exact ⟨⟨x, hs.mem_trans hx k.property⟩, hx, hxy⟩

private theorem unique_first_covers {s : ZFSet.{u}} (hs : s.IsTransitive)
    (k d U W : s)
    (hW : WellFounded (fun a b : U.val => ZFSet.pair a.val b.val ∈ W.val))
    (hlinear : ∀ a b : U.val, a = b ∨ ZFSet.pair a.val b.val ∈ W.val ∨
      ZFSet.pair b.val a.val ∈ W.val)
    (hex : ∃ f : s, f.val ∈ U.val ∧ CoversIn f k d) :
    ∃! f : s, FirstCoverIn f k d U W := by
  let inc (a : U.val) : s := ⟨a.val, hs.mem_trans a.property U.property⟩
  let C : Set U.val := {a | CoversIn (inc a) k d}
  have hn : C.Nonempty := by
    obtain ⟨f, hf, hc⟩ := hex
    exact ⟨⟨f.val, hf⟩, hc⟩
  obtain ⟨f, hf, hmin⟩ := hW.has_min C hn
  refine ⟨inc f, ⟨f.property, hf, ?_⟩, ?_⟩
  · rintro ⟨g, hg, hgf, hgc⟩
    exact hmin ⟨g.val, hg⟩ hgc hgf
  · rintro g ⟨hg, hgc, hgmin⟩
    rcases hlinear ⟨g.val, hg⟩ f with he | hgf | hfg
    · exact Subtype.ext (congrArg (fun a : U.val => a.val) he)
    · exact (hmin ⟨g.val, hg⟩ hgc hgf).elim
    · exact (hgmin ⟨inc f, f.property, hfg, hf⟩).elim

set_option maxHeartbeats 2000000 in
private theorem uniform_enumerations_of_ordered_pool {lam μ κ : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (hμ0 : 0 < μ) (hμlam : μ < lam) (hκ : κ < μ)
    {U W : ZFSet.{u}} (hU : U ∈ constructibleLevel lam) (hWlam : W ∈ constructibleLevel lam)
    (hW : WellFounded (fun a b : U => ZFSet.pair a.val b.val ∈ W))
    (hlinear : ∀ a b : U, a = b ∨ ZFSet.pair a.val b.val ∈ W ∨
      ZFSet.pair b.val a.val ∈ W)
    (hpool : ∀ δ < μ, 0 < δ → ∃ f ∈ U,
      ZFSet.IsFunc κ.toZFSet δ.toZFSet f ∧
        ∀ y ∈ δ.toZFSet, ∃ x ∈ κ.toZFSet, ZFSet.pair x y ∈ f) :
    ∃ E ∈ constructibleLevel lam, UniformOrdinalEnumerations κ μ E := by
  classical
  obtain ⟨σ, hσ, hp⟩ := local_tuple hlam (tuple2 ⟨U, hU⟩ ⟨W, hWlam⟩)
  let τ := max σ (Order.succ (Order.succ μ))
  let s := constructibleLevel τ
  have hμτ : μ < τ := (Order.lt_succ μ).trans_le
    ((Order.le_succ _).trans (le_max_right _ _))
  have hκτ := hκ.trans hμτ
  have hτ : τ < lam := max_lt hσ (hlam.succ_lt (hlam.succ_lt hμlam))
  have h3 := hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hτ))
  let zero : s := ⟨(0 : Ordinal).toZFSet, ordinal_mem_level.2 (hμ0.trans hμτ)⟩
  let k : s := ⟨κ.toZFSet, ordinal_mem_level.2 hκτ⟩
  let U' : s := ⟨U, level_mono (le_max_left _ _) (hp 0)⟩
  let W' : s := ⟨W, level_mono (le_max_left _ _) (hp 1)⟩
  let p : Fin 5 → s := Fin.cons ⟨μ.toZFSet, ordinal_mem_level.2 hμτ⟩
    (Fin.cons k (tuple3 U' W' zero))
  let E := relationGraph p uniformEnumerationsF
  have he (d : μ.toZFSet) (t : κ.toZFSet) (y : s) :
      ZFSet.pair (ZFSet.pair d.val t.val) y.val ∈ E ↔
        ((ordinalElement hμτ d = zero ∧ y = zero) ∨
          (y.val ∈ d.val ∧ ∃ f : s, FirstCoverIn f k (ordinalElement hμτ d) U' W' ∧
            ZFSet.pair t.val y.val ∈ f.val)) := by
    let D := ordinalElement hμτ d
    let T := ordinalElement hκτ t
    have hdμ : d.val ∈ constructibleLevel μ := by
      obtain ⟨ν, hν, he⟩ := Ordinal.mem_toZFSet_iff.1 d.property
      exact he ▸ ordinal_mem_level.2 hν
    let x : s := ⟨ZFSet.pair d.val t.val,
      level_mono (le_max_right _ _) (pair_mem_succ_succ hdμ (ordinalElement hκ t).property)⟩
    have hx := (pair_mem_relationGraph p uniformEnumerationsF x y).trans
      (realize_uniformEnumerationsF (level_transitive τ) p x y)
    refine hx.trans ⟨?_, fun h => ⟨D, T, rfl, d.property, t.property, h⟩⟩
    rintro ⟨d', t', h, _, _, hr⟩
    obtain ⟨hd, ht⟩ := ZFSet.pair_inj.1 h
    have hd' : D = d' := Subtype.ext hd
    have ht' : T = t' := Subtype.ext ht
    rwa [← hd', ← ht'] at hr
  have hfirst (d : μ.toZFSet) (hd : ordinalElement hμτ d ≠ zero) :
      ∃! f : s, FirstCoverIn f k (ordinalElement hμτ d) U' W' := by
    apply unique_first_covers (level_transitive τ) _ _ U' W' hW hlinear
    obtain ⟨δ, hδ, hdδ⟩ := Ordinal.mem_toZFSet_iff.1 d.property
    have hδ0 : 0 < δ := by
      apply pos_iff_ne_zero.2
      rintro rfl
      exact hd (Subtype.ext hdδ.symm)
    obtain ⟨f, hf, hfunc, honto⟩ := hpool δ hδ hδ0
    let f' : s := ⟨f, (level_transitive τ).mem_trans hf U'.property⟩
    refine ⟨f', hf, cover_of_func (level_transitive τ) f' k (ordinalElement hμτ d) ?_ ?_⟩
    · change ZFSet.IsFunc κ.toZFSet d.val f
      rwa [← hdδ]
    · change ∀ y ∈ d.val, ∃ x ∈ κ.toZFSet, ZFSet.pair x y ∈ f
      rwa [← hdδ]
  refine ⟨E, level_mono h3.le (relationGraph_mem p uniformEnumerationsF), ?_, ?_⟩
  · intro d t
    let D := ordinalElement hμτ d
    let T := ordinalElement hκτ t
    by_cases hd : D = zero
    · let z : μ.toZFSet := ⟨zero.val, Ordinal.toZFSet_mem_toZFSet_iff.2 hμ0⟩
      refine ⟨z, (he d t zero).2 (Or.inl ⟨hd, rfl⟩), fun y hy => ?_⟩
      rcases (he d t (ordinalElement hμτ y)).1 hy with ⟨_, hy⟩ | ⟨hy, _⟩
      · exact Subtype.ext (congrArg (fun v : s => v.val) hy)
      · have hz : d.val = ∅ := (congrArg (fun v : s => v.val) hd).trans Ordinal.toZFSet_zero
        exact (ZFSet.notMem_empty _ (hz ▸ hy)).elim
    · obtain ⟨f, hf, hf'⟩ := hfirst d hd
      obtain ⟨y, hy, hty, hy'⟩ := hf.2.1.1 T t.property
      have hyμ := (ZFSet.isOrdinal_toZFSet μ).isTransitive.mem_trans hy d.property
      let z : μ.toZFSet := ⟨y.val, hyμ⟩
      refine ⟨z, (he d t y).2 (Or.inr ⟨hy, f, hf, hty⟩), fun w hw => ?_⟩
      rcases (he d t (ordinalElement hμτ w)).1 hw with ⟨h, _⟩ | ⟨hw, g, hg, htg⟩
      · exact (hd h).elim
      · rw [hf' g hg] at htg
        exact Subtype.ext (congrArg (fun v : s => v.val) (hy' (ordinalElement hμτ w) hw htg))
  · intro d y hy
    let D := ordinalElement hμτ d
    have hd : D ≠ zero := by
      intro h
      have hz : d.val = ∅ := (congrArg (fun v : s => v.val) h).trans Ordinal.toZFSet_zero
      exact ZFSet.notMem_empty y (hz ▸ hy)
    obtain ⟨f, hf, _⟩ := hfirst d hd
    let Y : s := ⟨y, (level_transitive τ).mem_trans hy D.property⟩
    obtain ⟨t, ht, hty⟩ := hf.2.1.2 Y hy
    exact ⟨⟨t.val, ht⟩, (he d ⟨t.val, ht⟩ Y).2 (Or.inr ⟨hy, f, hf, hty⟩)⟩

/-
A single formula recognizing the successor step lets us define
initial segments of the constructible hierarchy inside L_lam.
At a limit the earlier segments agree by uniqueness.
-/

private def UniformDefStep (φ : membershipLanguage.Formula (Fin 2)) : Prop :=
  ∀ (τ : Ordinal.{u}), Order.IsSuccLimit τ → ∀ ξ < τ,
    ∀ (a b : constructibleLevel τ), a.val = constructibleLevel ξ →
      (φ.Realize (tuple2 a b) ↔ b.val = constructibleLevel (Order.succ ξ))

private def pastF {A : Type} (i k : A) : membershipLanguage.Formula A :=
  memF i k ⊔ eqF i k

private def prefixTotalF {A : Type} (f k : A) : membershipLanguage.Formula A :=
  allF ((pastF none (some k)).imp (exF (evalAtF (some (some f)) (some none) none ⊓
    allF ((evalAtF (some (some (some f))) (some (some none)) none).imp (eqF none (some none))))))

private def prefixInitialF {A : Type} (i y z : A) : membershipLanguage.Formula A :=
  (eqF i z).imp (eqF y z)

private noncomputable def prefixStepF {A : Type} (φ : membershipLanguage.Formula (Fin 2))
    (f i y : A) : membershipLanguage.Formula A :=
  let j : A ⊕ Fin 2 := .inr 0
  let a : A ⊕ Fin 2 := .inr 1
  ((memF j (.inl i) ⊓ (succF (.inl i) j ⊓ evalAtF (.inl f) j a)).imp
    (φ.relabel (tuple2 a (.inl y)))).iAlls (Fin 2)

private def prefixUnionF {A : Type} (f i y z : A) : membershipLanguage.Formula A :=
  let noPred := (exF (memF none (some i) ⊓ succF (some i) none)).not
  let oldMem := exF (memF none (some (some i)) ⊓ exF
    (evalAtF (some (some (some f))) (some none) none ⊓ memF (some (some none)) none))
  ((eqF i z).not ⊓ noPred).imp (allF ((memF none (some y)).iff oldMem))

private noncomputable def prefixValidF {A : Type} (φ : membershipLanguage.Formula (Fin 2))
    (f k z : A) : membershipLanguage.Formula A :=
  let i : A ⊕ Fin 2 := .inr 0
  let y : A ⊕ Fin 2 := .inr 1
  prefixTotalF f k ⊓ ((pastF i (.inl k) ⊓ evalAtF (.inl f) i y).imp
    (prefixInitialF i y (.inl z) ⊓ (prefixStepF φ (.inl f) i y ⊓
      prefixUnionF (.inl f) i y (.inl z)))).iAlls (Fin 2)

private def ValidLevelPrefix {s : ZFSet.{u}} (φ : membershipLanguage.Formula (Fin 2))
    (f k z : s) : Prop :=
  (∀ i : s, i.val ∈ k.val ∨ i = k → ∃! y : s, ZFSet.pair i.val y.val ∈ f.val) ∧
  ∀ i y : s, i.val ∈ k.val ∨ i = k → ZFSet.pair i.val y.val ∈ f.val →
    (i = z → y = z) ∧
    (∀ j a : s, j.val ∈ i.val → i.val = insert j.val j.val →
      ZFSet.pair j.val a.val ∈ f.val → φ.Realize (tuple2 a y)) ∧
    (i ≠ z → (∀ j : s, j.val ∈ i.val → i.val ≠ insert j.val j.val) → ∀ b : s,
      b.val ∈ y.val ↔ ∃ j : s, j.val ∈ i.val ∧
        ∃ a : s, ZFSet.pair j.val a.val ∈ f.val ∧ b.val ∈ a.val)

private theorem realize_prefixValidF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (φ : membershipLanguage.Formula (Fin 2)) (f k z : A) :
    (prefixValidF φ f k z).Realize v ↔ ValidLevelPrefix φ (v f) (v k) (v z) := by
  have htuple (a b : s) (r : Fin 2 → s) (h₀ : r 0 = a) (h₁ : r 1 = b) : r = tuple2 a b := by
    funext i
    exact Fin.cases h₀ (fun j => Fin.cases h₁ (fun e => e.elim0) j) i
  simp only [prefixValidF, prefixTotalF, pastF, prefixInitialF, prefixUnionF, prefixStepF,
    ValidLevelPrefix, ExistsUnique, Language.Formula.realize_inf, Language.Formula.realize_sup,
    Language.Formula.realize_iAlls, Language.Formula.realize_imp, Language.Formula.realize_iff,
    Language.Formula.realize_not, realize_allF, realize_exF, realize_memF, realize_eqF,
    realize_evalAtF hs, realize_succF hs, Language.Formula.realize_relabel, Sum.elim_inl,
    Sum.elim_inr, Option.elim, not_exists, not_and, and_imp]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i y hi hy => ?_⟩
    obtain ⟨h0, h1, h2⟩ := h (tuple2 i y) hi hy
    refine ⟨h0, fun j a hj hp ha => ?_, h2⟩
    have hr := h1 (tuple2 j a) hj hp ha
    have he := htuple a y
      ((Sum.elim (Sum.elim v (tuple2 i y)) (tuple2 j a)) ∘
        tuple2 (.inr 1) (.inl (.inr 1))) rfl rfl
    rwa [he] at hr
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun r hi hy => ?_⟩
    obtain ⟨h0, h1, h2⟩ := h (r 0) (r 1) hi hy
    refine ⟨h0, fun w hj hp ha => ?_, h2⟩
    have he := htuple (w 1) (r 1)
      ((Sum.elim (Sum.elim v r) w) ∘ tuple2 (.inr 1) (.inl (.inr 1))) rfl rfl
    rw [he]
    exact h1 (w 0) (w 1) hj hp ha

private noncomputable def rawHistory (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun ξ : Set.Iio α => ZFSet.pair ξ.val.toZFSet (constructibleLevel ξ.val))

private theorem mem_rawHistory {α ξ : Ordinal.{u}} {y : ZFSet.{u}} :
    ZFSet.pair ξ.toZFSet y ∈ rawHistory α ↔ ξ < α ∧ y = constructibleLevel ξ := by
  rw [rawHistory, ZFSet.mem_range]
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨h₁, h₂⟩ := ZFSet.pair_inj.1 h
    have he := Ordinal.toZFSet_injective h₁
    exact ⟨he ▸ i.property, he ▸ h₂.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨ξ, h⟩, rfl⟩

private theorem rawHistory_zero : rawHistory (0 : Ordinal.{u}) = ∅ := by
  apply (ZFSet.eq_empty _).2
  intro w hw
  obtain ⟨i, _⟩ := ZFSet.mem_range.1 hw
  exact (not_lt_of_ge (zero_le : 0 ≤ i.val)) i.property

private theorem rawHistory_succ (α : Ordinal.{u}) : rawHistory (Order.succ α) =
    insert (ZFSet.pair α.toZFSet (constructibleLevel α)) (rawHistory α) := by
  ext w
  simp only [rawHistory, ZFSet.mem_range, ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i.val < Order.succ α := i.property
    rcases (Order.lt_succ_iff.1 hi).lt_or_eq with h | h
    · exact Or.inr ⟨⟨i.val, h⟩, rfl⟩
    · exact Or.inl (by rw [h])
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨⟨α, Order.lt_succ α⟩, rfl⟩
    · exact ⟨⟨i.val, i.property.trans (Order.lt_succ α)⟩, rfl⟩

private theorem insert_mem_next {α : Ordinal.{u}} {a s : ZFSet.{u}}
    (ha : a ∈ constructibleLevel α) (hs : s ∈ constructibleLevel α) :
    insert a s ∈ constructibleLevel (Order.succ α) := by
  rw [level_succ]
  let p : Fin 2 → constructibleLevel α := tuple2 ⟨a, ha⟩ ⟨s, hs⟩
  refine definable_of_finite (fun w hw => ?_) (eqF none (some 0) ⊔ memF none (some 1)) p ?_
  · rcases ZFSet.mem_insert_iff.1 hw with rfl | hw
    · exact ha
    · exact (level_transitive α).mem_trans hw hs
  · intro w
    simp only [Language.Formula.realize_sup, realize_eqF, realize_memF, ZFSet.mem_insert_iff,
      Option.elim, Subtype.ext_iff]
    rfl

private theorem stagePrefix_correct {φ : membershipLanguage.Formula (Fin 2)}
    (hφ : UniformDefStep.{u} φ) {τ k : Ordinal.{u}}
    (hτ : Order.IsSuccLimit τ) (hk : k < τ) (f : constructibleLevel τ)
    (v : constructibleLevel τ) (hv : v.val = k.toZFSet)
    (z : constructibleLevel τ) (hz : z.val = ∅)
    (hf : ValidLevelPrefix φ f v z) : ∀ ξ ≤ k, ∀ (a b : constructibleLevel τ),
      a.val = ξ.toZFSet → ZFSet.pair a.val b.val ∈ f.val → b.val = constructibleLevel ξ := by
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro hξ a b ha hb
    have he : a = z := Subtype.ext (ha.trans (Ordinal.toZFSet_zero.trans hz.symm))
    have hguard : a.val ∈ v.val ∨ a = v := by
      rcases hξ.lt_or_eq with h | h
      · exact Or.inl (by rw [ha, hv]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 h)
      · exact Or.inr (Subtype.ext (ha.trans (h ▸ hv.symm)))
    have hbz := (hf.2 a b hguard hb).1 he
    rwa [hbz, level_zero]
  | add_one ξ ih =>
    rw [← Order.succ_eq_add_one]
    intro hξ a b ha hb
    have hs (ν : Ordinal.{u}) (hν : ν ≤ k) (c : constructibleLevel τ)
        (hc : c.val = ν.toZFSet) : c.val ∈ v.val ∨ c = v := by
      rcases hν.lt_or_eq with h | rfl
      · exact Or.inl (by rw [hc, hv]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 h)
      · exact Or.inr (Subtype.ext (hc.trans hv.symm))
    have hξk := (Order.le_succ ξ).trans hξ
    let j : constructibleLevel τ := ⟨ξ.toZFSet, ordinal_mem_level.2 (hξk.trans_lt hk)⟩
    obtain ⟨x, hx, _⟩ := hf.1 j (hs ξ hξk j rfl)
    have hj : j.val ∈ a.val := ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ ξ)
    have hp : a.val = insert j.val j.val := ha.trans (ordinal_succ_repr ξ)
    exact (hφ τ hτ ξ (hξk.trans_lt hk) x b (ih hξk j x rfl hx)).1
      ((hf.2 a b (hs _ hξ a ha) hb).2.1 j x hj hp hx)
  | limit ξ hξ ih =>
    intro hξk a b ha hb
    have hs (ν : Ordinal.{u}) (hν : ν ≤ k) (c : constructibleLevel τ)
        (hc : c.val = ν.toZFSet) : c.val ∈ v.val ∨ c = v := by
      rcases hν.lt_or_eq with h | rfl
      · exact Or.inl (by rw [hc, hv]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 h)
      · exact Or.inr (Subtype.ext (hc.trans hv.symm))
    have hne : a ≠ z := by
      intro he
      have he' : ξ.toZFSet = (0 : Ordinal).toZFSet :=
        ha.symm.trans ((congrArg (fun x : constructibleLevel τ => x.val) he).trans
          (hz.trans Ordinal.toZFSet_zero.symm))
      exact hξ.bot_lt.ne' (Ordinal.toZFSet_injective he')
    have hpred (j : constructibleLevel τ) (hj : j.val ∈ a.val) :
        a.val ≠ insert j.val j.val := by
      rw [ha] at hj
      obtain ⟨ν, hν, h⟩ := Ordinal.mem_toZFSet_iff.1 hj
      rw [ha, ← h, ← ordinal_succ_repr]
      exact fun he => (hξ.succ_lt hν).ne' (Ordinal.toZFSet_injective he)
    have hrec := (hf.2 a b (hs _ hξk a ha) hb).2.2 hne hpred
    apply ext_in ((level_transitive τ) _ b.property) (level_mono (hξk.trans_lt hk).le)
    intro w
    rw [hrec w, level_limit hξ, ZFSet.mem_iUnion]
    constructor
    · rintro ⟨j, hj, c, hc, hw⟩
      rw [ha] at hj
      obtain ⟨ν, hν, he⟩ := Ordinal.mem_toZFSet_iff.1 hj
      exact ⟨⟨ν, hν⟩, (ih ν hν (hν.le.trans hξk) j c he.symm hc) ▸ hw⟩
    · rintro ⟨ν, hw⟩
      have hνk := ν.property.le.trans hξk
      let j : constructibleLevel τ := ⟨ν.val.toZFSet, ordinal_mem_level.2 (hνk.trans_lt hk)⟩
      obtain ⟨c, hc, _⟩ := hf.1 j (hs _ hνk j rfl)
      exact ⟨j, ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 ν.property,
        c, hc, (ih ν.val ν.property hνk j c rfl hc).symm ▸ hw⟩

set_option maxHeartbeats 1200000 in
private theorem stagePrefix_valid {φ : membershipLanguage.Formula (Fin 2)}
    (hφ : UniformDefStep.{u} φ) {τ k : Ordinal.{u}}
    (hτ : Order.IsSuccLimit τ) (hk : k < τ)
    (hf : rawHistory (Order.succ k) ∈ constructibleLevel τ)
    (v : constructibleLevel τ) (hv : v.val = k.toZFSet)
    (z : constructibleLevel τ) (hz : z.val = ∅) :
    ValidLevelPrefix φ ⟨_, hf⟩ v z := by
  have hlabel (i : constructibleLevel τ) (hi : i.val ∈ v.val ∨ i = v) :
      ∃ ξ ≤ k, i.val = ξ.toZFSet := by
    rcases hi with hi | rfl
    · rw [hv] at hi
      obtain ⟨ξ, hξ, he⟩ := Ordinal.mem_toZFSet_iff.1 hi
      exact ⟨ξ, hξ.le, he.symm⟩
    · exact ⟨k, le_rfl, hv⟩
  let state (ξ : Ordinal.{u}) (hξ : ξ < τ) : constructibleLevel τ :=
    ⟨constructibleLevel ξ, level_mono (Order.succ_le_of_lt hξ) (level_self_mem ξ)⟩
  constructor
  · intro i hi
    obtain ⟨ξ, hξ, he⟩ := hlabel i hi
    refine ⟨state ξ (hξ.trans_lt hk), ?_, fun w hw => ?_⟩
    · change ZFSet.pair i.val (constructibleLevel ξ) ∈ rawHistory (Order.succ k)
      rw [he, mem_rawHistory]
      exact ⟨Order.lt_succ_iff.2 hξ, rfl⟩
    · change ZFSet.pair i.val w.val ∈ rawHistory (Order.succ k) at hw
      rw [he, mem_rawHistory] at hw
      exact Subtype.ext hw.2
  · intro i y hi hy
    obtain ⟨ξ, hξ, he⟩ := hlabel i hi
    change ZFSet.pair i.val y.val ∈ rawHistory (Order.succ k) at hy
    rw [he, mem_rawHistory] at hy
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hξ0 : ξ = 0 := Ordinal.toZFSet_injective
        (he.symm.trans ((congrArg (fun a : constructibleLevel τ => a.val) h).trans
          (hz.trans Ordinal.toZFSet_zero.symm)))
      exact Subtype.ext (hy.2.trans (hξ0.symm ▸ (level_zero.trans hz.symm)))
    · intro j a hj hp ha
      rw [he] at hj hp
      obtain ⟨ν, hν, ej⟩ := Ordinal.mem_toZFSet_iff.1 hj
      have eq := Ordinal.toZFSet_injective (hp.trans (by rw [ordinal_succ_repr, ej]))
      change ZFSet.pair j.val a.val ∈ rawHistory (Order.succ k) at ha
      rw [← ej, mem_rawHistory] at ha
      exact (hφ τ hτ ν ((hν.trans_le hξ).trans hk) a y ha.2).2 (hy.2.trans (congrArg _ eq))
    · intro hn hp w
      have hl : Order.IsSuccLimit ξ := by
        rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with h | ⟨ν, h⟩ | h
        · exact (hn (Subtype.ext (he.trans (h.symm ▸ (Ordinal.toZFSet_zero.trans hz.symm))))).elim
        · subst ξ
          let j : constructibleLevel τ :=
            ⟨ν.toZFSet, ordinal_mem_level.2 (((Order.lt_succ ν).trans_le hξ).trans hk)⟩
          exact (hp j (he ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ ν))
            (he.trans (ordinal_succ_repr ν))).elim
        · exact h
      rw [hy.2, level_limit hl, ZFSet.mem_iUnion]
      constructor
      · rintro ⟨ν, hw⟩
        have hν : ν.val < ξ := ν.property
        have hντ := (hν.trans_le hξ).trans hk
        let j : constructibleLevel τ := ⟨ν.val.toZFSet, ordinal_mem_level.2 hντ⟩
        exact ⟨j, he ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 ν.property, state ν.val hντ,
          mem_rawHistory.2 ⟨Order.lt_succ_iff.2 (ν.property.le.trans hξ), rfl⟩, hw⟩
      · rintro ⟨j, hj, a, ha, hw⟩
        rw [he] at hj
        obtain ⟨ν, hν, ej⟩ := Ordinal.mem_toZFSet_iff.1 hj
        change ZFSet.pair j.val a.val ∈ rawHistory (Order.succ k) at ha
        rw [← ej, mem_rawHistory] at ha
        exact ⟨⟨ν, hν⟩, ha.2 ▸ hw⟩

private noncomputable def historyLookupF (φ : membershipLanguage.Formula (Fin 2)) :
    membershipLanguage.Formula (Unit ⊕ Fin 2) :=
  (ordinalF.relabel (fun _ => .inr 0)) ⊓ exF
    (prefixValidF φ none (some (.inr 0)) (some (.inl ())) ⊓
      evalAtF none (some (.inr 0)) (some (.inr 1)))

private theorem realize_historyLookupF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (φ : membershipLanguage.Formula (Fin 2)) (z x y : s) :
    binaryRealize (fun _ : Unit => z) (historyLookupF φ) x y ↔
      x.val.IsOrdinal ∧ ∃ f : s, ValidLevelPrefix φ f x z ∧ ZFSet.pair x.val y.val ∈ f.val := by
  simp only [binaryRealize, historyLookupF, Language.Formula.realize_inf,
    Language.Formula.realize_relabel, realize_ordinalF hs, realize_exF,
    realize_prefixValidF hs, realize_evalAtF hs]
  rfl

private def historyBound (α : Ordinal.{u}) : Ordinal.{u} :=
  Order.succ (Order.succ (Order.succ α))

private theorem historyBound_lt {α β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) (hα : α < β) :
    historyBound α < β := hβ.succ_lt (hβ.succ_lt (hβ.succ_lt hα))

private theorem rawHistory_mem {φ : membershipLanguage.Formula (Fin 2)}
    (hφ : UniformDefStep.{u} φ) (α : Ordinal.{u}) :
    rawHistory α ∈ constructibleLevel (historyBound α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [rawHistory_zero]
    exact empty_mem_level_of_pos ((Order.lt_succ _).trans_le
      ((Order.le_succ _).trans (Order.le_succ _)))
  | add_one α ih =>
    rw [← Order.succ_eq_add_one, rawHistory_succ]
    have hα : α < Order.succ α := Order.lt_succ _
    have hp := pair_mem_succ_succ (ordinal_mem_level.2 hα) (level_self_mem α)
    exact insert_mem_next hp ih
  | limit α hα ih =>
    let s := constructibleLevel α
    let z : s := ⟨∅, empty_mem_level_of_pos hα.bot_lt⟩
    let p := fun _ : Unit => z
    let G := relationGraph p (historyLookupF φ)
    have hG : G = rawHistory α := by
      ext w
      constructor
      · intro hw
        obtain ⟨_, a, rfl, hr⟩ := ZFSet.mem_sep.1 hw
        have hr' : binaryRealize p (historyLookupF φ) (a 0) (a 1) := by
          change (historyLookupF φ).Realize (Sum.elim p (tuple2 (a 0) (a 1)))
          have he : tuple2 (a 0) (a 1) = a := by
            funext i
            exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
          rwa [he]
        obtain ⟨ho, f, hf, hxy⟩ := (realize_historyLookupF (level_transitive α) φ z _ _).1 hr'
        let ξ := (a 0).val.rank
        have hξ : ξ < α := rank_lt_of_mem_level (a 0).property
        have hx : (a 0).val = ξ.toZFSet := ho.toZFSet_rank_eq.symm
        have hy := stagePrefix_correct hφ hα hξ f (a 0) hx z rfl hf ξ le_rfl (a 0) (a 1) hx hxy
        rw [hx]
        exact mem_rawHistory.2 ⟨hξ, hy⟩
      · intro hw
        obtain ⟨ξ, rfl⟩ := ZFSet.mem_range.1 hw
        let x : s := ⟨ξ.val.toZFSet, ordinal_mem_level.2 ξ.property⟩
        let y : s := ⟨constructibleLevel ξ.val,
          level_mono (Order.succ_le_of_lt ξ.property) (level_self_mem ξ.val)⟩
        let β := Order.succ ξ.val
        have hβ : β < α := hα.succ_lt ξ.property
        have hf : rawHistory β ∈ s := level_mono (historyBound_lt hα hβ).le (ih β hβ)
        have hv := stagePrefix_valid hφ hα ξ.property hf x rfl z rfl
        refine (pair_mem_relationGraph p (historyLookupF φ) x y).2
          ((realize_historyLookupF (level_transitive α) φ z x y).2 ?_)
        exact ⟨ZFSet.isOrdinal_toZFSet _, ⟨rawHistory β, hf⟩, hv,
          mem_rawHistory.2 ⟨Order.lt_succ _, rfl⟩⟩
    exact hG ▸ relationGraph_mem p (historyLookupF φ)

private theorem sequence_of_uniform_Def {lam μ : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (hμlam : μ < lam)
    {φ : membershipLanguage.Formula (Fin 2)} (hφ : UniformDefStep.{u} φ) :
    ∃ H ∈ constructibleLevel lam, IsLevelSequence μ H :=
  ⟨rawHistory μ, level_mono (historyBound_lt hlam hμlam).le (rawHistory_mem hφ μ),
    fun _ hξ _ => ⟨fun h => (mem_rawHistory.1 h).2, fun h => mem_rawHistory.2 ⟨hξ, h⟩⟩⟩

private noncomputable def assignmentKey {n : ℕ} (i : Fin n) : ZFSet.{u} :=
  (↑i.val : Ordinal.{u}).toZFSet

private theorem assignmentKey_injective (n : ℕ) : Function.Injective (assignmentKey.{u} (n := n)) := by
  intro i j he
  apply Fin.ext
  have h : (i.val : Ordinal.{u}) = j.val := Ordinal.toZFSet_injective he
  exact Nat.cast_injective h

private theorem assignmentKey_lt {n : ℕ} (i : Fin n) :
    (i.val : Ordinal.{u}) < (n : Ordinal.{u}) := by exact_mod_cast i.isLt

private theorem assignmentGraph_mem {α : Ordinal.{u}} {n : ℕ} (a : Fin n → constructibleLevel α) :
    tupleGraph assignmentKey a ∈ constructibleLevel (historyBound (max (n : Ordinal.{u}) α)) :=
  tupleGraph_mem assignmentKey (le_max_right _ _) (fun i => ordinal_mem_level.2
    ((assignmentKey_lt i).trans_le (le_max_left _ _))) a

private noncomputable def assignmentTableF {n : ℕ} (φ : membershipLanguage.Formula (Fin n)) :
    membershipLanguage.Formula (Option (Option (Fin n))) :=
  let t : Option (Option (Fin n)) ⊕ Fin n := .inl none
  let d : Option (Option (Fin n)) ⊕ Fin n := .inl (some none)
  let key (i : Fin n) : Option (Option (Fin n)) ⊕ Fin n := .inl (some (some i))
  let everyEntry := allF ((memF none (some t)).imp
    (Language.Formula.iInf (fun i : Fin n => (pairF none (some (key i)) (some (.inr i))).not)).not)
  ((Language.Formula.iInf fun i : Fin n => memF (.inr i) d ⊓ evalAtF t (key i) (.inr i)) ⊓
    (everyEntry ⊓ (relativizeF φ).relabel (fun j => j.elim d Sum.inr))).iExs (Fin n)

private theorem realize_assignmentTableF {n : ℕ} (φ : membershipLanguage.Formula (Fin n))
    {α τ : Ordinal.{u}} (hατ : α < τ) (hnτ : (n : Ordinal.{u}) ≤ τ)
    (t : constructibleLevel τ) :
    (assignmentTableF φ).Realize (fun i => i.elim t (fun j => j.elim
      ⟨constructibleLevel α, level_mono (Order.succ_le_of_lt hατ) (level_self_mem α)⟩
      (fun k => ⟨assignmentKey k, ordinal_mem_level.2
        ((assignmentKey_lt k).trans_le hnτ)⟩))) ↔
      ∃ a : Fin n → constructibleLevel α, t.val = tupleGraph assignmentKey a ∧ φ.Realize a := by
  let s := constructibleLevel τ
  let d : s := ⟨constructibleLevel α, level_mono (Order.succ_le_of_lt hατ) (level_self_mem α)⟩
  let key (i : Fin n) : s := ⟨assignmentKey i, ordinal_mem_level.2
    ((assignmentKey_lt i).trans_le hnτ)⟩
  let p (i : Option (Option (Fin n))) := i.elim t (fun j => j.elim d key)
  let env (a : Fin n → s) : Option (Fin n) → s :=
    Sum.elim p a ∘ fun j => j.elim (.inl (some none)) Sum.inr
  have hr (a : Fin n → s) (ha : ∀ i, (a i).val ∈ constructibleLevel α) :
      (relativizeF φ).Realize (env a) ↔
        φ.Realize (fun i => (⟨(a i).val, ha i⟩ : constructibleLevel α)) :=
    (show env a = (fun i => i.elim d a) by funext i; cases i <;> rfl) ▸
      realize_relativizeF φ d.property (level_mono hατ.le) (fun i => ⟨(a i).val, ha i⟩)
  change (assignmentTableF φ).Realize p ↔ _
  simp only [assignmentTableF, Language.Formula.realize_iExs, Language.Formula.realize_iInf,
    Language.Formula.realize_inf, Language.Formula.realize_imp, Language.Formula.realize_not,
    realize_allF, realize_memF, realize_evalAtF (level_transitive τ),
    realize_pairF (level_transitive τ), Language.Formula.realize_relabel, not_forall, not_not,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨a, ha, ht, hφ⟩
    let a' (i : Fin n) : constructibleLevel α := ⟨(a i).val, (ha i).1⟩
    refine ⟨a', ?_, (hr a (fun i => (ha i).1)).1 hφ⟩
    ext w
    constructor
    · intro hw
      let w' : s := ⟨w, (level_transitive τ).mem_trans hw t.property⟩
      obtain ⟨i, he⟩ := ht w' hw
      exact ZFSet.mem_range.2 ⟨i, he.symm⟩
    · intro hw
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hw
      exact (ha i).2
  · rintro ⟨a, ht, hφ⟩
    let a' (i : Fin n) : s := includeLevel hατ.le (a i)
    refine ⟨a', fun i => ⟨(a i).property, ?_⟩, ?_, (hr a' (fun i => (a i).property)).2 hφ⟩
    · change ZFSet.pair (assignmentKey i) (a i).val ∈ t.val
      exact ht ▸ ZFSet.mem_range.2 ⟨i, rfl⟩
    · intro w hw
      change w.val ∈ t.val at hw
      rw [ht] at hw
      obtain ⟨i, he⟩ := ZFSet.mem_range.1 hw
      exact ⟨i, he.symm⟩

private noncomputable def assignmentTruthTable (α : Ordinal.{u}) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n)) : ZFSet.{u} :=
  (constructibleLevel (historyBound (max (n : Ordinal.{u}) α))).sep (fun t =>
    ∃ a : Fin n → constructibleLevel α, t = tupleGraph assignmentKey a ∧ φ.Realize a)

private theorem assignmentTruthTable_mem (α : Ordinal.{u}) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n)) :
    assignmentTruthTable α φ ∈ constructibleLevel (Order.succ (historyBound (max (n : Ordinal.{u}) α))) := by
  let β := max (n : Ordinal.{u}) α
  let τ := historyBound β
  have hβτ : β < τ := (Order.lt_succ β).trans_le ((Order.le_succ _).trans (Order.le_succ _))
  have hατ : α < τ := (le_max_right _ _).trans_lt hβτ
  have hnτ : (n : Ordinal.{u}) ≤ τ := (le_max_left _ _).trans hβτ.le
  let p : Option (Fin n) → constructibleLevel τ := fun i => i.elim
    ⟨constructibleLevel α, level_mono (Order.succ_le_of_lt hατ) (level_self_mem α)⟩
    (fun k => ⟨assignmentKey k, ordinal_mem_level.2
      ((assignmentKey_lt k).trans_le hnτ)⟩)
  change assignmentTruthTable α φ ∈ constructibleLevel (Order.succ τ)
  rw [level_succ]
  refine definable_of_finite (fun _ h => (ZFSet.mem_sep.1 h).1) (assignmentTableF φ) p ?_
  intro t
  rw [assignmentTruthTable, ZFSet.mem_sep]
  exact ⟨fun h => (realize_assignmentTableF φ hατ hnτ t).2 h.2,
    fun h => ⟨t.property, (realize_assignmentTableF φ hατ hnτ t).1 h⟩⟩

private theorem mem_assignmentTruthTable {α : Ordinal.{u}} {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n)) (a : Fin n → constructibleLevel α) :
    tupleGraph assignmentKey a ∈ assignmentTruthTable α φ ↔ φ.Realize a := by
  rw [assignmentTruthTable, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, b, he, hφ⟩
    have hab : a = b := by
      funext i
      apply Subtype.ext
      apply (pair_mem_tupleGraph (assignmentKey_injective n) b i _).1
      rw [← he]
      exact (pair_mem_tupleGraph (assignmentKey_injective n) a i _).2 rfl
    exact hab.symm ▸ hφ
  · intro hφ
    exact ⟨assignmentGraph_mem a, a, rfl, hφ⟩

private def graphTypedF {A : Type} (f d r : A) : membershipLanguage.Formula A :=
  allF ((memF none (some f)).imp (exF (memF none (some (some d)) ⊓
    exF (memF none (some (some (some r))) ⊓ pairF (some (some none)) (some none) none))))

private def funcF {A : Type} (f d r : A) : membershipLanguage.Formula A :=
  graphTypedF f d r ⊓ allF ((memF none (some d)).imp
    (exF (evalAtF (some (some f)) (some none) none ⊓
      allF ((evalAtF (some (some (some f))) (some (some none)) none).imp (eqF none (some none))))))

private theorem realize_funcF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive) (v : A → s)
    (f d r : A) : (funcF f d r).Realize v ↔ ZFSet.IsFunc (v d).val (v r).val (v f).val := by
  simp only [funcF, graphTypedF, Language.Formula.realize_inf, realize_allF,
    Language.Formula.realize_imp, realize_memF, realize_exF, realize_evalAtF hs,
    realize_pairF hs, realize_eqF, Option.elim]
  constructor
  · rintro ⟨hp, hfun⟩
    refine ⟨fun t ht => ?_, fun x hx => ?_⟩
    · obtain ⟨a, ha, b, hb, h⟩ := hp ⟨t, hs.mem_trans ht (v f).property⟩ ht
      exact ZFSet.mem_prod.2 ⟨a.val, ha, b.val, hb, h⟩
    · obtain ⟨y, hy, hy'⟩ := hfun ⟨x, hs.mem_trans hx (v d).property⟩ hx
      refine ⟨y.val, hy, fun z hz => ?_⟩
      have hpz : z ∈ s := by
        obtain ⟨a, _, b, hb, he⟩ := hp ⟨_, hs.mem_trans hz (v f).property⟩ hz
        exact (ZFSet.pair_inj.1 he).2.symm ▸ hs.mem_trans hb (v r).property
      exact congrArg (fun w : s => w.val) (hy' ⟨z, hpz⟩ hz)
  · intro hf
    refine ⟨fun t ht => ?_, fun x hx => ?_⟩
    · obtain ⟨a, ha, b, hb, h⟩ := ZFSet.mem_prod.1 (hf.1 ht)
      exact ⟨⟨a, hs.mem_trans ha (v d).property⟩, ha,
        ⟨b, hs.mem_trans hb (v r).property⟩, hb, h⟩
    · obtain ⟨y, hy, hy'⟩ := hf.2 x.val hx
      have hyr := (ZFSet.pair_mem_prod.1 (hf.1 hy)).2
      exact ⟨⟨y, hs.mem_trans hyr (v r).property⟩, hy, fun w hw => Subtype.ext (hy' w.val hw)⟩

private theorem mem_finite_ordinal_iff {n : ℕ} {x : ZFSet.{u}} :
    x ∈ (n : Ordinal.{u}).toZFSet ↔ ∃ i : Fin n, x = assignmentKey i := by
  constructor
  · intro hx
    obtain ⟨ξ, hξ, he⟩ := Ordinal.mem_toZFSet_iff.1 hx
    have hω := hξ.trans (Ordinal.natCast_lt_omega0 _)
    obtain ⟨i, rfl⟩ := Ordinal.lt_omega0.1 hω
    exact ⟨⟨i, by exact_mod_cast hξ⟩, he.symm⟩
  · rintro ⟨i, rfl⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (by exact_mod_cast i.isLt)

private theorem assignmentGraph_iff_func {α : Ordinal.{u}} {n : ℕ} {f : ZFSet.{u}} :
    ZFSet.IsFunc (n : Ordinal.{u}).toZFSet (constructibleLevel α) f ↔
      ∃ a : Fin n → constructibleLevel α, f = tupleGraph assignmentKey a := by
  classical
  constructor
  · intro hf
    have h (i : Fin n) : ∃! y, ZFSet.pair (assignmentKey i) y ∈ f :=
      hf.2 _ (mem_finite_ordinal_iff.2 ⟨i, rfl⟩)
    choose a ha hu using h
    let a' (i : Fin n) : constructibleLevel α := ⟨a i, (ZFSet.pair_mem_prod.1 (hf.1 (ha i))).2⟩
    refine ⟨a', ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.1 (hf.1 ht)
      obtain ⟨i, rfl⟩ := mem_finite_ordinal_iff.1 hx
      exact (pair_mem_tupleGraph (assignmentKey_injective n) a' i y).2
        (hu i y ht)
    · intro ht
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 ht
      exact ha i
  · rintro ⟨a, rfl⟩
    refine ⟨fun t ht => ?_, fun x hx => ?_⟩
    · obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 ht
      exact ZFSet.pair_mem_prod.2 ⟨mem_finite_ordinal_iff.2 ⟨i, rfl⟩, (a i).property⟩
    · obtain ⟨i, rfl⟩ := mem_finite_ordinal_iff.1 hx
      exact ⟨(a i).val, (pair_mem_tupleGraph (assignmentKey_injective n) a i _).2 rfl,
        fun y hy => (pair_mem_tupleGraph (assignmentKey_injective n) a i y).1 hy⟩

private def termIndex {m n : ℕ} : membershipLanguage.Term (Fin m ⊕ Fin n) → Fin (m + n)
  | .var i => finSumFinEquiv i
  | .func f _ => nomatch f

private def stageFormula {m n : ℕ} (φ : membershipLanguage.BoundedFormula (Fin m) n) :
    membershipLanguage.Formula (Fin (m + n)) := φ.toFormula.relabel finSumFinEquiv

private theorem realize_stageFormula {s : ZFSet.{u}} {m n : ℕ}
    (φ : membershipLanguage.BoundedFormula (Fin m) n) (a : Fin (m + n) → s) :
    (stageFormula φ).Realize a ↔ φ.Realize (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd m) := by
  simp [stageFormula, Language.Formula.realize_relabel, Language.BoundedFormula.realize_toFormula,
    Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private theorem termIndex_spec {s : ZFSet.{u}} {m n : ℕ}
    (t : membershipLanguage.Term (Fin m ⊕ Fin n)) (a : Fin (m + n) → s) :
    t.realize (Sum.elim (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd m)) = a (termIndex t) := by
  cases t with
  | func f ts => nomatch f
  | var i => cases i <;> simp [termIndex, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private theorem realize_stageFormula_all {s : ZFSet.{u}} {m n : ℕ}
    (φ : membershipLanguage.BoundedFormula (Fin m) (n + 1)) (a : Fin (m + n) → s) :
    (stageFormula φ.all).Realize a ↔ ∀ z : s, (stageFormula φ).Realize (Fin.snoc a z) := by
  rw [realize_stageFormula, Language.BoundedFormula.realize_all]
  apply forall_congr'
  intro z
  rw [realize_stageFormula]
  let az : Fin (m + n + 1) → s := Fin.snoc a z
  let addm : Fin (n + 1) → Fin (m + n + 1) := Fin.natAdd m
  let tail : Fin (n + 1) → s := Fin.snoc (a ∘ Fin.natAdd m) z
  have hleft : az ∘ Fin.castAdd (n + 1) = a ∘ Fin.castAdd n := by
    funext i
    change az (Fin.castAdd (n + 1) i) = a (Fin.castAdd n i)
    rw [show Fin.castAdd (n + 1) i = (Fin.castAdd n i).castSucc from Fin.ext rfl]
    simp only [az, Fin.snoc_castSucc]
  have hright : az ∘ addm = tail := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change az (addm (Fin.last n)) = tail (Fin.last n)
      rw [show addm (Fin.last n) = Fin.last (m + n) from Fin.ext rfl]
      simp only [az, tail, Fin.snoc_last]
    · change az (addm j.castSucc) = tail j.castSucc
      rw [show addm j.castSucc = (Fin.natAdd m j).castSucc from Fin.ext rfl]
      simp only [az, tail, Fin.snoc_castSucc, Function.comp_apply]
  change φ.Realize _ tail ↔ φ.Realize (az ∘ Fin.castAdd (n + 1)) (az ∘ addm)
  rw [hleft, hright]

private theorem assignmentTruthTable_mem_limit {α τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hω : Ordinal.omega0 ≤ τ) (hα : α < τ) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n)) :
    assignmentTruthTable α φ ∈ constructibleLevel τ :=
  level_mono (hτ.succ_lt (historyBound_lt hτ (max_lt ((Ordinal.natCast_lt_omega0 n).trans_le hω) hα))).le (assignmentTruthTable_mem α φ)

private noncomputable def numeral (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

private noncomputable def satRecord (n tag : ℕ) (table payload : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (numeral n) (ZFSet.pair (numeral tag) (ZFSet.pair table payload))

private noncomputable def satisfactionTree (α : Ordinal.{u}) {m : ℕ} :
    ∀ {n}, membershipLanguage.BoundedFormula (Fin m) n → ZFSet.{u}
  | n, .falsum => satRecord (m + n) 0 (assignmentTruthTable α (stageFormula (m := m) (n := n) .falsum)) ∅
  | n, .equal a b => satRecord (m + n) 1 (assignmentTruthTable α (stageFormula (.equal a b)))
      (ZFSet.pair (assignmentKey (termIndex a)) (assignmentKey (termIndex b)))
  | n, .rel .mem ts => satRecord (m + n) 2 (assignmentTruthTable α (stageFormula (.rel .mem ts)))
      (ZFSet.pair (assignmentKey (termIndex (ts 0))) (assignmentKey (termIndex (ts 1))))
  | n, .imp a b => satRecord (m + n) 3 (assignmentTruthTable α (stageFormula (.imp a b)))
      (ZFSet.pair (satisfactionTree α a) (satisfactionTree α b))
  | n, .all a => satRecord (m + n) 4 (assignmentTruthTable α (stageFormula (.all a)))
      (satisfactionTree α a)

private theorem ordered_pair_mem_level {τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    {a b : ZFSet.{u}} (ha : a ∈ constructibleLevel τ) (hb : b ∈ constructibleLevel τ) :
    ZFSet.pair a b ∈ constructibleLevel τ :=
  pair_mem_level hτ (by simpa only [ZFSet.pair_eq_singleton] using pair_mem_level hτ ha ha)
    (pair_mem_level hτ ha hb)

private theorem satRecord_mem {τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hω : Ordinal.omega0 ≤ τ) (n tag : ℕ) {T P : ZFSet.{u}}
    (hT : T ∈ constructibleLevel τ) (hP : P ∈ constructibleLevel τ) :
    satRecord n tag T P ∈ constructibleLevel τ :=
  ordered_pair_mem_level hτ (ordinal_mem_level.2 ((Ordinal.natCast_lt_omega0 n).trans_le hω))
    (ordered_pair_mem_level hτ (ordinal_mem_level.2 ((Ordinal.natCast_lt_omega0 tag).trans_le hω))
      (ordered_pair_mem_level hτ hT hP))

private theorem satisfactionTree_mem {α τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hω : Ordinal.omega0 ≤ τ) (hα : α < τ) {m n : ℕ}
    (φ : membershipLanguage.BoundedFormula (Fin m) n) :
    satisfactionTree α φ ∈ constructibleLevel τ := by
  have hkey {k : ℕ} (i : Fin k) : assignmentKey i ∈ constructibleLevel τ :=
    ordinal_mem_level.2 ((Ordinal.natCast_lt_omega0 i.val).trans_le hω)
  induction φ with
  | falsum =>
    rw [satisfactionTree]
    exact satRecord_mem hτ hω _ _ (assignmentTruthTable_mem_limit hτ hω hα _)
      (empty_mem_level_of_pos hτ.bot_lt)
  | equal a b =>
    rw [satisfactionTree]
    exact satRecord_mem hτ hω _ _ (assignmentTruthTable_mem_limit hτ hω hα _)
      (ordered_pair_mem_level hτ (hkey (termIndex a)) (hkey (termIndex b)))
  | rel R ts =>
    change MembershipSymbol _ at R
    cases R
    rw [satisfactionTree]
    exact satRecord_mem hτ hω _ _ (assignmentTruthTable_mem_limit hτ hω hα _)
      (ordered_pair_mem_level hτ (hkey (termIndex (ts 0))) (hkey (termIndex (ts 1))))
  | imp a b ha hb =>
    rw [satisfactionTree]
    exact satRecord_mem hτ hω _ _ (assignmentTruthTable_mem_limit hτ hω hα _)
      (ordered_pair_mem_level hτ ha hb)
  | all a ha =>
    rw [satisfactionTree]
    exact satRecord_mem hτ hω _ _ (assignmentTruthTable_mem_limit hτ hω hα _) ha

private def zeroF {A : Type} (a : A) : membershipLanguage.Formula A :=
  allF (memF none (some a)).not

private theorem realize_zeroF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (a : A) : (zeroF a).Realize v ↔ (v a).val = ∅ := by
  simp only [zeroF, realize_allF, Language.Formula.realize_not, realize_memF, Option.elim]
  constructor
  · intro h
    ext x
    simp only [ZFSet.notMem_empty, iff_false]
    exact fun hx => h ⟨x, hs.mem_trans hx (v a).property⟩ hx
  · rintro h z hz
    exact ZFSet.notMem_empty z.val (h ▸ hz)

private def zeroOrSuccF {A : Type} (a : A) : membershipLanguage.Formula A :=
  zeroF a ⊔ exF (memF none (some a) ⊓ succF (some a) none)

private theorem realize_zeroOrSuccF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (a : A) : (zeroOrSuccF a).Realize v ↔ (v a).val = ∅ ∨
      ∃ x : ZFSet.{u}, x ∈ (v a).val ∧ (v a).val = insert x x := by
  simp only [zeroOrSuccF, Language.Formula.realize_sup, realize_zeroF hs, realize_exF,
    Language.Formula.realize_inf, realize_memF, realize_succF hs, Option.elim]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · exact fun ⟨x, hx, he⟩ => ⟨x.val, hx, he⟩
  · exact fun ⟨x, hx, he⟩ => ⟨⟨x, hs.mem_trans hx (v a).property⟩, hx, he⟩

private def finiteOrdinalF {A : Type} (a : A) : membershipLanguage.Formula A :=
  ordinalF.relabel (fun _ => a) ⊓ (zeroOrSuccF a ⊓
    allF ((memF none (some a)).imp (zeroOrSuccF none)))

private theorem numeral_zeroOrSucc (n : ℕ) : numeral n = ∅ ∨
    ∃ x : ZFSet.{u}, x ∈ numeral n ∧ numeral n = insert x x := by
  cases n with
  | zero => exact Or.inl (by simp [numeral])
  | succ n =>
    have hn : numeral (n + 1) = insert (numeral n) (numeral n) := by
      simpa only [numeral, Nat.cast_succ] using Ordinal.toZFSet_add_one (n : Ordinal.{u})
    exact Or.inr ⟨numeral n, hn.symm ▸ ZFSet.mem_insert_iff.2 (Or.inl rfl), hn⟩

private theorem omega_not_zeroOrSucc : ¬ (Ordinal.omega0.{u}.toZFSet = ∅ ∨
    ∃ x : ZFSet.{u}, x ∈ Ordinal.omega0.{u}.toZFSet ∧
      Ordinal.omega0.{u}.toZFSet = insert x x) := by
  rintro (h | ⟨x, hx, h⟩)
  · have hz := Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.omega0_pos : 0 < Ordinal.omega0.{u})
    exact ZFSet.notMem_empty _ (h ▸ hz)
  · obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    have he : Ordinal.omega0 = Order.succ β := by
      apply Ordinal.toZFSet_injective
      rwa [Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
    exact (Ordinal.isSuccLimit_omega0.succ_lt hβ).ne he.symm

private theorem realize_finiteOrdinalF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (a : A) : (finiteOrdinalF a).Realize v ↔ ∃ n : ℕ, (v a).val = numeral n := by
  simp only [finiteOrdinalF, Language.Formula.realize_inf, Language.Formula.realize_relabel,
    realize_ordinalF hs, Function.comp_apply, realize_zeroOrSuccF hs, realize_allF,
    Language.Formula.realize_imp, realize_memF, Option.elim]
  constructor
  · rintro ⟨hord, hself, hmem⟩
    let α := (v a).val.rank
    have he : (v a).val = α.toZFSet := hord.toZFSet_rank_eq.symm
    have hα : α < Ordinal.omega0 := by
      by_contra! hα
      rcases hα.eq_or_lt with h | h
      · exact omega_not_zeroOrSucc ((he.trans (congrArg Ordinal.toZFSet h.symm)) ▸ hself)
      · have hx : Ordinal.omega0.toZFSet ∈ (v a).val := by
          rw [he]
          exact Ordinal.toZFSet_mem_toZFSet_iff.2 h
        exact omega_not_zeroOrSucc (hmem ⟨_, hs.mem_trans hx (v a).property⟩ hx)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hα
    exact ⟨n, he.trans (congrArg Ordinal.toZFSet hn)⟩
  · rintro ⟨n, hn⟩
    refine ⟨hn.symm ▸ ZFSet.isOrdinal_toZFSet _, hn.symm ▸ numeral_zeroOrSucc n, ?_⟩
    intro x hx
    rw [hn] at hx
    obtain ⟨i, hi⟩ := mem_finite_ordinal_iff.1 hx
    exact hi.symm ▸ numeral_zeroOrSucc i.val

private theorem rank_lt_rank_pair_left (a b : ZFSet.{u}) : a.rank < (ZFSet.pair a b).rank := by
  have ha : a ∈ ({a} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
  have hb : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.2 (Or.inl rfl)
  exact (ZFSet.rank_lt_of_mem ha).trans (ZFSet.rank_lt_of_mem hb)

private theorem rank_lt_rank_pair_right (a b : ZFSet.{u}) : b.rank < (ZFSet.pair a b).rank := by
  have ha : b ∈ ({a, b} : ZFSet.{u}) := ZFSet.mem_pair.2 (Or.inr rfl)
  have hb : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.2 (Or.inr rfl)
  exact (ZFSet.rank_lt_of_mem ha).trans (ZFSet.rank_lt_of_mem hb)

private theorem rank_lt_rank_satRecord (n tag : ℕ) (t p : ZFSet.{u}) :
    p.rank < (satRecord n tag t p).rank :=
  (rank_lt_rank_pair_right t p).trans
    ((rank_lt_rank_pair_right (numeral tag) _).trans (rank_lt_rank_pair_right (numeral n) _))

private theorem mem_Def_iff_snoc {d b : ZFSet.{u}} :
    b ∈ definableSubsets d ↔ b ⊆ d ∧
      ∃ (n : ℕ) (φ : membershipLanguage.Formula (Fin (n + 1))) (p : Fin n → d),
        ∀ x : d, x.val ∈ b ↔ φ.Realize (Fin.snoc p x) := by
  rw [definableSubsets, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · rintro ⟨n, φ, p, h⟩
    let j : Fin (n + 1) → Fin (n + 1) := Fin.cases (Fin.last n) Fin.castSucc
    refine ⟨n, φ.relabel j, p, fun x => ?_⟩
    rw [Language.Formula.realize_relabel, h x]
    have he : Fin.snoc p x ∘ j = Fin.cons x p := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Function.comp_apply, j, Fin.cases_zero, Fin.snoc_last, Fin.cons_zero]
      · simp only [Function.comp_apply, j, Fin.cases_succ, Fin.snoc_castSucc, Fin.cons_succ]
    rw [he]
  · rintro ⟨n, φ, p, h⟩
    let j : Fin (n + 1) → Fin (n + 1) := Fin.lastCases 0 Fin.succ
    refine ⟨n, φ.relabel j, p, fun x => ?_⟩
    rw [Language.Formula.realize_relabel, h x]
    have he : Fin.cons x p ∘ j = Fin.snoc p x := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [j]
      · simp [j]
    rw [he]

private theorem assignmentGraph_restrict {α : Ordinal.{u}} {n : ℕ}
    (p : Fin n → constructibleLevel α) (x : constructibleLevel α) :
    tupleGraph assignmentKey p ⊆ tupleGraph assignmentKey (Fin.snoc p x) := by
  intro z hz
  obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hz
  exact ZFSet.mem_range.2 ⟨i.castSucc, by simp [assignmentKey]⟩

private theorem assignmentGraph_at_last {α : Ordinal.{u}} {n : ℕ}
    (p : Fin n → constructibleLevel α) (x : constructibleLevel α) :
    ZFSet.pair (numeral n) x.val ∈ tupleGraph assignmentKey (Fin.snoc p x) := by
  exact ZFSet.mem_range.2 ⟨Fin.last n, by simp [assignmentKey, numeral]⟩

private theorem assignment_eq_snoc {α : Ordinal.{u}} {n : ℕ}
    (p : Fin n → constructibleLevel α) (x : constructibleLevel α)
    (a : Fin (n + 1) → constructibleLevel α)
    (hsub : tupleGraph assignmentKey p ⊆ tupleGraph assignmentKey a)
    (hval : ZFSet.pair (numeral n) x.val ∈ tupleGraph assignmentKey a) :
    a = Fin.snoc p x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    have he := (pair_mem_tupleGraph (assignmentKey_injective (n + 1)) a (Fin.last n) x.val).1 hval
    exact Subtype.ext he.symm
  · rw [Fin.snoc_castSucc]
    have he := (pair_mem_tupleGraph (assignmentKey_injective (n + 1)) a j.castSucc (p j).val).1
      (hsub (ZFSet.mem_range.2 ⟨j, rfl⟩))
    exact Subtype.ext he.symm

private def UniformTruthTables (θ : membershipLanguage.Formula (Fin 3)) : Prop :=
  ∀ (τ : Ordinal.{u}), Order.IsSuccLimit τ → ∀ α < τ,
    ∀ d k T : constructibleLevel τ, d.val = constructibleLevel α →
      (θ.Realize (tuple3 d k T) ↔ ∃ (n : ℕ) (φ : membershipLanguage.Formula (Fin n)),
        k.val = numeral n ∧ ∀ a : Fin n → constructibleLevel α,
          tupleGraph assignmentKey a ∈ T.val ↔ φ.Realize a)

private def subF {A : Type} (a b : A) : membershipLanguage.Formula A :=
  allF ((memF none (some a)).imp (memF none (some b)))

private theorem realize_subF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (a b : A) : (subF a b).Realize v ↔ (v a).val ⊆ (v b).val := by
  simp only [subF, realize_allF, Language.Formula.realize_imp, realize_memF, Option.elim]
  exact ⟨fun h z hz => h ⟨z, hs.mem_trans hz (v a).property⟩ hz, fun h z hz => h hz⟩

private noncomputable def definedSubsetF {A : Type} (θ : membershipLanguage.Formula (Fin 3))
    (b d : A) : membershipLanguage.Formula A :=
  let k : A ⊕ Fin 4 := .inr 0
  let n : A ⊕ Fin 4 := .inr 1
  let p : A ⊕ Fin 4 := .inr 2
  let T : A ⊕ Fin 4 := .inr 3
  let witness := exF (funcF none (some (some n)) (some (some (.inl d))) ⊓
    (evalAtF none (some (some k)) (some none) ⊓
      (subF (some (some p)) none ⊓ memF none (some (some T)))))
  subF b d ⊓ (succF n k ⊓ (funcF p k (.inl d) ⊓
    ((θ.relabel (tuple3 (.inl d) n T)) ⊓
      allF ((memF none (some (.inl d))).imp
        ((memF none (some (.inl b))).iff witness))))).iExs (Fin 4)

private noncomputable def defStepF (θ : membershipLanguage.Formula (Fin 3)) :
    membershipLanguage.Formula (Fin 2) :=
  allF ((memF none (some 1)).iff (definedSubsetF θ none (some 0)))

private theorem realize_definedSubsetF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (θ : membershipLanguage.Formula (Fin 3)) (v : A → s) (b d : A) :
    (definedSubsetF θ b d).Realize v ↔ (v b).val ⊆ (v d).val ∧
      ∃ k n p T : s, n.val = insert k.val k.val ∧ ZFSet.IsFunc k.val (v d).val p.val ∧
        θ.Realize (tuple3 (v d) n T) ∧ ∀ x : s, x.val ∈ (v d).val →
          (x.val ∈ (v b).val ↔ ∃ g : s,
            ZFSet.IsFunc n.val (v d).val g.val ∧ ZFSet.pair k.val x.val ∈ g.val ∧
              p.val ⊆ g.val ∧ g.val ∈ T.val) := by
  simp only [definedSubsetF, Language.Formula.realize_inf, Language.Formula.realize_iExs,
    realize_subF hs, realize_succF hs, realize_funcF hs, Language.Formula.realize_relabel,
    realize_allF, Language.Formula.realize_imp, realize_memF, Language.Formula.realize_iff,
    realize_exF, realize_evalAtF hs, Option.elim, Sum.elim_inl, Sum.elim_inr]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · rintro ⟨w, hk, hp, hT, h⟩
    refine ⟨w 0, w 1, w 2, w 3, hk, hp, ?_, h⟩
    have he : ((fun i => Sum.elim v w i) ∘ tuple3 (.inl d) (.inr 1) (.inr 3)) =
        tuple3 (v d) (w 1) (w 3) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun e => e.elim0) k) j) i
    rwa [he] at hT
  · rintro ⟨k, n, p, T, hk, hp, hT, h⟩
    let w : Fin 4 → s := Fin.cons k (tuple3 n p T)
    refine ⟨w, hk, hp, ?_, h⟩
    have he : ((fun i => Sum.elim v w i) ∘ tuple3 (.inl d) (.inr 1) (.inr 3)) =
        tuple3 (v d) n T := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun e => e.elim0) k) j) i
    rwa [he]

set_option maxHeartbeats 1600000 in
private theorem definition_of_Def_of_uniform_tables {θ : membershipLanguage.Formula (Fin 3)}
    (hθ : UniformTruthTables.{u} θ) : UniformDefStep.{u} (defStepF θ) := by
  intro τ hτ α hα d t hd
  let s := constructibleLevel τ
  have hω := Ordinal.omega0_le_of_isSuccLimit hτ
  have hsub : constructibleLevel α ⊆ s := level_mono hα.le
  have hnat (n : ℕ) : (n : Ordinal.{u}) < τ := (Ordinal.natCast_lt_omega0 n).trans_le hω
  let ord (n : ℕ) : s := ⟨numeral n, ordinal_mem_level.2 (hnat n)⟩
  have hm (n : ℕ) : numeral (n + 1) = insert (numeral n) (numeral n) := by
    simpa only [numeral, Nat.cast_succ] using Ordinal.toZFSet_add_one (n : Ordinal.{u})
  have hg {n : ℕ} (a : Fin n → constructibleLevel α) : tupleGraph assignmentKey a ∈ s :=
    level_mono (historyBound_lt hτ (max_lt (hnat n) hα)).le (assignmentGraph_mem a)
  have hspec (b : s) :
      (definedSubsetF θ none (some (0 : Fin 2))).Realize
        (fun i => i.elim b (tuple2 d t)) ↔ b.val ∈ definableSubsets (constructibleLevel α) := by
    rw [realize_definedSubsetF (level_transitive τ), mem_Def_iff_snoc]
    change (b.val ⊆ d.val ∧ ∃ k n p T : s, n.val = insert k.val k.val ∧
      ZFSet.IsFunc k.val d.val p.val ∧ θ.Realize (tuple3 d n T) ∧
      ∀ x : s, x.val ∈ d.val → (x.val ∈ b.val ↔ ∃ g : s,
        ZFSet.IsFunc n.val d.val g.val ∧ ZFSet.pair k.val x.val ∈ g.val ∧
          p.val ⊆ g.val ∧ g.val ∈ T.val)) ↔ _
    rw [hd]
    refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · rintro ⟨k, n, p, T, hnk, hp, hT, hb⟩
      obtain ⟨N, φ, hn, hφ⟩ := (hθ τ hτ α hα d n T hd).1 hT
      have hk : k.val ∈ numeral N := hn ▸ hnk.symm ▸ ZFSet.mem_insert_iff.2 (Or.inl rfl)
      have hfin : ∃ m : ℕ, k.val = numeral m := by
        obtain ⟨i, hi⟩ := mem_finite_ordinal_iff.1 hk
        exact ⟨i.val, hi⟩
      obtain ⟨m, hi'⟩ := hfin
      have he : N = m + 1 := by
        have e : numeral N = numeral (m + 1) := by rw [← hn, hnk, hi', hm]
        exact Nat.cast_injective (Ordinal.toZFSet_injective e)
      clear hk
      subst N
      rw [hi'] at hp
      obtain ⟨a, ha⟩ := assignmentGraph_iff_func.1 hp
      refine ⟨m, φ, a, fun x => ?_⟩
      let x' := includeLevel hα.le x
      have hx := hb x' x.property
      refine hx.trans ⟨?_, ?_⟩
      · rintro ⟨g, hfun, hlast, hpart, hmem⟩
        rw [hn] at hfun
        obtain ⟨y, hy⟩ := assignmentGraph_iff_func.1 hfun
        rw [hi', hy] at hlast
        rw [ha, hy] at hpart
        rw [hy, assignment_eq_snoc a x y hpart hlast] at hmem
        exact (hφ _).1 hmem
      · intro hxφ
        let y : Fin (m + 1) → constructibleLevel α := Fin.snoc a x
        let g : s := ⟨tupleGraph assignmentKey y, hg y⟩
        refine ⟨g, ?_, ?_, ?_, (hφ y).2 hxφ⟩
        · rw [hn]
          exact assignmentGraph_iff_func.2 ⟨y, rfl⟩
        · rw [hi']
          exact assignmentGraph_at_last a x
        · rw [ha]
          exact assignmentGraph_restrict a x
    · rintro ⟨n, φ, a, hb⟩
      let p : s := ⟨tupleGraph assignmentKey a, hg a⟩
      let T : s := ⟨assignmentTruthTable α φ, assignmentTruthTable_mem_limit hτ hω hα φ⟩
      refine ⟨ord n, ord (n + 1), p, T, hm n, assignmentGraph_iff_func.2 ⟨a, rfl⟩,
        (hθ τ hτ α hα d (ord (n + 1)) T hd).2
          ⟨n + 1, φ, rfl, mem_assignmentTruthTable φ⟩, ?_⟩
      intro x hx
      let x' : constructibleLevel α := ⟨x.val, hx⟩
      refine (hb x').trans ⟨?_, ?_⟩
      · intro h
        let y : Fin (n + 1) → constructibleLevel α := Fin.snoc a x'
        exact ⟨⟨tupleGraph assignmentKey y, hg y⟩, assignmentGraph_iff_func.2 ⟨y, rfl⟩,
          assignmentGraph_at_last a x', assignmentGraph_restrict a x',
          (mem_assignmentTruthTable φ y).2 h⟩
      · rintro ⟨g, hfun, hlast, hpart, hmem⟩
        obtain ⟨y, hy⟩ := assignmentGraph_iff_func.1 hfun
        rw [hy] at hlast hpart hmem
        rw [assignment_eq_snoc a x' y hpart hlast] at hmem
        exact (mem_assignmentTruthTable φ _).1 hmem
  simp only [defStepF, realize_allF, Language.Formula.realize_iff, realize_memF]
  change (∀ b : s, b.val ∈ t.val ↔ (definedSubsetF θ none (some (0 : Fin 2))).Realize
    (fun i => i.elim b (tuple2 d t))) ↔ _
  simp only [hspec, ← level_succ]
  exact ⟨ext_in ((level_transitive τ) _ t.property) (level_mono (hτ.succ_lt hα).le),
    fun he b => by rw [he]⟩

private inductive SatRule (α : Ordinal.{u}) (S : ZFSet.{u}) : ZFSet.{u} → Prop
  | falsum (n : ℕ) (T : ZFSet.{u})
      (check : ∀ a : Fin n → constructibleLevel α, tupleGraph assignmentKey a ∉ T) :
      SatRule α S (satRecord n 0 T ∅)
  | equal (n : ℕ) (i j : Fin n) (T : ZFSet.{u})
      (check : ∀ a : Fin n → constructibleLevel α, tupleGraph assignmentKey a ∈ T ↔ a i = a j) :
      SatRule α S (satRecord n 1 T (ZFSet.pair (assignmentKey i) (assignmentKey j)))
  | member (n : ℕ) (i j : Fin n) (T : ZFSet.{u})
      (check : ∀ a : Fin n → constructibleLevel α,
        tupleGraph assignmentKey a ∈ T ↔ (a i).val ∈ (a j).val) :
      SatRule α S (satRecord n 2 T (ZFSet.pair (assignmentKey i) (assignmentKey j)))
  | imp (n tag₁ tag₂ : ℕ) (T T₁ T₂ p₁ p₂ : ZFSet.{u})
      (left : satRecord n tag₁ T₁ p₁ ∈ S) (right : satRecord n tag₂ T₂ p₂ ∈ S)
      (check : ∀ a : Fin n → constructibleLevel α, tupleGraph assignmentKey a ∈ T ↔
        (tupleGraph assignmentKey a ∈ T₁ → tupleGraph assignmentKey a ∈ T₂)) :
      SatRule α S (satRecord n 3 T
        (ZFSet.pair (satRecord n tag₁ T₁ p₁) (satRecord n tag₂ T₂ p₂)))
  | all (n tag : ℕ) (T T' p : ZFSet.{u}) (child : satRecord (n + 1) tag T' p ∈ S)
      (check : ∀ a : Fin n → constructibleLevel α, tupleGraph assignmentKey a ∈ T ↔
        ∀ x : constructibleLevel α, tupleGraph assignmentKey (Fin.snoc a x) ∈ T') :
      SatRule α S (satRecord n 4 T (satRecord (n + 1) tag T' p))

private theorem satRecord_injective {n m i j : ℕ} {T T' p p' : ZFSet.{u}}
    (h : satRecord n i T p = satRecord m j T' p') : n = m ∧ T = T' := by
  obtain ⟨he, hr⟩ := ZFSet.pair_inj.1 h
  exact ⟨Nat.cast_injective (Ordinal.toZFSet_injective he),
    (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 hr).2).1⟩

private def bindLastF {n : ℕ} (φ : membershipLanguage.Formula (Fin (n + 1))) :
    membershipLanguage.Formula (Fin n) :=
  allF (φ.relabel (Fin.lastCases none some))

private theorem realize_bindLastF {s : ZFSet.{u}} {n : ℕ}
    (φ : membershipLanguage.Formula (Fin (n + 1))) (a : Fin n → s) :
    (bindLastF φ).Realize a ↔ ∀ x : s, φ.Realize (Fin.snoc a x) := by
  rw [bindLastF, realize_allF]
  apply forall_congr'
  intro x
  rw [Language.Formula.realize_relabel]
  have he : ((fun i : Option (Fin n) => i.elim x a) ∘ Fin.lastCases none some) = Fin.snoc a x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Function.comp_apply, Fin.snoc_last]
    · simp [Function.comp_apply, Fin.snoc_castSucc]
  rw [he]

private def HasTruthFormula (α : Ordinal.{u}) (n : ℕ) (T : ZFSet.{u}) : Prop :=
  ∃ φ : membershipLanguage.Formula (Fin n),
    ∀ a : Fin n → constructibleLevel α, tupleGraph assignmentKey a ∈ T ↔ φ.Realize a

private theorem SatRule.formula_of_children {α : Ordinal.{u}} {S r : ZFSet.{u}}
    (h : SatRule α S r)
    (ih : ∀ n tag T p, satRecord n tag T p ∈ S → (satRecord n tag T p).rank < r.rank →
      HasTruthFormula α n T) :
    ∀ n tag T p, r = satRecord n tag T p → HasTruthFormula α n T := by
  obtain ⟨n, T, hc⟩ | ⟨n, i, j, T, hc⟩ | ⟨n, i, j, T, hc⟩ |
    ⟨n, i, j, T, T₁, T₂, p₁, p₂, h₁, h₂, hc⟩ | ⟨n, i, T, T', p, hp, hc⟩ := h
  · intro m tag U p he
    obtain ⟨rfl, rfl⟩ := satRecord_injective he
    exact ⟨.falsum, fun a => by change (_ ↔ False); exact iff_false_intro (hc a)⟩
  · intro m tag U p he
    obtain ⟨rfl, rfl⟩ := satRecord_injective he
    exact ⟨eqF i j, fun a => (hc a).trans (realize_eqF a _ _).symm⟩
  · intro m tag U p he
    obtain ⟨rfl, rfl⟩ := satRecord_injective he
    exact ⟨memF i j, fun a => (hc a).trans (realize_memF a _ _).symm⟩
  · intro m tag U p he
    obtain ⟨rfl, rfl⟩ := satRecord_injective he
    obtain ⟨φ, hφ⟩ := ih _ _ _ _ h₁ ((rank_lt_rank_pair_left _ _).trans (rank_lt_rank_satRecord _ _ _ _))
    obtain ⟨ψ, hψ⟩ := ih _ _ _ _ h₂ ((rank_lt_rank_pair_right _ _).trans (rank_lt_rank_satRecord _ _ _ _))
    exact ⟨φ.imp ψ, fun a => by rw [hc, Language.Formula.realize_imp, hφ, hψ]⟩
  · intro m tag U q he
    obtain ⟨rfl, rfl⟩ := satRecord_injective he
    obtain ⟨φ, hφ⟩ := ih _ _ _ _ hp (rank_lt_rank_satRecord _ _ _ _)
    exact ⟨bindLastF φ, fun a => by simp only [hc, realize_bindLastF, hφ]⟩

private theorem truthFormula_of_certificate {α : Ordinal.{u}} {S : ZFSet.{u}}
    (closed : ∀ r ∈ S, SatRule α S r) (n tag : ℕ) (T p : ZFSet.{u})
    (hr : satRecord n tag T p ∈ S) : HasTruthFormula α n T := by
  have h (r : ZFSet.{u}) (hm : r ∈ S) :
      ∀ n tag T p, r = satRecord n tag T p → HasTruthFormula α n T := by
    induction r using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
    | h r ih =>
      apply (closed r hm).formula_of_children
      intro m i U q hz hlt
      exact ih _ hlt hz m i U q rfl
  exact h _ hr n tag T p rfl

private theorem SatRule.mono {α : Ordinal.{u}} {S R r : ZFSet.{u}}
    (h : SatRule α S r) (hsub : S ⊆ R) : SatRule α R r := by
  cases h with
  | falsum n T h => exact .falsum n T h
  | equal n i j T h => exact .equal n i j T h
  | member n i j T h => exact .member n i j T h
  | imp n i j T T₁ T₂ p₁ p₂ ha hb h => exact .imp n i j T T₁ T₂ p₁ p₂ (hsub ha) (hsub hb) h
  | all n i T T' p hp h => exact .all n i T T' p (hsub hp) h

private theorem SatRule.replaceTable {α : Ordinal.{u}} {S r : ZFSet.{u}}
    (h : SatRule α S r) : ∀ n i T p U, r = satRecord n i T p →
      (∀ a : Fin n → constructibleLevel α, tupleGraph assignmentKey a ∈ U ↔
        tupleGraph assignmentKey a ∈ T) → SatRule α S (satRecord n i U p) := by
  obtain ⟨n, T, check⟩ | ⟨n, a, b, T, check⟩ | ⟨n, a, b, T, check⟩ |
    ⟨n, i, j, T, T₁, T₂, p₁, p₂, left, right, check⟩ |
    ⟨n, i, T, T', p, child, check⟩ := h <;> intro m k V q U he hU
  all_goals
    obtain ⟨h₀, hrest⟩ := ZFSet.pair_inj.1 he
    obtain ⟨h₁, hrest⟩ := ZFSet.pair_inj.1 hrest
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hrest
    have h₀' := Nat.cast_injective (Ordinal.toZFSet_injective h₀)
    have h₁' := Nat.cast_injective (Ordinal.toZFSet_injective h₁)
    subst m
    subst k
  · apply SatRule.falsum
    intro a ha
    exact check a ((hU a).1 ha)
  · exact .equal _ _ _ _ (fun a => (hU a).trans (check a))
  · exact .member _ _ _ _ (fun a => (hU a).trans (check a))
  · exact .imp _ _ _ _ _ _ _ _ left right (fun a => (hU a).trans (check a))
  · exact .all _ _ _ _ _ child (fun a => (hU a).trans (check a))

private theorem satisfactionTree_fields {α : Ordinal.{u}} {m n : ℕ}
    (φ : membershipLanguage.BoundedFormula (Fin m) n) : ∃ tag p,
      satisfactionTree α φ = satRecord (m + n) tag (assignmentTruthTable α (stageFormula φ)) p := by
  cases φ with
  | falsum => exact ⟨0, ∅, rfl⟩
  | equal a b => exact ⟨1, _, rfl⟩
  | rel r ts => cases r; exact ⟨2, _, rfl⟩
  | imp a b => exact ⟨3, _, rfl⟩
  | all a => exact ⟨4, _, rfl⟩

private theorem SatRule.tree {α : Ordinal.{u}} {S : ZFSet.{u}} {m n : ℕ}
    (φ : membershipLanguage.BoundedFormula (Fin m) n)
    (hi : match φ with
      | .imp a b => satisfactionTree α a ∈ S ∧ satisfactionTree α b ∈ S
      | .all a => satisfactionTree α a ∈ S
      | _ => True) : SatRule α S (satisfactionTree α φ) := by
  cases φ with
  | falsum =>
    rw [satisfactionTree]
    refine .falsum _ _ (fun a => ?_)
    rw [mem_assignmentTruthTable, realize_stageFormula]
    exact not_false
  | equal t w =>
    rw [satisfactionTree]
    refine .equal _ _ _ _ (fun a => ?_)
    rw [mem_assignmentTruthTable, realize_stageFormula]
    change t.realize (Sum.elim (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd m)) =
      w.realize (Sum.elim (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd m)) ↔ _
    rw [termIndex_spec, termIndex_spec]
  | rel r ts =>
    change MembershipSymbol _ at r
    cases r
    rw [satisfactionTree]
    refine .member _ _ _ _ (fun a => ?_)
    simp only [mem_assignmentTruthTable, realize_stageFormula]
    let v : Fin m ⊕ Fin n → constructibleLevel α := Sum.elim (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd m)
    change ((ts 0).realize v).val ∈ ((ts 1).realize v).val ↔ _
    dsimp only [v]
    rw [termIndex_spec, termIndex_spec]
  | imp a b =>
    obtain ⟨i, p, hp⟩ := satisfactionTree_fields (α := α) a
    obtain ⟨j, q, hq⟩ := satisfactionTree_fields (α := α) b
    change satisfactionTree α a ∈ S ∧ satisfactionTree α b ∈ S at hi
    rw [hp, hq] at hi
    rw [satisfactionTree, hp, hq]
    refine .imp _ _ _ _ _ _ _ _ hi.1 hi.2 (fun a => ?_)
    simp only [mem_assignmentTruthTable, realize_stageFormula, Language.BoundedFormula.realize_imp]
  | all a =>
    obtain ⟨i, p, hp⟩ := satisfactionTree_fields (α := α) a
    change satisfactionTree α a ∈ S at hi
    rw [hp] at hi
    rw [satisfactionTree, hp]
    refine .all _ _ _ _ _ hi (fun b => ?_)
    simp only [mem_assignmentTruthTable, realize_stageFormula_all]

private theorem insert_mem_limit {τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    {a B : ZFSet.{u}} (ha : a ∈ constructibleLevel τ) (hB : B ∈ constructibleLevel τ) :
    insert a B ∈ constructibleLevel τ := by
  obtain ⟨ξ, hξ, ha⟩ := local_member hτ ha
  obtain ⟨η, hη, hB⟩ := local_member hτ hB
  exact level_mono (hτ.succ_lt (max_lt hξ hη)).le
    (insert_mem_next (level_mono (le_max_left _ _) ha) (level_mono (le_max_right _ _) hB))

private theorem closed_certificate_of_formula {α τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hα : α < τ) {m n : ℕ} (φ : membershipLanguage.BoundedFormula (Fin m) n) :
    ∃ S ∈ constructibleLevel τ, satisfactionTree α φ ∈ S ∧ ∀ r ∈ S, SatRule α S r := by
  have hω := Ordinal.omega0_le_of_isSuccLimit hτ
  have hstep {n : ℕ} (a : membershipLanguage.BoundedFormula (Fin m) n)
      (B : ZFSet.{u}) (hB : B ∈ constructibleLevel τ)
      (hclosed : ∀ r ∈ B, SatRule α (insert (satisfactionTree α a) B) r)
      (hroot : SatRule α (insert (satisfactionTree α a) B) (satisfactionTree α a)) :
      ∃ S ∈ constructibleLevel τ, satisfactionTree α a ∈ S ∧ ∀ r ∈ S, SatRule α S r := by
    refine ⟨insert (satisfactionTree α a) B,
      insert_mem_limit hτ (satisfactionTree_mem hτ hω hα a) hB,
      ZFSet.mem_insert_iff.2 (Or.inl rfl), ?_⟩
    intro r hr
    rcases ZFSet.mem_insert_iff.1 hr with rfl | h
    · exact hroot
    · exact hclosed r h
  have hleaf {n : ℕ} (a : membershipLanguage.BoundedFormula (Fin m) n)
      (ha : SatRule α ({satisfactionTree α a} : ZFSet.{u}) (satisfactionTree α a)) :
      ∃ S ∈ constructibleLevel τ, satisfactionTree α a ∈ S ∧ ∀ r ∈ S, SatRule α S r :=
    hstep a ∅ (empty_mem_level_of_pos hτ.bot_lt) (fun r hr => (ZFSet.notMem_empty r hr).elim) ha
  induction φ with
  | falsum => exact hleaf _ (.tree _ trivial)
  | equal a b => exact hleaf _ (.tree _ trivial)
  | rel r ts => exact hleaf _ (.tree _ trivial)
  | imp a b ha hb =>
    obtain ⟨A, hA, hAroot, hAclosed⟩ := ha
    obtain ⟨B, hB, hBroot, hBclosed⟩ := hb
    let C := ({A, B} : ZFSet.{u}).sUnion
    have hC := union_mem_level hτ (pair_mem_level hτ hA hB)
    have hCA : A ⊆ C := fun _ hz => ZFSet.mem_sUnion.2 ⟨A, ZFSet.mem_pair.2 (Or.inl rfl), hz⟩
    have hCB : B ⊆ C := fun _ hz => ZFSet.mem_sUnion.2 ⟨B, ZFSet.mem_pair.2 (Or.inr rfl), hz⟩
    have hsub : C ⊆ insert (satisfactionTree α (.imp a b)) C :=
      fun _ hz => ZFSet.mem_insert_iff.2 (Or.inr hz)
    apply hstep (.imp a b) C hC
    · intro r hz
      obtain ⟨D, hD, hz'⟩ := ZFSet.mem_sUnion.1 hz
      rcases ZFSet.mem_pair.1 hD with rfl | rfl
      · exact (hAclosed r hz').mono (fun _ hc => hsub (hCA hc))
      · exact (hBclosed r hz').mono (fun _ hc => hsub (hCB hc))
    · exact .tree (.imp a b) ⟨hsub (hCA hAroot), hsub (hCB hBroot)⟩
  | all a ha =>
    obtain ⟨A, hA, hAroot, hAclosed⟩ := ha
    have hsub : A ⊆ insert (satisfactionTree α (.all a)) A :=
      fun _ hz => ZFSet.mem_insert_iff.2 (Or.inr hz)
    exact hstep (.all a) A hA (fun r hr => (hAclosed r hr).mono hsub)
      (.tree (.all a) (hsub hAroot))

private def numeralF {A : Type} : ℕ → A → membershipLanguage.Formula A
  | 0, x => zeroF x
  | n + 1, x => exF (memF none (some x) ⊓ (succF (some x) none ⊓ numeralF n none))

private theorem realize_numeralF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (n : ℕ) (x : A) : (numeralF n x).Realize v ↔ (v x).val = numeral n := by
  induction n generalizing A with
  | zero => simpa only [numeralF, numeral, Nat.cast_zero, Ordinal.toZFSet_zero] using realize_zeroF hs v x
  | succ n ih =>
    simp only [numeralF, realize_exF, Language.Formula.realize_inf, realize_succF hs,
      realize_memF, ih, Option.elim]
    have hn : numeral (n + 1) = insert (numeral n) (numeral n) := by
      simpa only [numeral, Nat.cast_succ] using Ordinal.toZFSet_add_one (n : Ordinal.{u})
    constructor
    · rintro ⟨y, hy, he, hv⟩
      rw [hn, he, hv]
    · intro he
      have hy : numeral n ∈ (v x).val := by
        rw [he, hn]
        exact ZFSet.mem_insert_iff.2 (Or.inl rfl)
      exact ⟨⟨numeral n, hs.mem_trans hy (v x).property⟩, hy, he.trans hn, rfl⟩

private noncomputable def unpackPairF {A : Type} (x : A) (φ : membershipLanguage.Formula (A ⊕ Fin 2)) :
    membershipLanguage.Formula A :=
  (pairF (.inl x) (.inr 0) (.inr 1) ⊓ φ).iExs (Fin 2)

private theorem realize_unpackPairF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (x : A) (φ : membershipLanguage.Formula (A ⊕ Fin 2)) :
    (unpackPairF x φ).Realize v ↔ ∃ a b : s,
      (v x).val = ZFSet.pair a.val b.val ∧ φ.Realize (Sum.elim v (tuple2 a b)) := by
  simp only [unpackPairF, Language.Formula.realize_iExs, Language.Formula.realize_inf,
    realize_pairF hs, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, hw, hφ⟩
    have he : tuple2 (w 0) (w 1) = w := by ext i; fin_cases i <;> rfl
    exact ⟨w 0, w 1, hw, he.symm ▸ hφ⟩
  · rintro ⟨a, b, h, hφ⟩
    exact ⟨tuple2 a b, h, hφ⟩

private noncomputable def unpackRecordF {A : Type} (x : A) (φ : membershipLanguage.Formula (A ⊕ Fin 4)) :
    membershipLanguage.Formula A :=
  unpackPairF x (unpackPairF (.inr 1) (unpackPairF (.inr 1)
    (φ.relabel (Sum.elim (fun x => .inl (.inl (.inl x)))
      (Fin.cons (.inl (.inl (.inr 0))) (tuple3 (.inl (.inr 0)) (.inr 0) (.inr 1)))))))

private theorem realize_unpackRecordF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (x : A) (φ : membershipLanguage.Formula (A ⊕ Fin 4)) :
    (unpackRecordF x φ).Realize v ↔ ∃ n tag T P : s,
      (v x).val = ZFSet.pair n.val (ZFSet.pair tag.val (ZFSet.pair T.val P.val)) ∧
        φ.Realize (Sum.elim v (Fin.cons n (tuple3 tag T P))) := by
  simp only [unpackRecordF, realize_unpackPairF hs, Sum.elim_inr,
    Language.Formula.realize_relabel]
  have he (n g tag h T P : s) :
      Sum.elim (Sum.elim (Sum.elim v (tuple2 n g)) (tuple2 tag h)) (tuple2 T P) ∘
        Sum.elim (fun x => .inl (.inl (.inl x)))
          (Fin.cons (.inl (.inl (.inr 0))) (tuple3 (.inl (.inr 0)) (.inr 0) (.inr 1))) =
        Sum.elim v (Fin.cons n (tuple3 tag T P)) := by
    funext i
    rcases i with x | i
    · rfl
    · fin_cases i <;> rfl
  constructor
  · rintro ⟨n, g, hx, tag, h, hg, T, P, hh, hφ⟩
    change g.val = ZFSet.pair tag.val h.val at hg
    change h.val = ZFSet.pair T.val P.val at hh
    exact ⟨n, tag, T, P, by rw [hx, hg, hh], (he n g tag h T P) ▸ hφ⟩
  · rintro ⟨n, tag, T, P, hx, hφ⟩
    have hright {a b : ZFSet.{u}} (hp : ZFSet.pair a b ∈ s) : b ∈ s := by
      have hpair : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by
        rw [ZFSet.pair]
        exact ZFSet.mem_pair.2 (Or.inr rfl)
      exact hs.mem_trans (ZFSet.mem_pair.2 (Or.inr rfl)) (hs.mem_trans hpair hp)
    let g : s := ⟨_, hright (hx ▸ (v x).property)⟩
    let h : s := ⟨_, hright g.property⟩
    exact ⟨n, g, hx, tag, h, rfl, T, P, rfl, (he n g tag h T P).symm ▸ hφ⟩

private def assignmentsF {A : Type} (n d : A) (φ : membershipLanguage.Formula (Option A)) :
    membershipLanguage.Formula A := allF ((funcF none (some n) (some d)).imp φ)

private theorem realize_assignmentsF {A : Type} {α τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hα : α < τ) (v : A → constructibleLevel τ) (n d : A)
    (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α)
    (φ : membershipLanguage.Formula (Option A)) : (assignmentsF n d φ).Realize v ↔
      ∀ a : Fin k → constructibleLevel α, ∃ ha : tupleGraph assignmentKey a ∈ constructibleLevel τ,
        φ.Realize (fun i => i.elim ⟨tupleGraph assignmentKey a, ha⟩ v) := by
  simp only [assignmentsF, realize_allF, Language.Formula.realize_imp, realize_funcF (level_transitive τ),
    Option.elim, hn, hd, numeral, assignmentGraph_iff_func]
  constructor
  · intro h a
    have hk : (k : Ordinal.{u}) < τ := (Ordinal.natCast_lt_omega0 _).trans_le
      (Ordinal.omega0_le_of_isSuccLimit hτ)
    have ha := level_mono (historyBound_lt hτ (max_lt hk hα)).le (assignmentGraph_mem a)
    exact ⟨ha, h ⟨_, ha⟩ ⟨a, rfl⟩⟩
  · rintro h g ⟨a, ha⟩
    obtain ⟨ha', hh⟩ := h a
    have he : g = ⟨tupleGraph assignmentKey a, ha'⟩ := Subtype.ext ha
    rw [he]
    exact hh

private noncomputable def atomicRuleF {A : Type} (n d T p : A) (relation : Option (Option (Option (A ⊕ Fin 2))) →
    Option (Option (Option (A ⊕ Fin 2))) → membershipLanguage.Formula (Option (Option (Option (A ⊕ Fin 2))))) :
    membershipLanguage.Formula A :=
  let i : A ⊕ Fin 2 := .inr 0
  let j : A ⊕ Fin 2 := .inr 1
  let truth := exF (exF (evalAtF (some (some none)) (some (some (some i))) (some none) ⊓
    (evalAtF (some (some none)) (some (some (some j))) none ⊓ relation (some none) none)))
  unpackPairF p (memF i (.inl n) ⊓ (memF j (.inl n) ⊓ assignmentsF (.inl n) (.inl d)
    ((memF none (some (.inl T))).iff truth)))

private noncomputable def implicationRuleF {A : Type} (S n d T p : A) : membershipLanguage.Formula A :=
  let r : A ⊕ Fin 2 := .inr 0
  let s : A ⊕ Fin 2 := .inr 1
  let a (x : A) : ((A ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 4 := .inl (.inl (.inl x))
  let n₁ : ((A ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 4 := .inl (.inr 0)
  let n₂ : ((A ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 4 := .inr 0
  let tag₁ : ((A ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 4 := .inl (.inr 1)
  let tag₂ : ((A ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 4 := .inr 1
  let T₁ : ((A ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 4 := .inl (.inr 2)
  let T₂ : ((A ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 4 := .inr 2
  let comparison := assignmentsF (a n) (a d) ((memF none (some (a T))).iff
    ((memF none (some T₁)).imp (memF none (some T₂))))
  unpackPairF p (memF r (.inl S) ⊓ (memF s (.inl S) ⊓
    unpackRecordF r (unpackRecordF (.inl s) ((eqF n₁ (a n) ⊓ eqF n₂ (a n)) ⊓
      ((finiteOrdinalF tag₁ ⊓ finiteOrdinalF tag₂) ⊓ comparison)))))

private noncomputable def universalRuleF {A : Type} (S n d T p : A) : membershipLanguage.Formula A :=
  let n' : A ⊕ Fin 4 := .inr 0
  let tag' : A ⊕ Fin 4 := .inr 1
  let T' : A ⊕ Fin 4 := .inr 2
  let truth := allF ((funcF none (some (some n')) (some (some (.inl d))) ⊓
    subF (some none) none).imp (memF none (some (some T'))))
  memF p S ⊓ unpackRecordF p (succF n' (.inl n) ⊓ (finiteOrdinalF tag' ⊓
    assignmentsF (.inl n) (.inl d) ((memF none (some (.inl T))).iff truth)))

private noncomputable def checkedNodeF {A : Type} (S d r : A) : membershipLanguage.Formula A :=
  let n : A ⊕ Fin 4 := .inr 0
  let tag : A ⊕ Fin 4 := .inr 1
  let T : A ⊕ Fin 4 := .inr 2
  let p : A ⊕ Fin 4 := .inr 3
  let falsum := zeroF p ⊓ assignmentsF n (.inl d) (memF none (some T)).not
  unpackRecordF r (finiteOrdinalF n ⊓
    ((numeralF 0 tag ⊓ falsum) ⊔
     ((numeralF 1 tag ⊓ atomicRuleF n (.inl d) T p eqF) ⊔
      ((numeralF 2 tag ⊓ atomicRuleF n (.inl d) T p memF) ⊔
       ((numeralF 3 tag ⊓ implicationRuleF (.inl S) n (.inl d) T p) ⊔
        (numeralF 4 tag ⊓ universalRuleF (.inl S) n (.inl d) T p))))))

private noncomputable def truthTablesF : membershipLanguage.Formula (Fin 3) :=
  let closed := allF ((memF none (some none)).imp (checkedNodeF (some none) (some (some 0)) none))
  let root := exF (memF none (some none) ⊓ unpackRecordF none
    (eqF (.inr 0) (.inl (some (some 1))) ⊓ eqF (.inr 2) (.inl (some (some 2)))))
  exF (closed ⊓ root)

private theorem graph_extends_iff_snoc {α : Ordinal.{u}} {n : ℕ}
    (a : Fin n → constructibleLevel α) (b : Fin (n + 1) → constructibleLevel α) :
    tupleGraph assignmentKey a ⊆ tupleGraph assignmentKey b ↔
      ∃ x : constructibleLevel α, b = Fin.snoc a x := by
  constructor
  · intro h
    let x := b (Fin.last n)
    have hx : ZFSet.pair (numeral n) x.val ∈ tupleGraph assignmentKey b :=
      (pair_mem_tupleGraph (assignmentKey_injective _) b (Fin.last n) _).2 rfl
    exact ⟨x, assignment_eq_snoc a x b h hx⟩
  · rintro ⟨x, rfl⟩
    exact assignmentGraph_restrict a x

private theorem graph_universal_rule {τ α : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hα : α < τ) {n : ℕ} (a : Fin n → constructibleLevel α) (T : ZFSet.{u}) :
    (∀ g : constructibleLevel τ,
      ZFSet.IsFunc (numeral (n + 1)) (constructibleLevel α) g.val ∧
        tupleGraph assignmentKey a ⊆ g.val → g.val ∈ T) ↔
      ∀ x : constructibleLevel α, tupleGraph assignmentKey (Fin.snoc a x) ∈ T := by
  constructor
  · intro h x
    let b : Fin (n + 1) → constructibleLevel α := Fin.snoc a x
    have hn : ((n + 1 : ℕ) : Ordinal.{u}) < τ := (Ordinal.natCast_lt_omega0 _).trans_le
      (Ordinal.omega0_le_of_isSuccLimit hτ)
    have hb := level_mono (historyBound_lt hτ (max_lt hn hα)).le (assignmentGraph_mem b)
    exact h ⟨tupleGraph assignmentKey b, hb⟩
      ⟨assignmentGraph_iff_func.2 ⟨b, rfl⟩, assignmentGraph_restrict a x⟩
  · rintro h g ⟨hg, hsub⟩
    obtain ⟨b, hb⟩ := assignmentGraph_iff_func.1 hg
    obtain ⟨x, hx⟩ := (graph_extends_iff_snoc a b).1 (hb ▸ hsub)
    rw [hb, hx]
    exact h x

private theorem graph_atomic_rule {τ α : Ordinal.{u}} (hα : α ≤ τ) {n : ℕ}
    (a : Fin n → constructibleLevel α) (i j : Fin n) (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    (∃ x y : constructibleLevel τ,
      ZFSet.pair (assignmentKey i) x.val ∈ tupleGraph assignmentKey a ∧
        ZFSet.pair (assignmentKey j) y.val ∈ tupleGraph assignmentKey a ∧ R x.val y.val) ↔
      R (a i).val (a j).val := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    have he₁ := (pair_mem_tupleGraph (assignmentKey_injective n) a i x.val).1 hx
    have he₂ := (pair_mem_tupleGraph (assignmentKey_injective n) a j y.val).1 hy
    exact he₁ ▸ he₂ ▸ h
  · intro h
    exact ⟨includeLevel hα (a i), includeLevel hα (a j),
      (pair_mem_tupleGraph (assignmentKey_injective n) a i _).2 rfl,
      (pair_mem_tupleGraph (assignmentKey_injective n) a j _).2 rfl, h⟩

private theorem realize_falsumRuleF {A : Type} {τ α : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hα : α < τ) (v : A → constructibleLevel τ) (n d T p : A) (k : ℕ)
    (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α) :
    (zeroF p ⊓ assignmentsF n d (memF none (some T)).not).Realize v ↔
      (v p).val = ∅ ∧ ∀ a : Fin k → constructibleLevel α,
        tupleGraph assignmentKey a ∉ (v T).val := by
  rw [Language.Formula.realize_inf, realize_zeroF (level_transitive τ),
    realize_assignmentsF hτ hα v n d hn hd]
  simp only [Language.Formula.realize_not, realize_memF, Option.elim]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h a
    exact (h a).2
  · intro h a
    have hk : (k : Ordinal.{u}) < τ := (Ordinal.natCast_lt_omega0 _).trans_le
      (Ordinal.omega0_le_of_isSuccLimit hτ)
    exact ⟨level_mono (historyBound_lt hτ (max_lt hk hα)).le (assignmentGraph_mem a), h a⟩

private theorem realize_graph_comparison {A : Type} {τ α : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hα : α < τ) (v : A → constructibleLevel τ) (n d T : A) (k : ℕ)
    (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α)
    (φ : membershipLanguage.Formula (Option A)) (P : (Fin k → constructibleLevel α) → Prop)
    (hφ : ∀ (a : Fin k → constructibleLevel α) (ha : tupleGraph assignmentKey a ∈ constructibleLevel τ),
      φ.Realize (fun i => i.elim ⟨tupleGraph assignmentKey a, ha⟩ v) ↔ P a) :
    (assignmentsF n d ((memF none (some T)).iff φ)).Realize v ↔
      ∀ a : Fin k → constructibleLevel α, tupleGraph assignmentKey a ∈ (v T).val ↔ P a := by
  rw [realize_assignmentsF hτ hα v n d hn hd]
  simp only [Language.Formula.realize_iff, realize_memF]
  constructor
  · intro h a
    obtain ⟨ha, h⟩ := h a
    exact h.trans (hφ a ha)
  · intro h a
    have hk : (k : Ordinal.{u}) < τ := (Ordinal.natCast_lt_omega0 _).trans_le
      (Ordinal.omega0_le_of_isSuccLimit hτ)
    have ha := level_mono (historyBound_lt hτ (max_lt hk hα)).le (assignmentGraph_mem a)
    exact ⟨ha, (h a).trans (hφ a ha).symm⟩

private theorem pair_components_in {s a b : ZFSet.{u}} (hs : s.IsTransitive)

    (hp : ZFSet.pair a b ∈ s) : a ∈ s ∧ b ∈ s := by
  have hpair : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.2 (Or.inr rfl)
  have h := hs.mem_trans hpair hp
  exact ⟨hs.mem_trans (ZFSet.mem_pair.2 (Or.inl rfl)) h,
    hs.mem_trans (ZFSet.mem_pair.2 (Or.inr rfl)) h⟩

private theorem realize_atomicRuleF {A : Type} {τ α : Ordinal.{u}}
    (hτ : Order.IsSuccLimit τ) (hα : α < τ)
    (v : A → constructibleLevel τ) (n d T p : A) (k : ℕ)
    (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α)
    (rel : Option (Option (Option (A ⊕ Fin 2))) →
      Option (Option (Option (A ⊕ Fin 2))) →
      membershipLanguage.Formula (Option (Option (Option (A ⊕ Fin 2)))))
    (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hrel : ∀ (w : Option (Option (Option (A ⊕ Fin 2))) → constructibleLevel τ) i j,
      (rel i j).Realize w ↔ R (w i).val (w j).val) :
    (atomicRuleF n d T p rel).Realize v ↔
      ∃ i j : Fin k, (v p).val = ZFSet.pair (assignmentKey i) (assignmentKey j) ∧
        ∀ a : Fin k → constructibleLevel α,
          tupleGraph assignmentKey a ∈ (v T).val ↔ R (a i).val (a j).val := by
  simp only [atomicRuleF, realize_unpackPairF (level_transitive τ),
    Language.Formula.realize_inf, realize_memF, Sum.elim_inl, Sum.elim_inr]
  let s := constructibleLevel τ
  have hcomp (x y : s) (i j : Fin k) (hx : x.val = assignmentKey i)
      (hy : y.val = assignmentKey j) :
      let truth := exF (exF
        (evalAtF (some (some none)) (some (some (some (.inr (0 : Fin 2))))) (some none) ⊓
          (evalAtF (some (some none)) (some (some (some (.inr (1 : Fin 2))))) none ⊓
            rel (some none) none)))
      (assignmentsF (Sum.inl n) (Sum.inl d)
        ((memF none (some (.inl T))).iff truth)).Realize (Sum.elim v (tuple2 x y)) ↔
        ∀ a : Fin k → constructibleLevel α,
          tupleGraph assignmentKey a ∈ (v T).val ↔ R (a i).val (a j).val := by
    dsimp only
    apply realize_graph_comparison hτ hα (Sum.elim v (tuple2 x y)) (.inl n) (.inl d) (.inl T) k hn hd
    intro a ha
    simp only [realize_exF, Language.Formula.realize_inf, realize_evalAtF (level_transitive τ),
      hrel, Option.elim, Sum.elim_inr]
    change (∃ x' y' : s, ZFSet.pair x.val x'.val ∈ tupleGraph assignmentKey a ∧
      ZFSet.pair y.val y'.val ∈ tupleGraph assignmentKey a ∧ R x'.val y'.val) ↔ _
    rw [hx, hy]
    exact graph_atomic_rule hα.le a i j R
  constructor
  · rintro ⟨x, y, hp, hx, hy, h⟩
    change x.val ∈ (v n).val at hx
    change y.val ∈ (v n).val at hy
    change (v p).val = ZFSet.pair x.val y.val at hp
    obtain ⟨i, hi⟩ := mem_finite_ordinal_iff.1 (hn ▸ hx)
    obtain ⟨j, hj⟩ := mem_finite_ordinal_iff.1 (hn ▸ hy)
    exact ⟨i, j, by rw [hp, hi, hj], (hcomp x y i j hi hj).1 h⟩
  · rintro ⟨i, j, hp, h⟩
    obtain ⟨hi, hj⟩ := pair_components_in (level_transitive τ) (hp ▸ (v p).property)
    let x : s := ⟨assignmentKey i, hi⟩
    let y : s := ⟨assignmentKey j, hj⟩
    exact ⟨x, y, hp, hn.symm ▸ mem_finite_ordinal_iff.2 ⟨i, rfl⟩,
      hn.symm ▸ mem_finite_ordinal_iff.2 ⟨j, rfl⟩, (hcomp x y i j rfl rfl).2 h⟩

private theorem realize_universalRuleF {A : Type} {τ α : Ordinal.{u}}
    (hτ : Order.IsSuccLimit τ) (hα : α < τ)
    (v : A → constructibleLevel τ) (S n d T p : A) (k : ℕ)
    (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α) :
    (universalRuleF S n d T p).Realize v ↔
      (v p).val ∈ (v S).val ∧ ∃ tag U q,
        (v p).val = satRecord (k + 1) tag U q ∧
        ∀ a : Fin k → constructibleLevel α,
          tupleGraph assignmentKey a ∈ (v T).val ↔
            ∀ x : constructibleLevel α, tupleGraph assignmentKey (Fin.snoc a x) ∈ U := by
  let s := constructibleLevel τ
  have hsucc : numeral (k + 1) = insert (numeral k) (numeral k) := by
    simpa only [numeral, Nat.cast_succ] using Ordinal.toZFSet_add_one (k : Ordinal.{u})
  simp only [universalRuleF, Language.Formula.realize_inf, realize_memF,
    realize_unpackRecordF (level_transitive τ), realize_succF (level_transitive τ),
    realize_finiteOrdinalF (level_transitive τ), Sum.elim_inl, Sum.elim_inr, hn, ← hsucc]
  let truth : membershipLanguage.Formula (Option (A ⊕ Fin 4)) :=
    allF ((funcF none (some (some (.inr 0))) (some (some (.inl d))) ⊓
      subF (some none) none).imp (memF none (some (some (.inr 2)))))
  have hcomp (m i U q : s) (hm : m.val = numeral (k + 1)) :
      (assignmentsF (.inl n) (.inl d) ((memF none (some (.inl T))).iff truth)).Realize
            (Sum.elim v (Fin.cons m (tuple3 i U q))) ↔
        ∀ a : Fin k → constructibleLevel α,
          tupleGraph assignmentKey a ∈ (v T).val ↔
            ∀ x : constructibleLevel α, tupleGraph assignmentKey (Fin.snoc a x) ∈ U.val := by
    apply realize_graph_comparison hτ hα (Sum.elim v (Fin.cons m (tuple3 i U q)))
      (.inl n) (.inl d) (.inl T) k hn hd
    intro a ha
    simp only [truth, realize_allF, Language.Formula.realize_imp, Language.Formula.realize_inf,
      realize_funcF (level_transitive τ), realize_subF (level_transitive τ), realize_memF,
      Option.elim, Sum.elim_inl, hd]
    change (∀ g : s, ZFSet.IsFunc m.val (constructibleLevel α) g.val ∧
      tupleGraph assignmentKey a ⊆ g.val → g.val ∈ U.val) ↔ _
    rw [hm]
    exact graph_universal_rule hτ hα a U.val
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · rintro ⟨m, i, U, q, hp, hm, ⟨tag, hi⟩, h⟩
    change m.val = numeral (k + 1) at hm
    change i.val = numeral tag at hi
    exact ⟨tag, U.val, q.val, by rw [hp, hm, hi]; rfl, (hcomp m i U q hm).1 h⟩
  · rintro ⟨tag, U, q, hp, h⟩
    obtain ⟨hm, hrest⟩ := pair_components_in (level_transitive τ) (hp ▸ (v p).property)
    obtain ⟨hi, hrest⟩ := pair_components_in (level_transitive τ) hrest
    obtain ⟨hU, hq⟩ := pair_components_in (level_transitive τ) hrest
    exact ⟨⟨_, hm⟩, ⟨_, hi⟩, ⟨_, hU⟩, ⟨_, hq⟩, hp, rfl, ⟨tag, rfl⟩,
      (hcomp ⟨_, hm⟩ ⟨_, hi⟩ ⟨_, hU⟩ ⟨_, hq⟩ rfl).2 h⟩

private theorem realize_implicationRuleF {A : Type} {τ α : Ordinal.{u}}
    (hτ : Order.IsSuccLimit τ) (hα : α < τ)
    (v : A → constructibleLevel τ) (S n d T p : A) (k : ℕ)
    (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α) :
    (implicationRuleF S n d T p).Realize v ↔
      ∃ i j U V q w,
        satRecord k i U q ∈ (v S).val ∧ satRecord k j V w ∈ (v S).val ∧
        (v p).val = ZFSet.pair (satRecord k i U q) (satRecord k j V w) ∧
        ∀ a : Fin k → constructibleLevel α, tupleGraph assignmentKey a ∈ (v T).val ↔
          (tupleGraph assignmentKey a ∈ U → tupleGraph assignmentKey a ∈ V) := by
  let s := constructibleLevel τ
  simp only [implicationRuleF, realize_unpackPairF (level_transitive τ),
    realize_unpackRecordF (level_transitive τ), Language.Formula.realize_inf, realize_memF,
    realize_eqF, realize_finiteOrdinalF (level_transitive τ), Sum.elim_inl, Sum.elim_inr,
    Subtype.ext_iff, hn]
  have hcomp (r t m i U q m' j V w : s) :
      (assignmentsF (.inl (.inl (.inl n))) (.inl (.inl (.inl d)))
        ((memF none (some (.inl (.inl (.inl T))))).iff
          ((memF none (some (.inl (.inr (2 : Fin 4))))).imp
            (memF none (some (.inr (2 : Fin 4))))))).Realize
          (Sum.elim (Sum.elim (Sum.elim v (tuple2 r t)) (Fin.cons m (tuple3 i U q)))
            (Fin.cons m' (tuple3 j V w))) ↔
        ∀ a : Fin k → constructibleLevel α, tupleGraph assignmentKey a ∈ (v T).val ↔
          (tupleGraph assignmentKey a ∈ U.val → tupleGraph assignmentKey a ∈ V.val) := by
    apply realize_graph_comparison hτ hα
      (Sum.elim (Sum.elim (Sum.elim v (tuple2 r t)) (Fin.cons m (tuple3 i U q)))
        (Fin.cons m' (tuple3 j V w))) (.inl (.inl (.inl n))) (.inl (.inl (.inl d)))
        (.inl (.inl (.inl T))) k hn hd
    intro a ha
    simp only [Language.Formula.realize_imp, realize_memF, Option.elim, Sum.elim_inl, Sum.elim_inr]
    try rfl
  constructor
  · rintro ⟨r, t, hp, hr, ht, m, i, U, q, he, m', j, V, w, he', ⟨hm, hm'⟩,
      ⟨⟨i', hi⟩, ⟨j', hj⟩⟩, h⟩
    change r.val = ZFSet.pair m.val (ZFSet.pair i.val (ZFSet.pair U.val q.val)) at he
    change t.val = ZFSet.pair m'.val (ZFSet.pair j.val (ZFSet.pair V.val w.val)) at he'
    change m.val = numeral k at hm
    change m'.val = numeral k at hm'
    change i.val = numeral i' at hi
    change j.val = numeral j' at hj
    have e : r.val = satRecord k i' U.val q.val := by rw [he, hm, hi]; rfl
    have e' : t.val = satRecord k j' V.val w.val := by rw [he', hm', hj]; rfl
    exact ⟨i', j', U.val, V.val, q.val, w.val, e ▸ hr, e' ▸ ht,
      by rw [hp, e, e'], (hcomp r t m i U q m' j V w).1 h⟩
  · rintro ⟨i, j, U, V, q, w, hr, ht, hp, h⟩
    obtain ⟨hrτ, htτ⟩ := pair_components_in (level_transitive τ) (hp ▸ (v p).property)
    obtain ⟨hm, hrest⟩ := pair_components_in (level_transitive τ) hrτ
    obtain ⟨hi, hrest⟩ := pair_components_in (level_transitive τ) hrest
    obtain ⟨hU, hq⟩ := pair_components_in (level_transitive τ) hrest
    obtain ⟨hm', hrest⟩ := pair_components_in (level_transitive τ) htτ
    obtain ⟨hj, hrest⟩ := pair_components_in (level_transitive τ) hrest
    obtain ⟨hV, hw⟩ := pair_components_in (level_transitive τ) hrest
    exact ⟨⟨_, hrτ⟩, ⟨_, htτ⟩, hp, hr, ht, ⟨_, hm⟩, ⟨_, hi⟩, ⟨_, hU⟩, ⟨_, hq⟩, rfl,
      ⟨_, hm'⟩, ⟨_, hj⟩, ⟨_, hV⟩, ⟨_, hw⟩, rfl, ⟨rfl, rfl⟩,
      ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, (hcomp _ _ _ _ _ _ _ _ _ _).2 h⟩

private theorem realize_checkedNodeF {A : Type} {τ α : Ordinal.{u}}
    (hτ : Order.IsSuccLimit τ) (hα : α < τ) (v : A → constructibleLevel τ)
    (S d r : A) (hd : (v d).val = constructibleLevel α) :
    (checkedNodeF S d r).Realize v ↔ SatRule α (v S).val (v r).val := by
  let s := constructibleLevel τ
  let j (i : Fin 4) : A ⊕ Fin 4 := .inr i
  let env (n i T p : s) := Sum.elim v (Fin.cons n (tuple3 i T p))
  have h (n i T p : s) (k : ℕ) (hn : n.val = numeral k) :
      ((numeralF 0 (j 1) ⊓
        (zeroF (j 3) ⊓ assignmentsF (j 0) (.inl d) (memF none (some (j 2))).not)) ⊔
       ((numeralF 1 (j 1) ⊓ atomicRuleF (j 0) (.inl d) (j 2) (j 3) eqF) ⊔
        ((numeralF 2 (j 1) ⊓ atomicRuleF (j 0) (.inl d) (j 2) (j 3) memF) ⊔
         ((numeralF 3 (j 1) ⊓ implicationRuleF (.inl S) (j 0) (.inl d) (j 2) (j 3)) ⊔
          (numeralF 4 (j 1) ⊓ universalRuleF (.inl S) (j 0) (.inl d) (j 2) (j 3)))))).Realize
        (env n i T p) ↔
      SatRule α (v S).val (ZFSet.pair n.val (ZFSet.pair i.val (ZFSet.pair T.val p.val))) := by
    have heq := realize_atomicRuleF hτ hα (env n i T p) (j 0) (.inl d) (j 2) (j 3)
      k hn hd eqF (· = ·) (fun w x y => (realize_eqF w x y).trans Subtype.ext_iff)
    have hmem := realize_atomicRuleF hτ hα (env n i T p) (j 0) (.inl d) (j 2) (j 3)
      k hn hd memF (· ∈ ·) realize_memF
    have hfalse := realize_falsumRuleF hτ hα (env n i T p) (j 0) (.inl d) (j 2) (j 3) k hn hd
    have himp := realize_implicationRuleF hτ hα (env n i T p) (.inl S) (j 0) (.inl d) (j 2) (j 3) k hn hd
    have hall := realize_universalRuleF hτ hα (env n i T p) (.inl S) (j 0) (.inl d) (j 2) (j 3) k hn hd
    simp only [Language.Formula.realize_sup, Language.Formula.realize_inf,
      realize_numeralF (level_transitive τ), hfalse, heq, hmem, himp, hall]
    change ((i.val = numeral 0 ∧ p.val = ∅ ∧ _) ∨
      ((i.val = numeral 1 ∧ _) ∨ ((i.val = numeral 2 ∧ _) ∨
        ((i.val = numeral 3 ∧ _) ∨ (i.val = numeral 4 ∧ _))))) ↔ _
    constructor
    · rintro (⟨hi, hp, hc⟩ | ⟨hi, a, b, hp, hc⟩ | ⟨hi, a, b, hp, hc⟩ |
        ⟨hi, t, t', U, V, q, w, hU, hV, hp, hc⟩ | ⟨hi, hpS, t, U, q, hp, hc⟩)
      · rw [hn, hi, hp]
        exact .falsum k T.val hc
      · change p.val = _ at hp
        rw [hn, hi, hp]
        exact .equal k a b T.val (fun v => (hc v).trans Subtype.ext_iff.symm)
      · change p.val = _ at hp
        rw [hn, hi, hp]
        exact .member k a b T.val hc
      · change p.val = _ at hp
        rw [hn, hi, hp]
        exact .imp k t t' T.val U V q w hU hV hc
      · change p.val = _ at hp
        change p.val ∈ (v S).val at hpS
        rw [hp] at hpS
        rw [hn, hi, hp]
        exact .all k t T.val U q hpS hc
    · generalize he : ZFSet.pair n.val (ZFSet.pair i.val (ZFSet.pair T.val p.val)) = x
      intro hx
      obtain ⟨m, U, hc⟩ | ⟨m, a, b, U, hc⟩ | ⟨m, a, b, U, hc⟩ |
        ⟨m, t, t', U, V, W, q, w, hV, hW, hc⟩ | ⟨m, t, U, V, q, hV, hc⟩ := hx
      all_goals
        obtain ⟨hm, htail⟩ := ZFSet.pair_inj.1 he
        obtain ⟨hi, htail⟩ := ZFSet.pair_inj.1 htail
        obtain ⟨hU, hp⟩ := ZFSet.pair_inj.1 htail
        have hm' := Nat.cast_injective (Ordinal.toZFSet_injective (hn.symm.trans hm))
        subst m
        subst U
      · exact Or.inl ⟨hi, hp, hc⟩
      · exact Or.inr (Or.inl ⟨hi, a, b, hp, fun v => (hc v).trans Subtype.ext_iff⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hi, a, b, hp, hc⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, t, t', V, W, q, w, hV, hW, hp, hc⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hp.symm ▸ hV, t, V, q, hp, hc⟩)))
  simp only [checkedNodeF, realize_unpackRecordF (level_transitive τ),
    Language.Formula.realize_inf, realize_finiteOrdinalF (level_transitive τ), Sum.elim_inr]
  change (∃ n i T p : s, (v r).val = ZFSet.pair n.val (ZFSet.pair i.val (ZFSet.pair T.val p.val)) ∧
    (∃ k, n.val = numeral k) ∧ _) ↔ _
  constructor
  · rintro ⟨n, i, T, p, he, ⟨k, hn⟩, hc⟩
    exact he.symm ▸ (h n i T p k hn).1 hc
  · intro hr
    have hs (z : ZFSet.{u}) (hz : SatRule α (v S).val z) :
        ∃ k t U q, z = satRecord k t U q := by
      cases hz <;> exact ⟨_, _, _, _, rfl⟩
    obtain ⟨k, t, U, q, he⟩ := hs _ hr
    obtain ⟨hn, htail⟩ := pair_components_in (level_transitive τ) (he ▸ (v r).property)
    obtain ⟨hi, htail⟩ := pair_components_in (level_transitive τ) htail
    obtain ⟨hT, hp⟩ := pair_components_in (level_transitive τ) htail
    exact ⟨⟨_, hn⟩, ⟨_, hi⟩, ⟨_, hT⟩, ⟨_, hp⟩, he, ⟨k, rfl⟩,
      (h ⟨_, hn⟩ ⟨_, hi⟩ ⟨_, hT⟩ ⟨_, hp⟩ k rfl).2 (by
        change SatRule α (v S).val (satRecord k t U q)
        exact he ▸ hr)⟩

private theorem realize_truthTablesF {τ : Ordinal.{u}} (d n T : constructibleLevel τ) :
    truthTablesF.Realize (tuple3 d n T) ↔ ∃ S : constructibleLevel τ,
      (∀ r : constructibleLevel τ, r.val ∈ S.val →
        (checkedNodeF (some none) (some (some (0 : Fin 3))) none).Realize
          (fun i => i.elim r (fun j => j.elim S (tuple3 d n T)))) ∧
      ∃ r : constructibleLevel τ, r.val ∈ S.val ∧ ∃ tag p : constructibleLevel τ,
        r.val = ZFSet.pair n.val (ZFSet.pair tag.val (ZFSet.pair T.val p.val)) := by
  simp only [truthTablesF, realize_exF, Language.Formula.realize_inf, realize_allF,
    Language.Formula.realize_imp, realize_memF, realize_unpackRecordF (level_transitive τ),
    realize_eqF, Sum.elim_inl, Sum.elim_inr, Option.elim]
  change (∃ S : constructibleLevel τ, _ ∧ ∃ r : constructibleLevel τ, r.val ∈ S.val ∧
    ∃ m tag U p : constructibleLevel τ, _ ∧ m = n ∧ U = T) ↔ _
  exact exists_congr (fun S => and_congr_right (fun _ => exists_congr (fun r =>
    and_congr_right (fun _ => ⟨
      fun ⟨m, tag, U, p, h, hm, hU⟩ => ⟨tag, p, hm ▸ hU ▸ h⟩,
      fun ⟨tag, p, h⟩ => ⟨n, tag, T, p, h, rfl, rfl⟩⟩))))

private theorem uniform_truthTables_of_nodes
    (nodes : ∀ {τ α : Ordinal.{u}}, Order.IsSuccLimit τ → α < τ →
      ∀ (S d r n T : constructibleLevel τ), d.val = constructibleLevel α →
      ((checkedNodeF (some none) (some (some (0 : Fin 3))) none).Realize
          (fun i => i.elim r (fun j => j.elim S (tuple3 d n T))) ↔ SatRule α S.val r.val)) :
    UniformTruthTables.{u} truthTablesF := by
  intro τ hτ α hα d n T hd
  have hnodes (S r : constructibleLevel τ) :
      ((checkedNodeF (some none) (some (some (0 : Fin 3))) none).Realize
          (fun i => i.elim r (fun j => j.elim S (tuple3 d n T))) ↔ SatRule α S.val r.val) :=
    nodes hτ hα S d r n T hd
  rw [realize_truthTablesF]
  constructor
  · rintro ⟨S, hS, r, hr, tag, p, he⟩
    have hclosed (x : ZFSet.{u}) (hx : x ∈ S.val) : SatRule α S.val x := by
      let x' : constructibleLevel τ := ⟨x, (level_transitive τ).mem_trans hx S.property⟩
      exact (hnodes S x').1 (hS x' hx)
    have hfields (x : ZFSet.{u}) (h : SatRule α S.val x) : ∃ m i U q, x = satRecord m i U q := by
      cases h <;> exact ⟨_, _, _, _, rfl⟩
    obtain ⟨m, i, U, q, hs⟩ := hfields _ (hclosed r.val hr)
    have hn' : n.val = numeral m := (ZFSet.pair_inj.1 (he.symm.trans hs)).1
    have hT' : T.val = U := (ZFSet.pair_inj.1 (ZFSet.pair_inj.1
      (ZFSet.pair_inj.1 (he.symm.trans hs)).2).2).1
    rw [hs] at hr
    obtain ⟨φ, hφ⟩ := truthFormula_of_certificate hclosed m i U q hr
    exact ⟨m, φ, hn', fun a => hT' ▸ hφ a⟩
  · rintro ⟨m, φ, hn, hφ⟩
    let ψ : membershipLanguage.BoundedFormula (Fin m) 0 := φ
    obtain ⟨S, hSτ, hroot, hS⟩ := closed_certificate_of_formula hτ hα ψ
    obtain ⟨i, q, he⟩ := satisfactionTree_fields (α := α) ψ
    simp only [Nat.add_zero] at he
    have htree := (level_transitive τ).mem_trans hroot hSτ
    have htag : numeral i ∈ constructibleLevel τ := ordinal_mem_level.2
      ((Ordinal.natCast_lt_omega0 _).trans_le (Ordinal.omega0_le_of_isSuccLimit hτ))
    have hq : q ∈ constructibleLevel τ := (pair_components_in (level_transitive τ)
      (pair_components_in (level_transitive τ)
        (pair_components_in (level_transitive τ) (he ▸ htree)).2).2).2
    let root := satRecord m i T.val q
    have hrt := satRecord_mem hτ (Ordinal.omega0_le_of_isSuccLimit hτ) m i T.property hq
    have hrule : SatRule α S root := (hS _ hroot).replaceTable m i _ q T.val he (fun a => by
      rw [mem_assignmentTruthTable, realize_stageFormula]
      exact (hφ a).trans (Language.Formula.boundedFormula_realize_eq_realize _ _ _).symm)
    let s : constructibleLevel τ := ⟨insert root S, insert_mem_limit hτ hrt hSτ⟩
    let r : constructibleLevel τ := ⟨root, hrt⟩
    have hs : S ⊆ s.val := fun _ hx => ZFSet.mem_insert_iff.2 (Or.inr hx)
    refine ⟨s, ?_, r, ZFSet.mem_insert_iff.2 (Or.inl rfl),
      ⟨numeral i, htag⟩, ⟨q, hq⟩, ?_⟩
    · intro x hx
      apply (hnodes s x).2
      rcases ZFSet.mem_insert_iff.1 hx with h | h
      · exact h.symm ▸ hrule.mono hs
      · exact (hS x.val h).mono hs
    · change root = ZFSet.pair n.val _
      rw [hn]
      rfl

private theorem uniform_defStep : UniformDefStep.{u} (defStepF truthTablesF) := by
  apply definition_of_Def_of_uniform_tables
  apply uniform_truthTables_of_nodes
  intro τ α hτ hα S d r n T hd
  exact realize_checkedNodeF hτ hα _ (some none) (some (some (0 : Fin 3))) none hd

theorem realize_relativizeB_cut {A : Type} {n : ℕ}
    (φ : membershipLanguage.BoundedFormula A n) {s d t : ZFSet.{u}}
    (hd : d ∈ t) (hst : s ⊆ t) (hcut : ∀ y : t, y.val ∈ s ↔ y.val ∈ d) (v : A → s) (xs : Fin n → s) :
    (relativizeB φ).Realize
        (fun i => i.elim (⟨d, hd⟩ : t) (fun a => ⟨(v a).val, hst (v a).property⟩))
        (fun i => ⟨(xs i).val, hst (xs i).property⟩) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | @equal k t₁ t₂ =>
    rw [relativizeB, realize_renameB]
    let inc : s → t := fun a => ⟨a.val, hst a.property⟩
    have hv (i : A ⊕ Fin k) : (Sum.elim (inc ∘ v) (inc ∘ xs) i).val =
        (Sum.elim v xs i).val := by
      cases i <;> rfl
    change t₁.realize (Sum.elim (inc ∘ v) (inc ∘ xs)) =
        t₂.realize (Sum.elim (inc ∘ v) (inc ∘ xs)) ↔ _
    simp only [Language.BoundedFormula.Realize, Subtype.ext_iff,
      realize_term_congr _ _ hv t₁, realize_term_congr _ _ hv t₂]
  | @rel k l R ts =>
    rw [relativizeB, realize_renameB]
    let inc : s → t := fun a => ⟨a.val, hst a.property⟩
    have hv (i : A ⊕ Fin k) : (Sum.elim (inc ∘ v) (inc ∘ xs) i).val =
        (Sum.elim v xs i).val := by
      cases i <;> rfl
    change MembershipSymbol _ at R
    cases R
    change ((ts 0).realize (Sum.elim (inc ∘ v) (inc ∘ xs))).val ∈
        ((ts 1).realize (Sum.elim (inc ∘ v) (inc ∘ xs))).val ↔
      ((ts 0).realize (Sum.elim v xs)).val ∈ ((ts 1).realize (Sum.elim v xs)).val
    rw [realize_term_congr _ _ hv (ts 0), realize_term_congr _ _ hv (ts 1)]
  | imp φ ψ ihφ ihψ =>
    simp only [relativizeB, Language.BoundedFormula.realize_imp, ihφ, ihψ]
  | @all n φ ih =>
    let inc : s → t := fun a => ⟨a.val, hst a.property⟩
    let w : Option A → t := fun i => i.elim ⟨d, hd⟩ (inc ∘ v)
    have hguard (y : t) :
        (memB (.inr (Fin.last n)) (.inl none)).Realize w (Fin.snoc (inc ∘ xs) y) ↔
          y.val ∈ s := by
      simp only [realize_memB, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
      exact (hcut y).symm
    change ((memB (.inr (Fin.last n)) (.inl none)).imp (relativizeB φ)).all.Realize
      w (inc ∘ xs) ↔ _
    simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp, hguard]
    have hsnoc (y : s) : inc ∘ Fin.snoc xs y = Fin.snoc (inc ∘ xs) (inc y) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
    have hcompare (y : s) :
        (relativizeB φ).Realize w (Fin.snoc (inc ∘ xs) (inc y)) ↔
          φ.Realize v (Fin.snoc xs y) := by
      rw [← hsnoc]
      exact ih (Fin.snoc xs y)
    exact ⟨fun h y => (hcompare y).1 (h (inc y) y.property),
      fun h y hy => (hcompare ⟨y.val, hy⟩).2 (h ⟨y.val, hy⟩)⟩

theorem realize_relativizeF_cut {A : Type} (φ : membershipLanguage.Formula A)
    {s d t : ZFSet.{u}} (hd : d ∈ t) (hst : s ⊆ t)
    (hcut : ∀ y : t, y.val ∈ s ↔ y.val ∈ d) (v : A → s) :
    (relativizeF φ).Realize
        (fun i => i.elim (⟨d, hd⟩ : t) (fun a => ⟨(v a).val, hst (v a).property⟩)) ↔
      φ.Realize v := by
  simpa only [Language.Formula.boundedFormula_realize_eq_realize, relativizeF] using
    realize_relativizeB_cut φ hd hst hcut v Fin.elim0

def ElementaryIn {s t : ZFSet.{u}} (hst : s ⊆ t) : Prop :=
  ∀ {A : Type} (φ : membershipLanguage.Formula A) (v : A → s),
    φ.Realize (fun a => ⟨(v a).val, hst (v a).property⟩ : A → t) ↔ φ.Realize v

theorem ElementaryIn.witness {s t : ZFSet.{u}} {hst : s ⊆ t}
    (he : ElementaryIn hst) {A : Type} (φ : membershipLanguage.Formula (Option A))
    (v : A → s)
    (h : ∃ x : t, φ.Realize (fun i => i.elim x (fun a => ⟨(v a).val, hst (v a).property⟩))) :
    ∃ x : s, φ.Realize
      (fun i => i.elim ⟨x.val, hst x.property⟩ (fun a => ⟨(v a).val, hst (v a).property⟩) :
        Option A → t) := by
  obtain ⟨x, hx⟩ := (realize_exF v φ).1 ((he (exF φ) v).1 ((realize_exF _ φ).2 h))
  have hw : (fun i => ⟨(i.elim x v).val, hst (i.elim x v).property⟩ : Option A → t) =
      fun i => i.elim ⟨x.val, hst x.property⟩ (fun a => ⟨(v a).val, hst (v a).property⟩) := by
    funext i
    cases i <;> rfl
  exact ⟨x, hw ▸ (he φ (fun i => i.elim x v)).2 hx⟩

noncomputable def membersIn (s d : ZFSet.{u}) : ZFSet.{u} :=
  s.sep fun y => y ∈ d

theorem membersIn_left (s d : ZFSet.{u}) : membersIn s d ⊆ s :=
  fun _ h => (ZFSet.mem_sep.1 h).1

theorem membersIn_right (s d : ZFSet.{u}) : membersIn s d ⊆ d :=
  fun _ h => (ZFSet.mem_sep.1 h).2

def extensionalityF : membershipLanguage.Formula (Fin 2) :=
  (allF ((memF none (some 0)).iff (memF none (some 1)))).imp (eqF 0 1)

theorem realize_extensionalityF {s : ZFSet.{u}} (a b : s) :
    extensionalityF.Realize (tuple2 a b) ↔
      (∀ x : s, x.val ∈ a.val ↔ x.val ∈ b.val) → a = b := by
  simp only [extensionalityF, Language.Formula.realize_imp, realize_allF,
    Language.Formula.realize_iff, realize_memF, realize_eqF, Option.elim]
  rfl

theorem extensional_of_elementary {s t : ZFSet.{u}} (ht : t.IsTransitive) {hst : s ⊆ t}
    (he : ElementaryIn hst) (a b : s) :
    (∀ x : s, x.val ∈ a.val ↔ x.val ∈ b.val) → a = b := by
  apply (realize_extensionalityF a b).1
  apply (he extensionalityF (tuple2 a b)).1
  change extensionalityF.Realize (tuple2 (⟨a.val, hst a.property⟩ : t) ⟨b.val, hst b.property⟩)
  apply (realize_extensionalityF _ _).2
  intro h
  apply Subtype.ext
  exact ext_in (ht _ (hst a.property)) (ht _ (hst b.property)) h

def definesSubsetRelabel {P : Type} : Option (Option P) → Option (P ⊕ Fin 2)
  | none => some (.inr 0)
  | some none => none
  | some (some p) => some (.inl p)

def definesSubsetF {P : Type} (φ : membershipLanguage.Formula (Option P)) :
    membershipLanguage.Formula (P ⊕ Fin 2) :=
  allF ((memF none (some (.inr 1))).imp (memF none (some (.inr 0)))) ⊓
    (allF ((memF none (some (.inr 0))).imp
      ((memF none (some (.inr 1))).iff ((relativizeF φ).relabel definesSubsetRelabel))))

theorem realize_definesSubsetF {P : Type} {s : ZFSet.{u}}
    (φ : membershipLanguage.Formula (Option P)) (d b : s)
    (p : P → membersIn s d.val) :
    (definesSubsetF φ).Realize
      (Sum.elim (fun a => ⟨(p a).val, membersIn_left s d.val (p a).property⟩) (tuple2 d b)) ↔
      (∀ x : s, x.val ∈ b.val → x.val ∈ d.val) ∧
        ∀ x : membersIn s d.val, x.val ∈ b.val ↔ φ.Realize (fun i => i.elim x p) := by
  let v : P ⊕ Fin 2 → s :=
    Sum.elim (fun a => ⟨(p a).val, membersIn_left s d.val (p a).property⟩) (tuple2 d b)
  have hcut (x : s) : x.val ∈ membersIn s d.val ↔ x.val ∈ d.val :=
    ZFSet.mem_sep.trans ⟨And.right, fun hx => ⟨x.property, hx⟩⟩
  have hcomp (x : s) (hx : x.val ∈ d.val) :
      (relativizeF φ).Realize ((fun i => i.elim x v) ∘ definesSubsetRelabel) ↔
        φ.Realize (fun i => i.elim ⟨x.val, (hcut x).2 hx⟩ p) := by
    have he : ((fun i => i.elim x v) ∘ definesSubsetRelabel) =
        fun i : Option (Option P) => i.elim d (fun j => j.elim x (fun a => v (.inl a))) := by
      funext i
      rcases i with _ | (_ | a) <;> rfl
    rw [he]
    let w : Option P → membersIn s d.val := fun i => i.elim ⟨x.val, (hcut x).2 hx⟩ p
    have hw : (fun i : Option (Option P) => i.elim d (fun j => j.elim x (fun a => v (.inl a)))) =
        fun i => i.elim d (fun a => ⟨(w a).val, membersIn_left s d.val (w a).property⟩) := by
      funext i
      rcases i with _ | (_ | a) <;> rfl
    rw [hw]
    exact realize_relativizeF_cut φ d.property (membersIn_left s d.val) hcut w
  change (definesSubsetF φ).Realize v ↔ _
  simp only [definesSubsetF, Language.Formula.realize_inf, realize_allF,
    Language.Formula.realize_imp, Language.Formula.realize_iff, realize_memF,
    Language.Formula.realize_relabel, Option.elim]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h x
    let y : s := ⟨x.val, membersIn_left s d.val x.property⟩
    have hy : y.val ∈ d.val := membersIn_right s d.val x.property
    exact (h y hy).trans (hcomp y hy)
  · intro h x hx
    exact (h ⟨x.val, (hcut x).2 hx⟩).trans (hcomp x hx).symm

/-
Collapse an elementary substructure by recursion on membership.
Along the level sequence the collapse respects the construction
of L. A graph between ordinals is fixed when the substructure
contains every element of its domain and codomain.
-/

theorem restrictedMem_wf (X : ZFSet.{u}) : WellFounded (fun a b : X => a.val ∈ b.val) :=
  InvImage.wf Subtype.val ZFSet.mem_wf

noncomputable def collapse {X : ZFSet.{u}} (a : X) : ZFSet.{u} :=
  (restrictedMem_wf X).fix (fun a f => ZFSet.range
    (fun b : {b : X // b.val ∈ a.val} => f b.val b.property)) a

theorem mem_collapse {X : ZFSet.{u}} (a : X) (x : ZFSet.{u}) :
    x ∈ collapse a ↔ ∃ b : X, b.val ∈ a.val ∧ collapse b = x := by
  unfold collapse at *
  conv_lhs => rw [WellFounded.fix_eq]
  simp only [ZFSet.mem_range, Subtype.exists, exists_prop]

def RestrictedExtensional (X : ZFSet.{u}) : Prop :=
  ∀ a b : X, (∀ x : X, x.val ∈ a.val ↔ x.val ∈ b.val) → a = b

theorem collapse_injective {X : ZFSet.{u}} (hX : RestrictedExtensional X) :
    Function.Injective (collapse (X := X)) := by
  intro a
  induction a using (restrictedMem_wf X).induction with
  | h a ih =>
    intro b hab
    apply hX
    intro x
    constructor
    · intro hxa
      have hx : collapse x ∈ collapse a := (mem_collapse a _).2 ⟨x, hxa, rfl⟩
      obtain ⟨y, hy, hxy⟩ := (mem_collapse b _).1 (hab ▸ hx)
      exact (ih x hxa hxy.symm).symm ▸ hy
    · intro hxb
      have hx : collapse x ∈ collapse b := (mem_collapse b _).2 ⟨x, hxb, rfl⟩
      obtain ⟨y, hy, hxy⟩ := (mem_collapse a _).1 (hab.symm ▸ hx)
      exact ih y hy hxy ▸ hy

theorem collapse_mem_collapse {X : ZFSet.{u}} (hX : RestrictedExtensional X) (a b : X) :
    collapse a ∈ collapse b ↔ a.val ∈ b.val := by
  refine ⟨?_, fun hab => (mem_collapse b _).2 ⟨a, hab, rfl⟩⟩
  intro h
  obtain ⟨x, hxb, hxa⟩ := (mem_collapse b _).1 h
  exact collapse_injective hX hxa ▸ hxb

noncomputable def collapsedModel (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (collapse (X := X))

theorem collapse_eq_of_transitive {X B : ZFSet.{u}} (hB : B.IsTransitive) (hBX : B ⊆ X)
    (a : X) (ha : a.val ∈ B) : collapse a = a.val := by
  induction a using (restrictedMem_wf X).induction with
  | h a ih =>
    ext x
    rw [mem_collapse]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [ih b hb (hB.mem_trans hb ha)]
      exact hb
    · intro hx
      have hxB := hB.mem_trans hx ha
      let b : X := ⟨x, hBX hxB⟩
      exact ⟨b, hx, ih b hx hxB⟩

theorem collapse_isOrdinal {X : ZFSet.{u}} (a : X) (ha : a.val.IsOrdinal) :
    (collapse a).IsOrdinal := by
  induction a using (restrictedMem_wf X).induction with
  | h a ih =>
    apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.2
    constructor
    · intro y hy x hx
      obtain ⟨b, hb, rfl⟩ := (mem_collapse a y).1 hy
      obtain ⟨c, hc, rfl⟩ := (mem_collapse b x).1 hx
      exact (mem_collapse a _).2 ⟨c, ha.mem_trans hc hb, rfl⟩
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := (mem_collapse a y).1 hy
      exact ih b hb (ha.mem hb)

noncomputable def collapseTo {X : ZFSet.{u}} (a : X) : collapsedModel X :=
  ⟨collapse a, ZFSet.mem_range.2 ⟨a, rfl⟩⟩

noncomputable def collapseEquiv {X : ZFSet.{u}} (hX : RestrictedExtensional X) :
    X ≃[membershipLanguage] collapsedModel X where
  toEquiv := Equiv.ofBijective collapseTo
    ⟨fun _ _ h => collapse_injective hX (congrArg Subtype.val h),
      fun y => by
        obtain ⟨x, hx⟩ := ZFSet.mem_range.1 y.property
        exact ⟨x, Subtype.ext hx⟩⟩
  map_fun' := fun f => nomatch f
  map_rel' := fun r xs => by
    change MembershipSymbol _ at r
    cases r
    exact collapse_mem_collapse hX (xs 0) (xs 1)

private theorem mem_membersIn_iff {X d x : ZFSet.{u}} :
    x ∈ membersIn X d ↔ x ∈ X ∧ x ∈ d := ZFSet.mem_sep

private def cutInclude {X d : ZFSet.{u}} (x : membersIn X d) : X :=
  ⟨x.val, membersIn_left X d x.property⟩

private noncomputable def collapseCut {X : ZFSet.{u}} (hX : RestrictedExtensional X) (d : X) :
    membersIn X d.val ≃[membershipLanguage] collapse d where
  toEquiv := Equiv.ofBijective
    (fun x => ⟨collapse (cutInclude x), (mem_collapse d _).2
      ⟨cutInclude x, membersIn_right X d.val x.property, rfl⟩⟩)
    ⟨fun x y h => Subtype.ext (congrArg (fun a : X => a.val)
      (collapse_injective hX (congrArg Subtype.val h))),
      fun y => by
        obtain ⟨x, hxd, hx⟩ := (mem_collapse d y.val).1 y.property
        exact ⟨⟨x.val, mem_membersIn_iff.2 ⟨x.property, hxd⟩⟩, Subtype.ext hx⟩⟩
  map_fun' := fun f => nomatch f
  map_rel' := fun r xs => by
    change MembershipSymbol _ at r
    cases r
    exact collapse_mem_collapse hX (cutInclude (xs 0)) (cutInclude (xs 1))

private theorem cutCollapse_mem_iff {X : ZFSet.{u}} (hX : RestrictedExtensional X)
    (d b : X) (x : membersIn X d.val) :
    ((collapseCut hX d) x).val ∈ collapse b ↔ x.val ∈ b.val :=
  collapse_mem_collapse hX (cutInclude x) b

private theorem collapse_subset_iff {X : ZFSet.{u}} (hX : RestrictedExtensional X)
    (d b : X) : collapse b ⊆ collapse d ↔ ∀ x : X, x.val ∈ b.val → x.val ∈ d.val := by
  constructor
  · intro h x hx
    exact (collapse_mem_collapse hX x d).1 (h ((collapse_mem_collapse hX x b).2 hx))
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := (mem_collapse b y).1 hy
    exact (mem_collapse d _).2 ⟨x, h x hx, rfl⟩

private theorem exists_defining_formula {s b : ZFSet.{u}} (h : b ∈ definableSubsets s) :
    ∃ (n : ℕ) (φ : membershipLanguage.Formula (Option (Fin n))) (p : Fin n → s),
      b ⊆ s ∧ ∀ x : s, x.val ∈ b ↔ φ.Realize (fun i => i.elim x p) := by
  obtain ⟨hs, n, φ, p, hp⟩ := ZFSet.mem_sep.1 h
  refine ⟨n, φ.relabel (Fin.cases none some), p, ZFSet.mem_powerset.1 hs, fun x => ?_⟩
  rw [Language.Formula.realize_relabel, hp x]
  have hv : Fin.cons x p =
      (fun i : Option (Fin n) => i.elim x p) ∘ Fin.cases none some := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hv]

private noncomputable def definesWithParametersF {A : Type} {n : ℕ}
    (φ : membershipLanguage.Formula (Option (Fin n))) (d b : A) : membershipLanguage.Formula A :=
  ((Language.Formula.iInf (fun i : Fin n => memF (.inr i) (.inl d))) ⊓
    (definesSubsetF φ).relabel (Sum.elim Sum.inr (Sum.inl ∘ tuple2 d b))).iExs (Fin n)

private theorem realize_definesWithParametersF {A : Type} {s : ZFSet.{u}} {n : ℕ}
    (φ : membershipLanguage.Formula (Option (Fin n))) (v : A → s) (d b : A) :
    (definesWithParametersF φ d b).Realize v ↔
    ∃ p : Fin n → membersIn s (v d).val,
      (∀ x : s, x.val ∈ (v b).val → x.val ∈ (v d).val) ∧
      ∀ x : membersIn s (v d).val, x.val ∈ (v b).val ↔ φ.Realize (fun i => i.elim x p) := by
  simp only [definesWithParametersF, Language.Formula.realize_iExs, Language.Formula.realize_inf,
    Language.Formula.realize_iInf, realize_memF, Language.Formula.realize_relabel, Sum.elim_inl,
    Sum.elim_inr]
  have hreal (p : Fin n → membersIn s (v d).val) :
      (definesSubsetF φ).Realize
          (Sum.elim v (fun i => cutInclude (p i)) ∘
            Sum.elim Sum.inr (Sum.inl ∘ tuple2 d b)) ↔
        (∀ x : s, x.val ∈ (v b).val → x.val ∈ (v d).val) ∧
        ∀ x : membersIn s (v d).val, x.val ∈ (v b).val ↔ φ.Realize (fun i => i.elim x p) := by
    have hv : (Sum.elim v (fun i => cutInclude (p i)) ∘
          Sum.elim Sum.inr (Sum.inl ∘ tuple2 d b)) =
        Sum.elim (fun i => cutInclude (p i)) (tuple2 (v d) (v b)) := by
      funext i
      rcases i with i | i
      · rfl
      · exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
    rw [hv]
    exact realize_definesSubsetF φ (v d) (v b) p
  constructor
  · rintro ⟨p, hd, hp⟩
    let p' (i : Fin n) : membersIn s (v d).val := ⟨(p i).val, mem_membersIn_iff.2 ⟨(p i).property, hd i⟩⟩
    exact ⟨p', (hreal p').1 hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨fun i => cutInclude (p i), fun i => membersIn_right _ _ (p i).property, (hreal p).2 hp⟩

private noncomputable def cutInclusion {s d : ZFSet.{u}} (hd : d ⊆ s) : d ≃[membershipLanguage] membersIn s d where
  toEquiv := Equiv.ofBijective (fun x => ⟨x.val, mem_membersIn_iff.2 ⟨hd x.property, x.property⟩⟩)
    ⟨fun _ _ h => Subtype.ext (congrArg (fun a : membersIn s d => a.val) h),
      fun y => ⟨⟨y.val, membersIn_right s d y.property⟩, rfl⟩⟩
  map_fun' := fun f => nomatch f
  map_rel' := fun r xs => by cases r; rfl

private theorem realize_collapseCut {X : ZFSet.{u}} (hX : RestrictedExtensional X)
    (d : X) {A : Type} (φ : membershipLanguage.Formula A) (p : A → membersIn X d.val) :
    φ.Realize (collapseCut hX d ∘ p) ↔ φ.Realize p :=
  (collapseCut hX d).toElementaryEmbedding.map_formula φ p

private theorem collapse_defines_iff {X : ZFSet.{u}} (hX : RestrictedExtensional X)
    (d b : X) {n : ℕ} (φ : membershipLanguage.Formula (Option (Fin n)))
    (p : Fin n → membersIn X d.val) :
    (∀ x : X, x.val ∈ b.val → x.val ∈ d.val) ∧
      (∀ x : membersIn X d.val, x.val ∈ b.val ↔ φ.Realize (fun i => i.elim x p)) ↔
    collapse b ⊆ collapse d ∧
      (∀ x : collapse d, x.val ∈ collapse b ↔
        φ.Realize (fun i => i.elim x (collapseCut hX d ∘ p))) := by
  let e := collapseCut hX d
  refine and_congr (collapse_subset_iff hX d b).symm ?_
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    have hv : (fun i : Option (Fin n) => i.elim (e y) (e ∘ p)) = e ∘ (fun i => i.elim y p) := by
      funext i
      cases i <;> rfl
    rw [hv, realize_collapseCut hX d, cutCollapse_mem_iff hX d b]
    exact h y
  · have hh := h (e x)
    have hv : (fun i : Option (Fin n) => i.elim (e x) (e ∘ p)) = e ∘ (fun i => i.elim x p) := by
      funext i
      cases i <;> rfl
    rwa [hv, realize_collapseCut hX d, cutCollapse_mem_iff hX d b] at hh

private theorem realize_cutInclusion {s d : ZFSet.{u}} (hd : d ⊆ s)
    {A : Type} (φ : membershipLanguage.Formula A) (p : A → d) :
    φ.Realize (cutInclusion hd ∘ p) ↔ φ.Realize p :=
  (cutInclusion hd).toElementaryEmbedding.map_formula φ p

private theorem definesWithParameters_absolute {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (he : ElementaryIn hXt) (d b : X) {n : ℕ} (φ : membershipLanguage.Formula (Option (Fin n))) :
    (definesWithParametersF φ (0 : Fin 2) 1).Realize
      (tuple2 (⟨d.val, hXt d.property⟩ : t) ⟨b.val, hXt b.property⟩) ↔
    (definesWithParametersF φ (0 : Fin 2) 1).Realize (tuple2 d b) := by
  convert he (definesWithParametersF φ (0 : Fin 2) 1) (tuple2 d b) using 2
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i

private theorem collapse_def_forward {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (hX : RestrictedExtensional X)
    (d b : X) (hb : b.val ∈ definableSubsets d.val) : collapse b ∈ definableSubsets (collapse d) := by
  obtain ⟨n, φ, p, hsub, hφ⟩ := exists_defining_formula hb
  let hd : d.val ⊆ t := ht _ (hXt d.property)
  let p' := cutInclusion hd ∘ p
  have hφ' (x : membersIn t d.val) : x.val ∈ b.val ↔ φ.Realize (fun i => i.elim x p') := by
    obtain ⟨y, rfl⟩ := (cutInclusion hd).surjective x
    have hv : (fun i : Option (Fin n) => i.elim ((cutInclusion hd) y) p') =
        cutInclusion hd ∘ (fun i => i.elim y p) := by
      funext i
      cases i <;> rfl
    rw [hv, realize_cutInclusion hd]
    exact hφ y
  have h := (realize_definesWithParametersF φ
    (tuple2 (⟨d.val, hXt d.property⟩ : t) ⟨b.val, hXt b.property⟩) 0 1).2
      ⟨p', fun _ hx => hsub hx, hφ'⟩
  obtain ⟨q, hq⟩ := (realize_definesWithParametersF φ (tuple2 d b) 0 1).1
    ((definesWithParameters_absolute he d b φ).1 h)
  obtain ⟨h₁, h₂⟩ := (collapse_defines_iff hX d b φ q).1 hq
  exact definable_of_finite h₁ φ _ h₂

private theorem reflect_defined_subset {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (d e : X)
    (heq : e.val = definableSubsets d.val) {n : ℕ}
    (φ : membershipLanguage.Formula (Option (Fin n))) (p : Fin n → membersIn X d.val) :
    ∃ b : X, b.val ∈ e.val ∧
      (∀ x : X, x.val ∈ b.val → x.val ∈ d.val) ∧
      ∀ x : membersIn X d.val, x.val ∈ b.val ↔ φ.Realize (fun i => i.elim x p) := by
  let dt : t := ⟨d.val, hXt d.property⟩
  let et : t := ⟨e.val, hXt e.property⟩
  let hd : d.val ⊆ t := ht _ dt.property
  let q (i : Fin n) : d.val := ⟨(p i).val, membersIn_right _ _ (p i).property⟩
  let c := d.val.sep (fun x => ∃ hx : x ∈ d.val, φ.Realize (fun i => i.elim ⟨x, hx⟩ q))
  have hc (x : d.val) : x.val ∈ c ↔ φ.Realize (fun i => i.elim x q) := by
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨x.property, x.property, hx⟩⟩
  have hcsub : c ⊆ d.val := fun _ h => (ZFSet.mem_sep.1 h).1
  have hce : c ∈ e.val := heq ▸ definable_of_finite hcsub φ q hc
  let ct : t := ⟨c, ht.mem_trans hce et.property⟩
  let v : Fin n ⊕ Fin 2 → X := Sum.elim (fun i => cutInclude (p i)) (tuple2 d e)
  let w : Option (Fin n ⊕ Fin 2) → t := fun i => i.elim ct (fun j => ⟨(v j).val, hXt (v j).property⟩)
  let rename : Fin n ⊕ Fin 2 → Option (Fin n ⊕ Fin 2) :=
    Sum.elim (some ∘ Sum.inl) (Fin.cases (some (.inr 0)) (fun _ => none))
  let ψ := memF none (some (.inr 1)) ⊓ (definesSubsetF φ).relabel rename
  have hw : w ∘ rename = Sum.elim (fun i => cutInclude (cutInclusion hd (q i))) (tuple2 dt ct) := by
    funext i
    rcases i with i | i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have hct : ψ.Realize w := by
    simp only [ψ, Language.Formula.realize_inf, realize_memF, Language.Formula.realize_relabel, hw]
    refine ⟨hce, (realize_definesSubsetF φ dt ct (cutInclusion hd ∘ q)).2
      ⟨fun _ hx => hcsub hx, fun x => ?_⟩⟩
    obtain ⟨y, rfl⟩ := (cutInclusion hd).surjective x
    have hv : (fun i : Option (Fin n) => i.elim ((cutInclusion hd) y) (cutInclusion hd ∘ q)) =
        cutInclusion hd ∘ (fun i => i.elim y q) := by
      funext i
      cases i <;> rfl
    rw [hv, realize_cutInclusion hd]
    exact hc y
  obtain ⟨b, hb⟩ := he.witness ψ v ⟨ct, hct⟩
  let w' : Option (Fin n ⊕ Fin 2) → X := fun i => i.elim b v
  have hw' : (fun i => (⟨(w' i).val, hXt (w' i).property⟩ : t)) =
      fun i => i.elim ⟨b.val, hXt b.property⟩ (fun j => ⟨(v j).val, hXt (v j).property⟩) := by
    funext i
    cases i <;> rfl
  have hb' : ψ.Realize w' := (he ψ w').1 (hw'.symm ▸ hb)
  have hv' : w' ∘ rename = Sum.elim (fun i => cutInclude (p i)) (tuple2 d b) := by
    funext i
    rcases i with i | i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  simp only [ψ, Language.Formula.realize_inf, realize_memF, Language.Formula.realize_relabel, hv'] at hb'
  exact ⟨b, hb'.1, (realize_definesSubsetF φ d b p).1 hb'.2⟩

theorem collapse_Def {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (hX : RestrictedExtensional X)
    (d e : X) (heq : e.val = definableSubsets d.val) :
    collapse e = definableSubsets (collapse d) := by
  ext z
  constructor
  · intro hz
    obtain ⟨b, hb, rfl⟩ := (mem_collapse e z).1 hz
    exact collapse_def_forward (hXt := hXt) ht he hX d b (heq ▸ hb)
  · intro hz
    obtain ⟨n, φ, q, hsub, hq⟩ := exists_defining_formula hz
    let E := collapseCut hX d
    let p : Fin n → membersIn X d.val := E.symm ∘ q
    obtain ⟨b, hb, hφ⟩ := reflect_defined_subset (hXt := hXt) ht he d e heq φ p
    obtain ⟨hsub', hφ'⟩ := (collapse_defines_iff hX d b φ p).1 hφ
    have hp : E ∘ p = q := funext fun _ => E.apply_symm_apply _
    have hzb : collapse b = z := ext_in hsub' hsub (fun x => by rw [hφ' x, hq x, hp])
    exact (mem_collapse e z).2 ⟨b, hb, hzb⟩

private def intoAmbient {X t : ZFSet.{u}} (hXt : X ⊆ t) (x : X) : t :=
  ⟨x.val, hXt x.property⟩

private theorem reflect_graph_value {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (f x : X)
    {y : ZFSet.{u}} (h : ZFSet.pair x.val y ∈ f.val) :
    ∃ b : X, ZFSet.pair x.val b.val ∈ f.val := by
  let ψ : membershipLanguage.Formula (Option (Fin 2)) := evalAtF (some 0) (some 1) none
  let y' : t := ⟨y, (pair_components_in ht (ht.mem_trans h (hXt f.property))).2⟩
  let v := tuple2 f x
  have hy : ψ.Realize (fun i => i.elim y' (intoAmbient hXt ∘ v)) :=
    (realize_evalAtF ht _ (some 0) (some 1) none).2 h
  obtain ⟨b, hb⟩ := he.witness ψ v ⟨y', hy⟩
  exact ⟨b, (realize_evalAtF ht _ (some 0) (some 1) none).1 hb⟩

private theorem reflect_predecessor {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (a : X) {p : ZFSet.{u}}
    (hp : p ∈ a.val) (ha : a.val = insert p p) : p ∈ X := by
  let ψ : membershipLanguage.Formula (Option Unit) := succF (some ()) none
  let p' : t := ⟨p, ht.mem_trans hp (hXt a.property)⟩
  have H : ψ.Realize (fun i => i.elim p' (fun _ => intoAmbient hXt a)) :=
    (realize_succF ht _ (some ()) none).2 ha
  obtain ⟨b, hb⟩ := he.witness ψ (fun _ => a) ⟨p', H⟩
  have hb' : a.val = insert b.val b.val := (realize_succF ht _ (some ()) none).1 hb
  have hp' : p ∈ insert b.val b.val := hb' ▸ hp
  have hb'' : b.val ∈ insert p p := ha ▸ (hb'.symm ▸ ZFSet.mem_insert b.val b.val)
  rcases ZFSet.mem_insert_iff.1 hp' with heq | hp'
  · exact heq.symm ▸ b.property
  rcases ZFSet.mem_insert_iff.1 hb'' with heq | hb''
  · exact heq ▸ b.property
  · exact (ZFSet.mem_wf.asymmetric _ _ hp' hb'').elim

private theorem collapse_successor {X : ZFSet.{u}}
    (a b : X) (ha : a.val = insert b.val b.val) :
    collapse a = insert (collapse b) (collapse b) := by
  ext y
  simp only [mem_collapse, ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [ha, ZFSet.mem_insert_iff] at hx
    exact hx.elim (fun e => Or.inl (congrArg collapse (Subtype.ext e)))
      (fun h => Or.inr ⟨x, h, rfl⟩)
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨b, ha.symm ▸ ZFSet.mem_insert_iff.2 (Or.inl rfl), rfl⟩
    · exact ⟨x, ha.symm ▸ ZFSet.mem_insert_iff.2 (Or.inr hx), rfl⟩

private noncomputable def collapseOrdinal {X : ZFSet.{u}} (a : X) : Ordinal.{u} :=
  (collapse a).rank

private theorem collapseOrdinal_repr {X : ZFSet.{u}} (a : X) (ha : a.val.IsOrdinal) :
    (collapseOrdinal a).toZFSet = collapse a :=
  (collapse_isOrdinal a ha).toZFSet_rank_eq

private theorem collapseOrdinal_le {X : ZFSet.{u}} (a : X) (ha : a.val.IsOrdinal) :
    collapseOrdinal a ≤ a.val.rank := by
  induction a using (restrictedMem_wf X).induction with
  | h a ih =>
    apply le_of_not_gt
    intro h
    have hp : a.val ∈ collapse a := by
      have hp' := Ordinal.toZFSet_mem_toZFSet_iff.2 h
      rw [ha.toZFSet_rank_eq, collapseOrdinal_repr a ha] at hp'
      exact hp'
    obtain ⟨b, hb, hba⟩ := (mem_collapse a _).1 hp
    have hb' := ha.mem hb
    have hcol : collapseOrdinal b = a.val.rank := Ordinal.toZFSet_injective
      ((collapseOrdinal_repr b hb').trans (hba.trans ha.toZFSet_rank_eq.symm))
    have ho : b.val.rank < a.val.rank := Ordinal.toZFSet_mem_toZFSet_iff.1 (by
      rw [hb'.toZFSet_rank_eq, ha.toZFSet_rank_eq]
      exact hb)
    exact (not_lt_of_ge (hcol ▸ ih b hb hb')) ho

private theorem levelsInModel {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) {τ : Ordinal.{u}}
    (H : X) (hH : H.val = rawHistory τ) (a : X) {α : Ordinal.{u}}
    (ha : a.val = α.toZFSet) (hα : α < τ) : constructibleLevel α ∈ X := by
  have hpair : ZFSet.pair a.val (constructibleLevel α) ∈ H.val := by
    rw [hH, ha, mem_rawHistory]
    exact ⟨hα, rfl⟩
  obtain ⟨b, hb⟩ := reflect_graph_value (hXt := hXt) ht he H a hpair
  rw [hH, ha, mem_rawHistory] at hb
  exact hb.2 ▸ b.property

private theorem reflect_between {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (a b : X) {c : ZFSet.{u}}
    (hc : c ∈ a.val) (hb : b.val ∈ c) : ∃ x : X, x.val ∈ a.val ∧ b.val ∈ x.val := by
  let ψ : membershipLanguage.Formula (Option (Fin 2)) :=
    memF none (some 0) ⊓ memF (some 1) none
  let v := tuple2 a b
  let c' : t := ⟨c, ht.mem_trans hc (hXt a.property)⟩
  have H : ψ.Realize (fun i => i.elim c' (intoAmbient hXt ∘ v)) :=
    Language.Formula.realize_inf.2 ⟨hc, hb⟩
  obtain ⟨x, hx⟩ := he.witness ψ v ⟨c', H⟩
  exact ⟨x, (Language.Formula.realize_inf.1 hx)⟩

private theorem reflect_nonempty {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (a : X) {c : ZFSet.{u}}
    (hc : c ∈ a.val) : ∃ x : X, x.val ∈ a.val := by
  let ψ : membershipLanguage.Formula (Option Unit) := memF none (some ())
  obtain ⟨x, hx⟩ := he.witness ψ (fun _ => a)
    ⟨⟨c, ht.mem_trans hc (hXt a.property)⟩, hc⟩
  exact ⟨x, hx⟩

private theorem collapse_limit {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) {α β : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) (a : X) (ha : a.val = α.toZFSet)
    (hb : collapse a = β.toZFSet) : Order.IsSuccLimit β := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with hzero | ⟨b, hsucc⟩ | hlim
  · have h0 : (0 : Ordinal.{u}).toZFSet ∈ a.val :=
      ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hα.bot_lt
    obtain ⟨x, hx⟩ := reflect_nonempty (hXt := hXt) ht he a h0
    have h := (mem_collapse a _).2 ⟨x, hx, rfl⟩
    rw [hb, hzero, Ordinal.toZFSet_zero] at h
    exact (ZFSet.notMem_empty _ h).elim
  · have htop : b.toZFSet ∈ collapse a := hb.symm ▸ hsucc.symm ▸
      Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ b)
    obtain ⟨x, hx, hxb⟩ := (mem_collapse a _).1 htop
    rw [ha] at hx
    obtain ⟨ξ, hξ, hxξ⟩ := Ordinal.mem_toZFSet_iff.1 hx
    have hc : (Order.succ ξ).toZFSet ∈ a.val :=
      ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (hα.succ_lt hξ)
    have hxc : x.val ∈ (Order.succ ξ).toZFSet :=
      hxξ ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ ξ)
    obtain ⟨y, hya, hxy⟩ := reflect_between (hXt := hXt) ht he a x hc hxc
    have hcya : collapse y ∈ collapse a := (mem_collapse a _).2 ⟨y, hya, rfl⟩
    have hcxy : b.toZFSet ∈ collapse y := hxb ▸ (mem_collapse y _).2 ⟨x, hxy, rfl⟩
    rw [hb, ← hsucc, Order.succ_eq_add_one, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff] at hcya
    exact hcya.elim (fun h => (ZFSet.mem_wf.asymmetric _ _ (h ▸ hcxy) (h ▸ hcxy)).elim)
      (fun h => (ZFSet.mem_wf.asymmetric _ _ hcxy h).elim)
  · exact hlim

private theorem reflect_level_cover {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (H a y : X)
    {i d : ZFSet.{u}} (hi : i ∈ a.val) (hd : ZFSet.pair i d ∈ H.val) (hy : y.val ∈ d) :
    ∃ j b : X, j.val ∈ a.val ∧ ZFSet.pair j.val b.val ∈ H.val ∧ y.val ∈ b.val := by
  let v : Fin 3 → X := tuple3 H a y
  let ψ : membershipLanguage.Formula (Option (Fin 3)) :=
    memF none (some 1) ⊓ exF (evalAtF (some (some 0)) (some none) none ⊓
      memF (some (some 2)) none)
  have hψ (w : Option (Fin 3) → t) : ψ.Realize w ↔
      (w none).val ∈ (w (some 1)).val ∧
      ∃ b : t, ZFSet.pair (w none).val b.val ∈ (w (some 0)).val ∧
        (w (some 2)).val ∈ b.val := by
    simp only [ψ, Language.Formula.realize_inf, realize_memF, realize_exF, realize_evalAtF ht,
      Option.elim]
  let i' : t := ⟨i, ht.mem_trans hi (hXt a.property)⟩
  let d' : t := ⟨d, (pair_components_in ht (ht.mem_trans hd (hXt H.property))).2⟩
  have hi' : ψ.Realize (fun k => k.elim i' (intoAmbient hXt ∘ v)) :=
    (hψ _).2 ⟨hi, d', hd, hy⟩
  obtain ⟨j, hj⟩ := he.witness ψ v ⟨i', hi'⟩
  obtain ⟨hja, b, hHb, hyb⟩ := (hψ _).1 hj
  let v' : Fin 3 → X := tuple3 H j y
  let θ : membershipLanguage.Formula (Option (Fin 3)) :=
    evalAtF (some 0) (some 1) none ⊓ memF (some 2) none
  have hθ (w : Option (Fin 3) → t) : θ.Realize w ↔
      ZFSet.pair (w (some 1)).val (w none).val ∈ (w (some 0)).val ∧
      (w (some 2)).val ∈ (w none).val := by
    simp only [θ, Language.Formula.realize_inf, realize_memF, realize_evalAtF ht]
  have hb : θ.Realize (fun k => k.elim b (intoAmbient hXt ∘ v')) :=
    (hθ _).2 ⟨hHb, hyb⟩
  obtain ⟨b', hb'⟩ := he.witness θ v' ⟨b, hb⟩
  exact ⟨j, b', hja, (hθ _).1 hb'⟩

set_option maxHeartbeats 1600000 in
theorem collapse_level_of_history {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (hX : RestrictedExtensional X)
    {τ : Ordinal.{u}} (H : X) (hH : H.val = rawHistory τ) :
    ∀ α < τ, ∀ (a d : X) (β : Ordinal.{u}), a.val = α.toZFSet →
      d.val = constructibleLevel α → collapse a = β.toZFSet →
      collapse d = constructibleLevel β := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _ a d β ha hd hβ
    have hEmpty (z : X) (hz : z.val = ∅) : collapse z = ∅ := by
      apply (ZFSet.eq_empty _).2
      intro y hy
      obtain ⟨x, hx, _⟩ := (mem_collapse z _).1 hy
      exact ZFSet.notMem_empty _ (hz ▸ hx)
    have hz : β = 0 := Ordinal.toZFSet_injective
      (hβ.symm.trans ((hEmpty a (ha.trans Ordinal.toZFSet_zero)).trans Ordinal.toZFSet_zero.symm))
    rw [hz, level_zero]
    exact hEmpty d (hd.trans level_zero)
  | add_one ξ ih =>
    rw [← Order.succ_eq_add_one]
    intro hα a d β ha hd hβ
    have hx : ξ.toZFSet ∈ a.val := ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ ξ)
    have hsa : a.val = insert ξ.toZFSet ξ.toZFSet := ha.trans (by
      rw [Order.succ_eq_add_one, Ordinal.toZFSet_add_one])
    let a' : X := ⟨ξ.toZFSet, reflect_predecessor (hXt := hXt) ht he a hx hsa⟩
    have hξ := (Order.lt_succ ξ).trans hα
    let d' : X := ⟨constructibleLevel ξ, levelsInModel (hXt := hXt) ht he H hH a' rfl hξ⟩
    let β' := collapseOrdinal a'
    have hb' : collapse a' = β'.toZFSet :=
      (collapseOrdinal_repr a' (ZFSet.isOrdinal_toZFSet ξ)).symm
    have hβeq : β = Order.succ β' := Ordinal.toZFSet_injective (by
      rw [← hβ, collapse_successor a a' hsa, hb', Order.succ_eq_add_one, Ordinal.toZFSet_add_one])
    have hd' : collapse d' = constructibleLevel β' := ih hξ a' d' β' rfl rfl hb'
    have hdef : d.val = definableSubsets d'.val := hd.trans (level_succ ξ)
    rw [hβeq, level_succ, ← hd']
    exact collapse_Def (hXt := hXt) ht he hX d' d hdef
  | limit α hα ih =>
    intro hατ a d β ha hd hβ
    have hβlim := collapse_limit (hXt := hXt) ht he hα a ha hβ
    rw [level_limit hβlim]
    ext z
    rw [ZFSet.mem_iUnion]
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := (mem_collapse d z).1 hz
      obtain ⟨i, hi, hyi⟩ := local_member hα (hd ▸ hy)
      have hi' : i.toZFSet ∈ a.val := ha ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hi
      have hpair : ZFSet.pair i.toZFSet (constructibleLevel i) ∈ H.val :=
        hH.symm ▸ mem_rawHistory.2 ⟨hi.trans hατ, rfl⟩
      obtain ⟨j, b, hj, hjb, hyb⟩ := reflect_level_cover (hXt := hXt) ht he H a y hi' hpair hyi
      obtain ⟨γ, hγα, hγj⟩ := Ordinal.mem_toZFSet_iff.1 (ha ▸ hj)
      have hjo : j.val.IsOrdinal := hγj ▸ ZFSet.isOrdinal_toZFSet γ
      let ν := collapseOrdinal j
      have hν : collapse j = ν.toZFSet := (collapseOrdinal_repr j hjo).symm
      have hνβ : ν < β := Ordinal.toZFSet_mem_toZFSet_iff.1
        (hν ▸ (hβ ▸ (mem_collapse a _).2 ⟨j, hj, rfl⟩))
      rw [hH, ← hγj, mem_rawHistory] at hjb
      exact ⟨⟨ν, hνβ⟩, (ih γ hγα (hγα.trans hατ) j b ν hγj.symm hjb.2 hν) ▸
        (mem_collapse b _).2 ⟨y, hyb, rfl⟩⟩
    · rintro ⟨⟨ν, hνβ⟩, hz⟩
      have hν : ν.toZFSet ∈ collapse a := hβ.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hνβ
      obtain ⟨j, hja, hjν⟩ := (mem_collapse a _).1 hν
      obtain ⟨γ, hγα, hγj⟩ := Ordinal.mem_toZFSet_iff.1 (ha ▸ hja)
      let b : X := ⟨constructibleLevel γ, levelsInModel (hXt := hXt) ht he H hH j hγj.symm
        (hγα.trans hατ)⟩
      have hcol := ih γ hγα (hγα.trans hατ) j b ν hγj.symm rfl hjν
      obtain ⟨y, hy, hzy⟩ := (mem_collapse b _).1 (hcol.symm ▸ hz)
      exact (mem_collapse d _).2 ⟨y, hd.symm ▸ level_mono hγα.le hy, hzy⟩

theorem collapse_fixed_of_members {X : ZFSet.{u}} (x : X)
    (h : ∀ y ∈ x.val, ∃ b : X, b.val = y ∧ collapse b = y) : collapse x = x.val := by
  ext y
  constructor
  · intro hy
    obtain ⟨b, hb, rfl⟩ := (mem_collapse x y).1 hy
    obtain ⟨c, hc, hcz⟩ := h b.val hb
    have he : c = b := Subtype.ext hc
    exact he ▸ hcz.symm ▸ hb
  · intro hy
    obtain ⟨b, hby, hcb⟩ := h y hy
    exact (mem_collapse x y).2 ⟨b, hby.symm ▸ hy, hcb⟩

private theorem reflect_pair {X t : ZFSet.{u}} {hXt : X ⊆ t} (ht : t.IsTransitive)
    (he : ElementaryIn hXt) (a b : X) (h : ZFSet.pair a.val b.val ∈ t) :
    ZFSet.pair a.val b.val ∈ X := by
  let ψ : membershipLanguage.Formula (Option (Fin 2)) := pairF none (some 0) (some 1)
  let v := tuple2 a b
  have hw : ψ.Realize (fun i => i.elim (⟨_, h⟩ : t) (intoAmbient hXt ∘ v)) :=
    (realize_pairF ht _ none (some 0) (some 1)).2 rfl
  obtain ⟨c, hc⟩ := he.witness ψ v ⟨_, hw⟩
  have hc' : c.val = ZFSet.pair a.val b.val :=
    (realize_pairF ht _ none (some 0) (some 1)).1 hc
  exact hc' ▸ c.property

private theorem reflect_unordered {X t : ZFSet.{u}} {hXt : X ⊆ t} (ht : t.IsTransitive)
    (he : ElementaryIn hXt) (a b : X) (h : ({a.val, b.val} : ZFSet.{u}) ∈ t) :
    ({a.val, b.val} : ZFSet.{u}) ∈ X := by
  let ψ : membershipLanguage.Formula (Option (Fin 2)) := unorderedF none (some 0) (some 1)
  let v := tuple2 a b
  have hw : ψ.Realize (fun i => i.elim (⟨_, h⟩ : t) (intoAmbient hXt ∘ v)) :=
    (realize_unorderedF ht _ none (some 0) (some 1)).2 rfl
  obtain ⟨c, hc⟩ := he.witness ψ v ⟨_, hw⟩
  have hc' : c.val = ({a.val, b.val} : ZFSet.{u}) :=
    (realize_unorderedF ht _ none (some 0) (some 1)).1 hc
  exact hc' ▸ c.property

private theorem collapse_unordered {X : ZFSet.{u}} (c a b : X)
    (hc : c.val = ({a.val, b.val} : ZFSet.{u})) (ha : collapse a = a.val)
    (hb : collapse b = b.val) : collapse c = c.val := by
  apply collapse_fixed_of_members
  intro y hy
  rcases ZFSet.mem_pair.1 (hc ▸ hy) with rfl | rfl
  · exact ⟨a, rfl, ha⟩
  · exact ⟨b, rfl, hb⟩

private theorem collapse_pair_fixed {X t : ZFSet.{u}} {hXt : X ⊆ t} (ht : t.IsTransitive)
    (he : ElementaryIn hXt) (c a b : X) (hc : c.val = ZFSet.pair a.val b.val)
    (ha : collapse a = a.val) (hb : collapse b = b.val) : collapse c = c.val := by
  have hs : ({a.val} : ZFSet.{u}) ∈ c.val :=
    hc.symm ▸ ZFSet.mem_pair.2 (Or.inl rfl)
  have hp : ({a.val, b.val} : ZFSet.{u}) ∈ c.val :=
    hc.symm ▸ ZFSet.mem_pair.2 (Or.inr rfl)
  have hst : ({a.val, a.val} : ZFSet.{u}) ∈ t := by
    rw [ZFSet.pair_eq_singleton]
    exact ht.mem_trans hs (hXt c.property)
  let s : X := ⟨{a.val, a.val}, reflect_unordered (hXt := hXt) ht he a a hst⟩
  let p : X := ⟨{a.val, b.val}, reflect_unordered (hXt := hXt) ht he a b
    (ht.mem_trans hp (hXt c.property))⟩
  apply collapse_fixed_of_members
  intro y hy
  rcases ZFSet.mem_pair.1 (hc ▸ hy) with rfl | rfl
  · refine ⟨s, ZFSet.pair_eq_singleton _, ?_⟩
    exact (collapse_unordered s a a rfl ha ha).trans (ZFSet.pair_eq_singleton _)
  · exact ⟨p, rfl, collapse_unordered p a b rfl ha hb⟩

theorem collapse_ordinalGraph_fixed {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt)
    {η δ : Ordinal.{u}} (f : X) (hf : ZFSet.IsFunc η.toZFSet δ.toZFSet f.val)
    (hη : η.toZFSet ⊆ X) (hδ : δ.toZFSet ⊆ X) : collapse f = f.val := by
  apply collapse_fixed_of_members
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 (hf.1 hy)
  let a' : X := ⟨a, hη ha⟩
  let b' : X := ⟨b, hδ hb⟩
  let c : X := ⟨ZFSet.pair a b, reflect_pair (hXt := hXt) ht he a' b'
    (ht.mem_trans hy (hXt f.property))⟩
  exact ⟨c, rfl, collapse_pair_fixed (hXt := hXt) ht he c a' b' rfl
    (collapse_eq_of_transitive (ZFSet.isOrdinal_toZFSet η).isTransitive hη a' ha)
    (collapse_eq_of_transitive (ZFSet.isOrdinal_toZFSet δ).isTransitive hδ b' hb)⟩

theorem ordinalGraph_mem_collapsed_level {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt)
    {τ : Ordinal.{u}} (H : X) (hH : H.val = rawHistory τ)
    {α β η δ : Ordinal.{u}} (hα : α < τ)
    (a d f : X) (ha : a.val = α.toZFSet) (hd : d.val = constructibleLevel α)
    (hβ : collapse a = β.toZFSet) (hfd : f.val ∈ d.val)
    (hf : ZFSet.IsFunc η.toZFSet δ.toZFSet f.val)
    (hη : η.toZFSet ⊆ X) (hδ : δ.toZFSet ⊆ X) :
    f.val ∈ constructibleLevel β := by
  have hc := collapse_level_of_history (hXt := hXt) ht he
    (extensional_of_elementary ht (hst := hXt) he) H hH α hα a d β ha hd hβ
  rw [← hc, ← collapse_ordinalGraph_fixed (hXt := hXt) ht he f hf hη hδ]
  exact (mem_collapse d _).2 ⟨f, hfd, rfl⟩

inductive FOSyntax : ℕ → Type
  | falsum (n : ℕ) : FOSyntax n
  | equal {n : ℕ} (i j : Fin n) : FOSyntax n
  | member {n : ℕ} (i j : Fin n) : FOSyntax n
  | imp {n : ℕ} (p q : FOSyntax n) : FOSyntax n
  | all {n : ℕ} (p : FOSyntax (n + 1)) : FOSyntax n

def FOSyntax.formula : ∀ {n}, FOSyntax n → membershipLanguage.Formula (Fin n)
  | _, .falsum _ => .falsum
  | _, .equal i j => eqF i j
  | _, .member i j => memF i j
  | _, .imp p q => p.formula.imp q.formula
  | _, .all p => bindLastF p.formula

def FOSyntax.ofBounded {m : ℕ} :
    ∀ {n}, membershipLanguage.BoundedFormula (Fin m) n → FOSyntax (m + n)
  | _, .falsum => .falsum _
  | _, .equal a b => .equal (termIndex a) (termIndex b)
  | _, .rel .mem ts => .member (termIndex (ts 0)) (termIndex (ts 1))
  | _, .imp p q => .imp (ofBounded p) (ofBounded q)
  | _, .all p => .all (ofBounded (m := m) p)

theorem FOSyntax.realize_ofBounded {s : ZFSet.{u}} {m n : ℕ}
    (φ : membershipLanguage.BoundedFormula (Fin m) n) (a : Fin (m + n) → s) :
    (ofBounded φ).formula.Realize a ↔ (stageFormula φ).Realize a := by
  induction φ with
  | falsum =>
    rw [realize_stageFormula]
    rfl
  | equal t w =>
    simp only [ofBounded, formula, realize_eqF, realize_stageFormula,
      Language.BoundedFormula.Realize, termIndex_spec]
  | @rel n k r ts =>
    change MembershipSymbol _ at r
    cases r
    simp only [ofBounded, formula, realize_memF, realize_stageFormula]
    let v : Fin m ⊕ Fin n → s :=
      Sum.elim (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd m)
    change _ ↔ ((ts 0).realize v).val ∈ ((ts 1).realize v).val
    dsimp only [v]
    rw [termIndex_spec, termIndex_spec]
  | imp p q hp hq =>
    simp only [ofBounded, formula, Language.Formula.realize_imp, hp, hq,
      realize_stageFormula, Language.BoundedFormula.realize_imp]
  | all p hp => simp only [ofBounded, formula, realize_bindLastF, hp,
      realize_stageFormula_all]

noncomputable def FOSyntax.code : ∀ {n}, FOSyntax n → ZFSet.{u}
  | _, .falsum _ => ZFSet.pair (numeral 0) ∅
  | _, .equal i j => ZFSet.pair (numeral 1) (ZFSet.pair (assignmentKey i) (assignmentKey j))
  | _, .member i j => ZFSet.pair (numeral 2) (ZFSet.pair (assignmentKey i) (assignmentKey j))
  | _, .imp p q => ZFSet.pair (numeral 3) (ZFSet.pair p.code q.code)
  | _, .all p => ZFSet.pair (numeral 4) p.code

theorem FOSyntax.code_mem {n : ℕ} (p : FOSyntax n) :
    p.code ∈ constructibleLevel (Ordinal.omega0 : Ordinal.{u}) := by
  have hω : Order.IsSuccLimit (Ordinal.omega0 : Ordinal.{u}) := Ordinal.isSuccLimit_omega0
  have num (k : ℕ) : numeral k ∈ constructibleLevel (Ordinal.omega0 : Ordinal.{u}) :=
    ordinal_mem_level.2 (Ordinal.natCast_lt_omega0 _)
  have key {m : ℕ} (i : Fin m) : assignmentKey i ∈ constructibleLevel (Ordinal.omega0 : Ordinal.{u}) :=
    num i.val
  induction p with
  | falsum => exact ordered_pair_mem_level hω (num 0) (empty_mem_level_of_pos hω.bot_lt)
  | equal i j => exact ordered_pair_mem_level hω (num 1) (ordered_pair_mem_level hω (key i) (key j))
  | member i j => exact ordered_pair_mem_level hω (num 2) (ordered_pair_mem_level hω (key i) (key j))
  | imp p q hp hq => exact ordered_pair_mem_level hω (num 3) (ordered_pair_mem_level hω hp hq)
  | all p hp => exact ordered_pair_mem_level hω (num 4) hp

private theorem numeral_injective : Function.Injective numeral.{u} :=
  fun _ _ h => Nat.cast_injective (Ordinal.toZFSet_injective h)

set_option maxHeartbeats 1600000 in
theorem FOSyntax.code_injective {n : ℕ} : Function.Injective (FOSyntax.code.{u} (n := n)) := by
  intro p
  induction p with
  | falsum n =>
    intro q h
    cases q <;> first
    | rfl
    | have htag := numeral_injective (ZFSet.pair_inj.1 h).1
      omega
  | equal i j =>
    intro q h
    cases q <;> try (have htag := numeral_injective (ZFSet.pair_inj.1 h).1; omega)
    obtain ⟨hi, hj⟩ := ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).2
    congr 1
    · exact assignmentKey_injective _ hi
    · exact assignmentKey_injective _ hj
  | member i j =>
    intro q h
    cases q <;> try (have htag := numeral_injective (ZFSet.pair_inj.1 h).1; omega)
    obtain ⟨hi, hj⟩ := ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).2
    congr 1
    · exact assignmentKey_injective _ hi
    · exact assignmentKey_injective _ hj
  | imp p q hp hq =>
    intro r h
    cases r <;> try (have htag := numeral_injective (ZFSet.pair_inj.1 h).1; omega)
    obtain ⟨h₁, h₂⟩ := ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).2
    rw [hp h₁, hq h₂]
  | all p hp =>
    intro q h
    cases q <;> try (have htag := numeral_injective (ZFSet.pair_inj.1 h).1; omega)
    rw [hp (ZFSet.pair_inj.1 h).2]

noncomputable def FOSyntax.tableRow (α : Ordinal.{u}) {n : ℕ} (p : FOSyntax n) : ZFSet.{u} :=
  ZFSet.pair (ZFSet.pair (numeral n) p.code) (assignmentTruthTable α p.formula)

noncomputable def FOSyntax.subformulas : ∀ {n}, FOSyntax n → List (Σ n, FOSyntax n)
  | n, p@(.falsum _) => [⟨n, p⟩]
  | n, p@(.equal _ _) => [⟨n, p⟩]
  | n, p@(.member _ _) => [⟨n, p⟩]
  | n, p@(.imp q r) => ⟨n, p⟩ :: (q.subformulas ++ r.subformulas)
  | n, p@(.all q) => ⟨n, p⟩ :: q.subformulas

noncomputable def FOSyntax.tableWitness (α : Ordinal.{u}) {n : ℕ} (p : FOSyntax n) : ZFSet.{u} :=
  ZFSet.range (fun i : Fin p.subformulas.length => (p.subformulas.get i).2.tableRow α)

noncomputable def flatTableBound (α : Ordinal.{u}) : Ordinal.{u} :=
  Order.succ (Order.succ (Order.succ (Order.succ (historyBound (max Ordinal.omega0 α)))))

theorem FOSyntax.tableWitness_mem (α : Ordinal.{u}) {n : ℕ} (p : FOSyntax n) :
    p.tableWitness α ∈ constructibleLevel (flatTableBound α) := by
  let β := historyBound (max Ordinal.omega0 α)
  have hω : Ordinal.omega0 ≤ β := (le_max_left _ _).trans
    ((Order.le_succ _).trans ((Order.le_succ _).trans (Order.le_succ _)))
  have hbase {m : ℕ} (q : FOSyntax m) :
      ZFSet.pair (numeral m) q.code ∈ constructibleLevel β := by
    have hωlim : Order.IsSuccLimit (Ordinal.omega0 : Ordinal.{u}) := Ordinal.isSuccLimit_omega0
    exact level_mono hω (ordered_pair_mem_level hωlim
      (ordinal_mem_level.2 (Ordinal.natCast_lt_omega0 _)) q.code_mem)
  have htable {m : ℕ} (q : FOSyntax m) :
      assignmentTruthTable α q.formula ∈ constructibleLevel (Order.succ β) := by
    have h : max (m : Ordinal.{u}) α ≤ max Ordinal.omega0 α :=
      max_le_max (Ordinal.natCast_lt_omega0 _).le le_rfl
    exact level_mono (Order.succ_le_succ (Order.succ_le_succ (Order.succ_le_succ
      (Order.succ_le_succ h)))) (assignmentTruthTable_mem α q.formula)
  have hrow (q : Σ m, FOSyntax m) :
      q.2.tableRow α ∈ constructibleLevel (Order.succ (Order.succ (Order.succ β))) :=
    pair_mem_succ_succ (level_mono (Order.le_succ β) (hbase q.2)) (htable q.2)
  exact finite_range_mem_succ (fun i : Fin p.subformulas.length =>
    ⟨(p.subformulas.get i).2.tableRow α, hrow (p.subformulas.get i)⟩)

noncomputable def flatRow (n : ℕ) (c T : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (ZFSet.pair (numeral n) c) T

inductive FlatRule (α : Ordinal.{u}) (C : ZFSet.{u}) : ℕ → ZFSet.{u} → ZFSet.{u} → Prop
  | falsum (n : ℕ) (T : ZFSet.{u})
      (check : ∀ a : Fin n → constructibleLevel α, tupleGraph assignmentKey a ∉ T) :
      FlatRule α C n (ZFSet.pair (numeral 0) ∅) T
  | equal (n : ℕ) (i j : Fin n) (T : ZFSet.{u})
      (check : ∀ a : Fin n → constructibleLevel α,
        tupleGraph assignmentKey a ∈ T ↔ a i = a j) :
      FlatRule α C n (ZFSet.pair (numeral 1) (ZFSet.pair (assignmentKey i) (assignmentKey j))) T
  | member (n : ℕ) (i j : Fin n) (T : ZFSet.{u})
      (check : ∀ a : Fin n → constructibleLevel α,
        tupleGraph assignmentKey a ∈ T ↔ (a i).val ∈ (a j).val) :
      FlatRule α C n (ZFSet.pair (numeral 2) (ZFSet.pair (assignmentKey i) (assignmentKey j))) T
  | imp (n : ℕ) (p q T T₁ T₂ : ZFSet.{u})
      (left : flatRow n p T₁ ∈ C) (right : flatRow n q T₂ ∈ C)
      (check : ∀ a : Fin n → constructibleLevel α,
        tupleGraph assignmentKey a ∈ T ↔
          (tupleGraph assignmentKey a ∈ T₁ → tupleGraph assignmentKey a ∈ T₂)) :
      FlatRule α C n (ZFSet.pair (numeral 3) (ZFSet.pair p q)) T
  | all (n : ℕ) (p T T' : ZFSet.{u}) (child : flatRow (n + 1) p T' ∈ C)
      (check : ∀ a : Fin n → constructibleLevel α,
        tupleGraph assignmentKey a ∈ T ↔
          ∀ x : constructibleLevel α, tupleGraph assignmentKey (Fin.snoc a x) ∈ T') :
      FlatRule α C n (ZFSet.pair (numeral 4) p) T

def FlatCertificate (α : Ordinal.{u}) (C : ZFSet.{u}) : Prop :=
  ∀ r ∈ C, ∃ n c T, r = flatRow n c T ∧ FlatRule α C n c T

private theorem FlatCertificate.rule {α : Ordinal.{u}} {C c T : ZFSet.{u}}
    (hC : FlatCertificate α C) {n : ℕ} (h : flatRow n c T ∈ C) : FlatRule α C n c T := by
  obtain ⟨m, d, U, he, hU⟩ := hC _ h
  obtain ⟨hkey, rfl⟩ := ZFSet.pair_inj.1 he
  obtain ⟨hm, rfl⟩ := ZFSet.pair_inj.1 hkey
  obtain rfl := numeral_injective hm
  exact hU

theorem flatCertificate_sound {α : Ordinal.{u}} {C : ZFSet.{u}}
    (hC : FlatCertificate α C) (n : ℕ) (c T : ZFSet.{u}) (h : flatRow n c T ∈ C) :
    ∃ p : FOSyntax n, p.code = c ∧
      ∀ a : Fin n → constructibleLevel α, tupleGraph assignmentKey a ∈ T ↔ p.formula.Realize a := by
  induction c using (InvImage.wf ZFSet.rank wellFounded_lt).induction generalizing n T with
  | h c ih =>
    cases hC.rule h with
    | falsum =>
      rename_i hc
      exact ⟨.falsum n, rfl, fun a => iff_false_intro (hc a)⟩
    | equal =>
      rename_i i j hc
      exact ⟨.equal i j, rfl, fun a => (hc a).trans (realize_eqF a _ _).symm⟩
    | member =>
      rename_i i j hc
      exact ⟨.member i j, rfl, fun a => (hc a).trans (realize_memF a _ _).symm⟩
    | imp =>
      rename_i p q P Q hp hq hc
      obtain ⟨p', hpc, hP⟩ := ih p
        ((rank_lt_rank_pair_left p q).trans (rank_lt_rank_pair_right _ _)) n P hp
      obtain ⟨q', hqc, hQ⟩ := ih q
        ((rank_lt_rank_pair_right p q).trans (rank_lt_rank_pair_right _ _)) n Q hq
      exact ⟨.imp p' q', by rw [FOSyntax.code, hpc, hqc], fun a => by
        rw [FOSyntax.formula, Language.Formula.realize_imp, ← hP, ← hQ, hc]⟩
    | all =>
      rename_i p P hp hc
      obtain ⟨p', hpc, hP⟩ := ih p (rank_lt_rank_pair_right _ _) (n + 1) P hp
      exact ⟨.all p', by rw [FOSyntax.code, hpc], fun a => by
        simp only [FOSyntax.formula, realize_bindLastF, hc, hP]⟩

theorem FOSyntax.subformulas_self {n : ℕ} (p : FOSyntax n) :
    ⟨n, p⟩ ∈ p.subformulas := by cases p <;> exact List.mem_cons_self

theorem FOSyntax.subformulas_trans {n : ℕ} (p : FOSyntax n) (q r : Σ m, FOSyntax m)
    (hq : q ∈ p.subformulas) (hr : r ∈ q.2.subformulas) : r ∈ p.subformulas := by
  induction p with
  | falsum =>
    rcases List.mem_cons.1 hq with rfl | h
    · exact hr
    · exact (List.not_mem_nil h).elim
  | equal =>
    rcases List.mem_cons.1 hq with rfl | h
    · exact hr
    · exact (List.not_mem_nil h).elim
  | member =>
    rcases List.mem_cons.1 hq with rfl | h
    · exact hr
    · exact (List.not_mem_nil h).elim
  | imp p s hp hs =>
    rcases List.mem_cons.1 hq with rfl | h
    · exact hr
    · rcases List.mem_append.1 h with h | h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hp h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hs h))
  | all p hp =>
    rcases List.mem_cons.1 hq with rfl | h
    · exact hr
    · exact List.mem_cons_of_mem _ (hp h)

theorem FOSyntax.mem_tableWitness {α : Ordinal.{u}} {n : ℕ} (p : FOSyntax n)
    (r : ZFSet.{u}) :
    r ∈ p.tableWitness α ↔ ∃ q ∈ p.subformulas, q.2.tableRow α = r := by
  simp only [tableWitness, ZFSet.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.get_mem .., rfl⟩
  · rintro ⟨q, hq, he⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hq
    exact ⟨i, by rw [hi, he]⟩

theorem FOSyntax.tableWitness_closed (α : Ordinal.{u}) {n : ℕ} (p : FOSyntax n) :
    FlatCertificate α (p.tableWitness α) := by
  intro r hr
  obtain ⟨⟨m, q⟩, hq, rfl⟩ := (p.mem_tableWitness r).1 hr
  refine ⟨m, q.code, assignmentTruthTable α q.formula, rfl, ?_⟩
  have hmem {k : ℕ} {w : FOSyntax k} (hw : ⟨k, w⟩ ∈ q.subformulas) :
      flatRow k w.code (assignmentTruthTable α w.formula) ∈ p.tableWitness α :=
    (p.mem_tableWitness _).2 ⟨⟨k, w⟩, p.subformulas_trans _ _ hq hw, rfl⟩
  cases q with
  | falsum m =>
    refine .falsum _ _ (fun a => ?_)
    rw [mem_assignmentTruthTable]
    exact id
  | equal i j =>
    refine .equal _ i j _ (fun a => ?_)
    rw [mem_assignmentTruthTable, formula, realize_eqF]
  | member i j =>
    refine .member _ i j _ (fun a => ?_)
    rw [mem_assignmentTruthTable, formula, realize_memF]
  | imp a b =>
    refine .imp _ _ _ _ _ _
      (hmem (List.mem_cons_of_mem _ (List.mem_append_left _ a.subformulas_self)))
      (hmem (List.mem_cons_of_mem _ (List.mem_append_right _ b.subformulas_self))) (fun v => ?_)
    rw [mem_assignmentTruthTable, mem_assignmentTruthTable, mem_assignmentTruthTable,
      formula, Language.Formula.realize_imp]
  | all a =>
    refine .all _ _ _ _ (hmem (List.mem_cons_of_mem _ a.subformulas_self)) (fun v => ?_)
    simp only [mem_assignmentTruthTable, formula, realize_bindLastF]

theorem flatCertificate_correct {α : Ordinal.{u}} {C T : ZFSet.{u}} (hC : FlatCertificate α C)
    {n : ℕ} (p : FOSyntax n) (h : flatRow n p.code T ∈ C)
    (a : Fin n → constructibleLevel α) : tupleGraph assignmentKey a ∈ T ↔ p.formula.Realize a := by
  obtain ⟨q, hq, hT⟩ := flatCertificate_sound hC n p.code T h
  rw [← FOSyntax.code_injective hq]
  exact hT a

theorem FOSyntax.has_flatCertificate (α : Ordinal.{u}) {n : ℕ} (p : FOSyntax n) :
    ∃ C ∈ constructibleLevel (flatTableBound α), FlatCertificate α C ∧
      flatRow n p.code (assignmentTruthTable α p.formula) ∈ C :=
  ⟨p.tableWitness α, p.tableWitness_mem α, p.tableWitness_closed α,
    (p.mem_tableWitness _).2 ⟨⟨n, p⟩, p.subformulas_self, rfl⟩⟩

theorem flatTableBound_lt {α τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ)
    (hα : α < τ) (hω : Ordinal.omega0 < τ) : flatTableBound α < τ :=
  hτ.succ_lt (hτ.succ_lt (hτ.succ_lt (hτ.succ_lt (historyBound_lt hτ (max_lt hω hα)))))

theorem assignment_mem_of_flatBound {α τ : Ordinal.{u}} (hτ : flatTableBound α ≤ τ)
    {n : ℕ} (a : Fin n → constructibleLevel α) :
    tupleGraph assignmentKey a ∈ constructibleLevel τ := by
  have hn : max (n : Ordinal.{u}) α ≤ max Ordinal.omega0 α :=
    max_le_max (Ordinal.natCast_lt_omega0 _).le le_rfl
  have h : historyBound (max (n : Ordinal.{u}) α) ≤ historyBound (max Ordinal.omega0 α) :=
    Order.succ_le_succ (Order.succ_le_succ (Order.succ_le_succ hn))
  exact level_mono (h.trans ((Order.le_succ _).trans ((Order.le_succ _).trans
    ((Order.le_succ _).trans ((Order.le_succ _).trans hτ))))) (assignmentGraph_mem a)

theorem realize_flat_assignmentsF {A : Type} {α τ : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (n d : A)
    {k : ℕ} (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α)
    (φ : membershipLanguage.Formula (Option A)) : (assignmentsF n d φ).Realize v ↔
      ∀ a : Fin k → constructibleLevel α,
        φ.Realize (fun i => i.elim ⟨tupleGraph assignmentKey a, assignment_mem_of_flatBound hτ a⟩ v) := by
  simp only [assignmentsF, realize_allF, Language.Formula.realize_imp,
    realize_funcF (level_transitive τ), Option.elim, hn, hd, numeral, assignmentGraph_iff_func]
  constructor
  · exact fun h a => h _ ⟨a, rfl⟩
  · rintro h g ⟨a, ha⟩
    rw [show g = ⟨tupleGraph assignmentKey a, assignment_mem_of_flatBound hτ a⟩ from Subtype.ext ha]
    exact h a

noncomputable def flatEntryF {A : Type} (C n c T : A) : membershipLanguage.Formula A :=
  let p := Sum.inl (β := Fin 2)
  let r : A ⊕ Fin 2 := .inr 0
  let k : A ⊕ Fin 2 := .inr 1
  (memF r (p C) ⊓ pairF r k (p T) ⊓ pairF k (p n) (p c)).iExs (Fin 2)

theorem realize_flatEntryF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (C n c T : A) : (flatEntryF C n c T).Realize v ↔
      ZFSet.pair (ZFSet.pair (v n).val (v c).val) (v T).val ∈ (v C).val := by
  simp only [flatEntryF, Language.Formula.realize_iExs, Language.Formula.realize_inf,
    realize_memF, realize_pairF hs, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨w, ⟨hw, h₁⟩, h₂⟩
    rwa [h₁, h₂] at hw
  · intro h
    let r : s := ⟨_, hs.mem_trans h (v C).property⟩
    let k : s := ⟨_, (pair_components_in hs r.property).1⟩
    exact ⟨tuple2 r k, ⟨h, rfl⟩, rfl⟩

noncomputable def flatImpF {A : Type} (C d n T p : A) : membershipLanguage.Formula A :=
  let e := Sum.inl (β := Fin 2)
  let f := Sum.inl (β := Fin 2)
  let l : A ⊕ Fin 2 := .inr 0
  let r : A ⊕ Fin 2 := .inr 1
  let S : (A ⊕ Fin 2) ⊕ Fin 2 := .inr 0
  let U : (A ⊕ Fin 2) ⊕ Fin 2 := .inr 1
  let entryL := flatEntryF (f (e C)) (f (e n)) (f l) S
  let entryR := flatEntryF (f (e C)) (f (e n)) (f r) U
  let check := assignmentsF (f (e n)) (f (e d))
    ((memF none (some (f (e T)))).iff ((memF none (some S)).imp (memF none (some U))))
  unpackPairF p ((entryL ⊓ entryR ⊓ check).iExs (Fin 2))

theorem realize_flatImpF {A : Type} {α τ : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (C d n T p : A)
    {k : ℕ} (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α) :
    (flatImpF C d n T p).Realize v ↔
      ∃ l r U V, (v p).val = ZFSet.pair l r ∧
        flatRow k l U ∈ (v C).val ∧ flatRow k r V ∈ (v C).val ∧
        ∀ a : Fin k → constructibleLevel α, tupleGraph assignmentKey a ∈ (v T).val ↔
          (tupleGraph assignmentKey a ∈ U → tupleGraph assignmentKey a ∈ V) := by
  simp only [flatImpF, realize_unpackPairF (level_transitive τ), Language.Formula.realize_iExs,
    Language.Formula.realize_inf, realize_flatEntryF (level_transitive τ), Sum.elim_inl,
    Sum.elim_inr]
  let s := constructibleLevel τ
  have hc (l r : s) (w : Fin 2 → s) :
      (assignmentsF (.inl (.inl n)) (.inl (.inl d))
        ((memF none (some (.inl (.inl T)))).iff ((memF none (some (.inr 0))).imp
          (memF none (some (.inr 1)))))).Realize (Sum.elim (Sum.elim v (tuple2 l r)) w) ↔
      ∀ a : Fin k → constructibleLevel α, tupleGraph assignmentKey a ∈ (v T).val ↔
        (tupleGraph assignmentKey a ∈ (w 0).val → tupleGraph assignmentKey a ∈ (w 1).val) := by
    rw [realize_flat_assignmentsF hτ (Sum.elim (Sum.elim v (tuple2 l r)) w)
      (.inl (.inl n)) (.inl (.inl d)) hn hd]
    simp only [Language.Formula.realize_iff, Language.Formula.realize_imp, realize_memF,
      Sum.elim_inl, Sum.elim_inr, Option.elim]
  constructor
  · rintro ⟨l, r, hpr, w, ⟨hl, hr⟩, hw⟩
    change ZFSet.pair (ZFSet.pair (v n).val l.val) (w 0).val ∈ (v C).val at hl
    change ZFSet.pair (ZFSet.pair (v n).val r.val) (w 1).val ∈ (v C).val at hr
    exact ⟨l.val, r.val, (w 0).val, (w 1).val, hpr,
      by simpa only [flatRow, hn] using hl, by simpa only [flatRow, hn] using hr, (hc l r w).1 hw⟩
  · rintro ⟨l, r, U, V, hp, hl, hr, hc'⟩
    have ht := level_transitive τ
    obtain ⟨hlτ, hrτ⟩ := pair_components_in ht (hp ▸ (v p).property)
    let l' : s := ⟨l, hlτ⟩
    let r' : s := ⟨r, hrτ⟩
    let w : Fin 2 → s := tuple2
      ⟨U, (pair_components_in ht (ht.mem_trans hl (v C).property)).2⟩
      ⟨V, (pair_components_in ht (ht.mem_trans hr (v C).property)).2⟩
    exact ⟨l', r', hp, w, ⟨hn.symm ▸ hl, hn.symm ▸ hr⟩, (hc l' r' w).2 hc'⟩

noncomputable def flatAllF {A : Type} (C d n T p : A) : membershipLanguage.Formula A :=
  let e := Sum.inl (β := Fin 2)
  let m : A ⊕ Fin 2 := .inr 0
  let U : A ⊕ Fin 2 := .inr 1
  let check := allF ((funcF none (some (some m)) (some (some (e d))) ⊓
    subF (some none) none).imp (memF none (some (some U))))
  (succF m (e n) ⊓ flatEntryF (e C) m (e p) U ⊓
    assignmentsF (e n) (e d) ((memF none (some (e T))).iff check)).iExs (Fin 2)

theorem realize_flatAllF {A : Type} {α τ : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (C d n T p : A)
    {k : ℕ} (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α) :
    (flatAllF C d n T p).Realize v ↔
      ∃ U, flatRow (k + 1) (v p).val U ∈ (v C).val ∧
        ∀ a : Fin k → constructibleLevel α, tupleGraph assignmentKey a ∈ (v T).val ↔
          ∀ x : constructibleLevel α, tupleGraph assignmentKey (Fin.snoc a x) ∈ U := by
  have hsucc : numeral (k + 1) = insert (numeral k) (numeral k) := by
    simpa only [numeral, Nat.cast_succ] using Ordinal.toZFSet_add_one (k : Ordinal.{u})
  simp only [flatAllF, Language.Formula.realize_iExs, Language.Formula.realize_inf,
    realize_succF (level_transitive τ), realize_flatEntryF (level_transitive τ), Sum.elim_inr,
    Sum.elim_inl, hn, ← hsucc]
  let s := constructibleLevel τ
  have hc (w : Fin 2 → s) (hm : (w 0).val = numeral (k + 1)) :
      (assignmentsF (.inl n) (.inl d) ((memF none (some (.inl T))).iff
        (allF ((funcF none (some (some (.inr 0))) (some (some (.inl d))) ⊓
          subF (some none) none).imp (memF none (some (some (.inr 1)))))))).Realize
        (Sum.elim v w) ↔
      ∀ a : Fin k → constructibleLevel α, tupleGraph assignmentKey a ∈ (v T).val ↔
        ∀ x : constructibleLevel α, tupleGraph assignmentKey (Fin.snoc a x) ∈ (w 1).val := by
    rw [realize_flat_assignmentsF hτ (Sum.elim v w) (.inl n) (.inl d) hn hd]
    simp only [Language.Formula.realize_iff, realize_allF, Language.Formula.realize_imp,
      Language.Formula.realize_inf, realize_funcF (level_transitive τ),
      realize_subF (level_transitive τ), realize_memF, Sum.elim_inl, Sum.elim_inr, Option.elim, hd, hm]
    apply forall_congr'
    intro a
    apply iff_congr Iff.rfl
    constructor
    · intro h x
      let a' : Fin (k + 1) → constructibleLevel α := Fin.snoc a x
      exact h ⟨_, assignment_mem_of_flatBound hτ a'⟩
        ⟨assignmentGraph_iff_func.2 ⟨a', rfl⟩, assignmentGraph_restrict a x⟩
    · intro h g hg
      obtain ⟨a', he⟩ := assignmentGraph_iff_func.1 hg.1
      obtain ⟨x, rfl⟩ := (graph_extends_iff_snoc a a').1 (he ▸ hg.2)
      exact he.symm ▸ h x
  constructor
  · rintro ⟨w, ⟨hm, hr⟩, he⟩
    exact ⟨(w 1).val, by simpa only [flatRow, hm] using hr, (hc w hm).1 he⟩
  · rintro ⟨U, hr, he⟩
    obtain ⟨hk, hU⟩ := pair_components_in (level_transitive τ)
      ((level_transitive τ).mem_trans hr (v C).property)
    let w : Fin 2 → s := tuple2 ⟨_, (pair_components_in (level_transitive τ) hk).1⟩ ⟨_, hU⟩
    exact ⟨w, ⟨rfl, hr⟩, (hc w rfl).2 he⟩

private theorem le_of_flatTableBound {α τ : Ordinal.{u}} (hτ : flatTableBound α ≤ τ) : α ≤ τ :=
  (le_max_right _ _).trans ((Order.le_succ _).trans ((Order.le_succ _).trans
    ((Order.le_succ _).trans ((Order.le_succ _).trans ((Order.le_succ _).trans
    ((Order.le_succ _).trans ((Order.le_succ _).trans hτ)))))))

theorem realize_flatComparison {A : Type} {α τ : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (n d T : A) (k : ℕ)
    (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α)
    (φ : membershipLanguage.Formula (Option A)) (P : (Fin k → constructibleLevel α) → Prop)
    (hφ : ∀ (a : Fin k → constructibleLevel α) (ha : tupleGraph assignmentKey a ∈ constructibleLevel τ),
      φ.Realize (fun i => i.elim ⟨tupleGraph assignmentKey a, ha⟩ v) ↔ P a) :
    (assignmentsF n d ((memF none (some T)).iff φ)).Realize v ↔
      ∀ a : Fin k → constructibleLevel α, tupleGraph assignmentKey a ∈ (v T).val ↔ P a := by
  rw [realize_flat_assignmentsF hτ v n d hn hd]
  simp only [Language.Formula.realize_iff, realize_memF, Option.elim]
  exact forall_congr' fun a => iff_congr Iff.rfl (hφ a _)

theorem realize_flatAtomicF {A : Type} {τ α : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ)
    (v : A → constructibleLevel τ) (n d T p : A) (k : ℕ)
    (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α)
    (rel : Option (Option (Option (A ⊕ Fin 2))) →
      Option (Option (Option (A ⊕ Fin 2))) →
      membershipLanguage.Formula (Option (Option (Option (A ⊕ Fin 2)))))
    (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hrel : ∀ (w : Option (Option (Option (A ⊕ Fin 2))) → constructibleLevel τ) i j,
      (rel i j).Realize w ↔ R (w i).val (w j).val) :
    (atomicRuleF n d T p rel).Realize v ↔
      ∃ i j : Fin k, (v p).val = ZFSet.pair (assignmentKey i) (assignmentKey j) ∧
        ∀ a : Fin k → constructibleLevel α,
          tupleGraph assignmentKey a ∈ (v T).val ↔ R (a i).val (a j).val := by
  simp only [atomicRuleF, realize_unpackPairF (level_transitive τ),
    Language.Formula.realize_inf, realize_memF, Sum.elim_inl, Sum.elim_inr]
  let s := constructibleLevel τ
  have hcomp (x y : s) (i j : Fin k) (hx : x.val = assignmentKey i)
      (hy : y.val = assignmentKey j) :
      let truth := exF (exF
        (evalAtF (some (some none)) (some (some (some (.inr (0 : Fin 2))))) (some none) ⊓
          (evalAtF (some (some none)) (some (some (some (.inr (1 : Fin 2))))) none ⊓
            rel (some none) none)))
      (assignmentsF (Sum.inl n) (Sum.inl d)
        ((memF none (some (.inl T))).iff truth)).Realize (Sum.elim v (tuple2 x y)) ↔
        ∀ a : Fin k → constructibleLevel α,
          tupleGraph assignmentKey a ∈ (v T).val ↔ R (a i).val (a j).val := by
    dsimp only
    apply realize_flatComparison hτ (Sum.elim v (tuple2 x y)) (.inl n) (.inl d) (.inl T) k hn hd
    intro a ha
    simp only [realize_exF, Language.Formula.realize_inf, realize_evalAtF (level_transitive τ),
      hrel, Option.elim, Sum.elim_inr]
    change (∃ x' y' : s, ZFSet.pair x.val x'.val ∈ tupleGraph assignmentKey a ∧
      ZFSet.pair y.val y'.val ∈ tupleGraph assignmentKey a ∧ R x'.val y'.val) ↔ _
    rw [hx, hy]
    exact graph_atomic_rule (le_of_flatTableBound hτ) a i j R
  constructor
  · rintro ⟨x, y, hp, hx, hy, h⟩
    change x.val ∈ (v n).val at hx
    change y.val ∈ (v n).val at hy
    change (v p).val = ZFSet.pair x.val y.val at hp
    obtain ⟨i, hi⟩ := mem_finite_ordinal_iff.1 (hn ▸ hx)
    obtain ⟨j, hj⟩ := mem_finite_ordinal_iff.1 (hn ▸ hy)
    exact ⟨i, j, by rw [hp, hi, hj], (hcomp x y i j hi hj).1 h⟩
  · rintro ⟨i, j, hp, h⟩
    obtain ⟨hi, hj⟩ := pair_components_in (level_transitive τ) (hp ▸ (v p).property)
    let x : s := ⟨assignmentKey i, hi⟩
    let y : s := ⟨assignmentKey j, hj⟩
    exact ⟨x, y, hp, hn.symm ▸ mem_finite_ordinal_iff.2 ⟨i, rfl⟩,
      hn.symm ▸ mem_finite_ordinal_iff.2 ⟨j, rfl⟩, (hcomp x y i j rfl rfl).2 h⟩

noncomputable def flatNodeBodyF {A : Type} (C d n i p T : A) : membershipLanguage.Formula A :=
  let falsum := zeroF p ⊓ assignmentsF n d (memF none (some T)).not
  (numeralF 0 i ⊓ falsum) ⊔
    ((numeralF 1 i ⊓ atomicRuleF n d T p eqF) ⊔
      ((numeralF 2 i ⊓ atomicRuleF n d T p memF) ⊔
        ((numeralF 3 i ⊓ flatImpF C d n T p) ⊔
          (numeralF 4 i ⊓ flatAllF C d n T p))))

theorem realize_flatNodeBodyF {A : Type} {τ α : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (C d n i p T : A)
    (k : ℕ) (hn : (v n).val = numeral k) (hd : (v d).val = constructibleLevel α) :
    (flatNodeBodyF C d n i p T).Realize v ↔
      FlatRule α (v C).val k (ZFSet.pair (v i).val (v p).val) (v T).val := by
  simp only [flatNodeBodyF, Language.Formula.realize_sup, Language.Formula.realize_inf,
    realize_numeralF (level_transitive τ), realize_zeroF (level_transitive τ),
    realize_flat_assignmentsF hτ v n d hn hd, Language.Formula.realize_not, realize_memF,
    realize_flatAtomicF hτ v n d T p k hn hd eqF (· = ·)
      (fun w x y => (realize_eqF w x y).trans Subtype.ext_iff),
    realize_flatAtomicF hτ v n d T p k hn hd memF (· ∈ ·) realize_memF,
    realize_flatImpF hτ v C d n T p hn hd, realize_flatAllF hτ v C d n T p hn hd,
    Option.elim]
  constructor
  · rintro (⟨hi, hp, hc⟩ | ⟨hi, a, b, hp, hc⟩ | ⟨hi, a, b, hp, hc⟩ |
      ⟨hi, l, r, U, V, hp, hU, hV, hc⟩ | ⟨hi, U, hU, hc⟩)
    · rw [hi, hp]
      exact .falsum _ _ hc
    · rw [hi, hp]
      exact .equal _ a b _ (fun w => (hc w).trans Subtype.ext_iff.symm)
    · rw [hi, hp]
      exact .member _ a b _ hc
    · rw [hi, hp]
      exact .imp _ l r _ U V hU hV hc
    · rw [hi]
      exact .all _ (v p).val _ U hU hc
  · generalize he : ZFSet.pair (v i).val (v p).val = z
    intro hz
    cases hz with
    | falsum =>
      rename_i hc
      exact Or.inl ⟨(ZFSet.pair_inj.1 he).1, (ZFSet.pair_inj.1 he).2, hc⟩
    | equal =>
      rename_i a b hc
      exact Or.inr (Or.inl ⟨(ZFSet.pair_inj.1 he).1, a, b, (ZFSet.pair_inj.1 he).2,
        fun w => (hc w).trans Subtype.ext_iff⟩)
    | member =>
      rename_i a b hc
      exact Or.inr (Or.inr (Or.inl ⟨(ZFSet.pair_inj.1 he).1, a, b, (ZFSet.pair_inj.1 he).2, hc⟩))
    | imp =>
      rename_i l r U V hU hV hc
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(ZFSet.pair_inj.1 he).1, l, r, U, V, (ZFSet.pair_inj.1 he).2, hU, hV, hc⟩)))
    | all =>
      rename_i q U hU hc
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨(ZFSet.pair_inj.1 he).1, U, (ZFSet.pair_inj.1 he).2.symm ▸ hU, hc⟩)))

noncomputable def flatNodeF {A : Type} (C d n c T : A) : membershipLanguage.Formula A :=
  finiteOrdinalF n ⊓ unpackPairF c (flatNodeBodyF (.inl C) (.inl d) (.inl n) (.inr 0) (.inr 1) (.inl T))

theorem realize_flatNodeF {A : Type} {τ α : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (C d n c T : A)
    (hd : (v d).val = constructibleLevel α) :
    (flatNodeF C d n c T).Realize v ↔
      ∃ k : ℕ, (v n).val = numeral k ∧ FlatRule α (v C).val k (v c).val (v T).val := by
  simp only [flatNodeF, Language.Formula.realize_inf, realize_unpackPairF (level_transitive τ),
    realize_finiteOrdinalF (level_transitive τ)]
  constructor
  · rintro ⟨⟨k, hn⟩, i, p, hep, hr⟩
    exact ⟨k, hn, hep.symm ▸ (realize_flatNodeBodyF hτ (Sum.elim v (tuple2 i p))
      (.inl C) (.inl d) (.inl n) (.inr 0) (.inr 1) (.inl T) k hn hd).1 hr⟩
  · rintro ⟨k, hn, hr⟩
    have hp : ∃ a b, (v c).val = ZFSet.pair a b := by
      generalize he : (v c).val = z at hr ⊢
      cases hr <;> exact ⟨_, _, rfl⟩
    obtain ⟨a, b, he⟩ := hp
    obtain ⟨ha, hb⟩ := pair_components_in (level_transitive τ) (he ▸ (v c).property)
    let i : constructibleLevel τ := ⟨a, ha⟩
    let p : constructibleLevel τ := ⟨b, hb⟩
    exact ⟨⟨k, hn⟩, i, p, he, (realize_flatNodeBodyF hτ (Sum.elim v (tuple2 i p))
      (.inl C) (.inl d) (.inl n) (.inr 0) (.inr 1) (.inl T) k hn hd).2 (he ▸ hr)⟩

noncomputable def flatClosedF {A : Type} (C d : A) : membershipLanguage.Formula A :=
  allF ((memF none (some C)).imp
    (unpackPairF none (unpackPairF (.inr 0)
      (flatNodeF (.inl (.inl (some C))) (.inl (.inl (some d)))
        (.inr 0) (.inr 1) (.inl (.inr 1))))))

theorem realize_flatClosedF {A : Type} {τ α : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (C d : A)
    (hd : (v d).val = constructibleLevel α) :
    (flatClosedF C d).Realize v ↔ FlatCertificate α (v C).val := by
  simp only [flatClosedF, realize_allF, Language.Formula.realize_imp, realize_memF,
    realize_unpackPairF (level_transitive τ), Option.elim, Sum.elim_inr]
  let s := constructibleLevel τ
  let env (r k T m c : s) := Sum.elim (Sum.elim (fun i : Option A => i.elim r v)
    (tuple2 k T)) (tuple2 m c)
  have hnode (r k T m c : s) :
      (flatNodeF (.inl (.inl (some C))) (.inl (.inl (some d))) (.inr 0) (.inr 1)
        (.inl (.inr 1))).Realize (env r k T m c) ↔
      ∃ n : ℕ, m.val = numeral n ∧ FlatRule α (v C).val n c.val T.val :=
    realize_flatNodeF hτ (env r k T m c) (.inl (.inl (some C))) (.inl (.inl (some d)))
      (.inr 0) (.inr 1) (.inl (.inr 1)) hd
  change (∀ r : s, r.val ∈ (v C).val →
    ∃ k T : s, r.val = ZFSet.pair k.val T.val ∧ ∃ m c : s, k.val = ZFSet.pair m.val c.val ∧
      (flatNodeF (.inl (.inl (some C))) (.inl (.inl (some d))) (.inr 0) (.inr 1)
        (.inl (.inr 1))).Realize (env r k T m c)) ↔ _
  constructor
  · intro hc r hr
    let r' : s := ⟨r, (level_transitive τ).mem_trans hr (v C).property⟩
    obtain ⟨k, T, hpair, m, c, hkey, hrule⟩ := hc r' hr
    obtain ⟨n, hn, hcheck⟩ := (hnode r' k T m c).1 hrule
    exact ⟨n, c.val, T.val, by simpa only [hkey, hn, flatRow] using hpair, hcheck⟩
  · intro hc r hr
    obtain ⟨n, c, T, he, hcheck⟩ := hc r.val hr
    obtain ⟨hk, hT⟩ := pair_components_in (level_transitive τ) (he ▸ r.property)
    obtain ⟨hm, hc⟩ := pair_components_in (level_transitive τ) hk
    let k' : s := ⟨ZFSet.pair (numeral n) c, hk⟩
    let T' : s := ⟨T, hT⟩
    let m' : s := ⟨numeral n, hm⟩
    let c' : s := ⟨c, hc⟩
    exact ⟨k', T', he, m', c', rfl, (hnode r k' T' m' c').2 ⟨n, rfl, hcheck⟩⟩

noncomputable def flatSatisfiesF {A : Type} (d n c g : A) : membershipLanguage.Formula A :=
  exF (flatClosedF none (some d) ⊓
    exF (flatEntryF (some none) (some (some n)) (some (some c)) none ⊓ memF (some (some g)) none))

theorem realize_flatSatisfiesF {A : Type} {τ α : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (d n c g : A)
    (hd : (v d).val = constructibleLevel α) {k : ℕ} (p : FOSyntax k)
    (hn : (v n).val = numeral k) (hc : (v c).val = p.code)
    (a : Fin k → constructibleLevel α) (hg : (v g).val = tupleGraph assignmentKey a) :
    (flatSatisfiesF d n c g).Realize v ↔ p.formula.Realize a := by
  simp only [flatSatisfiesF, realize_exF, Language.Formula.realize_inf,
    realize_flatEntryF (level_transitive τ), realize_memF, Option.elim]
  let s := constructibleLevel τ
  let env (C : s) := fun i : Option A => i.elim C v
  have hclosed (C : s) : (flatClosedF none (some d)).Realize (env C) ↔ FlatCertificate α C.val :=
    realize_flatClosedF hτ (env C) none (some d) hd
  change (∃ C : s, (flatClosedF none (some d)).Realize (env C) ∧ ∃ T : s,
    ZFSet.pair (ZFSet.pair (v n).val (v c).val) T.val ∈ C.val ∧ (v g).val ∈ T.val) ↔ _
  constructor
  · rintro ⟨C, hC, T, hCT, ha⟩
    have hrow : flatRow k p.code T.val ∈ C.val := by
      simpa only [flatRow, hn, hc] using hCT
    exact (flatCertificate_correct ((hclosed C).1 hC) p hrow a).1 (hg ▸ ha)
  · intro ha
    obtain ⟨C, hCmem, hC, hrow⟩ := p.has_flatCertificate α
    let C' : s := ⟨C, level_mono hτ hCmem⟩
    let T : s := ⟨_, (pair_components_in (level_transitive τ)
      ((level_transitive τ).mem_trans hrow C'.property)).2⟩
    exact ⟨C', (hclosed C').2 hC, T, by simpa only [flatRow, hn, hc] using hrow,
      hg.symm ▸ (flatCertificate_correct hC p hrow a).2 ha⟩

noncomputable def flatTrueRowF {A : Type} (d r : A) : membershipLanguage.Formula A :=
  unpackPairF r (unpackPairF (.inr 0)
    (flatSatisfiesF (.inl (.inl d)) (.inr 0) (.inr 1) (.inl (.inr 1))))

theorem flatSatisfies_hasSyntax {A : Type} {τ α : Ordinal.{u}}
    (hτ : flatTableBound α ≤ τ) (v : A → constructibleLevel τ) (d n c g : A)
    (hd : (v d).val = constructibleLevel α) {k : ℕ} (hn : (v n).val = numeral k)
    (a : Fin k → constructibleLevel α) (hg : (v g).val = tupleGraph assignmentKey a)
    (h : (flatSatisfiesF d n c g).Realize v) :
    ∃ p : FOSyntax k, p.code = (v c).val ∧ p.formula.Realize a := by
  simp only [flatSatisfiesF, realize_exF, Language.Formula.realize_inf,
    realize_flatEntryF (level_transitive τ), realize_memF, Option.elim] at h
  obtain ⟨C, hC, T, hCT, ha⟩ := h
  have hcert : FlatCertificate α C.val :=
    (realize_flatClosedF hτ (fun i => i.elim C v) none (some d) hd).1 hC
  have hrow : flatRow k (v c).val T.val ∈ C.val := by
    simpa only [flatRow, ← hn] using hCT
  obtain ⟨p, hc, hp⟩ := flatCertificate_sound hcert k _ _ hrow
  exact ⟨p, hc, (hp a).1 (hg ▸ ha)⟩

theorem exists_exactFlatTruthGraph (α τ : Ordinal.{u}) (hτ : flatTableBound α ≤ τ)
    (hω : Ordinal.omega0 ≤ τ) (hd : constructibleLevel α ∈ constructibleLevel τ) :
    ∃ S ∈ constructibleLevel (Order.succ τ), ∀ {k : ℕ} (c : ZFSet.{u})
      (a : Fin k → constructibleLevel α),
      ZFSet.pair (ZFSet.pair (numeral k) c) (tupleGraph assignmentKey a) ∈ S ↔
        ∃ p : FOSyntax k, p.code = c ∧ p.formula.Realize a := by
  classical
  let s := constructibleLevel τ
  let d : s := ⟨_, hd⟩
  let S := s.sep (fun r => ∃ hr : r ∈ s, (flatTrueRowF (some ()) none).Realize
    (fun i => i.elim ⟨r, hr⟩ (fun _ : Unit => d)))
  refine ⟨S, ?_, ?_⟩
  · rw [level_succ]
    refine definable_of_finite (fun x hx => (ZFSet.mem_sep.1 hx).1)
      (flatTrueRowF (some ()) none) (fun _ : Unit => d) ?_
    intro x
    exact ⟨fun hx => (ZFSet.mem_sep.1 hx).2.choose_spec,
      fun hx => ZFSet.mem_sep.2 ⟨x.property, x.property, hx⟩⟩
  · intro k c a
    constructor
    · intro h
      obtain ⟨_, hr, hh⟩ := ZFSet.mem_sep.1 h
      simp only [flatTrueRowF, realize_unpackPairF (level_transitive τ), Option.elim,
        Sum.elim_inr] at hh
      obtain ⟨key', g, hr', n, c', hk', hs⟩ := hh
      obtain ⟨hk, hg⟩ := ZFSet.pair_inj.1 hr'
      obtain ⟨hn, hc⟩ := ZFSet.pair_inj.1 (hk.trans hk')
      obtain ⟨p, hp, hpa⟩ := flatSatisfies_hasSyntax hτ _ _ _ _ _ rfl hn.symm a hg.symm hs
      exact ⟨p, hp.trans hc.symm, hpa⟩
    rintro ⟨p, rfl, ha⟩
    let key := ZFSet.pair (numeral k) p.code
    let row := ZFSet.pair key (tupleGraph assignmentKey a)
    have hkey : key ∈ constructibleLevel (Ordinal.omega0 : Ordinal.{u}) :=
      ordered_pair_mem_level Ordinal.isSuccLimit_omega0
        (ordinal_mem_level.2 (Ordinal.natCast_lt_omega0 _)) p.code_mem
    let base := Order.succ (Order.succ (historyBound (max Ordinal.omega0 α)))
    have hbase : Order.succ (Order.succ base) ≤ τ := hτ
    have hkeybase : key ∈ constructibleLevel base := by
      apply level_mono _ hkey
      exact (le_max_left _ _).trans ((Order.le_succ _).trans ((Order.le_succ _).trans
        ((Order.le_succ _).trans ((Order.le_succ _).trans (Order.le_succ _)))))
    have htuple : tupleGraph assignmentKey a ∈ constructibleLevel base := by
      have hn : max (k : Ordinal.{u}) α ≤ max Ordinal.omega0 α :=
        max_le_max (Ordinal.natCast_lt_omega0 _).le le_rfl
      exact level_mono ((Order.succ_le_succ (Order.succ_le_succ (Order.succ_le_succ hn))).trans
        ((Order.le_succ _).trans (Order.le_succ _))) (assignmentGraph_mem a)
    have hrow : row ∈ s := by
      exact level_mono hbase (pair_mem_succ_succ hkeybase htuple)
    change row ∈ S
    refine ZFSet.mem_sep.2 ⟨hrow, hrow, ?_⟩
    simp only [flatTrueRowF, realize_unpackPairF (level_transitive τ), Option.elim,
      Sum.elim_inr]
    have hg := (pair_components_in (level_transitive τ) hrow).2
    have hnum := (pair_components_in (level_transitive τ) (level_mono hω hkey)).1
    have hcode := (pair_components_in (level_transitive τ) (level_mono hω hkey)).2
    refine ⟨⟨key, level_mono hω hkey⟩, ⟨_, hg⟩, rfl, ⟨_, hnum⟩, ⟨_, hcode⟩, rfl, ?_⟩
    exact (realize_flatSatisfiesF hτ _ _ _ _ _ rfl p rfl rfl a rfl).2 ha

def ExactTruthGraph (α : Ordinal.{u}) (S : ZFSet.{u}) : Prop :=
  ∀ {k : ℕ} (c : ZFSet.{u}) (a : Fin k → constructibleLevel α),
    ZFSet.pair (ZFSet.pair (numeral k) c) (tupleGraph assignmentKey a) ∈ S ↔
      ∃ p : FOSyntax k, p.code = c ∧ p.formula.Realize a

theorem exactFlatTruthGraph_mem_limit {α lam : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (hα : α < lam) (hω : Ordinal.omega0 < lam) :
    ∃ S ∈ constructibleLevel lam, ExactTruthGraph α S := by
  let τ := flatTableBound α
  have hτ : τ < lam := flatTableBound_lt hlam hα hω
  have h₀ : historyBound (max Ordinal.omega0 α) ≤ τ :=
    (Order.le_succ _).trans ((Order.le_succ _).trans ((Order.le_succ _).trans (Order.le_succ _)))
  have h₁ : Order.succ (max Ordinal.omega0 α) ≤ τ :=
    ((Order.le_succ _).trans (Order.le_succ _)).trans h₀
  obtain ⟨S, hS, htruth⟩ := exists_exactFlatTruthGraph α τ le_rfl
    ((le_max_left _ _).trans ((Order.le_succ _).trans h₁))
    (level_mono ((Order.succ_le_succ (le_max_right _ _)).trans h₁) (level_self_mem α))
  exact ⟨S, level_mono (hlam.succ_lt hτ).le hS, htruth⟩

theorem ExactTruthGraph.realize {α : Ordinal.{u}} {S : ZFSet.{u}} (hS : ExactTruthGraph α S)
    {k : ℕ} (p : FOSyntax k) (a : Fin k → constructibleLevel α) :
    ZFSet.pair (ZFSet.pair (numeral k) p.code) (tupleGraph assignmentKey a) ∈ S ↔
      p.formula.Realize a := by
  rw [hS]
  exact ⟨fun ⟨q, hq, h⟩ => FOSyntax.code_injective hq ▸ h, fun h => ⟨p, rfl, h⟩⟩

def includeMembership {s t : ZFSet.{u}} (hst : s ⊆ t) : s ↪[membershipLanguage] t where
  toFun x := ⟨x.val, hst x.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : t => x.val) h)
  map_fun' f := nomatch f
  map_rel' r := by
    cases r
    intro
    rfl

theorem elementary_of_finite_witness {s t : ZFSet.{u}} (hst : s ⊆ t)
    (hw : ∀ {n : ℕ} (p : FOSyntax (n + 1)) (v : Fin n → s) (a : t),
      p.formula.Realize (Fin.snoc (includeMembership hst ∘ v) a) →
      ∃ b : s, p.formula.Realize (Fin.snoc (includeMembership hst ∘ v)
        (includeMembership hst b))) : ElementaryIn hst := by
  classical
  let e := includeMembership hst
  have he : ∀ {n : ℕ} (φ : membershipLanguage.Formula (Fin n)) (v : Fin n → s),
      φ.Realize (e ∘ v) ↔ φ.Realize v := by
    apply e.isElementary_of_exists
    intro n φ v a ha
    let q : membershipLanguage.Formula (Fin (n + 1)) :=
      φ.toFormula.relabel (Sum.elim Empty.elim id)
    let ψ := FOSyntax.ofBounded q
    have hψ (xs : Fin (n + 1) → t) :
        ψ.formula.Realize xs ↔ φ.Realize default xs := by
      change (FOSyntax.ofBounded q).formula.Realize xs ↔ _
      rw [FOSyntax.realize_ofBounded q xs, realize_stageFormula,
        Language.Formula.boundedFormula_realize_eq_realize]
      simp only [q, Language.Formula.realize_relabel, Language.BoundedFormula.realize_toFormula]
      have hfree : (fun i : Empty => (xs ∘ Sum.elim Empty.elim id) (.inl i)) =
          (default : Empty → t) := Subsingleton.elim _ _
      have hbound : (fun i : Fin (n + 1) => (xs ∘ Sum.elim Empty.elim id) (.inr i)) = xs := rfl
      change φ.Realize (fun i : Empty => (xs ∘ Sum.elim Empty.elim id) (.inl i))
        (fun i : Fin (n + 1) => (xs ∘ Sum.elim Empty.elim id) (.inr i)) ↔ _
      rw [hfree, hbound]
    obtain ⟨b, hb⟩ := hw ψ v a ((hψ _).2 ha)
    exact ⟨b, (hψ _).1 hb⟩
  intro A φ v
  let i := Fintype.equivFin φ.freeVarFinset
  have ht' := Language.BoundedFormula.realize_restrictFreeVar
    (φ := φ) (f := i) (v := e ∘ v ∘ Subtype.val ∘ i.symm)
    (xs := (default : Fin 0 → t)) (e ∘ v) (fun a => by simp)
  have hs' := Language.BoundedFormula.realize_restrictFreeVar
    (φ := φ) (f := i) (v := v ∘ Subtype.val ∘ i.symm)
    (xs := (default : Fin 0 → s)) v (fun a => by simp)
  exact ht'.symm.trans ((he (φ.restrictFreeVar i) (v ∘ Subtype.val ∘ i.symm)).trans hs')

def WellOrderGraph (d W : ZFSet.{u}) : Prop :=
  WellFounded (fun x y : d => ZFSet.pair x.val y.val ∈ W) ∧
    ∀ x y : d, x = y ∨ ZFSet.pair x.val y.val ∈ W ∨ ZFSet.pair y.val x.val ∈ W

theorem existsUnique_least_in_graph {d W : ZFSet.{u}} (hW : WellOrderGraph d W)
    (P : d → Prop) (hP : ∃ x, P x) :
    ∃! x, P x ∧ ∀ y, ZFSet.pair y.val x.val ∈ W → ¬ P y := by
  obtain ⟨x, hx, hm⟩ := hW.1.has_min {x | P x} hP
  refine ⟨x, ⟨hx, fun y hy hpy => hm y hpy hy⟩, fun y ⟨hy, hym⟩ => ?_⟩
  rcases hW.2 y x with h | h | h
  · exact h
  · exact (hm y hy h).elim
  · exact (hym x h hx).elim

theorem assignment_mem_of_historyBound {α τ : Ordinal.{u}} (hτ : historyBound
    (max Ordinal.omega0 α) ≤ τ) {n : ℕ} (a : Fin n → constructibleLevel α) :
    tupleGraph assignmentKey a ∈ constructibleLevel τ := by
  apply level_mono _ (assignmentGraph_mem a)
  exact (Order.succ_le_succ (Order.succ_le_succ (Order.succ_le_succ
    (max_le_max (Ordinal.natCast_lt_omega0 _).le le_rfl)))).trans hτ

theorem numeral_mem_of_historyBound {α τ : Ordinal.{u}} (hτ : historyBound
    (max Ordinal.omega0 α) ≤ τ) (n : ℕ) : numeral n ∈ constructibleLevel τ :=
  ordinal_mem_level.2 ((Ordinal.natCast_lt_omega0 n).trans_le
    ((le_max_left _ _).trans ((Order.le_succ _).trans
      ((Order.le_succ _).trans ((Order.le_succ _).trans hτ)))))

theorem code_mem_of_historyBound {α τ : Ordinal.{u}} (hτ : historyBound
    (max Ordinal.omega0 α) ≤ τ) {n : ℕ} (p : FOSyntax n) :
    p.code ∈ constructibleLevel τ :=
  level_mono ((le_max_left _ _).trans ((Order.le_succ _).trans
    ((Order.le_succ _).trans ((Order.le_succ _).trans hτ)))) p.code_mem

noncomputable def truthOfExtensionF {A : Type} (S d n m c f y : A) :
    membershipLanguage.Formula A :=
  exF (funcF none (some m) (some d) ⊓ (subF (some f) none ⊓
    (evalAtF none (some n) (some y) ⊓ flatEntryF (some S) (some m) (some c) none)))

theorem realize_truthOfExtensionF {A : Type} {α τ : Ordinal.{u}} {T : ZFSet.{u}}
    (hτ : historyBound (max Ordinal.omega0 α) ≤ τ) (hT : ExactTruthGraph α T)
    (v : A → constructibleLevel τ) (S d n m c f y : A)
    (hS : (v S).val = T) (hd : (v d).val = constructibleLevel α)
    {k : ℕ} (hn : (v n).val = numeral k) (hm : (v m).val = numeral (k + 1))
    (a : Fin k → constructibleLevel α) (hf : (v f).val = tupleGraph assignmentKey a)
    (x : constructibleLevel α) (hy : (v y).val = x.val) :
    (truthOfExtensionF S d n m c f y).Realize v ↔
      ∃ p : FOSyntax (k + 1), p.code = (v c).val ∧ p.formula.Realize (Fin.snoc a x) := by
  simp only [truthOfExtensionF, realize_exF, Language.Formula.realize_inf,
    realize_funcF (level_transitive τ), realize_subF (level_transitive τ),
    realize_evalAtF (level_transitive τ), realize_flatEntryF (level_transitive τ),
    Option.elim, hS, hd, hn, hm, hf, hy, numeral, assignmentGraph_iff_func]
  constructor
  · rintro ⟨g, ⟨b, hb⟩, hsub, hx, hrow⟩
    have he := assignment_eq_snoc a x b (hb ▸ hsub) (hb ▸ hx)
    rw [hb, he] at hrow
    exact (hT _ _).1 hrow
  · intro hp
    let g := tupleGraph assignmentKey (Fin.snoc a x)
    refine ⟨⟨g, assignment_mem_of_historyBound hτ _⟩, ⟨_, rfl⟩, assignmentGraph_restrict a x,
      assignmentGraph_at_last a x, (hT _ _).2 hp⟩

theorem WellOrderGraph.toIsWellOrder {A R : ZFSet.{u}} (h : WellOrderGraph A R) :
    IsWellOrder A (fun x y : A => ZFSet.pair x.val y.val ∈ R) where
  wf := h.1
  trichotomous x y hxy hyx := by
    rcases h.2 x y with he | h | h
    · exact he
    · exact (hxy h).elim
    · exact (hyx h).elim

def LeastSource (A R g x a : ZFSet.{u}) : Prop :=
  a ∈ A ∧ ZFSet.pair a x ∈ g ∧
    ∀ b ∈ A, ZFSet.pair b a ∈ R → ZFSet.pair b x ∉ g

def leastSourceF {P : Type} (A R g x a : P) : membershipLanguage.Formula P :=
  memF a A ⊓ (evalAtF g a x ⊓
    allF ((memF none (some A) ⊓ evalAtF (some R) none (some a)).imp
      (evalAtF (some g) none (some x)).not))

theorem realize_leastSourceF {P : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : P → s) (A R g x a : P) :
    (leastSourceF A R g x a).Realize v ↔
      LeastSource (v A).val (v R).val (v g).val (v x).val (v a).val := by
  simp only [leastSourceF, LeastSource, Language.Formula.realize_inf,
    Language.Formula.realize_imp, Language.Formula.realize_not, realize_allF, realize_memF,
    realize_evalAtF hs, Option.elim]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨?_, ?_⟩))
  · intro h b hb hr
    exact h ⟨b, hs.mem_trans hb (v A).property⟩ ⟨hb, hr⟩
  · intro h b hb
    exact h b.val hb.1 hb.2

noncomputable def orderBySourceF : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
  let p (i : Fin 3) : (Fin 3 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inl i)
  let x : (Fin 3 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inr 0)
  let y : (Fin 3 ⊕ Fin 2) ⊕ Fin 2 := .inl (.inr 1)
  let a : (Fin 3 ⊕ Fin 2) ⊕ Fin 2 := .inr 0
  let b : (Fin 3 ⊕ Fin 2) ⊕ Fin 2 := .inr 1
  (leastSourceF (p 0) (p 1) (p 2) x a ⊓
    (leastSourceF (p 0) (p 1) (p 2) y b ⊓ evalAtF (p 1) a b)).iExs (Fin 2)

theorem realize_orderBySourceF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (p : Fin 3 → s) (x y : s) :
    binaryRealize p orderBySourceF x y ↔
      ∃ a b, LeastSource (p 0).val (p 1).val (p 2).val x.val a ∧
        LeastSource (p 0).val (p 1).val (p 2).val y.val b ∧
        ZFSet.pair a b ∈ (p 1).val := by
  simp only [orderBySourceF, binaryRealize, Language.Formula.realize_iExs,
    Language.Formula.realize_inf, realize_leastSourceF hs, realize_evalAtF hs, Sum.elim_inl,
    Sum.elim_inr]
  constructor
  · rintro ⟨a, ha, hb, hab⟩
    exact ⟨(a 0).val, (a 1).val, ha, hb, hab⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    let a' : s := ⟨a, hs.mem_trans ha.1 (p 0).property⟩
    let b' : s := ⟨b, hs.mem_trans hb.1 (p 0).property⟩
    exact ⟨tuple2 a' b', ha, hb, hab⟩

theorem wellOrderGraph_of_constructible_surjection {lam : Ordinal.{u}} {A R g B : ZFSet.{u}}
    (hlam : Order.IsSuccLimit lam) (hA : A ∈ constructibleLevel lam)
    (hR : R ∈ constructibleLevel lam) (hg : g ∈ constructibleLevel lam)
    (hB : B ∈ constructibleLevel lam) (horder : WellOrderGraph A R)
    (hfunc : ZFSet.IsFunc A B g)
    (honto : ∀ y ∈ B, ∃ a ∈ A, ZFSet.pair a y ∈ g) :
    ∃ W ∈ constructibleLevel lam, WellOrderGraph B W ∧
      ((∀ a b c : A, ZFSet.pair a.val b.val ∈ R → ZFSet.pair b.val c.val ∈ R →
        ZFSet.pair a.val c.val ∈ R) →
      ∀ a b c : B, ZFSet.pair a.val b.val ∈ W → ZFSet.pair b.val c.val ∈ W →
        ZFSet.pair a.val c.val ∈ W) := by
  classical
  let ps : Fin 4 → constructibleLevel lam :=
    Fin.cons ⟨A, hA⟩ (tuple3 ⟨R, hR⟩ ⟨g, hg⟩ ⟨B, hB⟩)
  obtain ⟨τ, hτ, hps⟩ := local_tuple hlam ps
  let p : Fin 3 → constructibleLevel τ := tuple3 ⟨A, hps 0⟩ ⟨R, hps 1⟩ ⟨g, hps 2⟩
  let W := relationGraph p orderBySourceF
  have hW : W ∈ constructibleLevel lam :=
    level_mono (hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hτ))).le
      (relationGraph_mem _ _)
  have hex (b : B) : ∃! a : A, LeastSource A R g b.val a.val := by
    obtain ⟨a, ha, hag⟩ := honto b.val b.property
    obtain ⟨z, hz, hu⟩ := existsUnique_least_in_graph horder
      (fun a : A => ZFSet.pair a.val b.val ∈ g) ⟨⟨a, ha⟩, hag⟩
    refine ⟨z, ⟨z.property, hz.1, fun c hc => hz.2 ⟨c, hc⟩⟩, fun c hc => ?_⟩
    exact hu c ⟨hc.2.1, fun d hd => hc.2.2 d.val d.property hd⟩
  let source (b : B) : A := (hex b).exists.choose
  have hsource (b : B) : LeastSource A R g b.val (source b).val :=
    (hex b).exists.choose_spec
  have huniq (b : B) (a : A) (ha : LeastSource A R g b.val a.val) : a = source b :=
    ExistsUnique.unique (hex b) ha (hsource b)
  have hrel (x y : B) : ZFSet.pair x.val y.val ∈ W ↔
      ZFSet.pair (source x).val (source y).val ∈ R := by
    let hx : constructibleLevel τ := ⟨x.val, (level_transitive τ).mem_trans x.property (hps 3)⟩
    let hy : constructibleLevel τ := ⟨y.val, (level_transitive τ).mem_trans y.property (hps 3)⟩
    refine ((pair_mem_relationGraph p orderBySourceF hx hy).trans
      (realize_orderBySourceF (level_transitive τ) p hx hy)).trans ?_
    change (∃ a b, LeastSource A R g x.val a ∧ LeastSource A R g y.val b ∧
      ZFSet.pair a b ∈ R) ↔ _
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      have ha' := congrArg Subtype.val (huniq x ⟨a, ha.1⟩ ha)
      have hb' := congrArg Subtype.val (huniq y ⟨b, hb.1⟩ hb)
      exact ha' ▸ hb' ▸ hab
    · intro h
      exact ⟨_, _, hsource x, hsource y, h⟩
  refine ⟨W, hW, ⟨?_, ?_⟩, ?_⟩
  · exact (InvImage.wf source horder.1).mono (fun x y h => (hrel x y).1 h)
  · intro x y
    rcases horder.2 (source x) (source y) with he | h | h
    · left
      apply Subtype.ext
      have hx := (hsource x).2.1
      have hy := (hsource y).2.1
      rw [← he] at hy
      exact ExistsUnique.unique (hfunc.2 _ (source x).property) hx hy
    · exact Or.inr (Or.inl ((hrel _ _).2 h))
    · exact Or.inr (Or.inr ((hrel _ _).2 h))
  · intro ht a b c hab hbc
    exact (hrel a c).2 (ht _ _ _ ((hrel a b).1 hab) ((hrel b c).1 hbc))

/-
Names are unique definitions from finitely many parameters in B.
They compose by quantifying over the uniquely defined parameters.
The resulting hull is elementary when witnesses can be selected
by such definitions.
-/

def Named (t : ZFSet.{u}) (B : Set ZFSet.{u}) (x : t) : Prop :=
  ∃ (P : Type) (_ : Finite P) (p : P → t), (∀ i, (p i).val ∈ B) ∧
    ∃ φ : membershipLanguage.Formula (Option P),
    ∀ y : t, φ.Realize (fun i => i.elim y p) ↔ y = x

theorem Named.base {t : ZFSet.{u}} {B : Set ZFSet.{u}} (x : t) (h : x.val ∈ B) :
    Named t B x := by
  refine ⟨Unit, inferInstance, fun _ => x, fun _ => h, eqF none (some ()), fun y => ?_⟩
  rw [realize_eqF]
  rfl

theorem Named.close {t : ZFSet.{u}} {B : Set ZFSet.{u}}
    {I : Type} [Finite I] (v : I → t) (hv : ∀ i, Named t B (v i))
    (ψ : membershipLanguage.Formula (Option I)) (x : t)
    (h : ∀ y : t, ψ.Realize (fun i => i.elim y v) ↔ y = x) : Named t B x := by
  classical
  unfold Named at hv
  choose P hP p hp φ hφ using hv
  let : ∀ i, Finite (P i) := hP
  let Q := Σ i, P i
  let q (a : Q) := p a.1 a.2
  let f (i : I) : Option (P i) → Option Q ⊕ I :=
    fun b => b.elim (.inr i) (fun j => .inl (some ⟨i,j⟩))
  let g : Option I → Option Q ⊕ I := fun b => b.elim (.inl none) Sum.inr
  let χ := ((Language.Formula.iInf fun i => (φ i).relabel (f i)) ⊓ ψ.relabel g).iExs I
  refine ⟨Q, inferInstance, q, fun a => hp a.1 a.2, χ, fun y => ?_⟩
  let w : Option Q → t := fun j => j.elim y q
  have hf (a : I → t) (i : I) : Sum.elim w a ∘ f i = fun b => b.elim (a i) (p i) := by
    funext b
    cases b <;> rfl
  have hg (a : I → t) : Sum.elim w a ∘ g = fun b => b.elim y a := by
    funext b
    cases b <;> rfl
  change χ.Realize w ↔ _
  simp only [χ, Language.Formula.realize_iExs, Language.Formula.realize_inf,
    Language.Formula.realize_iInf, Language.Formula.realize_relabel, hf, hg, hφ]
  constructor
  · rintro ⟨a, ha, hy⟩
    obtain rfl : a = v := funext ha
    exact (h y).1 hy
  · intro hy
    exact ⟨v, fun _ => rfl, (h y).2 hy⟩

def Finds (t : ZFSet.{u}) (B : Set ZFSet.{u}) (d : ZFSet.{u}) : Prop :=
  ∀ {P : Type} [Finite P] (v : P → t), (∀ i, Named t B (v i)) →
    ∀ (φ : membershipLanguage.Formula (Option P)) (x : t), x.val ∈ d →
      φ.Realize (fun i => i.elim x v) →
      ∃ y : t, Named t B y ∧ y.val ∈ d ∧ φ.Realize (fun i => i.elim y v)

theorem Finds.tuple {t d : ZFSet.{u}} {B : Set ZFSet.{u}} (hd : Finds t B d)
    (s : t) (hs : s.val = d) (hN : Named t B s)
    {P : Type} [Finite P] (v : P → t) (hv : ∀ i, Named t B (v i)) :
    ∀ {n : ℕ} (φ : membershipLanguage.Formula (P ⊕ Fin n)) (a : Fin n → t),
      (∀ i, (a i).val ∈ d) → φ.Realize (Sum.elim v a) →
      ∃ b : Fin n → t, (∀ i, Named t B (b i)) ∧ (∀ i, (b i).val ∈ d) ∧
        φ.Realize (Sum.elim v b) := by
  intro n
  induction n generalizing P with
  | zero =>
    intro φ a ha h
    exact ⟨a, fun i => i.elim0, ha, h⟩
  | succ n ih =>
    intro φ a ha h
    let q : Option P → t := fun i => i.elim s v
    have hq : ∀ i, Named t B (q i) := by rintro (_|i); exact hN; exact hv i
    let f : P ⊕ Fin (n + 1) → Option (Option P) ⊕ Fin n :=
      Sum.elim (fun i => .inl (some (some i))) (Fin.cases (.inl none) Sum.inr)
    let χ := ((Language.Formula.iInf (fun i : Fin n =>
      memF (.inr i) (.inl (some none)))) ⊓ φ.relabel f).iExs (Fin n)
    have hχ (x : t) : χ.Realize (fun i => i.elim x q) ↔
        ∃ b : Fin n → t, (∀ i, (b i).val ∈ d) ∧ φ.Realize (Sum.elim v (Fin.cons x b)) := by
      have hf (b : Fin n → t) :
          Sum.elim (fun i => i.elim x q) b ∘ f = Sum.elim v (Fin.cons x b) := by
        funext i
        rcases i with i|i
        · rfl
        · exact Fin.cases rfl (fun _ => rfl) i
      simp only [χ, Language.Formula.realize_iExs, Language.Formula.realize_inf,
        Language.Formula.realize_iInf, Language.Formula.realize_relabel, hf]
      simp only [realize_memF, Sum.elim_inl, Sum.elim_inr, Option.elim, q, hs]
    have ha' : Fin.cons (a 0) (a ∘ Fin.succ) = a := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    obtain ⟨x, hx, hxd, hχx⟩ := hd q hq χ (a 0) (ha 0)
      ((hχ _).2 ⟨a ∘ Fin.succ, fun i => ha _, by rwa [ha']⟩)
    obtain ⟨b, hb, hφ⟩ := (hχ x).1 hχx
    let u : Option P → t := fun i => i.elim x v
    have hu : ∀ i, Named t B (u i) := by rintro (_|i); exact hx; exact hv i
    let g : P ⊕ Fin (n+1) → Option P ⊕ Fin n :=
      Sum.elim (fun i => .inl (some i)) (Fin.cases (.inl none) Sum.inr)
    have hg (c : Fin n → t) : Sum.elim u c ∘ g = Sum.elim v (Fin.cons x c) := by
      funext i
      rcases i with i|i
      · rfl
      · exact Fin.cases rfl (fun _ => rfl) i
    obtain ⟨c, hc, hcd, hψ⟩ := ih u hu (φ.relabel g) b hb (by
      rwa [Language.Formula.realize_relabel, hg])
    rw [Language.Formula.realize_relabel, hg] at hψ
    exact ⟨Fin.cons x c, Fin.cases hx hc, Fin.cases hxd hcd, hψ⟩

theorem defSubset_ambient {t : ZFSet.{u}} (ht : t.IsTransitive)
    {n : ℕ} (φ : membershipLanguage.Formula (Option (Fin n))) (d b : t)
    (p : Fin n → t) (hp : ∀ i, (p i).val ∈ d.val) :
    (definesSubsetF φ).Realize (Sum.elim p (tuple2 d b)) ↔
    b.val ⊆ d.val ∧ ∀ x : d.val, x.val ∈ b.val ↔
      φ.Realize (fun i => i.elim x (fun j => ⟨(p j).val, hp j⟩)) := by
  let hd := ht _ d.property
  let q : Fin n → d.val := fun i => ⟨(p i).val, hp i⟩
  let e := cutInclusion hd
  have he := realize_definesSubsetF φ d b (e ∘ q)
  refine he.trans (and_congr ?_ ?_)
  · exact ⟨fun h x hx => h ⟨x, ht.mem_trans hx b.property⟩ hx, fun h _ hx => h hx⟩
  · have hv (x : d.val) : (fun i : Option (Fin n) => i.elim (e x) (e ∘ q)) =
        e ∘ (fun i => i.elim x q) := by
      funext i
      cases i <;> rfl
    constructor
    · intro h x
      have h' := h (e x)
      rw [hv, realize_cutInclusion] at h'
      exact h'
    · intro h y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [hv, realize_cutInclusion]
      exact h x

theorem Finds.succ {t : ZFSet.{u}} {B : Set ZFSet.{u}} (ht : t.IsTransitive)
    (d : t) (hN : Named t B d) (hd : Finds t B d.val) : Finds t B (definableSubsets d.val) := by
  intro P _ v hv φ x hx hφ
  obtain ⟨n,ψ,a,hsub,hψ⟩ := exists_defining_formula hx
  let a' : Fin n → t := fun i => ⟨(a i).val, ht.mem_trans (a i).property d.property⟩
  let q : Option P → t := fun i => i.elim d v
  have hq : ∀ i, Named t B (q i) := by rintro (_|i); exact hN; exact hv i
  let f : Option P → Option (Option P ⊕ Fin n) :=
    fun i => i.elim none (fun j => some (.inl (some j)))
  let g : Fin n ⊕ Fin 2 → Option (Option P ⊕ Fin n) :=
    Sum.elim (some ∘ Sum.inr) (tuple2 (some (.inl none)) none)
  let χ := exF (φ.relabel f ⊓ (definesSubsetF ψ).relabel g)
  have hχ (b : Fin n → t) : χ.Realize (Sum.elim q b) ↔
      ∃ y : t, φ.Realize (fun i => i.elim y v) ∧
        (definesSubsetF ψ).Realize (Sum.elim b (tuple2 d y)) := by
    rw [realize_exF]
    apply exists_congr
    intro y
    let w : Option (Option P ⊕ Fin n) → t := fun i => i.elim y (Sum.elim q b)
    have hf : w ∘ f = fun i => i.elim y v := by funext i; cases i <;> rfl
    have hg : w ∘ g = Sum.elim b (tuple2 d y) := by
      funext i
      rcases i with i|i
      · rfl
      · fin_cases i <;> rfl
    change (φ.relabel f ⊓ (definesSubsetF ψ).relabel g).Realize w ↔ _
    rw [Language.Formula.realize_inf, Language.Formula.realize_relabel,
      Language.Formula.realize_relabel, hf, hg]
  obtain ⟨b,hb,hbd,hχb⟩ := hd.tuple d rfl hN q hq χ a' (fun i => (a i).property)
    ((hχ a').2 ⟨x,hφ,(defSubset_ambient ht ψ d x a' (fun i => (a i).property)).2 ⟨hsub,hψ⟩⟩)
  obtain ⟨y,hy,hdef⟩ := (hχ b).1 hχb
  obtain ⟨hyb,hyψ⟩ := (defSubset_ambient ht ψ d y b hbd).1 hdef
  refine ⟨y, ?_, definable_of_finite hyb ψ _ hyψ, hy⟩
  let w : Option (Fin n) → t := fun i => i.elim d b
  let k : Fin n ⊕ Fin 2 → Option (Option (Fin n)) :=
    Sum.elim (some ∘ some) (tuple2 (some none) none)
  apply Named.close w (by rintro (_|i); exact hN; exact hb i) ((definesSubsetF ψ).relabel k)
  intro z
  have hk : (fun i => i.elim z w) ∘ k = Sum.elim b (tuple2 d z) := by
    funext i
    rcases i with i|i
    · rfl
    · fin_cases i <;> rfl
  rw [Language.Formula.realize_relabel, hk]
  refine ⟨fun hz => ?_, by rintro rfl; exact hdef⟩
  obtain ⟨hzb,hzψ⟩ := (defSubset_ambient ht ψ d z b hbd).1 hz
  exact Subtype.ext (ext_in hzb hyb fun a => (hzψ a).trans (hyψ a).symm)

theorem Named.uniqueAt {t : ZFSet.{u}} {B : Set ZFSet.{u}} {P : Type} [Finite P]
    (v : P → t) (hv : ∀ i, Named t B (v i)) (φ : membershipLanguage.Formula (Option P))
    (x : t) (hx : φ.Realize (fun i => i.elim x v))
    (hu : ∀ y : t, φ.Realize (fun i => i.elim y v) → y = x) : Named t B x :=
  Named.close v hv φ x fun y => ⟨hu y, by rintro rfl; exact hx⟩

theorem Named.least {t : ZFSet.{u}} {B : Set ZFSet.{u}} {P : Type} [Finite P]
    (v : P → t) (hv : ∀ i, Named t B (v i)) (φ : membershipLanguage.Formula (Option P))
    (x : t) (hx : φ.Realize (fun i => i.elim x v))
    (hl : ∀ y : t, φ.Realize (fun i => i.elim y v) → y = x ∨ x.val ∈ y.val) :
    Named t B x := by
  let f : Option P → Option (Option P) := fun i => i.elim none (some ∘ some)
  let ψ := φ ⊓ allF ((φ.relabel f).imp (eqF none (some none) ⊔ memF (some none) none))
  have hψ (y : t) : ψ.Realize (fun i => i.elim y v) ↔
      φ.Realize (fun i => i.elim y v) ∧
      ∀ z : t, φ.Realize (fun i => i.elim z v) → z = y ∨ y.val ∈ z.val := by
    rw [Language.Formula.realize_inf, realize_allF]
    refine and_congr_right fun _ => forall_congr' fun z => ?_
    have hf : (fun j : Option (Option P) => j.elim z (fun i => i.elim y v)) ∘ f =
        fun i => i.elim z v := by funext i; cases i <;> rfl
    rw [Language.Formula.realize_imp, Language.Formula.realize_relabel, hf,
      Language.Formula.realize_sup, realize_eqF, realize_memF]
    rfl
  refine Named.uniqueAt v hv ψ x ((hψ x).2 ⟨hx,hl⟩) (fun y hy => ?_)
  have h := (hψ y).1 hy
  rcases hl y h.1 with h'|h'
  · exact h'
  rcases h.2 x hx with h''|h''
  · exact h''.symm
  · exact (ZFSet.mem_asymm h' h'').elim

theorem Named.level {t : ZFSet.{u}} {B : Set ZFSet.{u}} (ht : t.IsTransitive)
    {τ β : Ordinal.{u}} (H a d : t) (hH : H.val = rawHistory τ) (ha : a.val = β.toZFSet)
    (hd : d.val = constructibleLevel β) (hβ : β < τ)
    (hHN : Named t B H) (haN : Named t B a) : Named t B d := by
  let p : Fin 2 → t := tuple2 H a
  have hp : ∀ i, Named t B (p i) := by
    intro i
    fin_cases i
    · exact hHN
    · exact haN
  apply Named.close p hp (evalAtF (some 0) (some 1) none)
  intro y
  rw [realize_evalAtF ht]
  change ZFSet.pair a.val y.val ∈ H.val ↔ y = d
  rw [hH, ha, mem_rawHistory, and_iff_right hβ, ← hd, Subtype.ext_iff]

theorem Named.pred {t : ZFSet.{u}} {B : Set ZFSet.{u}} (ht : t.IsTransitive)
    {β : Ordinal.{u}} (a b : t) (ha : a.val = (Order.succ β).toZFSet)
    (hb : b.val = β.toZFSet) (haN : Named t B a) : Named t B b := by
  let v : Unit → t := fun _ => a
  apply Named.close v (fun _ => haN) (succF (some ()) none)
  intro y
  rw [realize_succF ht]
  change a.val = insert y.val y.val ↔ y = b
  rw [ha, ordinal_succ_repr, ← hb]
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have h₁ : b.val ∈ insert y.val y.val := h ▸ ZFSet.mem_insert_iff.2 (Or.inl rfl)
  have h₂ : y.val ∈ insert b.val b.val := h.symm ▸ ZFSet.mem_insert_iff.2 (Or.inl rfl)
  rcases ZFSet.mem_insert_iff.1 h₂ with h₂|h₂
  · exact Subtype.ext h₂
  rcases ZFSet.mem_insert_iff.1 h₁ with h₁|h₁
  · exact Subtype.ext h₁.symm
  · exact (ZFSet.mem_asymm h₁ h₂).elim

theorem Finds.of_history {t : ZFSet.{u}} {B : Set ZFSet.{u}} (ht : t.IsTransitive)
    {τ : Ordinal.{u}} (H : t) (hH : H.val = rawHistory τ) (hHN : Named t B H)
    (hmem : ∀ β < τ, β.toZFSet ∈ t ∧ constructibleLevel β ∈ t) :
    ∀ β < τ, ∀ a : t, a.val = β.toZFSet → Named t B a → Finds t B (constructibleLevel β) := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro _ _ _ _ P _ v hv φ x hx
    exact (ZFSet.notMem_empty _ (level_zero ▸ hx)).elim
  | add_one β ih =>
    rw [← Order.succ_eq_add_one]
    intro hβ a ha haN
    have hbt := (Order.lt_succ β).trans hβ
    let b : t := ⟨β.toZFSet,(hmem _ hbt).1⟩
    let d : t := ⟨constructibleLevel β,(hmem _ hbt).2⟩
    have hb := Named.pred ht a b ha rfl haN
    have hd := Named.level ht H b d hH rfl rfl hbt hHN hb
    rw [level_succ]
    intro P _ v hv
    exact Finds.succ ht d hd (fun {Q} _ => ih hbt b rfl hb (P := Q)) v hv
  | limit β hlim ih =>
    intro hβ _ _ _ P _ v hv φ x hx hφ
    let Good (i : Ordinal.{u}) := i < τ ∧ ∃ z : t, z.val ∈ constructibleLevel i ∧
      φ.Realize (fun j => j.elim z v)
    obtain ⟨j,hj,hxj⟩ := local_member hlim hx
    have hjg : Good j := ⟨hj.trans hβ,x,hxj,hφ⟩
    obtain ⟨i,hi,hm⟩ := Ordinal.lt_wf.has_min {i | Good i} ⟨j,hjg⟩
    have hmin (k : Ordinal.{u}) (hk : Good k) : i ≤ k := le_of_not_gt (hm k hk)
    have hib := (hmin j hjg).trans_lt hj
    obtain ⟨hit,z,hz,hzφ⟩ := (show Good i from hi)
    let a : t := ⟨i.toZFSet,(hmem _ hit).1⟩
    let q : Option P → t := fun l => l.elim H v
    have hq : ∀ l, Named t B (q l) := by rintro (_|l); exact hHN; exact hv l
    let f : Option P → Option (Option (Option (Option P))) :=
      fun l => l.elim none (fun m => some (some (some (some m))))
    let ψ := exF (evalAtF (some (some none)) (some none) none ⊓
      exF (memF none (some none) ⊓ φ.relabel f))
    have hp (y : t) : ψ.Realize (fun l => l.elim y q) ↔
        ∃ k, Good k ∧ y.val = k.toZFSet := by
      have hf (d b : t) :
          (fun l : Option (Option (Option (Option P))) =>
           l.elim b (fun m => m.elim d (fun n => n.elim y q))) ∘ f =
          fun l => l.elim b v := by funext l; cases l <;> rfl
      simp only [ψ, realize_exF, Language.Formula.realize_inf, realize_evalAtF ht,
        realize_memF, Language.Formula.realize_relabel, hf]
      change (∃ d : t, ZFSet.pair y.val d.val ∈ H.val ∧
        ∃ b : t, b.val ∈ d.val ∧ φ.Realize (fun l => l.elim b v)) ↔ _
      rw [hH]
      constructor
      · rintro ⟨d,hd,b,hb,hbφ⟩
        obtain ⟨k,hk⟩ := ZFSet.mem_range.1 hd
        obtain ⟨hy,he⟩ := ZFSet.pair_inj.1 hk
        exact ⟨k.val,⟨k.property,b,he.symm ▸ hb,hbφ⟩,hy.symm⟩
      · rintro ⟨k,⟨hk,b,hb,hbφ⟩,hy⟩
        exact ⟨⟨_,(hmem k hk).2⟩, hy.symm ▸ mem_rawHistory.2 ⟨hk,rfl⟩, b,hb,hbφ⟩
    have ha : Named t B a := by
      apply Named.least q hq ψ a ((hp _).2 ⟨i,hi,rfl⟩)
      intro y hy
      obtain ⟨k,hk,e⟩ := (hp y).1 hy
      rcases (hmin k hk).lt_or_eq with h|h
      · exact Or.inr (e.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 h)
      · exact Or.inl (Subtype.ext (e.trans (congrArg Ordinal.toZFSet h.symm)))
    obtain ⟨y,hy,hy',hyφ⟩ := ih i hib hit a rfl ha v hv φ z hz hzφ
    exact ⟨y,hy,level_mono hib.le hy',hyφ⟩

private theorem reflect_defined_top {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (d : X)
    (heq : t = definableSubsets d.val) {n : ℕ}
    (φ : membershipLanguage.Formula (Option (Fin n))) (p : Fin n → membersIn X d.val) :
    ∃ b : X,
      (∀ x : X, x.val ∈ b.val → x.val ∈ d.val) ∧
      ∀ x : membersIn X d.val, x.val ∈ b.val ↔ φ.Realize (fun i => i.elim x p) := by
  let dt : t := ⟨d.val, hXt d.property⟩
  let hd : d.val ⊆ t := ht _ dt.property
  let q (i : Fin n) : d.val := ⟨(p i).val, membersIn_right _ _ (p i).property⟩
  let c := d.val.sep (fun x => ∃ hx : x ∈ d.val, φ.Realize (fun i => i.elim ⟨x, hx⟩ q))
  have hc (x : d.val) : x.val ∈ c ↔ φ.Realize (fun i => i.elim x q) := by
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨x.property, x.property, hx⟩⟩
  have hcsub : c ⊆ d.val := fun _ h => (ZFSet.mem_sep.1 h).1
  have hce : c ∈ t := heq ▸ definable_of_finite hcsub φ q hc
  let ct : t := ⟨c, hce⟩
  let v : Fin n ⊕ Fin 2 → X := Sum.elim (fun i => cutInclude (p i)) (tuple2 d d)
  let w : Option (Fin n ⊕ Fin 2) → t := fun i => i.elim ct (fun j => ⟨(v j).val, hXt (v j).property⟩)
  let rename : Fin n ⊕ Fin 2 → Option (Fin n ⊕ Fin 2) :=
    Sum.elim (some ∘ Sum.inl) (Fin.cases (some (.inr 0)) (fun _ => none))
  let ψ := (definesSubsetF φ).relabel rename
  have hw : w ∘ rename = Sum.elim (fun i => cutInclude (cutInclusion hd (q i))) (tuple2 dt ct) := by
    funext i
    rcases i with i | i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have hct : ψ.Realize w := by
    simp only [ψ, Language.Formula.realize_relabel, hw]
    refine (realize_definesSubsetF φ dt ct (cutInclusion hd ∘ q)).2
      ⟨fun _ hx => hcsub hx, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (cutInclusion hd).surjective x
    have hv : (fun i : Option (Fin n) => i.elim ((cutInclusion hd) y) (cutInclusion hd ∘ q)) =
        cutInclusion hd ∘ (fun i => i.elim y q) := by
      funext i
      cases i <;> rfl
    rw [hv, realize_cutInclusion hd]
    exact hc y
  obtain ⟨b, hb⟩ := he.witness ψ v ⟨ct, hct⟩
  let w' : Option (Fin n ⊕ Fin 2) → X := fun i => i.elim b v
  have hw' : (fun i => (⟨(w' i).val, hXt (w' i).property⟩ : t)) =
      fun i => i.elim ⟨b.val, hXt b.property⟩ (fun j => ⟨(v j).val, hXt (v j).property⟩) := by
    funext i
    cases i <;> rfl
  have hb' : ψ.Realize w' := (he ψ w').1 (hw'.symm ▸ hb)
  have hv' : w' ∘ rename = Sum.elim (fun i => cutInclude (p i)) (tuple2 d b) := by
    funext i
    rcases i with i | i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  simp only [ψ, Language.Formula.realize_relabel, hv'] at hb'
  exact ⟨b, (realize_definesSubsetF φ d b p).1 hb'⟩

theorem collapse_top {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (hX : RestrictedExtensional X)
    (d : X) (heq : t = definableSubsets d.val) :
    collapsedModel X = definableSubsets (collapse d) := by
  ext z
  constructor
  · intro hz
    obtain ⟨b, rfl⟩ := ZFSet.mem_range.1 hz
    exact collapse_def_forward (hXt := hXt) ht he hX d b (heq ▸ hXt b.property)
  · intro hz
    obtain ⟨n, φ, q, hsub, hq⟩ := exists_defining_formula hz
    let E := collapseCut hX d
    let p : Fin n → membersIn X d.val := E.symm ∘ q
    obtain ⟨b, hφ⟩ := reflect_defined_top (hXt := hXt) ht he d heq φ p
    obtain ⟨hsub', hφ'⟩ := (collapse_defines_iff hX d b φ p).1 hφ
    have hp : E ∘ p = q := funext fun _ => E.apply_symm_apply _
    have hzb : collapse b = z := ext_in hsub' hsub (fun x => by rw [hφ' x, hq x, hp])
    exact ZFSet.mem_range.2 ⟨b, hzb⟩

theorem reflect_components {X t : ZFSet.{u}} {hXt : X ⊆ t} (ht : t.IsTransitive)
    (he : ElementaryIn hXt) (c : X) {a b : ZFSet.{u}} (hc : c.val = ZFSet.pair a b) :
    a ∈ X ∧ b ∈ X := by
  obtain ⟨ha,hb⟩ := pair_components_in ht (hc ▸ hXt c.property)
  let v : Unit → X := fun _ => c
  let ψ : membershipLanguage.Formula (Option Unit) :=
    exF (pairF (some (some ())) (some none) none)
  have hψ (x : t) : ψ.Realize (fun i => i.elim x (intoAmbient hXt ∘ v)) ↔
      ∃ y : t, c.val = ZFSet.pair x.val y.val := by
    simp only [ψ, realize_exF, realize_pairF ht]
    rfl
  obtain ⟨x,hx⟩ := he.witness ψ v ⟨⟨_,ha⟩,(hψ _).2 ⟨⟨_,hb⟩,hc⟩⟩
  obtain ⟨y,hy⟩ := (hψ (intoAmbient hXt x)).1 hx
  obtain ⟨hx',hy'⟩ := ZFSet.pair_inj.1 (hy.symm.trans hc)
  have haX : a ∈ X := hx' ▸ x.property
  let χ : membershipLanguage.Formula (Option (Fin 2)) := pairF (some 0) (some 1) none
  let w := tuple2 c (⟨a,haX⟩ : X)
  have hχ (z : t) : χ.Realize (fun i => i.elim z (intoAmbient hXt ∘ w)) ↔
      c.val = ZFSet.pair a z.val := realize_pairF ht _ _ _ _
  obtain ⟨z,hz⟩ := he.witness χ w ⟨⟨_,hb⟩,(hχ _).2 hc⟩
  have hz' : z.val = b := (ZFSet.pair_inj.1 (((hχ (intoAmbient hXt z)).1 hz).symm.trans hc)).2
  exact ⟨haX,hz' ▸ z.property⟩

theorem collapse_of_unordered {X : ZFSet.{u}} (c a b : X)
    (hc : c.val = ({a.val, b.val} : ZFSet.{u})) :
    collapse c = ({collapse a, collapse b} : ZFSet.{u}) := by
  ext z
  rw [mem_collapse, ZFSet.mem_pair]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases ZFSet.mem_pair.1 (hc ▸ hx) with h|h
    · exact Or.inl (congrArg _ (Subtype.ext h))
    · exact Or.inr (congrArg _ (Subtype.ext h))
  · rintro (rfl|rfl)
    · exact ⟨a,hc.symm ▸ ZFSet.mem_pair.2 (Or.inl rfl),rfl⟩
    · exact ⟨b,hc.symm ▸ ZFSet.mem_pair.2 (Or.inr rfl),rfl⟩

theorem collapse_of_pair {X t : ZFSet.{u}} {hXt : X ⊆ t} (ht : t.IsTransitive)
    (he : ElementaryIn hXt) (c a b : X) (hc : c.val = ZFSet.pair a.val b.val)
    : collapse c = ZFSet.pair (collapse a) (collapse b) := by
  have hs : ({a.val} : ZFSet.{u}) ∈ c.val :=
    hc.symm ▸ ZFSet.mem_pair.2 (Or.inl rfl)
  have hp : ({a.val, b.val} : ZFSet.{u}) ∈ c.val :=
    hc.symm ▸ ZFSet.mem_pair.2 (Or.inr rfl)
  have hst : ({a.val, a.val} : ZFSet.{u}) ∈ t := by
    rw [ZFSet.pair_eq_singleton]
    exact ht.mem_trans hs (hXt c.property)
  let s : X := ⟨{a.val, a.val}, reflect_unordered (hXt := hXt) ht he a a hst⟩
  let p : X := ⟨{a.val, b.val}, reflect_unordered (hXt := hXt) ht he a b
    (ht.mem_trans hp (hXt c.property))⟩
  have hc' : c.val = ({s.val,p.val} : ZFSet.{u}) := by
    change c.val = ({{a.val,a.val},{a.val,b.val}} : ZFSet.{u})
    rw [ZFSet.pair_eq_singleton, hc]
    rfl
  rw [collapse_of_unordered c s p hc', collapse_of_unordered s a a rfl,
    collapse_of_unordered p a b rfl, ZFSet.pair_eq_singleton]
  rfl

theorem collapse_history_fixed {X t : ZFSet.{u}} {hXt : X ⊆ t}
    (ht : t.IsTransitive) (he : ElementaryIn hXt) (hX : RestrictedExtensional X)
    {α : Ordinal.{u}} (H a : X) (hH : H.val = rawHistory (Order.succ α))
    (ha : a.val = α.toZFSet) (hac : collapse a = α.toZFSet) :
    collapse H = H.val := by
  have row (b d c : X) (i j : Ordinal.{u}) (hi : i < Order.succ α)
      (hb : b.val = i.toZFSet) (hd : d.val = constructibleLevel i)
      (hc : c.val = ZFSet.pair b.val d.val) (hbc : collapse b = j.toZFSet) :
      collapse c = ZFSet.pair j.toZFSet (constructibleLevel j) := by
    rw [collapse_of_pair (hXt := hXt) ht he c b d hc,
      collapse_level_of_history (hXt := hXt) ht he hX H hH i hi b d j hb hd hbc,hbc]
  ext z
  rw [mem_collapse]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 (hH ▸ hc)
    obtain ⟨hb,hd⟩ := reflect_components (hXt := hXt) ht he c hi.symm
    let b : X := ⟨_,hb⟩
    let d : X := ⟨_,hd⟩
    have ho : b.val.IsOrdinal := ZFSet.isOrdinal_toZFSet i.val
    have hj : collapseOrdinal b ≤ i.val := by
      have h := collapseOrdinal_le b ho
      change collapseOrdinal b ≤ i.val.toZFSet.rank at h
      simpa using h
    rw [row b d c i.val (collapseOrdinal b) i.property rfl rfl hi.symm
      (collapseOrdinal_repr b ho).symm,hH,mem_rawHistory]
    exact ⟨hj.trans_lt i.property,rfl⟩
  · intro hz
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 (hH ▸ hz)
    have hpre : ∃ (b : X) (i : Ordinal.{u}), i < Order.succ α ∧ b.val = i.toZFSet ∧
        collapse b = j.val.toZFSet := by
      rcases (Order.lt_succ_iff.1 (show j.val < Order.succ α from j.property)).lt_or_eq with hj|hj
      · have hm : j.val.toZFSet ∈ collapse a :=
          hac.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hj
        obtain ⟨b,hb,hbc⟩ := (mem_collapse a _).1 hm
        obtain ⟨i,hi,hi'⟩ := Ordinal.mem_toZFSet_iff.1 (ha ▸ hb)
        exact ⟨b,i,hi.trans (Order.lt_succ α),hi'.symm,hbc⟩
      · exact ⟨a,α,Order.lt_succ _,ha,by rw [hac,hj]⟩
    obtain ⟨b,i,hi,hb,hbc⟩ := hpre
    let d : X := ⟨_,levelsInModel (hXt := hXt) ht he H hH b hb hi⟩
    have hr : ZFSet.pair b.val d.val ∈ H.val := by
      rw [hH,hb,mem_rawHistory]
      exact ⟨hi,rfl⟩
    let c : X := ⟨_,reflect_pair (hXt := hXt) ht he b d (ht.mem_trans hr (hXt H.property))⟩
    exact ⟨c,hr,row b d c i j.val hi hb rfl rfl hbc⟩

noncomputable def namedHull (t : ZFSet.{u}) (B : Set ZFSet.{u}) : ZFSet.{u} :=
  t.sep (fun x => ∃ h : x ∈ t, Named t B ⟨x,h⟩)

theorem namedHull_subset (t : ZFSet.{u}) (B : Set ZFSet.{u}) : namedHull t B ⊆ t :=
  fun _ h => (ZFSet.mem_sep.1 h).1

theorem mem_namedHull {t : ZFSet.{u}} {B : Set ZFSet.{u}} (x : t) :
    x.val ∈ namedHull t B ↔ Named t B x :=
  ⟨fun h => (ZFSet.mem_sep.1 h).2.choose_spec,
    fun hx => ZFSet.mem_sep.2 ⟨x.property, x.property, hx⟩⟩

theorem namedHull_elementary {t : ZFSet.{u}} {B : Set ZFSet.{u}} (h : Finds t B t) :
    ElementaryIn (namedHull_subset t B) := by
  apply elementary_of_finite_witness
  intro n p v y hy
  let e := includeMembership (namedHull_subset t B)
  let f : Fin (n+1) → Option (Fin n) := Fin.lastCases none some
  have hf (x : t) : (fun i => i.elim x (e ∘ v)) ∘ f = Fin.snoc (e ∘ v) x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [f]
  obtain ⟨z,hz,_,hφ⟩ := h (e ∘ v) (fun i => (mem_namedHull (e (v i))).1 (v i).property)
    (p.formula.relabel f) y y.property (by rwa [Language.Formula.realize_relabel, hf])
  rw [Language.Formula.realize_relabel, hf] at hφ
  exact ⟨⟨_,(mem_namedHull z).2 hz⟩,hφ⟩

theorem all_named_of_collapse {X t : ZFSet.{u}} {B : Set ZFSet.{u}} {hXt : X ⊆ t}
    (he : ElementaryIn hXt) (hX : RestrictedExtensional X)
    (hc : collapsedModel X = t)
    (hn : ∀ x : X, Named t B (intoAmbient hXt x))
    (hb : ∀ x : t, x.val ∈ B → ∃ b : X, b.val = x.val ∧ collapse b = x.val) :
    ∀ y : t, Named t B y := by
  subst t
  intro y
  obtain ⟨x,hx⟩ := (collapseEquiv hX).surjective y
  subst y
  suffices h : collapseEquiv hX x = intoAmbient hXt x by rw [h]; exact hn x
  obtain ⟨P,hP,p,hp,φ,hφ⟩ := hn x
  choose q hq hq' using fun i => hb (p i) (hp i)
  let v : Option P → X := fun i => i.elim x q
  have hv : (fun i => (⟨(v i).val,hXt (v i).property⟩ : collapsedModel X)) =
      fun i => i.elim (intoAmbient hXt x) p := by
    funext i
    cases i with
    | none => rfl
    | some i => exact Subtype.ext (hq i)
  have hw : (collapseEquiv hX).toElementaryEmbedding ∘ v = fun i => i.elim (collapseEquiv hX x) p := by
    funext i
    cases i with
    | none => rfl
    | some i => exact Subtype.ext (hq' i)
  have hr := (collapseEquiv hX).toElementaryEmbedding.map_formula φ v
  rw [hw] at hr
  exact (hφ _).1 (hr.2 ((he φ v).1 (by rw [hv]; exact (hφ _).2 rfl)))

theorem Named.subset {t : ZFSet.{u}} {B : Set ZFSet.{u}} (ht : t.IsTransitive)
    (d y : t) (hN : Named t B d) (hy : y.val ∈ definableSubsets d.val)
    (h : ∀ x : t, x.val ∈ d.val → Named t B x) : Named t B y := by
  obtain ⟨n,ψ,a,hyb,hyψ⟩ := exists_defining_formula hy
  let b : Fin n → t := fun i => ⟨(a i).val, ht.mem_trans (a i).property d.property⟩
  have hbd (i : Fin n) : (b i).val ∈ d.val := (a i).property
  have hb (i : Fin n) := h (b i) (hbd i)
  have hdef := (defSubset_ambient ht ψ d y b hbd).2 ⟨hyb,hyψ⟩
  let w : Option (Fin n) → t := fun i => i.elim d b
  let k : Fin n ⊕ Fin 2 → Option (Option (Fin n)) :=
    Sum.elim (some ∘ some) (tuple2 (some none) none)
  apply Named.close w (by rintro (_|i); exact hN; exact hb i) ((definesSubsetF ψ).relabel k)
  intro z
  have hk : (fun i => i.elim z w) ∘ k = Sum.elim b (tuple2 d z) := by
    funext i
    rcases i with i|i
    · rfl
    · fin_cases i <;> rfl
  rw [Language.Formula.realize_relabel, hk]
  refine ⟨fun hz => ?_, by rintro rfl; exact hdef⟩
  obtain ⟨hzb,hzψ⟩ := (defSubset_ambient ht ψ d z b hbd).1 hz
  exact Subtype.ext (ext_in hzb hyb fun a => (hzψ a).trans (hyψ a).symm)

theorem Named.of_level {t : ZFSet.{u}} {B : Set ZFSet.{u}} (ht : t.IsTransitive)
    {τ : Ordinal.{u}} (H : t) (hH : H.val = rawHistory τ) (hN : Named t B H)
    (hmem : ∀ β < τ, β.toZFSet ∈ t ∧ constructibleLevel β ∈ t)
    (hord : ∀ β < τ, β.toZFSet ∈ B) :
    ∀ α < τ, ∀ x : t, x.val ∈ constructibleLevel α → Named t B x := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _ x hx
    exact (ZFSet.notMem_empty _ (level_zero ▸ hx)).elim
  | add_one α ih =>
    rw [← Order.succ_eq_add_one,level_succ]
    intro hα x hx
    have h := (Order.lt_succ α).trans hα
    let a : t := ⟨_,(hmem α h).1⟩
    let d : t := ⟨_,(hmem α h).2⟩
    have hd := Named.level ht H a d hH rfl rfl h hN (Named.base a (hord _ h))
    exact Named.subset ht d x hd hx (ih h)
  | limit α hα ih =>
    intro h x hx
    obtain ⟨i,hi,hxi⟩ := local_member hα hx
    exact ih i hi (hi.trans h) x hxi

def ambientStage (α : Ordinal.{u}) := historyBound (Order.succ α)

theorem ambientStage_lt {α lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam) (h : α < lam) :
    ambientStage α < lam := historyBound_lt hlam (hlam.succ_lt h)

theorem lt_ambientStage (α : Ordinal.{u}) : α < ambientStage α :=
  (Order.lt_succ _).trans ((Order.lt_succ _).trans ((Order.lt_succ _).trans (Order.lt_succ _)))

theorem ambientStage_contains {α i : Ordinal.{u}} (h : i < ambientStage α) :
    i.toZFSet ∈ constructibleLevel (ambientStage α) ∧
    constructibleLevel i ∈ constructibleLevel (ambientStage α) :=
  ⟨ordinal_mem_level.2 h,level_mono (Order.succ_le_of_lt h) (level_self_mem i)⟩

theorem ambientStage_mem (α : Ordinal.{u}) (i : Ordinal.{u}) (h : i < Order.succ α) :
    i.toZFSet ∈ constructibleLevel (ambientStage α) ∧
    constructibleLevel i ∈ constructibleLevel (ambientStage α) :=
  ambientStage_contains ((Order.lt_succ_iff.1 h).trans_lt (lt_ambientStage α))

noncomputable def stageConstants (α : Ordinal.{u}) (f : ZFSet.{u}) : Set ZFSet.{u} :=
  {α.toZFSet,rawHistory (Order.succ α),constructibleLevel α,constructibleLevel (Order.succ α),
   constructibleLevel (Order.succ (Order.succ α)),constructibleLevel (historyBound α),f}

theorem stageConstants_finite (α : Ordinal.{u}) (f : ZFSet.{u}) :
    (stageConstants α f).Finite := by simp [stageConstants]

theorem ambient_finds {α : Ordinal.{u}} {f : ZFSet.{u}} {B : Set ZFSet.{u}}
    (hH : rawHistory (Order.succ α) ∈ constructibleLevel (ambientStage α))
    (hB : stageConstants α f ⊆ B) :
    Finds (constructibleLevel (ambientStage α)) B (constructibleLevel (ambientStage α)) := by
  let t := constructibleLevel (ambientStage α)
  have ht := level_transitive (ambientStage α)
  let H : t := ⟨_,hH⟩
  let a : t := ⟨_,(ambientStage_contains (lt_ambientStage α)).1⟩
  have h₁ : Order.succ α < ambientStage α := (Order.lt_succ _).trans
    ((Order.lt_succ _).trans (Order.lt_succ _))
  have h₂ : Order.succ (Order.succ α) < ambientStage α :=
    (Order.lt_succ _).trans (Order.lt_succ _)
  have h₃ : historyBound α < ambientStage α := Order.lt_succ _
  let d : t := ⟨_,(ambientStage_contains (lt_ambientStage α)).2⟩
  let e : t := ⟨_,(ambientStage_contains h₁).2⟩
  let g : t := ⟨_,(ambientStage_contains h₂).2⟩
  let r : t := ⟨_,(ambientStage_contains h₃).2⟩
  have hS : Named t B H := Named.base _ (hB (by simp [H,stageConstants]))
  have ha : Named t B a := Named.base _ (hB (by simp [a,stageConstants]))
  have hd : Finds t B d.val := by
    intro P _ v
    exact Finds.of_history ht H rfl hS (ambientStage_mem α) α (Order.lt_succ _) a rfl ha v
  have he : Finds t B e.val := by
    have hN : Named t B d := Named.base _ (hB (by simp [d,stageConstants]))
    intro P _ v
    rw [show e.val = definableSubsets d.val from level_succ _]
    exact Finds.succ ht d hN (fun {Q} _ => hd (P := Q)) v
  have hg : Finds t B g.val := by
    have hN : Named t B e := Named.base _ (hB (by simp [e,stageConstants]))
    intro P _ v
    rw [show g.val = definableSubsets e.val from level_succ _]
    exact Finds.succ ht e hN (fun {Q} _ => he (P := Q)) v
  have hr : Finds t B r.val := by
    have hN : Named t B g := Named.base _ (hB (by simp [g,stageConstants]))
    intro P _ v
    rw [show r.val = definableSubsets g.val from level_succ _]
    exact Finds.succ ht g hN (fun {Q} _ => hg (P := Q)) v
  have ht' : Finds t B t := by
    have hN : Named t B r := Named.base _ (hB (by simp [r,stageConstants]))
    apply (congrArg (Finds t B) (show t = definableSubsets r.val from level_succ _)).mpr
    intro P _ v
    exact Finds.succ ht r hN (fun {Q} _ => hr (P := Q)) v
  intro P _ v
  exact ht' v

noncomputable def stageSeeds (α ν : Ordinal.{u}) (f : ZFSet.{u}) : Set ZFSet.{u} :=
  {x | x ∈ ν.toZFSet ∨ x ∈ stageConstants α f}

theorem ordinal_subset_mono {i j : Ordinal.{u}} (h : i ≤ j) : i.toZFSet ⊆ j.toZFSet := by
  intro x hx
  obtain ⟨γ,hγ,rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
  exact Ordinal.toZFSet_mem_toZFSet_iff.2 (hγ.trans_le h)

/-
At the first stage containing f, the collapse of the hull fixes f.
A decrease of the stage ordinal would contradict minimality.
This forces the hull to contain the whole ambient level.
-/

set_option maxHeartbeats 2000000 in
theorem first_stage_named {α ν κ δ : Ordinal.{u}} {f : ZFSet.{u}}
    (hH : rawHistory (Order.succ α) ∈ constructibleLevel (ambientStage α))
    (hκ : κ ≤ ν) (hδ : δ ≤ ν) (hν : ν ≤ α)
    (hf : ZFSet.IsFunc κ.toZFSet δ.toZFSet f)
    (hfa : f ∈ constructibleLevel α) (hfirst : ∀ i, f ∈ constructibleLevel i → α ≤ i) :
    ∀ x : constructibleLevel (ambientStage α), Named _ (stageSeeds α ν f) x := by
  let t := constructibleLevel (ambientStage α)
  let B := stageSeeds α ν f
  let X := namedHull t B
  have ht : t.IsTransitive := level_transitive _
  have hXt : X ⊆ t := namedHull_subset _ _
  have hB : stageConstants α f ⊆ B := fun _ hx => Or.inr hx
  have he : ElementaryIn hXt := namedHull_elementary (B := B) (t := t)
    (fun {Q} _ => ambient_finds hH hB (P := Q))
  have hX := extensional_of_elementary ht (hst := hXt) he
  have base (x : ZFSet.{u}) (hx : x ∈ t) (h : x ∈ B) : x ∈ X :=
    (mem_namedHull (t := t) ⟨x,hx⟩).2 (Named.base _ h)
  have hνX : ν.toZFSet ⊆ X := by
    intro x hx
    exact base x (ht.mem_trans hx (ordinal_mem_level.2 (hν.trans_lt (lt_ambientStage α)))) (Or.inl hx)
  have hκX : κ.toZFSet ⊆ X := fun _ hx => hνX (ordinal_subset_mono hκ hx)
  have hδX : δ.toZFSet ⊆ X := fun _ hx => hνX (ordinal_subset_mono hδ hx)
  have h₁ : Order.succ α < ambientStage α := (Order.lt_succ _).trans
    ((Order.lt_succ _).trans (Order.lt_succ _))
  have h₂ : Order.succ (Order.succ α) < ambientStage α :=
    (Order.lt_succ _).trans (Order.lt_succ _)
  have h₃ : historyBound α < ambientStage α := Order.lt_succ _
  let H : X := ⟨_,base _ hH (hB (by simp [stageConstants]))⟩
  let a : X := ⟨_,base _ (ambientStage_contains (lt_ambientStage α)).1 (hB (by simp [stageConstants]))⟩
  let d : X := ⟨_,base _ (ambientStage_contains (lt_ambientStage α)).2 (hB (by simp [stageConstants]))⟩
  let e : X := ⟨_,base _ (ambientStage_contains h₁).2 (hB (by simp [stageConstants]))⟩
  let g : X := ⟨_,base _ (ambientStage_contains h₂).2 (hB (by simp [stageConstants]))⟩
  let r : X := ⟨_,base _ (ambientStage_contains h₃).2 (hB (by simp [stageConstants]))⟩
  let F : X := ⟨f,base _ (level_mono (lt_ambientStage α).le hfa) (hB (by simp [stageConstants]))⟩
  have hao : a.val.IsOrdinal := ZFSet.isOrdinal_toZFSet α
  have ha : collapse a = α.toZFSet := by
    have hc := (collapseOrdinal_repr a hao).symm
    have hm := ordinalGraph_mem_collapsed_level (hXt := hXt) ht he H rfl
      (Order.lt_succ α) a d F rfl rfl hc hfa hf hκX hδX
    have hle : collapseOrdinal a ≤ α := by
      have h := collapseOrdinal_le a hao
      change collapseOrdinal a ≤ α.toZFSet.rank at h
      simpa using h
    exact hc.trans (congrArg Ordinal.toZFSet (le_antisymm hle (hfirst _ hm)))
  have hcH := collapse_history_fixed (hXt := hXt) ht he hX H a rfl rfl ha
  have hd := collapse_level_of_history (hXt := hXt) ht he hX H rfl α (Order.lt_succ _)
    a d α rfl rfl ha
  have hf' := collapse_ordinalGraph_fixed (hXt := hXt) ht he F hf hκX hδX
  have he' : collapse e = e.val := by
    have hdef : e.val = definableSubsets d.val := level_succ _
    rw [collapse_Def (hXt := hXt) ht he hX d e hdef,hd,hdef]
  have hg : collapse g = g.val := by
    have hdef : g.val = definableSubsets e.val := level_succ _
    rw [collapse_Def (hXt := hXt) ht he hX e g hdef,he',hdef]
  have hr : collapse r = r.val := by
    have hdef : r.val = definableSubsets g.val := level_succ _
    rw [collapse_Def (hXt := hXt) ht he hX g r hdef,hg,hdef]
  have hc : collapsedModel X = t := by
    have hdef : t = definableSubsets r.val := level_succ _
    exact (collapse_top (hXt := hXt) ht he hX r hdef).trans
      ((congrArg definableSubsets hr).trans hdef.symm)
  refine all_named_of_collapse (hXt := hXt) (B := B) he hX hc
    (fun x => (mem_namedHull (intoAmbient hXt x)).1 x.property) ?_
  intro y hy
  rcases (show y.val ∈ ν.toZFSet ∨ y.val ∈ stageConstants α f from hy) with hy|hy
  · let x : X := ⟨_,hνX hy⟩
    exact ⟨x,rfl,collapse_eq_of_transitive (ZFSet.isOrdinal_toZFSet ν).isTransitive hνX x hy⟩
  simp only [stageConstants,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with hy|hy|hy|hy|hy|hy|hy
  · exact ⟨a,hy.symm,ha.trans hy.symm⟩
  · exact ⟨H,hy.symm,hcH.trans hy.symm⟩
  · exact ⟨d,hy.symm,hd.trans hy.symm⟩
  · exact ⟨e,hy.symm,he'.trans hy.symm⟩
  · exact ⟨g,hy.symm,hg.trans hy.symm⟩
  · exact ⟨r,hy.symm,hr.trans hy.symm⟩
  · exact ⟨F,hy.symm,hf'.trans hy.symm⟩

def IndexedBy (lam ρ : Ordinal.{u}) (A : ZFSet.{u}) : Prop :=
  ∃ f ∈ constructibleLevel lam, ZFSet.IsFunc ρ.toZFSet A f ∧
    ∀ y ∈ A, ∃ x ∈ ρ.toZFSet, ZFSet.pair x y ∈ f

def NameIndexing (lam : Ordinal.{u}) : Prop :=
  ∀ (ρ ν τ : Ordinal.{u}), Ordinal.omega0 ≤ ρ → ρ < lam → IsCardinalAt lam ρ →
    ν < lam → τ < lam → OrdinalOntoAt lam ρ ν →
    ∀ C : Set ZFSet.{u}, C.Finite → ∀ A ∈ constructibleLevel lam, (∃ x, x ∈ A) →
    (∀ x ∈ A, ∃ hx : x ∈ constructibleLevel τ,
      Named _ {y | y ∈ ν.toZFSet ∨ y ∈ C} ⟨x,hx⟩) → IndexedBy lam ρ A

theorem index_level {lam ρ α : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hi : NameIndexing lam)
    (hH : rawHistory (Order.succ α) ∈ constructibleLevel (ambientStage α))
    (hρ : Ordinal.omega0 ≤ ρ) (hr : ρ < lam) (hc : IsCardinalAt lam ρ)
    (ha : α < lam) (ha0 : 0 < α) (hs : OrdinalOntoAt lam ρ α) :
    IndexedBy lam ρ (constructibleLevel α) := by
  let H := rawHistory (Order.succ α)
  let t := constructibleLevel (ambientStage α)
  let C : Set ZFSet.{u} := {α.toZFSet,H}
  let B : Set ZFSet.{u} := {y | y ∈ α.toZFSet ∨ y ∈ C}
  refine hi ρ α _ hρ hr hc ha (ambientStage_lt hlam ha) hs C (by simp [C]) _
    (level_mono (Order.succ_le_of_lt ha) (level_self_mem α))
    ⟨∅,empty_mem_level_of_pos ha0⟩ ?_
  intro x hx
  have hxt : x ∈ t := level_mono (lt_ambientStage α).le hx
  have hN : Named t B ⟨H,hH⟩ := Named.base _ (Or.inr (by simp [C]))
  have hord (β : Ordinal.{u}) (hβ : β < Order.succ α) : β.toZFSet ∈ B := by
    rcases (Order.lt_succ_iff.1 hβ).lt_or_eq with h|h
    · exact Or.inl (Ordinal.toZFSet_mem_toZFSet_iff.2 h)
    · exact Or.inr (by simp [C,h])
  exact ⟨hxt,Named.of_level (level_transitive _) ⟨H,hH⟩ rfl hN (ambientStage_mem α)
    hord α (Order.lt_succ _) ⟨x,hxt⟩ hx⟩

theorem ordinal_wellOrder {lam α : Ordinal.{u}} (hlam : Order.IsSuccLimit lam) (ha : α < lam) :
    ∃ R ∈ constructibleLevel lam, WellOrderGraph α.toZFSet R := by
  let p : Empty → constructibleLevel α := Empty.elim
  let φ : membershipLanguage.Formula (Empty ⊕ Fin 2) := memF (.inr 0) (.inr 1)
  have hsub : α.toZFSet ⊆ constructibleLevel α := by
    intro x hx
    obtain ⟨β,hβ,rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    exact ordinal_mem_level.2 hβ
  refine ⟨relationGraph p φ,level_mono (historyBound_lt hlam ha).le (relationGraph_mem p φ),?_,?_⟩
  · apply Subrelation.wf _ (restrictedMem_wf α.toZFSet)
    intro x y h
    exact (pair_mem_relationGraph p φ ⟨_,hsub x.property⟩ ⟨_,hsub y.property⟩).1 h
  · intro x y
    rw [pair_mem_relationGraph p φ ⟨_,hsub x.property⟩ ⟨_,hsub y.property⟩,
        pair_mem_relationGraph p φ ⟨_,hsub y.property⟩ ⟨_,hsub x.property⟩]
    change x = y ∨ x.val ∈ y.val ∨ y.val ∈ x.val
    obtain ⟨i,_,hi⟩ := Ordinal.mem_toZFSet_iff.1 x.property
    obtain ⟨j,_,hj⟩ := Ordinal.mem_toZFSet_iff.1 y.property
    rw [Subtype.ext_iff,← hi,← hj,Ordinal.toZFSet_mem_toZFSet_iff,Ordinal.toZFSet_mem_toZFSet_iff]
    rcases lt_trichotomy i j with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (Or.inr h)

theorem first_graph_below {lam κ μ δ : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hi : NameIndexing lam)
    (hH : ∀ α : Ordinal.{u}, rawHistory (Order.succ α) ∈ constructibleLevel (ambientStage α))
    (hlt : μ < lam) (hc : IsCardinalAt lam μ) (hκ : κ < μ) (hκc : IsCardinalAt lam κ)
    (hw : Ordinal.omega0 ≤ κ) (hp : ∀ ξ < μ, 0 < ξ → OrdinalOntoAt lam κ ξ)
    (hδ : δ < μ) {f : ZFSet.{u}} (hf : ZFSet.IsFunc κ.toZFSet δ.toZFSet f)
    (hfl : f ∈ constructibleLevel lam) : f ∈ constructibleLevel μ := by
  obtain ⟨i,hil,hfi⟩ := local_member hlam hfl
  obtain ⟨α,hfa,hmin⟩ := Ordinal.lt_wf.has_min {a | f ∈ constructibleLevel a} ⟨i,hfi⟩
  have hm (j : Ordinal.{u}) (hj : f ∈ constructibleLevel j) : α ≤ j :=
    le_of_not_gt (hmin j hj)
  have hal := (hm i hfi).trans_lt hil
  rcases lt_or_ge α μ with h|h
  · exact level_mono h.le hfa
  let ν := max κ δ
  have hν : ν < μ := max_lt hκ hδ
  have hν0 : 0 < ν := (Ordinal.omega0_pos.trans_le hw).trans_le (le_max_left _ _)
  have hall := first_stage_named (hH α) (le_max_left κ δ) (le_max_right κ δ)
    (hν.le.trans h) hf hfa hm
  exfalso
  apply hc κ hκ
  refine hi κ ν _ hw (hκ.trans hlt) hκc (hν.trans hlt) (ambientStage_lt hlam hal)
    (hp ν hν hν0) (stageConstants α f) (stageConstants_finite _ _) μ.toZFSet
    (ordinal_mem_level.2 hlt) ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.2 (hν0.trans hν)⟩ ?_
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
  have hj' := ordinal_mem_level.2 ((hj.trans_le h).trans (lt_ambientStage α))
  exact ⟨hj',hall ⟨_,hj'⟩⟩

private def HasOrderedSurjectionPool (lam κ μ : Ordinal.{u}) : Prop :=
  ∃ U ∈ constructibleLevel lam, ∃ W ∈ constructibleLevel lam,
    WellFounded (fun a b : U => ZFSet.pair a.val b.val ∈ W) ∧
    (∀ a b : U, a = b ∨ ZFSet.pair a.val b.val ∈ W ∨ ZFSet.pair b.val a.val ∈ W) ∧
    ∀ δ < μ, 0 < δ → ∃ f ∈ U,
      ZFSet.IsFunc κ.toZFSet δ.toZFSet f ∧
        ∀ y ∈ δ.toZFSet, ∃ x ∈ κ.toZFSet, ZFSet.pair x y ∈ f

theorem witness_data_of_indexing (lam κ μ : Ordinal.{u})
    (hi : NameIndexing lam)
    (hH : ∀ α : Ordinal.{u}, rawHistory (Order.succ α) ∈ constructibleLevel (ambientStage α))
    (hlam : Order.IsSuccLimit lam) (hlt : μ < lam)
    (hω : Ordinal.omega0 < μ)
    (hcard : IsCardinalAt lam μ) (hκ : κ < μ) (hκcard : IsCardinalAt lam κ)
    (hpointwise : ∀ δ < μ, 0 < δ → OrdinalOntoAt lam κ δ) :
    HasSmallLevelSurjections lam μ ∧ HasOrderedSurjectionPool lam κ μ := by
  have hw : Ordinal.omega0 ≤ κ := by
    by_contra! h
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
    have ht := Ordinal.natCast_lt_omega0.{u} (n+1)
    exact finite_cardinal lam (n+1) n (by exact_mod_cast Nat.lt_succ_self n)
      (hpointwise _ (ht.trans hω) (by positivity))
  have h0 := Ordinal.omega0_pos.trans hω
  have hU : constructibleLevel μ ∈ constructibleLevel lam :=
    level_mono (Order.succ_le_of_lt hlt) (level_self_mem μ)
  constructor
  · intro α hα
    rcases (zero_le : 0 ≤ α).eq_or_lt with h|h
    · subst α
      refine ⟨0,h0,∅,empty_mem_level_of_pos (h0.trans hlt),?_⟩
      rw [level_zero,Ordinal.toZFSet_zero]
      exact ⟨⟨fun _ hx => (ZFSet.notMem_empty _ hx).elim,
        fun _ hx => (ZFSet.notMem_empty _ hx).elim⟩,fun _ hx => (ZFSet.notMem_empty _ hx).elim⟩
    exact ⟨κ,hκ,index_level hlam hi (hH α) hw (hκ.trans hlt) hκcard (hα.trans hlt)
      h (hpointwise α hα h)⟩
  · obtain ⟨g,hg,hg',hs⟩ := index_level hlam hi (hH μ) hω.le hlt hcard hlt h0
      (ordinal_truncation hlam hlt le_rfl h0)
    obtain ⟨R,hR,hRo⟩ := ordinal_wellOrder hlam hlt
    obtain ⟨W,hW,hWo,_⟩ := wellOrderGraph_of_constructible_surjection hlam
      (ordinal_mem_level.2 hlt) hR hg hU hRo hg' hs
    refine ⟨_,hU,W,hW,hWo.1,hWo.2,?_⟩
    intro δ hδ hδ0
    obtain ⟨f,hf,hf',hfs⟩ := hpointwise δ hδ hδ0
    exact ⟨f,first_graph_below hlam hi hH hlt hcard hκ hκcard hw hpointwise hδ hf' hf,hf',hfs⟩

theorem num_unique : Function.Injective numeral.{u} := by
  intro m n h
  exact Nat.cast_injective (Ordinal.toZFSet_injective h)

def PairCodes (ρ : Ordinal.{u}) (P : ZFSet.{u}) : Prop :=
  ∀ a ∈ ρ.toZFSet, ∀ b ∈ ρ.toZFSet, ∃ i ∈ ρ.toZFSet,
    ∀ x y, ZFSet.pair i (ZFSet.pair x y) ∈ P ↔ x = a ∧ y = b

def CodeStep (P G E C i y : ZFSet.{u}) : Prop :=
  (ZFSet.pair i (ZFSet.pair (numeral 0) y) ∈ P) ∨
  (∃ b, ZFSet.pair i (ZFSet.pair (numeral 1) b) ∈ P ∧ ZFSet.pair b y ∈ G) ∨
  (∃ b, ZFSet.pair i (ZFSet.pair (numeral 2) b) ∈ P ∧ ZFSet.pair b y ∈ E) ∨
  (∃ b j k x z, ZFSet.pair i (ZFSet.pair (numeral 3) b) ∈ P ∧
    ZFSet.pair b (ZFSet.pair j k) ∈ P ∧ ZFSet.pair j x ∈ C ∧ ZFSet.pair k z ∈ C ∧
    y = insert x z)

def ValidCodes (P G E C : ZFSet.{u}) : Prop :=
  ∀ i y, ZFSet.pair i y ∈ C → CodeStep P G E C i y

theorem CodeStep.mono {P G E C D i y : ZFSet.{u}} (h : CodeStep P G E C i y) (hs : C ⊆ D) :
    CodeStep P G E D i y := by
  rcases h with h|h|h|⟨b,j,k,x,z,hb,hjk,hx,hz,hy⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  exact Or.inr (Or.inr (Or.inr ⟨b,j,k,x,z,hb,hjk,hs hx,hs hz,hy⟩))

def Encoded (σ ρ : Ordinal.{u}) (P G E y : ZFSet.{u}) : Prop :=
  ∃ i ∈ ρ.toZFSet,
    (∃ (I : Type) (_ : Finite I) (a : I → constructibleLevel σ),
      ValidCodes P G E (ZFSet.range (fun j => (a j).val)) ∧
      ZFSet.pair i y ∈ ZFSet.range (fun j => (a j).val)) ∧
    ∀ C, ValidCodes P G E C → ∀ z, ZFSet.pair i z ∈ C → z = y

theorem valid_insert_code {P G E C i y : ZFSet.{u}} (hc : ValidCodes P G E C)
    (h : CodeStep P G E C i y) : ValidCodes P G E (insert (ZFSet.pair i y) C) := by
  have hs : C ⊆ insert (ZFSet.pair i y) C := fun _ hx => ZFSet.mem_insert_iff.2 (Or.inr hx)
  intro j z hj
  rcases ZFSet.mem_insert_iff.1 hj with hj|hj
  · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 hj
    exact h.mono hs
  · exact (hc _ _ hj).mono hs

theorem Encoded.single {σ ρ : Ordinal.{u}} {P G E i y : ZFSet.{u}}
    (hi : i ∈ ρ.toZFSet) (hiy : ZFSet.pair i y ∈ constructibleLevel σ)
    (hs : CodeStep P G E ∅ i y) (hu : ∀ C z, CodeStep P G E C i z → z = y) :
    Encoded σ ρ P G E y := by
  let a : Unit → constructibleLevel σ := fun _ => ⟨_,hiy⟩
  refine ⟨i,hi,⟨Unit,inferInstance,a,?_,ZFSet.mem_range.2 ⟨(),rfl⟩⟩,
    fun C hC z hz => hu C z (hC _ _ hz)⟩
  intro j z hj
  obtain ⟨_,he⟩ := ZFSet.mem_range.1 hj
  have h : ZFSet.pair i y = ZFSet.pair j z := he
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 h
  exact hs.mono (fun _ hx => (ZFSet.notMem_empty _ hx).elim)

theorem Encoded.addEntry {σ ρ : Ordinal.{u}} {P G E x z : ZFSet.{u}}
    (hP : PairCodes ρ P) (ht : numeral 3 ∈ ρ.toZFSet)
    (hx : Encoded σ ρ P G E x) (hz : Encoded σ ρ P G E z)
    (hm : ∀ i ∈ ρ.toZFSet, ZFSet.pair i (insert x z) ∈ constructibleLevel σ) :
    Encoded σ ρ P G E (insert x z) := by
  obtain ⟨j,hj,⟨I,hI,a,ha,hax⟩,ux⟩ := hx
  obtain ⟨k,hk,⟨J,hJ,b,hb,hbz⟩,uz⟩ := hz
  obtain ⟨l,hl,hlp⟩ := hP j hj k hk
  obtain ⟨i,hi,hip⟩ := hP _ ht l hl
  refine ⟨i,hi,?_,?_⟩
  · let C := ZFSet.range (fun r => (a r).val)
    let D := ZFSet.range (fun r => (b r).val)
    let U := C ∪ D
    have ca : C ⊆ U := fun _ h => ZFSet.mem_union.2 (Or.inl h)
    have cb : D ⊆ U := fun _ h => ZFSet.mem_union.2 (Or.inr h)
    have hv : ValidCodes P G E U := by
      intro u v h
      rcases ZFSet.mem_union.1 h with h|h
      · exact (ha _ _ h).mono ca
      · exact (hb _ _ h).mono cb
    have hstep : CodeStep P G E U i (insert x z) :=
      Or.inr (Or.inr (Or.inr ⟨l,j,k,x,z,(hip _ _).2 ⟨rfl,rfl⟩,(hlp _ _).2 ⟨rfl,rfl⟩,
        ca hax,cb hbz,rfl⟩))
    let r : Option (I ⊕ J) → constructibleLevel σ := fun v => v.elim ⟨_,hm i hi⟩ (Sum.elim a b)
    have hr : ZFSet.range (fun v => (r v).val) = insert (ZFSet.pair i (insert x z)) U := by
      ext u
      rw [ZFSet.mem_range,ZFSet.mem_insert_iff,ZFSet.mem_union]
      constructor
      · rintro ⟨_|(v|v),rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (ZFSet.mem_range.2 ⟨v,rfl⟩))
        · exact Or.inr (Or.inr (ZFSet.mem_range.2 ⟨v,rfl⟩))
      · rintro (rfl|h|h)
        · exact ⟨none,rfl⟩
        · obtain ⟨v,rfl⟩ := ZFSet.mem_range.1 h
          exact ⟨some (.inl v),rfl⟩
        · obtain ⟨v,rfl⟩ := ZFSet.mem_range.1 h
          exact ⟨some (.inr v),rfl⟩
    refine ⟨_,inferInstance,r,hr.symm ▸ valid_insert_code hv hstep,ZFSet.mem_range.2 ⟨none,rfl⟩⟩
  · intro C hc y hy
    rcases hc _ _ hy with h|⟨_,h,_⟩|⟨_,h,_⟩|⟨m,j',k',x',z',h,h',hx,hz,hy'⟩
    · have := num_unique ((hip _ _).1 h).1
      contradiction
    · have := num_unique ((hip _ _).1 h).1
      contradiction
    · have := num_unique ((hip _ _).1 h).1
      contradiction
    · obtain ⟨_,rfl⟩ := (hip _ _).1 h
      obtain ⟨rfl,rfl⟩ := (hlp _ _).1 h'
      rw [hy',ux C hc _ hx,uz C hc _ hz]

private def insertSetF {A : Type} (c a b : A) : membershipLanguage.Formula A :=
  allF ((memF none (some c)).iff (eqF none (some a) ⊔ memF none (some b)))

private theorem realize_insertSetF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (c a b : A) :
    (insertSetF c a b).Realize v ↔ (v c).val = insert (v a).val (v b).val := by
  simp only [insertSetF, realize_allF, Language.Formula.realize_iff, Language.Formula.realize_sup,
    realize_memF, realize_eqF, Option.elim, Subtype.ext_iff, ← ZFSet.mem_insert_iff]
  exact ⟨fun h => ext_in (hs _ (v c).property) (fun z hz => by
    rcases ZFSet.mem_insert_iff.1 hz with rfl | hz
    · exact (v a).property
    · exact hs.mem_trans hz (v b).property) h, fun h x => by rw [h]⟩

def readsPairF {A : Type} (P i a b : A) : membershipLanguage.Formula A :=
  exF (evalAtF (some P) (some i) none ⊓ pairF none (some a) (some b))

theorem realize_readsPairF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (P i a b : A) :
    (readsPairF P i a b).Realize v ↔
      ZFSet.pair (v i).val (ZFSet.pair (v a).val (v b).val) ∈ (v P).val := by
  simp only [readsPairF,realize_exF,Language.Formula.realize_inf,realize_evalAtF hs,
    realize_pairF hs,Option.elim]
  exact ⟨fun ⟨x,h,hx⟩ => hx ▸ h,fun h =>
    ⟨⟨_,(pair_components_in hs (hs.mem_trans h (v P).property)).2⟩,h,rfl⟩⟩

def stepF {A : Type} (P G E o a b c C i y : A) : membershipLanguage.Formula A :=
  readsPairF P i o y ⊔ (exF (readsPairF (some P) (some i) (some a) none ⊓
    evalAtF (some G) none (some y)) ⊔ (exF (readsPairF (some P) (some i) (some b) none ⊓
    evalAtF (some E) none (some y)) ⊔
    exF (exF (exF (exF (exF (readsPairF (some (some (some (some (some P))))) (some (some (some (some (some i))))) (some (some (some (some (some c))))) (some (some (some (some none)))) ⊓
      (readsPairF (some (some (some (some (some P))))) (some (some (some (some none)))) (some (some (some none))) (some (some none)) ⊓
      (evalAtF (some (some (some (some (some C))))) (some (some (some none))) (some none) ⊓
      (evalAtF (some (some (some (some (some C))))) (some (some none)) none ⊓
      insertSetF (some (some (some (some (some y))))) (some none) none))))))))))

theorem realize_stepF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (P G E o a b c C i y : A) (ho : (v o).val = numeral 0)
    (ha : (v a).val = numeral 1) (hb : (v b).val = numeral 2) (hc : (v c).val = numeral 3) :
    (stepF P G E o a b c C i y).Realize v ↔
      CodeStep (v P).val (v G).val (v E).val (v C).val (v i).val (v y).val := by
  simp only [stepF,CodeStep,Language.Formula.realize_sup,Language.Formula.realize_inf,
    realize_exF,realize_readsPairF hs,realize_insertSetF hs,realize_evalAtF hs,Option.elim,
    ho,ha,hb,hc]
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_))
  · exact ⟨fun ⟨x,h,g⟩ => ⟨x.val,h,g⟩,fun ⟨x,h,g⟩ =>
      ⟨⟨x,(pair_components_in hs (hs.mem_trans g (v G).property)).1⟩,h,g⟩⟩
  · exact ⟨fun ⟨x,h,g⟩ => ⟨x.val,h,g⟩,fun ⟨x,h,g⟩ =>
      ⟨⟨x,(pair_components_in hs (hs.mem_trans g (v E).property)).1⟩,h,g⟩⟩
  · constructor
    · rintro ⟨w,j,k,x,z,h⟩
      exact ⟨w.val,j.val,k.val,x.val,z.val,h⟩
    · rintro ⟨w,j,k,x,z,h,h',hx,hz,hy⟩
      have hw := (pair_components_in hs (hs.mem_trans h' (v P).property)).1
      obtain ⟨hj,hx'⟩ := pair_components_in hs (hs.mem_trans hx (v C).property)
      obtain ⟨hk,hz'⟩ := pair_components_in hs (hs.mem_trans hz (v C).property)
      exact ⟨⟨_,hw⟩,⟨_,hj⟩,⟨_,hk⟩,⟨_,hx'⟩,⟨_,hz'⟩,h,h',hx,hz,hy⟩

def certifiedF {A : Type} (P G E o a b c i y : A) : membershipLanguage.Formula A :=
  exF (evalAtF none (some i) (some y) ⊓ allF (allF
    ((evalAtF (some (some none)) (some none) none).imp
     (stepF (some (some (some P))) (some (some (some G))) (some (some (some E))) (some (some (some o))) (some (some (some a))) (some (some (some b))) (some (some (some c)))
       (some (some none)) (some none) none))))

theorem realize_certifiedF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (P G E o a b c i y : A) (ho : (v o).val = numeral 0)
    (ha : (v a).val = numeral 1) (hb : (v b).val = numeral 2) (hc : (v c).val = numeral 3) :
    (certifiedF P G E o a b c i y).Realize v ↔
      ∃ C ∈ s, ZFSet.pair (v i).val (v y).val ∈ C ∧
        ValidCodes (v P).val (v G).val (v E).val C := by
  simp only [certifiedF,Language.Formula.realize_inf,realize_exF,realize_allF,
    Language.Formula.realize_imp,realize_evalAtF hs,Option.elim]
  have h (C j z : s) := realize_stepF hs
    (fun l : Option (Option (Option A)) => l.elim z (fun m => m.elim j (fun n => n.elim C v)))
    (some (some (some P))) (some (some (some G))) (some (some (some E))) (some (some (some o))) (some (some (some a))) (some (some (some b))) (some (some (some c)))
    (some (some none)) (some none) none ho ha hb hc
  constructor
  · rintro ⟨C,hC,hv⟩
    refine ⟨C.val,C.property,hC,?_⟩
    intro j z hj
    obtain ⟨hj',hz'⟩ := pair_components_in hs (hs.mem_trans hj C.property)
    exact (h C ⟨j,hj'⟩ ⟨z,hz'⟩).1 (hv _ _ hj)
  · rintro ⟨C,hC,hp,hv⟩
    exact ⟨⟨_,hC⟩,hp,fun j z hj => (h _ j z).2 (hv _ _ hj)⟩

structure EncoderData (γ ρ : Ordinal.{u}) (P G E : ZFSet.{u}) : Prop where
  pair : PairCodes ρ P
  inf : Ordinal.omega0 ≤ ρ
  bound : ρ ≤ γ

def Recorded (γ ρ : Ordinal.{u}) (P G E y : ZFSet.{u}) : Prop :=
  Encoded (Order.succ (Order.succ γ)) ρ P G E y

section
variable {γ ρ : Ordinal.{u}} {P G E : ZFSet.{u}} (D : EncoderData γ ρ P G E)
include D

theorem EncoderData.num (j : ℕ) : numeral j ∈ ρ.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.2 ((Ordinal.natCast_lt_omega0 j).trans_le D.inf)

theorem EncoderData.index {i : ZFSet.{u}} (hi : i ∈ ρ.toZFSet) : i ∈ constructibleLevel γ := by
  obtain ⟨ξ,hξ,rfl⟩ := Ordinal.mem_toZFSet_iff.1 hi
  exact ordinal_mem_level.2 (hξ.trans_le D.bound)

theorem EncoderData.base {y : ZFSet.{u}} (hy : y ∈ constructibleLevel γ)
    (h : y ∈ ρ.toZFSet ∨ (∃ b ∈ ρ.toZFSet, ∀ z, ZFSet.pair b z ∈ G ↔ z = y) ∨
      (∃ b ∈ ρ.toZFSet, ∀ z, ZFSet.pair b z ∈ E ↔ z = y)) : Recorded γ ρ P G E y := by
  rcases h with h|⟨b,hb,h⟩|⟨b,hb,h⟩
  · obtain ⟨i,hi,hp⟩ := D.pair _ (D.num 0) y h
    refine Encoded.single hi (pair_mem_succ_succ (D.index hi) hy) (Or.inl ((hp _ _).2 ⟨rfl,rfl⟩)) ?_
    intro C z hz
    rcases hz with h'|⟨b',h',hz⟩|⟨b',h',hz⟩|⟨_,_,_,_,_,h',_⟩
    · exact ((hp _ _).1 h').2
    · have := num_unique ((hp _ _).1 h').1
      contradiction
    · have := num_unique ((hp _ _).1 h').1
      contradiction
    · have := num_unique ((hp _ _).1 h').1
      contradiction
  · obtain ⟨i,hi,hp⟩ := D.pair _ (D.num 1) b hb
    refine Encoded.single hi (pair_mem_succ_succ (D.index hi) hy) (Or.inr (Or.inl ⟨b,(hp _ _).2 ⟨rfl,rfl⟩,(h y).2 rfl⟩)) ?_
    intro C z hz
    rcases hz with h'|⟨b',h',hz⟩|⟨b',h',hz⟩|⟨_,_,_,_,_,h',_⟩
    · have := num_unique ((hp _ _).1 h').1
      contradiction
    · obtain ⟨_,rfl⟩ := (hp _ _).1 h'
      exact (h _).1 hz
    · have := num_unique ((hp _ _).1 h').1
      contradiction
    · have := num_unique ((hp _ _).1 h').1
      contradiction
  · obtain ⟨i,hi,hp⟩ := D.pair _ (D.num 2) b hb
    refine Encoded.single hi (pair_mem_succ_succ (D.index hi) hy) (Or.inr (Or.inr (Or.inl ⟨b,(hp _ _).2 ⟨rfl,rfl⟩,(h y).2 rfl⟩))) ?_
    intro C z hz
    rcases hz with h'|⟨b',h',hz⟩|⟨b',h',hz⟩|⟨_,_,_,_,_,h',_⟩
    · have := num_unique ((hp _ _).1 h').1
      contradiction
    · have := num_unique ((hp _ _).1 h').1
      contradiction
    · obtain ⟨_,rfl⟩ := (hp _ _).1 h'
      exact (h _).1 hz
    · have := num_unique ((hp _ _).1 h').1
      contradiction

theorem EncoderData.numeral (n : ℕ) : Recorded γ ρ P G E (OMA.Mo332427.numeral n) :=
  D.base (D.index (D.num n)) (Or.inl (D.num n))

theorem EncoderData.empty : Recorded γ ρ P G E ∅ := by
  simpa only [OMA.Mo332427.numeral,Nat.cast_zero,Ordinal.toZFSet_zero] using D.numeral 0

theorem EncoderData.add {x z : ZFSet.{u}}
    (hx : Recorded γ ρ P G E x) (hz : Recorded γ ρ P G E z)
    (hm : insert x z ∈ constructibleLevel γ) : Recorded γ ρ P G E (insert x z) :=
  Encoded.addEntry D.pair (D.num 3) hx hz (fun _ h => pair_mem_succ_succ (D.index h) hm)

theorem EncoderData.unordered {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : Recorded γ ρ P G E x) (hy : Recorded γ ρ P G E y)
    (hm : x ∈ constructibleLevel α) (hn : y ∈ constructibleLevel α)
    (ha : Order.succ α ≤ γ) : Recorded γ ρ P G E ({x,y} : ZFSet.{u}) := by
  have h : ({y} : ZFSet.{u}) ∈ constructibleLevel γ := level_mono ha
    (by simpa only [ZFSet.pair_eq_singleton] using unordered_mem_succ hn hn)
  have e : insert y (∅ : ZFSet.{u}) = {y} := by ext z; simp
  have h' : Recorded γ ρ P G E {y} := by
    rw [← e]
    exact D.add hy D.empty (e.symm ▸ h)
  exact D.add hx h' (level_mono ha (unordered_mem_succ hm hn))

theorem EncoderData.ordered {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : Recorded γ ρ P G E x) (hy : Recorded γ ρ P G E y)
    (hm : x ∈ constructibleLevel α) (hn : y ∈ constructibleLevel α)
    (ha : Order.succ (Order.succ α) ≤ γ) : Recorded γ ρ P G E (ZFSet.pair x y) := by
  have ha' := (Order.le_succ _).trans ha
  have h₁ := D.unordered hx hx hm hm ha'
  have hm' := unordered_mem_succ hm hm
  rw [ZFSet.pair_eq_singleton] at h₁ hm'
  exact D.unordered h₁ (D.unordered hx hy hm hn ha') hm' (unordered_mem_succ hm hn) ha

theorem EncoderData.code {n : ℕ} (p : FOSyntax n) : Recorded γ ρ P G E p.code := by
  have hh : Order.IsSuccLimit (Ordinal.omega0 : Ordinal.{u}) := Ordinal.isSuccLimit_omega0
  have hp {x y : ZFSet.{u}} (hx : Recorded γ ρ P G E x) (hy : Recorded γ ρ P G E y)
      (hm : x ∈ constructibleLevel Ordinal.omega0) (hn : y ∈ constructibleLevel Ordinal.omega0) :
      Recorded γ ρ P G E (ZFSet.pair x y) := by
    obtain ⟨α,hα,hx'⟩ := local_member hh hm
    obtain ⟨β,hβ,hy'⟩ := local_member hh hn
    exact D.ordered hx hy (level_mono (le_max_left α β) hx') (level_mono (le_max_right α β) hy')
      ((hh.succ_lt (hh.succ_lt (max_lt hα hβ))).le.trans (D.inf.trans D.bound))
  have num (k : ℕ) : OMA.Mo332427.numeral k ∈ constructibleLevel (Ordinal.omega0 : Ordinal.{u}) :=
    ordinal_mem_level.2 (Ordinal.natCast_lt_omega0 _)
  induction p with
  | falsum => exact hp (D.numeral 0) D.empty (num 0) (empty_mem_level_of_pos hh.bot_lt)
  | equal i j =>
    exact hp (D.numeral 1) (hp (D.numeral i.val) (D.numeral j.val) (num _) (num _))
      (num _) (ordered_pair_mem_level hh (num _) (num _))
  | member i j =>
    exact hp (D.numeral 2) (hp (D.numeral i.val) (D.numeral j.val) (num _) (num _))
      (num _) (ordered_pair_mem_level hh (num _) (num _))
  | imp p q h₁ h₂ =>
    exact hp (D.numeral 3) (hp h₁ h₂ p.code_mem q.code_mem) (num _)
      (ordered_pair_mem_level hh p.code_mem q.code_mem)
  | all p h => exact hp (D.numeral 4) h (num _) p.code_mem

theorem EncoderData.range {α : Ordinal.{u}} (ha : Order.succ α ≤ γ) {n : ℕ}
    (a : Fin n → constructibleLevel α) (h : ∀ i, Recorded γ ρ P G E (a i).val) :
    Recorded γ ρ P G E (ZFSet.range fun i => (a i).val) := by
  induction n with
  | zero =>
    have he : (ZFSet.range fun i => (a i).val) = ∅ := by
      ext z
      simp [ZFSet.mem_range]
    rw [he]
    exact D.empty
  | succ n ih =>
    have he : (ZFSet.range fun i => (a i).val) =
        insert (a 0).val (ZFSet.range fun i : Fin n => (a i.succ).val) := by
      ext z
      rw [ZFSet.mem_range,ZFSet.mem_insert_iff,ZFSet.mem_range]
      constructor
      · rintro ⟨i,rfl⟩
        exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j,rfl⟩) i
      · rintro (rfl|⟨j,rfl⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨j.succ,rfl⟩
    rw [he]
    exact D.add (h 0) (ih (a ∘ Fin.succ) (fun i => h _))
      (he ▸ level_mono ha (finite_range_mem_succ a))

end

theorem indexed_from_formula {lam ρ τ : Ordinal.{u}} {A : ZFSet.{u}}
    (hlam : Order.IsSuccLimit lam) (hτ : τ < lam) (hr : ρ < τ)
    (hA : A ∈ constructibleLevel τ) (hne : ∃ y, y ∈ A)
    {I : Type} [Finite I] (p : I → constructibleLevel τ)
    (φ : membershipLanguage.Formula (I ⊕ Fin 2))
    (hi : ∀ y ∈ A, ∃ x : constructibleLevel τ, x.val ∈ ρ.toZFSet ∧
      ∀ z : constructibleLevel τ, z.val ∈ A → (binaryRealize p φ x z ↔ z.val = y)) :
    IndexedBy lam ρ A := by
  classical
  let s := constructibleLevel τ
  have hs : s.IsTransitive := level_transitive _
  obtain ⟨w,hw⟩ := hne
  let e : s := ⟨_,hs.mem_trans hw hA⟩
  let q : Option I → s := fun i => i.elim ⟨A,hA⟩ p
  let ψ : membershipLanguage.Formula (Option I ⊕ Fin 2) :=
    memF (.inr 1) (.inl none) ⊓ φ.relabel (Sum.map some id)
  have hψ (x y : s) : binaryRealize q ψ x y ↔ y.val ∈ A ∧ binaryRealize p φ x y := by
    have h : Sum.elim q (tuple2 x y) ∘ Sum.map some id = Sum.elim p (tuple2 x y) := by
      funext i
      cases i <;> rfl
    simp only [binaryRealize,ψ,Language.Formula.realize_inf,realize_memF,
      Language.Formula.realize_relabel,h]
    rfl
  let r : Option I ⊕ Unit → s := Sum.elim q (fun _ => e)
  let v : Option (Option I ⊕ Unit) → s := fun i => i.elim ⟨_,ordinal_mem_level.2 hr⟩ r
  let χ : membershipLanguage.Formula (Option (Option I ⊕ Unit) ⊕ Fin 2) :=
    memF (.inr 0) (.inl none) ⊓ (uniqueOrDefaultF ψ).relabel (Sum.map some id)
  let g := relationGraph v χ
  have hχ (x y : s) : ZFSet.pair x.val y.val ∈ g ↔ x.val ∈ ρ.toZFSet ∧
      ((binaryRealize q ψ x y ∧ ∀ z : s, binaryRealize q ψ x z → z = y) ∨
        (y = e ∧ ¬ ∃! z : s, binaryRealize q ψ x z)) := by
    have h : Sum.elim v (tuple2 x y) ∘ Sum.map some id = Sum.elim r (tuple2 x y) := by
      funext i
      cases i <;> rfl
    refine (pair_mem_relationGraph v χ x y).trans ?_
    change χ.Realize (Sum.elim v (tuple2 x y)) ↔ _
    rw [Language.Formula.realize_inf,realize_memF,Language.Formula.realize_relabel,h]
    exact and_congr Iff.rfl (realize_uniqueOrDefaultF q ψ e x y)
  have sub : g ⊆ ρ.toZFSet.prod A := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
    obtain ⟨hx',h⟩ := (hχ ⟨_,hx⟩ ⟨_,hy⟩).1 hz
    refine ZFSet.pair_mem_prod.2 ⟨hx',?_⟩
    rcases h with ⟨h,_⟩|⟨h,_⟩
    · exact ((hψ _ _).1 h).1
    · have hyw : y = w := congrArg (fun z : s => z.val) h
      exact hyw.symm ▸ hw
  refine ⟨g,level_mono (historyBound_lt hlam hτ).le (relationGraph_mem v χ),⟨sub,?_⟩,?_⟩
  · intro x hx
    let u := ordinalElement hr ⟨x,hx⟩
    by_cases h : ∃! z, binaryRealize q ψ u z
    · obtain ⟨z,hz,hu⟩ := h
      refine ⟨z.val,(hχ u z).2 ⟨hx,Or.inl ⟨hz,hu⟩⟩,fun y hy => ?_⟩
      let b : s := ⟨_,hs.mem_trans (ZFSet.pair_mem_prod.1 (sub hy)).2 hA⟩
      rcases ((hχ u b).1 hy).2 with ⟨h,_⟩|⟨_,hn⟩
      · exact congrArg Subtype.val (hu b h)
      · exact (hn ⟨z,hz,hu⟩).elim
    · refine ⟨e.val,(hχ u e).2 ⟨hx,Or.inr ⟨rfl,h⟩⟩,fun y hy => ?_⟩
      let b : s := ⟨_,hs.mem_trans (ZFSet.pair_mem_prod.1 (sub hy)).2 hA⟩
      rcases ((hχ u b).1 hy).2 with ⟨hb,hu⟩|⟨he,_⟩
      · exact (h ⟨b,hb,hu⟩).elim
      · exact congrArg Subtype.val he
  · intro y hy
    let z : s := ⟨_,hs.mem_trans hy hA⟩
    obtain ⟨x,hx,h⟩ := hi y hy
    refine ⟨_,hx,(hχ x z).2 ⟨hx,Or.inl ⟨(hψ x z).2 ⟨hy,(h z hy).2 rfl⟩,?_⟩⟩⟩
    intro b hb
    obtain ⟨hb,hb'⟩ := (hψ _ _).1 hb
    exact Subtype.ext ((h b hb).1 hb')

theorem named_as_finite {t : ZFSet.{u}} {B : Set ZFSet.{u}} {x : t} (hx : Named t B x) :
    ∃ (n : ℕ) (p : FOSyntax (n+1)) (a : Fin n → t), (∀ i, (a i).val ∈ B) ∧
      ∀ y : t, p.formula.Realize (Fin.snoc a y) ↔ y = x := by
  classical
  obtain ⟨I,hI,v,hv,φ,hφ⟩ := hx
  let := Fintype.ofFinite I
  let n := Fintype.card I
  let e := Fintype.equivFin I
  let a : Fin n → t := v ∘ e.symm
  let f : Option I → Fin (n+1) := fun i => i.elim (Fin.last _) (fun j => (e j).castSucc)
  let q := φ.relabel f
  let p := FOSyntax.ofBounded q
  refine ⟨n,p,a,fun i => hv _,fun y => ?_⟩
  have hr (b : Fin (n+1) → t) : p.formula.Realize b ↔ q.Realize b := by
    change (FOSyntax.ofBounded q).formula.Realize b ↔ _
    rw [FOSyntax.realize_ofBounded q b,realize_stageFormula,
    Language.Formula.boundedFormula_realize_eq_realize]
    rfl
  have hf : Fin.snoc a y ∘ f = fun i => i.elim y v := by
    funext i
    cases i <;> simp [f,a,n]
  rw [hr]
  unfold q
  rw [Language.Formula.realize_relabel,hf,hφ]

noncomputable def keyOf (n m c a : ZFSet.{u}) := ZFSet.pair (ZFSet.pair n m) (ZFSet.pair c a)

def keyF {A : Type} (w n m c a : A) : membershipLanguage.Formula A :=
  exF (exF (pairF (some (some w)) (some none) none ⊓
    (pairF (some none) (some (some n)) (some (some m)) ⊓
      pairF none (some (some c)) (some (some a)))))

theorem realize_keyF {A : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : A → s) (w n m c a : A) :
    (keyF w n m c a).Realize v ↔ (v w).val = keyOf (v n).val (v m).val (v c).val (v a).val := by
  simp only [keyF,realize_exF,Language.Formula.realize_inf,realize_pairF hs,Option.elim,keyOf]
  constructor
  · rintro ⟨x,z,h,hx,hz⟩
    rwa [hx,hz] at h
  · intro h
    obtain ⟨hx,hz⟩ := pair_components_in hs (h ▸ (v w).property)
    exact ⟨⟨_,hx⟩,⟨_,hz⟩,h,rfl,rfl⟩

noncomputable def evalKeyF {A : Type} (S d w y : A) : membershipLanguage.Formula A :=
  exF (exF (exF (exF (keyF (some (some (some (some w)))) (some (some (some none))) (some (some none)) (some none) none ⊓
    truthOfExtensionF (some (some (some (some S)))) (some (some (some (some d)))) (some (some (some none))) (some (some none)) (some none) none (some (some (some (some y))))))))

theorem realize_evalKeyF {A : Type} {α τ : Ordinal.{u}} {T : ZFSet.{u}}
    (hτ : historyBound (max Ordinal.omega0 α) ≤ τ) (hT : ExactTruthGraph α T)
    (v : A → constructibleLevel τ) (S d w y : A)
    (hS : (v S).val = T) (hd : (v d).val = constructibleLevel α)
    {k : ℕ} (p : FOSyntax (k+1)) (a : Fin k → constructibleLevel α)
    (hw : (v w).val = keyOf (numeral k) (numeral (k+1)) p.code (tupleGraph assignmentKey a))
    (x : constructibleLevel α) (hy : (v y).val = x.val) :
    (evalKeyF S d w y).Realize v ↔ p.formula.Realize (Fin.snoc a x) := by
  let s := constructibleLevel τ
  let V (n m c f : s) : Option (Option (Option (Option A))) → s :=
    fun i => i.elim f (fun j => j.elim c (fun l => l.elim m (fun r => r.elim n v)))
  have he (n m c f : s) (hn : n.val = numeral k) (hm : m.val = numeral (k+1))
      (hc : c.val = p.code) (hf : f.val = tupleGraph assignmentKey a) :=
    realize_truthOfExtensionF hτ hT (V n m c f)
      (some (some (some (some S)))) (some (some (some (some d)))) (some (some (some none))) (some (some none)) (some none) none (some (some (some (some y))))
      hS hd hn hm a hf x hy
  simp only [evalKeyF,realize_exF,Language.Formula.realize_inf,realize_keyF (level_transitive τ),
    Option.elim,hw]
  constructor
  · rintro ⟨n,m,c,f,h,hf⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 h.symm
    obtain ⟨hn,hm⟩ := ZFSet.pair_inj.1 h₁
    obtain ⟨hc,ha⟩ := ZFSet.pair_inj.1 h₂
    obtain ⟨q,hq,hq'⟩ := (he n m c f hn hm hc ha).1 hf
    have hqp : q = p := FOSyntax.code_injective (hq.trans hc)
    rwa [hqp] at hq'
  · intro h
    let n : s := ⟨_,numeral_mem_of_historyBound hτ k⟩
    let m : s := ⟨_,numeral_mem_of_historyBound hτ (k+1)⟩
    let c : s := ⟨_,code_mem_of_historyBound hτ p⟩
    let f : s := ⟨_,assignment_mem_of_historyBound hτ a⟩
    exact ⟨n,m,c,f,rfl,(he n m c f rfl rfl rfl rfl).2 ⟨p,rfl,h⟩⟩

def doubleNext (β : Ordinal.{u}) := Order.succ (Order.succ β)
def keyBound (β : Ordinal.{u}) := doubleNext (doubleNext (historyBound β))

theorem le_doubleNext (β : Ordinal.{u}) : β ≤ doubleNext β :=
  (Order.le_succ _).trans (Order.le_succ _)

theorem le_history (β : Ordinal.{u}) : β ≤ historyBound β :=
  (le_doubleNext β).trans (Order.le_succ _)

theorem keyBound_lt {β lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam) (h : β < lam) :
    keyBound β < lam := hlam.succ_lt (hlam.succ_lt
      (hlam.succ_lt (hlam.succ_lt (historyBound_lt hlam h))))

theorem record_key {β ρ α : Ordinal.{u}} {P G E : ZFSet.{u}}
    (D : EncoderData (keyBound β) ρ P G E) (hα : α ≤ β) (hω : Ordinal.omega0 ≤ β)
    {n : ℕ} (p : FOSyntax (n+1)) (a : Fin n → constructibleLevel α)
    (ha : ∀ i, Recorded (keyBound β) ρ P G E (a i).val) :
    Recorded (keyBound β) ρ P G E
      (keyOf (numeral n) (numeral (n+1)) p.code (tupleGraph assignmentKey a)) := by
  have num (m : ℕ) : numeral m ∈ constructibleLevel β :=
    ordinal_mem_level.2 ((Ordinal.natCast_lt_omega0 m).trans_le hω)
  have hk {m : ℕ} (i : Fin m) : assignmentKey i ∈ constructibleLevel β := num i.val
  have h₁ : doubleNext (historyBound β) ≤ keyBound β := le_doubleNext _
  have h₂ : historyBound β ≤ keyBound β := (le_doubleNext _).trans h₁
  have h₃ : doubleNext β ≤ keyBound β := (Order.le_succ _).trans h₂
  let v (i : Fin n) : constructibleLevel (doubleNext β) :=
    ⟨_,pair_mem_succ_succ (hk i) (level_mono hα (a i).property)⟩
  have ht : Recorded (keyBound β) ρ P G E (tupleGraph assignmentKey a) :=
    D.range (α := doubleNext β) h₂ v (fun i => D.ordered (D.numeral i.val) (ha i)
      (hk i) (level_mono hα (a i).property) h₃)
  have hnm := D.ordered (D.numeral n) (D.numeral (n+1)) (num n) (num (n+1)) h₃
  have hm := level_mono (le_history β) (level_mono hω p.code_mem)
  have hf : tupleGraph assignmentKey a ∈ constructibleLevel (historyBound β) :=
    tupleGraph_mem assignmentKey hα hk a
  have hc := D.ordered (D.code p) ht hm hf h₁
  have hs := (Order.le_succ (doubleNext β)).trans (le_doubleNext (historyBound β))
  exact D.ordered hnm hc (level_mono hs (pair_mem_succ_succ (num n) (num (n+1))))
    (pair_mem_succ_succ hm hf) le_rfl

theorem finite_extras {lam ρ α : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hr : Ordinal.omega0 ≤ ρ) (hrl : ρ < lam) (ha : α < lam) (C : Set ZFSet.{u}) (hc : C.Finite) :
    ∃ E ∈ constructibleLevel lam, ∀ y ∈ constructibleLevel α, y ∈ C →
      ∃ b ∈ ρ.toZFSet, ∀ z, ZFSet.pair b z ∈ E ↔ z = y := by
  classical
  let S := {y : ZFSet.{u} | y ∈ constructibleLevel α ∧ y ∈ C}
  have hs : S.Finite := hc.subset (fun _ h => h.2)
  let := hs.fintype
  let e := Fintype.equivFin S
  let a : Fin (Fintype.card S) → constructibleLevel α :=
    fun i => ⟨(e.symm i).val,(e.symm i).property.1⟩
  have hx : max Ordinal.omega0 α < lam := max_lt (hr.trans_lt hrl) ha
  refine ⟨tupleGraph assignmentKey a,level_mono (historyBound_lt hlam hx).le
    (tupleGraph_mem assignmentKey (le_max_right _ _) (fun i => ordinal_mem_level.2
      ((Ordinal.natCast_lt_omega0 i.val).trans_le (le_max_left _ _))) a),?_⟩
  intro y hy hy'
  let w : S := ⟨y,hy,hy'⟩
  refine ⟨assignmentKey (e w),Ordinal.toZFSet_mem_toZFSet_iff.2
    ((Ordinal.natCast_lt_omega0 _).trans_le hr),fun z => ?_⟩
  rw [pair_mem_tupleGraph (assignmentKey_injective _) a]
  simp [a,w]

noncomputable def getKeyF : membershipLanguage.Formula (Fin 9 ⊕ Fin 2) :=
  exF (certifiedF (some (.inl 0)) (some (.inl 1)) (some (.inl 2))
    (some (.inl 3)) (some (.inl 4)) (some (.inl 5)) (some (.inl 6)) (some (.inr 0)) none ⊓
    evalKeyF (some (.inl 7)) (some (.inl 8)) none (some (.inr 1)))

set_option maxHeartbeats 1000000 in
theorem getKeyF_hit {α τ γ ρ : Ordinal.{u}} {T P G E : ZFSet.{u}}
    (hτ : historyBound (max Ordinal.omega0 α) ≤ τ) (hT : ExactTruthGraph α T)
    (hγ : historyBound γ ≤ τ) (hρ : ρ < τ) (v : Fin 9 → constructibleLevel τ)
    (hv₀ : (v 0).val = P) (hv₁ : (v 1).val = G) (hv₂ : (v 2).val = E)
    (hv₃ : (v 3).val = numeral 0) (hv₄ : (v 4).val = numeral 1)
    (hv₅ : (v 5).val = numeral 2) (hv₆ : (v 6).val = numeral 3)
    (hv₇ : (v 7).val = T) (hv₈ : (v 8).val = constructibleLevel α)
    {n : ℕ} (p : FOSyntax (n+1)) (a : Fin n → constructibleLevel α)
    (hrec : Recorded γ ρ P G E (keyOf (numeral n) (numeral (n+1)) p.code
      (tupleGraph assignmentKey a))) :
    ∃ i : constructibleLevel τ, i.val ∈ ρ.toZFSet ∧
      ∀ (x : constructibleLevel α) (y : constructibleLevel τ), y.val = x.val →
      (binaryRealize v getKeyF i y ↔ p.formula.Realize (Fin.snoc a x)) := by
  obtain ⟨b,hb,⟨I,hI,r,hr,hr'⟩,hu⟩ := hrec
  let i := ordinalElement hρ ⟨b,hb⟩
  let s := constructibleLevel τ
  have hs := level_transitive τ
  refine ⟨i,hb,fun x y hy => ?_⟩
  let w (z : s) : Option (Fin 9 ⊕ Fin 2) → s :=
    fun j => j.elim z (Sum.elim v (tuple2 i y))
  have hcert (z : s) := realize_certifiedF hs (w z)
    (some (.inl 0)) (some (.inl 1)) (some (.inl 2))
    (some (.inl 3)) (some (.inl 4)) (some (.inl 5)) (some (.inl 6)) (some (.inr 0)) none
    hv₃ hv₄ hv₅ hv₆
  have hev (z : s) (hz : z.val = keyOf (numeral n) (numeral (n+1)) p.code
      (tupleGraph assignmentKey a)) := realize_evalKeyF hτ hT (w z)
        (some (.inl 7)) (some (.inl 8)) none (some (.inr 1)) hv₇ hv₈ p a hz x hy
  subst P G E
  rw [binaryRealize,getKeyF,realize_exF]
  constructor
  · rintro ⟨z,hz⟩
    rw [Language.Formula.realize_inf] at hz
    obtain ⟨C,_,hp,hv⟩ := (hcert z).1 hz.1
    exact (hev z (hu C hv _ hp)).1 hz.2
  · intro hx
    have hrτ := level_mono hγ (finite_range_mem_succ r)
    let z : s := ⟨_,(pair_components_in hs (hs.mem_trans hr' hrτ)).2⟩
    refine ⟨z,?_⟩
    rw [Language.Formula.realize_inf]
    exact ⟨(hcert z).2 ⟨_,hrτ,hr',hr⟩,(hev z rfl).2 hx⟩

def InternalPairing (lam : Ordinal.{u}) : Prop :=
  ∀ ρ < lam, Ordinal.omega0 ≤ ρ → IsCardinalAt lam ρ →
    ∃ P ∈ constructibleLevel lam, PairCodes ρ P

set_option maxHeartbeats 2000000 in
theorem name_indexing_of_pairing {lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hω : Ordinal.omega0 < lam) (hp : InternalPairing lam) : NameIndexing lam := by
  intro ρ ν α hr hrl hc _ hα hs C hC A hA ha hnames
  obtain ⟨P,hP,hp⟩ := hp ρ hrl hr hc
  obtain ⟨G,hG,hfun,honto⟩ := hs
  obtain ⟨E,hE,he⟩ := finite_extras hlam hr hrl hα C hC
  obtain ⟨T,hT,ht⟩ := exactFlatTruthGraph_mem_limit hlam hα hω
  let β := max ρ α
  let γ := keyBound β
  have hb : β < lam := max_lt hrl hα
  have hγ : γ < lam := keyBound_lt hlam hb
  have hαβ : α ≤ β := le_max_right _ _
  have hρβ : ρ ≤ β := le_max_left _ _
  have hβγ : β ≤ γ := (le_history β).trans
    ((le_doubleNext _).trans (le_doubleNext _))
  have D : EncoderData γ ρ P G E := ⟨hp,hr,hρβ.trans hβγ⟩
  let values : Fin 5 → constructibleLevel lam :=
    Fin.cons ⟨P,hP⟩ (Fin.cons ⟨G,hG⟩ (tuple3 ⟨E,hE⟩ ⟨T,hT⟩ ⟨A,hA⟩))
  obtain ⟨δ,hδ,hv⟩ := local_tuple hlam values
  let τ := max δ (historyBound γ)
  have hτ : τ < lam := max_lt hδ (historyBound_lt hlam hγ)
  have hγτ : historyBound γ ≤ τ := le_max_right _ _
  have hγ' : γ < τ := (Order.lt_succ _).trans_le
    (((Order.le_succ _).trans (Order.le_succ _)).trans hγτ)
  have hrτ := (hρβ.trans hβγ).trans_lt hγ'
  have hατ := (hαβ.trans hβγ).trans_lt hγ'
  have hmt : historyBound (max Ordinal.omega0 α) ≤ τ :=
    (Order.succ_le_succ (Order.succ_le_succ (Order.succ_le_succ
      ((max_le (hr.trans hρβ) hαβ).trans hβγ)))).trans hγτ
  have hv' (i : Fin 5) : (values i).val ∈ constructibleLevel τ :=
    level_mono (le_max_left _ _) (hv i)
  let s := constructibleLevel τ
  let m (n : ℕ) : s := ⟨_,numeral_mem_of_historyBound hmt n⟩
  let d : s := ⟨_,level_mono (Order.succ_le_of_lt hατ) (level_self_mem α)⟩
  let v : Fin 9 → s := ![⟨P,hv' 0⟩,⟨G,hv' 1⟩,⟨E,hv' 2⟩,m 0,m 1,m 2,m 3,⟨T,hv' 3⟩,d]
  refine indexed_from_formula hlam hτ hrτ (hv' 4) ha v getKeyF ?_
  intro y hy
  obtain ⟨hy',hn⟩ := hnames y hy
  obtain ⟨n,p,a,hb,hdef⟩ := named_as_finite hn
  have hbase (i : Fin n) : Recorded γ ρ P G E (a i).val := by
    apply D.base (level_mono (hαβ.trans hβγ) (a i).property)
    rcases (show (a i).val ∈ ν.toZFSet ∨ (a i).val ∈ C from hb i) with h|h
    · obtain ⟨b,hb,hby⟩ := honto _ h
      exact Or.inr (Or.inl ⟨b,hb,fun z => ⟨fun hz =>
        ExistsUnique.unique (hfun.2 b hb) hz hby,by rintro rfl; exact hby⟩⟩)
    · exact Or.inr (Or.inr (he _ (a i).property h))
  have hkey := record_key D hαβ (hr.trans hρβ) p a hbase
  obtain ⟨i,hi,heval⟩ := getKeyF_hit hmt ht hγτ hrτ v rfl rfl rfl rfl rfl rfl rfl
    rfl rfl p a hkey
  refine ⟨i,hi,fun z hz => ?_⟩
  obtain ⟨hz',_⟩ := hnames z.val hz
  exact (heval ⟨_,hz'⟩ z rfl).trans ((hdef _).trans Subtype.ext_iff)

/-
The entry at each index must have exactly the earlier entries as
predecessors. Two prefixes therefore agree on their common domain.
This determines the graph at limit stages from shorter prefixes.
-/

def OrderedPrefix (A W n g : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc n A g ∧
    ∀ i ∈ n, ∀ y ∈ A, ZFSet.pair i y ∈ g →
      ∀ z ∈ A, ZFSet.pair z y ∈ W ↔ ∃ j ∈ i, ZFSet.pair j z ∈ g

noncomputable def orderedPrefixF {P : Type} (A W n g : P) : membershipLanguage.Formula P :=
  let i : P ⊕ Fin 2 := .inr 0
  let y : P ⊕ Fin 2 := .inr 1
  let h (x : P) : Option (P ⊕ Fin 2) := some (.inl x)
  funcF g n A ⊓
    ((memF i (.inl n) ⊓ (memF y (.inl A) ⊓ evalAtF (.inl g) i y)).imp
      (allF ((memF none (h A)).imp
        ((evalAtF (h W) none (some y)).iff
          (exF (memF none (some (some i)) ⊓ evalAtF (some (h g)) none (some none))))))).iAlls
        (Fin 2)

theorem realize_orderedPrefixF {P : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : P → s) (A W n g : P) :
    (orderedPrefixF A W n g).Realize v ↔ OrderedPrefix (v A).val (v W).val (v n).val (v g).val := by
  simp only [orderedPrefixF, OrderedPrefix, Language.Formula.realize_inf, realize_funcF hs,
    Language.Formula.realize_iAlls, Language.Formula.realize_imp, realize_allF,
    realize_exF, Language.Formula.realize_iff, realize_memF, realize_evalAtF hs,
    Sum.elim_inl, Sum.elim_inr, Option.elim]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h i hi y hy hg z hz
    let a : Fin 2 → s := tuple2 ⟨i, hs.mem_trans hi (v n).property⟩
      ⟨y, hs.mem_trans hy (v A).property⟩
    let z' : s := ⟨z, hs.mem_trans hz (v A).property⟩
    have he := h a ⟨hi, hy, hg⟩ z' hz
    exact he.trans ⟨fun ⟨j, hj, hgj⟩ => ⟨j.val, hj, hgj⟩,
      fun ⟨j, hj, hgj⟩ => ⟨⟨j, hs.mem_trans hj (a 0).property⟩, hj, hgj⟩⟩
  · intro h a ha z hz
    have he := h (a 0).val ha.1 (a 1).val ha.2.1 ha.2.2 z.val hz
    exact he.trans ⟨fun ⟨j, hj, hgj⟩ => ⟨⟨j, hs.mem_trans hj (a 0).property⟩, hj, hgj⟩,
      fun ⟨j, hj, hgj⟩ => ⟨j.val, hj, hgj⟩⟩

def EnumeratesPredecessors (A W : ZFSet.{u}) (θ : Ordinal.{u})
    (e : Set.Iio θ → ZFSet.{u}) : Prop :=
  (∀ i, e i ∈ A) ∧
    ∀ i z, z ∈ A → (ZFSet.pair z (e i) ∈ W ↔ ∃ j : Set.Iio θ, j.val < i.val ∧ z = e j)

noncomputable def orderPrefixGraph {θ : Ordinal.{u}} (e : Set.Iio θ → ZFSet.{u})
    (β : Ordinal.{u}) (hβ : β ≤ θ) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio β =>
    ZFSet.pair i.val.toZFSet (e ⟨i.val, i.property.trans_le hβ⟩)

theorem mem_orderPrefixGraph {θ β : Ordinal.{u}} (e : Set.Iio θ → ZFSet.{u})
    (hβ : β ≤ θ) {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ orderPrefixGraph e β hβ ↔
      ∃ i : Set.Iio β, x = i.val.toZFSet ∧ y = e ⟨i.val, i.property.trans_le hβ⟩ := by
  simp only [orderPrefixGraph, ZFSet.mem_range, ZFSet.pair_inj, eq_comm]

theorem orderPrefixGraph_spec {A W : ZFSet.{u}} {θ β : Ordinal.{u}}
    {e : Set.Iio θ → ZFSet.{u}} (he : EnumeratesPredecessors A W θ e) (hβ : β ≤ θ) :
    OrderedPrefix A W β.toZFSet (orderPrefixGraph e β hβ) := by
  constructor
  · constructor
    · intro p hp
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hp
      exact ZFSet.pair_mem_prod.2 ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 i.property, he.1 _⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      refine ⟨e ⟨i, hi.trans_le hβ⟩, (mem_orderPrefixGraph e hβ).2 ⟨⟨i, hi⟩, rfl, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨j, hj, hy⟩ := (mem_orderPrefixGraph e hβ).1 hy
      have hij := Ordinal.toZFSet_injective hj
      exact hy.trans (congrArg e (Subtype.ext hij.symm))
  · intro i hi y _ hy z hz
    obtain ⟨j, rfl, rfl⟩ := (mem_orderPrefixGraph e hβ).1 hy
    rw [he.2 _ _ hz]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.val.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hk,
        (mem_orderPrefixGraph e hβ).2 ⟨⟨k.val, hk.trans j.property⟩, rfl, rfl⟩⟩
    · rintro ⟨k, hk, hkg⟩
      obtain ⟨l, rfl, rfl⟩ := (mem_orderPrefixGraph e hβ).1 hkg
      exact ⟨⟨l.val, l.property.trans_le hβ⟩, Ordinal.toZFSet_mem_toZFSet_iff.1 hk, rfl⟩

theorem orderedPrefix_value {A W g : ZFSet.{u}} {θ β : Ordinal.{u}}
    {e : Set.Iio θ → ZFSet.{u}} (he : EnumeratesPredecessors A W θ e) (hβ : β ≤ θ)
    (hW : ∀ x ∈ A, ∀ y ∈ A, x = y ∨ ZFSet.pair x y ∈ W ∨ ZFSet.pair y x ∈ W)
    (hiW : ∀ x ∈ A, ZFSet.pair x x ∉ W)
    (hg : OrderedPrefix A W β.toZFSet g) :
    ∀ (i : Ordinal.{u}) (hi : i < β) y, ZFSet.pair i.toZFSet y ∈ g →
      y = e ⟨i, hi.trans_le hβ⟩ := by
  intro i
  induction i using (show WellFounded (fun i j : Ordinal.{u} => i < j) from wellFounded_lt).induction with
  | h i ih =>
    intro hi y hiy
    let x := e ⟨i, hi.trans_le hβ⟩
    have hy := (ZFSet.pair_mem_prod.1 (hg.1.1 hiy)).2
    have hx : x ∈ A := he.1 _
    have hpred (z : ZFSet.{u}) (hz : z ∈ A) :
        ZFSet.pair z y ∈ W ↔ ZFSet.pair z x ∈ W := by
      rw [hg.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hi) y hy hiy z hz, he.2 _ _ hz]
      constructor
      · rintro ⟨j, hj, hjz⟩
        obtain ⟨k, hk, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hj
        exact ⟨⟨k, hk.trans (hi.trans_le hβ)⟩, hk, ih k hk (hk.trans hi) z hjz⟩
      · rintro ⟨j, hj, rfl⟩
        have hjβ := hj.trans hi
        have hjmem := Ordinal.toZFSet_mem_toZFSet_iff.2 hjβ
        obtain ⟨z, hz, _⟩ := hg.1.2 _ hjmem
        rw [ih j.val hj hjβ z hz] at hz
        exact ⟨j.val.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hj, hz⟩
    rcases hW y hy x hx with h | h | h
    · exact h
    · exact (hiW y hy ((hpred y hy).2 h)).elim
    · exact (hiW x hx ((hpred x hx).1 h)).elim

theorem orderPrefixGraph_zero {θ : Ordinal.{u}} (e : Set.Iio θ → ZFSet.{u}) :
    orderPrefixGraph e 0 (zero_le : 0 ≤ θ) = ∅ := by
  ext x
  exact ⟨fun hx => by
    obtain ⟨i, _⟩ := ZFSet.mem_range.1 hx
    exact (not_lt_of_ge (zero_le : 0 ≤ i.val) i.property).elim,
    fun hx => (ZFSet.notMem_empty x hx).elim⟩

theorem orderPrefixGraph_succ {θ β : Ordinal.{u}} (e : Set.Iio θ → ZFSet.{u})
    (hβ : Order.succ β ≤ θ) :
    orderPrefixGraph e (Order.succ β) hβ =
      insert (ZFSet.pair β.toZFSet (e ⟨β, (Order.lt_succ β).trans_le hβ⟩))
        (orderPrefixGraph e β ((Order.le_succ β).trans hβ)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hx
    have hi : i.val < Order.succ β := i.property
    rcases (Order.lt_succ_iff.1 hi).lt_or_eq with hi | hi
    · exact ZFSet.mem_insert_iff.2 (Or.inr (ZFSet.mem_range.2 ⟨⟨i.val, hi⟩, rfl⟩))
    · apply ZFSet.mem_insert_iff.2
      left
      have hidx : i = ⟨β, Order.lt_succ β⟩ := Subtype.ext hi
      subst i
      rfl
  · intro hx
    rcases ZFSet.mem_insert_iff.1 hx with rfl | hx
    · exact ZFSet.mem_range.2 ⟨⟨β, show β < Order.succ β from Order.lt_succ β⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hx
      exact ZFSet.mem_range.2 ⟨⟨i.val, i.property.trans (Order.lt_succ β)⟩, rfl⟩

noncomputable def orderLookupF : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
  let par (i : Fin 3) : Option (Option (Fin 3 ⊕ Fin 2)) := some (some (.inl i))
  let x : Option (Option (Fin 3 ⊕ Fin 2)) := some (some (.inr 0))
  let y : Option (Option (Fin 3 ⊕ Fin 2)) := some (some (.inr 1))
  memF (.inr 0) (.inl 2) ⊓ exF (exF
    (succF (some none) x ⊓ (orderedPrefixF (par 0) (par 1) (some none) none ⊓ evalAtF none x y)))

theorem realize_orderLookupF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (p : Fin 3 → s) (x y : s) :
    binaryRealize p orderLookupF x y ↔ x.val ∈ (p 2).val ∧
      ∃ n g : s, n.val = insert x.val x.val ∧
        OrderedPrefix (p 0).val (p 1).val n.val g.val ∧ ZFSet.pair x.val y.val ∈ g.val := by
  simp only [binaryRealize, orderLookupF, Language.Formula.realize_inf, realize_memF,
    realize_exF, realize_succF hs, realize_orderedPrefixF hs, realize_evalAtF hs,
    Sum.elim_inl, Sum.elim_inr, Option.elim]
  rfl

private theorem add_ordinal_succ (α β : Ordinal.{u}) :
    α + Order.succ β = Order.succ (α + β) := by
  simp only [Order.succ_eq_add_one, add_assoc]

def orderBound (α : Ordinal.{u}) := Order.succ (historyBound α)

theorem orderBound_lt {α β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) (hα : α < β) :
    orderBound α < β :=
  hβ.succ_lt (historyBound_lt hβ hα)

set_option maxHeartbeats 1000000 in
theorem orderPrefixGraph_mem {A W : ZFSet.{u}} {σ θ : Ordinal.{u}}
    (hA : A ∈ constructibleLevel σ) (hW : W ∈ constructibleLevel σ)
    (hlinear : ∀ x ∈ A, ∀ y ∈ A, x = y ∨ ZFSet.pair x y ∈ W ∨ ZFSet.pair y x ∈ W)
    (hirr : ∀ x ∈ A, ZFSet.pair x x ∉ W)
    {e : Set.Iio θ → ZFSet.{u}} (he : EnumeratesPredecessors A W θ e)
    (β : Ordinal.{u}) (hβ : β ≤ θ) :
    orderPrefixGraph e β hβ ∈ constructibleLevel (orderBound (σ + β)) := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    rw [orderPrefixGraph_zero]
    exact empty_mem_level_of_pos (zero_le.trans_lt (Order.lt_succ _))
  | add_one β ih =>
    have hsucc : Order.succ β ≤ θ := by simpa only [Order.succ_eq_add_one] using hβ
    change orderPrefixGraph e (Order.succ β) hsucc ∈
      constructibleLevel (orderBound (σ + Order.succ β))
    rw [orderPrefixGraph_succ, add_ordinal_succ]
    have hβ' : β ≤ θ := (Order.le_succ β).trans hsucc
    have hσ : σ ≤ σ + β := by simpa only [add_zero] using add_le_add_right (zero_le : 0 ≤ β) σ
    have hβσ : β ≤ σ + β := by simpa only [zero_add] using add_le_add_left (zero_le : 0 ≤ σ) β
    have hx : β.toZFSet ∈ constructibleLevel (Order.succ (σ + β)) :=
      ordinal_mem_level.2 (hβσ.trans_lt (Order.lt_succ _))
    have hy := (level_transitive σ).mem_trans (he.1 ⟨β, (Order.lt_succ β).trans_le hβ⟩) hA
    have hp := pair_mem_succ_succ hx (level_mono (hσ.trans (Order.le_succ _)) hy)
    exact insert_mem_next (level_mono (Order.le_succ _) hp) (ih hβ')
  | limit β hlim ih =>
    let δ := σ + β
    let τ := Order.succ δ
    let s := constructibleLevel τ
    have hδ : Order.IsSuccLimit δ := Ordinal.isSuccLimit_add σ hlim
    have hσ : σ ≤ δ := by simpa only [δ, add_zero] using add_le_add_right (zero_le : 0 ≤ β) σ
    have hβδ : β ≤ δ := by simpa only [δ, zero_add] using add_le_add_left (zero_le : 0 ≤ σ) β
    have hστ := hσ.trans (Order.le_succ δ)
    have hβτ := hβδ.trans_lt (Order.lt_succ δ)
    let p : Fin 3 → s := tuple3 ⟨A, level_mono hστ hA⟩ ⟨W, level_mono hστ hW⟩
      ⟨β.toZFSet, ordinal_mem_level.2 hβτ⟩
    have hG : relationGraph p orderLookupF = orderPrefixGraph e β hβ := by
      ext w
      constructor
      · intro hw
        obtain ⟨_, a, rfl, ha⟩ := ZFSet.mem_sep.1 hw
        have htu : tuple2 (a 0) (a 1) = a := by funext i; fin_cases i <;> rfl
        have ha' : binaryRealize p orderLookupF (a 0) (a 1) := by
          unfold binaryRealize
          rwa [htu]
        obtain ⟨hi, n, g, hn, hg, hpair⟩ :=
          (realize_orderLookupF (level_transitive τ) p _ _).1 ha'
        change (a 0).val ∈ β.toZFSet at hi
        obtain ⟨i, hi, hxi⟩ := Ordinal.mem_toZFSet_iff.1 hi
        have hsucc : Order.succ i < β := hlim.succ_lt hi
        have hn' : n.val = (Order.succ i).toZFSet := by
          rw [hn, ← hxi, Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
        change OrderedPrefix A W n.val g.val at hg
        rw [hn'] at hg
        rw [← hxi] at hpair
        exact (mem_orderPrefixGraph e hβ).2 ⟨⟨i, hi⟩, hxi.symm,
          orderedPrefix_value he (hsucc.le.trans hβ) hlinear hirr hg _ (Order.lt_succ _) _ hpair⟩
      · intro hw
        obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hw
        have hi := hlim.succ_lt i.property
        have hiδ : σ + Order.succ i.val < δ := add_lt_add_right hi σ
        have hi' := hi.le.trans hβ
        have hgt : orderPrefixGraph e (Order.succ i.val) hi' ∈ s :=
          level_mono ((orderBound_lt hδ hiδ).le.trans (Order.le_succ δ)) (ih _ hi hi')
        let x : s := ⟨i.val.toZFSet, ordinal_mem_level.2 (i.property.trans hβτ)⟩
        let y : s := ⟨e ⟨i.val, i.property.trans_le hβ⟩,
          level_mono hστ ((level_transitive σ).mem_trans (he.1 _) hA)⟩
        let n : s := ⟨(Order.succ i.val).toZFSet, ordinal_mem_level.2 (hi.trans hβτ)⟩
        refine (pair_mem_relationGraph p orderLookupF x y).2
          ((realize_orderLookupF (level_transitive τ) p x y).2 ?_)
        have his : i.val < Order.succ i.val := Order.lt_succ _
        refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 i.property, n, ⟨_, hgt⟩, ?_,
          orderPrefixGraph_spec he hi', (mem_orderPrefixGraph e hi').2 ⟨⟨i.val, his⟩, rfl, rfl⟩⟩
        exact ordinal_succ_repr _
    exact hG ▸ relationGraph_mem p orderLookupF

theorem wellOrder_enumeratesPredecessors (A W : ZFSet.{u})
    (hW : IsWellOrder A (fun x y : A => ZFSet.pair x.val y.val ∈ W)) :
    ∃ (θ : Ordinal.{u}) (e : Set.Iio θ → ZFSet.{u}),
      EnumeratesPredecessors A W θ e ∧ (∀ x ∈ A, ∃ i, e i = x) := by
  let R (x y : A) := ZFSet.pair x.val y.val ∈ W
  let : IsWellOrder A R := hW
  let shrink : A ≃ Shrink.{u} A := equivShrink A
  let r (x y : Shrink.{u} A) := R (shrink.symm x) (shrink.symm y)
  let : IsWellOrder (Shrink.{u} A) r := shrink.symm.injective.isWellOrder R
  let θ := Ordinal.type r
  let e (i : Set.Iio θ) := (shrink.symm (Ordinal.enum r i)).val
  have he (x : A) : ∃ i : Set.Iio θ, shrink.symm (Ordinal.enum r i) = x := by
    obtain ⟨i, hi⟩ := (Ordinal.enum r).surjective (shrink x)
    exact ⟨i, by rw [hi]; exact shrink.symm_apply_apply x⟩
  refine ⟨θ, e, ⟨fun i => (shrink.symm (Ordinal.enum r i)).property, ?_⟩, ?_⟩
  · intro i z hz
    obtain ⟨j, hj⟩ := he ⟨z, hz⟩
    have hjz : e j = z := congrArg Subtype.val hj
    constructor
    · intro h
      refine ⟨j, (Ordinal.enum_lt_enum (r := r)).1 ?_, hjz.symm⟩
      change ZFSet.pair (e j) (e i) ∈ W
      rwa [hjz]
    · rintro ⟨k, hk, rfl⟩
      exact (Ordinal.enum_lt_enum (r := r)).2 hk
  · intro x hx
    obtain ⟨i, hi⟩ := he ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

noncomputable def ordinalSquare (ρ : Ordinal.{u}) : ZFSet.{u} :=
  ρ.toZFSet.prod ρ.toZFSet

theorem square_mem_limit {ρ lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam) (hr : ρ < lam) :
    ordinalSquare ρ ∈ constructibleLevel lam := by
  let α := Order.succ ρ
  let β := Order.succ (Order.succ α)
  let d : constructibleLevel β := ⟨ρ.toZFSet,ordinal_mem_level.2
    ((Order.lt_succ _).trans ((Order.lt_succ _).trans (Order.lt_succ _)))⟩
  let φ : membershipLanguage.Formula (Option Unit) :=
    exF (exF (pairF (some (some none)) (some none) none ⊓
      (memF (some none) (some (some (some ()))) ⊓ memF none (some (some (some ()))))))
  have hm : ordinalSquare ρ ∈ constructibleLevel (Order.succ β) := by
    rw [level_succ]
    refine definable_of_finite ?_ φ (fun _ => d) ?_
    · intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 hz
      exact pair_mem_succ_succ ((ordinalElement (Order.lt_succ ρ) ⟨x,hx⟩).property)
        ((ordinalElement (Order.lt_succ ρ) ⟨y,hy⟩).property)
    · intro z
      simp only [φ,realize_exF,Language.Formula.realize_inf,realize_pairF (level_transitive β),
        realize_memF,Option.elim]
      constructor
      · intro hz
        obtain ⟨x,hx,y,hy,he⟩ := ZFSet.mem_prod.1 hz
        exact ⟨⟨x,(level_transitive β).mem_trans hx d.property⟩,
          ⟨y,(level_transitive β).mem_trans hy d.property⟩,he,hx,hy⟩
      · rintro ⟨x,y,h,hx,hy⟩
        exact ZFSet.mem_prod.2 ⟨_,hx,_,hy,h⟩
  exact level_mono (hlam.succ_lt (hlam.succ_lt (hlam.succ_lt (hlam.succ_lt hr)))).le hm

theorem pairCodes_of_local_prefixes {ρ lam θ : Ordinal.{u}} {W : ZFSet.{u}}
    (hlam : Order.IsSuccLimit lam) (hr : ρ < lam) (hlim : Order.IsSuccLimit ρ)
    (hW : W ∈ constructibleLevel lam) (hw : WellOrderGraph (ordinalSquare ρ) W)
    {e : Set.Iio θ → ZFSet.{u}} (he : EnumeratesPredecessors (ordinalSquare ρ) W θ e)
    (hs : ∀ x ∈ ordinalSquare ρ, ∃ i, e i = x) (hθ : θ ≤ ρ)
    (hm : ∀ i : Set.Iio θ, ∃ g ∈ constructibleLevel ρ,
      OrderedPrefix (ordinalSquare ρ) W (Order.succ i.val).toZFSet g) :
    ∃ P ∈ constructibleLevel lam, PairCodes ρ P := by
  let A := ordinalSquare ρ
  have hA := square_mem_limit hlam hr
  obtain ⟨τ,hτ,hp⟩ := local_tuple hlam
    (tuple3 ⟨A,hA⟩ ⟨W,hW⟩ ⟨ρ.toZFSet,ordinal_mem_level.2 hr⟩)
  have hρτ : ρ < τ := ordinal_mem_level.1 (hp 2)
  let s := constructibleLevel τ
  let p : Fin 3 → s := tuple3 ⟨A,hp 0⟩ ⟨W,hp 1⟩ ⟨ρ.toZFSet,hp 2⟩
  let P := relationGraph p orderLookupF
  have hline (x : ZFSet.{u}) (hx : x ∈ A) (y : ZFSet.{u}) (hy : y ∈ A) :
      x = y ∨ ZFSet.pair x y ∈ W ∨ ZFSet.pair y x ∈ W := by
    rcases hw.2 ⟨x,hx⟩ ⟨y,hy⟩ with h|h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr h
  have hir (x : ZFSet.{u}) (hx : x ∈ A) : ZFSet.pair x x ∉ W :=
    hw.1.irrefl.irrefl ⟨x,hx⟩
  refine ⟨P,level_mono (historyBound_lt hlam hτ).le (relationGraph_mem p orderLookupF),?_⟩
  intro a ha b hb
  have hab : ZFSet.pair a b ∈ A := ZFSet.pair_mem_prod.2 ⟨ha,hb⟩
  obtain ⟨i,hi⟩ := hs _ hab
  have hiρ : i.val < ρ := i.property.trans_le hθ
  let u : s := ⟨_,ordinal_mem_level.2 (hiρ.trans hρτ)⟩
  have hf (v : s) : ZFSet.pair u.val v.val ∈ P ↔ v.val = ZFSet.pair a b := by
    refine (pair_mem_relationGraph p orderLookupF u v).trans
      ((realize_orderLookupF (level_transitive τ) p u v).trans ?_)
    have hsu : (Order.succ i.val).toZFSet = insert u.val u.val := ordinal_succ_repr _
    have hu : Order.succ i.val ≤ θ := Order.succ_le_of_lt i.property
    constructor
    · rintro ⟨_,n,g,hn,hg,hv⟩
      rw [← hsu] at hn
      rw [hn] at hg
      exact (orderedPrefix_value he hu hline hir hg i.val (Order.lt_succ _) _ hv).trans hi
    · intro hv
      obtain ⟨g,hg,hord⟩ := hm i
      obtain ⟨z,hz,_⟩ := hord.1.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ i.val))
      have heq : z = v.val := (orderedPrefix_value he hu hline hir hord i.val
        (Order.lt_succ _) _ hz).trans (hi.trans hv.symm)
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 hiρ,
        ⟨_,ordinal_mem_level.2 ((hlim.succ_lt hiρ).trans hρτ)⟩,
        ⟨_,level_mono hρτ.le hg⟩,hsu,hord,heq ▸ hz⟩
  refine ⟨u.val,Ordinal.toZFSet_mem_toZFSet_iff.2 hiρ,fun x y => ⟨fun h => ?_,?_⟩⟩
  · have hxy := (ZFSet.pair_mem_prod.1 (ZFSet.mem_sep.1 h).1).2
    exact ZFSet.pair_inj.1 ((hf ⟨_,hxy⟩).1 h)
  · rintro ⟨rfl,rfl⟩
    exact (hf ⟨_,(level_transitive τ).mem_trans hab (hp 0)⟩).2 rfl

theorem contradict_cardinal_by_prefix {ρ lam η θ : Ordinal.{u}} {A W : ZFSet.{u}}
    (hlam : Order.IsSuccLimit lam) (hr : ρ < lam) (hr0 : 0 < ρ)
    (hc : IsCardinalAt lam ρ) (hη : η < ρ) (hs : IndexedBy lam η A)
    (hi : ∀ x ∈ A, ZFSet.pair x x ∉ W)
    {e : Set.Iio θ → ZFSet.{u}} (he : EnumeratesPredecessors A W θ e)
    (h : ρ ≤ θ) (hg : orderPrefixGraph e ρ h ∈ constructibleLevel lam) : False := by
  obtain ⟨f,hf,hfun,honto⟩ := hs
  let g := orderPrefixGraph e ρ h
  obtain ⟨τ,hτ,hp⟩ := local_tuple hlam
    (tuple3 ⟨f,hf⟩ ⟨g,hg⟩ ⟨ρ.toZFSet,ordinal_mem_level.2 hr⟩)
  have hrτ : ρ < τ := ordinal_mem_level.1 (hp 2)
  let s := constructibleLevel τ
  let p : Fin 2 → s := tuple2 ⟨f,hp 0⟩ ⟨g,hp 1⟩
  let φ : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
    exF (evalAtF (some (.inl 0)) (some (.inr 0)) none ⊓
      evalAtF (some (.inl 1)) (some (.inr 1)) none)
  have hφ (x z : s) : binaryRealize p φ x z ↔
      ∃ v : s, ZFSet.pair x.val v.val ∈ f ∧ ZFSet.pair z.val v.val ∈ g := by
    simp only [binaryRealize,φ,realize_exF,Language.Formula.realize_inf,realize_evalAtF
      (level_transitive τ)]
    rfl
  have hn (i j : Set.Iio θ) (hij : i.val < j.val) (h' : e i = e j) : False := by
    have hm := (he.2 j (e i) (he.1 i)).2 ⟨i,hij,rfl⟩
    exact hi _ (he.1 j) (h' ▸ hm)
  apply hc η hη
  refine indexed_from_formula hlam hτ (hη.trans hrτ) (hp 2)
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.2 hr0⟩ p φ ?_
  intro y hy
  obtain ⟨i,hir,rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
  let j : Set.Iio θ := ⟨i,hir.trans_le h⟩
  obtain ⟨x,hx,hxe⟩ := honto _ (he.1 j)
  have hj : e j ∈ s := (pair_components_in (level_transitive τ)
    ((level_transitive τ).mem_trans hxe (hp 0))).2
  let u := ordinalElement (hη.trans hrτ) ⟨x,hx⟩
  refine ⟨u,hx,fun z _ => ?_⟩
  rw [hφ]
  constructor
  · rintro ⟨v,hv,hz⟩
    have hve : v.val = e j := ExistsUnique.unique (hfun.2 _ hx) hv hxe
    obtain ⟨k,hk,hkv⟩ := (mem_orderPrefixGraph e h).1 hz
    let k' : Set.Iio θ := ⟨k.val,k.property.trans_le h⟩
    have hkj : e k' = e j := hkv.symm.trans hve
    rcases lt_trichotomy k.val i with h'|h'|h'
    · exact (hn k' j h' hkj).elim
    · exact hk.trans (congrArg Ordinal.toZFSet h')
    · exact (hn j k' h' hkj.symm).elim
  · intro hz
    exact ⟨⟨_,hj⟩,hxe,(mem_orderPrefixGraph e h).2 ⟨⟨i,hir⟩,hz,rfl⟩⟩

def SmallInitialBlocks (lam ρ : Ordinal.{u}) (W : ZFSet.{u}) : Prop :=
  ∀ y ∈ ordinalSquare ρ, ∃ D ∈ constructibleLevel ρ, ∃ R ∈ constructibleLevel ρ,
    D ⊆ ordinalSquare ρ ∧ (∀ z ∈ ordinalSquare ρ, z = y ∨ ZFSet.pair z y ∈ W → z ∈ D) ∧
    (∀ x ∈ D, ∀ z ∈ D, ZFSet.pair x z ∈ R ↔ ZFSet.pair x z ∈ W) ∧
    ∃ η < ρ, IndexedBy lam η D

theorem restrict_enumerates {A D W R : ZFSet.{u}} {θ : Ordinal.{u}} {e : Set.Iio θ → ZFSet.{u}}
    (he : EnumeratesPredecessors A W θ e) (i : Set.Iio θ)
    (hd : D ⊆ A) (hc : ∀ z ∈ A, z = e i ∨ ZFSet.pair z (e i) ∈ W → z ∈ D)
    (hr : ∀ x ∈ D, ∀ z ∈ D, ZFSet.pair x z ∈ R ↔ ZFSet.pair x z ∈ W) :
    ∃ f : Set.Iio (Order.succ i.val) → ZFSet.{u}, EnumeratesPredecessors D R _ f ∧
      EnumeratesPredecessors A W _ f := by
  have hs : Order.succ i.val ≤ θ := Order.succ_le_of_lt i.property
  let g : Set.Iio (Order.succ i.val) → Set.Iio θ := fun j => ⟨j.val,j.property.trans_le hs⟩
  let f := e ∘ g
  have hf (j) : f j ∈ D := by
    apply hc _ (he.1 _)
    rcases (Order.lt_succ_iff.1 (show j.val < Order.succ i.val from j.property)).lt_or_eq with h|h
    · exact Or.inr ((he.2 i _ (he.1 _)).2 ⟨g j,h,rfl⟩)
    · exact Or.inl (congrArg e (Subtype.ext h))
  have hA : EnumeratesPredecessors A W _ f := by
    refine ⟨fun j => he.1 _,fun j z hz => ?_⟩
    rw [show f j = e (g j) from rfl,he.2 _ _ hz]
    constructor
    · rintro ⟨k,hk,hz'⟩
      have hk' : k.val < j.val := hk
      exact ⟨⟨k.val,hk'.trans j.property⟩,hk',hz'⟩
    · rintro ⟨k,hk,hz'⟩
      exact ⟨g k,hk,hz'⟩
  exact ⟨f,⟨hf,fun j z hz => (hr _ hz _ (hf j)).trans (hA.2 j z (hd hz))⟩,hA⟩

def IsTailMap (a d r g : ZFSet.{u}) : Prop :=
  a ⊆ r ∧ ZFSet.IsFunc d r g ∧
  (∀ i ∈ d, ∀ z ∈ r, ZFSet.pair i z ∈ g →
    a ⊆ z ∧ ∀ w ∈ r, (w ∈ z ∧ w ∉ a) ↔ ∃ j ∈ i, ZFSet.pair j w ∈ g) ∧
  ∀ z ∈ r, z ∉ a → ∃ i ∈ d, ZFSet.pair i z ∈ g

noncomputable def tailMapF {P : Type} (a d r g : P) : membershipLanguage.Formula P :=
  let i : P ⊕ Fin 2 := .inr 0
  let z : P ⊕ Fin 2 := .inr 1
  let p (x : P) : P ⊕ Fin 2 := .inl x
  let predecessor := allF ((memF none (some (p r))).imp
    ((memF none (some z) ⊓ (memF none (some (p a))).not).iff
      (exF (memF none (some (some i)) ⊓ evalAtF (some (some (p g))) none (some none)))))
  subF a r ⊓ (funcF g d r ⊓
    ((((memF i (p d) ⊓ (memF z (p r) ⊓ evalAtF (p g) i z)).imp
      (subF (p a) z ⊓ predecessor)).iAlls (Fin 2)) ⊓
      (allF ((memF none (some r) ⊓ (memF none (some a)).not).imp
        (exF (memF none (some (some d)) ⊓ evalAtF (some (some g)) none (some none)))))))

theorem realize_tailMapF {P : Type} {s : ZFSet.{u}} (hs : s.IsTransitive)
    (v : P → s) (a d r g : P) :
    (tailMapF a d r g).Realize v ↔ IsTailMap (v a).val (v d).val (v r).val (v g).val := by
  simp only [tailMapF, IsTailMap, Language.Formula.realize_inf, realize_subF hs, realize_funcF hs,
    Language.Formula.realize_iAlls, Language.Formula.realize_imp, realize_allF, realize_exF,
    Language.Formula.realize_iff, realize_memF, realize_evalAtF hs, Language.Formula.realize_not,
    Sum.elim_inl, Sum.elim_inr, Option.elim]
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr ?_ ?_))
  · constructor
    · intro h i hi z hz hg
      let t : Fin 2 → s := tuple2 ⟨i, hs.mem_trans hi (v d).property⟩
        ⟨z, hs.mem_trans hz (v r).property⟩
      obtain ⟨hsub, hw⟩ := h t ⟨hi, hz, hg⟩
      refine ⟨hsub, fun w hwm => ?_⟩
      exact (hw ⟨w, hs.mem_trans hwm (v r).property⟩ hwm).trans
        ⟨fun ⟨j, hj, hg⟩ => ⟨j.val, hj, hg⟩,
          fun ⟨j, hj, hg⟩ => ⟨⟨j, hs.mem_trans hj (t 0).property⟩, hj, hg⟩⟩
    · intro h t ht
      obtain ⟨hsub, hw⟩ := h (t 0).val ht.1 (t 1).val ht.2.1 ht.2.2
      exact ⟨hsub, fun w hwm => (hw w.val hwm).trans
        ⟨fun ⟨j, hj, hg⟩ => ⟨⟨j, hs.mem_trans hj (t 0).property⟩, hj, hg⟩,
          fun ⟨j, hj, hg⟩ => ⟨j.val, hj, hg⟩⟩⟩
  · constructor
    · intro h z hz hza
      obtain ⟨i, hi, hg⟩ := h ⟨z, hs.mem_trans hz (v r).property⟩ ⟨hz, hza⟩
      exact ⟨i.val, hi, hg⟩
    · intro h z hz
      obtain ⟨i, hi, hg⟩ := h z.val hz.1 hz.2
      exact ⟨⟨i, hs.mem_trans hi (v d).property⟩, hi, hg⟩

noncomputable def addGraph (a b : Ordinal.{u}) : ZFSet.{u} :=
  orderPrefixGraph (fun i : Set.Iio b => (a + i.val).toZFSet) b le_rfl

theorem mem_addGraph (a b : Ordinal.{u}) (x y : ZFSet.{u}) :
    ZFSet.pair x y ∈ addGraph a b ↔
    ∃ i < b, x = i.toZFSet ∧ y = (a + i).toZFSet := by
  exact (mem_orderPrefixGraph (fun i : Set.Iio b => (a + i.val).toZFSet) le_rfl).trans
    ⟨fun ⟨i, hx, hy⟩ => ⟨i.val, i.property, hx, hy⟩,
      fun ⟨i, hi, hx, hy⟩ => ⟨⟨i, hi⟩, hx, hy⟩⟩

theorem ordinal_toZFSet_subset {a b : Ordinal.{u}} :
    a.toZFSet ⊆ b.toZFSet ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hn
    exact (lt_irrefl b) (Ordinal.toZFSet_mem_toZFSet_iff.1
      (h (Ordinal.toZFSet_mem_toZFSet_iff.2 hn)))
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (hi.trans_le h)

theorem add_lower (a b : Ordinal.{u}) : a ≤ a + b := by
  simpa only [add_zero] using add_le_add_right (zero_le : 0 ≤ b) a

theorem add_upper (a b : Ordinal.{u}) : b ≤ a + b := by
  simpa only [zero_add] using add_le_add_left (zero_le : 0 ≤ a) b

theorem ordinal_in_add_interval {a b y : Ordinal.{u}} (ha : a ≤ y) (hy : y < a + b) :
    ∃ i < b, y = a + i := by
  have he := Ordinal.add_sub_cancel_of_le ha
  have hsum : a + (y - a) < a + b := by rwa [he]
  exact ⟨y - a, (add_lt_add_iff_left a).1 hsum, he.symm⟩

theorem addGraph_spec (a b : Ordinal.{u}) :
    IsTailMap a.toZFSet b.toZFSet (a + b).toZFSet (addGraph a b) := by
  refine ⟨ordinal_toZFSet_subset.2 (add_lower a b), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hp
    exact ZFSet.pair_mem_prod.2 ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 i.property,
      Ordinal.toZFSet_mem_toZFSet_iff.2 (add_lt_add_right i.property a)⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    refine ⟨(a + i).toZFSet, (mem_addGraph a b _ _).2 ⟨i, hi, rfl, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨j, _, hj, rfl⟩ := (mem_addGraph a b _ _).1 hy
    rw [Ordinal.toZFSet_injective hj]
  · intro i _ z _ h
    obtain ⟨j, hj, rfl, rfl⟩ := (mem_addGraph a b _ _).1 h
    refine ⟨ordinal_toZFSet_subset.2 (add_lower a j), ?_⟩
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hw
    constructor
    · rintro ⟨hkj, hka⟩
      have hak : a ≤ k := le_of_not_gt (fun h => hka (Ordinal.toZFSet_mem_toZFSet_iff.2 h))
      obtain ⟨i, hij, rfl⟩ := ordinal_in_add_interval hak (Ordinal.toZFSet_mem_toZFSet_iff.1 hkj)
      exact ⟨i.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hij,
        (mem_addGraph a b _ _).2 ⟨i, hij.trans hj, rfl, rfl⟩⟩
    · rintro ⟨i, hi, hg⟩
      obtain ⟨l, _, rfl, he⟩ := (mem_addGraph a b _ _).1 hg
      rw [he]
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.2
        (add_lt_add_right (Ordinal.toZFSet_mem_toZFSet_iff.1 hi) a), fun ha =>
        (not_lt_of_ge (add_lower a l)) (Ordinal.toZFSet_mem_toZFSet_iff.1 ha)⟩
  · intro z hz hza
    obtain ⟨k, hk, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
    have hak : a ≤ k := le_of_not_gt (fun h => hza (Ordinal.toZFSet_mem_toZFSet_iff.2 h))
    obtain ⟨i, hi, rfl⟩ := ordinal_in_add_interval hak hk
    exact ⟨i.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hi,
      (mem_addGraph a b _ _).2 ⟨i, hi, rfl, rfl⟩⟩

theorem tailMap_value {a b c : Ordinal.{u}} {g : ZFSet.{u}}
    (hg : IsTailMap a.toZFSet b.toZFSet c.toZFSet g) :
    ∀ i : Ordinal.{u}, i < b → ∀ y, ZFSet.pair i.toZFSet y ∈ g → y = (a + i).toZFSet := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi y hiy
    have hix := Ordinal.toZFSet_mem_toZFSet_iff.2 hi
    have hy := (ZFSet.pair_mem_prod.1 (hg.2.1.1 hiy)).2
    obtain ⟨k, hk, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    have H := hg.2.2.1 _ hix _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hk) hiy
    have hak := ordinal_toZFSet_subset.1 H.1
    apply congrArg Ordinal.toZFSet
    rcases lt_trichotomy k (a + i) with hlt | he | hlt
    · obtain ⟨j, hj, hjk⟩ := ordinal_in_add_interval hak hlt
      obtain ⟨z, hz, _⟩ := hg.2.1.2 j.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.2 (hj.trans hi))
      rw [ih j hj (hj.trans hi) z hz, ← hjk] at hz
      have hpred := (H.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hk)).2
        ⟨j.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 hj, hz⟩
      exact False.elim (lt_irrefl k (Ordinal.toZFSet_mem_toZFSet_iff.1 hpred.1))
    · exact he
    · have hna : (a + i).toZFSet ∉ a.toZFSet := fun h =>
        (not_lt_of_ge (add_lower a i)) (Ordinal.toZFSet_mem_toZFSet_iff.1 h)
      obtain ⟨j, hj, hg⟩ := (H.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 (hlt.trans hk))).1
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 hlt, hna⟩
      obtain ⟨l, hl, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hj
      have he := Ordinal.toZFSet_injective (ih l hl (hl.trans hi) _ hg)
      exact ((add_lt_add_right hl a).ne he.symm).elim

theorem tailMap_endpoint {a b c : Ordinal.{u}} {g : ZFSet.{u}}
    (hg : IsTailMap a.toZFSet b.toZFSet c.toZFSet g) : c = a + b := by
  rcases lt_trichotomy c (a + b) with hlt | he | hlt
  · obtain ⟨i, hi, hic⟩ := ordinal_in_add_interval (ordinal_toZFSet_subset.1 hg.1) hlt
    obtain ⟨z, hz, _⟩ := hg.2.1.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hi)
    have hm := (ZFSet.pair_mem_prod.1 (hg.2.1.1 hz)).2
    rw [tailMap_value hg i hi z hz, ← hic] at hm
    exact (lt_irrefl c (Ordinal.toZFSet_mem_toZFSet_iff.1 hm)).elim
  · exact he
  · have hna : (a + b).toZFSet ∉ a.toZFSet := fun h =>
      (not_lt_of_ge (add_lower a b)) (Ordinal.toZFSet_mem_toZFSet_iff.1 h)
    obtain ⟨x, hx, hgx⟩ := hg.2.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 hlt) hna
    obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    have he := Ordinal.toZFSet_injective (tailMap_value hg i hi _ hgx)
    exact ((add_lt_add_right hi a).ne he.symm).elim

theorem addGraph_zero (a : Ordinal.{u}) : addGraph a 0 = ∅ :=
  orderPrefixGraph_zero _

theorem addGraph_succ (a b : Ordinal.{u}) :
    addGraph a (Order.succ b) = insert (ZFSet.pair b.toZFSet (a + b).toZFSet) (addGraph a b) := by
  unfold addGraph
  rw [orderPrefixGraph_succ]
  rfl

noncomputable def tailLookupF : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
  memF (.inr 0) (.inl 1) ⊓ (memF (.inr 1) (.inl 2) ⊓
    exF (tailMapF (some (.inl 0)) (some (.inr 0)) (some (.inr 1)) none))

theorem realize_tailLookupF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (p : Fin 3 → s) (x y : s) :
    binaryRealize p tailLookupF x y ↔ x.val ∈ (p 1).val ∧ y.val ∈ (p 2).val ∧
      ∃ g : s, IsTailMap (p 0).val x.val y.val g.val := by
  simp only [binaryRealize, tailLookupF, Language.Formula.realize_inf, realize_memF,
    realize_exF, realize_tailMapF hs, Sum.elim_inl, Sum.elim_inr, Option.elim]
  rfl

set_option maxHeartbeats 1000000 in
theorem addGraph_mem (a b : Ordinal.{u}) :
    addGraph a b ∈ constructibleLevel (orderBound (a + b)) := by
  induction b using Ordinal.limitRecOn with
  | zero =>
    rw [addGraph_zero]
    exact empty_mem_level_of_pos (zero_le.trans_lt (Order.lt_succ _))
  | add_one b ih =>
    change addGraph a (Order.succ b) ∈ constructibleLevel (orderBound (a + Order.succ b))
    rw [addGraph_succ, add_ordinal_succ]
    have hx : b.toZFSet ∈ constructibleLevel (Order.succ (a + b)) :=
      ordinal_mem_level.2 ((add_upper a b).trans_lt (Order.lt_succ _))
    have hy : (a + b).toZFSet ∈ constructibleLevel (Order.succ (a + b)) :=
      ordinal_mem_level.2 (Order.lt_succ _)
    exact insert_mem_next (level_mono (Order.le_succ _) (pair_mem_succ_succ hx hy)) ih
  | limit b hb ih =>
    let δ := a + b
    let τ := Order.succ δ
    let s := constructibleLevel τ
    have hδ : Order.IsSuccLimit δ := Ordinal.isSuccLimit_add a hb
    have ha : a < τ := (add_lower a b).trans_lt (Order.lt_succ δ)
    have hbt : b < τ := (add_upper a b).trans_lt (Order.lt_succ δ)
    let p : Fin 3 → s := tuple3 ⟨a.toZFSet, ordinal_mem_level.2 ha⟩
      ⟨b.toZFSet, ordinal_mem_level.2 hbt⟩ ⟨δ.toZFSet, ordinal_mem_level.2 (Order.lt_succ δ)⟩
    have he : relationGraph p tailLookupF = addGraph a b := by
      ext w
      constructor
      · intro hw
        obtain ⟨_, env, rfl, henv⟩ := ZFSet.mem_sep.1 hw
        have htu : tuple2 (env 0) (env 1) = env := by funext i; fin_cases i <;> rfl
        have hbin : binaryRealize p tailLookupF (env 0) (env 1) := by
          unfold binaryRealize
          rwa [htu]
        obtain ⟨hx, hy, g, hg⟩ := (realize_tailLookupF (level_transitive τ) p _ _).1 hbin
        change (env 0).val ∈ b.toZFSet at hx
        change (env 1).val ∈ δ.toZFSet at hy
        obtain ⟨i, hi, hxi⟩ := Ordinal.mem_toZFSet_iff.1 hx
        obtain ⟨j, hj, hyj⟩ := Ordinal.mem_toZFSet_iff.1 hy
        change IsTailMap a.toZFSet (env 0).val (env 1).val g.val at hg
        rw [← hxi, ← hyj] at hg
        exact (mem_addGraph a b _ _).2 ⟨i, hi, hxi.symm,
          hyj.symm.trans (congrArg Ordinal.toZFSet (tailMap_endpoint hg))⟩
      · intro hw
        obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hw
        have hi : i.val < b := i.property
        have haid : a + i.val < δ := add_lt_add_right hi a
        let x : s := ⟨i.val.toZFSet, ordinal_mem_level.2 (hi.trans hbt)⟩
        let y : s := ⟨(a + i.val).toZFSet, ordinal_mem_level.2 (haid.trans (Order.lt_succ δ))⟩
        have hg : addGraph a i.val ∈ s :=
          level_mono ((orderBound_lt hδ haid).le.trans (Order.le_succ δ)) (ih i.val hi)
        exact (pair_mem_relationGraph p tailLookupF x y).2
          ((realize_tailLookupF (level_transitive τ) p x y).2
            ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 hi, Ordinal.toZFSet_mem_toZFSet_iff.2 haid,
              ⟨_, hg⟩, addGraph_spec a i.val⟩)
    exact he ▸ relationGraph_mem p tailLookupF

theorem addGraph_mem_limit {lam a b : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hab : a + b < lam) : addGraph a b ∈ constructibleLevel lam :=
  level_mono (orderBound_lt hlam hab).le (addGraph_mem a b)

/-
For each pair restrict the enumeration to an initial block containing
it. If index ρ occurred, the preceding ρ entries in that block could
be recovered in L_lam. Its small index set would then map onto ρ.
Hence every entry has index below ρ, and its own prefix lies in L_ρ.
-/

theorem pairCodes_of_blocks {ρ lam : Ordinal.{u}} {W : ZFSet.{u}}
    (hlam : Order.IsSuccLimit lam) (hr : ρ < lam) (hlim : Order.IsSuccLimit ρ)
    (hcard : IsCardinalAt lam ρ)
    (hadd : ∀ σ < ρ, ∀ β < ρ, σ + β < ρ)
    (hab : ∀ σ < ρ, σ + ρ ≤ ρ)
    (hW : W ∈ constructibleLevel lam) (hw : WellOrderGraph (ordinalSquare ρ) W)
    (hsmall : SmallInitialBlocks lam ρ W) :
    ∃ P ∈ constructibleLevel lam, PairCodes ρ P := by
  obtain ⟨θ,e,he,hs⟩ := wellOrder_enumeratesPredecessors _ _ hw.toIsWellOrder
  have hlocal (i : Set.Iio θ) :
      ∃ (σ : Ordinal.{u}) (_ : σ < ρ) (D R : ZFSet.{u}) (η : Ordinal.{u}),
      η < ρ ∧ IndexedBy lam η D ∧ (∀ x ∈ D, ZFSet.pair x x ∉ R) ∧
      ∃ f : Set.Iio (Order.succ i.val) → ZFSet.{u},
        EnumeratesPredecessors D R _ f ∧ EnumeratesPredecessors (ordinalSquare ρ) W _ f ∧
        ∀ β (hβ : β ≤ Order.succ i.val),
          orderPrefixGraph f β hβ ∈ constructibleLevel (orderBound (σ + β)) := by
    obtain ⟨D,hD,R,hR,hd,hc,h',η,hη,hη'⟩ := hsmall _ (he.1 i)
    obtain ⟨σ,hσ,hp⟩ := local_tuple hlim (tuple2 ⟨D,hD⟩ ⟨R,hR⟩)
    obtain ⟨f,hf,hf'⟩ := restrict_enumerates he i hd hc h'
    have hir (x : ZFSet.{u}) (hx : x ∈ D) : ZFSet.pair x x ∉ R := fun hx' =>
      hw.1.irrefl.irrefl ⟨x,hd hx⟩ ((h' x hx x hx).1 hx')
    refine ⟨σ,hσ,D,R,η,hη,hη',hir,f,hf,hf',?_⟩
    apply orderPrefixGraph_mem (A := D) (W := R) (hp 0) (hp 1) _ hir hf
    intro x hx y hy
    rcases hw.2 ⟨x,hd hx⟩ ⟨y,hd hy⟩ with h|h|h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl ((h' x hx y hy).2 h))
    · exact Or.inr (Or.inr ((h' y hy x hx).2 h))
  have hθ : θ ≤ ρ := by
    by_contra! h
    obtain ⟨σ,hσ,D,R,η,hη,hη',hir,f,hf,_,hm⟩ := hlocal ⟨ρ,h⟩
    have hle : ρ ≤ Order.succ ρ := Order.le_succ _
    exact contradict_cardinal_by_prefix hlam hr hlim.bot_lt hcard hη hη' hir hf hle
      (level_mono (orderBound_lt hlam ((hab σ hσ).trans_lt hr)).le (hm ρ hle))
  apply pairCodes_of_local_prefixes hlam hr hlim hW hw he hs hθ
  intro i
  obtain ⟨σ,hσ,D,R,η,hη,hη',hir,f,hf,hf',hm⟩ := hlocal i
  have hi := hlim.succ_lt (show i.val < ρ from i.property.trans_le hθ)
  exact ⟨_,level_mono (orderBound_lt hlim (hadd σ hσ _ hi)).le (hm _ le_rfl),
    orderPrefixGraph_spec hf' le_rfl⟩

private theorem index_finite_square {lam ρ : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hr : ρ < lam) (hω : Ordinal.omega0 ≤ ρ) (n : ℕ) :
    ∃ η < ρ, IndexedBy lam η (ordinalSquare n) := by
  classical
  let A := ordinalSquare (n : Ordinal.{u})
  let B := Fin n × Fin n
  let m := Fintype.card B
  let e : B ≃ Fin m := Fintype.equivFin B
  let v (i : Fin m) := ZFSet.pair (assignmentKey.{u} (e.symm i).1)
    (assignmentKey.{u} (e.symm i).2)
  have hv (i : Fin m) : v i ∈ A := ZFSet.pair_mem_prod.2
    ⟨mem_finite_ordinal_iff.2 ⟨_,rfl⟩, mem_finite_ordinal_iff.2 ⟨_,rfl⟩⟩
  have hn : (n : Ordinal.{u}) < lam := (Ordinal.natCast_lt_omega0 n).trans_le (hω.trans hr.le)
  obtain ⟨τ,hτ,ha⟩ := local_member hlam (square_mem_limit hlam hn)
  let a : Fin m → constructibleLevel τ :=
    fun i => ⟨v i,(level_transitive τ).mem_trans (hv i) ha⟩
  have hm : (m : Ordinal.{u}) < ρ := (Ordinal.natCast_lt_omega0 m).trans_le hω
  refine ⟨m,hm,tupleGraph assignmentKey a,
    level_mono (historyBound_lt hlam (max_lt (hm.trans hr) hτ)).le (assignmentGraph_mem a),
    ⟨?_,(assignmentGraph_iff_func.2 ⟨a,rfl⟩).2⟩,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨mem_finite_ordinal_iff.2 ⟨i,rfl⟩,hv i⟩
  · intro y hy
    obtain ⟨x,hx,z,hz,rfl⟩ := ZFSet.mem_prod.1 hy
    obtain ⟨i,rfl⟩ := mem_finite_ordinal_iff.1 hx
    obtain ⟨j,rfl⟩ := mem_finite_ordinal_iff.1 hz
    refine ⟨_,mem_finite_ordinal_iff.2 ⟨e (i,j),rfl⟩,
      (pair_mem_tupleGraph (assignmentKey_injective _) a _ _).2 ?_⟩
    simp only [a,v,Equiv.symm_apply_apply]

/-
For infinite δ use the least ordinal admitting an internal surjection
onto δ. Minimality makes this an internal cardinal. We can thus use
the induction hypothesis on the cardinal and map both coordinates
forward to enumerate the square of δ.
-/

private theorem cardinal_cover {lam δ : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hd : δ < lam) (hω : Ordinal.omega0 ≤ δ) :
    ∃ κ ≤ δ, Ordinal.omega0 ≤ κ ∧ IsCardinalAt lam κ ∧ OrdinalOntoAt lam κ δ := by
  have h0 := Ordinal.omega0_pos.trans_le hω
  let S := {κ | OrdinalOntoAt lam κ δ}
  obtain ⟨κ,hκ,hmin⟩ := Ordinal.lt_wf.has_min S ⟨δ,ordinal_truncation hlam hd le_rfl h0⟩
  have hle : κ ≤ δ := le_of_not_gt (hmin δ (ordinal_truncation hlam hd le_rfl h0))
  have hκδ : OrdinalOntoAt lam κ δ := hκ
  obtain ⟨_,_,hf,hs⟩ := hκ
  refine ⟨κ,hle,Ordinal.aleph0_le_card.1
    ((Ordinal.aleph0_le_card.2 hω).trans (card_le_of_graph hf hs)),?_,hκδ⟩
  intro ξ hξ he
  exact hmin ξ (ordinal_onto_compose hlam (hξ.trans_le hle |>.trans hd) (hle.trans_lt hd)
    hd h0 he hκδ) hξ

private noncomputable def squareImageF : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
  unpackPairF (.inr 1) (exF (exF
    (readsPairF (some (some (.inl (.inl 0)))) (some (some (.inl (.inr 0)))) (some none) none ⊓
     (evalAtF (some (some (.inl (.inl 1)))) (some none) (some (some (.inr 0))) ⊓
      evalAtF (some (some (.inl (.inl 1)))) none (some (some (.inr 1)))))))

private theorem realize_squareImageF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (p : Fin 2 → s) (x z : s) :
    binaryRealize p squareImageF x z ↔ ∃ a b : s, z.val = ZFSet.pair a.val b.val ∧
      ∃ u v : s, ZFSet.pair x.val (ZFSet.pair u.val v.val) ∈ (p 0).val ∧
        ZFSet.pair u.val a.val ∈ (p 1).val ∧ ZFSet.pair v.val b.val ∈ (p 1).val := by
  simp only [binaryRealize,squareImageF,realize_unpackPairF hs,realize_exF,
    Language.Formula.realize_inf,realize_readsPairF hs,realize_evalAtF hs]
  rfl

private theorem index_square_image {lam κ δ : Ordinal.{u}} {P : ZFSet.{u}}
    (hlam : Order.IsSuccLimit lam) (hk : κ < lam) (hd : δ < lam) (h0 : 0 < δ)
    (hP : P ∈ constructibleLevel lam) (hp : PairCodes κ P)
    (hs : OrdinalOntoAt lam κ δ) : IndexedBy lam κ (ordinalSquare δ) := by
  obtain ⟨g,hg,hf,ho⟩ := hs
  let A := ordinalSquare δ
  let ps : Fin 4 → constructibleLevel lam :=
    Fin.cons ⟨P,hP⟩ (tuple3 ⟨g,hg⟩ ⟨κ.toZFSet,ordinal_mem_level.2 hk⟩
      ⟨A,square_mem_limit hlam hd⟩)
  obtain ⟨τ,hτ,ht⟩ := local_tuple hlam ps
  have hkτ : κ < τ := ordinal_mem_level.1 (ht 2)
  let s := constructibleLevel τ
  let p : Fin 2 → s := tuple2 ⟨P,ht 0⟩ ⟨g,ht 1⟩
  have hz : (0 : Ordinal.{u}).toZFSet ∈ δ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.2 h0
  refine indexed_from_formula hlam hτ hkτ (ht 3) ⟨_,ZFSet.pair_mem_prod.2 ⟨hz,hz⟩⟩
    p squareImageF ?_
  intro y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := ZFSet.mem_prod.1 hy
  obtain ⟨u,hu,hua⟩ := ho a ha
  obtain ⟨v,hv,hvb⟩ := ho b hb
  obtain ⟨i,hi,hi'⟩ := hp u hu v hv
  let x := ordinalElement hkτ ⟨i,hi⟩
  refine ⟨x,hi,fun z _ => ?_⟩
  rw [realize_squareImageF (level_transitive τ)]
  constructor
  · rintro ⟨a',b',he,u',v',hp',hg',hg''⟩
    obtain ⟨hu',hv'⟩ := (hi' u'.val v'.val).1 hp'
    change ZFSet.pair u'.val a'.val ∈ g at hg'
    change ZFSet.pair v'.val b'.val ∈ g at hg''
    rw [hu'] at hg'
    rw [hv'] at hg''
    exact he.trans (ZFSet.pair_inj.2 ⟨ExistsUnique.unique (hf.2 _ hu) hg' hua,
      ExistsUnique.unique (hf.2 _ hv) hg'' hvb⟩)
  · intro he
    obtain ⟨ha',hb'⟩ := pair_components_in (level_transitive τ)
      (show ZFSet.pair a b ∈ s from he ▸ z.property)
    exact ⟨⟨_,ha'⟩,⟨_,hb'⟩,he,ordinalElement hkτ ⟨_,hu⟩,ordinalElement hkτ ⟨_,hv⟩,
      (hi' _ _).2 ⟨rfl,rfl⟩,hua,hvb⟩

private def SquareLt (a b c d : Ordinal.{u}) : Prop :=
  max a b < max c d ∨ max a b = max c d ∧ (a < c ∨ a = c ∧ b < d)

private def maxLtF {I : Type} (a b c d : I) : membershipLanguage.Formula I :=
  (memF a c ⊓ memF b c) ⊔ (memF a d ⊓ memF b d)

private def squareLtF {I : Type} (a b c d : I) : membershipLanguage.Formula I :=
  maxLtF a b c d ⊔ (((maxLtF a b c d).not ⊓ (maxLtF c d a b).not) ⊓
    (memF a c ⊔ (eqF a c ⊓ memF b d)))

private theorem realize_squareLtF {I : Type} {s : ZFSet.{u}} (v : I → s) (i j k l : I)
    {a b c d : Ordinal.{u}} (hi : (v i).val = a.toZFSet) (hj : (v j).val = b.toZFSet)
    (hk : (v k).val = c.toZFSet) (hl : (v l).val = d.toZFSet) :
    (squareLtF i j k l).Realize v ↔ SquareLt a b c d := by
  have hm (x y z w : Ordinal.{u}) :
      (x < z ∧ y < z ∨ x < w ∧ y < w) ↔ max x y < max z w := by
    rw [lt_max_iff,max_lt_iff,max_lt_iff]
  simp only [squareLtF,maxLtF,Language.Formula.realize_sup,Language.Formula.realize_inf,
    Language.Formula.realize_not,realize_memF,realize_eqF,Subtype.ext_iff,hi,hj,hk,hl,
    Ordinal.toZFSet_mem_toZFSet_iff,Ordinal.toZFSet_injective.eq_iff,hm,not_lt,SquareLt]
  exact or_congr Iff.rfl (and_congr
    ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩ Iff.rfl)

private noncomputable def squareOrderF : membershipLanguage.Formula (Empty ⊕ Fin 2) :=
  unpackPairF (.inr 0) (unpackPairF (.inl (.inr 1))
    (squareLtF (.inl (.inr 0)) (.inl (.inr 1)) (.inr 0) (.inr 1)))

private theorem realize_squareOrderF {s : ZFSet.{u}} (hs : s.IsTransitive)
    (p : Empty → s) (x y : s) {a b c d : Ordinal.{u}}
    (hx : x.val = ZFSet.pair a.toZFSet b.toZFSet)
    (hy : y.val = ZFSet.pair c.toZFSet d.toZFSet) :
    binaryRealize p squareOrderF x y ↔ SquareLt a b c d := by
  simp only [binaryRealize,squareOrderF,realize_unpackPairF hs,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨i,j,hij,k,l,hkl,h⟩
    obtain ⟨hi,hj⟩ := ZFSet.pair_inj.1 (hij.symm.trans hx)
    obtain ⟨hk,hl⟩ := ZFSet.pair_inj.1 (hkl.symm.trans hy)
    exact (realize_squareLtF _ _ _ _ _ hi hj hk hl).1 h
  · intro h
    obtain ⟨ha,hb⟩ := pair_components_in hs (show ZFSet.pair a.toZFSet b.toZFSet ∈ s from hx ▸ x.property)
    obtain ⟨hc,hd⟩ := pair_components_in hs (show ZFSet.pair c.toZFSet d.toZFSet ∈ s from hy ▸ y.property)
    refine ⟨⟨_,ha⟩,⟨_,hb⟩,hx,⟨_,hc⟩,⟨_,hd⟩,hy,?_⟩
    apply (realize_squareLtF _ _ _ _ _ (a := a) (b := b) (c := c) (d := d) rfl rfl rfl rfl).2
    exact h

private def SquareComparison (ρ : Ordinal.{u}) (W : ZFSet.{u}) : Prop :=
  ∀ a < ρ, ∀ b < ρ, ∀ c < ρ, ∀ d < ρ,
    ZFSet.pair (ZFSet.pair a.toZFSet b.toZFSet) (ZFSet.pair c.toZFSet d.toZFSet) ∈ W ↔
      SquareLt a b c d

private theorem square_comparison_mem {ρ lam : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (hr : ρ < lam) :
    ∃ W ∈ constructibleLevel lam, SquareComparison ρ W := by
  obtain ⟨τ,hτ,hA⟩ := local_member hlam (square_mem_limit hlam hr)
  let p : Empty → constructibleLevel τ := Empty.elim
  refine ⟨relationGraph p squareOrderF,level_mono (historyBound_lt hlam hτ).le
    (relationGraph_mem p squareOrderF),?_⟩
  have hpair {a b : Ordinal.{u}} (ha : a < ρ) (hb : b < ρ) :
      ZFSet.pair a.toZFSet b.toZFSet ∈ constructibleLevel τ :=
    (level_transitive τ).mem_trans (ZFSet.pair_mem_prod.2
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 ha,Ordinal.toZFSet_mem_toZFSet_iff.2 hb⟩) hA
  intro a ha b hb c hc d hd
  exact (pair_mem_relationGraph p squareOrderF ⟨_,hpair ha hb⟩ ⟨_,hpair hc hd⟩).trans
    (realize_squareOrderF (level_transitive τ) p _ _ rfl rfl)

private theorem square_coords {ρ : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ ordinalSquare ρ) :
    ∃ a < ρ, ∃ b < ρ, x = ZFSet.pair a.toZFSet b.toZFSet := by
  obtain ⟨u,hu,v,hv,rfl⟩ := ZFSet.mem_prod.1 hx
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.1 hu
  obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.1 hv
  exact ⟨a,ha,b,hb,rfl⟩

private theorem square_well_order {ρ : Ordinal.{u}} {W : ZFSet.{u}}
    (hw : SquareComparison ρ W) : WellOrderGraph (ordinalSquare ρ) W := by
  classical
  let A := ordinalSquare ρ
  choose a ha b hb he using (fun x : A => square_coords x.property)
  let key (x : A) := toLex (max (a x) (b x),toLex (a x,b x))
  have hrel (x y : A) : ZFSet.pair x.val y.val ∈ W ↔ key x < key y := by
    rw [he x,he y,hw _ (ha x) _ (hb x) _ (ha y) _ (hb y)]
    simp only [key,Prod.Lex.lt_iff,ofLex_toLex,SquareLt]
  refine ⟨(InvImage.wf key wellFounded_lt).mono (fun x y h => (hrel x y).1 h),?_⟩
  intro x y
  rcases lt_trichotomy (key x) (key y) with h|h|h
  · exact Or.inr (Or.inl ((hrel x y).2 h))
  · have hab : (a x,b x) = (a y,b y) := congrArg (fun k => ofLex (ofLex k).2) h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hab
    left
    apply Subtype.ext
    rw [he x,he y,h₁,h₂]
  · exact Or.inr (Or.inr ((hrel y x).2 h))

private def SmallSquares (lam ρ : Ordinal.{u}) : Prop :=
  ∀ δ < ρ, 0 < δ → ∃ η < ρ, IndexedBy lam η (ordinalSquare δ)

private theorem initial_square_blocks {lam ρ : Ordinal.{u}} {W : ZFSet.{u}}
    (hlim : Order.IsSuccLimit ρ) (hw : SquareComparison ρ W) (hs : SmallSquares lam ρ) :
    SmallInitialBlocks lam ρ W := by
  intro y hy
  obtain ⟨c,hc,d,hd,rfl⟩ := square_coords hy
  let δ := Order.succ (max c d)
  have hδ : δ < ρ := hlim.succ_lt (max_lt hc hd)
  have h0 : 0 < δ := (zero_le : 0 ≤ max c d).trans_lt (Order.lt_succ _)
  obtain ⟨R,hR,hr⟩ := square_comparison_mem hlim hδ
  refine ⟨_,square_mem_limit hlim hδ,R,hR,?_,?_,?_,hs δ hδ h0⟩
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := square_coords hz
    exact ZFSet.pair_mem_prod.2 ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 (ha.trans hδ),
      Ordinal.toZFSet_mem_toZFSet_iff.2 (hb.trans hδ)⟩
  · intro z hz h
    obtain ⟨a,ha,b,hb,rfl⟩ := square_coords hz
    have hm : max a b ≤ max c d := by
      rcases h with h|h
      · obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 h
        rw [Ordinal.toZFSet_injective h₁,Ordinal.toZFSet_injective h₂]
      · rcases (hw _ ha _ hb _ hc _ hd).1 h with h|h
        · exact h.le
        · exact h.1.le
    exact ZFSet.pair_mem_prod.2 ⟨Ordinal.toZFSet_mem_toZFSet_iff.2
      (Order.lt_succ_iff.2 ((le_max_left _ _).trans hm)),Ordinal.toZFSet_mem_toZFSet_iff.2
      (Order.lt_succ_iff.2 ((le_max_right _ _).trans hm))⟩
  · intro x hx z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := square_coords hx
    obtain ⟨i,hi,j,hj,rfl⟩ := square_coords hz
    exact (hr _ ha _ hb _ hi _ hj).trans
      (hw _ (ha.trans hδ) _ (hb.trans hδ) _ (hi.trans hδ) _ (hj.trans hδ)).symm

/-
If a and b are below ρ but a + b reaches ρ, two rows of a smaller
square suffice to cover ρ. The first row covers a and the second
covers the tail starting at a via the graph of ordinal addition.
-/

private def twoRowsF : membershipLanguage.Formula (Fin 4 ⊕ Fin 2) :=
  readsPairF (.inl 0) (.inr 0) (.inl 2) (.inr 1) ⊔
    exF (readsPairF (some (.inl 0)) (some (.inr 0)) (some (.inl 3)) none ⊓
      evalAtF (some (.inl 1)) none (some (.inr 1)))

private theorem realize_twoRowsF {s : ZFSet.{u}} (hs : s.IsTransitive) (p : Fin 4 → s)
    (i z : s) {t x : ZFSet.{u}} (hx : x ∈ s)
    (hf : ∀ u v, ZFSet.pair i.val (ZFSet.pair u v) ∈ (p 0).val ↔ u = t ∧ v = x) :
    binaryRealize p twoRowsF i z ↔
      ((p 2).val = t ∧ z.val = x) ∨ ((p 3).val = t ∧ ZFSet.pair x z.val ∈ (p 1).val) := by
  simp only [binaryRealize,twoRowsF,Language.Formula.realize_sup,realize_exF,
    Language.Formula.realize_inf,realize_readsPairF hs,realize_evalAtF hs]
  change (ZFSet.pair i.val (ZFSet.pair (p 2).val z.val) ∈ (p 0).val ∨
    ∃ y : s, ZFSet.pair i.val (ZFSet.pair (p 3).val y.val) ∈ (p 0).val ∧
      ZFSet.pair y.val z.val ∈ (p 1).val) ↔ _
  refine or_congr (hf _ _) ⟨?_,?_⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨h₁,h₂⟩ := (hf _ _).1 hy
    exact ⟨h₁,h₂ ▸ h⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨x,hx⟩,(hf _ _).2 ⟨h₁,rfl⟩,h₂⟩

set_option maxHeartbeats 1000000 in
private theorem small_square_add {lam ρ : Ordinal.{u}} (hlam : Order.IsSuccLimit lam)
    (hr : ρ < lam) (hlim : Order.IsSuccLimit ρ) (hω : Ordinal.omega0 ≤ ρ)
    (hcard : IsCardinalAt lam ρ) (hs : SmallSquares lam ρ) :
    ∀ a < ρ, ∀ b < ρ, a + b < ρ := by
  intro a ha b hb
  by_contra! h
  let c := ρ - a
  have he : a + c = ρ := Ordinal.add_sub_cancel_of_le ha.le
  have hc : c < ρ := ((add_le_add_iff_left a).1 (he.le.trans h)).trans_lt hb
  have h₁ : 1 < ρ := Ordinal.one_lt_omega0.trans_le hω
  let δ := max (Order.succ 1) (max a c)
  have hδ : δ < ρ := max_lt (hlim.succ_lt h₁) (max_lt ha hc)
  have h1 : 1 < δ := (Order.lt_succ _).trans_le (le_max_left _ _)
  have h0 : 0 < δ := zero_lt_one.trans h1
  have had : a ≤ δ := (le_max_left a c).trans (le_max_right _ _)
  have hcd : c ≤ δ := (le_max_right a c).trans (le_max_right _ _)
  obtain ⟨η,hη,f,hf,hfun,ho⟩ := hs δ hδ h0
  let g := addGraph a c
  have hg : g ∈ constructibleLevel lam := addGraph_mem_limit hlam (he.trans_lt hr)
  have ht := addGraph_spec a c
  rw [he] at ht
  obtain ⟨τ,hτ,hp⟩ := local_tuple hlam
    (tuple3 ⟨f,hf⟩ ⟨g,hg⟩ ⟨ρ.toZFSet,ordinal_mem_level.2 hr⟩)
  have hrτ : ρ < τ := ordinal_mem_level.1 (hp 2)
  let s := constructibleLevel τ
  let o := (0 : Ordinal.{u}).toZFSet
  let e := (1 : Ordinal.{u}).toZFSet
  have hoe : o ≠ e := fun h => zero_ne_one (Ordinal.toZFSet_injective h)
  let p : Fin 4 → s := Fin.cons ⟨f,hp 0⟩ (tuple3 ⟨g,hp 1⟩
    ⟨o,ordinal_mem_level.2 (hlim.bot_lt.trans hrτ)⟩ ⟨e,ordinal_mem_level.2 (h₁.trans hrτ)⟩)
  have get (t x : ZFSet.{u}) (htd : t ∈ δ.toZFSet) (hxd : x ∈ δ.toZFSet) :
      ∃ i : s, i.val ∈ η.toZFSet ∧ ∀ z : s, binaryRealize p twoRowsF i z ↔
        (o = t ∧ z.val = x) ∨ (e = t ∧ ZFSet.pair x z.val ∈ g) := by
    obtain ⟨i,hi,hix⟩ := ho _ (ZFSet.pair_mem_prod.2 ⟨htd,hxd⟩)
    let j := ordinalElement (hη.trans hrτ) ⟨_,hi⟩
    refine ⟨j,hi,fun z => realize_twoRowsF (level_transitive τ) p j z
      (ordinalElement (hδ.trans hrτ) ⟨_,hxd⟩).property ?_⟩
    intro u v
    exact ⟨fun h => ZFSet.pair_inj.1 (ExistsUnique.unique (hfun.2 _ hi) h hix),
      by rintro ⟨rfl,rfl⟩; exact hix⟩
  apply hcard η hη
  refine indexed_from_formula hlam hτ (hη.trans hrτ) (hp 2)
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.2 hlim.bot_lt⟩ p twoRowsF ?_
  intro y hy
  by_cases ha' : y ∈ a.toZFSet
  · obtain ⟨i,hi,hi'⟩ := get o y (Ordinal.toZFSet_mem_toZFSet_iff.2 h0)
      (ordinal_toZFSet_subset.2 had ha')
    refine ⟨i,hi,fun z _ => ?_⟩
    simp only [hi',hoe.symm,eq_self,true_and,false_and,or_false]
  · obtain ⟨x,hx,hxy⟩ := ht.2.2.2 y hy ha'
    obtain ⟨i,hi,hi'⟩ := get e x (Ordinal.toZFSet_mem_toZFSet_iff.2 h1)
      (ordinal_toZFSet_subset.2 hcd hx)
    refine ⟨i,hi,fun z _ => ?_⟩
    simp only [hi',hoe,eq_self,true_and,false_and,false_or]
    exact ⟨fun h => ExistsUnique.unique (ht.2.1.2 _ hx) h hxy,fun hz => hz.symm ▸ hxy⟩

private theorem internal_pairing {lam : Ordinal.{u}} (hlam : Order.IsSuccLimit lam) :
    InternalPairing lam := by
  intro ρ
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    intro hr hω hc
    have hlim : Order.IsSuccLimit ρ := by
      rcases hω.lt_or_eq with h|rfl
      · exact limit_of_succ_cardinal hlam hr h hc
      · exact Ordinal.isSuccLimit_omega0
    have hs : SmallSquares lam ρ := by
      intro δ hd h0
      rcases lt_or_ge δ Ordinal.omega0 with h|h
      · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
        exact index_finite_square hlam hr hω n
      · obtain ⟨κ,hk,hkω,hck,hg⟩ := cardinal_cover hlam (hd.trans hr) h
        have hkr := hk.trans_lt hd
        obtain ⟨P,hP,hp⟩ := ih κ hkr (hkr.trans hr) hkω hck
        exact ⟨κ,hkr,index_square_image hlam (hkr.trans hr) (hd.trans hr) h0 hP hp hg⟩
    have hadd := small_square_add hlam hr hlim hω hc hs
    have hab (σ : Ordinal.{u}) (hσ : σ < ρ) : σ + ρ ≤ ρ :=
      (Ordinal.add_le_iff_of_isSuccLimit hlim).2 (fun β hb => (hadd σ hσ β hb).le)
    obtain ⟨W,hW,hw⟩ := square_comparison_mem hlam hr
    exact pairCodes_of_blocks hlam hr hlim hc hadd hab hW (square_well_order hw)
      (initial_square_blocks hlim hw hs)

/-
Combine pairing with the names to index earlier levels, and choose
the first surjection in the ordered pool for each nonzero ordinal
below μ. These uniform enumerations supply the graph bound.
-/

private theorem witnesses_of_successor_cardinal (lam μ : Ordinal.{u})
    (hlam : Order.IsSuccLimit lam) (hlt : μ < lam)
    (hω : Ordinal.omega0 < μ) (hμ : Order.IsSuccLimit μ)
    (hcard : IsSuccessorCardinalAt lam μ) : BoundedWitnesses μ := by
  obtain ⟨κ, hκ, hκcard, hmax⟩ := hcard.2
  have hpoint := successor_cardinal_pointwise_surjections hlam hlt hκ hmax
  have hi := name_indexing_of_pairing hlam (hω.trans hlt) (internal_pairing hlam)
  obtain ⟨hsurj, U, hU, W, hWlam, hW, hlinear, hpool⟩ :=
    witness_data_of_indexing lam κ μ hi
      (fun α => rawHistory_mem uniform_defStep (Order.succ α))
      hlam hlt hω hcard.1 hκ hκcard hpoint
  have hindex := indices_of_level_surjections hlam hμ hlt hω hsurj
  obtain ⟨E, hElam, hE⟩ :=
    uniform_enumerations_of_ordered_pool hlam hμ.bot_lt hlt hκ hU hWlam hW hlinear hpool
  exact witnesses_of_internal_data hlam hμ hlt (sequence_of_uniform_Def hlam hlt uniform_defStep) hindex
    (regular_of_uniform_enumerations hlam hμ hlt hcard.1 hκ hindex hElam hE)

private theorem models_of_bounded_witnesses {μ : Ordinal.{u}}
    (hω : Ordinal.omega0 < μ) (hμ : Order.IsSuccLimit μ) (hw : BoundedWitnesses μ) :
    ModelsZFMinus (constructibleLevel μ) where
  extensionality a b h :=
    Subtype.ext (ext_in ((level_transitive μ) _ a.property)
      ((level_transitive μ) _ b.property) h)
  emptySet :=
    ⟨⟨∅, empty_mem_level_of_pos (Ordinal.omega0_pos.trans hω)⟩,
      fun x => ZFSet.notMem_empty x.val⟩
  pairing a b := by
    refine ⟨⟨{a.val, b.val}, pair_mem_level hμ a.property b.property⟩, ?_⟩
    intro x
    simp only [ZFSet.mem_pair, Subtype.ext_iff]
  union a := by
    refine ⟨⟨a.val.sUnion, union_mem_level hμ a.property⟩, ?_⟩
    intro x
    change x.val ∈ a.val.sUnion ↔ ∃ y : constructibleLevel μ, y.val ∈ a.val ∧ x.val ∈ y.val
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hy, hx⟩ => ⟨⟨y, (level_transitive μ).mem_trans hy a.property⟩, hy, hx⟩,
      fun ⟨y, hy, hx⟩ => ⟨y.val, hy, hx⟩⟩
  infinity := level_infinity hω
  foundation := level_foundation
  separation := level_separation hμ hw
  replacement := level_replacement hμ hw

private theorem constructible_successor_cardinal_models (lam μ : Ordinal.{u})
    (hlam : Order.IsSuccLimit lam) (hlt : μ < lam) (hω : Ordinal.omega0 ≤ μ)
    (hcard : IsSuccessorCardinalAt lam μ) : ModelsZFMinus (constructibleLevel μ) := by
  have hω' := omega_lt_of_succ_cardinal hω hcard
  have hμ := limit_of_succ_cardinal hlam hlt hω' hcard.1
  exact models_of_bounded_witnesses hω' hμ
    (witnesses_of_successor_cardinal lam μ hlam hlt hω' hμ hcard)

end OMA.Mo332427

theorem OMA.solution : type_of% @OMA.S_mo_332427.main :=
  OMA.Mo332427.constructible_successor_cardinal_models
