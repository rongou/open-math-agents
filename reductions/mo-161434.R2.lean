import OMAStatements.S_mo_161434
import Mathlib.Data.Finset.Max
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.WithBot

import Mathlib.Topology.Order.Compact
import Mathlib.Order.PiLex
import Mathlib.Topology.Constructions

-- Reduction mo-161434.R2 of Do all linear orders in this class have computable copies?
-- Credit: @shalunov
-- Source: https://mathoverflow.net/questions/161434
-- Split the branch-space representation from the computable presentation of jumps.
-- This route uses cuts of the split-node order, which make no demand for a uniform
-- computable listing of the tree's isolated paths.
namespace OMA.R_mo_161434_R2

open Set OMA.S_mo_161434

private theorem exprLex {a b : ℕ → Bool} :
    LexLess a b ↔ toLex a < toLex b := by
  change (∃ n, (∀ i < n, a i = b i) ∧ a n = false ∧ b n = true) ↔
    ∃ n, (∀ i < n, a i = b i) ∧ a n < b n
  simp only [Bool.lt_iff]

private theorem clopenPrefixTest (n : ℕ) (s : Set (Fin n → Bool)) :
    IsClopen {p : ℕ → Bool | (fun i : Fin n => p i.val) ∈ s} := by
  have hc : Continuous (fun p : ℕ → Bool => fun i : Fin n => p i) :=
    continuous_pi (fun i => continuous_apply (i : ℕ))
  exact ⟨(isClosed_discrete s).preimage hc, (isOpen_discrete s).preimage hc⟩

private theorem closedPathSpace (T : Set (List Bool)) : IsClosed {p | IsPath T p} := by
  change IsClosed {p : ℕ → Bool | ∀ n : ℕ, List.ofFn (fun i : Fin n => p i) ∈ T}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => (clopenPrefixTest n {b | List.ofFn b ∈ T}).1

private theorem clopenExtends (w : List Bool) :
    IsClopen {q : ℕ → Bool | Extends q w} :=
  clopenPrefixTest w.length {b | ∀ i : Fin w.length, w[i] = b i}

private theorem openBelow (p : ℕ → Bool) : IsOpen {q | LexLess q p} := by
  change IsOpen {q : ℕ → Bool | ∃ n, (∀ i < n, q i = p i) ∧ q n = false ∧ p n = true}
  rw [Set.ofPred_exists]
  apply isOpen_iUnion
  intro n
  let B : Set (Fin (n+1) → Bool) := {b | (∀ i : Fin n, b i.castSucc = p i) ∧ b (Fin.last n) = false ∧ p n = true}
  convert (clopenPrefixTest (n+1) B).2 using 1
  ext q
  change ((∀ i < n, q i = p i) ∧ _) ↔ ((∀ i : Fin n, q i = p i) ∧ _)
  simp only [Fin.forall_iff, Fin.val_last]

private theorem openAbove (p : ℕ → Bool) : IsOpen {q | LexLess p q} := by
  change IsOpen {q : ℕ → Bool | ∃ n, (∀ i < n, p i = q i) ∧ p n = false ∧ q n = true}
  rw [Set.ofPred_exists]
  apply isOpen_iUnion
  intro n
  let B : Set (Fin (n+1) → Bool) := {b | (∀ i : Fin n, p i = b i.castSucc) ∧ p n = false ∧ b (Fin.last n) = true}
  convert (clopenPrefixTest (n+1) B).2 using 1
  ext q
  change ((∀ i < n, p i = q i) ∧ _) ↔ ((∀ i : Fin n, p i = q i) ∧ _)
  simp only [Fin.forall_iff, Fin.val_last]

/-- Prefix isolation in a binary path space has an intrinsic order characterization. -/
private theorem pathIsolatedIffSides {T : Set (List Bool)}
    (p : {p // IsPath T p}) :
    IsIsolatedPath T p.val ↔
      ((∀ q : {q // IsPath T q}, ¬ LexLess q.val p.val) ∨
        ∃ a : {q // IsPath T q}, LexLess a.val p.val ∧
          ∀ q : {q // IsPath T q}, LexLess q.val p.val → ¬ LexLess a.val q.val) ∧
      ((∀ q : {q // IsPath T q}, ¬ LexLess p.val q.val) ∨
        ∃ b : {q // IsPath T q}, LexLess p.val b.val ∧
          ∀ q : {q // IsPath T q}, LexLess p.val q.val → ¬ LexLess q.val b.val) := by
  classical
  let P := {q // IsPath T q}
  let lin : LinearOrder P := LinearOrder.lift' (fun q : P => toLex q.val)
    (fun _ _ h => Subtype.ext (congrArg ofLex h))
  letI : LinearOrder P := lin
  letI : PartialOrder P := lin.toPartialOrder
  letI : Preorder P := lin.toPreorder
  letI : LT P := lin.toLT
  letI : LE P := lin.toLE
  have equivLT (q r : P) : LexLess q.val r.val ↔ q < r := by
    change LexLess q.val r.val ↔ toLex q.val < toLex r.val
    exact exprLex
  constructor
  · rintro ⟨_, w, hpw, only⟩
    let pp : P := p
    letI : CompactSpace P := isCompact_iff_compactSpace.mp (closedPathSpace T).isCompact
    have clBelow (q : P) : IsClosed (Iic q) := by
      rw [← compl_Ioi]
      apply IsOpen.isClosed_compl
      convert (openAbove q.val).preimage (continuous_subtype_val (p := fun r => IsPath T r)) using 1
      ext r; exact (equivLT q r).symm
    have clAbove (q : P) : IsClosed (Ici q) := by
      rw [← compl_Iio]
      apply IsOpen.isClosed_compl
      convert (openBelow q.val).preimage (continuous_subtype_val (p := fun r => IsPath T r)) using 1
      ext r; exact (equivLT r q).symm
    letI : ClosedIciTopology P := ⟨clAbove⟩
    letI : ClosedIicTopology P := ⟨clBelow⟩
    have uniq : {q : P | Extends q.val w} = {pp} := by
      ext q
      change Extends q.val w ↔ q = p
      exact ⟨fun h => Subtype.ext (only q.val q.property h), fun h => h ▸ hpw⟩
    have singleton : IsOpen ({pp} : Set P) := by
      rw [← uniq]
      exact (clopenExtends w).2.preimage continuous_subtype_val
    have co : IsClosed ({pp}ᶜ : Set P) := singleton.isClosed_compl
    constructor
    · by_cases hs : (Iio pp : Set P).Nonempty
      · right
        have compact : IsCompact (Iio pp : Set P) := by
          have hset : (Iio pp : Set P) = Iic pp ∩ {pp}ᶜ := by
            ext x
            change x < pp ↔ x ≤ pp ∧ x ≠ pp
            exact lt_iff_le_and_ne
          rw [hset]
          exact ((clBelow p).inter co).isCompact
        obtain ⟨a, ha, hg⟩ := compact.exists_isGreatest hs
        exact ⟨a, (equivLT a p).mpr ha, fun q h h' =>
          (not_lt_of_ge (hg ((equivLT q p).mp h))) ((equivLT a q).mp h')⟩
      · exact Or.inl fun q h => hs ⟨q, (equivLT q p).mp h⟩
    · by_cases hs : (Ioi pp : Set P).Nonempty
      · right
        have compact : IsCompact (Ioi pp : Set P) := by
          have hset : (Ioi pp : Set P) = Ici pp ∩ {pp}ᶜ := by
            ext x
            change pp < x ↔ pp ≤ x ∧ x ≠ pp
            exact lt_iff_le_and_ne.trans (and_congr_right fun _ => ne_comm)
          rw [hset]
          exact ((clAbove p).inter co).isCompact
        obtain ⟨b, hb, hl⟩ := compact.exists_isLeast hs
        exact ⟨b, (equivLT p b).mpr hb, fun q h h' =>
          (not_lt_of_ge (hl ((equivLT p q).mp h))) ((equivLT q b).mp h')⟩
      · exact Or.inl fun q h => hs ⟨q, (equivLT p q).mp h⟩
  · rintro ⟨left, right⟩
    have L : ∃ n : ℕ, ∀ q : P, (∀ i < n, q.val i = p.val i) → ¬ LexLess q.val p.val := by
      rcases left with bot | ⟨a, ⟨j, prev, ha, hp⟩, top⟩
      · exact ⟨0, fun q _ => bot q⟩
      · refine ⟨j+1, fun q agree h => top q h ⟨j, ?_, ha, ?_⟩⟩
        · exact fun i hi => (prev i hi).trans (agree i (Nat.lt_succ_of_lt hi)).symm
        · exact (agree j (Nat.lt_succ_self j)).trans hp
    have R : ∃ n : ℕ, ∀ q : P, (∀ i < n, q.val i = p.val i) → ¬ LexLess p.val q.val := by
      rcases right with top | ⟨b, ⟨j, prev, hp, hb⟩, bot⟩
      · exact ⟨0, fun q _ => top q⟩
      · refine ⟨j+1, fun q agree h => bot q h ⟨j, ?_, ?_, hb⟩⟩
        · exact fun i hi => (agree i (Nat.lt_succ_of_lt hi)).trans (prev i hi)
        · exact (agree j (Nat.lt_succ_self j)).trans hp
    obtain ⟨l, hl⟩ := L
    obtain ⟨r, hr⟩ := R
    let k := max l r
    let w := List.ofFn (fun i : Fin k => p.val i)
    have epoch : Extends p.val w := by simp [Extends, w]
    refine ⟨p.property, w, epoch, ?_⟩
    intro s hs hsw
    let q : P := ⟨s, hs⟩
    have agree : ∀ i < k, q.val i = p.val i := by
      intro i hi
      have hiw : i < w.length := by simpa [w] using hi
      exact (hsw ⟨i, hiw⟩).symm.trans (epoch ⟨i,hiw⟩)
    have hlo := hl q (fun i hi => agree i (lt_of_lt_of_le hi (le_max_left l r)))
    have hhi := hr q (fun i hi => agree i (lt_of_lt_of_le hi (le_max_right l r)))
    have same : q = (p : P) := le_antisymm (le_of_not_gt (hhi ∘ (equivLT p q).mpr))
      (le_of_not_gt (hlo ∘ (equivLT q p).mpr))
    exact congrArg (fun a : P => a.val) same

/-- A lower cut and its complement have endpoints precisely when their common
boundary is an adjacent pair. Empty sides use the formal bottom or top. -/
private theorem jumps_of_endpoints {α : Type} [LinearOrder α] :
    ∃ e : {s : Set α // IsLowerSet s ∧
        (s = ∅ ∨ ∃ a, IsGreatest s a) ∧ (sᶜ = ∅ ∨ ∃ b, IsLeast sᶜ b)} ≃
      {lr : WithBot α × WithTop α //
        ∀ x : α, (x : WithBot α) ≤ lr.1 ↔ ¬ lr.2 ≤ (x : WithTop α)},
      ∀ c d, c.val ⊂ d.val ↔ (e c).val.1 < (e d).val.1 := by
  classical
  let J := {lr : WithBot α × WithTop α //
    ∀ x : α, (x : WithBot α) ≤ lr.1 ↔ ¬ lr.2 ≤ (x : WithTop α)}
  let C := {s : Set α // IsLowerSet s ∧
    (s = ∅ ∨ ∃ a, IsGreatest s a) ∧ (sᶜ = ∅ ∨ ∃ b, IsLeast sᶜ b)}
  let seg (l : WithBot α) : Set α := {x | (x : WithBot α) ≤ l}
  have lo (l : WithBot α) : seg l = ∅ ∨ ∃ a, IsGreatest (seg l) a := by
    induction l using WithBot.recBotCoe with
    | bot => exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun x => WithBot.not_coe_le_bot x))
    | coe a =>
      exact Or.inr ⟨a, (show (a : WithBot α) ≤ (a : WithBot α) from le_rfl), fun _ hx => WithBot.coe_le_coe.mp hx⟩
  have hi (r : WithTop α) :
      {x : α | r ≤ (x : WithTop α)} = ∅ ∨ ∃ b, IsLeast {x : α | r ≤ (x : WithTop α)} b := by
    induction r using WithTop.recTopCoe with
    | top => exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun x => WithTop.not_top_le_coe x))
    | coe a =>
      exact Or.inr ⟨a, (show (a : WithTop α) ≤ (a : WithTop α) from le_rfl), fun _ hx => WithTop.coe_le_coe.mp hx⟩
  have hupper (j : J) : (seg j.val.1)ᶜ = {x : α | j.val.2 ≤ (x : WithTop α)} := by
    ext x
    change (¬ (x : WithBot α) ≤ j.val.1) ↔ j.val.2 ≤ (x : WithTop α)
    simpa using not_congr (j.property x)
  let f (j : J) : C := ⟨seg j.val.1, fun _ _ h hx => (WithBot.coe_le_coe.mpr h).trans hx,
    lo _, hupper j ▸ hi j.val.2⟩
  have botLE {a b : WithBot α} (h : ∀ x : α, (x : WithBot α) ≤ a → (x : WithBot α) ≤ b) : a ≤ b := by
    induction a using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe x => exact h x le_rfl
  have topLE {a b : WithTop α} (h : ∀ x : α, b ≤ (x : WithTop α) → a ≤ (x : WithTop α)) : a ≤ b := by
    induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe x => exact h x le_rfl
  have hinj : Function.Injective f := by
    intro a b h
    have eq : seg a.val.1 = seg b.val.1 := congrArg Subtype.val h
    have left : a.val.1 = b.val.1 :=
      le_antisymm (botLE (fun x => (Set.ext_iff.mp eq x).1)) (botLE (fun x => (Set.ext_iff.mp eq x).2))
    have right : a.val.2 = b.val.2 := by
      have iffR (x : α) : a.val.2 ≤ x ↔ b.val.2 ≤ x := by
        have h := (a.property x).symm.trans ((Set.ext_iff.mp eq x).trans (b.property x))
        simpa using not_congr h
      exact le_antisymm (topLE (fun x => (iffR x).2)) (topLE (fun x => (iffR x).1))
    exact Subtype.ext (Prod.ext left right)
  have hsurj : Function.Surjective f := by
    rintro ⟨s, low, hleft, hright⟩
    obtain ⟨l, hl⟩ : ∃ l : WithBot α, s = seg l := by
      rcases hleft with rfl | ⟨a, ha, hmax⟩
      · exact ⟨⊥, Set.ext (fun x => (iff_false_intro (WithBot.not_coe_le_bot x)).symm)⟩
      · exact ⟨a, Set.ext (fun _ => ⟨fun hx => WithBot.coe_le_coe.mpr (hmax hx),
          fun hx => low (WithBot.coe_le_coe.mp hx) ha⟩)⟩
    obtain ⟨r, hr⟩ : ∃ r : WithTop α, ∀ x : α, x ∈ sᶜ ↔ r ≤ (x : WithTop α) := by
      rcases hright with h | ⟨a, ha, hmin⟩
      · refine ⟨⊤, fun x => ?_⟩
        rw [h]
        simp
      · exact ⟨a, fun _ => ⟨fun hx => WithTop.coe_le_coe.mpr (hmin hx),
          fun hx hs => ha (low (WithTop.coe_le_coe.mp hx) hs)⟩⟩
    have sep (x : α) : (x : WithBot α) ≤ l ↔ ¬ r ≤ (x : WithTop α) := by
      change x ∈ seg l ↔ _
      rw [← hl, ← hr]
      simp
    exact ⟨⟨(l,r),sep⟩,Subtype.ext hl.symm⟩
  let g := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨g.symm, ?_⟩
  intro c d
  have sub (a b : C) : a.val ⊆ b.val ↔ (g.symm a).val.1 ≤ (g.symm b).val.1 := by
    have he (u : C) : seg (g.symm u).val.1 = u.val :=
      congrArg Subtype.val (g.apply_symm_apply u)
    rw [← he a, ← he b]
    exact ⟨fun h => botLE (fun _ hx => h hx),
      fun h _ hx => le_trans hx h⟩
  change (c.val ⊆ d.val ∧ ¬ d.val ⊆ c.val) ↔ _
  rw [sub c d, sub d c, lt_iff_le_not_ge]

private theorem left_gap_equiv {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (e : α ≃ β) (he : ∀ a b, r a b ↔ s (e a) (e b)) (x : α) :
    ((∀ a, ¬ r a x) ∨ ∃ a, r a x ∧ ∀ b, r b x → ¬ r a b) ↔
    ((∀ a, ¬ s a (e x)) ∨ ∃ a, s a (e x) ∧ ∀ b, s b (e x) → ¬ s a b) := by
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · left
      intro y
      obtain ⟨u, rfl⟩ := e.surjective y
      exact mt (he u x).mpr (h u)
    · refine Or.inr ⟨e a, (he a x).mp ha, ?_⟩
      intro y
      obtain ⟨u, rfl⟩ := e.surjective y
      exact fun hh => mt (he a u).mpr (h u ((he u x).mpr hh))
  · rintro (h | ⟨y, hy, h⟩)
    · exact Or.inl (fun a => mt (he a x).mp (h (e a)))
    · obtain ⟨a,rfl⟩ := e.surjective y
      exact Or.inr ⟨a, (he a x).mpr hy, fun b hb => mt (he a b).mp (h (e b) ((he b x).mp hb))⟩

/-- A cut with an immediate predecessor is principal. The empty cut
accounts for the minimum of the cut order. -/
private theorem left_gap_cut {α : Type} [LinearOrder α] (c : {s : Set α // IsLowerSet s}) :
    ((∀ a : {s : Set α // IsLowerSet s}, ¬ a.val ⊂ c.val) ∨
      ∃ a : {s : Set α // IsLowerSet s}, a.val ⊂ c.val ∧
        ∀ b : {s : Set α // IsLowerSet s}, b.val ⊂ c.val → ¬ a.val ⊂ b.val) ↔
    (c.val = ∅ ∨ ∃ x, IsGreatest c.val x) := by
  classical
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · left
      by_contra ne
      exact h ⟨∅, isLowerSet_empty⟩ ⟨empty_subset _, fun hsub => ne (subset_empty_iff.mp hsub)⟩
    · obtain ⟨x, hxc, hxa⟩ := Set.not_subset.mp ha.2
      have suba : a.val ⊆ Iic x := by
        intro z hz
        by_contra hn
        exact hxa (a.property (le_of_not_ge hn) hz)
      have subc : Iic x ⊆ c.val := fun _ hz => c.property hz hxc
      have str : a.val ⊂ Iic x := ⟨suba, fun hb => hxa (hb le_rfl)⟩
      have csub : c.val ⊆ Iic x := by
        by_contra hn
        exact h ⟨Iic x, isLowerSet_Iic x⟩ ⟨subc, hn⟩ str
      exact Or.inr ⟨x, hxc, csub⟩
  · rintro (hc | ⟨x, hx, hmax⟩)
    · exact Or.inl (fun a ha => ha.2 (hc ▸ empty_subset a.val))
    · right
      have low : Iio x ⊆ c.val := fun _ hz => c.property (le_of_lt hz) hx
      refine ⟨⟨Iio x, isLowerSet_Iio x⟩, ⟨low, fun hh => lt_irrefl x (hh hx)⟩, ?_⟩
      intro b hb
      suffices b.val ⊆ Iio x from fun bad => bad.2 this
      intro z hz
      apply lt_of_le_of_ne (hmax (hb.1 hz))
      rintro rfl
      exact hb.2 (fun w hw => b.property (hmax hw) hz)

/-- Taking complements reverses cuts and exchanges the upper and lower endpoint tests. -/
private theorem cut_gap_endpoints {α : Type} [LinearOrder α] (c : {s : Set α // IsLowerSet s}) :
    (((∀ a : {s : Set α // IsLowerSet s}, ¬ a.val ⊂ c.val) ∨
      ∃ a : {s : Set α // IsLowerSet s}, a.val ⊂ c.val ∧
        ∀ b : {s : Set α // IsLowerSet s}, b.val ⊂ c.val → ¬ a.val ⊂ b.val) ∧
    ((∀ a : {s : Set α // IsLowerSet s}, ¬ c.val ⊂ a.val) ∨
      ∃ a : {s : Set α // IsLowerSet s}, c.val ⊂ a.val ∧
        ∀ b : {s : Set α // IsLowerSet s}, c.val ⊂ b.val → ¬ b.val ⊂ a.val)) ↔
    (c.val = ∅ ∨ ∃ x, IsGreatest c.val x) ∧ (c.valᶜ = ∅ ∨ ∃ y, IsLeast c.valᶜ y) := by
  let C := {s : Set α // IsLowerSet s}
  let U := {s : Set αᵒᵈ // IsLowerSet s}
  let opp : C ≃ U := {
    toFun := fun a => ⟨a.valᶜ, fun _ _ h hx hy => hx (a.property h hy)⟩
    invFun := fun a => ⟨a.valᶜ, fun _ _ h hx hy => hx (a.property h hy)⟩
    left_inv := fun a => Subtype.ext (compl_compl a.val)
    right_inv := fun a => Subtype.ext (compl_compl a.val) }
  have hrev (a b : C) : b.val ⊂ a.val ↔ (opp a).val ⊂ (opp b).val := by
    change (b.val ⊆ a.val ∧ ¬ a.val ⊆ b.val) ↔ (a.valᶜ ⊆ b.valᶜ ∧ ¬ b.valᶜ ⊆ a.valᶜ)
    simp
  exact and_congr (left_gap_cut c) ((left_gap_equiv (r := fun a b : C => b.val ⊂ a.val) (s := fun a b : U => a.val ⊂ b.val) opp hrev c).trans (left_gap_cut (α := αᵒᵈ) (opp c)))

/-- Represent the entire branch order by the cuts of its computable split-node
order. The computability of each cut is individual; no uniform list of cuts
or isolated branches is required. -/
def H1 : Prop := ∀ T : Set (List Bool), IsPAC T → (∃ p, IsPath T p) →
    ∃ (I : Set ℕ) (ord : LinearOrder I), letI := ord
      letI : PartialOrder I := ord.toPartialOrder
      letI : Preorder I := ord.toPreorder
      letI : LT I := ord.toLT
      letI : LE I := ord.toLE
      ∃ R : ℕ × ℕ → Prop,
        ComputablePred (fun n => n ∈ I) ∧ ComputablePred R ∧
        (∀ a b : I, a < b ↔ R (a.val, b.val)) ∧
        (∀ c : Set I, IsLowerSet c → ∃ A : Set ℕ,
          ComputablePred (fun n => n ∈ A) ∧ ∀ x : I, x ∈ c ↔ x.val ∈ A) ∧
        ∃ e : {p : ℕ → Bool // IsPath T p} ≃ {c : Set I // IsLowerSet c},
          ∀ p q, LexLess p.val q.val ↔ (e p).val ⊂ (e q).val

/-- Find a computable presentation for the jumps of an effectively presented
linear order all of whose cuts are computable. The displayed condition says
every ground element is on exactly one side of the two stated endpoints. -/
def H2 : Prop := ∀ (I : Set ℕ) [ord : LinearOrder I] (R : ℕ × ℕ → Prop),
    letI : PartialOrder I := ord.toPartialOrder
    letI : Preorder I := ord.toPreorder
    letI : LT I := ord.toLT
    letI : LE I := ord.toLE
    ComputablePred (fun n => n ∈ I) → ComputablePred R →
    (∀ a b : I, a < b ↔ R (a.val, b.val)) →
    (∀ c : Set I, IsLowerSet c → ∃ A : Set ℕ,
      ComputablePred (fun n => n ∈ A) ∧ ∀ x : I, x ∈ c ↔ x.val ∈ A) →
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop),
      ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ f : {lr : WithBot I × WithTop I //
        ∀ x : I, (x : WithBot I) ≤ lr.1 ↔ ¬ lr.2 ≤ (x : WithTop I)} ≃ D,
        ∀ a b, a.val.1 < b.val.1 ↔ r ((f a).val, (f b).val)

theorem main : H1 → H2 → type_of% @OMA.S_mo_161434.main := by
  intro h1 h2 T pac
  classical
  by_cases ht : ∃ p, IsPath T p
  · obtain ⟨I, ord, R, hI, hR, ordR, cuts, e, he⟩ := h1 T pac ht
    letI : LinearOrder I := ord
    letI : PartialOrder I := ord.toPartialOrder
    letI : Preorder I := ord.toPreorder
    letI : LT I := ord.toLT
    letI : LE I := ord.toLE
    obtain ⟨D, r, hD, hr, f, hf⟩ := h2 I R hI hR ordR cuts
    obtain ⟨j, hj⟩ := jumps_of_endpoints (α := I)
    let P := {p : ℕ → Bool // IsPath T p}
    let iso := fun p : P => IsIsolatedPath T p.val
    let good := fun c : {s : Set I // IsLowerSet s} =>
      (c.val = ∅ ∨ ∃ x, IsGreatest c.val x) ∧ (c.valᶜ = ∅ ∨ ∃ y, IsLeast c.valᶜ y)
    have detects (p : P) : iso p ↔ good (e p) := by
      have right := left_gap_equiv (r := fun a b : P => LexLess b.val a.val)
        (s := fun c d : {s : Set I // IsLowerSet s} => d.val ⊂ c.val) e (fun a b => he b a) p
      exact (pathIsolatedIffSides p).trans
        ((and_congr (left_gap_equiv (r := fun a b : P => LexLess a.val b.val)
          (s := fun c d : {s : Set I // IsLowerSet s} => c.val ⊂ d.val) e he p) right).trans (cut_gap_endpoints (α := I) (e p)))
    let a : {p : ℕ → Bool // IsIsolatedPath T p} ≃ {p : P // iso p} := {
      toFun := fun p => ⟨⟨p.val,p.property.1⟩,p.property⟩
      invFun := fun p => ⟨p.val.val,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let b := e.subtypeEquiv detects
    let c : {z : {s : Set I // IsLowerSet s} // good z} ≃
        {s : Set I // IsLowerSet s ∧ (s = ∅ ∨ ∃ x, IsGreatest s x) ∧
          (sᶜ = ∅ ∨ ∃ y, IsLeast sᶜ y)} := {
      toFun := fun z => ⟨z.val.val,z.val.property,z.property⟩
      invFun := fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    refine ⟨D,r,hD,hr, (((a.trans b).trans c).trans j).trans f, ?_⟩
    intro p q
    exact (he (a p).val (a q).val).trans
      ((hj (c (b (a p))) (c (b (a q)))).trans (hf _ _))
  · have hc {α : Type} [Primcodable α] : ComputablePred (fun _ : α => False) :=
      (show PrimrecPred (fun _ : α => False) from ⟨inferInstance, Primrec.const false⟩).computablePred
    letI : IsEmpty {p : ℕ → Bool // IsIsolatedPath T p} := ⟨fun p => ht ⟨p.val,p.property.1⟩⟩
    refine ⟨∅,fun _ => False,hc,hc,Equiv.equivOfIsEmpty _ _, ?_⟩
    exact fun p => isEmptyElim p

end OMA.R_mo_161434_R2
