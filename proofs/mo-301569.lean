import OMAStatements.S_mo_301569
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

-- Crux: for every pair of finite lower sets a, b in ℕ × ℕ, the set of
-- diagrams c covering both a and b is in bijection with the disjoint union
-- of the diagrams c covered by both a and b and the proof type of a = b.
-- Here for every a and b, b covers a iff a ⊆ b and |b| = |a| + 1.

namespace OMA.Mo301569

open OMA.S_mo_301569
open YoungDiagram

private def Edge (a b : YoungDiagram) : Prop :=
  a.cells ⊆ b.cells ∧ b.cells.card = a.cells.card + 1

private abbrev Up (a : YoungDiagram) := { b : YoungDiagram // Edge a b }
private abbrev Down (a : YoungDiagram) := { b : YoungDiagram // Edge b a }

private def Remove (a : YoungDiagram) :=
  { p : ℕ × ℕ // p ∈ a.cells ∧ ∀ q ∈ a.cells, p ≤ q → p = q }

private def Add (a : YoungDiagram) :=
  { p : ℕ × ℕ // p ∉ a.cells ∧ ∀ q, q < p → q ∈ a.cells }

private theorem lower {a : YoungDiagram} {p q : ℕ × ℕ}
    (h : p ≤ q) (hq : q ∈ a.cells) : p ∈ a.cells :=
  a.isLowerSet h hq

private theorem row_anti (a : YoungDiagram) (i j : ℕ) (h : i ≤ j) :
    a.rowLen j ≤ a.rowLen i := a.rowLen_anti _ _ h

private theorem add_at (a : YoungDiagram) (i : ℕ)
    (h : i = 0 ∨ a.rowLen i < a.rowLen (i - 1)) :
    (i, a.rowLen i) ∉ a.cells ∧
      ∀ q, q < (i, a.rowLen i) → q ∈ a.cells := by
  constructor
  · simp [YoungDiagram.mem_iff_lt_rowLen]
  · rintro ⟨r, c⟩ hq
    have hr : r ≤ i := hq.le.1
    have hc : c ≤ a.rowLen i := hq.le.2
    apply YoungDiagram.mem_iff_lt_rowLen.mpr
    by_cases hh : r = i
    · subst r
      have hn : c ≠ a.rowLen i := fun z => hq.ne (Prod.ext rfl z)
      omega
    · have hri : r ≤ i - 1 := by omega
      have ha := row_anti a r (i - 1) hri
      rcases h with z | z <;> omega

private theorem add_coordinates (a : YoungDiagram) (p : Add a) :
    p.1.2 = a.rowLen p.1.1 ∧
      (p.1.1 = 0 ∨ a.rowLen p.1.1 < a.rowLen (p.1.1 - 1)) := by
  obtain ⟨⟨i,j⟩, hj, hp⟩ := p
  change j = a.rowLen i ∧ (i = 0 ∨ a.rowLen i < a.rowLen (i - 1))
  have hlo : a.rowLen i ≤ j := by
    simpa [YoungDiagram.mem_iff_lt_rowLen] using hj
  have he : j = a.rowLen i := by
    by_contra hn
    have hlt : (i, a.rowLen i) < (i,j) := lt_of_le_of_ne
      ⟨le_rfl, by omega⟩ (fun e => hn (congrArg Prod.snd e).symm)
    simpa [YoungDiagram.mem_iff_lt_rowLen] using hp _ hlt
  subst j
  refine ⟨rfl, ?_⟩
  by_cases hi : i = 0
  · exact Or.inl hi
  · right
    have hlt : (i - 1, a.rowLen i) < (i, a.rowLen i) := lt_of_le_of_ne
      ⟨by omega, le_rfl⟩ (fun e => by have := congrArg Prod.fst e; simp at this; omega)
    exact YoungDiagram.mem_iff_lt_rowLen.mp (hp _ hlt)

private theorem remove_at (a : YoungDiagram) (i : ℕ)
    (h : a.rowLen (i + 1) < a.rowLen i) :
    (i, a.rowLen i - 1) ∈ a.cells ∧
      ∀ q ∈ a.cells, (i, a.rowLen i - 1) ≤ q → (i, a.rowLen i - 1) = q := by
  constructor
  · apply YoungDiagram.mem_iff_lt_rowLen.mpr
    omega
  · rintro ⟨r,c⟩ hq hle
    have hr : i ≤ r := hle.1
    have hc : a.rowLen i - 1 ≤ c := hle.2
    have hcr := YoungDiagram.mem_iff_lt_rowLen.mp hq
    have ha := row_anti a i r hr
    have he : r = i := by
      by_contra hn
      have ha' := row_anti a (i + 1) r (by omega)
      omega
    exact Prod.ext he.symm (by omega)

private theorem remove_coordinates (a : YoungDiagram) (p : Remove a) :
    p.1.2 = a.rowLen p.1.1 - 1 ∧ a.rowLen (p.1.1 + 1) < a.rowLen p.1.1 := by
  obtain ⟨⟨i,j⟩, hj, hp⟩ := p
  change j = a.rowLen i - 1 ∧ a.rowLen (i + 1) < a.rowLen i
  have hlo := YoungDiagram.mem_iff_lt_rowLen.mp hj
  have he := congrArg Prod.snd (hp (i, a.rowLen i - 1)
    (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)) ⟨le_rfl, by omega⟩)
  change j = a.rowLen i - 1 at he
  refine ⟨he, ?_⟩
  by_contra hn
  have hh : (i + 1,j) ∈ a.cells := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have he' := congrArg Prod.fst (hp _ hh ⟨by simp, le_rfl⟩)
  simp at he'

private def addEquiv (a : YoungDiagram) : Add a ≃ Remove a ⊕ PUnit.{1} where
  toFun p :=
    if hi : p.1.1 = 0 then Sum.inr PUnit.unit
    else Sum.inl ⟨(p.1.1 - 1, a.rowLen (p.1.1 - 1) - 1),
      remove_at a _ (by
        have h := (add_coordinates a p).2.resolve_left hi
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)])⟩
  invFun
    | Sum.inr _ => ⟨(0, a.rowLen 0), add_at a 0 (Or.inl rfl)⟩
    | Sum.inl p => ⟨(p.1.1 + 1, a.rowLen (p.1.1 + 1)),
        add_at a _ (Or.inr (by simpa using (remove_coordinates a p).2))⟩
  left_inv p := by
    have h := (add_coordinates a p).1
    dsimp
    by_cases hz : p.1.1 = 0
    · rw [dif_pos hz]
      exact Subtype.ext (Prod.ext hz.symm (by simpa [hz] using h.symm))
    · rw [dif_neg hz]
      have hi : p.1.1 - 1 + 1 = p.1.1 := by omega
      exact Subtype.ext (Prod.ext hi (by simpa [hi] using h.symm))
  right_inv x := by
    cases x with
    | inr u => simp
    | inl p =>
        dsimp
        exact congrArg Sum.inl (Subtype.ext
          (show (p.1.1, a.rowLen p.1.1 - 1) = p.1 from
            Prod.ext rfl (remove_coordinates a p).1.symm))

private theorem edge_diff {a b : YoungDiagram} (h : Edge a b) :
    ∃ p, b.cells \ a.cells = {p} := by
  apply Finset.card_eq_one.mp
  rw [Finset.card_sdiff_of_subset h.1, h.2]
  omega

private theorem edge_insert {a b : YoungDiagram} (h : Edge a b)
    {p : ℕ × ℕ} (h' : b.cells \ a.cells = {p}) :
    p ∈ b.cells ∧ p ∉ a.cells ∧ insert p a.cells = b.cells := by
  have hp : p ∈ b.cells \ a.cells := by simp [h']
  have hp' := Finset.mem_sdiff.mp hp
  refine ⟨hp'.1, hp'.2, ?_⟩
  ext q
  rw [Finset.mem_insert]
  constructor
  · rintro (rfl | hq)
    · exact hp'.1
    · exact h.1 hq
  · intro hq
    by_cases hqa : q ∈ a.cells
    · exact Or.inr hqa
    · exact Or.inl (by simpa [h'] using Finset.mem_sdiff.mpr ⟨hq, hqa⟩)

private def insertCell (a : YoungDiagram) (p : Add a) : Up a := by
  let b : YoungDiagram := ⟨insert p.1 a.cells, by
    intro r q hqr hr
    change q ∈ insert p.1 a.cells
    change r ∈ insert p.1 a.cells at hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rcases eq_or_lt_of_le hqr with rfl | hh
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (p.2.2 _ hh)
    · exact Finset.mem_insert_of_mem (lower hqr hr)⟩
  exact ⟨b, Finset.subset_insert _ _, Finset.card_insert_of_notMem p.2.1⟩

private def eraseCell (a : YoungDiagram) (p : Remove a) : Down a := by
  let b : YoungDiagram := ⟨a.cells.erase p.1, by
    intro r q hqr hr
    change q ∈ a.cells.erase p.1
    change r ∈ a.cells.erase p.1 at hr
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
    exact Finset.mem_erase.mpr ⟨fun h => hne ((p.2.2 r hr (h ▸ hqr)).symm),
      lower hqr hr⟩⟩
  refine ⟨b, Finset.erase_subset _ _, ?_⟩
  change a.cells.card = (a.cells.erase p.1).card + 1
  rw [Finset.card_erase_of_mem p.2.1]
  have := Finset.card_pos.mpr ⟨p.1, p.2.1⟩
  omega

private theorem erase_of_edge {a b : YoungDiagram} (h : Edge a b)
    {p : ℕ × ℕ} (hp : b.cells \ a.cells = {p}) : b.cells.erase p = a.cells := by
  obtain ⟨_, hn, he⟩ := edge_insert h hp
  rw [← he, Finset.erase_insert hn]

private noncomputable def upEquiv (a : YoungDiagram) : Add a ≃ Up a := by
  classical
  refine Equiv.ofBijective (insertCell a) ⟨?_, ?_⟩
  · intro p q h
    apply Subtype.ext
    have he := congrArg (fun b : Up a => b.1.cells) h
    change insert p.1 a.cells = insert q.1 a.cells at he
    have hp : p.1 ∈ insert q.1 a.cells := he ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hp).resolve_right p.2.1
  · intro b
    obtain ⟨p, hp⟩ := edge_diff b.2
    obtain ⟨hbi, hai, he⟩ := edge_insert b.2 hp
    refine ⟨⟨p, hai, ?_⟩, Subtype.ext (YoungDiagram.ext he)⟩
    intro q hqp
    have hqb : q ∈ b.1.cells := lower hqp.le hbi
    rw [← he, Finset.mem_insert] at hqb
    exact hqb.resolve_left hqp.ne

private noncomputable def downEquiv (a : YoungDiagram) : Remove a ≃ Down a := by
  classical
  refine Equiv.ofBijective (eraseCell a) ⟨?_, ?_⟩
  · intro p q h
    apply Subtype.ext
    by_contra hn
    have he := congrArg (fun b : Down a => b.1.cells) h
    change a.cells.erase p.1 = a.cells.erase q.1 at he
    have hp := Finset.mem_erase.mpr ⟨hn, p.2.1⟩
    rw [← he] at hp
    exact (Finset.mem_erase.mp hp).1 rfl
  · intro b
    obtain ⟨p, hp⟩ := edge_diff b.2
    obtain ⟨hai, hbi, he⟩ := edge_insert b.2 hp
    refine ⟨⟨p, hai, ?_⟩, Subtype.ext (YoungDiagram.ext (erase_of_edge b.2 hp))⟩
    intro q hq hl
    rw [← he, Finset.mem_insert] at hq
    exact (hq.resolve_right (fun h => hbi (lower hl h))).symm

private abbrev Peak (a b : YoungDiagram) := { c : YoungDiagram // Edge a c ∧ Edge b c }
private abbrev Valley (a b : YoungDiagram) := { c : YoungDiagram // Edge c a ∧ Edge c b }

private theorem upper_unique {a b : YoungDiagram} (h : a ≠ b) (c : Peak a b) :
    c.1.cells = a.cells ∪ b.cells := by
  obtain ⟨ha, hca⟩ := c.2.1
  obtain ⟨hb, hcb⟩ := c.2.2
  have hna : ¬ b.cells ⊆ a.cells := fun hh =>
    h (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hh (by omega)).symm)
  have hl : a.cells ⊂ a.cells ∪ b.cells :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun he =>
      hna (he ▸ Finset.subset_union_right)⟩
  exact (Finset.eq_of_subset_of_card_le (Finset.union_subset ha hb)
    (by have := Finset.card_lt_card hl; omega)).symm

private theorem lower_unique {a b : YoungDiagram} (h : a ≠ b) (c : Valley a b) :
    c.1.cells = a.cells ∩ b.cells := by
  obtain ⟨ha, hca⟩ := c.2.1
  obtain ⟨hb, hcb⟩ := c.2.2
  have hna : ¬ a.cells ⊆ b.cells := fun hh =>
    h (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hh (by omega)))
  have hl : a.cells ∩ b.cells ⊂ a.cells :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun he =>
      hna (he ▸ Finset.inter_subset_right)⟩
  exact Finset.eq_of_subset_of_card_le (Finset.subset_inter ha hb)
    (by have := Finset.card_lt_card hl; omega)

private def meetDiagram (a b : YoungDiagram) : YoungDiagram :=
  ⟨a.cells ∩ b.cells, by
    intro q p hq h
    exact Finset.mem_inter.mpr ⟨lower hq (Finset.mem_inter.mp h).1,
      lower hq (Finset.mem_inter.mp h).2⟩⟩

private def joinDiagram (a b : YoungDiagram) : YoungDiagram :=
  ⟨a.cells ∪ b.cells, by
    intro q p hq h
    exact Finset.mem_union.mpr ((Finset.mem_union.mp h).imp (lower hq) (lower hq))⟩

private def peakToValley {a b : YoungDiagram} (h : a ≠ b) (c : Peak a b) : Valley a b := by
  have hu := upper_unique h c
  have ha := c.2.1.2
  have hb := c.2.2.2
  have hs := Finset.card_union_add_card_inter a.cells b.cells
  rw [← hu] at hs
  exact ⟨meetDiagram a b, ⟨Finset.inter_subset_left, by dsimp [meetDiagram]; omega⟩,
    ⟨Finset.inter_subset_right, by dsimp [meetDiagram]; omega⟩⟩

private def valleyToPeak {a b : YoungDiagram} (h : a ≠ b) (c : Valley a b) : Peak a b := by
  have hu := lower_unique h c
  have ha := c.2.1.2
  have hb := c.2.2.2
  have hs := Finset.card_union_add_card_inter a.cells b.cells
  rw [← hu] at hs
  exact ⟨joinDiagram a b, ⟨Finset.subset_union_left, by dsimp [joinDiagram]; omega⟩,
    ⟨Finset.subset_union_right, by dsimp [joinDiagram]; omega⟩⟩

private noncomputable def peakValley (a b : YoungDiagram) :
    Peak a b ≃ (Valley a b ⊕ PLift (a = b)) := by
  classical
  by_cases h : a = b
  · subst b
    let e : Peak a a ≃ Up a :=
      ⟨fun c => ⟨c.1, c.2.1⟩, fun c => ⟨c.1, c.2, c.2⟩,
        fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
    let f : Down a ≃ Valley a a :=
      ⟨fun c => ⟨c.1, c.2, c.2⟩, fun c => ⟨c.1, c.2.1⟩,
        fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
    let g : PUnit.{1} ≃ PLift (a = a) :=
      ⟨fun _ => ⟨rfl⟩, fun _ => PUnit.unit, fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩
    exact e.trans ((upEquiv a).symm.trans ((addEquiv a).trans
      (Equiv.sumCongr ((downEquiv a).trans f) g)))
  · exact
      { toFun := fun c => Sum.inl (peakToValley h c)
        invFun := fun c => c.elim (valleyToPeak h) (fun z => (h z.down).elim)
        left_inv := fun c => Subtype.ext (YoungDiagram.ext (upper_unique h c).symm)
        right_inv := by
          rintro (c | z)
          · exact congrArg Sum.inl (Subtype.ext (YoungDiagram.ext (lower_unique h c).symm))
          · exact (h z.down).elim }


private def Path : ℕ → YoungDiagram → Type
  | 0, a => PLift (a = ⊥)
  | n + 1, a => Σ b : Down a, Path n b.1

private abbrev Extend (n : ℕ) (a : YoungDiagram) := Σ b : Up a, Path n b.1

private def peelPeak (n : ℕ) (a : YoungDiagram) :
    Extend (n + 1) a ≃ Σ b : YoungDiagram, Peak a b × Path n b where
  toFun := fun ⟨⟨c, ha⟩, ⟨b, hb⟩, p⟩ => ⟨b, ⟨c, ha, hb⟩, p⟩
  invFun := fun ⟨b, ⟨c, ha, hb⟩, p⟩ => ⟨⟨c, ha⟩, ⟨b, hb⟩, p⟩
  left_inv := by rintro ⟨⟨c, ha⟩, ⟨b, hb⟩, p⟩; rfl
  right_inv := by rintro ⟨b, ⟨c, ha, hb⟩, p⟩; rfl

private def peelValley (n : ℕ) (a : YoungDiagram) :
    (Σ b : YoungDiagram, Valley a b × Path n b) ≃
      Σ c : Down a, Extend n c.1 where
  toFun := fun ⟨b, ⟨c, ha, hb⟩, p⟩ => ⟨⟨c, ha⟩, ⟨b, hb⟩, p⟩
  invFun := fun ⟨⟨c, ha⟩, ⟨b, hb⟩, p⟩ => ⟨b, ⟨c, ha, hb⟩, p⟩
  left_inv := by rintro ⟨b, ⟨c, ha, hb⟩, p⟩; rfl
  right_inv := by rintro ⟨⟨c, ha⟩, ⟨b, hb⟩, p⟩; rfl

private def peelEqual (n : ℕ) (a : YoungDiagram) :
    (Σ b : YoungDiagram, PLift (a = b) × Path n b) ≃ Path n a where
  toFun := fun ⟨_, ⟨h⟩, p⟩ => h.symm ▸ p
  invFun := fun p => ⟨a, ⟨rfl⟩, p⟩
  left_inv := by rintro ⟨b, ⟨h⟩, p⟩; subst b; rfl
  right_inv := fun _ => rfl

private noncomputable def extendStep (n : ℕ) (a : YoungDiagram) :
    Extend (n + 1) a ≃ (Σ c : Down a, Extend n c.1) ⊕ Path n a :=
  (peelPeak n a).trans
    ((Equiv.sigmaCongrRight (fun b =>
      ((peakValley a b).prodCongr (Equiv.refl _)).trans
        (Equiv.sumProdDistrib _ _ _))).trans
      ((Equiv.sigmaSumDistrib _ _).trans
        (Equiv.sumCongr (peelValley n a) (peelEqual n a))))

private def collectProduct {A B : Type} {C : A → Type} :
    (Σ a : A, B × C a) ≃ B × (Σ a : A, C a) where
  toFun := fun ⟨a, b, c⟩ => ⟨b, ⟨a, c⟩⟩
  invFun := fun ⟨b, ⟨a, c⟩⟩ => ⟨a, b, c⟩
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨b, ⟨a, c⟩⟩; rfl

private theorem extendZero (a : YoungDiagram) : IsEmpty (Extend 0 a) := ⟨by
  rintro ⟨⟨b, hb⟩, (h : PLift (b = ⊥))⟩
  have h' := h.down
  subst b
  have hc := hb.2
  rw [YoungDiagram.cells_bot, Finset.card_empty] at hc
  omega⟩

private noncomputable def extendEquiv : (n : ℕ) → (a : YoungDiagram) →
    Extend (n + 1) a ≃ Fin (n + 1) × Path n a
  | 0, a => (extendStep 0 a).trans
      { toFun := fun x => x.elim (fun ⟨c, e⟩ => ((extendZero c.1).false e).elim)
          (fun p => ⟨0, p⟩)
        invFun := fun x => Sum.inr x.2
        left_inv := by
          rintro (⟨c,e⟩ | p)
          · exact ((extendZero c.1).false e).elim
          · rfl
        right_inv := fun x => Prod.ext (Fin.ext (by have := x.1.isLt; dsimp; omega)) rfl }
  | n + 1, a => by
      let e : (Σ c : Down a, Extend (n + 1) c.1) ≃ Fin (n + 1) × Path (n + 1) a :=
        (Equiv.sigmaCongrRight (fun (c : Down a) => extendEquiv n c.1)).trans collectProduct
      let f : Fin (n + 1 + 1) ≃ Fin (n + 1) ⊕ PUnit.{1} :=
        (finSuccEquiv (n + 1)).trans (Equiv.optionEquivSumPUnit _)
      exact (extendStep (n + 1) a).trans
        ((e.sumCongr (Equiv.punitProd _).symm).trans
          ((Equiv.sumProdDistrib _ _ _).symm.trans (f.symm.prodCongr (Equiv.refl _))))

private abbrev PathPairs (n : ℕ) := Σ a : YoungDiagram, Path n a × Path n a

private def pairPeel (n : ℕ) :
    PathPairs (n + 1) ≃ Σ a : YoungDiagram, Path n a × Extend (n + 1) a where
  toFun := fun ⟨c, ⟨a, p⟩, q⟩ => ⟨a.1, p, ⟨⟨c, a.2⟩, q⟩⟩
  invFun := fun ⟨a, p, ⟨c, q⟩⟩ => ⟨c.1, ⟨⟨a, c.2⟩, p⟩, q⟩
  left_inv := by rintro ⟨c, ⟨⟨a, h⟩, p⟩, q⟩; rfl
  right_inv := by rintro ⟨a, p, ⟨⟨c, h⟩, q⟩⟩; rfl

private noncomputable def pairStep (n : ℕ) :
    PathPairs (n + 1) ≃ Fin (n + 1) × PathPairs n :=
  (pairPeel n).trans
    ((Equiv.sigmaCongrRight (fun a =>
      ((Equiv.refl _).prodCongr (extendEquiv n a)).trans
      { toFun := fun ⟨p, i, q⟩ => ⟨i, p, q⟩
        invFun := fun ⟨i, p, q⟩ => ⟨p, i, q⟩
        left_inv := by rintro ⟨p, i, q⟩; rfl
        right_inv := by rintro ⟨i, p, q⟩; rfl })).trans collectProduct)

private def pairZero : PathPairs 0 ≃ PUnit.{1} where
  toFun := fun _ => PUnit.unit
  invFun := fun _ => ⟨⊥, ⟨rfl⟩, ⟨rfl⟩⟩
  left_inv := by rintro ⟨a, ⟨h⟩, q⟩; subst a; rfl
  right_inv := fun _ => rfl

private theorem pathCount (n : ℕ) : Nat.card (PathPairs n) = n.factorial := by
  induction n with
  | zero => simp [Nat.card_congr pairZero]
  | succ n ih =>
    rw [Nat.card_congr (pairStep n), Nat.card_prod, Nat.card_fin, ih, Nat.factorial_succ]

private theorem pathFinite (n : ℕ) : Finite (PathPairs n) := by
  induction n with
  | zero => exact Finite.of_equiv PUnit.{1} pairZero.symm
  | succ n ih => exact Finite.of_equiv (Fin (n + 1) × PathPairs n) (pairStep n).symm


private abbrev Fill (n : ℕ) (a : YoungDiagram) :=
  { f : a.cells → ℕ // StrictMono f ∧ Function.Injective f ∧
    ∀ k, (∃ p, f p = k) ↔ k < n }

private theorem fill_lt {n : ℕ} {a : YoungDiagram} (f : Fill n a) (p : a.cells) :
    f.1 p < n := (f.2.2.2 _).mp ⟨p, rfl⟩

private def fillZero (a : YoungDiagram) : Fill 0 a ≃ Path 0 a where
  toFun f := ⟨YoungDiagram.ext (by
    rw [YoungDiagram.cells_bot]
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun p hp =>
      (Nat.not_lt_zero _ (fill_lt f ⟨p,hp⟩))))⟩
  invFun h := by
    have he := h.down
    have hempty : IsEmpty a.cells := ⟨fun p => by
      have hm := p.2
      simp [he, YoungDiagram.cells_bot] at hm⟩
    exact ⟨fun p => (hempty.false p).elim, fun _ p _ => (hempty.false p).elim,
      fun p _ _ => (hempty.false p).elim, fun k =>
        iff_of_false (fun ⟨p, _⟩ => hempty.false p) (Nat.not_lt_zero k)⟩
  left_inv f := Subtype.ext (funext (fun p => (Nat.not_lt_zero _ (fill_lt f p)).elim))
  right_inv := by rintro ⟨h⟩; rfl

private theorem erase_sub {a : YoungDiagram} (r : Remove a) :
    (eraseCell a r).1.cells ⊆ a.cells := (eraseCell a r).2.1

private def restrictFill {n : ℕ} {a : YoungDiagram}
    (f : Fill (n + 1) a) (r : Remove a) (hr : f.1 ⟨r.1, r.2.1⟩ = n) :
    Fill n (eraseCell a r).1 := by
  let lift : (eraseCell a r).1.cells → a.cells := fun p => ⟨p.1, erase_sub r p.2⟩
  refine ⟨fun p => f.1 (lift p), fun p q hp => f.2.1 hp, ?_, ?_⟩
  · intro p q hp
    exact Subtype.ext (congrArg (fun x : a.cells => x.1) (f.2.2.1 hp))
  · intro k
    constructor
    · rintro ⟨p, rfl⟩
      have hlt := fill_lt f (lift p)
      have hn : f.1 (lift p) ≠ n := by
        intro he
        have h := congrArg Subtype.val (f.2.2.1 (he.trans hr.symm))
        exact (Finset.mem_erase.mp p.2).1 h
      change f.1 (lift p) < n
      omega
    · intro hk
      obtain ⟨p, hp⟩ := (f.2.2.2 k).mpr (by omega)
      have hn : p.1 ≠ r.1 := fun he => by
        have hh : p = ⟨r.1, r.2.1⟩ := Subtype.ext he
        rw [hh, hr] at hp
        omega
      exact ⟨⟨p.1, Finset.mem_erase.mpr ⟨hn, p.2⟩⟩, hp⟩

private def restoreFill {n : ℕ} {a : YoungDiagram} (r : Remove a)
    (f : Fill n (eraseCell a r).1) : Fill (n + 1) a := by
  let g : a.cells → ℕ := fun p =>
    if hp : p.1 ≠ r.1 then f.1 ⟨p.1, Finset.mem_erase.mpr ⟨hp, p.2⟩⟩ else n
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p q hpq
    have hp : p.1 ≠ r.1 := fun h =>
      hpq.ne (Subtype.ext (h.trans (r.2.2 _ q.2 (h ▸ hpq.le))))
    by_cases hq : q.1 ≠ r.1
    · have hl : (⟨p.1, Finset.mem_erase.mpr ⟨hp, p.2⟩⟩ :
          (eraseCell a r).1.cells) < ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩ := hpq
      simpa [g, hp, hq] using f.2.1 hl
    · simpa [g, hp, not_ne_iff.mp hq] using fill_lt f ⟨p.1, Finset.mem_erase.mpr ⟨hp,p.2⟩⟩
  · intro p q he
    by_cases hp : p.1 ≠ r.1 <;> by_cases hq : q.1 ≠ r.1
    · have h := f.2.2.1 (by simpa [g, hp, hq] using he)
      exact Subtype.ext (congrArg (fun p : (eraseCell a r).1.cells => p.1) h)
    · have hh := fill_lt f ⟨p.1, Finset.mem_erase.mpr ⟨hp,p.2⟩⟩
      simp [g, hp, not_ne_iff.mp hq] at he
      omega
    · have hh := fill_lt f ⟨q.1, Finset.mem_erase.mpr ⟨hq,q.2⟩⟩
      simp [g, not_ne_iff.mp hp, hq] at he
      omega
    · exact Subtype.ext ((not_ne_iff.mp hp).trans (not_ne_iff.mp hq).symm)
  · intro k
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p.1 ≠ r.1
      · have hh := fill_lt f ⟨p.1, Finset.mem_erase.mpr ⟨hp,p.2⟩⟩
        simp [g, hp]
        omega
      · simp [g, not_ne_iff.mp hp]
    · intro hk
      by_cases he : k = n
      · exact ⟨⟨r.1, r.2.1⟩, by simp [g, he]⟩
      · obtain ⟨p, hp⟩ := (f.2.2.2 k).mpr (by omega)
        exact ⟨⟨p.1, erase_sub r p.2⟩, by simpa [g, (Finset.mem_erase.mp p.2).1] using hp⟩

private theorem restore_other {n : ℕ} {a : YoungDiagram} (r : Remove a)
    (f : Fill n (eraseCell a r).1) (p : (eraseCell a r).1.cells) :
    (restoreFill r f).1 ⟨p.1, erase_sub r p.2⟩ = f.1 p := by
  change (if hp : p.1 ≠ r.1 then f.1 ⟨p.1, _⟩ else n) = f.1 p
  rw [dif_pos (Finset.mem_erase.mp p.2).1]

private theorem restore_last {n : ℕ} {a : YoungDiagram} (r : Remove a)
    (f : Fill n (eraseCell a r).1) :
    (restoreFill r f).1 ⟨r.1,r.2.1⟩ = n := by
  change (if hp : r.1 ≠ r.1 then f.1 ⟨r.1, _⟩ else n) = n
  rw [dif_neg (not_not_intro rfl)]

private noncomputable def fillStep (n : ℕ) (a : YoungDiagram) :
    Fill (n + 1) a ≃ Σ r : Remove a, Fill n (eraseCell a r).1 := by
  classical
  refine (Equiv.ofBijective (fun x : Σ r : Remove a, Fill n (eraseCell a r).1 =>
    restoreFill x.1 x.2) ⟨?_, ?_⟩).symm
  · rintro ⟨r, f⟩ ⟨s, g⟩ h
    change restoreFill r f = restoreFill s g at h
    have hs : (restoreFill r f).1 ⟨s.1, s.2.1⟩ = n := by
      rw [h, restore_last]
    have he : r = s := Subtype.ext (congrArg (fun x : a.cells => x.1)
      ((restoreFill r f).2.2.1 ((restore_last r f).trans hs.symm)))
    subst s
    congr 1
    apply Subtype.ext
    funext p
    rw [← restore_other r f p, ← restore_other r g p, h]
  · intro f
    obtain ⟨p, hp⟩ := (f.2.2.2 n).mpr (Nat.lt_succ_self _)
    let r : Remove a := ⟨p.1, p.2, fun q hq hle => by
      by_contra hn
      have hlt : p < (⟨q,hq⟩ : a.cells) := lt_of_le_of_ne hle (fun he =>
        hn (congrArg Subtype.val he))
      have hh := f.2.1 hlt
      have hq' := fill_lt f ⟨q,hq⟩
      omega⟩
    refine ⟨⟨r, restrictFill f r hp⟩, Subtype.ext (funext (fun q => ?_))⟩
    by_cases hq : q.1 = r.1
    · have he : q = p := Subtype.ext hq
      subst q
      exact (restore_last r (restrictFill f r hp)).trans hp.symm
    · exact restore_other r (restrictFill f r hp) ⟨q.1, Finset.mem_erase.mpr ⟨hq,q.2⟩⟩

private noncomputable def fillPath : (n : ℕ) → (a : YoungDiagram) → Fill n a ≃ Path n a
  | 0, a => fillZero a
  | n + 1, a =>
    (fillStep n a).trans ((Equiv.sigmaCongrRight (fun (r : Remove a) =>
      fillPath n (eraseCell a r).1)).trans
      (Equiv.sigmaCongr (downEquiv a) (fun _ => Equiv.refl _)))


private theorem flat_coord {T : List (List ℕ)} {x : ℕ} :
    x ∈ T.flatten ↔ ∃ (i : ℕ) (hi : i < T.length) (j : ℕ)
      (hj : j < (T[i]'hi).length), (T[i]'hi)[j]'hj = x := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i, hi, j, hj, he⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨_, List.getElem_mem hi, List.getElem_mem hj⟩

private theorem labelsCard {S : Finset ℕ} {sh : List ℕ} {T : List (List ℕ)}
    (h : IsSYTOn S sh T) : S.card = sh.sum := by
  have hs : T.flatten.toFinset = S := by
    ext x
    exact List.mem_toFinset.trans (h.2.2.2.2 x)
  rw [← hs, List.toFinset_card_of_nodup h.2.2.2.1, List.length_flatten, h.1]

private theorem rowPos (a : YoungDiagram) (p : a.cells) :
    p.1.1 < a.rowLens.length := by
  rw [YoungDiagram.length_rowLens]
  exact YoungDiagram.mem_iff_lt_colLen.mp (lower
    (show (p.1.1, 0) ≤ p.1 from ⟨le_rfl, Nat.zero_le _⟩) p.2)

private theorem tableLen {T : List (List ℕ)} {a : YoungDiagram}
    (h : T.map List.length = a.rowLens) : T.length = a.rowLens.length := by
  simpa using congrArg List.length h

private theorem tableRowLen {T : List (List ℕ)} {a : YoungDiagram}
    (h : T.map List.length = a.rowLens) {i : ℕ} (hi : i < T.length) :
    (T[i]'hi).length = a.rowLen i := by
  have hm : i < (T.map List.length).length := by simpa using hi
  have hr : i < a.rowLens.length := h ▸ hm
  have he : (T.map List.length)[i]'hm = a.rowLens[i]'hr :=
    getElem_congr h rfl hm
  simpa only [List.getElem_map, YoungDiagram.get_rowLens] using he

private def cellAt {a : YoungDiagram} (i j : ℕ) (hj : j < a.rowLen i) :
    a.cells := ⟨(i,j), YoungDiagram.mem_iff_lt_rowLen.mpr hj⟩

private def entry {T : List (List ℕ)} {a : YoungDiagram}
    (h : T.map List.length = a.rowLens) (p : a.cells) : ℕ :=
  let hi : p.1.1 < T.length := by rw [tableLen h]; exact rowPos a p
  let hj : p.1.2 < (T[p.1.1]'hi).length := by
    rw [tableRowLen h hi]
    exact YoungDiagram.mem_iff_lt_rowLen.mp p.2
  (T[p.1.1]'hi)[p.1.2]'hj

private theorem entry_col {n : ℕ} {T : List (List ℕ)} {a : YoungDiagram}
    (h : IsSYTOn (Finset.range n) a.rowLens T)
    {i k j : ℕ} (hik : i ≤ k) (hk : j < a.rowLen k) :
    entry h.1 (cellAt i j (lt_of_lt_of_le hk (row_anti a _ _ hik))) ≤
      entry h.1 (cellAt k j hk) := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hmid : j < a.rowLen k := lt_of_lt_of_le hk (row_anti a _ _ (by omega))
    have h0 : k < T.length := by
      rw [tableLen h.1]
      exact rowPos a (cellAt k j hmid)
    have h1 : k + 1 < T.length := by
      rw [tableLen h.1]
      exact rowPos a (cellAt (k+1) j hk)
    have hj0 : j < (T[k]'h0).length := (tableRowLen h.1 h0).symm ▸ hmid
    have hj1 : j < (T[k+1]'h1).length := (tableRowLen h.1 h1).symm ▸ hk
    exact (ih hmid).trans (h.2.2.1 k j h0 h1 hj0 hj1).le

private def fillOfList {n : ℕ} {a : YoungDiagram}
    (t : { T : List (List ℕ) // IsSYTOn (Finset.range n) a.rowLens T }) :
    Fill n a := by
  rcases t with ⟨T,h⟩
  have hrows {i j k : ℕ} (hj : j < a.rowLen i) (hk : k < a.rowLen i) (hjk : j < k) :
      entry h.1 (cellAt i j hj) < entry h.1 (cellAt i k hk) := by
    have hi : i < T.length := by rw [tableLen h.1]; exact rowPos a (cellAt i j hj)
    have hj' : j < (T[i]'hi).length := (tableRowLen h.1 hi).symm ▸ hj
    have hk' : k < (T[i]'hi).length := (tableRowLen h.1 hi).symm ▸ hk
    exact (List.pairwise_iff_getElem.mp (h.2.1 _ (List.getElem_mem hi))) j k hj' hk' hjk
  refine ⟨entry h.1, ?_, ?_, ?_⟩
  · rintro ⟨⟨i,j⟩, hij⟩ ⟨⟨k,l⟩, hkl⟩ hp
    have hi : i ≤ k := hp.le.1
    have hj : j ≤ l := hp.le.2
    have hl := YoungDiagram.mem_iff_lt_rowLen.mp hkl
    have hmid : l < a.rowLen i := lt_of_lt_of_le hl (row_anti a _ _ hi)
    have hc := entry_col h hi hl
    rcases lt_or_eq_of_le hj with hh | hh
    · exact (hrows (YoungDiagram.mem_iff_lt_rowLen.mp hij) hmid hh).trans_le hc
    · subst l
      have hik : i < k := lt_of_le_of_ne hi (fun he => hp.ne (Subtype.ext (Prod.ext he rfl)))
      have hm : j < a.rowLen (i + 1) := lt_of_lt_of_le hl (row_anti a _ _ (by omega))
      have h0 : i < T.length := by rw [tableLen h.1]; exact rowPos a ⟨_, hij⟩
      have h1 : i + 1 < T.length := by rw [tableLen h.1]; exact rowPos a (cellAt (i+1) j hm)
      have hj0 : j < (T[i]'h0).length :=
        (tableRowLen h.1 h0).symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hij
      have hj1 : j < (T[i+1]'h1).length := (tableRowLen h.1 h1).symm ▸ hm
      exact (h.2.2.1 i j h0 h1 hj0 hj1).trans_le (entry_col h (by omega) hl)
  · rintro ⟨⟨i,j⟩, hij⟩ ⟨⟨k,l⟩, hkl⟩ he
    apply Subtype.ext
    have hi : i < T.length := by rw [tableLen h.1]; exact rowPos a ⟨_, hij⟩
    have hk : k < T.length := by rw [tableLen h.1]; exact rowPos a ⟨_, hkl⟩
    have hj : j < (T[i]'hi).length :=
      (tableRowLen h.1 hi).symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hij
    have hl : l < (T[k]'hk).length :=
      (tableRowLen h.1 hk).symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hkl
    change T[i][j] = T[k][l] at he
    obtain ⟨_, hd⟩ := List.nodup_flatten.mp h.2.2.2.1
    have hik : i = k := by
      rcases lt_trichotomy i k with hlt | heq | hgt
      · exact False.elim ((List.pairwise_iff_getElem.mp hd i k hi hk hlt)
          (List.getElem_mem hj) (he ▸ List.getElem_mem hl))
      · exact heq
      · exact False.elim ((List.pairwise_iff_getElem.mp hd k i hk hi hgt)
          (List.getElem_mem hl) (he.symm ▸ List.getElem_mem hj))
    subst k
    have hjl : j = l := by
      rcases lt_trichotomy j l with hh | hh | hh
      · exact False.elim ((ne_of_lt (hrows (by simpa [tableRowLen h.1 hi] using hj)
          (by simpa [tableRowLen h.1 hi] using hl) hh)) he)
      · exact hh
      · exact False.elim ((ne_of_lt (hrows (by simpa [tableRowLen h.1 hi] using hl)
          (by simpa [tableRowLen h.1 hi] using hj) hh)) he.symm)
    exact Prod.ext rfl hjl
  · intro k
    rw [← Finset.mem_range, ← h.2.2.2.2 k, flat_coord]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.1.1, _, p.1.2, _, hp⟩
    · rintro ⟨i, hi, j, hj, he⟩
      exact ⟨cellAt i j ((tableRowLen h.1 hi) ▸ hj), he⟩

private def listOfFill {n : ℕ} {a : YoungDiagram} (f : Fill n a) : List (List ℕ) :=
  List.ofFn (fun i : Fin a.rowLens.length =>
    List.ofFn (fun j : Fin (a.rowLen i) => f.1 (cellAt i j j.2)))

private theorem listOfFill_rows {n : ℕ} {a : YoungDiagram} (f : Fill n a) :
    (listOfFill f).map List.length = a.rowLens := by
  apply List.ext_getElem (by simp [listOfFill])
  intro i hi hj
  simp [listOfFill, YoungDiagram.get_rowLens]

private theorem entry_listOfFill {n : ℕ} {a : YoungDiagram} (f : Fill n a) (p : a.cells) :
    entry (listOfFill_rows f) p = f.1 p := by
  simp [entry, listOfFill, cellAt]

private theorem listOfFill_spec {n : ℕ} {a : YoungDiagram} (f : Fill n a) :
    IsSYTOn (Finset.range n) a.rowLens (listOfFill f) := by
  let T := listOfFill f
  have hs := listOfFill_rows f
  have hv (i : ℕ) (hi : i < T.length) (j : ℕ) (hj : j < (T[i]'hi).length) :
      (T[i]'hi)[j]'hj = f.1 (cellAt i j ((tableRowLen hs hi) ▸ hj)) :=
    entry_listOfFill f (cellAt i j ((tableRowLen hs hi) ▸ hj))
  have hr : ∀ r ∈ T, r.Pairwise (· < ·) := by
    intro r hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    apply List.pairwise_iff_getElem.mpr
    intro j k hj hk hjk
    rw [hv i hi j hj, hv i hi k hk]
    apply f.2.1
    exact lt_of_le_of_ne ⟨le_rfl, hjk.le⟩
      (fun he => hjk.ne (congrArg (fun p : a.cells => p.1.2) he))
  refine ⟨hs, hr, ?_, ?_, ?_⟩
  · intro i j hi hi' hj hj'
    rw [hv i hi j hj, hv (i+1) hi' j hj']
    apply f.2.1
    exact lt_of_le_of_ne ⟨Nat.le_succ _, le_rfl⟩
      (fun he => (Nat.ne_of_lt (Nat.lt_succ_self i)) (congrArg (fun p : a.cells => p.1.1) he))
  · apply List.nodup_flatten.mpr
    refine ⟨fun r hm => (hr r hm).imp (fun hh => ne_of_lt hh), ?_⟩
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk hik x hx hy
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨l, hl, he'⟩ := List.mem_iff_getElem.mp hy
    rw [hv i hi j hj] at he
    rw [hv k hk l hl] at he'
    exact hik.ne (congrArg (fun p : a.cells => p.1.1) (f.2.2.1 (he.trans he'.symm)))
  · intro x
    rw [Finset.mem_range, ← f.2.2.2 x, flat_coord]
    constructor
    · rintro ⟨i, hi, j, hj, he⟩
      exact ⟨_, (hv i hi j hj).symm.trans he⟩
    · rintro ⟨p, hp⟩
      refine ⟨p.1.1, by rw [tableLen hs]; exact rowPos a p, p.1.2, ?_, ?_⟩
      · rw [tableRowLen hs]
        exact YoungDiagram.mem_iff_lt_rowLen.mp p.2
      · exact (entry_listOfFill f p).trans hp

private def listFillEquiv (n : ℕ) (a : YoungDiagram) :
    { T : List (List ℕ) // IsSYTOn (Finset.range n) a.rowLens T } ≃ Fill n a where
  toFun := fillOfList
  invFun := fun f => ⟨listOfFill f, listOfFill_spec f⟩
  left_inv := by
    intro ⟨T,h⟩
    apply Subtype.ext
    apply List.ext_getElem ((tableLen (listOfFill_rows _)).trans (tableLen h.1).symm)
    intro i hi hi'
    apply List.ext_getElem ((tableRowLen (listOfFill_rows _) hi).trans
      (tableRowLen h.1 hi').symm)
    intro j hj hj'
    exact entry_listOfFill (fillOfList ⟨T,h⟩) (cellAt i j
      ((tableRowLen (listOfFill_rows _) hi) ▸ hj))
  right_inv := fun f => Subtype.ext (funext (entry_listOfFill f))

private noncomputable def ordinaryPairs (n : ℕ) :=
  Σ sh : { sh : List ℕ // IsYoungShape sh ∧ sh.sum = n }, SYT sh.1 × SYT sh.1


private theorem subtypePairHEq {α : Type} {P Q : α → Prop}
    (h : P = Q) (x : Subtype P × Subtype P) (y : Subtype Q × Subtype Q)
    (h₁ : x.1.1 = y.1.1) (h₂ : x.2.1 = y.2.1) : HEq x y := by
  subst Q
  exact heq_of_eq (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))

private noncomputable def listPairs (n : ℕ) : PathPairs n ≃ ordinaryPairs n := by
  let T (a : YoungDiagram) :=
    { t : List (List ℕ) // IsSYTOn (Finset.range n) a.rowLens t }
  let E (a : YoungDiagram) : Path n a ≃ T a :=
    (fillPath n a).symm.trans (listFillEquiv n a).symm
  refine (Equiv.sigmaCongrRight (fun a => (E a).prodCongr (E a))).trans ?_
  refine
    { toFun := fun ⟨a, p, q⟩ => ?_
      invFun := fun ⟨s, p, q⟩ => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have he : a.rowLens.sum = n := (labelsCard p.2).symm.trans (Finset.card_range _)
    exact ⟨⟨a.rowLens, ⟨List.sortedGE_iff_pairwise.mp a.rowLens_sorted,
        a.pos_of_mem_rowLens⟩, he⟩,
      ⟨p.1, by simpa only [he] using p.2⟩, ⟨q.1, by simpa only [he] using q.2⟩⟩
  · let a := YoungDiagram.ofRowLens s.1 (List.sortedGE_iff_pairwise.mpr s.2.1.1)
    have hsh : a.rowLens = s.1 := YoungDiagram.rowLens_ofRowLens_eq_self s.2.1.2
    exact ⟨a, ⟨p.1, by simpa only [hsh, ← s.2.2] using p.2⟩,
      ⟨q.1, by simpa only [hsh, ← s.2.2] using q.2⟩⟩
  · rintro ⟨a, p, q⟩
    apply Sigma.ext
    · exact YoungDiagram.ofRowLens_to_rowLens_eq_self
    · refine subtypePairHEq ?_ _ _ rfl rfl
      exact congrArg (fun d : YoungDiagram => IsSYTOn (Finset.range n) d.rowLens)
        YoungDiagram.ofRowLens_to_rowLens_eq_self
  · rintro ⟨⟨s, hs, hn⟩, p, q⟩
    apply Sigma.ext
    · exact Subtype.ext (YoungDiagram.rowLens_ofRowLens_eq_self hs.2)
    · refine subtypePairHEq ?_ _ _ rfl rfl
      exact congrArg (fun sh : List ℕ => IsSYTOn (Finset.range sh.sum) sh)
        (YoungDiagram.rowLens_ofRowLens_eq_self hs.2)

private noncomputable def ordinaryEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ ordinaryPairs n := by
  letI : Finite (PathPairs n) := pathFinite n
  letI := Fintype.ofFinite (PathPairs n)
  exact (Fintype.equivOfCardEq (by
    rw [Fintype.card_perm, Fintype.card_fin, ← Nat.card_eq_fintype_card, pathCount])).trans
      (listPairs n)


private def negSet {n : ℕ} (s : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s i = false)

private theorem mem_negSet {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    i ∈ negSet s ↔ s i = false := by simp [negSet]

private def signOf {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : Bool :=
  if i ∈ A then false else true

private theorem signOf_false {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    signOf A i = false ↔ i ∈ A := by by_cases h : i ∈ A <;> simp [signOf,h]

private def signSets (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := negSet
  invFun := signOf
  left_inv s := by funext i; cases h : s i <;> simp [signOf, mem_negSet, h]
  right_inv A := by ext i; exact (mem_negSet _ _).trans (signOf_false _ _)

private theorem negCount_mul {n : ℕ} (a b : SignedPerm n) :
    negCount (signedPermMul a b) + 2 * ((negSet a.2).map b.1.symm.toEmbedding ∩
      negSet b.2).card = negCount a + negCount b := by
  let A := (negSet a.2).map b.1.symm.toEmbedding
  let B := negSet b.2
  have hA (i : Fin n) : i ∈ A ↔ a.2 (b.1 i) = false := by
    simp [A, Finset.mem_map, mem_negSet, Equiv.symm_apply_eq]
  have hB (i : Fin n) : i ∈ B ↔ b.2 i = false := mem_negSet _ _
  have he : negSet (signedPermMul a b).2 = (A \ B) ∪ (B \ A) := by
    ext i
    rw [mem_negSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, hA, hB]
    change (!(a.2 (b.1 i) != b.2 i)) = false ↔ _
    cases a.2 (b.1 i) <;> cases b.2 i <;> decide
  have hd : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr
    (fun i hi hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1)
  have hs₁ := Finset.card_sdiff_add_card_inter A B
  have hs₂ := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hs₂
  change (negSet (signedPermMul a b).2).card + 2 * (A ∩ B).card =
    (negSet a.2).card + B.card
  have hca : A.card = (negSet a.2).card := Finset.card_map _
  rw [he, Finset.card_union_of_disjoint hd]
  omega

private theorem negCount_inv {n : ℕ} (a : SignedPerm n) :
    negCount (signedPermInv a) = negCount a := by
  have he : negSet (signedPermInv a).2 = (negSet a.2).map a.1.toEmbedding := by
    ext i
    rw [mem_negSet]
    change a.2 (a.1.symm i) = false ↔ _
    simp [Finset.mem_map, mem_negSet, Equiv.apply_eq_iff_eq]
  exact (congrArg Finset.card he).trans (Finset.card_map _)

private theorem signedCount (n : ℕ) : Nat.card (SignedPerm n) = 2 ^ n * n.factorial := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

private def toggle {n : ℕ} (i : Fin n) (s : Fin n → Bool) (j : Fin n) : Bool :=
  if j = i then !(s j) else s j

private theorem toggle_toggle {n : ℕ} (i : Fin n) (s : Fin n → Bool) :
    toggle i (toggle i s) = s := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

private theorem toggle_even {n : ℕ} (i : Fin n) (w : SignedPerm n) :
    Even (negCount (w.1, toggle i w.2)) ↔ ¬ Even (negCount w) := by
  rcases w with ⟨p, s⟩
  cases h : s i
  · have he : negSet (toggle i s) = (negSet s).erase i := by
      ext j
      by_cases hj : j = i <;> simp [toggle, mem_negSet, hj, h]
    have hi : i ∈ negSet s := (mem_negSet _ _).mpr h
    have hp := Finset.card_pos.mpr ⟨i,hi⟩
    change Even (negSet (toggle i s)).card ↔ ¬ Even (negSet s).card
    rw [he, Finset.card_erase_of_mem hi, Nat.even_iff, Nat.even_iff]
    omega
  · have he : negSet (toggle i s) = insert i (negSet s) := by
      ext j
      by_cases hj : j = i <;> simp [toggle, mem_negSet, hj, h]
    have hi : i ∉ negSet s := by simp [mem_negSet, h]
    change Even (negSet (toggle i s)).card ↔ ¬ Even (negSet s).card
    rw [he, Finset.card_insert_of_notMem hi, Nat.even_iff, Nat.even_iff]
    omega

private def toggleEquiv {n : ℕ} (i : Fin n) : SignedPerm n ≃ SignedPerm n where
  toFun w := (w.1, toggle i w.2)
  invFun w := (w.1, toggle i w.2)
  left_inv w := Prod.ext rfl (toggle_toggle i w.2)
  right_inv w := Prod.ext rfl (toggle_toggle i w.2)

private noncomputable def signedHalf (n : ℕ) (hn : 1 ≤ n) :
    Bool × EvenSignedPerm n ≃ SignedPerm n := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let e : EvenSignedPerm n ≃ {w : SignedPerm n // ¬ Even (negCount w)} :=
    Equiv.subtypeEquiv (toggleEquiv i) (fun w => by
      change Even (negCount w) ↔ ¬ Even (negCount (w.1, toggle i w.2))
      rw [toggle_even, not_not])
  exact (Equiv.boolProdEquivSum _).trans
    (((Equiv.refl _).sumCongr e).trans (Equiv.sumCompl _))

private theorem evenCount (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (EvenSignedPerm n) = 2 ^ (n - 1) * n.factorial := by
  have h := Nat.card_congr (signedHalf n hn)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, signedCount] at h
  have he : n = (n-1) + 1 := by omega
  rw [show 2 ^ n = 2 ^ (n-1) * 2 by nth_rw 1 [he]; exact pow_succ _ _,
    Nat.mul_comm (2 ^ (n-1)) 2, Nat.mul_assoc] at h
  omega


private def onLabels {S T : Finset ℕ} (e : ↥S ≃o ↥T) (x : ℕ) : ℕ :=
  if h : x ∈ S then (e ⟨x,h⟩).1 else 0

private theorem onLabels_apply {S T : Finset ℕ} (e : ↥S ≃o ↥T)
    (x : ℕ) (hx : x ∈ S) : onLabels e x = (e ⟨x,hx⟩).1 := by
  simp [onLabels, hx]

private theorem relabel_spec {S T : Finset ℕ} (e : ↥S ≃o ↥T)
    {sh : List ℕ} {L : List (List ℕ)} (h : IsSYTOn S sh L) :
    IsSYTOn T sh (L.map (List.map (onLabels e))) := by
  let f := onLabels e
  have hf {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) : f x < f y := by
    rw [show f x = _ from onLabels_apply e x hx, show f y = _ from onLabels_apply e y hy]
    exact e.strictMono (show (⟨x,hx⟩ : ↥S) < ⟨y,hy⟩ from hlt)
  have hmem (i j : ℕ) (hi : i < L.length) (hj : j < (L[i]'hi).length) :
      (L[i]'hi)[j]'hj ∈ S := (h.2.2.2.2 _).mp (flat_coord.mpr ⟨i,hi,j,hj,rfl⟩)
  have he : (L.map (List.map f)).flatten = L.flatten.map f := List.map_flatten.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_map, ← h.1]
    apply List.map_congr_left
    intro r _
    simp
  · intro r hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_map]
    apply hf
    · exact (h.2.2.2.2 _).mp (List.mem_flatten.mpr ⟨r, hr', List.getElem_mem _⟩)
    · exact (h.2.2.2.2 _).mp (List.mem_flatten.mpr ⟨r, hr', List.getElem_mem _⟩)
    · exact (List.pairwise_iff_getElem.mp (h.2.1 r hr')) i j _ _ hij
  · intro i j hi hi' hj hj'
    simp only [List.getElem_map] at hj hj' ⊢
    exact hf (hmem i j _ _) (hmem (i+1) j _ _) (h.2.2.1 i j _ _ _ _)
  · rw [he]
    apply (List.nodup_map_iff_inj_on h.2.2.2.1).mpr
    intro x hx y hy hxy
    have hx' := (h.2.2.2.2 _).mp hx
    have hy' := (h.2.2.2.2 _).mp hy
    rw [show f x = (e ⟨x,hx'⟩).1 from onLabels_apply e x hx',
      show f y = (e ⟨y,hy'⟩).1 from onLabels_apply e y hy'] at hxy
    exact congrArg (fun p : ↥S => p.1) (e.injective (Subtype.ext hxy))
  · intro y
    rw [he, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := (h.2.2.2.2 _).mp hx
      change onLabels e x ∈ T
      rw [onLabels_apply e x hx']
      exact (e ⟨x,hx'⟩).2
    · intro hy
      let x := e.symm ⟨y,hy⟩
      exact ⟨x.1, (h.2.2.2.2 _).mpr x.2, by
        change onLabels e x.1 = y
        rw [onLabels_apply e x.1 x.2]
        exact congrArg (fun p : ↥T => p.1) (e.apply_symm_apply ⟨y,hy⟩)⟩

private theorem relabel_cancel {S T : Finset ℕ} (e : ↥S ≃o ↥T)
    {L : List (List ℕ)} (h : ∀ x ∈ L.flatten, x ∈ S) :
    (L.map (List.map (onLabels e))).map (List.map (onLabels e.symm)) = L := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id L]
  apply List.map_congr_left
  intro r hr
  dsimp [Function.comp_def]
  rw [List.map_map]
  conv_rhs => rw [← List.map_id r]
  apply List.map_congr_left
  intro x hx
  have hS := h x (List.mem_flatten.mpr ⟨r,hr,hx⟩)
  rw [Function.comp_apply, onLabels_apply e x hS, onLabels_apply e.symm _ (e ⟨x,hS⟩).2]
  exact congrArg (fun p : ↥S => p.1) (e.symm_apply_apply ⟨x,hS⟩)

private def relabel {S T : Finset ℕ} (e : ↥S ≃o ↥T) (sh : List ℕ) :
    {L : List (List ℕ) // IsSYTOn S sh L} ≃ {L : List (List ℕ) // IsSYTOn T sh L} where
  toFun L := ⟨L.1.map (List.map (onLabels e)), relabel_spec e L.2⟩
  invFun L := ⟨L.1.map (List.map (onLabels e.symm)), relabel_spec e.symm L.2⟩
  left_inv L := Subtype.ext (relabel_cancel e (fun x hx => (L.2.2.2.2.2 x).mp hx))
  right_inv L := Subtype.ext (relabel_cancel e.symm (fun x hx => (L.2.2.2.2.2 x).mp hx))

private noncomputable def standardize (S : Finset ℕ) (sh : List ℕ) (h : S.card = sh.sum) :
    SYT sh ≃ {L : List (List ℕ) // IsSYTOn S sh L} :=
  relabel (((Finset.range sh.sum).orderIsoOfFin (Finset.card_range _)).symm.trans
    (S.orderIsoOfFin h)) sh

private def vals {n : ℕ} (A : Finset (Fin n)) : Finset ℕ :=
  A.map ⟨Fin.val, Fin.val_injective⟩

private theorem mem_vals {n : ℕ} {A : Finset (Fin n)} {i : Fin n} :
    i.1 ∈ vals A ↔ i ∈ A := by
  simp [vals, Finset.mem_map, Fin.val_inj]

private theorem vals_card {n : ℕ} (A : Finset (Fin n)) : (vals A).card = A.card :=
  Finset.card_map _

private theorem vals_range {n : ℕ} {A : Finset (Fin n)} : vals A ⊆ Finset.range n := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_range.mpr i.2

private theorem vals_disjoint {n : ℕ} (A : Finset (Fin n)) :
    Disjoint (vals Aᶜ) (vals A) := by
  apply Finset.disjoint_left.mpr
  intro x h₁ h₂
  let i : Fin n := ⟨x, Finset.mem_range.mp (vals_range h₂)⟩
  exact (Finset.mem_compl.mp (mem_vals (i := i) |>.mp h₁)) (mem_vals.mp h₂)

private theorem vals_union {n : ℕ} (A : Finset (Fin n)) :
    vals Aᶜ ∪ vals A = Finset.range n := by
  apply Finset.Subset.antisymm (Finset.union_subset vals_range vals_range)
  intro x hx
  let i : Fin n := ⟨x, Finset.mem_range.mp hx⟩
  by_cases h : i ∈ A
  · exact Finset.mem_union_right _ (mem_vals.mpr h)
  · exact Finset.mem_union_left _ (mem_vals.mpr (Finset.mem_compl.mpr h : i ∈ Aᶜ))

private theorem card_compl_add {n : ℕ} (A : Finset (Fin n)) : Aᶜ.card + A.card = n := by
  have h := Finset.card_union_of_disjoint (vals_disjoint A)
  simpa only [vals_union, Finset.card_range, vals_card] using h.symm

private abbrev BiShapes (n : ℕ) :=
  { p : List ℕ × List ℕ // IsYoungShape p.1 ∧ IsYoungShape p.2 ∧ p.1.sum + p.2.sum = n }

private abbrev BiPairs (n : ℕ) :=
  Σ p : BiShapes n, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2

private abbrev OneSplit (n : ℕ) (p : List ℕ × List ℕ) :=
  Σ A : {A : Finset (Fin n) // A.card = p.2.sum}, SYT p.1 × SYT p.2

private theorem other_card {n : ℕ} (p : BiShapes n)
    (A : {A : Finset (Fin n) // A.card = p.1.2.sum}) :
    A.1ᶜ.card = p.1.1.sum := by
  have h := card_compl_add A.1
  rw [A.2] at h
  have := p.2.2.2
  omega

private noncomputable def oneSplitBuild {n : ℕ} (p : BiShapes n)
    (x : OneSplit n p.1) : SYBT n p.1.1 p.1.2 := by
  let q := standardize (vals x.1.1ᶜ) p.1.1 ((vals_card _).trans (other_card p x.1)) x.2.1
  let r := standardize (vals x.1.1) p.1.2 ((vals_card _).trans x.1.2) x.2.2
  exact ⟨(q.1, r.1), vals x.1.1ᶜ, vals x.1.1, vals_disjoint _, vals_union _, q.2, r.2⟩

private theorem oneSplit_set {n : ℕ} (p : BiShapes n) (x : OneSplit n p.1) (i : Fin n) :
    i ∈ x.1.1 ↔ i.1 ∈ (oneSplitBuild p x).1.2.flatten := by
  let r := standardize (vals x.1.1) p.1.2 ((vals_card _).trans x.1.2) x.2.2
  exact mem_vals.symm.trans ((r.2.2.2.2.2 i.1).symm)

private noncomputable def oneSplitEquiv {n : ℕ} (p : BiShapes n) :
    OneSplit n p.1 ≃ SYBT n p.1.1 p.1.2 := by
  classical
  refine Equiv.ofBijective (oneSplitBuild p) ⟨?_, ?_⟩
  · rintro ⟨A,t,u⟩ ⟨B,v,w⟩ h
    have hab : A = B := by
      apply Subtype.ext
      ext i
      exact (oneSplit_set p ⟨A,t,u⟩ i).trans
        (h ▸ (oneSplit_set p ⟨B,v,w⟩ i).symm)
    subst B
    congr 1
    apply Prod.ext
    · apply (standardize (vals A.1ᶜ) p.1.1 ((vals_card _).trans (other_card p A))).injective
      exact Subtype.ext (congrArg (fun q : SYBT n p.1.1 p.1.2 => q.1.1) h)
    · apply (standardize (vals A.1) p.1.2 ((vals_card _).trans A.2)).injective
      exact Subtype.ext (congrArg (fun q : SYBT n p.1.1 p.1.2 => q.1.2) h)
  · rintro ⟨⟨L,R⟩, S,T,hd,hu,hL,hR⟩
    let A : Finset (Fin n) := Finset.univ.filter (fun i => i.1 ∈ T)
    have hT : vals A = T := by
      ext j
      constructor
      · intro hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        exact (Finset.mem_filter.mp hi).2
      · intro hj
        have hj' : j ∈ Finset.range n := hu ▸ Finset.mem_union_right S hj
        exact mem_vals.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ
          (⟨j,Finset.mem_range.mp hj'⟩ : Fin n), hj⟩)
    have hS : vals Aᶜ = S := by
      ext j
      constructor
      · intro hj
        have hjs : j ∈ S ∪ T := hu.symm ▸ vals_range hj
        exact (Finset.mem_union.mp hjs).resolve_right (fun h =>
          Finset.disjoint_left.mp (vals_disjoint A) hj (hT ▸ h))
      · intro hj
        have hjs : j ∈ vals Aᶜ ∪ vals A := (vals_union A).symm ▸
          (hu ▸ Finset.mem_union_left T hj)
        exact (Finset.mem_union.mp hjs).resolve_right (fun h =>
          Finset.disjoint_left.mp hd hj (hT ▸ h))
    let a : {A : Finset (Fin n) // A.card = p.1.2.sum} :=
      ⟨A, (vals_card A).symm.trans ((congrArg Finset.card hT).trans (labelsCard hR))⟩
    let e := standardize (vals Aᶜ) p.1.1 ((vals_card _).trans (other_card p a))
    let f := standardize (vals A) p.1.2 ((vals_card _).trans a.2)
    let l : {L : List (List ℕ) // IsSYTOn (vals Aᶜ) p.1.1 L} := ⟨L, hS.symm ▸ hL⟩
    let r : {L : List (List ℕ) // IsSYTOn (vals A) p.1.2 L} := ⟨R, hT.symm ▸ hR⟩
    exact ⟨⟨a, e.symm l, f.symm r⟩, Subtype.ext (Prod.ext
      (congrArg Subtype.val (e.apply_symm_apply l))
      (congrArg Subtype.val (f.apply_symm_apply r)))⟩


private abbrev CutPair (n : ℕ) :=
  { t : Finset (Fin n) × Finset (Fin n) // t.1.card = t.2.card }

private abbrev Slices (n : ℕ) :=
  Σ t : CutPair n, (↥(t.1.1ᶜ) ≃ ↥(t.1.2ᶜ)) × (↥t.1.1 ≃ ↥t.1.2)

private theorem compl_card_eq {n : ℕ} (t : CutPair n) : t.1.1ᶜ.card = t.1.2ᶜ.card := by
  simp only [Finset.card_compl, t.2]

private def restrictPerm {n : ℕ} (p : Equiv.Perm (Fin n)) (A B : Finset (Fin n))
    (h : ∀ i, p i ∈ B ↔ i ∈ A) : ↥A ≃ ↥B where
  toFun i := ⟨p i.1, (h i.1).mpr i.2⟩
  invFun i := ⟨p.symm i.1, (h (p.symm i.1)).mp (by simpa using i.2)⟩
  left_inv i := Subtype.ext (p.symm_apply_apply i.1)
  right_inv i := Subtype.ext (p.apply_symm_apply i.1)

private def assemble {n : ℕ} {A B : Finset (Fin n)}
    (e : ↥Aᶜ ≃ ↥Bᶜ) (f : ↥A ≃ ↥B) : Equiv.Perm (Fin n) :=
  Equiv.subtypeCongr f
    (((Equiv.subtypeEquivRight (fun i : Fin n => Finset.mem_compl (a := i) (s := A))).symm.trans e).trans
      (Equiv.subtypeEquivRight (fun i : Fin n => Finset.mem_compl (a := i) (s := B))))

private theorem assemble_mem {n : ℕ} {A B : Finset (Fin n)}
    (e : ↥Aᶜ ≃ ↥Bᶜ) (f : ↥A ≃ ↥B) (i : Fin n) (hi : i ∈ A) :
    assemble e f i = (f ⟨i,hi⟩).1 := by
  simp [assemble, Equiv.subtypeCongr, Equiv.sumCompl, hi]

private theorem assemble_compl {n : ℕ} {A B : Finset (Fin n)}
    (e : ↥Aᶜ ≃ ↥Bᶜ) (f : ↥A ≃ ↥B) (i : Fin n) (hi : i ∉ A) :
    assemble e f i = (e ⟨i,Finset.mem_compl.mpr hi⟩).1 := by
  simp [assemble, Equiv.subtypeCongr, Equiv.sumCompl, hi, Equiv.subtypeEquivRight]
  rfl

private theorem assemble_iff {n : ℕ} {A B : Finset (Fin n)}
    (e : ↥Aᶜ ≃ ↥Bᶜ) (f : ↥A ≃ ↥B) (i : Fin n) :
    assemble e f i ∈ B ↔ i ∈ A := by
  by_cases h : i ∈ A
  · simp [assemble_mem e f i h, (f ⟨i,h⟩).2, h]
  · simp [assemble_compl e f i h, Finset.mem_compl.mp (e ⟨i,Finset.mem_compl.mpr h⟩).2, h]

private def sliceBuild {n : ℕ} (x : Slices n) : SignedPerm n :=
  (assemble x.2.1 x.2.2, signOf x.1.1.1)

private theorem slice_negCount {n : ℕ} (x : Slices n) :
    negCount (sliceBuild x) = x.1.1.1.card :=
  congrArg Finset.card ((signSets n).right_inv x.1.1.1)

private theorem slice_image {n : ℕ} (x : Slices n) :
    x.1.1.1.map (sliceBuild x).1.toEmbedding = x.1.1.2 := by
  ext i
  rw [Finset.mem_map_equiv, ← assemble_iff x.2.1 x.2.2 ((sliceBuild x).1.symm i)]
  change (sliceBuild x).1 ((sliceBuild x).1.symm i) ∈ x.1.1.2 ↔ _
  rw [Equiv.apply_symm_apply]

private noncomputable def sliceEquiv (n : ℕ) : Slices n ≃ SignedPerm n := by
  classical
  refine Equiv.ofBijective sliceBuild ⟨?_, ?_⟩
  · rintro ⟨⟨⟨A,B⟩, hab⟩, e,f⟩ ⟨⟨⟨C,D⟩, hcd⟩, g,k⟩ h
    have he : assemble e f = assemble g k := congrArg Prod.fst h
    have hs : signOf A = signOf C := congrArg Prod.snd h
    have hac : A = C := (signSets n).symm.injective hs
    subst C
    have hbd : B = D :=
      (slice_image ⟨⟨(A,B),hab⟩,e,f⟩).symm.trans
        ((congrArg (fun p : Equiv.Perm (Fin n) => A.map p.toEmbedding) he).trans
        (slice_image ⟨⟨(A,D),hcd⟩,g,k⟩))
    subst D
    congr 1
    apply Prod.ext
    · apply Equiv.ext
      intro i
      apply Subtype.ext
      have hi := Finset.mem_compl.mp i.2
      exact (assemble_compl e f i.1 hi).symm.trans
        ((congrArg (fun z : Equiv.Perm (Fin n) => z i.1) he).trans (assemble_compl g k i.1 hi))
    · apply Equiv.ext
      intro i
      apply Subtype.ext
      exact (assemble_mem e f i.1 i.2).symm.trans
        ((congrArg (fun z : Equiv.Perm (Fin n) => z i.1) he).trans (assemble_mem g k i.1 i.2))
  · rintro ⟨p,s⟩
    let A := negSet s
    let B := A.map p.toEmbedding
    have h (i : Fin n) : p i ∈ B ↔ i ∈ A := by
      change p i ∈ A.map p.toEmbedding ↔ i ∈ A
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    have hp (i : Fin n) : p i ∈ Bᶜ ↔ i ∈ Aᶜ := by
      simp [h]
    refine ⟨⟨⟨(A,B),(Finset.card_map _).symm⟩, restrictPerm p _ _ hp,
      restrictPerm p _ _ h⟩, Prod.ext ?_ ((signSets n).left_inv s)⟩
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ A
    · exact assemble_mem _ _ i hi
    · exact assemble_compl _ _ i hi

private abbrev SplitOrdinary (n : ℕ) :=
  Σ t : CutPair n, ordinaryPairs t.1.1ᶜ.card × ordinaryPairs t.1.1.card

private noncomputable def sliceOrdinary (n : ℕ) : Slices n ≃ SplitOrdinary n :=
  Equiv.sigmaCongrRight (fun t =>
    ((Equiv.equivCongr t.1.1ᶜ.equivFin
        (t.1.2ᶜ.equivFin.trans (finCongr (compl_card_eq t).symm))).trans
      (ordinaryEquiv _)).prodCongr
      ((Equiv.equivCongr t.1.1.equivFin
        (t.1.2.equivFin.trans (finCongr t.2.symm))).trans (ordinaryEquiv _)))

private abbrev SplitBitableaux (n : ℕ) :=
  Σ p : BiShapes n, OneSplit n p.1 × OneSplit n p.1

private def interleave {n : ℕ} : SplitOrdinary n ≃ SplitBitableaux n where
  toFun := fun ⟨⟨(A,B),hd⟩, ⟨s,p,q⟩, ⟨t,r,u⟩⟩ =>
    ⟨⟨(s.1,t.1),s.2.1,t.2.1,by rw [s.2.2,t.2.2]; exact card_compl_add A⟩,
      ⟨⟨A,t.2.2.symm⟩,p,r⟩, ⟨⟨B,hd.symm.trans t.2.2.symm⟩,q,u⟩⟩
  invFun := fun ⟨s, ⟨A,p,r⟩, ⟨B,q,u⟩⟩ =>
    ⟨⟨(A.1,B.1),A.2.trans B.2.symm⟩,
      ⟨⟨s.1.1,s.2.1,(other_card s A).symm⟩,p,q⟩,
      ⟨⟨s.1.2,s.2.2.1,A.2.symm⟩,r,u⟩⟩
  left_inv := by
    rintro ⟨⟨⟨A,B⟩, hd⟩, ⟨⟨s,hs,hs'⟩,p,q⟩, ⟨⟨t,ht,ht'⟩,r,u⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨⟨s,t⟩,hs,ht,hn⟩, ⟨⟨A,hA⟩,p,r⟩, ⟨⟨B,hB⟩,q,u⟩⟩
    rfl

private noncomputable def splitBi (n : ℕ) : SplitBitableaux n ≃ BiPairs n :=
  Equiv.sigmaCongrRight (fun p => (oneSplitEquiv p).prodCongr (oneSplitEquiv p))

private noncomputable def sliceBi (n : ℕ) : Slices n ≃ BiPairs n :=
  ((sliceOrdinary n).trans interleave).trans (splitBi n)

private noncomputable def signedBi (n : ℕ) : SignedPerm n ≃ BiPairs n :=
  (sliceEquiv n).symm.trans (sliceBi n)

private theorem sliceBi_size {n : ℕ} (x : Slices n) :
    (sliceBi n x).1.1.2.sum = x.1.1.1.card := by
  change ((sliceOrdinary n x).2.2.1.1).sum = x.1.1.1.card
  exact (sliceOrdinary n x).2.2.1.2.2

private theorem signedBi_parity {n : ℕ} (w : SignedPerm n) :
    Even (negCount w) ↔ Even (signedBi n w).1.1.2.sum := by
  let x := (sliceEquiv n).symm w
  have h : sliceBuild x = w := (sliceEquiv n).apply_symm_apply w
  change Even (negCount w) ↔ Even (sliceBi n x).1.1.2.sum
  rw [sliceBi_size x, ← h, slice_negCount]

private noncomputable def evenBi (n : ℕ) :
    EvenSignedPerm n ≃
      Σ p : { p : List ℕ × List ℕ //
          IsYoungShape p.1 ∧ IsYoungShape p.2 ∧
          p.1.sum + p.2.sum = n ∧ Even p.2.sum },
        SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2 := by
  let e := Equiv.subtypeEquiv (p := fun w => Even (negCount w))
    (q := fun x : BiPairs n => Even x.1.1.2.sum) (signedBi n) signedBi_parity
  refine e.trans ?_
  exact
    { toFun := fun ⟨⟨p,q,r⟩,h⟩ => ⟨⟨p.1,p.2.1,p.2.2.1,p.2.2.2,h⟩,q,r⟩
      invFun := fun ⟨p,q,r⟩ => ⟨⟨⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩,q,r⟩,p.2.2.2.2⟩
      left_inv := by rintro ⟨⟨⟨p, hp⟩, q,r⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨p, hp⟩, q,r⟩; rfl }


private def swapBi (n : ℕ) (a b : List ℕ) : SYBT n a b ≃ SYBT n b a where
  toFun P := ⟨P.1.swap, by
    obtain ⟨S,T,h,u,p,q⟩ := P.2
    exact ⟨T,S,h.symm,(Finset.union_comm _ _).trans u,q,p⟩⟩
  invFun P := ⟨P.1.swap, by
    obtain ⟨S,T,h,u,p,q⟩ := P.2
    exact ⟨T,S,h.symm,(Finset.union_comm _ _).trans u,q,p⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem zero_swap {n : ℕ} (hn : 1 ≤ n) {sh : List ℕ} (P : SYBT n sh sh) :
    0 ∈ (swapBi n sh sh P).1.1.flatten ↔ ¬ 0 ∈ P.1.1.flatten := by
  obtain ⟨S,T,hd,hu,hS,hT⟩ := P.2
  change 0 ∈ P.1.2.flatten ↔ ¬ 0 ∈ P.1.1.flatten
  rw [hS.2.2.2.2, hT.2.2.2.2]
  have hm : 0 ∈ S ∪ T := hu.symm ▸ Finset.mem_range.mpr (by omega)
  exact ⟨fun ht hs => Finset.disjoint_left.mp hd hs ht,
    fun hs => (Finset.mem_union.mp hm).resolve_left hs⟩

private noncomputable def plusBi (n : ℕ) (hn : 1 ≤ n) (sh : List ℕ) :
    Bool × SYBTPlus n sh ≃ SYBT n sh sh := by
  classical
  let p := fun P : SYBT n sh sh => 0 ∈ P.1.1.flatten
  let e : SYBTPlus n sh ≃ { P : SYBT n sh sh // ¬ p P } :=
    Equiv.subtypeEquiv (swapBi n sh sh) (fun P => by
      change p P ↔ ¬ (0 ∈ (swapBi n sh sh P).1.1.flatten)
      rw [zero_swap hn, not_not])
  exact (Equiv.boolProdEquivSum _).trans
    (((Equiv.refl _).sumCongr e).trans (Equiv.sumCompl p))

private theorem plusCount (n : ℕ) (hn : 1 ≤ n) (sh : List ℕ) :
    2 * Nat.card (SYBTPlus n sh) = Nat.card (SYBT n sh sh) := by
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    using Nat.card_congr (plusBi n hn sh)

private abbrev OrderedShapes (n : ℕ) :=
  { p : List ℕ × List ℕ // IsYoungShape p.1 ∧ IsYoungShape p.2 ∧
    p.1.sum + p.2.sum = n ∧ p.1 < p.2 }

private abbrev EqualShapes (n : ℕ) :=
  { sh : List ℕ // IsYoungShape sh ∧ 2 * sh.sum = n }

private abbrev OrderedPairs (n : ℕ) :=
  Σ p : OrderedShapes n, SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2

private abbrev EqualPairs (n : ℕ) :=
  Σ sh : EqualShapes n, SYBT n sh.1 sh.1 × SYBT n sh.1 sh.1

private abbrev EqualPlusPairs (n : ℕ) :=
  Σ sh : EqualShapes n, Bool × (SYBTPlus n sh.1 × SYBTPlus n sh.1)

private def unsort {n : ℕ} : (Bool × OrderedShapes n) ⊕ EqualShapes n → BiShapes n
  | Sum.inl (false, p) => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩
  | Sum.inl (true, p) => ⟨p.1.swap,p.2.2.1,p.2.1,(Nat.add_comm _ _).trans p.2.2.2.1⟩
  | Sum.inr s => ⟨(s.1,s.1),s.2.1,s.2.1,(two_mul _).symm.trans s.2.2⟩

private noncomputable def shapeUnsort (n : ℕ) :
    ((Bool × OrderedShapes n) ⊕ EqualShapes n) ≃ BiShapes n := by
  classical
  let sort : BiShapes n → (Bool × OrderedShapes n) ⊕ EqualShapes n := fun p =>
    if h : p.1.1 < p.1.2 then Sum.inl (false, ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,h⟩)
    else if h' : p.1.2 < p.1.1 then
      Sum.inl (true, ⟨p.1.swap,p.2.2.1,p.2.1,(Nat.add_comm _ _).trans p.2.2.2,h'⟩)
    else
      have he := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
      Sum.inr ⟨p.1.1,p.2.1, by
        rw [two_mul]
        exact (congrArg (fun sh : List ℕ => p.1.1.sum + sh.sum) he).trans p.2.2.2⟩
  refine ⟨unsort,sort,?_,?_⟩
  · rintro (⟨b,⟨⟨a,c⟩,ha,hc,hn,hlt⟩⟩ | ⟨a,ha,hn⟩)
    · cases b <;> simp [sort, unsort, Prod.swap, hlt, not_lt_of_gt hlt]
    · simp [sort, unsort]
  · rintro ⟨⟨a,c⟩,ha,hc,hn⟩
    by_cases h : a < c
    · simp [sort, unsort, h]
    · by_cases h' : c < a
      · simp [sort, unsort, h, h']
      · have he : a = c := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
        subst c
        simp [sort, unsort]

private def sumIndex {α β : Type} (P : α ⊕ β → Type) :
    ((Σ a : α, P (Sum.inl a)) ⊕ (Σ b : β, P (Sum.inr b))) ≃ Σ i, P i where
  toFun
    | Sum.inl ⟨a, x⟩ => ⟨Sum.inl a, x⟩
    | Sum.inr ⟨b, x⟩ => ⟨Sum.inr b, x⟩
  invFun
    | ⟨Sum.inl a, x⟩ => Sum.inl ⟨a,x⟩
    | ⟨Sum.inr b, x⟩ => Sum.inr ⟨b,x⟩
  left_inv := by rintro (⟨a,x⟩ | ⟨b,x⟩) <;> rfl
  right_inv := by rintro ⟨a | b,x⟩ <;> rfl

private def orderedUnsort (n : ℕ) (b : Bool) (p : OrderedShapes n) :
    (SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2) ≃
      (SYBT n (unsort (Sum.inl (b,p))).1.1 (unsort (Sum.inl (b,p))).1.2 ×
        SYBT n (unsort (Sum.inl (b,p))).1.1 (unsort (Sum.inl (b,p))).1.2) := by
  cases b
  · exact Equiv.refl _
  · exact (swapBi n p.1.1 p.1.2).prodCongr (swapBi n p.1.1 p.1.2)

private noncomputable def unsortBi (n : ℕ) :
    ((Bool × OrderedPairs n) ⊕ EqualPairs n) ≃ BiPairs n := by
  let P (i : (Bool × OrderedShapes n) ⊕ EqualShapes n) :=
    SYBT n (unsort i).1.1 (unsort i).1.2 × SYBT n (unsort i).1.1 (unsort i).1.2
  let e : Bool × OrderedPairs n ≃ (Σ a : Bool × OrderedShapes n, P (Sum.inl a)) :=
    { toFun := fun ⟨b,p,t⟩ => ⟨(b,p), orderedUnsort n b p t⟩
      invFun := fun ⟨⟨b,p⟩,t⟩ => ⟨b,p,(orderedUnsort n b p).symm t⟩
      left_inv := by rintro ⟨b,p,t⟩; simp
      right_inv := by rintro ⟨⟨b,p⟩,t⟩; simp }
  exact (e.sumCongr (Equiv.refl (EqualPairs n))).trans
    ((sumIndex P).trans (Equiv.sigmaCongr (shapeUnsort n) (fun _ => Equiv.refl _)))

private def uncollectTwo (A B C D : Type) :
    A × (B × (C × D)) ≃ (A × C) × (B × D) where
  toFun := fun ⟨a,b,c,d⟩ => ⟨⟨a,c⟩,⟨b,d⟩⟩
  invFun := fun ⟨⟨a,c⟩,⟨b,d⟩⟩ => ⟨a,b,c,d⟩
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by rintro ⟨⟨a,c⟩,⟨b,d⟩⟩; rfl

private noncomputable def equalDouble (n : ℕ) (hn : 1 ≤ n) :
    Bool × EqualPlusPairs n ≃ EqualPairs n :=
  collectProduct.symm.trans (Equiv.sigmaCongrRight (fun s =>
    (uncollectTwo Bool Bool (SYBTPlus n s.1) (SYBTPlus n s.1)).trans
      ((plusBi n hn s.1).prodCongr (plusBi n hn s.1))))

private noncomputable def cliffDouble (n : ℕ) (hn : 1 ≤ n) :
    Bool × CliffordPairs n ≃ BiPairs n :=
  (Equiv.prodSumDistrib Bool (OrderedPairs n) (EqualPlusPairs n)).trans
    (((Equiv.refl _).sumCongr (equalDouble n hn)).trans (unsortBi n))

private theorem cliffEquiv (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (EvenSignedPerm n ≃ CliffordPairs n) := by
  classical
  let e := (signedHalf n hn).trans ((signedBi n).trans (cliffDouble n hn).symm)
  haveI : Finite (Bool × CliffordPairs n) := Finite.of_equiv _ e
  haveI : Finite (CliffordPairs n) :=
    Finite.of_injective (fun c => (false,c)) (fun _ _ h => congrArg Prod.snd h)
  letI := Fintype.ofFinite (CliffordPairs n)
  have h := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  exact ⟨Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    omega)⟩

end OMA.Mo301569

theorem OMA.solution : type_of% @OMA.S_mo_301569.main := by
  open OMA.Mo301569 in
  refine ⟨fun n => ⟨ordinaryEquiv n⟩, fun n => ⟨⟨signedBi n⟩, signedCount n⟩, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, evenCount n, ⟨evenBi n⟩⟩
    · intro a b
      have h := negCount_mul a.1 b.1
      have ha := Nat.even_iff.mp a.2
      have hb := Nat.even_iff.mp b.2
      rw [Nat.even_iff]
      omega
    · intro a
      rw [negCount_inv]
      exact a.2
  · intro n hn
    exact ⟨fun sh _ _ => plusCount n hn sh, cliffEquiv n hn⟩
