import OMAStatements.S_wpc_new_digraph_reconstruction_conjecture

/-!
# Reconstruction from a vertex missing an incidence type

A card removes one of four possible incidence types at each surviving vertex.
When a deleted vertex has no digon, or is adjacent in at least one direction
to every other vertex, only three types can occur. The same restriction
holds in its matched card: double-counting copies of an unordered pair in
the deck recovers the total number of digons or nonneighbor pairs, and
the card count then recovers the number incident to the deleted vertex.

For either three-type set, two distinct deleted-incidence types change
the full (out-degree, in-degree) by a nonzero pair in [-1,1]^2 with
nonpositive coordinate product. If the full degree spectrum has no
such pair of profiles, every card isomorphism at the selected vertex
extends to the whole digraph.

The remaining branches concern digraphs with all vertices incident to
both extreme types, and digraphs whose degree-pair spectrum allows an
ambiguous recovery even at a vertex missing one of these types.
-/

namespace OMA.R_wpc_new_digraph_reconstruction_conjecture_R2

open OMA.S_wpc_new_digraph_reconstruction_conjecture
open scoped Classical

private theorem eraseCount {V : Type} [Fintype V] (P : V → Prop) (v : V) :
    (Finset.univ.filter P).card = (if P v then 1 else 0) +
      ∑ a : {x // x ≠ v}, if P a then 1 else 0 := by
  classical
  have h := (Equiv.optionSubtypeNe v).sum_comp (fun x => if P x then (1 : ℕ) else 0)
  rw [Fintype.sum_option] at h
  simpa using h.symm

private theorem countChange {V W : Type} [Fintype V] [Fintype W] (v : V) (w : W)
    (e : {x // x ≠ v} ≃ {y // y ≠ w}) (P : V → Prop) (Q : W → Prop)
    (hp : ∀ x, P x.val ↔ Q (e x).val) :
    ((Finset.univ.filter P).card : ℤ) - ((Finset.univ.filter Q).card : ℤ) =
      (if P v then 1 else 0) - (if Q w then 1 else 0) := by
  classical
  have h := e.sum_comp (fun a => if Q a.val then (1 : ℕ) else 0)
  simp_rw [← hp] at h
  have hP := eraseCount P v
  have hQ := eraseCount Q w
  rw [h] at hP
  by_cases h₁ : P v <;> by_cases h₂ : Q w <;> simp_all

private theorem cardSumEq {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W)
    (A : V → V → Prop) (B : W → W → Prop) (h : ∀ a b, A a b ↔ B (e a) (e b)) :
    (∑ a : V, ∑ b : V, if A a b then (1 : ℕ) else 0) =
      ∑ a : W, ∑ b : W, if B a b then (1 : ℕ) else 0 := by
  classical
  symm
  calc
    _ = ∑ a : V, ∑ b : W, if B (e a) b then (1 : ℕ) else 0 := (e.sum_comp _).symm
    _ = ∑ a : V, ∑ b : V, if B (e a) (e b) then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact (e.sum_comp _).symm
    _ = _ := by simp_rw [← h]

private theorem countExcluded {V : Type} [Fintype V] (A : V → V → Prop) (v : V) :
    (∑ a : {x : V // x ≠ v}, ∑ b : {x : V // x ≠ v}, if A a b then (1 : ℕ) else 0) =
      ∑ a : V, ∑ b : V, if a ≠ v ∧ b ≠ v ∧ A a b then (1 : ℕ) else 0 := by
  classical
  let S : Finset V := Finset.univ.filter (· ≠ v)
  have hS (x : V) : x ∈ S ↔ x ≠ v := by simp [S]
  have hsub (f : V → ℕ) : (∑ a : {x : V // x ≠ v}, f a.val) = ∑ a ∈ S, f a :=
    (Finset.sum_subtype S hS f).symm
  have hrow (a : V) : (∑ b : {x : V // x ≠ v}, if A a b then (1 : ℕ) else 0) =
      ∑ b : V, if b ≠ v ∧ A a b then (1 : ℕ) else 0 := by
    rw [hsub (fun b => if A a b then 1 else 0)]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b = v <;> simp [hb]
  simp_rw [hrow]
  rw [hsub (fun a => ∑ b : V, if b ≠ v ∧ A a b then (1 : ℕ) else 0)]
  unfold S
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a = v <;> simp [ha]

private theorem twoExclusions {V : Type} [Fintype V] (A : V → V → Prop)
    (diag : ∀ a, ¬ A a a) :
    (∑ v : V, ∑ a : {x : V // x ≠ v}, ∑ b : {x : V // x ≠ v},
      if A a b then (1 : ℕ) else 0) =
      (Fintype.card V - 2) * ∑ a : V, ∑ b : V, if A a b then (1 : ℕ) else 0 := by
  classical
  simp_rw [countExcluded]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : A a b
  · have hne : a ≠ b := by rintro rfl; exact diag a hab
    have hf : (Finset.univ.filter (fun v : V => a ≠ v ∧ b ≠ v)) =
        (Finset.univ.erase a).erase b := by
      ext v
      simp [and_comm, eq_comm]
    have hb : b ∈ (Finset.univ : Finset V).erase a := by simp [hne.symm]
    simp [hab, hf, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
    omega
  · simp [hab]

private theorem splitSum {V : Type} [Fintype V] (f : V → ℕ) (v : V) :
    (∑ a : V, f a) = f v + ∑ a : {x : V // x ≠ v}, f a := by
  classical
  have h := (Equiv.optionSubtypeNe v).sum_comp f
  rw [Fintype.sum_option] at h
  simpa using h.symm

private theorem pairCountRemove {V : Type} [Fintype V] (A : V → V → Prop) (v : V)
    (diag : ¬ A v v) (symm : ∀ a b, A a b ↔ A b a) :
    (∑ a : V, ∑ b : V, if A a b then (1 : ℕ) else 0) =
      (∑ a : {x : V // x ≠ v}, ∑ b : {x : V // x ≠ v},
        if A a b then (1 : ℕ) else 0) +
      2 * (Finset.univ.filter (A v)).card := by
  classical
  have hS (a : V) := splitSum (fun b => if A a b then (1 : ℕ) else 0) v
  rw [splitSum (fun a => ∑ b : V, if A a b then (1 : ℕ) else 0) v]
  simp_rw [hS, Finset.sum_add_distrib]
  have hsym : (∑ a : {x : V // x ≠ v}, if A a v then (1 : ℕ) else 0) =
      ∑ a : {x : V // x ≠ v}, if A v a then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    rw [symm a v]
  rw [hsym, eraseCount (A v) v]
  simp only [diag, if_false, zero_add]
  omega

private theorem rootRelationCount {V W : Type} [Fintype V] [Fintype W]
    (D : Digraph V) (E : Digraph W) (f : V ≃ W) (v : V)
    (A : V → V → Prop) (B : W → W → Prop)
    (zD : ∀ a, ¬ A a a) (zE : ∀ a, ¬ B a a)
    (symD : ∀ a b, A a b ↔ A b a) (symE : ∀ a b, B a b ↔ B b a)
    (hcard : 3 ≤ Fintype.card V) (h : ∀ a, CardsIso D E a (f a))
    (he : ∀ a (x y : {x // x ≠ a}),
      A x.val y.val ↔ B ((h a).some x).val ((h a).some y).val) :
    (@Finset.filter V (A v) (Classical.decPred _) Finset.univ).card =
      (@Finset.filter W (B (f v)) (Classical.decPred _) Finset.univ).card := by
  classical
  let M := (∑ a : V, ∑ b : V, @ite ℕ (A a b) (Classical.propDecidable (A a b)) 1 0)
  let N := (∑ a : W, ∑ b : W, @ite ℕ (B a b) (Classical.propDecidable (B a b)) 1 0)
  let cardA := fun v => ∑ a : {x : V // x ≠ v}, ∑ b : {x : V // x ≠ v},
    @ite ℕ (A a b) (Classical.propDecidable (A a b)) 1 0
  let cardB := fun v => ∑ a : {x : W // x ≠ v}, ∑ b : {x : W // x ≠ v},
    @ite ℕ (B a b) (Classical.propDecidable (B a b)) 1 0
  have eqCard (a : V) : cardA a = cardB (f a) := by
    let e := (h a).some
    exact cardSumEq e.toEquiv (fun x y => A x.val y.val) (fun x y => B x.val y.val) (he a)
  have em : ∑ a : V, cardA a = ∑ a : W, cardB a := by
    simp_rw [eqCard]
    exact f.sum_comp cardB
  have eDA : ∑ a : V, cardA a = (Fintype.card V - 2) * M := by simpa only [cardA, M] using twoExclusions A zD
  have eDB : ∑ a : W, cardB a = (Fintype.card W - 2) * N := by simpa only [cardB, N] using twoExclusions B zE
  rw [eDA, eDB] at em
  rw [← Fintype.card_congr f] at em
  have eMN : M = N := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - 2) em
  let R := @Finset.filter V (A v) (Classical.decPred _) Finset.univ
  let Q := @Finset.filter W (B (f v)) (Classical.decPred _) Finset.univ
  have rD : M = cardA v + 2 * R.card := by
    simpa only [M, cardA, R, Classical.decPred] using pairCountRemove A v (zD v) symD
  have rE : N = cardB (f v) + 2 * Q.card := by
    simpa only [N, cardB, Q, Classical.decPred] using pairCountRemove B (f v) (zE _) symE
  rw [eqCard] at rD
  change R.card = Q.card
  omega

private theorem rootRelationAbsent {V W : Type} [Fintype V] [Fintype W]
    (D : Digraph V) (E : Digraph W) (f : V ≃ W) (v : V)
    (A : V → V → Prop) (B : W → W → Prop)
    (zD : ∀ a, ¬ A a a) (zE : ∀ a, ¬ B a a)
    (symD : ∀ a b, A a b ↔ A b a) (symE : ∀ a b, B a b ↔ B b a)
    (hcard : 3 ≤ Fintype.card V) (h : ∀ a, CardsIso D E a (f a))
    (he : ∀ a (x y : {x // x ≠ a}),
      A x.val y.val ↔ B ((h a).some x).val ((h a).some y).val)
    (hv : ∀ a, ¬ A v a) : ∀ b, ¬ B (f v) b := by
  classical
  have hcount := rootRelationCount D E f v A B zD zE symD symE hcard h he
  have hz : (@Finset.filter V (A v) (Classical.decPred _) Finset.univ).card = 0 := by
    simp [hv]
  rw [hz] at hcount
  intro b hb
  have hm := (@Finset.mem_filter W (B (f v)) (Classical.decPred _) Finset.univ b).mpr
    ⟨Finset.mem_univ _, hb⟩
  rw [Finset.card_eq_zero.mp hcount.symm] at hm
  exact Finset.notMem_empty _ hm

private theorem compareRoot {V W : Type} [Fintype V] [Fintype W]
    (D : Digraph V) (E : Digraph W) (f : V ≃ W) (v : V)
    (hD : ∀ a, ¬ D.Adj a a) (hE : ∀ a, ¬ E.Adj a a)
    (hcard : 3 ≤ Fintype.card V) (h : ∀ a, CardsIso D E a (f a))
    (hv : (∀ a, D.Adj a v → ¬ D.Adj v a) ∨
      (∀ a, a ≠ v → D.Adj a v ∨ D.Adj v a)) :
    ((∀ a, D.Adj a v → ¬ D.Adj v a) ∧ (∀ b, E.Adj b (f v) → ¬ E.Adj (f v) b)) ∨
    ((∀ a, a ≠ v → D.Adj a v ∨ D.Adj v a) ∧
      (∀ b, b ≠ f v → E.Adj b (f v) ∨ E.Adj (f v) b)) := by
  rcases hv with hv | hv
  · refine Or.inl ⟨hv, ?_⟩
    let A := fun a b => D.Adj a b ∧ D.Adj b a
    let B := fun a b => E.Adj a b ∧ E.Adj b a
    have hrel (a : V) (x y : {x // x ≠ a}) :
        A x.val y.val ↔ B ((h a).some x).val ((h a).some y).val :=
      and_congr (h a).some.map_rel_iff.symm (h a).some.map_rel_iff.symm
    have hh := rootRelationAbsent D E f v A B
      (fun a hab => hD a hab.1) (fun b hab => hE b hab.1)
      (fun _ _ => and_comm) (fun _ _ => and_comm) hcard h hrel
      (fun a ha => hv a ha.2 ha.1)
    intro b hb hb'
    exact hh b ⟨hb', hb⟩
  · refine Or.inr ⟨hv, ?_⟩
    let A := fun a b => a ≠ b ∧ ¬ D.Adj a b ∧ ¬ D.Adj b a
    let B := fun a b => a ≠ b ∧ ¬ E.Adj a b ∧ ¬ E.Adj b a
    have hrel (a : V) (x y : {x // x ≠ a}) :
        A x.val y.val ↔ B ((h a).some x).val ((h a).some y).val := by
      let e := (h a).some
      have hne : x.val ≠ y.val ↔ (e x).val ≠ (e y).val := by
        have hx : x.val ≠ y.val ↔ x ≠ y := Subtype.val_injective.ne_iff
        have hy : (e x).val ≠ (e y).val ↔ e x ≠ e y := Subtype.val_injective.ne_iff
        rw [hx, hy, e.injective.ne_iff]
      exact and_congr hne (and_congr (not_congr e.map_rel_iff.symm)
        (not_congr e.map_rel_iff.symm))
    have hh := rootRelationAbsent D E f v A B
      (fun a hab => hab.1 rfl) (fun b hab => hab.1 rfl)
      (fun _ _ => and_congr ne_comm and_comm) (fun _ _ => and_congr ne_comm and_comm)
      hcard h hrel (fun a ha => (hv a ha.1.symm).elim ha.2.2 ha.2.1)
    intro b hb
    by_contra! hn
    exact hh b ⟨hb.symm, hn.2, hn.1⟩

private theorem reconstructSmall {V W : Type} [Fintype V] [Fintype W]
    (D : Digraph V) (E : Digraph W) (f : V ≃ W)
    (hD : ∀ a, ¬ D.Adj a a) (hE : ∀ a, ¬ E.Adj a a)
    (hcard : Fintype.card V ≤ 2)
    (h : ∀ a, outDeg D a = outDeg E (f a)) :
    Nonempty (D.Adj ≃r E.Adj) := by
  classical
  have allV (a b : V) (hne : a ≠ b) (x : V) : x = a ∨ x = b := by
    by_contra! hx
    have hh : ({a,b,x} : Finset V).card ≤ Finset.univ.card :=
      Finset.card_le_card (Finset.subset_univ _)
    have hthree : ({a,b,x} : Finset V).card = 3 := by simp [hne, hx.1.symm, hx.2.symm]
    rw [hthree, Finset.card_univ] at hh
    omega
  have cardTest {U : Type} [Fintype U] (P : U → Prop) (a b : U)
      (h₁ : ¬ P a) (all : ∀ x, x = a ∨ x = b) :
      (Finset.univ.filter P).card = if P b then 1 else 0 := by
    by_cases hb : P b
    · have ff : (Finset.univ.filter P) = {b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx
          rcases all x with rfl | h
          · exact (h₁ hx).elim
          · exact h
        · rintro rfl
          exact hb
      simp [ff, hb]
    · have ff : (Finset.univ.filter P) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rcases all x with rfl | rfl <;> assumption
      simp [ff, hb]
  refine ⟨⟨f, ?_⟩⟩
  intro a b
  by_cases hn : a = b
  · subst b
    simp [hD, hE]
  have hd := cardTest (D.Adj a) a b (hD a) (allV a b hn)
  have he := cardTest (E.Adj (f a)) (f a) (f b) (hE (f a)) (fun x => by
    obtain ⟨y, rfl⟩ := f.surjective x
    rcases allV a b hn y with rfl | rfl <;> simp)
  have hh := h a
  unfold outDeg at hh
  rw [hd, he] at hh
  by_cases h₁ : D.Adj a b <;> by_cases h₂ : E.Adj (f a) (f b) <;> simp_all

private theorem reconstructSeparated {V W : Type} [Fintype V] [Fintype W]
    (D : Digraph V) (E : Digraph W) (f : V ≃ W)
    (hD : ∀ a, ¬ D.Adj a a) (hE : ∀ a, ¬ E.Adj a a)
    (root : ∃ v, (∀ a, D.Adj a v → ¬ D.Adj v a) ∨
      (∀ a, a ≠ v → D.Adj a v ∨ D.Adj v a))
    (gap : ∀ a b : V,
      let o : ℤ := (outDeg D a : ℤ) - outDeg D b;
      let i : ℤ := (inDeg D a : ℤ) - inDeg D b;
      -1 ≤ o → o ≤ 1 → -1 ≤ i → i ≤ 1 → o * i ≤ 0 → o = 0 ∧ i = 0)
    (h : ∀ a, CardsIso D E a (f a) ∧ outDeg D a = outDeg E (f a) ∧
      inDeg D a = inDeg E (f a)) : Nonempty (D.Adj ≃r E.Adj) := by
  classical
  by_cases small : Fintype.card V ≤ 2
  · exact reconstructSmall D E f hD hE small (fun a => (h a).2.1)
  have hlarge : 3 ≤ Fintype.card V := by omega
  obtain ⟨v, hv⟩ := root
  have states := compareRoot D E f v hD hE hlarge (fun a => (h a).1) hv
  let e := (h v).1.some
  let F := ((Equiv.optionSubtypeNe v).symm.trans e.toEquiv.optionCongr).trans
      (Equiv.optionSubtypeNe (f v))
  have self : F v = f v := by simp [F]
  have other (a : {x // x ≠ v}) : F a.val = (e a).val := by
    simp [F, Equiv.optionSubtypeNe_symm_of_ne a.property]
  have restore (a : {x // x ≠ v}) :
      (D.Adj a.val v ↔ E.Adj (e a).val (f v)) ∧
      (D.Adj v a.val ↔ E.Adj (f v) (e a).val) := by
    have ho := countChange v (f v) e.toEquiv (D.Adj a.val) (E.Adj (e a).val)
      (fun b => e.map_rel_iff.symm)
    have hi := countChange v (f v) e.toEquiv (fun b => D.Adj b a.val)
      (fun b => E.Adj b (e a).val) (fun b => e.map_rel_iff.symm)
    change ((outDeg D a.val : ℤ) - outDeg E (e a).val) = _ at ho
    change ((inDeg D a.val : ℤ) - inDeg E (e a).val) = _ at hi
    let u := f.symm (e a).val
    have hfu : f u = (e a).val := f.apply_symm_apply _
    have huO := (h u).2.1
    have huI := (h u).2.2
    rw [hfu] at huO huI
    rw [← huO] at ho
    rw [← huI] at hi
    have hg := gap a.val u
    dsimp only at hg
    by_cases h₀ : D.Adj a.val v <;> by_cases h₁ : D.Adj v a.val <;>
      by_cases h₂ : E.Adj (e a).val (f v) <;> by_cases h₃ : E.Adj (f v) (e a).val
    all_goals simp [h₀, h₁, h₂, h₃] at ho hi ⊢
    all_goals try (rw [ho, hi] at hg; norm_num at hg)
    all_goals rcases states with ⟨hd, he⟩ | ⟨hd, he⟩
    all_goals first
      | exact (hd _ h₀ h₁).elim
      | exact (he _ h₂ h₃).elim
      | exact (hd _ a.property).elim (fun ha => (h₀ ha).elim) (fun ha => (h₁ ha).elim)
      | exact (he _ (e a).property).elim (fun ha => (h₂ ha).elim) (fun ha => (h₃ ha).elim)
  refine ⟨{ toEquiv := F, map_rel_iff' := ?_ }⟩
  intro a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · simp [ha, hb, self, hD, hE]
  · subst a; rw [self, other ⟨b,hb⟩]; exact (restore ⟨b,hb⟩).2.symm
  · subst b; rw [self, other ⟨a,ha⟩]; exact (restore ⟨a,ha⟩).1.symm
  · rw [other ⟨a,ha⟩, other ⟨b,hb⟩]; exact e.map_rel_iff

/-- Every vertex has both a digon neighbor and a distinct nonneighbor. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) → 3 ≤ Fintype.card V →
    (∀ v, (∃ a, D.Adj a v ∧ D.Adj v a) ∧ (∃ b, b ≠ v ∧ ¬ D.Adj b v ∧ ¬ D.Adj v b)) →
    ∀ f : V ≃ W,
      (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
      Nonempty (D.Adj ≃r E.Adj)

/-- Some vertex lacks an extreme incidence type, but two full degree profiles could
both give the same surviving-card profile. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) → 3 ≤ Fintype.card V →
    (∃ v, (∀ a, D.Adj a v → ¬ D.Adj v a) ∨ (∀ a, a ≠ v → D.Adj a v ∨ D.Adj v a)) →
    (∃ a b : V,
      let o : ℤ := (outDeg D a : ℤ) - outDeg D b;
      let i : ℤ := (inDeg D a : ℤ) - inDeg D b;
      -1 ≤ o ∧ o ≤ 1 ∧ -1 ≤ i ∧ i ≤ 1 ∧ o * i ≤ 0 ∧ (o ≠ 0 ∨ i ≠ 0)) →
    ∀ f : V ≃ W,
      (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
      Nonempty (D.Adj ≃r E.Adj)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_new_digraph_reconstruction_conjecture.main := by
  classical
  intro h₁ h₂ V W _ _ D E hD hE f h
  by_cases small : Fintype.card V ≤ 2
  · exact reconstructSmall D E f hD hE small (fun v => (h v).2.1)
  have large : 3 ≤ Fintype.card V := by omega
  by_cases root : ∃ v, (∀ a, D.Adj a v → ¬ D.Adj v a) ∨
      (∀ a, a ≠ v → D.Adj a v ∨ D.Adj v a)
  · by_cases collide : ∃ a b : V,
      let o : ℤ := (outDeg D a : ℤ) - outDeg D b;
      let i : ℤ := (inDeg D a : ℤ) - inDeg D b;
      -1 ≤ o ∧ o ≤ 1 ∧ -1 ≤ i ∧ i ≤ 1 ∧ o * i ≤ 0 ∧ (o ≠ 0 ∨ i ≠ 0)
    · exact h₂ V W D E hD hE large root collide f h
    · apply reconstructSeparated D E f hD hE root _ h
      intro a b
      dsimp only
      intro o₁ o₂ i₁ i₂ prod
      by_contra bad
      exact collide ⟨a, b, o₁, o₂, i₁, i₂, prod, not_and_or.mp bad⟩
  · apply h₁ V W D E hD hE large _ f h
    intro v
    have hr : ¬ ((∀ a, D.Adj a v → ¬ D.Adj v a) ∨
        (∀ a, a ≠ v → D.Adj a v ∨ D.Adj v a)) := fun t => root ⟨v, t⟩
    push Not at hr
    exact hr

end OMA.R_wpc_new_digraph_reconstruction_conjecture_R2
