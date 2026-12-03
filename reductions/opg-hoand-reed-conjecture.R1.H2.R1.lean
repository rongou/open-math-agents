import OMAReductions.R_opg_hoand_reed_conjecture_R1
import Mathlib

/-!
This reduction isolates the oriented branch and the branch with a small graph of mutual arcs.
Large mutual forests supply a packing of digons directly. A mutual component of order at least
the minimum outdegree threshold supplies a tree of digons, followed by one further directed cycle.

The private finite outdegree-one cycle extraction is from the merged parent reduction.
-/

namespace OMA.R_opg_hoand_reed_conjecture_R1_H2_R1

open OMA.S_opg_hoand_reed_conjecture

private def CyclePacking {V : Type} (G : Digraph V) (k : ℕ) : Prop :=
  ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
    (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin k,
      (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

private lemma exists_directed_cycle {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloopless : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 1 ≤ outdegree G v) :
    ∃ (ℓ : ℕ) (c : Fin ℓ → V), IsDirectedCycle G c := by
  classical
  have hnext_ex : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  let next : V → V := fun v => Classical.choose (hnext_ex v)
  have hnext : ∀ v : V, G.Adj v (next v) := fun v => Classical.choose_spec (hnext_ex v)
  let v₀ : V := Classical.arbitrary V
  have hpig : ∃ i j : Fin (Fintype.card V + 1), i ≠ j ∧ next^[i.val] v₀ = next^[j.val] v₀ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => next^[i.val] v₀)
      (by simp)
  have hex_per : ∃ m : ℕ, 0 < m ∧ ∃ x : V, next^[m] x = x := by
    obtain ⟨i, j, hij, heq⟩ := hpig
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, next^[i.val] v₀, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), ← heq]
    · refine ⟨i.val - j.val, Nat.sub_pos_of_lt hlt, next^[j.val] v₀, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), heq]
  let ℓ := Nat.find hex_per
  have hℓ := Nat.find_spec hex_per
  rcases hℓ with ⟨hℓ_pos, y, hy⟩
  have hℓ_ge2 : 2 ≤ ℓ := by
    by_contra hlt
    have h1 : ℓ = 1 := by omega
    change next^[ℓ] y = y at hy
    rw [h1, Function.iterate_one] at hy
    have hnext_y := hnext y; rw [hy] at hnext_y; exact hloopless y hnext_y
  let c : Fin ℓ → V := fun m => next^[m.val] y
  refine ⟨ℓ, c, hℓ_ge2, ?_, ?_⟩
  · intro m₁ m₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hper : next^[m₂.val - m₁.val] (c m₁) = c m₁ := by
        dsimp only [c]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact heq.symm
      have hmin := Nat.find_min hex_per (show m₂.val - m₁.val < ℓ by omega)
      exact hmin ⟨Nat.sub_pos_of_lt hlt, c m₁, hper⟩
    · have hper : next^[m₁.val - m₂.val] (c m₂) = c m₂ := by
        dsimp only [c]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact heq
      have hmin := Nat.find_min hex_per (show m₁.val - m₂.val < ℓ by omega)
      exact hmin ⟨Nat.sub_pos_of_lt hlt, c m₂, hper⟩
  · intro m
    have hrot : (finRotate ℓ m).val = (m.val + 1) % ℓ := by
      rw [finRotate_apply, Fin.val_add]
      simp [Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
    dsimp only [c]
    rw [hrot]
    by_cases hm : m.val + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hm, Function.iterate_succ_apply']
      exact hnext (next^[m.val] y)
    · have hm_eq : m.val + 1 = ℓ := by omega
      have hy' : next^[m.val + 1] y = y := by rw [hm_eq]; exact hy
      conv_rhs => rw [hm_eq, Nat.mod_self, Function.iterate_zero_apply, ← hy',
        Function.iterate_succ_apply']
      exact hnext (next^[m.val] y)


private theorem extend_at_small_finset {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hloopless : ∀ v, ¬ G.Adj v v) (k : ℕ)
    (hdeg : ∀ v, k ≤ outdegree G v) (S : Finset V) (hsmall : S.card ≤ k)
    (x : V) (hx : x ∈ S) :
    ∃ (ℓ : ℕ) (c : Fin ℓ → V), IsDirectedCycle G c ∧
      Set.range c ∩ (S : Set V) ⊆ {x} := by
  classical
  let W := {v : V // v ∉ S ∨ v = x}
  let G' : Digraph W := ⟨fun u v => G.Adj u.val v.val⟩
  let _ : Nonempty W := ⟨⟨x, Or.inr rfl⟩⟩
  have hs : ∀ u : W, ∃ v : W, G'.Adj u v := by
    intro u
    by_cases hu : ∃ v, v ∉ S ∧ G.Adj u.val v
    · obtain ⟨v, hv, huv⟩ := hu
      exact ⟨⟨v, Or.inl hv⟩, huv⟩
    have hsub : (Finset.univ.filter fun v => G.Adj u.val v) ⊆ S := by
      intro v hv
      by_contra hvs
      exact hu ⟨v, hvs, (Finset.mem_filter.mp hv).2⟩
    have heq : (Finset.univ.filter fun v => G.Adj u.val v) = S := by
      apply Finset.eq_of_subset_of_card_le hsub
      exact hsmall.trans (hdeg u.val)
    have hu_x : G.Adj u.val x := (Finset.mem_filter.mp (heq.symm ▸ hx)).2
    exact ⟨⟨x, Or.inr rfl⟩, hu_x⟩
  have hone : ∀ u : W, 1 ≤ outdegree G' u := by
    intro u
    obtain ⟨v, hv⟩ := hs u
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨ℓ, c, hc, hinj, hadj⟩ :=
    exists_directed_cycle G' (fun u => hloopless u.val) hone
  refine ⟨ℓ, fun i => (c i).val, ⟨hc, fun _ _ h => hinj (Subtype.ext h), hadj⟩, ?_⟩
  rintro y ⟨⟨i, rfl⟩, hy⟩
  exact (c i).property.resolve_left (fun h => h hy)

private theorem append_cycle {V : Type} [Fintype V] (G : Digraph V) (r : ℕ)
    (len : Fin r → ℕ) (C : (j : Fin r) → Fin (len j) → V)
    (hcycles : ∀ j, IsDirectedCycle G (C j))
    (hpack : ∀ j : Fin r,
      (Set.range (C j) ∩ ⋃ (i : Fin r) (_ : i < j), Set.range (C i)).ncard ≤ 1)
    (ℓ : ℕ) (c : Fin ℓ → V) (hc : IsDirectedCycle G c)
    (hnew : (Set.range c ∩ ⋃ i : Fin r, Set.range (C i)).ncard ≤ 1) :
    ∃ (len' : Fin (r + 1) → ℕ) (C' : (j : Fin (r + 1)) → Fin (len' j) → V),
      (∀ j, IsDirectedCycle G (C' j)) ∧ ∀ j : Fin (r + 1),
        (Set.range (C' j) ∩ ⋃ (i : Fin (r + 1)) (_ : i < j), Set.range (C' i)).ncard ≤ 1 := by
  let data : Fin (r + 1) → Σ l : ℕ, Fin l → V :=
    Fin.lastCases ⟨ℓ, c⟩ (fun i => ⟨len i, C i⟩)
  have hcast (i : Fin r) : data i.castSucc = ⟨len i, C i⟩ := by simp [data]
  have hlast : data (Fin.last r) = ⟨ℓ, c⟩ := by simp [data]
  refine ⟨fun i => (data i).1, fun i => (data i).2, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · dsimp only []
      rw [hlast]
      exact hc
    · dsimp only []
      rw [hcast]
      exact hcycles j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hs : (⋃ (a : Fin (r + 1)) (_ : a < Fin.last r), Set.range (data a).2) =
          ⋃ a : Fin r, Set.range (C a) := by
        ext v
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨a, ha, hv⟩
          refine Fin.lastCases ?_ (fun b hb hmem => ?_) a ha hv
          · exact fun hab => (lt_irrefl _ hab).elim
          · rw [hcast] at hmem
            exact ⟨b, hmem⟩
        · rintro ⟨a, hv⟩
          exact ⟨a.castSucc, Fin.castSucc_lt_last a, by rw [hcast]; exact hv⟩
      dsimp only []
      rw [hs, hlast]
      exact hnew
    · have hs : (⋃ (a : Fin (r + 1)) (_ : a < j.castSucc), Set.range (data a).2) =
          ⋃ (a : Fin r) (_ : a < j), Set.range (C a) := by
        ext v
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨a, ha, hv⟩
          refine Fin.lastCases ?_ (fun b hb hmem => ?_) a ha hv
          · exact fun hab => (not_lt_of_ge (Fin.castSucc_lt_last j).le hab).elim
          · rw [hcast] at hmem
            exact ⟨b, Fin.castSucc_lt_castSucc_iff.mp hb, hmem⟩
        · rintro ⟨a, ha, hv⟩
          exact ⟨a.castSucc, Fin.castSucc_lt_castSucc_iff.mpr ha, by rw [hcast]; exact hv⟩
      dsimp only []
      rw [hs, hcast]
      exact hpack j

private theorem extend_packing {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hloopless : ∀ v, ¬ G.Adj v v) (k : ℕ) (hdeg : ∀ v, k ≤ outdegree G v) (r : ℕ)
    (len : Fin r → ℕ) (C : (j : Fin r) → Fin (len j) → V)
    (hcycles : ∀ j, IsDirectedCycle G (C j))
    (hpack : ∀ j : Fin r,
      (Set.range (C j) ∩ ⋃ (i : Fin r) (_ : i < j), Set.range (C i)).ncard ≤ 1)
    (S : Finset V) (hsmall : S.card ≤ k) (hcover : (⋃ i, Set.range (C i)) ⊆ (S : Set V))
    (x : V) (hx : x ∈ S) :
    ∃ (len' : Fin (r + 1) → ℕ) (C' : (j : Fin (r + 1)) → Fin (len' j) → V),
      (∀ j, IsDirectedCycle G (C' j)) ∧ ∀ j : Fin (r + 1),
        (Set.range (C' j) ∩ ⋃ (i : Fin (r + 1)) (_ : i < j), Set.range (C' i)).ncard ≤ 1 := by
  obtain ⟨ℓ, c, hc, hsub⟩ := extend_at_small_finset G hloopless k hdeg S hsmall x hx
  refine append_cycle G r len C hcycles hpack ℓ c hc ?_
  calc
    _ ≤ ({x} : Set V).ncard := Set.ncard_le_ncard fun v hv => hsub ⟨hv.1, hcover hv.2⟩
    _ = 1 := Set.ncard_singleton x

private theorem of_ordered_digons {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hloopless : ∀ v, ¬ G.Adj v v) (r : ℕ) (hdeg : ∀ v, r + 1 ≤ outdegree G v)
    (vertices : Fin (r + 1) ↪ V) (parent : Fin r → Fin (r + 1))
    (hparent : ∀ i, parent i < i.succ)
    (harcs : ∀ i, G.Adj (vertices (parent i)) (vertices i.succ) ∧
      G.Adj (vertices i.succ) (vertices (parent i))) :
    ∃ (len : Fin (r + 1) → ℕ) (C : (j : Fin (r + 1)) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin (r + 1),
        (Set.range (C j) ∩ ⋃ (i : Fin (r + 1)) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  classical
  let idx (i : Fin r) (j : Fin 2) : Fin (r + 1) := if j = 0 then parent i else i.succ
  let c (i : Fin r) (j : Fin 2) : V := vertices (idx i j)
  have hparent_ne (i : Fin r) : vertices (parent i) ≠ vertices i.succ :=
    fun h => (ne_of_lt (hparent i)) (vertices.injective h)
  have hc (i : Fin r) : IsDirectedCycle G (c i) := by
    refine ⟨by decide, ?_, ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hparent_ne i (by simpa [c, idx] using h)).elim
      · exact (hparent_ne i (by simpa [c, idx] using h.symm)).elim
      · rfl
    · intro j
      fin_cases j
      · have rot : finRotate 2 (0 : Fin 2) = 1 := by decide
        change G.Adj (c i 0) (c i (finRotate 2 0))
        simpa [rot, c, idx] using (harcs i).1
      · have rot : finRotate 2 (1 : Fin 2) = 0 := by decide
        change G.Adj (c i 1) (c i (finRotate 2 1))
        simpa [rot, c, idx] using (harcs i).2
  have hidx (i : Fin r) (a : Fin 2) : idx i a ≤ i.succ := by
    unfold idx
    split
    · exact (hparent i).le
    · exact le_rfl
  have hpack (i : Fin r) :
      (Set.range (c i) ∩ ⋃ (j : Fin r) (_ : j < i), Set.range (c j)).ncard ≤ 1 := by
    have hsub : Set.range (c i) ∩ ⋃ (j : Fin r) (_ : j < i), Set.range (c j) ⊆
        {vertices (parent i)} := by
      rintro x ⟨⟨a, rfl⟩, hx⟩
      simp only [Set.mem_iUnion] at hx
      obtain ⟨j, hj, b, hb⟩ := hx
      have hlt : idx j b < i.succ := lt_of_le_of_lt (hidx j b) (Fin.succ_lt_succ_iff.mpr hj)
      have heq : idx j b = idx i a := vertices.injective hb
      rw [heq] at hlt
      by_cases ha : a = 0
      · simp [c, idx, ha]
      · simp [idx, ha] at hlt
    exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton _)
  let S := (Finset.univ : Finset (Fin (r + 1))).map vertices
  have hcard : S.card ≤ r + 1 := by simp [S]
  have hcover : (⋃ i, Set.range (c i)) ⊆ (S : Set V) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨i, j, rfl⟩ := hy
    simp [S, c]
  exact extend_packing G hloopless (r + 1) hdeg r (fun _ => 2) c hc hpack S hcard hcover (vertices 0)
    (by simp [S])

/-- A mutual arc gives an edge in the undirected graph of digons. -/
private def digonGraph {V : Type} (G : Digraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.Adj x y ∧ G.Adj y x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem exists_digon_crossing {V : Type} (G : Digraph V) (T S : Finset V)
    (hconn : ((digonGraph G).induce (T : Set V)).Preconnected)
    (hs : S ⊆ T) (hne : S.Nonempty) (hproper : S.card < T.card) :
    ∃ u ∈ S, ∃ v ∈ T, v ∉ S ∧ G.Adj u v ∧ G.Adj v u := by
  classical
  obtain ⟨a, ha⟩ := hne
  have ht : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr fun h =>
    (not_le_of_gt hproper) (Finset.card_le_card h)
  obtain ⟨b, hb⟩ := ht
  let a' : (T : Set V) := ⟨a, hs ha⟩
  let b' : (T : Set V) := ⟨b, (Finset.mem_sdiff.mp hb).1⟩
  have hcut {x y : (T : Set V)} (w : ((digonGraph G).induce (T : Set V)).Walk x y) :
      x.val ∈ S → y.val ∉ S → ∃ u ∈ S, ∃ v ∈ T, v ∉ S ∧ G.Adj u v ∧ G.Adj v u := by
    induction w with
    | nil =>
      exact fun hx hy => (hy hx).elim
    | @cons x z y h _ ih =>
      intro hx hy
      by_cases hz : z.val ∈ S
      · exact ih hz hy
      · change x.val ≠ z.val ∧ G.Adj x.val z.val ∧ G.Adj z.val x.val at h
        exact ⟨x.val, hx, z.val, z.property, hz, h.2⟩
  obtain ⟨walk⟩ := hconn a' b'
  exact hcut walk ha (Finset.mem_sdiff.mp hb).2

private theorem ordered_digons_in_preconnected {V : Type} (G : Digraph V) (T : Finset V)
    (hconn : ((digonGraph G).induce (T : Set V)).Preconnected)
    (r : ℕ) (hsize : r + 1 ≤ T.card) :
    ∃ (vertices : Fin (r + 1) ↪ V) (parent : Fin r → Fin (r + 1)),
      (∀ i, vertices i ∈ T) ∧ (∀ i, parent i < i.succ) ∧
        (∀ i, G.Adj (vertices (parent i)) (vertices i.succ) ∧
          G.Adj (vertices i.succ) (vertices (parent i))) := by
  classical
  induction r with
  | zero =>
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hsize
    exact ⟨⟨fun _ => v, fun _ _ _ => by apply Fin.ext; omega⟩, Fin.elim0, fun _ => hv,
      (fun i => i.elim0), (fun i => i.elim0)⟩
  | succ r ih =>
    obtain ⟨vertices, parent, hmem, hparent, harcs⟩ := ih (by omega)
    let S := (Finset.univ : Finset (Fin (r + 1))).map vertices
    have hcard : S.card = r + 1 := by simp [S]
    have hs : S ⊆ T := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
      exact hmem i
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu, v, hvT, hvS, huv, hvu⟩ :=
      exists_digon_crossing G T S hconn hs hne (by omega)
    obtain ⟨p, _, hp⟩ := Finset.mem_map.mp hu
    have hv : v ∉ Set.range vertices := by
      rintro ⟨i, rfl⟩
      exact hvS (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    let vertices' : Fin (r + 2) ↪ V := Fin.Embedding.snoc vertices hv
    let parent' : Fin (r + 1) → Fin (r + 2) :=
      Fin.snoc (fun i => (parent i).castSucc) p.castSucc
    have hvlast : vertices' (Fin.last (r + 1)) = v := Fin.Embedding.snoc_last
    have hvcast (i : Fin (r + 1)) : vertices' i.castSucc = vertices i := Fin.Embedding.snoc_castSucc
    have hplast : parent' (Fin.last r) = p.castSucc := by simp [parent']
    have hpcast (i : Fin r) : parent' i.castSucc = (parent i).castSucc := by simp [parent']
    refine ⟨vertices', parent', ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [hvlast] using hvT
      · simpa [hvcast] using hmem j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hplast, Fin.succ_last]
        exact Fin.castSucc_lt_last _
      · rw [hpcast, ← Fin.castSucc_succ, Fin.castSucc_lt_castSucc_iff]
        exact hparent j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hplast, Fin.succ_last, hvcast, hvlast, hp]
        exact ⟨huv, hvu⟩
      · rw [hpcast, ← Fin.castSucc_succ, hvcast, hvcast]
        exact harcs j

private theorem of_large_digon_component {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hloopless : ∀ v, ¬ G.Adj v v) (r : ℕ) (hdeg : ∀ v, r + 1 ≤ outdegree G v)
    (T : Finset V) (hsize : r + 1 ≤ T.card)
    (hconn : ((digonGraph G).induce (T : Set V)).Preconnected) :
    ∃ (len : Fin (r + 1) → ℕ) (C : (j : Fin (r + 1)) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin (r + 1),
        (Set.range (C j) ∩ ⋃ (i : Fin (r + 1)) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  obtain ⟨vertices, parent, _, hparent, harcs⟩ := ordered_digons_in_preconnected G T hconn r hsize
  exact of_ordered_digons G hloopless r hdeg vertices parent hparent harcs

private theorem exists_leaf_of_pos_edges {V : Type} [Fintype V] (H : SimpleGraph V)
    (hacyc : H.IsAcyclic) (hpos : 0 < H.edgeSet.ncard) :
    ∃ u v, H.Adj u v ∧ ∀ w, H.Adj u w → w = v := by
  classical
  obtain ⟨e, he⟩ := (Set.ncard_pos (s := H.edgeSet)).mp hpos
  obtain ⟨x, y⟩ := e
  let _ : Nonempty V := ⟨x⟩
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H
  have hxy : H.Adj x y := he
  have hnil : ¬p.Nil := by
    have hle := hmax x y (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil)
      (by simpa using H.ne_of_adj hxy)
    intro h
    simp [SimpleGraph.Walk.length_eq_zero_iff.mpr h, SimpleGraph.Walk.length_cons] at hle
  refine ⟨u, p.snd, p.adj_snd hnil, fun w hadj => ?_⟩
  apply hacyc.eq_snd_of_adj_start hp hadj
  have hnopath : ¬(p.cons hadj.symm).IsPath := by grind [SimpleGraph.Walk.length_cons]
  grind [hp.cons]

private theorem ordered_edges_of_acyclic {V : Type} [Fintype V] (H : SimpleGraph V)
    (hacyc : H.IsAcyclic) (k : ℕ) (hk : k ≤ H.edgeSet.ncard) :
    ∃ (first last : Fin k → V), (∀ i, H.Adj (first i) (last i)) ∧
      ∀ j i : Fin k, j < i → first i ≠ first j ∧ first i ≠ last j := by
  classical
  induction k generalizing H with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨u, v, huv, hleaf⟩ := exists_leaf_of_pos_edges H hacyc (by omega)
    let K := H.deleteEdges ({s(u, v)} : Set (Sym2 V))
    have hkH : K ≤ H := SimpleGraph.deleteEdges_le _
    have hK : K.edgeSet.ncard + 1 = H.edgeSet.ncard := by
      have hme : s(u, v) ∈ H.edgeSet := huv
      change (H.deleteEdges ({s(u, v)} : Set (Sym2 V))).edgeSet.ncard + 1 = H.edgeSet.ncard
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact Set.ncard_sdiff_singleton_add_one hme
    have hno : ∀ z, ¬K.Adj u z := by
      intro z hz
      have heq := hleaf z (hkH hz)
      subst z
      exact (SimpleGraph.deleteEdges_adj.mp hz).2 (Set.mem_singleton _)
    obtain ⟨f, l, harcs, horder⟩ := ih K (hacyc.anti hkH) (by omega)
    refine ⟨Fin.snoc f u, Fin.snoc l v, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using huv
      · simpa using hkH (harcs j)
    · intro j i
      refine (Fin.lastCases ?_ (fun b => ?_) i)
      · refine Fin.lastCases ?_ (fun a => ?_) j
        · exact fun h => (lt_irrefl _ h).elim
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨fun h => hno (l a) (h ▸ harcs a), fun h => hno (f a) (h ▸ (harcs a).symm)⟩
      · refine Fin.lastCases ?_ (fun a => ?_) j
        · exact fun h => (not_lt_of_ge (Fin.castSucc_lt_last b).le h).elim
        · intro hab
          simpa using horder a b (Fin.castSucc_lt_castSucc_iff.mp hab)

/-- Every forest of mutual arcs supplies as many admissible cycles as its edge count. -/
private theorem of_large_digon_forest {V : Type} [Fintype V] (G : Digraph V)
    (H : SimpleGraph V) (hHG : H ≤ digonGraph G) (hacyc : H.IsAcyclic)
    (k : ℕ) (hk : k ≤ H.edgeSet.ncard) :
    ∃ (C : Fin k → Fin 2 → V), (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin k,
      (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  classical
  obtain ⟨f, l, harcs, horder⟩ := ordered_edges_of_acyclic H hacyc k hk
  let C (i : Fin k) (a : Fin 2) := if a = 0 then f i else l i
  refine ⟨C, ?_, ?_⟩
  · intro i
    have hpair : f i ≠ l i ∧ G.Adj (f i) (l i) ∧ G.Adj (l i) (f i) := hHG (harcs i)
    refine ⟨by decide, ?_, ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hpair.1 (by simpa [C] using h)).elim
      · exact (hpair.1 (by simpa [C] using h.symm)).elim
      · rfl
    · intro j
      fin_cases j
      · have rot : finRotate 2 (0 : Fin 2) = 1 := by decide
        change G.Adj (C i 0) (C i (finRotate 2 0))
        simpa [rot, C] using hpair.2.1
      · have rot : finRotate 2 (1 : Fin 2) = 0 := by decide
        change G.Adj (C i 1) (C i (finRotate 2 1))
        simpa [rot, C] using hpair.2.2
  · intro i
    have hsub : Set.range (C i) ∩ ⋃ (j : Fin k) (_ : j < i), Set.range (C j) ⊆ {l i} := by
      rintro x ⟨⟨a, rfl⟩, hx⟩
      simp only [Set.mem_iUnion] at hx
      obtain ⟨j, hj, b, hb⟩ := hx
      by_cases ha : a = 0
      · by_cases hb0 : b = 0
        · exact ((horder j i hj).1 (by simpa [C, ha, hb0] using hb.symm)).elim
        · exact ((horder j i hj).2 (by simpa [C, ha, hb0] using hb.symm)).elim
      · simp [C, ha]
    exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton _)

private theorem of_large_digon_support {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (hkpos : 1 ≤ k) (hk : 2 * k - 1 ≤ (digonGraph G).support.ncard) :
    ∃ (C : Fin k → Fin 2 → V), (∀ j, IsDirectedCycle G (C j)) ∧ ∀ j : Fin k,
      (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  classical
  obtain ⟨F, hle, hac, hreach⟩ := (digonGraph G).exists_isAcyclic_reachable_eq_le
  let S := (digonGraph G).support.toFinset
  have hdeg : ∀ v ∈ S, 1 ≤ F.degree v := by
    intro v hv
    have hv' : v ∈ (digonGraph G).support := Set.mem_toFinset.mp hv
    rw [SimpleGraph.mem_support] at hv'
    obtain ⟨w, hw⟩ := hv'
    have hf : F.Reachable v w := hreach.symm ▸ hw.reachable
    exact hf.degree_pos_left hw.ne
  have hcount : (digonGraph G).support.ncard ≤ 2 * F.edgeSet.ncard := by
    calc
      _ = S.card := Set.ncard_eq_toFinset_card' _
      _ = ∑ _v ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ S, F.degree v := Finset.sum_le_sum hdeg
      _ ≤ ∑ v, F.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = 2 * F.edgeSet.ncard := by
        rw [F.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
        rfl
  exact of_large_digon_forest G F hle hac k (by omega)

/-- The branch with no pair of opposite arcs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (digonGraph G).edgeSet = ∅ → CyclePacking G k

/-- The remaining digraphs have a nonempty, bounded digon graph. Every mutual-arc component has
fewer than k vertices, and its spanning forests have fewer than k edges in total. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (digonGraph G).edgeSet.Nonempty → (digonGraph G).support.ncard ≤ 2 * k - 2 →
    (∀ T : Finset V, ((digonGraph G).induce (T : Set V)).Preconnected → T.card < k) →
    (∀ F : SimpleGraph V, F ≤ digonGraph G → F.IsAcyclic → F.edgeSet.ncard < k) →
    CyclePacking G k

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R1.H2 := by
  classical
  intro oriented bounded V _ _ G _ k hk hloop hdeg
  change CyclePacking G k
  by_cases hEmpty : (digonGraph G).edgeSet = ∅
  · exact oriented V G k hk hloop hdeg hEmpty
  by_cases hLarge : ∃ T : Finset V, k ≤ T.card ∧ ((digonGraph G).induce (T : Set V)).Preconnected
  · obtain ⟨T, hcard, hconn⟩ := hLarge
    cases k with
    | zero => omega
    | succ r => exact of_large_digon_component G hloop r hdeg T hcard hconn
  by_cases hForest : ∃ F : SimpleGraph V, F ≤ digonGraph G ∧ F.IsAcyclic ∧ k ≤ F.edgeSet.ncard
  · obtain ⟨F, hFG, hac, hcard⟩ := hForest
    obtain ⟨C, hC, hpack⟩ := of_large_digon_forest G F hFG hac k hcard
    exact ⟨fun _ => 2, C, hC, hpack⟩
  by_cases hSupport : 2 * k - 1 ≤ (digonGraph G).support.ncard
  · obtain ⟨C, hC, hpack⟩ := of_large_digon_support G k (by omega) hSupport
    exact ⟨fun _ => 2, C, hC, hpack⟩
  refine bounded V G k hk hloop hdeg (Set.nonempty_iff_ne_empty.mpr hEmpty) (by omega) ?_ ?_
  · intro T hconn
    exact lt_of_not_ge fun hcard => hLarge ⟨T, hcard, hconn⟩
  · intro F hFG hac
    exact lt_of_not_ge fun hcard => hForest ⟨F, hFG, hac, hcard⟩

end OMA.R_opg_hoand_reed_conjecture_R1_H2_R1
