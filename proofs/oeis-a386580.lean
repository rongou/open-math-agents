import OMAStatements.S_oeis_a386580
open Finset Nat List

/-!
Gus Wiseman's conjecture on OEIS A386580. A block carries its letter and its
positive length. If a letter has more blocks than all other letters plus one,
one can merge two of its blocks and preserve distinct lengths. Once balanced,
the blocks can be arranged with different letters at each boundary.
Lean proof by KoaOkano, assisted by OpenAI Codex.
-/

namespace A386580Proof

variable {α : Type*} [DecidableEq α]

private abbrev q0 (s : Finset (α × ℕ)) (i : α) := s.filter fun p => p.1 = i

private theorem q1 (s : Finset (α × ℕ)) {i j : α} (h : i ≠ j) :
    (q0 s i).card + (q0 s j).card ≤ s.card := by
  have hd : Disjoint (q0 s i) (q0 s j) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact h ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))

private theorem q2 (s : Finset (α × ℕ)) (ns : s.Nonempty) (prev : Option α)
    (hp : ∀ i, prev = some i → 2 * (q0 s i).card ≤ s.card) :
    ∃ p ∈ s, prev ≠ some p.1 ∧ ∀ j, j ≠ p.1 → 2 * (q0 s j).card ≤ s.card := by
  classical
  by_cases h : ∃ i, s.card < 2 * (q0 s i).card
  · obtain ⟨i, hi⟩ := h
    have hn : (q0 s i).Nonempty := card_pos.mp (by omega)
    obtain ⟨p, hps, rfl⟩ := Finset.Nonempty.exists_mem hn |>.imp (fun p h => Finset.mem_filter.mp h)
    refine ⟨p, hps, fun e => (not_lt_of_ge (hp _ e)) hi, ?_⟩
    intro j hj
    have := q1 s hj
    omega
  · push Not at h
    obtain ⟨p, hps⟩ := ns
    by_cases e : prev = some p.1
    · have other : ∃ q ∈ s, p.1 ≠ q.1 := by
        by_contra! he
        have eq : q0 s p.1 = s := filter_true_of_mem (fun q hq => (he q hq).symm)
        have := hp _ e
        rw [eq] at this
        have := card_pos.mpr ⟨p, hps⟩
        omega
      obtain ⟨q, hq, hne⟩ := other
      exact ⟨q, hq, by simpa [e] using hne, fun j _ => h j⟩
    · exact ⟨p, hps, e, fun j _ => h j⟩

private theorem q3 (s : Finset (α × ℕ)) (prev : Option α)
    (hb : ∀ i, 2 * (q0 s i).card ≤ s.card + 1)
    (hp : ∀ i, prev = some i → 2 * (q0 s i).card ≤ s.card) :
    ∃ l : List (α × ℕ), l.Nodup ∧ (∀ q, q ∈ l ↔ q ∈ s) ∧
      l.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ q ∈ l.head?, prev ≠ some q.1 := by
  classical
  by_cases ns : s.Nonempty
  · obtain ⟨p, hs, hprev, hother⟩ := q2 s ns prev hp
    have hspos := card_pos.mpr ns
    have hsize := card_erase_of_mem hs
    have hown : (q0 (s.erase p) p.1).card = (q0 s p.1).card - 1 := by
      rw [q0, filter_erase, card_erase_of_mem (by simpa using hs)]
    have hmem : p ∈ q0 s p.1 := by simpa using hs
    have hpos := card_pos.mpr ⟨p, hmem⟩
    have hold := hb p.1
    have hsmall : 2 * (q0 (s.erase p) p.1).card ≤ (s.erase p).card := by omega
    have hbalance : ∀ j, 2 * (q0 (s.erase p) j).card ≤ (s.erase p).card + 1 := by
      intro j
      by_cases e : j = p.1
      · subst j; omega
      · have hn : p ∉ q0 s j := by simp [q0, Ne.symm e]
        have eq : q0 (s.erase p) j = q0 s j := by
          rw [q0, filter_erase, erase_eq_of_notMem hn]
        have := hother j e
        rw [eq]
        omega
    obtain ⟨l, hnd, hm, hc, hf⟩ := q3 (s.erase p) (some p.1) hbalance (by
      intro i hi; cases hi; exact hsmall)
    refine ⟨p :: l, nodup_cons.mpr ⟨by simp [hm], hnd⟩, ?_, ?_, ?_⟩
    · intro q; simp [hm, mem_erase]; grind
    · exact isChain_cons.mpr ⟨fun q hq => by simpa using hf q hq, hc⟩
    · simpa using hprev
  · have eq := not_nonempty_iff_eq_empty.mp ns
    exact ⟨[], by simp, by simp [eq], by simp, by simp⟩
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hs

private def q4 (s : Finset (α × ℕ)) : Prop :=
  (∀ p ∈ s, 0 < p.2) ∧ Set.InjOn Prod.snd (s : Set (α × ℕ))

private def q5 (s : Finset (α × ℕ)) (i : α) : ℕ :=
  ∑ p ∈ s, if p.1 = i then p.2 else 0

private theorem q6 {s : Finset (α × ℕ)} (v : q4 s) (i : α)
    (h : s.card + 1 < 2 * (q0 s i).card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a.1 = i ∧ b.1 = i ∧
      ∀ p ∈ s, p.2 ≠ a.2 + b.2 := by
  classical
  let t := s.filter fun p => p.1 ≠ i
  have ht : (q0 s i).card + t.card = s.card :=
    card_filter_add_card_filter_not _
  have hn : (q0 s i).Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hmax⟩ := exists_max_image (q0 s i) Prod.snd hn
  let u := (q0 s i).erase a
  have hu : u.card = (q0 s i).card - 1 := card_erase_of_mem ha
  let shifts := u.image fun b => a.2 + b.2
  have hc : shifts.card = u.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy e
    apply v.2 (mem_filter.mp (mem_of_mem_erase hx)).1
      (mem_filter.mp (mem_of_mem_erase hy)).1
    exact add_left_cancel e
  have hsmall := card_image_le (s := t) (f := Prod.snd)
  have hns : ¬ shifts ⊆ t.image Prod.snd := by
    intro hs
    have := card_le_card hs
    omega
  obtain ⟨x, hx, hnot⟩ := not_subset.mp hns
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨hne, hbi⟩ := mem_erase.mp hb
  obtain ⟨has, hai⟩ := mem_filter.mp ha
  obtain ⟨hbs, hbc⟩ := mem_filter.mp hbi
  refine ⟨a, has, b, hbs, hne.symm, hai, hbc, ?_⟩
  intro p hps eq
  by_cases hi : p.1 = i
  · have := hmax p (mem_filter.mpr ⟨hps, hi⟩)
    have := v.1 b hbs
    omega
  · exact hnot (mem_image.mpr ⟨p, mem_filter.mpr ⟨hps, hi⟩, eq⟩)

private theorem q7 (s : Finset (α × ℕ)) (v : q4 s) :
    ∃ t : Finset (α × ℕ), q4 t ∧ (∀ i, q5 t i = q5 s i) ∧
      ∀ i, 2 * (q0 t i).card ≤ t.card + 1 := by
  classical
  by_cases h : ∀ i, 2 * (q0 s i).card ≤ s.card + 1
  · exact ⟨s, v, fun _ => rfl, h⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨a, ha, b, hb, hab, hai, hbi, fresh⟩ := q6 v i hi
    let z : α × ℕ := (i, a.2 + b.2)
    let u := (s.erase a).erase b
    let t := insert z u
    have hu : u ⊆ s := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
    have hzu : z ∉ u := fun hz => fresh z (hu hz) rfl
    have hbe : b ∈ s.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    have small : t.card < s.card := by
      have h₁ := card_erase_add_one ha
      have h₂ := card_erase_add_one hbe
      rw [card_insert_of_notMem hzu]
      dsimp [u]; omega
    have vt : q4 t := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | hpu
        · exact add_pos (v.1 a ha) (v.1 b hb)
        · exact v.1 p (hu hpu)
      · intro p hp q hq eq
        rcases mem_insert.mp hp with rfl | hpu <;>
          rcases mem_insert.mp hq with rfl | hqu
        · rfl
        · exact (fresh q (hu hqu) eq.symm).elim
        · exact (fresh p (hu hpu) eq).elim
        · exact v.2 (hu hpu) (hu hqu) eq
    have same (j : α) : q5 t j = q5 s j := by
      let f := fun p : α × ℕ => if p.1 = j then p.2 else 0
      have h₁ := sum_erase_add s f ha
      have h₂ := sum_erase_add (s.erase a) f hbe
      change t.sum f = s.sum f
      rw [sum_insert hzu, ← h₁, ← h₂]
      change f z + u.sum f = u.sum f + f b + f a
      simp only [f, z, hai, hbi]
      split <;> omega
    obtain ⟨t', vt', he, hc⟩ := q7 t vt
    exact ⟨t', vt', fun j => (he j).trans (same j), hc⟩
termination_by s.card

private abbrev q8 (s : Finset (α × ℕ)) (i : α) := (q0 s i).image Prod.snd

private theorem q9 {s : Finset (α × ℕ)} {i : α} {k : ℕ} :
    k ∈ q8 s i ↔ (i, k) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨j, l⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨hs, rfl⟩ := mem_filter.mp hp
    exact hs
  · intro h
    exact mem_image.mpr ⟨(i,k), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

private theorem q10 (s : Finset (α × ℕ)) (i : α) :
    q5 s i = ∑ x ∈ q8 s i, x := by
  rw [q8, sum_image]
  · exact (sum_filter ..).symm
  · intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e

open OMA.S_oeis_a386580

private theorem q11 {n : ℕ} (c : Composition n) :
    HasDisjointStrictParts c ↔ ∃ s : Finset (Fin c.length × ℕ), q4 s ∧
      ∀ i, q5 s i = c.blocks.get (i.cast c.blocks_length.symm) := by
  classical
  constructor
  · rintro ⟨S, hpos, hs, hd⟩
    let s := univ.biUnion fun i => (S i).image (Prod.mk i)
    have hm (i : Fin c.length) (k : ℕ) : (i,k) ∈ s ↔ k ∈ S i := by
      simp [s, mem_biUnion, mem_image, Prod.ext_iff]
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨i,k⟩ hk
      have h := (hm i k).mp hk
      exact pos_of_ne_zero (fun eq => hpos i (eq ▸ h))
    · rintro ⟨i,k⟩ hp ⟨j,l⟩ hq e
      change k = l at e; subst l
      have hi := (hm i k).mp hp
      have hj := (hm j k).mp hq
      by_cases hij : i = j
      · cases hij; rfl
      · exact (disjoint_left.mp (hd i j hij) hi hj).elim
    · intro i
      have eq : q8 s i = S i := ext fun _ => q9.trans (hm i _)
      rw [q10, eq, hs]
  · rintro ⟨s, v, h⟩
    refine ⟨q8 s, ?_, fun i => (q10 s i).symm.trans (h i), ?_⟩
    · intro i hi
      have := v.1 _ (q9.mp hi)
      exact (lt_irrefl 0) this
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro k hi hj
      have eq := v.2 (q9.mp hi) (q9.mp hj) (by rfl)
      exact hij (congrArg Prod.fst eq)

private def q12 (p : α × ℕ) : List α := replicate p.2 p.1

private theorem q13 (l : List (α × ℕ)) (nd : l.Nodup) (i : α) :
    ((l.map q12).flatten).count i = q5 l.toFinset i := by
  classical
  rw [q5, sum_toFinset _ nd]
  induction l with
  | nil => simp
  | cons p l ih =>
    have tail := ih (nodup_cons.mp nd).2
    simp only [List.map_cons, List.flatten_cons, List.count_append, List.sum_cons, tail]
    by_cases e : p.1 = i
    · simp [q12, e]
    · simp [q12, count_replicate, e]

private theorem q14 (l : List (α × ℕ)) (pos : ∀ p ∈ l, 0 < p.2)
    (chain : l.IsChain fun p q => p.1 ≠ q.1) :
    (l.map q12).flatten.splitBy (· == ·) = l.map q12 := by
  apply splitBy_flatten
  · rintro h
    obtain ⟨p, hp, eq⟩ := mem_map.mp h
    have := pos p hp
    simp [q12, ne_of_gt this] at eq
  · intro row h
    obtain ⟨p, _, rfl⟩ := mem_map.mp h
    exact isChain_replicate_of_rel _ (by simp)
  · rw [isChain_map]
    apply chain.imp_of_mem_imp
    intro p q hp hq hne
    have ep : q12 p ≠ [] := by simp [q12, ne_of_gt (pos p hp)]
    have eq : q12 q ≠ [] := by simp [q12, ne_of_gt (pos q hq)]
    exact ⟨ep, eq, by simpa [q12] using hne⟩

private theorem q15 {w row : List α} (h : row ∈ w.splitBy (· == ·)) :
    replicate row.length (row.head (ne_nil_of_mem_splitBy h)) = row := by
  have hc : row.IsChain (· = ·) := (isChain_of_mem_splitBy h).imp (by simp)
  apply Eq.symm
  apply isChain_eq_iff_eq_replicate.mp hc
  cases row with
  | nil => exact (nil_notMem_splitBy _ _ h).elim
  | cons => simp

private theorem q16 {n : ℕ} (c : Composition n) :
    HasDistinctRunPerm c ↔ HasDisjointStrictParts c := by
  classical
  rw [q11]
  constructor
  · rintro ⟨w, counts, lengths⟩
    let rows := w.splitBy (· == ·)
    let tag : {r // r ∈ rows} → Fin c.length × ℕ := fun b =>
      (b.val.head (ne_nil_of_mem_splitBy b.property), b.val.length)
    let l := rows.attach.map tag
    have lens : l.map Prod.snd = rows.map length := by
      simp [l, tag, List.map_map, Function.comp_def]
    have nd : (l.map Prod.snd).Nodup := lens ▸ lengths
    have pos (p) (hp : p ∈ l) : 0 < p.2 := by
      obtain ⟨b, _, rfl⟩ := mem_map.mp hp
      exact length_pos_iff.mpr (ne_nil_of_mem_splitBy b.property)
    have exp : l.map q12 = rows := by
      calc
        l.map q12 = rows.attach.map (fun b => b.val) := by
          rw [show l = rows.attach.map tag from rfl, List.map_map]
          apply map_congr_left
          intro b _
          exact q15 b.property
        _ = rows := by simp
    refine ⟨l.toFinset, ⟨?_, ?_⟩, ?_⟩
    · exact fun p hp => pos p (mem_toFinset.mp hp)
    · intro p hp q hq hlen
      exact inj_on_of_nodup_map nd (mem_toFinset.mp hp) (mem_toFinset.mp hq) hlen
    · intro i
      rw [← q13 l (List.Nodup.of_map _ nd), exp, flatten_splitBy]
      exact counts i
  · rintro ⟨s, vs, mass_s⟩
    obtain ⟨t, vt, mass_t, hb⟩ := q7 s vs
    obtain ⟨l, nd, mem, chain, _⟩ := q3 t none hb (by simp)
    have eq : l.toFinset = t := ext fun p => mem_toFinset.trans (mem p)
    have hlen : (l.map Prod.snd).Nodup := nd.map_on (fun p hp q hq h =>
      vt.2 ((mem p).mp hp) ((mem q).mp hq) h)
    refine ⟨(l.map q12).flatten, ?_, ?_⟩
    · intro i
      rw [q13 l nd, eq, mass_t, mass_s]
    · rw [q14 l (fun p hp => vt.1 p ((mem p).mp hp)) chain]
      simpa [List.map_map, Function.comp_def, q12] using hlen

end A386580Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a386580.main := by
  intro n
  apply card_congr
  exact Equiv.subtypeEquivRight fun c => A386580Proof.q16 c
