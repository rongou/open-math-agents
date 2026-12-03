import OMAStatements.S_opg_list_colorings_of_edge_critical_graphs
import Mathlib

/-!
# Normalizing lists in Mohar's edge-critical coloring conjecture

A maximal deficient Hall subset reduces any nonconstant bad assignment with a
large palette to a smaller palette while retaining nonconstancy. Minimizing
the palette then either gives a single additional color, or forces every pair
of colors to occur together in some list.
-/

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1

section Hall
open Finset


variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proper coloring of the induced conflict relation, with lists recorded only on the
selected ground set. -/
private def ColorsOn (R : V → V → Prop) (S : Finset V) (L : V → Finset ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧
    ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v

private theorem extend_color {R : V → V → Prop} {L : V → Finset ℕ} {S : Finset V}
    {f : {x : V // x ∉ S} → ℕ}
    (hf : Function.Injective f) (hfL : ∀ v, f v ∈ L v.val \ S.biUnion L)
    (hc : ColorsOn R S L) (hloop : ∀ v, ¬ R v v) :
    ColorsOn R univ L := by
  obtain ⟨c, hcL, hcP⟩ := hc
  let c' (v : V) := if hv : v ∈ S then c v else f ⟨v, hv⟩
  refine ⟨c', fun v _ => ?_, fun u _ v _ huv => ?_⟩
  · by_cases hv : v ∈ S
    · simpa [c', hv] using hcL v hv
    · simpa [c', hv] using (mem_sdiff.1 (hfL ⟨v, hv⟩)).1
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simpa [c', hu, hv] using hcP u hu v hv huv
    · have hinside := mem_biUnion.2 ⟨u, hu, hcL u hu⟩
      have houtside := (mem_sdiff.1 (hfL ⟨v, hv⟩)).2
      have hne : c u ≠ f ⟨v, hv⟩ := fun h => houtside (h ▸ hinside)
      simpa [c', hu, hv] using hne
    · have hinside := mem_biUnion.2 ⟨v, hv, hcL v hv⟩
      have houtside := (mem_sdiff.1 (hfL ⟨u, hu⟩)).2
      have hne : f ⟨u, hu⟩ ≠ c v := fun h => houtside (h.symm ▸ hinside)
      simpa [c', hu, hv] using hne
    · have hne : f ⟨u, hu⟩ ≠ f ⟨v, hv⟩ := by
        intro h
        have he : u = v := congrArg Subtype.val (hf h)
        subst v
        exact hloop u huv
      simpa [c', hu, hv] using hne

/-- A small-palette lemma preserving nonconstant bad lists on a critical relation. -/
private theorem small_palette {R : V → V → Prop} {k : ℕ}
    (hloop : ∀ v, ¬ R v v)
    (hcrit : ∀ S : Finset V, S ≠ univ →
      ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v)
    (L : V → Finset ℕ) (hsize : ∀ v, (L v).card = k)
    (hbad : ¬ ColorsOn R univ L) (hdiff : ¬ ∀ u v, L u = L v) :
    ∃ M : V → Finset ℕ, (∀ v, (M v).card = k) ∧ ¬ ColorsOn R univ M ∧
      (¬ ∀ u v, M u = M v) ∧ (univ.biUnion M).card < Fintype.card V := by
  classical
  by_cases hs : (univ.biUnion L).card < Fintype.card V
  · exact ⟨L, hsize, hbad, hdiff, hs⟩
  have hex : ∃ S : Finset V, (S.biUnion L).card < S.card := by
    by_contra! h
    obtain ⟨c, hinj, hc⟩ := (all_card_le_biUnion_card_iff_exists_injective L).1 h
    exact hbad ⟨c, fun v _ => hc v, fun u _ v _ huv he =>
      hloop u ((hinj he).symm ▸ huv)⟩
  let bads := (univ : Finset V).powerset.filter (fun S => (S.biUnion L).card < S.card)
  have hbn : bads.Nonempty := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨S, by simp [bads, hS]⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image bads card hbn
  have hdef : (S.biUnion L).card < S.card := (mem_filter.1 hS).2
  have hproper : S ≠ univ := by
    intro h
    subst S
    simp at hdef
    exact hs hdef
  have hS_ne : S.Nonempty := card_pos.1 (Nat.zero_lt_of_lt hdef)
  have hout (T : Finset {v : V // v ∉ S}) :
      T.card ≤ (T.biUnion fun u => L u.val \ S.biUnion L).card := by
    by_contra! hT
    let U := T.image Subtype.val
    have hUcard : U.card = T.card :=
      card_image_of_injective T Subtype.val_injective
    have hd : Disjoint U S := by
      refine disjoint_left.2 ?_
      intro x hU hx
      obtain ⟨v, _, rfl⟩ := mem_image.1 hU
      exact v.property hx
    have hUnion : (U ∪ S).biUnion L = U.biUnion L ∪ S.biUnion L := by
      ext x
      simp only [mem_biUnion, mem_union]
      constructor
      · rintro ⟨e, h, he⟩
        exact h.elim (fun h => Or.inl ⟨e,h,he⟩) (fun h => Or.inr ⟨e,h,he⟩)
      · rintro (⟨e,h,he⟩ | ⟨e,h,he⟩)
        · exact ⟨e, Or.inl h, he⟩
        · exact ⟨e, Or.inr h, he⟩
    have hdiffset : (T.biUnion fun u => L u.val \ S.biUnion L) =
        (U.biUnion L) \ (S.biUnion L) := by
      ext x
      simp [U, exists_and_right]; tauto
    have hc₁ := card_sdiff_add_card (U.biUnion L) (S.biUnion L)
    have hc₂ := card_union_of_disjoint hd
    have hbad' : ((U ∪ S).biUnion L).card < (U ∪ S).card := by
      rw [hUnion]
      rw [hdiffset] at hT
      omega
    have hbig := hmax (U ∪ S) (by simp [bads, hbad'])
    omega
  obtain ⟨f, hfi, hfL⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hout
  have hSbad : ¬ ColorsOn R S L := fun hc => hbad (extend_color hfi hfL hc hloop)
  obtain ⟨v₀, hv₀⟩ := hS_ne
  let M (v : V) := if v ∈ S then L v else L v₀
  have hML (v : V) (hv : v ∈ S) : M v = L v := if_pos hv
  have hMbad : ¬ ColorsOn R univ M := by
    rintro ⟨c, hc, hp⟩
    exact hSbad ⟨c, fun v hv => hML v hv ▸ hc v (mem_univ _),
      fun u _ v _ huv => hp u (mem_univ _) v (mem_univ _) huv⟩
  have hMdiff : ¬ ∀ u v, M u = M v := by
    intro hconst
    obtain ⟨c, hc⟩ := hcrit S hproper
    have heq (v : V) (hv : v ∈ S) : L v = L v₀ :=
      (hML v hv).symm.trans ((hconst v v₀).trans (hML v₀ hv₀))
    let e : ↥(L v₀) ≃ Fin k :=
      (Fintype.equivFin ↥(L v₀)).trans (finCongr (by simpa using hsize v₀))
    let c' v := (e.symm (c v)).val
    refine hSbad ⟨c', ?_, ?_⟩
    · intro v hv
      rw [heq v hv]
      exact (e.symm (c v)).property
    · intro u hu v hv hr he
      exact hc u hu v hv hr (e.symm.injective (Subtype.ext he))
  have hMpot : univ.biUnion M = S.biUnion L := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v, _, hxv⟩ := mem_biUnion.1 hx
      by_cases hv : v ∈ S
      · exact mem_biUnion.2 ⟨v, hv, by simpa [M,hv] using hxv⟩
      · exact mem_biUnion.2 ⟨v₀, hv₀, by simpa [M,hv] using hxv⟩
    · intro hx
      obtain ⟨v, hv, hxv⟩ := mem_biUnion.1 hx
      exact mem_biUnion.2 ⟨v, mem_univ _, by simpa [M,hv] using hxv⟩
  refine ⟨M, fun v => ?_, hMbad, hMdiff, ?_⟩
  · by_cases hv : v ∈ S <;> simp [M,hv,hsize]
  · rw [hMpot]
    exact hdef.trans_le (by simpa using (card_le_card (subset_univ S)))


private theorem squeeze {R : V → V → Prop} {k : ℕ} (L : V → Finset ℕ)
    (hsize : ∀ v, (L v).card = k) (hbad : ¬ ColorsOn R univ L)
    (hlarge : k + 1 < (univ.biUnion L).card) (a b : ℕ)
    (ha : a ∈ univ.biUnion L) (hb : b ∈ univ.biUnion L) (hab : a ≠ b)
    (hnot : ∀ v, ¬ (a ∈ L v ∧ b ∈ L v)) :
    ∃ M : V → Finset ℕ, (∀ v, (M v).card = k) ∧ ¬ ColorsOn R univ M ∧
      (¬ ∀ u v, M u = M v) ∧ (univ.biUnion M).card < (univ.biUnion L).card := by
  let F (x : ℕ) := if x = b then a else x
  let M (v : V) := (L v).image F
  have hM (v : V) : (M v).card = k := by
    refine (card_image_of_injOn ?_).trans (hsize v)
    intro x hx y hy he
    have hx' : x ∈ L v := hx
    have hy' : y ∈ L v := hy
    by_cases hxB : x = b <;> by_cases hyB : y = b
    · exact hxB.trans hyB.symm
    · have hyA : y = a := (by simpa [F,hxB,hyB] using he.symm)
      exact False.elim ((hnot v) ⟨hyA ▸ hy', hxB ▸ hx'⟩)
    · have hxA : x = a := (by simpa [F,hxB,hyB] using he)
      exact False.elim ((hnot v) ⟨hxA ▸ hx', hyB ▸ hy'⟩)
    · simpa [F,hxB,hyB] using he
  have hMbad : ¬ ColorsOn R univ M := by
    rintro ⟨c, hc, hp⟩
    have hpre (v : V) : ∃ x ∈ L v, F x = c v :=
      mem_image.1 (hc v (mem_univ _))
    choose d hd hdc using hpre
    exact hbad ⟨d, fun v _ => hd v, fun u hu v hv hr he =>
      hp u hu v hv hr ((hdc u).symm.trans ((congrArg F he).trans (hdc v)))⟩
  have hMdiff : ¬ ∀ u v, M u = M v := by
    intro hc
    obtain ⟨v₀, _, _⟩ := mem_biUnion.1 ha
    have hsub : univ.biUnion L ⊆ insert b (M v₀) := by
      intro x hx
      obtain ⟨v, _, hL⟩ := mem_biUnion.1 hx
      by_cases hxB : x = b
      · exact mem_insert.2 (Or.inl hxB)
      · have hxM : x ∈ M v := mem_image.2 ⟨x, hL, by simp [F,hxB]⟩
        exact mem_insert.2 (Or.inr (hc v v₀ ▸ hxM))
    have hbound := (card_le_card hsub).trans (card_insert_le b (M v₀))
    have hcard := hM v₀
    omega
  have hsub : univ.biUnion M ⊆ (univ.biUnion L).erase b := by
    intro x hx
    obtain ⟨v, _, hv⟩ := mem_biUnion.1 hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    refine mem_erase.2 ?_
    by_cases hyb : y = b
    · simpa [F,hyb] using And.intro hab ha
    · refine ⟨by simp [F,hyb], ?_⟩
      simpa [F,hyb] using (mem_biUnion.2 ⟨v, mem_univ _, hy⟩ : y ∈ univ.biUnion L)
  have hMcard := card_le_card hsub
  rw [card_erase_of_mem hb] at hMcard
  have hpos := card_pos.2 ⟨b,hb⟩
  exact ⟨M, hM, hMbad, hMdiff, by omega⟩

/-- If a critical relation has a nonconstant bad exact-size list assignment, one has
a palette of fewer colors than vertices. At its minimum size it either has exactly
one extra color, or all distinct color pairs occur together in some list. -/
private theorem normalize_palette {R : V → V → Prop} {k : ℕ}
    (hloop : ∀ v, ¬ R v v)
    (hcrit : ∀ S : Finset V, S ≠ univ →
      ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v)
    (L : V → Finset ℕ) (hsize : ∀ v, (L v).card = k)
    (hbad : ¬ ColorsOn R univ L) (hdiff : ¬ ∀ u v, L u = L v) :
    ∃ M : V → Finset ℕ, (∀ v, (M v).card = k) ∧ ¬ ColorsOn R univ M ∧
      (¬ ∀ u v, M u = M v) ∧ (univ.biUnion M).card < Fintype.card V ∧
      ((univ.biUnion M).card = k + 1 ∨
        (k + 1 < (univ.biUnion M).card ∧
        ∀ a ∈ univ.biUnion M, ∀ b ∈ univ.biUnion M, a ≠ b →
          ∃ v, a ∈ M v ∧ b ∈ M v)) := by
  classical
  let P (m : ℕ) := ∃ M : V → Finset ℕ, (∀ v, (M v).card = k) ∧
    ¬ ColorsOn R univ M ∧ (¬ ∀ u v, M u = M v) ∧ (univ.biUnion M).card = m
  obtain ⟨N, hNsize, hNbad, hNdiff, hNsmall⟩ := small_palette hloop hcrit L hsize hbad hdiff
  have hex : ∃ m, P m := ⟨_, N, hNsize, hNbad, hNdiff, rfl⟩
  obtain ⟨M, hMsize, hMbad, hMdiff, hMcard⟩ := Nat.find_spec hex
  have hMsmall := (Nat.find_min' hex (show P _ from ⟨N,hNsize,hNbad,hNdiff,rfl⟩)).trans_lt hNsmall
  have hMlower : k < (univ.biUnion M).card := by
    by_contra! hle
    apply hMdiff
    have heq (v : V) : M v = univ.biUnion M :=
      eq_of_subset_of_card_le (fun x hx => mem_biUnion.2 ⟨v, mem_univ _, hx⟩)
        (hMsize v ▸ hle)
    exact fun u v => (heq u).trans (heq v).symm
  refine ⟨M, hMsize,hMbad,hMdiff, hMcard ▸ hMsmall, ?_⟩
  by_cases hEq : (univ.biUnion M).card = k+1
  · exact Or.inl hEq
  have hlt : k+1 < (univ.biUnion M).card := by omega
  right
  refine ⟨hlt, fun a ha b hb hab => ?_⟩
  by_contra! hn
  obtain ⟨M', hmSize, hmBad, hmDiff, hmLt⟩ :=
    squeeze M hMsize hMbad hlt a b ha hb hab (fun v h => hn v h.1 h.2)
  exact (not_lt_of_ge (Nat.find_min' hex
    (show P _ from ⟨M',hmSize,hmBad,hmDiff,rfl⟩))) (hMcard ▸ hmLt)

private theorem cooccurrence_count (M : V → Finset ℕ) (k : ℕ)
    (hsize : ∀ v, (M v).card = k)
    (hco : ∀ a ∈ univ.biUnion M, ∀ b ∈ univ.biUnion M, a ≠ b →
      ∃ v, a ∈ M v ∧ b ∈ M v) :
    let p := (univ.biUnion M).card
    p * (p-1) ≤ Fintype.card V * k * (k-1) := by
  intro p
  have hsub : (univ.biUnion M).offDiag ⊆ univ.biUnion (fun v => (M v).offDiag) := by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.1 hx
    obtain ⟨v,hv₁,hv₂⟩ := hco x.1 h₁ x.2 h₂ h₃
    exact mem_biUnion.2 ⟨v, mem_univ _, mem_offDiag.2 ⟨hv₁,hv₂,h₃⟩⟩
  have h := (card_le_card hsub).trans card_biUnion_le
  simp_rw [offDiag_card, hsize, ← Nat.mul_sub_one] at h
  simpa [p, Nat.mul_assoc] using h


/-- In a bad palette with one extra color, the vertices permitting any one
color cannot form an independent set. -/
private theorem single_extra_conflict {R : V → V → Prop} {k : ℕ}
    (hcrit : ∀ S : Finset V, S ≠ univ →
      ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v)
    (L : V → Finset ℕ) (hsize : ∀ v, (L v).card = k)
    (hbad : ¬ ColorsOn R univ L) (hp : (univ.biUnion L).card = k+1)
    (a : ℕ) (ha : a ∈ univ.biUnion L) :
    ∃ u v, R u v ∧ a ∈ L u ∧ a ∈ L v := by
  classical
  by_contra! h
  let S : Finset V := univ.filter (fun v => a ∉ L v)
  let U := (univ.biUnion L).erase a
  have hU : U.card = k := by simp [U, card_erase_of_mem ha, hp]
  obtain ⟨v, _, hva⟩ := mem_biUnion.1 ha
  have hS : S ≠ univ := by
    intro hS
    have hfalse : v ∈ S := hS ▸ mem_univ _
    exact (mem_filter.1 hfalse).2 hva
  have hmem (x : V) : x ∈ S ↔ a ∉ L x := by simp [S]
  have hL (x : V) (hx : x ∈ S) : L x = U := by
    apply eq_of_subset_of_card_le
    · intro b hb
      refine mem_erase.2 ⟨?_, mem_biUnion.2 ⟨x,mem_univ _,hb⟩⟩
      intro he
      subst b
      exact (hmem x).1 hx hb
    · rw [hU,hsize]
  obtain ⟨f, hf⟩ := hcrit S hS
  let e : U ≃ Fin k := (Fintype.equivFin U).trans (finCongr (by simpa using hU))
  let g v := (e.symm (f v)).val
  let c v := if v ∈ S then g v else a
  have hga (v : V) : g v ≠ a := (mem_erase.1 (e.symm (f v)).property).1
  refine hbad ⟨c, fun v _ => ?_, fun u _ v _ huv => ?_⟩
  · by_cases hv : v ∈ S
    · rw [hL v hv]
      simpa [c,hv,g] using (e.symm (f v)).property
    · have hav : a ∈ L v := by simpa [hmem v] using hv
      simpa [c,hv] using hav
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have hne : g u ≠ g v := fun he =>
        hf u hu v hv huv (e.symm.injective (Subtype.ext he))
      simp [c,hu,hv,hne]
    · simp [c,hu,hv,hga]
    · simp [c,hu,hv,Ne.symm (hga v)]
    · have hau : a ∈ L u := by simpa [hmem u] using hu
      have hav : a ∈ L v := by simpa [hmem v] using hv
      exact False.elim (h u v huv hau hav)


end Hall


open Finset
open OMA.S_opg_list_colorings_of_edge_critical_graphs

section finite

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph's list palette, i.e. the union over its actual edges. -/
private def palette (L : Sym2 V → Finset ℕ) : Finset ℕ :=
  univ.biUnion (fun e : G.edgeSet => L e.val)

private def Conflict (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ e.val = s(u,v) ∧ f.val = s(u,w)

private theorem conflict_ne_eta {u v w : V} (hne : v ≠ w) :
    s(u,v) ≠ (s(u,w) : Sym2 V) := by
  intro he
  rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (u,w))).1 he with h | h
  · exact hne (congrArg Prod.snd h)
  · have h₁ : u = w := congrArg Prod.fst h
    have h₂ : v = u := congrArg Prod.snd h
    exact hne (h₂.trans h₁)

private theorem proper_iff {c : Sym2 V → ℕ} :
    IsProperEdgeColoring G c ↔
      ∀ e f : G.edgeSet, Conflict G e f → c e.val ≠ c f.val := by
  constructor
  · intro hc e f h
    obtain ⟨hne, u,v,w,huv,huw,he,hf⟩ := h
    have hneq : v ≠ w := by
      intro hr
      subst w
      exact hne (Subtype.ext (he.trans hf.symm))
    rw [he,hf]
    exact hc u v w huv huw hneq
  · intro hc u v w huv huw hne
    let e : G.edgeSet := ⟨s(u,v), huv⟩
    let f : G.edgeSet := ⟨s(u,w), huw⟩
    have hef : e ≠ f := fun h => conflict_ne_eta hne (congrArg Subtype.val h)
    exact hc e f ⟨hef, u, v, w, huv, huw, rfl, rfl⟩

private theorem edge_colors_iff (L : Sym2 V → Finset ℕ) :
    (∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e) ↔
      ColorsOn (Conflict G) univ (fun e => L e.val) := by
  classical
  constructor
  · rintro ⟨c, hc, hL⟩
    exact ⟨fun e => c e.val, fun v _ => hL v v.property,
      fun u _ v _ => (proper_iff G).1 hc u v⟩
  · rintro ⟨c,hL,hc⟩
    let d (e : Sym2 V) := if he : e ∈ G.edgeSet then c ⟨e,he⟩ else 0
    refine ⟨d, (proper_iff G).2 ?_, fun e he => ?_⟩
    · intro e f hr
      simpa [d, e.property, f.property] using hc e (mem_univ _) f (mem_univ _) hr
    · simpa [d,he] using hL ⟨e,he⟩ (mem_univ _)

private theorem extend_list (m : G.edgeSet → Finset ℕ) :
    ∃ L : Sym2 V → Finset ℕ, ∀ e : G.edgeSet, L e.val = m e := by
  classical
  refine ⟨fun e => if h : e ∈ G.edgeSet then m ⟨e,h⟩ else ∅, ?_⟩
  intro e
  simp [e.property]

private theorem critical_restriction
    (hcritical : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (S : Finset G.edgeSet) (hS : S ≠ univ) :
    ∃ c : G.edgeSet → Fin G.maxDegree, ∀ e ∈ S, ∀ f ∈ S,
      Conflict G e f → c e ≠ c f := by
  classical
  have hex : ∃ e : G.edgeSet, e ∉ S := by
    by_contra! h
    exact hS (eq_univ_of_forall h)
  obtain ⟨g,hg⟩ := hex
  obtain ⟨c,hc⟩ := hcritical g g.property
  refine ⟨fun e => c e.val, ?_⟩
  intro e he f hf h
  obtain ⟨hne,u,v,w,huv,huw,hue,huf⟩ := h
  have hneq : v ≠ w := by
    intro hh
    subst w
    exact hne (Subtype.ext (hue.trans huf.symm))
  change c e.val ≠ c f.val
  rw [hue,huf]
  apply hc u v w <;> try assumption
  · refine SimpleGraph.deleteEdges_adj.2 ⟨huv, ?_⟩
    intro hbad
    have hE : e = g := Subtype.ext (hue.trans hbad)
    exact hg (hE ▸ he)
  · refine SimpleGraph.deleteEdges_adj.2 ⟨huw, ?_⟩
    intro hbad
    have hF : f = g := Subtype.ext (huf.trans hbad)
    exact hg (hF ▸ hf)

/-- Every nonconstant counterexample list assignment can be reduced to a palette
smaller than the edge set. Either the palette has one extra color, or its pairs
are all covered by a list, which satisfies the stated quadratic bound. -/
private theorem normalized_counterexample
    (hcritical : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (L : Sym2 V → Finset ℕ) (hsize : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (hbad : ¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)
    (hnonconst : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f) :
    ∃ M : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (M e).card = G.maxDegree) ∧
      (¬ ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ M e) ∧
      (palette G M).card < G.edgeFinset.card ∧
      (((palette G M).card = G.maxDegree + 1 ∧
        ∀ a ∈ palette G M, ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
          a ∈ M s(u,v) ∧ a ∈ M s(u,w)) ∨
        (G.maxDegree + 1 < (palette G M).card ∧
        (∀ a ∈ palette G M, ∀ b ∈ palette G M, a ≠ b →
          ∃ e ∈ G.edgeSet, a ∈ M e ∧ b ∈ M e) ∧
        (palette G M).card * ((palette G M).card - 1) ≤
          G.edgeFinset.card * G.maxDegree * (G.maxDegree - 1))) := by
  classical
  let l (e : G.edgeSet) := L e.val
  have hlo : ∀ e : G.edgeSet, ¬ Conflict G e e := fun _ h => h.1 rfl
  have hns : ¬ ∀ e f, l e = l f := fun h => hnonconst (fun e he f hf => h ⟨e,he⟩ ⟨f,hf⟩)
  obtain ⟨m, hm, hmb, _, hp, hs⟩ := normalize_palette hlo
    (critical_restriction G hcritical) l (fun e => hsize e e.property)
    (fun h => hbad ((edge_colors_iff G L).2 h)) hns
  obtain ⟨M, hM⟩ := extend_list G m
  have heq : (fun e : G.edgeSet => M e.val) = m := funext hM
  have hP : palette G M = univ.biUnion m := by unfold palette; rw [heq]
  refine ⟨M, fun e he => ?_, fun h => ?_, ?_, ?_⟩
  · exact hM ⟨e,he⟩ ▸ hm ⟨e,he⟩
  · have hh := (edge_colors_iff G M).1 h
    rw [heq] at hh
    exact hmb hh
  · rw [SimpleGraph.edgeFinset_card,hP]
    exact hp
  · rw [hP, SimpleGraph.edgeFinset_card]
    rcases hs with h1 | ⟨h2,hcov⟩
    · left
      refine ⟨h1, fun a ha => ?_⟩
      obtain ⟨e,f,⟨hne,u,v,w,huv,huw,he,hf⟩,hae,haf⟩ :=
        single_extra_conflict (critical_restriction G hcritical) m hm hmb h1 a ha
      have hneq : v ≠ w := by
        intro hr
        subst w
        exact hne (Subtype.ext (he.trans hf.symm))
      have hmem₁ : a ∈ M e.val := hM e ▸ hae
      have hmem₂ : a ∈ M f.val := hM f ▸ haf
      exact ⟨u,v,w,huv,huw,hneq,he ▸ hmem₁,hf ▸ hmem₂⟩
    · right
      refine ⟨h2, ?_, cooccurrence_count m _ hm hcov⟩
      intro a ha b hb hab
      obtain ⟨e,he₁,he₂⟩ := hcov a ha b hb hab
      exact ⟨e,e.property,by simpa only [hM e] using he₁,by simpa only [hM e] using he₂⟩


end finite
/-- The single-extra-color case. Each color must occur on two incident edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
      (palette G L).card < G.edgeFinset.card →
      (palette G L).card = G.maxDegree + 1 →
      (∀ a ∈ palette G L, ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        a ∈ L s(u,v) ∧ a ∈ L s(u,w)) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

/-- The larger-palette case. Every pair of colors occurs on a common list, and counting pairs
bounds the palette size in terms of the maximum degree and the number of edges. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
      (palette G L).card < G.edgeFinset.card →
      G.maxDegree + 1 < (palette G L).card →
      (∀ a ∈ palette G L, ∀ b ∈ palette G L, a ≠ b →
        ∃ e ∈ G.edgeSet, a ∈ L e ∧ b ∈ L e) →
      (palette G L).card * ((palette G L).card - 1) ≤
        G.edgeFinset.card * G.maxDegree * (G.maxDegree - 1) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

theorem main : H1 → H2 → type_of% @OMA.S_opg_list_colorings_of_edge_critical_graphs.main := by
  intro Hsingle Hlarge V _ _ G _ hnot hcritical L hsize
  classical
  by_cases hconst : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f
  · exact Or.inr hconst
  · left
    by_contra hbad
    obtain ⟨M, hm, hmbad, hsmall, hs⟩ := normalized_counterexample G hcritical
      L hsize hbad hconst
    rcases hs with ⟨hcard, hconflict⟩ | ⟨hlarge, hco, hcount⟩
    · exact hmbad (Hsingle V G hnot hcritical M hm hsmall hcard hconflict)
    · exact hmbad (Hlarge V G hnot hcritical M hm hsmall hlarge hco hcount)

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1
