import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-!
# Matching absorption on the peeled core

When a proper triple coloring leaves enough colors to meet the maximum pair degree,
each pair edge joining two tight vertices has a triple color free at both endpoints.
Absorbing successive matchings in those colors removes the tight-set forest assumption.

The reduction leaves an independent eight-coloring bound for triples and three cases
where the triple palette and maximum pair degree exceed the available colors.
-/

open Finset
open scoped Classical

namespace E19H4CoreAbsorb

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

/-- A pair edge between two tight vertices misses at least one triple color:
each endpoint is incident to at most `(k - 1) / 2` triples. Absorb a matching
in each color on the remaining tight vertices. -/
private theorem color_of_core_palette (M : Space)
    (hsize : ∀ a ∈ M, 2 ≤ a.card)
    (hbudget : ∀ v : Fin 12, (M.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((M.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 11)
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(M.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcap : ∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := M.filter fun b => 3 ≤ b.card
  let L2 := M.filter fun e => e.card = 2
  let D : Block := univ.filter fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12
  let S : Fin k → Block := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (mem_filter.mp he).2
  -- Build sequential vertex-disjoint matchings inside D \ S_c by induction on i ≤ k
  have hseq : ∀ i : ℕ, i ≤ k →
      ∃ N : Fin k → Finset (Finset (Fin 12)),
        (∀ c : Fin k, N c ⊆ L2) ∧
        (∀ c : Fin k, i ≤ c.1 → N c = ∅) ∧
        (∀ c : Fin k, ∀ e ∈ N c, e ⊆ D \ S c) ∧
        (∀ c : Fin k, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ c : Fin k, c.1 < i →
          ∀ e ∈ L2, ¬ (e ⊆ (D \ (Finset.univ.biUnion N).biUnion id) \ S c)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun c hc => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨N, hNL2, hNzero, hNsub, hNmatch, hNmax⟩ := ih (by omega)
      let ci : Fin k := ⟨i, by omega⟩
      let R : Finset (Fin 12) := D \ (Finset.univ.biUnion N).biUnion id
      obtain ⟨Mi, hMiL2, hMiU, hMimatch, hMimax⟩ := E19H4R1Analytic.exists_maximal_matching L2 h2L2 (R \ S ci)
      let N' : Fin k → Finset (Finset (Fin 12)) := fun c => if c = ci then Mi else N c
      have hU_sub : (Finset.univ.biUnion N).biUnion id ⊆ (Finset.univ.biUnion N').biUnion id := by
        intro v hv
        obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
        have hcne : c ≠ ci := by
          intro hceq
          rw [hceq] at hec
          rw [hNzero ci (le_refl _)] at hec
          exact Finset.notMem_empty _ hec
        refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, ?_⟩, hve⟩
        dsimp only [N']; rw [if_neg hcne]; exact hec
      refine ⟨N', ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs; exact hMiL2; exact hNL2 c
      · intro c hc; dsimp only [N']
        have hne : c ≠ ci := fun h => by have := congrArg Fin.val h; dsimp only [ci] at this; omega
        rw [if_neg hne]; exact hNzero c (by omega)
      · intro c e he; dsimp only [N'] at he; split_ifs at he with hceq
        · subst hceq
          have h1 := hMiU e he
          exact fun z hz => Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (h1 hz)).1).1, (Finset.mem_sdiff.mp (h1 hz)).2⟩
        · exact hNsub c e he
      · intro c; dsimp only [N']; split_ifs; exact hMimatch; exact hNmatch c
      · intro c hc e heL2 hsub
        by_cases hceq : c = ci
        · subst hceq
          refine hMimax e heL2 (fun z hz => ?_)
          have hz1 := Finset.mem_sdiff.mp (hsub hz)
          have hz2 := Finset.mem_sdiff.mp hz1.1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz2.1, ?_⟩, hz1.2⟩, ?_⟩
          · intro hmem; exact hz2.2 (hU_sub hmem)
          · intro hmem
            obtain ⟨e', he', hze'⟩ := Finset.mem_biUnion.mp hmem
            exact hz2.2 (Finset.mem_biUnion.mpr ⟨e',
              Finset.mem_biUnion.mpr ⟨ci, Finset.mem_univ _, by dsimp only [N']; rw [if_pos rfl]; exact he'⟩, hze'⟩)
        · have hlt : c.1 < i := by
            have : c.1 ≠ i := fun h => hceq (Fin.ext h)
            omega
          refine hNmax c hlt e heL2 (fun z hz => ?_)
          have hz1 := Finset.mem_sdiff.mp (hsub hz)
          have hz2 := Finset.mem_sdiff.mp hz1.1
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz2.1, fun hmem => hz2.2 (hU_sub hmem)⟩, hz1.2⟩
  obtain ⟨N, hNL2, _, hNsub, hNmatch, hNmax⟩ := hseq k le_rfl
  let U := univ.biUnion N
  have hNL3 : ∀ (A : ↑L3) (e : Block), e ∈ N (c3 A) → Disjoint A.1 e := by
    intro A e he
    rw [disjoint_left]
    intro v hvA hve
    have hvS : v ∈ S (c3 A) := mem_biUnion.mpr
      ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩
    exact (mem_sdiff.mp (hNsub (c3 A) e he hve)).2 hvS
  have hdeg : ∀ v : Fin 12,
      k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card ≤ 12 := fun v =>
    (Nat.add_le_add_left (card_le_card sdiff_subset) k).trans (hcap v)
  have htight : ∀ v : Fin 12, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card = 12 →
      v ∈ D \ U.biUnion id := by
    intro v hv
    let F := M.filter fun e => e.card = 2 ∧ v ∈ e
    have hs : F \ U ⊆ F := sdiff_subset
    have heq : F \ U = F := eq_of_subset_of_card_le hs (by
      have := hcap v
      change k + F.card ≤ 12 at this
      change k + (F \ U).card = 12 at hv
      omega)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change k + (F \ U).card = 12 at hv
      rwa [heq] at hv
    · intro h
      obtain ⟨e, heU, hve⟩ := mem_biUnion.mp h
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp heU
      obtain ⟨heM, he2⟩ := mem_filter.mp (hNL2 c hec)
      have heF : e ∈ F := mem_filter.mpr ⟨heM, he2, hve⟩
      exact (mem_sdiff.mp (heq.symm ▸ heF : e ∈ F \ U)).2 heU
  let used (v : Fin 12) : Finset (Fin k) := univ.filter fun c => v ∈ S c
  have hused (v : Fin 12) : (used v).card ≤ (L3.filter fun b => v ∈ b).card := by
    have hsub : used v ⊆ (L3.attach.filter fun A => v ∈ A.1).image c3 := by
      intro c hc
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp (mem_filter.mp hc).2
      exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, (mem_filter.mp hA).2⟩
    have heq : (L3.attach.filter fun A => v ∈ A.1).card = (L3.filter fun b => v ∈ b).card := by
      refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩
      · intro A _ B _ he; exact Subtype.ext he
      · intro b hb
        obtain ⟨hb, hv⟩ := mem_filter.mp hb
        exact ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hv⟩, rfl⟩
    rw [← heq]
    exact (card_le_card hsub).trans card_image_le
  have hfree_pair {u v : Fin 12} (hu : u ∈ D) (hv : v ∈ D) :
      ∃ c : Fin k, u ∉ S c ∧ v ∉ S c := by
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have hbu := hbudget u
    have hbv := hbudget v
    have huused := hused u
    have hvused := hused v
    have hcard : (used u ∪ used v).card < k := by
      have := card_union_le (used u) (used v)
      change _ + 2 * (L3.filter (fun b => u ∈ b)).card ≤ 11 at hbu
      change _ + 2 * (L3.filter (fun b => v ∈ b)).card ≤ 11 at hbv
      omega
    obtain ⟨c, hc⟩ : ∃ c : Fin k, c ∉ used u ∪ used v := by
      by_contra h
      push Not at h
      rw [eq_univ_iff_forall.mpr h, card_univ, Fintype.card_fin] at hcard
      omega
    exact ⟨c, fun hu => hc (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hu⟩)),
      fun hv => hc (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hv⟩))⟩
  refine E19H4R1Analytic.color_of_match_absorb_fournier_12 M hsize k hk c3 N hc3 hNmatch
    hNL3 hdeg ?_
  intro B hB hne
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  have hempty : ((L2 \ U).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨he', _, heB⟩ := mem_filter.mp he
    have he2 := (mem_sdiff.mp he').1
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (h2L2 e he2)
    have hu := htight u (mem_filter.mp (hB (heB (by simp)))).2
    have hv := htight v (mem_filter.mp (hB (heB (by simp)))).2
    obtain ⟨c, huc, hvc⟩ := hfree_pair (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
    apply hNmax c c.isLt _ he2
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_sdiff.mpr ⟨hu, huc⟩
    · exact mem_sdiff.mpr ⟨hv, hvc⟩
  change ((L2 \ U).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1
  rw [hempty, card_empty]
  omega

private abbrev Triples (L : Space) : Space := L.filter fun a => 3 ≤ a.card

private abbrev PairDegree (M : Space) (v : Fin 12) : ℕ :=
  (M.filter fun e => e.card = 2 ∧ v ∈ e).card

private abbrev Colorable (K : Space) (k : ℕ) : Prop :=
  ∃ c : K → Fin k, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- Conditions shared by the three remaining core degree cases. -/
private structure Core (L M : Space) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  covers : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  upper : ∀ a ∈ L, a.card ≤ 3
  card_space : 36 ≤ L.card
  card_triples_lower : 10 ≤ (Triples L).card
  card_triples_upper : (Triples L).card ≤ 15
  full_support : ((Triples L).biUnion id).card = 12
  full_pair_degree : ∀ v, PairDegree L v ≤ 7
  not_five : ¬ Colorable (Triples L) 5
  uniform_bound : (∀ v, PairDegree L v ≤ 5) →
    14 ≤ (Triples L).card ∧ ¬ Colorable (Triples L) 7
  subset : M ⊆ L
  contains_triples : ∀ a ∈ L, 3 ≤ a.card → a ∈ M
  peeled : ∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card
  card_core : 19 ≤ M.card
  has_pair : ∃ e ∈ M, e.card = 2

theorem Core.color_of_palette {L M : Space} (h : Core L M) {k : ℕ} (hk : k ≤ 12)
    (hc : Colorable (Triples L) k) (hcap : ∀ v, k + PairDegree M v ≤ 12) :
    Colorable M 12 := by
  have heq : Triples M = Triples L := by
    ext a
    simp only [Triples, mem_filter]
    exact ⟨fun ⟨hm, h3⟩ => ⟨h.subset hm, h3⟩, fun ⟨hl, h3⟩ => ⟨h.contains_triples a hl h3, h3⟩⟩
  rw [← heq] at hc
  obtain ⟨c, hc⟩ := hc
  apply color_of_core_palette M (fun a ha => h.size a (h.subset ha)) _ k hk c hc hcap
  intro v
  have hrel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L h.size h.linear h.covers h.upper v
  have hle : PairDegree M v ≤ PairDegree L v :=
    card_le_card (filter_subset_filter _ h.subset)
  change PairDegree M v + 2 * ((Triples M).filter fun b => v ∈ b).card ≤ 11
  rw [heq]
  rw [← hrel]
  exact Nat.add_le_add_right hle _

end E19H4CoreAbsorb

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1

open E19H4CoreAbsorb

/-- Eight colors suffice for the triples alone. -/
def H1 : Prop := ∀ K : Space,
  10 ≤ K.card → K.card ≤ 15 → (K.biUnion id).card = 12 →
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ v : Fin 12, 2 ≤ (K.filter fun A => v ∈ A).card) →
  Colorable K 8

/-- Maximum core pair degree five, with eight triple colors required. -/
def H2 : Prop := ∀ L M, Core L M →
  (∀ v, PairDegree M v ≤ 5) → (∃ v, PairDegree M v = 5) →
  ¬ Colorable (Triples L) 7 → Colorable (Triples L) 8 → Colorable M 12

/-- Maximum core pair degree six, with at least seven triple colors required. -/
def H3 : Prop := ∀ L M, Core L M →
  (∀ v, PairDegree M v ≤ 6) → (∃ v, PairDegree M v = 6) →
  ¬ Colorable (Triples L) 6 → Colorable (Triples L) 8 → Colorable M 12

/-- Maximum core pair degree seven. The triples need six to eight colors. -/
def H4 : Prop := ∀ L M, Core L M →
  (∃ v, PairDegree M v = 7) → Colorable (Triples L) 8 → Colorable M 12

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4leaf L hs hl hc hu h36 h10 h15 hsup h7 hn5 huni hpack
  obtain ⟨S, hSL, hSL3, hSdeg, hS19, ⟨e, heS, he2⟩, _, _⟩ := hpack
  obtain ⟨M, hML, hSM, hp, hext⟩ := E19H2Core.exists_maximal_peeled_core L S hSL hSdeg
  have hML3 : ∀ a ∈ L, 3 ≤ a.card → a ∈ M := fun a ha h3 => hSM (hSL3 a ha h3)
  have h19 := hS19.trans (card_le_card hSM)
  have hpair : ∃ e ∈ M, e.card = 2 := ⟨e, hSM heS, he2⟩
  have h : Core L M := ⟨hs, hl, hc, hu, h36, h10, h15, hsup, h7, hn5, huni,
    hML, hML3, hp, h19, hpair⟩
  apply hext
  have hpair_le : ∀ v, PairDegree M v ≤ 7 := fun v =>
    (card_le_card (filter_subset_filter _ hML)).trans (h7 v)
  have hcol8 : Colorable (Triples L) 8 := by
    refine h1 (Triples L) h10 h15 hsup
      (fun a ha => E19H4R1Analytic.card_eq_three_of_mem_L3 hu ha)
      (fun a ha b hb => hl a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) ?_
    intro v
    have hrel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hs hl hc hu v
    have hv := h7 v
    change 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun A => v ∈ A).card
    omega
  by_cases h4 : ∀ v, PairDegree M v ≤ 4
  · exact h.color_of_palette (by decide : 8 ≤ 12) hcol8 (fun v => by have := h4 v; omega)
  by_cases h5 : ∀ v, PairDegree M v ≤ 5
  · by_cases hcol7 : Colorable (Triples L) 7
    · exact h.color_of_palette (by decide : 7 ≤ 12) hcol7 (fun v => by have := h5 v; omega)
    push Not at h4
    obtain ⟨v, hv⟩ := h4
    exact h2 L M h h5 ⟨v, by have := h5 v; omega⟩ hcol7 hcol8
  by_cases h6 : ∀ v, PairDegree M v ≤ 6
  · by_cases hcol6 : Colorable (Triples L) 6
    · exact h.color_of_palette (by decide : 6 ≤ 12) hcol6 (fun v => by have := h6 v; omega)
    push Not at h5
    obtain ⟨v, hv⟩ := h5
    exact h3 L M h h6 ⟨v, by have := h6 v; omega⟩ hcol6 hcol8
  push Not at h6
  obtain ⟨v, hv⟩ := h6
  exact h4leaf L M h ⟨v, by have := hpair_le v; omega⟩ hcol8

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1
