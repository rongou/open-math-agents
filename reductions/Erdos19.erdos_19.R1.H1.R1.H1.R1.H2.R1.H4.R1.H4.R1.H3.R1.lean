import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-!
The disjointness graph of at most fifteen linear triples admits a matching
that leaves at most eight color classes. For the smaller Tutte sets, five
components force all point degrees to be at most three. For the larger sets,
a nonsingleton component has at most nine blocks outside it.
-/

namespace E19H4H3

open Finset
open scoped Classical

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block
private abbrev Triples (L : Space) := L.filter fun a => 3 ≤ a.card
private abbrev Pairs (L : Space) := L.filter fun a => a.card = 2

private abbrev Coloring (K : Space) (k : ℕ) :=
  ∃ c : K → Fin k, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private abbrev Linear (K : Space) :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

private def disjGraph (H : Space) : SimpleGraph ↑H where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma disjGraph_adj {H : Space} (A B : ↑H) :
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

private def gauxAdj (K : Space) (d : ℕ) : ↑K ⊕ Fin d → ↑K ⊕ Fin d → Prop
  | Sum.inl A, Sum.inl B => (disjGraph K).Adj A B
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr i, Sum.inr j => i ≠ j

set_option maxHeartbeats 1000000 in
private lemma no_tutte_violator (H : Space) (hH : H.card ≤ 15)
    (h3 : ∀ a ∈ H, a.card = 3) (hlin : Linear H) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 16 := by
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ↑H))
      (t := (Finset.univ : Finset Comp)) (f := G.connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have hsum_eq : ∀ C : Comp,
        (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card =
          Fintype.card C.supp := by
      intro C
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact Subtype.mk.inj h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [Finset.card_univ, Fintype.card_coe] at hfib
    calc ∑ C : Comp, Fintype.card C.supp
        = ∑ C : Comp, (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).card :=
          Finset.sum_congr rfl fun C _ => (hsum_eq C).symm
      _ = H.card := hfib.symm
  have hodd_split : G.oddComponents.ncard =
      ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : G.oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C
      simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hnc : C.supp.ncard = Fintype.card C.supp := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hnc]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hG_eq : G.oddComponents.ncard = (disjGraph H).oddComponents.ncard := rfl
  by_cases hH8 : H.card ≤ 8
  · have hodd_le_H : G.oddComponents.ncard ≤ H.card := by
      rw [hodd_split, ← hcard_split]
      refine Finset.sum_le_sum fun C _ => ?_
      split_ifs with hodd
      · exact hodd.pos
      · exact Nat.zero_le _
    rw [← hG_eq]
    omega
  have hH_ge9 : 9 ≤ H.card := by omega
  have hH_le15 : H.card ≤ 15 := hH
  by_contra hgt
  have heven : Even (H.card + G.oddComponents.ncard) := by
    rw [← hcard_split, hodd_split, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) (⟨0, rfl⟩ : Even 0) ?_
    intro C _
    rcases Nat.even_or_odd (Fintype.card C.supp) with hev | hod
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev), add_zero]; exact hev
    · rw [if_pos hod]; exact hod.add_odd odd_one
  have h18 : 18 ≤ H.card + G.oddComponents.ncard := by
    have h17 : 17 ≤ H.card + G.oddComponents.ncard := by rw [hG_eq]; omega
    rcases heven with ⟨k, hk⟩
    omega
  let cFin (C : Comp) : Space :=
    (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
  have hcFin_card : ∀ C : Comp, (cFin C).card = Fintype.card C.supp := by
    intro C
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h; exact Subtype.mk.inj h
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcFin_sub : ∀ C : Comp, cFin C ⊆ H := fun C b hb => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
  have hcFin_disj : ∀ C1 C2 : Comp, C1 ≠ C2 → Disjoint (cFin C1) (cFin C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb2
    have hxy : x = y := Subtype.ext heq.symm
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (hxy ▸ (Finset.mem_filter.mp hy).2))
  have hcFin_meet : ∀ C1 C2 : Comp, C1 ≠ C2 → ∀ a ∈ cFin C1, ∀ b ∈ cFin C2, (a ∩ b).Nonempty := by
    intro C1 C2 hne a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxC1 := (Finset.mem_filter.mp hx).2
    have hyC2 := (Finset.mem_filter.mp hy).2
    have hxy_ne : x ≠ y := fun h => hne (hxC1 ▸ hyC2 ▸ h ▸ rfl)
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
    have hadj : G.Adj x y := (disjGraph_adj x y).mpr ⟨hxy_ne, hdisj⟩
    exact hne (hxC1.symm.trans ((SimpleGraph.ConnectedComponent.sound
      ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).trans hyC2))
  let oddComps := Finset.univ.filter fun C : Comp => Odd (cFin C).card
  have hodd_card : oddComps.card = G.oddComponents.ncard := by
    rw [hodd_split, Finset.card_filter]
    refine Finset.sum_congr rfl fun C _ => by rw [hcFin_card]
  have hdeg (v : Fin 12) : (H.filter fun b => v ∈ b).card ≤ 5 := by
    have := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (h3 a ha).ge) hlin v
    change (H.filter fun b => v ∈ b).card * 2 ≤ 11 at this
    omega
  have hsingle (C : Comp) (hC : (cFin C).card = 1) (d : ℕ)
      (hd : ∀ v, (H.filter fun b => v ∈ b).card ≤ d) : H.card - 1 ≤ 3 * (d - 1) := by
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (cFin C).card)
    have hbH := hcFin_sub C hb
    have hmeet : ∀ a ∈ H.erase b, (b ∩ a).Nonempty := by
      intro a ha
      let A : ↑H := ⟨a, mem_of_mem_erase ha⟩
      have haC : a ∈ cFin (G.connectedComponentMk A) := mem_image.mpr
        ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hne : C ≠ G.connectedComponentMk A := by
        intro heq
        have hsub : ({a, b} : Space) ⊆ cFin C := by
          rw [heq] at hb ⊢
          exact insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hb⟩
        have := card_le_card hsub
        rw [card_pair (mem_erase.mp ha).1, hC] at this
        omega
      exact hcFin_meet C _ hne b hb a haC
    have heq : (H.erase b).filter (fun a => (b ∩ a).Nonempty) = H.erase b :=
      filter_true_of_mem hmeet
    have hcount := E19H4R1Analytic.block_inter_deg_eq hlin hbH
    rw [heq, card_erase_of_mem hbH] at hcount
    calc
      H.card - 1 = ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) := hcount
      _ ≤ ∑ _v ∈ b, (d - 1) := sum_le_sum fun v _ => Nat.sub_le_sub_right (hd v) 1
      _ = 3 * (d - 1) := by simp [h3 b hbH]

  have hlarge (d : ℕ) (hd : ∀ C ∈ oddComps, d ≤ (cFin C).card) :
      d * oddComps.card ≤ H.card := by
    calc
      d * oddComps.card = ∑ _C ∈ oddComps, d := by simp [mul_comm]
      _ ≤ ∑ C ∈ oddComps, (cFin C).card := sum_le_sum hd
      _ ≤ ∑ C : Comp, (cFin C).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = H.card := by simpa only [hcFin_card] using hcard_split

  have hodd3 (C : Comp) (hC : C ∈ oddComps) (hn : (cFin C).card ≠ 1) :
      3 ≤ (cFin C).card := by
    have ho := (mem_filter.mp hC).2
    obtain ⟨i, hi⟩ := ho
    omega

  by_cases hs : H.card ≤ 13
  · have hncomp : 5 ≤ Fintype.card Comp := by
      have := card_le_card (subset_univ oddComps)
      rw [card_univ, hodd_card] at this
      omega
    have hdeg3 (v : Fin 12) : (H.filter fun b => v ∈ b).card ≤ 3 := by
      by_contra hv
      let star := H.filter fun b => v ∈ b
      have hstar (B : Block) (hBH : B ∈ H) (hvB : v ∉ B)
          (S : Space) (hS : S ⊆ star) (hm : ∀ a ∈ S, (a ∩ B).Nonempty) :
          S.card ≤ B.card := by
        choose p hp using hm
        let f : S → B := fun a => ⟨p a.1 a.2, (mem_inter.mp (hp a.1 a.2)).2⟩
        have hf : Function.Injective f := by
          intro a b hab
          apply Subtype.ext
          have heq := congrArg Subtype.val hab
          change p a.1 a.2 = p b.1 b.2 at heq
          have hva := (mem_filter.mp (hS a.2)).2
          have hvb := (mem_filter.mp (hS b.2)).2
          have hpa := mem_inter.mp (hp a.1 a.2)
          have hpb := mem_inter.mp (hp b.1 b.2)
          exact E19H4R1Analytic.pair_eq_block_of_lin hlin (fun h : p a.1 a.2 = v => hvB (h ▸ hpa.2))
            (mem_filter.mp (hS a.2)).1 (mem_filter.mp (hS b.2)).1
            hpa.1 hva (heq ▸ hpb.1) hvb
        simpa using Fintype.card_le_of_injective f hf
      have hhit (C : Comp) : ∃ a ∈ cFin C, v ∈ a := by
        by_contra hC
        obtain ⟨B, hB⟩ := C.nonempty_supp
        have hBC : B.1 ∈ cFin C := mem_image.mpr
          ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩
        have hvB : v ∉ B.1 := fun h => hC ⟨_, hBC, h⟩
        have hm (a : Block) (ha : a ∈ star) : (a ∩ B.1).Nonempty := by
          let A : ↑H := ⟨a, (mem_filter.mp ha).1⟩
          have hAC : a ∈ cFin (G.connectedComponentMk A) :=
            mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          exact hcFin_meet _ C (fun heq => hC ⟨a, heq ▸ hAC, (mem_filter.mp ha).2⟩)
            a hAC B.1 hBC
        have := hstar B.1 B.2 hvB star (Subset.refl _) hm
        rw [h3 B.1 B.2] at this
        exact hv this
      obtain ⟨B, hB⟩ : (H \ star).Nonempty := by
        apply card_pos.mp
        have hc := card_sdiff_add_card_eq_card (show star ⊆ H from filter_subset _ _)
        have := hdeg v
        change star.card ≤ 5 at this
        omega
      obtain ⟨hBH, hBn⟩ := mem_sdiff.mp hB
      have hvB : v ∉ B := fun h => hBn (mem_filter.mpr ⟨hBH, h⟩)
      let C₀ := G.connectedComponentMk (⟨B, hBH⟩ : ↑H)
      have hBC : B ∈ cFin C₀ := mem_image.mpr
        ⟨⟨B, hBH⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      let other := (univ : Finset Comp).erase C₀
      let S := star \ cFin C₀
      have chooseStar (C : other) : ∃ a ∈ S, a ∈ cFin C.1 := by
        obtain ⟨a, haC, hva⟩ := hhit C.1
        have hn := (mem_erase.mp C.2).1
        exact ⟨a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hcFin_sub _ haC, hva⟩,
          fun ha₀ => disjoint_left.mp (hcFin_disj _ _ hn) haC ha₀⟩, haC⟩
      let f : other → S := fun C => ⟨(chooseStar C).choose, (chooseStar C).choose_spec.1⟩
      have hf : Function.Injective f := by
        intro C D heq
        apply Subtype.ext
        by_contra hn
        have he := congrArg Subtype.val heq
        change (chooseStar C).choose = (chooseStar D).choose at he
        exact disjoint_left.mp (hcFin_disj _ _ hn)
          (chooseStar C).choose_spec.2 (he ▸ (chooseStar D).choose_spec.2)
      have hother : other.card ≤ S.card := by simpa using Fintype.card_le_of_injective f hf
      have hother_card : other.card = Fintype.card Comp - 1 := by
        change ((univ : Finset Comp).erase C₀).card = _
        rw [card_erase_of_mem (mem_univ C₀), card_univ]
      have hm (a : Block) (ha : a ∈ S) : (a ∩ B).Nonempty := by
        obtain ⟨haS, ha₀⟩ := mem_sdiff.mp ha
        let A : ↑H := ⟨a, (mem_filter.mp haS).1⟩
        have hAC : a ∈ cFin (G.connectedComponentMk A) :=
          mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        exact hcFin_meet _ _ (fun h : G.connectedComponentMk A = C₀ => ha₀ (h ▸ hAC)) a hAC B hBC
      have hS := hstar B hBH hvB S sdiff_subset hm
      rw [h3 B hBH] at hS
      omega
    have h3odd := hlarge 3 fun C hC =>
      hodd3 C hC (fun hn => by have := hsingle C hn 3 hdeg3; omega)
    omega

  have houtside (C : Comp) (hn : 1 < (cFin C).card) :
      H.card - (cFin C).card ≤ 9 := by
    have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [hcFin_card] at hn)
    obtain ⟨a, ha⟩ := C.nonempty_supp
    obtain ⟨b, hab⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
    change G.Adj a b.1 at hab
    have hbound := E19Wave5.adj_card_mul_ge_outside H hlin C (A := ⟨a, ha⟩) (B := b) hab
    change H.card - Fintype.card C.supp ≤ a.1.card * b.1.1.card at hbound
    rw [← hcFin_card C, h3 a.1 a.2, h3 b.1.1 b.1.2] at hbound
    exact hbound
  have hcomp (C : Comp) (hC : C ∈ oddComps) : H.card - 9 ≤ (cFin C).card := by
    have h3c := hodd3 C hC (fun hn => by have := hsingle C hn 5 hdeg; omega)
    have := houtside C (by omega)
    omega
  by_cases h14 : H.card = 14
  · have := hlarge 5 fun C hC => by have := hcomp C hC; omega
    omega
  · have := hlarge 6 fun C hC => by have := hcomp C hC; omega
    omega

private lemma eight_coloring (K : Space) (hK : K.card ≤ 15)
    (h3 : ∀ a ∈ K, a.card = 3) (hlin : Linear K) :
    ∃ c3 : ↑K → Fin 8,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin 8, (K.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  let d := 16 - K.card
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm
          ⟩
      loopless := ⟨fun u h => by
        rcases u with A | i <;> dsimp only [gauxAdj] at h
        · exact (disjGraph K).loopless.irrefl A h
        · exact h rfl⟩ }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hex_apex : ∃ j : Fin d, Sum.inr j ∉ U
    · obtain ⟨j0, hj0⟩ := hex_apex
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr j0, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hj0⟩⟩
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq
          apply hne; apply Subtype.ext; rw [hw, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro C _
        rw [Set.mem_singleton_iff]
        obtain ⟨w, hwC⟩ := C.nonempty_supp
        have hC_eq : C = GU.connectedComponentMk w :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp hwC).symm
        rw [hC_eq]
        by_cases hww0 : w = w0
        · rw [hww0]
        · exact SimpleGraph.ConnectedComponent.sound
            ⟨SimpleGraph.Walk.cons (hadj_all w hww0) SimpleGraph.Walk.nil⟩
      have hle1 : GU.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_comp (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          refine ⟨8, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · have hpos : 1 ≤ U.ncard := Nat.pos_of_ne_zero hU0
        exact hle1.trans hpos
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and]
          rcases w with x | j
          · constructor
            · intro hx; exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · rintro (⟨y, hy, heq⟩ | ⟨j, heq⟩)
              · cases heq; exact (Finset.mem_filter.mp hy).2
              · cases heq
          · constructor
            · intro _; exact Or.inr ⟨j, rfl⟩
            · rintro (⟨y, _, heq⟩ | ⟨j', _⟩)
              · cases heq
              · exact hex_apex j
        have hdisj : Disjoint (S.image Sum.inl : Finset W) (Finset.univ.image Sum.inr : Finset W) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          cases heq
        rw [hU_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hH_card : H.card + S.card = K.card := by
        have hsub : S.image Subtype.val ⊆ K := fun b hb => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective]
        have : S.card ≤ K.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
      let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
        match hw : x.1 with
        | Sum.inl A => ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
            have hy' : y = A := Subtype.ext hyx
            exact hV_notU x (hw ▸ hy' ▸ (Finset.mem_filter.mp hy).2)⟩⟩
        | Sum.inr j => False.elim (hV_notU x (hw ▸ hex_apex j))
      let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
        ⟨Sum.inl ⟨b, (Finset.mem_sdiff.mp hb).1⟩, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          refine ⟨trivial, fun hU => (Finset.mem_sdiff.mp hb).2 ?_⟩
          exact Finset.mem_image.mpr ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩⟩
      have heFun_inl : ∀ (A : ↑K) (hx : Sum.inl A ∈ ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
          (eFun ⟨Sum.inl A, hx⟩).1 = A.1 := fun _ _ => rfl
      let iso : GU ≃g disjGraph H :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun x => by
            rcases x with ⟨w, hw⟩
            rcases w with A | j
            · rfl
            · exact False.elim (hV_notU ⟨Sum.inr j, hw⟩ (hex_apex j))
          right_inv := fun ⟨b, hb⟩ => rfl
          map_rel_iff' := by
            intro x y
            rcases x with ⟨A1 | j1, hx⟩
            · rcases y with ⟨A2 | j2, hy⟩
              · change (disjGraph H).Adj (eFun ⟨Sum.inl A1, hx⟩) (eFun ⟨Sum.inl A2, hy⟩) ↔
                    GU.Adj ⟨Sum.inl A1, hx⟩ ⟨Sum.inl A2, hy⟩
                rw [disjGraph_adj]
                constructor
                · rintro ⟨hne, hdisj⟩
                  refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                    ⟨by simp, hV_notU ⟨Sum.inl A1, hx⟩, by simp, hV_notU ⟨Sum.inl A2, hy⟩, ?_⟩)
                  change Gaux.Adj (Sum.inl A1) (Sum.inl A2)
                  dsimp only [Gaux, gauxAdj]
                  rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj
                  rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]
                    exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent :=
          iso.connectedComponentEquiv
        have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := by
          intro C
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
                change (disjGraph H).connectedComponentMk (iso x) = f C
                have hx' : GU.connectedComponentMk x = C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
                rw [← hx']; rfl⟩
              invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
                have hy' : (disjGraph H).connectedComponentMk y = f C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
                change GU.connectedComponentMk (iso.symm y) = C
                apply f.injective
                have : f (GU.connectedComponentMk (iso.symm y)) =
                    (disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
                rw [this, iso.apply_symm_apply, hy']⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
        have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GU.oddComponents =
              ((Finset.univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset GU.ConnectedComponent) : Set GU.ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        have h2 : (disjGraph H).oddComponents.ncard =
            ∑ C : (disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : (disjGraph H).oddComponents =
              ((Finset.univ.filter (fun C : (disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset (disjGraph H).ConnectedComponent) : Set (disjGraph H).ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        rw [h1, h2]
        exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
      have hntv := no_tutte_violator H ((card_le_card hH_sub).trans hK) (fun a ha => h3 a (hH_sub ha))
        (fun a ha b hb => hlin a (hH_sub ha) b (hH_sub hb))
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v
    rw [h] at h'
    exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq16 : W ≃ Fin 16 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq16 v < eq16 (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq16 (partner v) < eq16 v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq16 v ≠ eq16 (partner v) := fun h => hpart_ne v (eq16.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h
      have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps8 : reps.card = 8 := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin 8 := Finset.equivFinOfCardEq hreps8
  let rep (v : W) : W := if eq16 v < eq16 (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq16 v ≠ eq16 (partner v) := fun h => hpart_ne v (eq16.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin 8 := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c3, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
      have := congrArg eReps.symm heq
      simp only [c3, Equiv.symm_apply_apply, Subtype.mk.injEq] at this
      exact this
    rcases hrep_eq _ _ hrep with h | h
    · exact hAB (Sum.inl.inj h)
    · have hadj : Gaux.Adj (Sum.inl A) (Sum.inl B) := M.adj_sub (h ▸ hpart_adj (Sum.inl A))
      dsimp only [Gaux, gauxAdj] at hadj
      have hdisj : Disjoint A.1 B.1 := ((disjGraph_adj A B).mp hadj).2
      exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj) hinter
  · intro γ
    let r : W := (eReps.symm γ).1
    have hsub : (K.attach.filter fun A => c3 A = γ).image (fun A : ↑K => (Sum.inl A : W)) ⊆ {r, partner r} := by
      intro w hw
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hw
      have hc : c3 A = γ := (Finset.mem_filter.mp hA).2
      have hrep_r : rep (Sum.inl A) = r := by
        have := congrArg (fun x => x.1) (congrArg eReps.symm hc)
        simpa [c3, r] using this
      have hrep_rr : rep r = r := by
        dsimp [rep]
        have hr_mem : r ∈ reps := (eReps.symm γ).2
        rw [if_pos (Finset.mem_filter.mp hr_mem).2]
      rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
    have hcard_le2 : ({r, partner r} : Finset W).card ≤ 2 := Finset.card_le_two
    rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
    exact (Finset.card_le_card hsub).trans hcard_le2


private abbrev Blocks := Space
private abbrev Paint (M : Blocks) (k : ℕ) := ↑(Triples M) → Fin k
private abbrev Proper {M : Blocks} {k : ℕ} (c : Paint M k) :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private abbrev PairDegree (E : Blocks) (v : Fin 12) := (E.filter fun e => v ∈ e).card

private abbrev Absorbed {k : ℕ} (N : Fin k → Blocks) : Blocks := Finset.univ.biUnion N

private abbrev ForestOn (E : Blocks) (T : Block) : Prop :=
  ∀ B ⊆ T, B.Nonempty →
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1

private structure Compatible {k : ℕ} (M : Blocks) (c : Paint M k) (N : Fin k → Blocks) : Prop where
  pairs : ∀ i, N i ⊆ Pairs M
  matching : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  avoids : ∀ (A : ↑(Triples M)) e, e ∈ N (c A) → Disjoint A.1 e

  unique : ∀ i j, i ≠ j → Disjoint (N i) (N j)

private abbrev Load (M : Blocks) (d : ℕ) (v : Fin 12) :=
  PairDegree (Triples M) v + (PairDegree (Pairs M) v - d)

private abbrev HardEdges (M E : Blocks) (k : ℕ) : Blocks :=
  E.filter fun e => k ≤ ∑ v ∈ e, Load M (12 - k) v

private abbrev Tight (E : Blocks) (d : ℕ) : Block :=
  Finset.univ.filter fun v => PairDegree E v = d

private structure Seed {k : ℕ} (M : Blocks) (c : Paint M k) (N : Fin k → Blocks) : Prop where
  compatible : Compatible M c N
  degree : ∀ v, PairDegree (Pairs M \ Absorbed N) v ≤ 12 - k
  forest : ForestOn (HardEdges M (Pairs M \ Absorbed N) k) (Tight (Pairs M \ Absorbed N) (12 - k))

/-- At a tight endpoint, the load bounds the number of colors already used there. -/
private theorem free_color {M : Blocks} {k : ℕ} {c : Paint M k}
    {N : Fin k → Blocks} (hN : Compatible M c N) (u v : Fin 12)
    (hu : PairDegree (Pairs M \ Absorbed N) u = 12 - k)
    (hv : PairDegree (Pairs M \ Absorbed N) v = 12 - k)
    (hload : Load M (12 - k) u + Load M (12 - k) v < k) :
    ∃ i : Fin k, (∀ A : ↑(Triples M), u ∈ A.1 ∨ v ∈ A.1 → c A ≠ i) ∧
      (∀ a ∈ N i, ∀ w, w = u ∨ w = v → w ∉ a) := by
  let TC (w : Fin 12) := ((Triples M).attach.filter fun A => w ∈ A.1).image c
  let PC (w : Fin 12) := (univ : Finset (Fin k)).filter fun i => ∃ a ∈ N i, w ∈ a
  have hTC (w : Fin 12) : (TC w).card ≤ PairDegree (Triples M) w := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
    · intro A hA
      exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
    · intro A _ B _ h
      exact Subtype.ext h
    · intro a ha
      obtain ⟨haT, hwa⟩ := Finset.mem_filter.mp ha
      exact ⟨⟨a, haT⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hwa⟩, rfl⟩
  have hPC (w : Fin 12) (hw : PairDegree (Pairs M \ Absorbed N) w = 12 - k) :
      (PC w).card ≤ PairDegree (Pairs M) w - (12 - k) := by
    let S := (Pairs M).filter fun a => w ∈ a
    have hhit (i : PC w) : ∃ a ∈ S ∩ Absorbed N, a ∈ N i.1 := by
      obtain ⟨a, ha, hw⟩ := (mem_filter.mp i.2).2
      exact ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨hN.pairs i.1 ha, hw⟩,
        mem_biUnion.mpr ⟨i.1, mem_univ _, ha⟩⟩, ha⟩
    let f : PC w → ↑(S ∩ Absorbed N) := fun i => ⟨(hhit i).choose, (hhit i).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro i j h
      apply Subtype.ext
      by_contra hij
      have heq := congrArg Subtype.val h
      change (hhit i).choose = (hhit j).choose at heq
      exact disjoint_left.mp (hN.unique i.1 j.1 hij) (hhit i).choose_spec.2
        (heq ▸ (hhit j).choose_spec.2)
    have hcard : (PC w).card ≤ (S ∩ Absorbed N).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    have hres : S \ Absorbed N = (Pairs M \ Absorbed N).filter (fun a => w ∈ a) := by
      ext a; simp only [S, mem_sdiff, mem_filter]; tauto
    have hsplit := Finset.card_sdiff_add_card_inter S (Absorbed N)
    rw [hres] at hsplit
    change PairDegree (Pairs M \ Absorbed N) w + _ = PairDegree (Pairs M) w at hsplit
    omega
  let used (w : Fin 12) := TC w ∪ PC w
  have hsmall : (used u ∪ used v).card < k := by
    have hbound (w : Fin 12) (hw : PairDegree (Pairs M \ Absorbed N) w = 12 - k) :
        (used w).card ≤ Load M (12 - k) w :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hTC w) (hPC w hw))
    exact ((Finset.card_union_le _ _).trans (Nat.add_le_add (hbound u hu) (hbound v hv))).trans_lt hload
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := used u ∪ used v) (t := (univ : Finset (Fin k))) (by simpa using hsmall)
  have hleft : i ∉ used u := fun h => hi (mem_union_left _ h)
  have hright : i ∉ used v := fun h => hi (mem_union_right _ h)
  refine ⟨i, ?_, ?_⟩
  · intro A hA heq
    have hmem (w : Fin 12) (hw : w ∈ A.1) : i ∈ used w :=
      mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hw⟩, heq⟩)
    exact hA.elim (fun h => hleft (hmem u h)) (fun h => hright (hmem v h))
  · intro a ha w hw hwa
    have hmem : i ∈ used w := mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hwa⟩)
    rcases hw with rfl | rfl
    · exact hleft hmem
    · exact hright hmem

private theorem absorbed_subset {k : ℕ} {N N' : Fin k → Blocks} (h : ∀ i, N i ⊆ N' i) :
    Absorbed N ⊆ Absorbed N' := by
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨i, hi, h i he⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem color_of_seed {M : Blocks} (hsize : ∀ a ∈ M, 2 ≤ a.card)
    {k : ℕ} (hk : k ≤ 12)
    {c : Paint M k} (hc : Proper c) {N₀ : Fin k → Blocks} (hseed : Seed M c N₀) :
    Coloring M 12 := by
  classical
  let Feasible (m : ℕ) : Prop := ∃ N : Fin k → Blocks,
    Compatible M c N ∧ (∀ i, N₀ i ⊆ N i) ∧ (Absorbed N).card = m
  have hbound (N : Fin k → Blocks) (hN : Compatible M c N) :
      (Absorbed N).card ≤ (Pairs M).card := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact hN.pairs i hi
  have hN₀ : Feasible (Absorbed N₀).card :=
    ⟨N₀, hseed.compatible, fun _ => Finset.Subset.refl _, rfl⟩
  have hbest := Nat.findGreatest_spec (P := Feasible) (hbound N₀ hseed.compatible) hN₀
  obtain ⟨N, hN, hN₀N, hcard⟩ := hbest
  have hmax (N' : Fin k → Blocks) (hN' : Compatible M c N') (hsub : ∀ i, N₀ i ⊆ N' i) :
      (Absorbed N').card ≤ (Absorbed N).card := by
    rw [hcard]
    exact Nat.le_findGreatest (P := Feasible) (hbound N' hN') ⟨N', hN', hsub, rfl⟩
  let E := Pairs M \ Absorbed N
  let E₀ := Pairs M \ Absorbed N₀
  have hsub : E ⊆ E₀ := fun _ he => Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp he).1, fun h => (Finset.mem_sdiff.mp he).2 (absorbed_subset hN₀N h)⟩
  have hdeg (v : Fin 12) : PairDegree E v ≤ 12 - k :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hseed.degree v)
  have hhigh : E.filter (fun e => e ⊆ Tight E (12 - k)) ⊆ HardEdges M E₀ k := by
    intro e heT
    obtain ⟨he, heT⟩ := Finset.mem_filter.mp heT
    refine Finset.mem_filter.mpr ⟨hsub he, ?_⟩
    by_contra! hlow
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have hu : PairDegree E u = 12 - k := (Finset.mem_filter.mp (heT (by simp))).2
    have hv : PairDegree E v = 12 - k := (Finset.mem_filter.mp (heT (by simp))).2
    rw [Finset.sum_insert (by simp [huv]), Finset.sum_singleton] at hlow
    obtain ⟨i, hi, hiN⟩ := free_color hN u v hu hv hlow
    let N' := Function.update N i (insert {u, v} (N i))
    have hNN' (j : Fin k) : N j ⊆ N' j := by
      by_cases h : j = i
      · subst j
        intro a ha
        simp [N', ha]
      · simp [N', Function.update_of_ne h]
    have hdisj (a : Finset (Fin 12)) (ha : a ∈ N i) : Disjoint {u, v} a := by
      rw [Finset.disjoint_left]
      intro w hw hwa
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwu | hwv
      · exact hiN a ha u (Or.inl rfl) (hwu ▸ hwa)
      · exact hiN a ha v (Or.inr rfl) (hwv ▸ hwa)
    have hN' : Compatible M c N' := by
      constructor
      · intro j a ha
        by_cases h : j = i
        · subst j
          rw [show N' i = insert {u, v} (N i) by simp [N']] at ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact (Finset.mem_sdiff.mp he).1
          · exact hN.pairs i ha
        · rw [show N' j = N j by simp [N', Function.update_of_ne h]] at ha
          exact hN.pairs j ha
      · intro j a ha b hb hab
        by_cases h : j = i
        · subst j
          have heq : N' i = insert {u, v} (N i) := by simp [N']
          rw [heq] at ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha <;>
            rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact hdisj b hb
          · exact (hdisj a ha).symm
          · exact hN.matching i a ha b hb hab
        · have heq : N' j = N j := by simp [N', Function.update_of_ne h]
          rw [heq] at ha hb
          exact hN.matching j a ha b hb hab
      · intro A a ha
        by_cases h : c A = i
        · rw [show N' (c A) = insert {u, v} (N (c A)) by simp [N', h]] at ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · rw [Finset.disjoint_left]
            intro w hw hwp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
            exact hi A (hwp.elim (fun heq => Or.inl (heq ▸ hw))
              (fun heq => Or.inr (heq ▸ hw))) h
          · exact hN.avoids A a ha
        · rw [show N' (c A) = N (c A) by simp [N', Function.update_of_ne h]] at ha
          exact hN.avoids A a ha
      · intro j l hjl
        have fresh (t : Fin k) : ({u, v} : Block) ∉ N t := fun ht =>
          (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩)
        by_cases hj : j = i
        · subst j
          have hl : l ≠ i := hjl.symm
          rw [show N' i = insert {u, v} (N i) by simp [N'],
            show N' l = N l by simp [N', Function.update_of_ne hl],
            Finset.disjoint_insert_left]
          exact ⟨fresh l, hN.unique i l hjl⟩
        · by_cases hl : l = i
          · subst l
            rw [show N' j = N j by simp [N', Function.update_of_ne hj],
              show N' i = insert {u, v} (N i) by simp [N'], Finset.disjoint_insert_right]
            exact ⟨fresh j, hN.unique j i hjl⟩
          · simpa [N', Function.update_of_ne hj, Function.update_of_ne hl] using hN.unique j l hjl
    have hlt : Absorbed N ⊂ Absorbed N' := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨absorbed_subset hNN', fun heq => (Finset.mem_sdiff.mp he).2 ?_⟩
      rw [heq]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [N']⟩
    exact (not_lt_of_ge (hmax N' hN' (fun j => (hN₀N j).trans (hNN' j)))) (Finset.card_lt_card hlt)
  have hforest : ForestOn E (Tight E (12 - k)) := by
    intro B hB hne
    have hB₀ : B ⊆ Tight E₀ (12 - k) := by
      intro v hv
      have hv7 : PairDegree E v = 12 - k := (Finset.mem_filter.mp (hB hv)).2
      have hle : PairDegree E v ≤ PairDegree E₀ v :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      have hge : PairDegree E₀ v ≤ 12 - k := hseed.degree v
      have heq : PairDegree E₀ v = 12 - k := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    obtain ⟨x, hx, hxde⟩ := hseed.forest B hB₀ hne
    refine ⟨x, hx, le_trans (Finset.card_le_card ?_) hxde⟩
    intro a ha
    obtain ⟨haE, hxa, haB⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hhigh (Finset.mem_filter.mpr ⟨haE, haB.trans hB⟩), hxa, haB⟩
  have hfilt (v : Fin 12) :
      E.filter (fun e => v ∈ e) =
        (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
    ext e
    simp only [E, Pairs, Absorbed, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨⟨he, h2⟩, hna⟩, hv⟩ => ⟨⟨he, h2, hv⟩, hna⟩,
      fun ⟨⟨he, h2, hv⟩, hna⟩ => ⟨⟨⟨he, h2⟩, hna⟩, hv⟩⟩
  refine E19H4R1Analytic.color_of_match_absorb_fournier_12 M
    hsize k hk c N hc hN.matching hN.avoids ?_ ?_
  · intro v
    have hv := hdeg v
    change (E.filter (fun e => v ∈ e)).card ≤ 12 - k at hv
    rw [hfilt] at hv
    exact (Nat.add_le_add_left hv k).trans (by omega)
  · intro B hB hne
    apply hforest B _ hne
    intro v hv
    have h : k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \
        Finset.univ.biUnion N).card = 12 := (Finset.mem_filter.mp (hB hv)).2
    have hv7 : (E.filter (fun e => v ∈ e)).card = 12 - k := by
      rw [hfilt]
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv7⟩


/-- With enough room for the pair degrees, the empty seed has no hard tight edges. -/
private theorem color_of_room {M : Space} (hs : ∀ a ∈ M, 2 ≤ a.card)
    (hb : ∀ v, PairDegree (Pairs M) v + 2 * PairDegree (Triples M) v ≤ 11)
    {k : ℕ} (hk : k ≤ 12) (hc : Coloring (Triples M) k)
    (hroom : ∀ v, k + PairDegree (Pairs M) v ≤ 12) : Coloring M 12 := by
  obtain ⟨c, hc⟩ := hc
  let N : Fin k → Space := fun _ => ∅
  have hz : Absorbed N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact notMem_empty e hi
  have hres : Pairs M \ Absorbed N = Pairs M := by rw [hz, sdiff_empty]
  apply color_of_seed hs hk hc (N₀ := N)
  constructor
  · exact ⟨fun _ => empty_subset _, by simp [N], by simp [N], by simp [N]⟩
  · rw [hres]
    intro v
    have := hroom v
    omega
  · rw [hres]
    intro B hB hne
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    have hem : ((HardEdges M (Pairs M) k).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨⟨heM, hload⟩, _, heB⟩ := (mem_filter.mp he).imp (mem_filter.mp) id
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp heM).2
      have hu : PairDegree (Pairs M) u = 12 - k := (mem_filter.mp (hB (heB (by simp)))).2
      have hv : PairDegree (Pairs M) v = 12 - k := (mem_filter.mp (hB (heB (by simp)))).2
      have hbu := hb u
      have hbv := hb v
      rw [Finset.sum_insert (by simp [huv]), Finset.sum_singleton] at hload
      simp only [Load, hu, hv, Nat.sub_self, add_zero] at hload
      omega
    rw [hem, card_empty]
    decide

private abbrev PairedPaint (M : Space) (k : ℕ) :=
  ∃ c : Paint M k, Proper c ∧ ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2

private abbrev MatchCertificate (M : Space) :=
  ∃ (k : ℕ) (_ : k ≤ 8) (c : Paint M k) (N : Fin k → Space), Proper c ∧ Seed M c N

private structure Core (L M : Space) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : Linear L
  cover : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  maxSize : ∀ b ∈ L, b.card ≤ 3
  cardLower : 36 ≤ L.card
  tripleLower : 8 ≤ (Triples L).card
  tripleUpper : (Triples L).card ≤ 15
  full : ((Triples L).biUnion id).card = 12
  degreeNine : ∃ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9
  noFive : ¬ Coloring (Triples M) 5
  subset : M ⊆ L
  triples : Triples M = Triples L
  peeled : ∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card
  cardCore : 19 ≤ M.card
  pairBound : ∀ v, PairDegree (Pairs M) v ≤ 9
  paired : PairedPaint M 8

/-- A palette fits when the unabsorbed pair degrees already leave enough colors. -/
private abbrev Fits (M : Space) : Prop :=
  ∃ k ≤ 8, Coloring (Triples M) k ∧ ∀ v, k + PairDegree (Pairs M) v ≤ 12

end E19H4H3

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

open Finset E19H4H3
open scoped Classical

/-- At maximum pair degree five, only edges joining two degree-five vertices
that each lie in three triples can be hard after absorption. -/
def H1 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 5) →
  (∃ v, PairDegree (Pairs M) v = 5) → MatchCertificate M

/-- Maximum pair degree six or seven. -/
def H2 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 7) →
  (∃ v, 6 ≤ PairDegree (Pairs M) v) → MatchCertificate M

/-- Maximum pair degree eight. A degree-eight vertex belongs to one triple. -/
def H3 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) → MatchCertificate M

/-- Maximum pair degree nine. A degree-nine vertex keeps all of its pair blocks. -/
def H4 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∃ v, PairDegree (Pairs M) v = 9) → MatchCertificate M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  classical
  intro h₁ h₂ h₃ h₄ L hs hlin hcov hmax h36 h8 h15 hfull h9 hn5 hcore
  obtain ⟨S, hSL, hTS, hSdeg, hS19, _⟩ := hcore
  obtain ⟨M, hML, hSM, hpeel, hext⟩ := E19H2Core.exists_maximal_peeled_core L S hSL hSdeg
  have hTm : Triples M = Triples L := by
    ext a
    simp only [Triples, mem_filter]
    exact ⟨fun h => ⟨hML h.1, h.2⟩, fun h => ⟨hSM (hTS a h.1 h.2), h.2⟩⟩
  have hbudget (v : Fin 12) : PairDegree (Pairs M) v + 2 * PairDegree (Triples M) v ≤ 11 := by
    unfold PairDegree
    rw [show (Pairs M).filter (fun e => v ∈ e) = M.filter (fun e => e.card = 2 ∧ v ∈ e) by
      ext e; simp [Pairs, and_assoc]]
    have hb := E19H4Analytic.deg2_add_two_L3_le_11 L M hML hs hlin hcov v
    have ht : (Triples M).filter (fun a => v ∈ a) = L.filter (fun a => 3 ≤ a.card ∧ v ∈ a) := by
      rw [hTm]
      ext e; simp [Triples, and_assoc]
    simpa only [PairDegree, ht] using hb
  have hmax9 (v : Fin 12) : PairDegree (Pairs M) v ≤ 9 := by
    have h := E19H4R1Analytic.deg2_le_9_of_full_support_12 L hs hlin hcov hmax hfull v
    refine (Finset.card_le_card ?_).trans h
    intro e he
    obtain ⟨⟨he, he2⟩, hev⟩ := (mem_filter.mp he).imp mem_filter.mp id
    exact mem_filter.mpr ⟨hML he, he2, hev⟩
  have htcard : (Triples M).card ≤ 15 := by rw [hTm]; exact h15
  have hcol8 : PairedPaint M 8 :=
    eight_coloring (Triples M) htcard
      (fun a ha => E19H4R1Analytic.card_eq_three_of_mem_L3 (fun b hb => hmax b (hML hb)) ha)
      (fun a ha b hb => hlin a (hML (mem_filter.mp ha).1) b (hML (mem_filter.mp hb).1))
  have hn5M : ¬ Coloring (Triples M) 5 := by rwa [hTm]
  have hC : Core L M :=
    ⟨hs, hlin, hcov, hmax, h36, h8, h15, hfull, h9, hn5M, hML, hTm, hpeel,
      hS19.trans (card_le_card hSM), hmax9, hcol8⟩
  apply hext
  have hsM : ∀ a ∈ M, 2 ≤ a.card := fun a ha => hs a (hML ha)
  by_cases hfit : Fits M
  · obtain ⟨k, hk, hc, hr⟩ := hfit
    exact color_of_room hsM hbudget (by omega) hc hr
  have hhigh : ∃ v, 5 ≤ PairDegree (Pairs M) v := by
    by_contra! hall
    obtain ⟨c, hc, _⟩ := hcol8
    exact hfit ⟨8, le_rfl, ⟨c, hc⟩, fun v => by have := hall v; omega⟩
  have hcert : MatchCertificate M := by
    by_cases h5 : ∀ v, PairDegree (Pairs M) v ≤ 5
    · obtain ⟨v, hv⟩ := hhigh
      exact h₁ L M hC hfit h5 ⟨v, by have := h5 v; omega⟩
    by_cases h7 : ∀ v, PairDegree (Pairs M) v ≤ 7
    · push Not at h5
      exact h₂ L M hC hfit h7 h5
    push Not at h7
    obtain ⟨v, hv⟩ := h7
    by_cases hdeg8 : ∀ w, PairDegree (Pairs M) w ≤ 8
    · exact h₃ L M hC hfit hdeg8 ⟨v, by have := hdeg8 v; omega⟩
    · push Not at hdeg8
      obtain ⟨w, hw⟩ := hdeg8
      exact h₄ L M hC hfit ⟨w, by have := hmax9 w; omega⟩
  obtain ⟨k, hk, c, N, hc, hN⟩ := hcert
  exact color_of_seed hsM (by omega) hc hN

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
