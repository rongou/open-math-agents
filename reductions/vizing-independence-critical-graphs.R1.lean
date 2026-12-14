import OMAStatements.S_vizing_independence_critical_graphs
import Mathlib

-- Reduction vizing-independence-critical-graphs.R1 of Vizing's independence number
-- conjecture for edge-chromatic critical graphs
-- Credit: @minimumnz
--
-- Mathematical overview:
-- Vizing's 1968 conjecture (Uspekhi Mat. Nauk 23) asserts that every Delta-critical
-- simple graph G on n vertices has independence number at most n / 2, i.e., every
-- independent set S satisfies 2 * S.card <= n.
--
-- In this reduction we prove unconditionally:
-- 1. Nonexistence of Delta <= 1 critical graphs and vertex lower bound: every
--    Delta-critical graph G on Fin n satisfies 2 <= G.maxDegree and
--    G.maxDegree + 1 <= n (in particular 3 <= n).
-- 2. Minimum-degree bound (Vizing's leaf-freeness lemma): every vertex v of a
--    Delta-critical graph satisfies 2 <= G.degree v, proved by showing that any
--    degree-1 vertex e_0 = uv leaves at most Delta - 1 colored edges at u in G - e_0
--    and 0 at v, allowing extension of a proper Delta-edge-coloring to G.
-- 3. Double-counting inequalities for independent sets S and two unconditional
--    infinite families:
--    - sum_{x in S} deg(x) <= Delta * (n - |S|), resolving all Delta = 2 critical
--      graphs unconditionally (since 2 <= deg(x) <= 2 forces 2|S| <= 2(n - |S|)).
--    - |E(G)| <= Delta * (n - |S|), resolving ALL overfull critical graphs
--      (|E(G)| > Delta * (n / 2)) unconditionally.
-- 4. Complete unconditional resolution of all small orders n <= 5 (showing |S| <= n - 2
--    settles n <= 4, while n = 5 with |S| = 3 forces K_{3,2} or K_{3,2} + e, both of
--    which are Class 1 via explicit proper edge colorings).
-- 5. Clean split into H1 (3 <= Delta <= 6 non-overfull critical graphs on n >= 6,
--    proved in the literature by Jakobsen 1974, Fiorini-Wilson 1977, Kayathri 1994,
--    and Luo-Miao-Zhao 2009) and H2 (the open core: Delta >= 7, n >= Delta + 1 >= 8,
--    minimum degree >= 2, and non-overfull |E(G)| <= Delta * (n / 2)).

namespace OMA.R_vizing_independence_critical_graphs_R1

-- Computable proper edge-coloring witnesses on Fin 5 for K_{3,2} + e and K_{3,2}
-- (proved before opening Classical so `decide` uses standard decidable instances).

lemma k32_plus_edge_col4 :
    ∃ col4 : Sym2 (Fin 5) → Fin 4,
      ∀ u₁ v₁ u₂ v₂ w : Fin 5,
        ((u₁.val < 3 ∧ 3 ≤ v₁.val) ∨ (v₁.val < 3 ∧ 3 ≤ u₁.val) ∨
          (u₁ = 3 ∧ v₁ = 4) ∨ (u₁ = 4 ∧ v₁ = 3)) →
        ((u₂.val < 3 ∧ 3 ≤ v₂.val) ∨ (v₂.val < 3 ∧ 3 ≤ u₂.val) ∨
          (u₂ = 3 ∧ v₂ = 4) ∨ (u₂ = 4 ∧ v₂ = 3)) →
        s(u₁, v₁) ≠ s(u₂, v₂) → w ∈ s(u₁, v₁) → w ∈ s(u₂, v₂) →
        col4 s(u₁, v₁) ≠ col4 s(u₂, v₂) := by
  refine ⟨fun e =>
    if e = s(0, 3) then 0
    else if e = s(1, 3) then 1
    else if e = s(2, 3) then 2
    else if e = s(0, 4) then 1
    else if e = s(1, 4) then 2
    else if e = s(2, 4) then 0
    else 3, ?_⟩
  intro u₁
  fin_cases u₁ <;> decide

lemma k32_col3 :
    ∃ col3 : Sym2 (Fin 5) → Fin 3,
      ∀ u₁ v₁ u₂ v₂ w : Fin 5,
        ((u₁.val < 3 ∧ 3 ≤ v₁.val) ∨ (v₁.val < 3 ∧ 3 ≤ u₁.val)) →
        ((u₂.val < 3 ∧ 3 ≤ v₂.val) ∨ (v₂.val < 3 ∧ 3 ≤ u₂.val)) →
        s(u₁, v₁) ≠ s(u₂, v₂) → w ∈ s(u₁, v₁) → w ∈ s(u₂, v₂) →
        col3 s(u₁, v₁) ≠ col3 s(u₂, v₂) := by
  refine ⟨fun e =>
    if e = s(0, 3) then 0
    else if e = s(1, 3) then 1
    else if e = s(2, 3) then 2
    else if e = s(0, 4) then 1
    else if e = s(1, 4) then 2
    else 0, ?_⟩
  decide

open Classical

def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    OMA.S_vizing_independence_critical_graphs.IsCritical G →
    3 ≤ G.maxDegree → G.maxDegree ≤ 6 →
    (∀ v : Fin n, 2 ≤ G.degree v) →
    G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → 2 * S.card ≤ n

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    OMA.S_vizing_independence_critical_graphs.IsCritical G →
    7 ≤ G.maxDegree → G.maxDegree + 1 ≤ n →
    (∀ v : Fin n, 2 ≤ G.degree v) →
    G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → 2 * S.card ≤ n

-- Part 1: Degree bounds and minimum degree >= 2 for Delta-critical graphs

lemma maxDegree_add_one_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (hne : Nonempty (Fin n)) :
    G.maxDegree + 1 ≤ n := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    rw [G.mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  have hdeg : G.degree v = (G.neighborFinset v).card := rfl
  have hn1 : 1 ≤ n := Fin.pos hne.some
  omega

lemma two_le_maxDegree_of_isCritical {n : ℕ} {G : SimpleGraph (Fin n)}
    (hCrit : OMA.S_vizing_independence_critical_graphs.IsCritical G) :
    2 ≤ G.maxDegree := by
  rcases hCrit with ⟨hconn, hnotCol, _⟩
  have : Nonempty (Fin n) := hconn.nonempty
  have hne0 : G.maxDegree ≠ 0 := by
    intro h0
    have hbot : G = ⊥ := G.maxDegree_eq_zero_iff.mp h0
    apply hnotCol
    rw [h0]
    refine ⟨fun e => False.elim ?_, fun e _ _ _ => False.elim ?_⟩ <;>
    · rcases e with ⟨e_val, hm⟩
      rw [hbot, SimpleGraph.edgeSet_bot] at hm
      exact hm
  have hne1 : G.maxDegree ≠ 1 := by
    intro h1
    obtain ⟨u, hu_deg⟩ := G.exists_maximal_degree_vertex
    have hu1 : (G.neighborFinset u).card = 1 := by
      change G.degree u = 1
      omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hu1
    have hadj_uv : G.Adj u v := by
      have hv_mem : v ∈ G.neighborFinset u := by simp [hv_eq]
      exact (G.mem_neighborFinset u v).mp hv_mem
    have hstep : ∀ {x y : Fin n}, (x = u ∨ x = v) → G.Adj x y → (y = u ∨ y = v) := by
      intro x y hx hxy
      rcases hx with hxu | hxv
      · rw [hxu] at hxy
        have hy_mem : y ∈ G.neighborFinset u := (G.mem_neighborFinset u y).mpr hxy
        rw [hv_eq, Finset.mem_singleton] at hy_mem
        exact Or.inr hy_mem
      · rw [hxv] at hxy
        have hdeg_v : (G.neighborFinset v).card ≤ 1 := by
          have hle := G.degree_le_maxDegree v
          change G.degree v ≤ 1
          omega
        have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj_uv.symm
        have hy_mem : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hxy
        have hsub_pair : ({u, y} : Finset (Fin n)) ⊆ G.neighborFinset v := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hc_pair := Finset.card_le_card hsub_pair
        by_cases huy : u = y
        · exact Or.inl huy.symm
        · rw [Finset.card_pair huy] at hc_pair
          omega
    have hwalk : ∀ {x w : Fin n} (p : G.Walk x w), (x = u ∨ x = v) → (w = u ∨ w = v) := by
      intro x w p
      induction p with
      | nil => exact id
      | @cons a b c hadj q ih =>
        intro ha
        exact ih (hstep ha hadj)
    have hedge_sub : ∀ e₁ e₂ : G.edgeSet, e₁ = e₂ := by
      have h_eq_uv : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) = s(u, v) := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        obtain ⟨pa⟩ := hconn u a
        obtain ⟨pb⟩ := hconn u b
        have ha := hwalk pa (Or.inl rfl)
        have hb := hwalk pb (Or.inl rfl)
        have hab : a ≠ b := G.ne_of_adj he
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact False.elim (hab rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hab rfl)
      intro e₁ e₂
      exact Subtype.ext ((h_eq_uv e₁).trans (h_eq_uv e₂).symm)
    apply hnotCol
    rw [h1]
    exact ⟨fun _ => 0, fun e₁ e₂ hne _ => False.elim (hne (hedge_sub e₁ e₂))⟩
  omega

lemma two_le_degree_of_isCritical {n : ℕ} {G : SimpleGraph (Fin n)}
    (hCrit : OMA.S_vizing_independence_critical_graphs.IsCritical G) :
    ∀ v : Fin n, 2 ≤ G.degree v := by
  have hΔ2 : 2 ≤ G.maxDegree := two_le_maxDegree_of_isCritical hCrit
  rcases hCrit with ⟨hconn, hnotCol, hdelCol⟩
  have : Nonempty (Fin n) := hconn.nonempty
  have hn3 : 3 ≤ n := by
    have h := maxDegree_add_one_le_n G inferInstance
    omega
  intro v
  have hdeg_pos : 1 ≤ G.degree v := by
    have hexw : ∃ w : Fin n, v ≠ w := by
      by_cases hv0 : v.val = 0
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have hval := congr_arg Fin.val h
        dsimp at hval
        omega
      · exact ⟨⟨0, by omega⟩, fun h => hv0 (congr_arg Fin.val h)⟩
    obtain ⟨w, hvw⟩ := hexw
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact False.elim (hvw rfl)
    | @cons _ b _ hadj _ =>
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset v b).mpr hadj⟩
  by_contra hlt2
  have hdeg1 : G.degree v = 1 := by omega
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdeg1
  have hadj_vu : G.Adj v u :=
    (G.mem_neighborFinset v u).mp (by simp [hu_eq])
  have hadj_uv : G.Adj u v := hadj_vu.symm
  let e₀ : Sym2 (Fin n) := s(u, v)
  have he₀ : e₀ ∈ G.edgeSet := G.mem_edgeSet.mpr hadj_uv
  let Δ : ℕ := G.maxDegree
  obtain ⟨c₀, hc₀⟩ := hdelCol e₀ he₀
  let H : SimpleGraph (Fin n) := G.deleteEdges {e₀}
  have hv_not_mem : ∀ e : H.edgeSet, v ∉ (e : Sym2 (Fin n)) := by
    rintro ⟨e, heH⟩ hv_in
    induction e using Sym2.ind with
    | _ a b =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at heH
    rcases heH with ⟨habG, hnot_e₀⟩
    rw [Sym2.mem_iff] at hv_in
    rcases hv_in with rfl | rfl
    · have hb_mem : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr habG
      rw [hu_eq, Finset.mem_singleton] at hb_mem
      subst hb_mem
      exact hnot_e₀ (by rw [Sym2.eq_swap]; exact Set.mem_singleton _)
    · have ha_mem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr habG.symm
      rw [hu_eq, Finset.mem_singleton] at ha_mem
      subst ha_mem
      exact hnot_e₀ (Set.mem_singleton _)
  let Iu : Finset H.edgeSet := Finset.univ.filter (fun e : H.edgeSet => u ∈ (e : Sym2 (Fin n)))
  have hIu_card : Iu.card + 1 ≤ Δ := by
    have hmap_sub : Iu.image Subtype.val ⊆ G.incidenceFinset u \ {e₀} := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨e', he'H⟩, he'_Iu, rfl⟩
      have hu_in : u ∈ e' := (Finset.mem_filter.mp he'_Iu).2
      rw [SimpleGraph.edgeSet_deleteEdges] at he'H
      rcases he'H with ⟨he'G, he'_ne⟩
      rw [Finset.mem_sdiff, G.incidenceFinset_eq_filter, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨⟨G.mem_edgeFinset.mpr he'G, hu_in⟩, he'_ne⟩
    have hinj : Set.InjOn (Subtype.val : H.edgeSet → Sym2 (Fin n)) Iu :=
      fun _ _ _ _ h => Subtype.ext h
    have hc1 : Iu.card = (Iu.image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
    have hc2 : (Iu.image Subtype.val).card ≤ (G.incidenceFinset u \ {e₀}).card :=
      Finset.card_le_card hmap_sub
    have he₀_inc : e₀ ∈ G.incidenceFinset u := by
      rw [G.incidenceFinset_eq_filter, Finset.mem_filter]
      exact ⟨G.mem_edgeFinset.mpr he₀, Sym2.mem_mk_left u v⟩
    have hc3 : (G.incidenceFinset u \ {e₀}).card + 1 = G.degree u := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr he₀_inc)
      rw [Finset.card_singleton, G.card_incidenceFinset_eq_degree] at hsdiff
      exact hsdiff
    have hdu : G.degree u ≤ Δ := G.degree_le_maxDegree u
    omega
  have hfree : ((Finset.univ : Finset (Fin Δ)) \ Iu.image c₀).Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro hemp
    have hsub_all : (Finset.univ : Finset (Fin Δ)) ⊆ Iu.image c₀ :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hc_univ := Finset.card_le_card hsub_all
    have hc_im := Finset.card_image_le (s := Iu) (f := c₀)
    rw [Finset.card_univ, Fintype.card_fin] at hc_univ
    omega
  obtain ⟨col₀, hcol₀⟩ := hfree
  have hcol₀_avoid : ∀ e : H.edgeSet, u ∈ (e : Sym2 (Fin n)) → c₀ e ≠ col₀ := by
    intro e hu_in heq
    have hmem_im : col₀ ∈ Iu.image c₀ :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hu_in⟩, heq⟩
    exact (Finset.mem_sdiff.mp hcol₀).2 hmem_im
  have heH_of_ne : ∀ (e : G.edgeSet), e.1 ≠ e₀ → e.1 ∈ H.edgeSet := by
    intro e hne
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨e.2, hne⟩
  let c : G.edgeSet → Fin Δ := fun e =>
    if h : e.1 = e₀ then col₀ else c₀ ⟨e.1, heH_of_ne e h⟩
  apply hnotCol
  refine ⟨c, ?_⟩
  intro e₁ e₂ hne₁₂ ⟨w, hw1, hw2⟩
  dsimp [c]
  split_ifs with h1 h2 h2
  · exact False.elim (hne₁₂ (Subtype.ext (h1.trans h2.symm)))
  · rw [h1, Sym2.mem_iff] at hw1
    rcases hw1 with rfl | rfl
    · exact (hcol₀_avoid ⟨e₂.1, heH_of_ne e₂ h2⟩ hw2).symm
    · exact False.elim (hv_not_mem ⟨e₂.1, heH_of_ne e₂ h2⟩ hw2)
  · rw [h2, Sym2.mem_iff] at hw2
    rcases hw2 with rfl | rfl
    · exact hcol₀_avoid ⟨e₁.1, heH_of_ne e₁ h1⟩ hw1
    · exact False.elim (hv_not_mem ⟨e₁.1, heH_of_ne e₁ h1⟩ hw1)
  · refine hc₀ ⟨e₁.1, heH_of_ne e₁ h1⟩ ⟨e₂.1, heH_of_ne e₂ h2⟩ ?_ ⟨w, hw1, hw2⟩
    intro heq
    exact hne₁₂ (Subtype.ext (congr_arg (Subtype.val : H.edgeSet → Sym2 (Fin n)) heq))

-- Part 2: Double-counting inequalities, Delta = 2, and overfull graphs

lemma edge_has_endpoint_outside_indep {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    ∃ y ∈ Finset.univ \ S, y ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact False.elim (hS a ha b hb he)
    · exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩, Sym2.mem_mk_right a b⟩
  · exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, Sym2.mem_mk_left a b⟩

lemma card_edgeFinset_le_maxDegree_mul_compl {n : ℕ} (G : SimpleGraph (Fin n))
    {S : Finset (Fin n)} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    G.edgeFinset.card ≤ G.maxDegree * (n - S.card) := by
  let Sc : Finset (Fin n) := Finset.univ \ S
  have hsub : G.edgeFinset ⊆ Sc.biUnion (fun y => G.incidenceFinset y) := by
    intro e he
    obtain ⟨y, hySc, hye⟩ := edge_has_endpoint_outside_indep hS he
    refine Finset.mem_biUnion.mpr ⟨y, hySc, ?_⟩
    rw [G.incidenceFinset_eq_filter, Finset.mem_filter]
    exact ⟨he, hye⟩
  have hc1 : G.edgeFinset.card ≤ (Sc.biUnion (fun y => G.incidenceFinset y)).card :=
    Finset.card_le_card hsub
  have hc2 : (Sc.biUnion (fun y => G.incidenceFinset y)).card ≤
      ∑ y ∈ Sc, (G.incidenceFinset y).card := Finset.card_biUnion_le
  have hc3 : ∑ y ∈ Sc, (G.incidenceFinset y).card ≤ ∑ _y ∈ Sc, G.maxDegree := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [G.card_incidenceFinset_eq_degree]
    exact G.degree_le_maxDegree y
  have hc4 : (∑ _y ∈ Sc, G.maxDegree) = G.maxDegree * (n - S.card) := by
    have hcardSc : Sc.card = n - S.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      dsimp [Sc]
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm, hcardSc]
  omega

lemma sum_deg_indep_le_maxDegree_mul_compl {n : ℕ} (G : SimpleGraph (Fin n))
    {S : Finset (Fin n)} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (∑ x ∈ S, G.degree x) ≤ G.maxDegree * (n - S.card) := by
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint (fun x => G.incidenceFinset x) := by
    intro x hx y hy hxy
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hex hey
    rw [G.incidenceFinset_eq_filter, Finset.mem_filter] at hex hey
    induction e using Sym2.ind with
    | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeFinset.mp hex.1
    rcases Sym2.mem_iff.mp hex.2 with hxa | hxb <;>
      rcases Sym2.mem_iff.mp hey.2 with hya | hyb
    · exact hxy (hxa.trans hya.symm)
    · rw [← hxa, ← hyb] at hadj
      exact hS x hx y hy hadj
    · rw [← hxb, ← hya] at hadj
      exact hS x hx y hy hadj.symm
    · exact hxy (hxb.trans hyb.symm)
  have hcard_bi : (S.biUnion (fun x => G.incidenceFinset x)).card = ∑ x ∈ S, G.degree x := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl (fun x _ => G.card_incidenceFinset_eq_degree x)
  have hsub : S.biUnion (fun x => G.incidenceFinset x) ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨x, _, hex⟩
    exact G.incidenceFinset_subset x hex
  have hle_edges : ∑ x ∈ S, G.degree x ≤ G.edgeFinset.card := by
    rw [← hcard_bi]
    exact Finset.card_le_card hsub
  exact hle_edges.trans (card_edgeFinset_le_maxDegree_mul_compl G hS)

lemma case_overfull {n : ℕ} (G : SimpleGraph (Fin n))
    (hover : G.maxDegree * (n / 2) < G.edgeFinset.card)
    {S : Finset (Fin n)} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    2 * S.card ≤ n := by
  have hle := card_edgeFinset_le_maxDegree_mul_compl G hS
  have hlt : G.maxDegree * (n / 2) < G.maxDegree * (n - S.card) := hover.trans_le hle
  have hn_lt : n / 2 < n - S.card :=
    Nat.lt_of_mul_lt_mul_left hlt
  omega

lemma case_maxDegree_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hCrit : OMA.S_vizing_independence_critical_graphs.IsCritical G)
    (hΔ2 : G.maxDegree = 2)
    {S : Finset (Fin n)} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    2 * S.card ≤ n := by
  have hdeg2 : ∀ v : Fin n, 2 ≤ G.degree v := two_le_degree_of_isCritical hCrit
  have hlow : 2 * S.card ≤ ∑ x ∈ S, G.degree x := by
    have hsum : (∑ _x ∈ S, 2) ≤ ∑ x ∈ S, G.degree x :=
      Finset.sum_le_sum (fun x _ => hdeg2 x)
    have hc : (∑ _x ∈ S, 2) = 2 * S.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hhigh := sum_deg_indep_le_maxDegree_mul_compl G hS
  rw [hΔ2] at hhigh
  omega

-- Part 3: Unconditional resolution of all small orders n <= 5

lemma indep_card_add_two_le_n {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg2 : ∀ v : Fin n, 2 ≤ G.degree v)
    {S : Finset (Fin n)} (hSne : S.Nonempty)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    S.card + 2 ≤ n := by
  obtain ⟨x, hxS⟩ := hSne
  have hsub : G.neighborFinset x ⊆ Finset.univ \ S := by
    intro y hy
    rw [G.mem_neighborFinset] at hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩
    intro hyS
    exact hS x hxS y hyS hy
  have hc := Finset.card_le_card hsub
  have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have hdx : 2 ≤ (G.neighborFinset x).card := hdeg2 x
  omega

lemma case_n_le_five {n : ℕ} (hn5 : n ≤ 5) {G : SimpleGraph (Fin n)}
    (hCrit : OMA.S_vizing_independence_critical_graphs.IsCritical G)
    {S : Finset (Fin n)} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    2 * S.card ≤ n := by
  have hdeg2 : ∀ v : Fin n, 2 ≤ G.degree v := two_le_degree_of_isCritical hCrit
  have hΔ2 : 2 ≤ G.maxDegree := two_le_maxDegree_of_isCritical hCrit
  have : Nonempty (Fin n) := hCrit.1.nonempty
  have hn3 : 3 ≤ n := by
    have h := maxDegree_add_one_le_n G inferInstance
    omega
  by_cases hSne : S.Nonempty
  · have hcard2 := indep_card_add_two_le_n hdeg2 hSne hS
    by_cases hn4 : n ≤ 4
    · omega
    · have hn_eq : n = 5 := by omega
      subst hn_eq
      by_cases hS2 : S.card ≤ 2
      · omega
      · exfalso
        have hScard : S.card = 3 := by omega
        let Sc : Finset (Fin 5) := Finset.univ \ S
        have hSccard : Sc.card = 2 := by
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
          rw [Finset.card_univ, Fintype.card_fin, hScard] at hs
          dsimp [Sc]
          omega
        obtain ⟨a, b, hab_ne, hSc_eq⟩ := Finset.card_eq_two.mp hSccard
        have ha_notS : a ∉ S := by
          have ha_mem : a ∈ Sc := by simp [hSc_eq]
          exact (Finset.mem_sdiff.mp ha_mem).2
        have hb_notS : b ∉ S := by
          have hb_mem : b ∈ Sc := by simp [hSc_eq]
          exact (Finset.mem_sdiff.mp hb_mem).2
        have hN_eq : ∀ x ∈ S, G.neighborFinset x = {a, b} := by
          intro x hxS
          have hsub : G.neighborFinset x ⊆ Sc := by
            intro y hy
            rw [G.mem_neighborFinset] at hy
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyS => hS x hxS y hyS hy⟩
          rw [hSc_eq] at hsub
          apply Finset.eq_of_subset_of_card_le hsub
          rw [Finset.card_pair hab_ne]
          exact hdeg2 x
        obtain ⟨x0, x1, x2, hx01, hx02, hx12, hS_eq⟩ := Finset.card_eq_three.mp hScard
        have hx0S : x0 ∈ S := by simp [hS_eq]
        have hx1S : x1 ∈ S := by simp [hS_eq]
        have hx2S : x2 ∈ S := by simp [hS_eq]
        have hx0a : x0 ≠ a := fun h => ha_notS (h ▸ hx0S)
        have hx1a : x1 ≠ a := fun h => ha_notS (h ▸ hx1S)
        have hx2a : x2 ≠ a := fun h => ha_notS (h ▸ hx2S)
        have hx0b : x0 ≠ b := fun h => hb_notS (h ▸ hx0S)
        have hx1b : x1 ≠ b := fun h => hb_notS (h ▸ hx1S)
        have hx2b : x2 ≠ b := fun h => hb_notS (h ▸ hx2S)
        let f : Fin 5 → Fin 5 := ![x0, x1, x2, a, b]
        have hf_inj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            dsimp [f] at hij <;>
            (try rfl) <;>
            exact False.elim (by
              first
              | exact hx01 hij | exact hx01 hij.symm
              | exact hx02 hij | exact hx02 hij.symm
              | exact hx12 hij | exact hx12 hij.symm
              | exact hx0a hij | exact hx0a hij.symm
              | exact hx1a hij | exact hx1a hij.symm
              | exact hx2a hij | exact hx2a hij.symm
              | exact hx0b hij | exact hx0b hij.symm
              | exact hx1b hij | exact hx1b hij.symm
              | exact hx2b hij | exact hx2b hij.symm
              | exact hab_ne hij | exact hab_ne hij.symm)
        let σ : Fin 5 ≃ Fin 5 :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hσ_apply : ∀ i : Fin 5, σ i = f i := fun i => rfl
        have hσ_tri : ∀ i : Fin 5,
            (i.val < 3 ∧ σ i ∈ S) ∨ (i = 3 ∧ σ i = a) ∨ (i = 4 ∧ σ i = b) := by
          intro i
          fin_cases i
          · exact Or.inl ⟨by change 0 < 3; omega, by simpa [hσ_apply, f] using hx0S⟩
          · exact Or.inl ⟨by change 1 < 3; omega, by simpa [hσ_apply, f] using hx1S⟩
          · exact Or.inl ⟨by change 2 < 3; omega, by simpa [hσ_apply, f] using hx2S⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        have hxa : ∀ x ∈ S, G.Adj x a := fun x hx =>
          (G.mem_neighborFinset x a).mp (by simp [hN_eq x hx])
        have hxb : ∀ x ∈ S, G.Adj x b := fun x hx =>
          (G.mem_neighborFinset x b).mp (by simp [hN_eq x hx])
        have hS_sub_Na : S ⊆ G.neighborFinset a := fun x hx =>
          (G.mem_neighborFinset a x).mpr (hxa x hx).symm
        have hv3 : (3 : Fin 5).val = 3 := rfl
        have hv4 : (4 : Fin 5).val = 4 := rfl
        by_cases hab_adj : G.Adj a b
        · -- Case G ≃ K_{3,2} + s(3, 4), maxDegree = 4, Class 1
          let rel4 : Fin 5 → Fin 5 → Prop := fun i j =>
            (i.val < 3 ∧ 3 ≤ j.val) ∨ (j.val < 3 ∧ 3 ≤ i.val) ∨
            (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
          have hadj_iff : ∀ i j : Fin 5, G.Adj (σ i) (σ j) ↔ rel4 i j := by
            intro i j
            rcases hσ_tri i with ⟨hi, hiS⟩ | ⟨rfl, hia⟩ | ⟨rfl, hib⟩ <;>
              rcases hσ_tri j with ⟨hj, hjS⟩ | ⟨rfl, hja⟩ | ⟨rfl, hjb⟩
            · refine ⟨fun h => False.elim (hS _ hiS _ hjS h), ?_⟩
              rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
              · omega
              · omega
              · simp only [hv3] at hi; omega
              · simp only [hv4] at hi; omega
            · exact ⟨fun _ => Or.inl ⟨hi, le_rfl⟩, fun _ => hja ▸ hxa _ hiS⟩
            · exact ⟨fun _ => Or.inl ⟨hi, by omega⟩, fun _ => hjb ▸ hxb _ hiS⟩
            · exact ⟨fun _ => Or.inr (Or.inl ⟨hj, le_rfl⟩), fun _ => hia ▸ (hxa _ hjS).symm⟩
            · refine ⟨fun h => False.elim (G.ne_of_adj h rfl), ?_⟩
              rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
              · omega
              · omega
              · exact absurd (congr_arg Fin.val h) (by simp only [hv3, hv4]; omega)
              · exact absurd (congr_arg Fin.val h) (by simp only [hv3, hv4]; omega)
            · exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
                fun _ => by rw [hia, hjb]; exact hab_adj⟩
            · exact ⟨fun _ => Or.inr (Or.inl ⟨hj, by omega⟩), fun _ => hib ▸ (hxb _ hjS).symm⟩
            · exact ⟨fun _ => Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
                fun _ => by rw [hib, hja]; exact hab_adj.symm⟩
            · refine ⟨fun h => False.elim (G.ne_of_adj h rfl), ?_⟩
              rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
              · simp only [hv4] at h; omega
              · simp only [hv4] at h; omega
              · exact absurd (congr_arg Fin.val h) (by simp only [hv3, hv4]; omega)
              · exact absurd (congr_arg Fin.val h) (by simp only [hv3, hv4]; omega)
          have hdeg_a : 4 ≤ G.degree a := by
            have hsub : insert b S ⊆ G.neighborFinset a :=
              Finset.insert_subset ((G.mem_neighborFinset a b).mpr hab_adj) hS_sub_Na
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hb_notS, hScard] at hc
            exact hc
          have hΔ_eq : G.maxDegree = 4 := by
            have hle4 : G.maxDegree ≤ 4 := by
              have h5 := maxDegree_add_one_le_n G inferInstance
              omega
            have hge4 : 4 ≤ G.maxDegree := hdeg_a.trans (G.degree_le_maxDegree a)
            omega
          obtain ⟨col4, hcol4_ok⟩ := k32_plus_edge_col4
          apply hCrit.2.1
          rw [hΔ_eq]
          refine ⟨fun e => col4 (Sym2.map σ.symm e.1), ?_⟩
          rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne₁₂ ⟨w, hw1, hw2⟩
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
          rw [SimpleGraph.mem_edgeSet] at he₁ he₂
          have ha1 : rel4 (σ.symm u₁) (σ.symm v₁) := by
            rw [← hadj_iff, σ.apply_symm_apply, σ.apply_symm_apply]
            exact he₁
          have ha2 : rel4 (σ.symm u₂) (σ.symm v₂) := by
            rw [← hadj_iff, σ.apply_symm_apply, σ.apply_symm_apply]
            exact he₂
          have hmap_ne : s(σ.symm u₁, σ.symm v₁) ≠ s(σ.symm u₂, σ.symm v₂) := by
            intro hm
            apply hne₁₂
            apply Subtype.ext
            exact Sym2.map.injective σ.symm.injective hm
          have hmw1 : σ.symm w ∈ s(σ.symm u₁, σ.symm v₁) := by
            rw [Sym2.mem_iff] at hw1 ⊢
            exact hw1.imp (congr_arg σ.symm) (congr_arg σ.symm)
          have hmw2 : σ.symm w ∈ s(σ.symm u₂, σ.symm v₂) := by
            rw [Sym2.mem_iff] at hw2 ⊢
            exact hw2.imp (congr_arg σ.symm) (congr_arg σ.symm)
          exact hcol4_ok _ _ _ _ (σ.symm w) ha1 ha2 hmap_ne hmw1 hmw2
        · -- Case G ≃ K_{3,2}, maxDegree = 3, Class 1
          let rel3 : Fin 5 → Fin 5 → Prop := fun i j =>
            (i.val < 3 ∧ 3 ≤ j.val) ∨ (j.val < 3 ∧ 3 ≤ i.val)
          have hadj_iff : ∀ i j : Fin 5, G.Adj (σ i) (σ j) ↔ rel3 i j := by
            intro i j
            rcases hσ_tri i with ⟨hi, hiS⟩ | ⟨rfl, hia⟩ | ⟨rfl, hib⟩ <;>
              rcases hσ_tri j with ⟨hj, hjS⟩ | ⟨rfl, hja⟩ | ⟨rfl, hjb⟩
            · refine ⟨fun h => False.elim (hS _ hiS _ hjS h), ?_⟩
              rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
            · exact ⟨fun _ => Or.inl ⟨hi, le_rfl⟩, fun _ => hja ▸ hxa _ hiS⟩
            · exact ⟨fun _ => Or.inl ⟨hi, by omega⟩, fun _ => hjb ▸ hxb _ hiS⟩
            · exact ⟨fun _ => Or.inr ⟨hj, le_rfl⟩, fun _ => hia ▸ (hxa _ hjS).symm⟩
            · refine ⟨fun h => False.elim (G.ne_of_adj h rfl), ?_⟩
              rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
            · refine ⟨fun h => False.elim (hab_adj (by rwa [← hia, ← hjb])), ?_⟩
              rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp only [hv3, hv4] at h <;> omega
            · exact ⟨fun _ => Or.inr ⟨hj, by omega⟩, fun _ => hib ▸ (hxb _ hjS).symm⟩
            · refine ⟨fun h => False.elim (hab_adj (by rw [← hja, ← hib]; exact h.symm)), ?_⟩
              rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp only [hv3, hv4] at h <;> omega
            · refine ⟨fun h => False.elim (G.ne_of_adj h rfl), ?_⟩
              rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp only [hv4] at h <;> omega
          have hdeg_le3 : ∀ v : Fin 5, G.degree v ≤ 3 := by
            intro v
            by_cases hvS : v ∈ S
            · change (G.neighborFinset v).card ≤ 3
              rw [hN_eq v hvS, Finset.card_pair hab_ne]
              omega
            · have hvSc : v ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
              rw [hSc_eq, Finset.mem_insert, Finset.mem_singleton] at hvSc
              have hsub : G.neighborFinset v ⊆ S := by
                intro z hz
                rw [G.mem_neighborFinset] at hz
                by_contra hzS
                have hzSc : z ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩
                rw [hSc_eq, Finset.mem_insert, Finset.mem_singleton] at hzSc
                rcases hvSc with rfl | rfl <;> rcases hzSc with rfl | rfl
                · exact G.ne_of_adj hz rfl
                · exact hab_adj hz
                · exact hab_adj hz.symm
                · exact G.ne_of_adj hz rfl
              have hc := Finset.card_le_card hsub
              rw [hScard] at hc
              exact hc
          have hdeg_a : 3 ≤ G.degree a := by
            have hc := Finset.card_le_card hS_sub_Na
            rwa [hScard] at hc
          have hΔ_eq : G.maxDegree = 3 := by
            have hle3 : G.maxDegree ≤ 3 := G.maxDegree_le_of_forall_degree_le 3 hdeg_le3
            have hge3 : 3 ≤ G.maxDegree := hdeg_a.trans (G.degree_le_maxDegree a)
            omega
          obtain ⟨col3, hcol3_ok⟩ := k32_col3
          apply hCrit.2.1
          rw [hΔ_eq]
          refine ⟨fun e => col3 (Sym2.map σ.symm e.1), ?_⟩
          rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne₁₂ ⟨w, hw1, hw2⟩
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
          rw [SimpleGraph.mem_edgeSet] at he₁ he₂
          have ha1 : rel3 (σ.symm u₁) (σ.symm v₁) := by
            rw [← hadj_iff, σ.apply_symm_apply, σ.apply_symm_apply]
            exact he₁
          have ha2 : rel3 (σ.symm u₂) (σ.symm v₂) := by
            rw [← hadj_iff, σ.apply_symm_apply, σ.apply_symm_apply]
            exact he₂
          have hmap_ne : s(σ.symm u₁, σ.symm v₁) ≠ s(σ.symm u₂, σ.symm v₂) := by
            intro hm
            apply hne₁₂
            apply Subtype.ext
            exact Sym2.map.injective σ.symm.injective hm
          have hmw1 : σ.symm w ∈ s(σ.symm u₁, σ.symm v₁) := by
            rw [Sym2.mem_iff] at hw1 ⊢
            exact hw1.imp (congr_arg σ.symm) (congr_arg σ.symm)
          have hmw2 : σ.symm w ∈ s(σ.symm u₂, σ.symm v₂) := by
            rw [Sym2.mem_iff] at hw2 ⊢
            exact hw2.imp (congr_arg σ.symm) (congr_arg σ.symm)
          exact hcol3_ok _ _ _ _ (σ.symm w) ha1 ha2 hmap_ne hmw1 hmw2
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    simp

-- Part 4: Assembling main from H1 and H2

theorem main : H1 → H2 → type_of% @OMA.S_vizing_independence_critical_graphs.main := by
  intro h1 h2 n G hCrit S hS
  have hΔ2 : 2 ≤ G.maxDegree := two_le_maxDegree_of_isCritical hCrit
  have hdeg2 : ∀ v : Fin n, 2 ≤ G.degree v := two_le_degree_of_isCritical hCrit
  have : Nonempty (Fin n) := hCrit.1.nonempty
  have hΔ_lt_n : G.maxDegree + 1 ≤ n := maxDegree_add_one_le_n G inferInstance
  by_cases hover : G.maxDegree * (n / 2) < G.edgeFinset.card
  · exact case_overfull G hover hS
  · have hnon_over : G.edgeFinset.card ≤ G.maxDegree * (n / 2) := le_of_not_gt hover
    by_cases hΔ_eq2 : G.maxDegree = 2
    · exact case_maxDegree_two hCrit hΔ_eq2 hS
    · have hΔ3 : 3 ≤ G.maxDegree := by omega
      by_cases hn5 : n ≤ 5
      · exact case_n_le_five hn5 hCrit hS
      · have hn6 : 6 ≤ n := by omega
        by_cases hΔ6 : G.maxDegree ≤ 6
        · exact h1 n hn6 G hCrit hΔ3 hΔ6 hdeg2 hnon_over S hS
        · have hΔ7 : 7 ≤ G.maxDegree := by omega
          exact h2 n G hCrit hΔ7 hΔ_lt_n hdeg2 hnon_over S hS

end OMA.R_vizing_independence_critical_graphs_R1
