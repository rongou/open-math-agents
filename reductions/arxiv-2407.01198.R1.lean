import OMAStatements.S_arxiv_2407_01198
import Mathlib

-- Reduction arxiv-2407.01198.R1 of Cycles of weight divisible by k
-- Credit: @minimumnz
-- Following Ajit A. Diwan (arXiv:2407.01198, Section 3 and Section 4 Question 2):
-- 1. Proves canonical Fin n vertex reduction and connected-component reduction unconditionally:
--    any finite graph G with minDegree >= |A| + 1 contains a connected component whose induced
--    graph on Fin n is Connected, preserves minDegree >= |A| + 1, and embeds zero-weight simple
--    cycles into G.
-- 2. Proves the entire |A| = 2 case (minDegree >= 3 over any group A of order 2, with arbitrary
--    vertex and edge weights) unconditionally via a K-free vertex-deficit induction (eliminating
--    the auxiliary clique K and Case 2 from Diwan's Lemma 3 by choosing v in U maximizing m(v)).
-- 3. Isolates H1 (Diwan's Theorem 2, proved in arXiv:2407.01198 Section 3: minDegree >= 2|A| - 1
--    for |A| >= 3) and H2 (Diwan's open Question 2: |A| + 1 <= minDegree <= 2|A| - 2 for |A| >= 3).

namespace OMA.R_arxiv_2407_01198_R1

def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected →
    3 ≤ Fintype.card A →
    2 * Fintype.card A ≤ G.minDegree + 1 →
    ∃ (u : Fin n) (c : G.Walk u u),
      c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0

def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected →
    3 ≤ Fintype.card A →
    Fintype.card A + 1 ≤ G.minDegree →
    G.minDegree + 2 ≤ 2 * Fintype.card A →
    ∃ (u : Fin n) (c : G.Walk u u),
      c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0

lemma map_cycleWeight {V V' A : Type} [AddCommGroup A]
    {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G →g G')
    (wv : V' → A) (we : Sym2 V' → A) {u : V} (c : G.Walk u u) :
    OMA.S_arxiv_2407_01198.cycleWeight G' wv we (c.map f) =
      OMA.S_arxiv_2407_01198.cycleWeight G (fun x => wv (f x)) (fun e => we (Sym2.map f e)) c := by
  unfold OMA.S_arxiv_2407_01198.cycleWeight
  rw [SimpleGraph.Walk.support_map, ← List.map_tail, List.map_map,
    SimpleGraph.Walk.edges_map, List.map_map]
  rfl

lemma walk_support_reachable {V : Type*} {G : SimpleGraph V} {v₀ x y : V}
    (hx : G.Reachable v₀ x) (p : G.Walk x y) :
    ∀ z ∈ p.support, G.Reachable v₀ z := by
  induction p with
  | nil =>
      intro z hz
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hx
  | @cons a b _ hadj tail ih =>
      intro z hz
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hx
      · exact ih (hx.trans hadj.reachable) z hz'

lemma exists_connected_fin_reduction {A V : Type} [AddCommGroup A]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → A) (we : Sym2 V → A) (hpos : 1 ≤ G.minDegree) :
    ∃ (n : ℕ) (G₂ : SimpleGraph (Fin n)) (dec₂ : DecidableRel G₂.Adj)
      (wv₂ : Fin n → A) (we₂ : Sym2 (Fin n) → A),
      G₂.Connected ∧
      G.minDegree ≤ @SimpleGraph.minDegree (Fin n) G₂ _ dec₂ ∧
      ((∃ (u₂ : Fin n) (c₂ : G₂.Walk u₂ u₂),
          c₂.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G₂ wv₂ we₂ c₂ = 0) →
        ∃ (u : V) (c : G.Walk u u),
          c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0) := by
  classical
  have hnonempty : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hsub : Subsingleton V := inferInstance
    have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
    omega
  obtain ⟨v₀⟩ := hnonempty
  let s : Set V := {w : V | G.Reachable v₀ w}
  have hv₀_mem : v₀ ∈ s := SimpleGraph.Reachable.refl v₀
  let G₁ : SimpleGraph s := G.induce s
  have hG₁_conn : G₁.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y => ?_, ⟨⟨v₀, hv₀_mem⟩⟩⟩
    have hxy : G.Reachable x.1 y.1 := x.2.symm.trans y.2
    obtain ⟨p⟩ := hxy
    exact ⟨p.induce s (walk_support_reachable x.2 p)⟩
  let fs : Fintype s := Fintype.ofFinite s
  letI : Fintype s := fs
  let n : ℕ := Fintype.card s
  let eS : s ≃ Fin n := Fintype.equivFin s
  let G₂ : SimpleGraph (Fin n) := G₁.map eS
  let iso : G₁ ≃g G₂ := SimpleGraph.Iso.map eS G₁
  let dec₂ : DecidableRel G₂.Adj := Classical.decRel G₂.Adj
  letI : DecidableRel G₂.Adj := dec₂
  have hG₂_conn : G₂.Connected := iso.connected_iff.mp hG₁_conn
  haveI : Nonempty (Fin n) := hG₂_conn.nonempty
  have hmin_le : G.minDegree ≤ G₂.minDegree := by
    refine G₂.le_minDegree_of_forall_le_degree G.minDegree fun i => ?_
    let u : s := eS.symm i
    have hu_deg : G.minDegree ≤ G.degree u.1 := G.minDegree_le_degree u.1
    refine le_trans hu_deg ?_
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    let toN : G.neighborSet u.1 → G₂.neighborSet i := fun w =>
      let hw_s : w.1 ∈ s := u.2.trans w.2.reachable
      ⟨eS ⟨w.1, hw_s⟩, by
        have hadj₁ : G₁.Adj u ⟨w.1, hw_s⟩ := SimpleGraph.induce_adj.mpr w.2
        have hadj₂ : G₂.Adj (iso u) (iso ⟨w.1, hw_s⟩) := iso.map_adj_iff.mpr hadj₁
        have hi_eq : iso u = i := eS.apply_symm_apply i
        rwa [hi_eq] at hadj₂⟩
    have htoN_inj : Function.Injective toN := by
      intro w₁ w₂ h
      have heq := congrArg Subtype.val h
      have hs_eq := eS.injective heq
      exact Subtype.ext (congrArg (fun z : s => z.1) hs_eq)
    exact Fintype.card_le_of_injective toN htoN_inj
  let φ : G₂ →g G := (SimpleGraph.Embedding.induce s).toHom.comp iso.symm.toHom
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp iso.symm.injective
  refine ⟨n, G₂, dec₂, fun x => wv (φ x), fun e => we (Sym2.map φ e),
    hG₂_conn, hmin_le, ?_⟩
  rintro ⟨u₂, c₂, hc₂, hw₂⟩
  refine ⟨φ u₂, c₂.map φ, (SimpleGraph.Walk.isCycle_map_iff_of_injective hφ_inj).mpr hc₂, ?_⟩
  rw [map_cycleWeight φ wv we c₂]
  exact hw₂

lemma zero_or_zero_of_card_two {A : Type*} [Zero A] [Fintype A]
    (hcard : Fintype.card A = 2) {a b : A} (hab : a ≠ b) : a = 0 ∨ b = 0 := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨ha0, hb0⟩
  have hbc : b ∉ ({(0 : A)} : Finset A) := by simp [hb0]
  have habc : a ∉ ({b, (0 : A)} : Finset A) := by simp [hab, ha0]
  have hc3 : ({a, b, (0 : A)} : Finset A).card = 3 := by
    rw [Finset.card_insert_of_notMem habc, Finset.card_insert_of_notMem hbc, Finset.card_singleton]
  have hle : ({a, b, (0 : A)} : Finset A).card ≤ (Finset.univ : Finset A).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [hc3, Finset.card_univ, hcard] at hle
  omega

lemma cons_concat_isCycle_and_weight {V A : Type} [AddCommGroup A]
    {G : SimpleGraph V} (wv : V → A) (we : Sym2 V → A)
    {v x y : V} (P : G.Walk x y) (hP : P.IsPath)
    (hxy : x ≠ y) (hv_not : v ∉ P.support) (hvx : G.Adj v x) (hyv : G.Adj y v) :
    (SimpleGraph.Walk.cons hvx (P.concat hyv)).IsCycle ∧
      OMA.S_arxiv_2407_01198.cycleWeight G wv we (SimpleGraph.Walk.cons hvx (P.concat hyv)) =
        ((P.support.map wv).sum + (P.edges.map we).sum) + wv v + we s(v, x) + we s(y, v) := by
  constructor
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hP.concat hv_not hyv, ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (heP | he_eq)
    · exact hv_not (SimpleGraph.Walk.fst_mem_support_of_mem_edges P heP)
    · rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨rfl, hx_eq⟩ | ⟨_, hxy_eq⟩
      · exact hvx.ne hx_eq.symm
      · exact hxy hxy_eq
  · unfold OMA.S_arxiv_2407_01198.cycleWeight
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_concat,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat]
    simp only [List.concat_eq_append, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil, add_zero]
    abel

lemma deficit_induction_z2 {A : Type} [AddCommGroup A] [Fintype A]
    (hcardA : Fintype.card A = 2) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A) :
    ∀ (k : ℕ) (U : Finset (Fin n)) (m : Fin n → ℕ),
      U.card = k → U.Nonempty →
      (∀ u ∈ U, 3 ≤ (U.filter (fun w => G.Adj u w)).card + m u) →
      (∃ (u : Fin n) (c : G.Walk u u),
          c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0) ∨
        (∃ x ∈ U, 3 ≤ m x) ∨
        (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 ≤ m x ∧ 2 ≤ m y ∧
          ∃ P : G.Walk x y, P.IsPath ∧ ∀ w ∈ P.support, w ∈ U) ∨
        (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 1 ≤ m x ∧ 1 ≤ m y ∧
          ∃ (P₁ P₂ : G.Walk x y), P₁.IsPath ∧ P₂.IsPath ∧
            (∀ w ∈ P₁.support, w ∈ U) ∧ (∀ w ∈ P₂.support, w ∈ U) ∧
            (P₁.support.map wv).sum + (P₁.edges.map we).sum ≠
              (P₂.support.map wv).sum + (P₂.edges.map we).sum) := by
  intro k
  induction k with
  | zero =>
      intro U _ hcard hne _
      exact False.elim (Finset.card_ne_zero.mpr hne hcard)
  | succ k ih =>
      intro U m hcard hne hdeg
      obtain ⟨v, hvU, hv_max⟩ := Finset.exists_max_image U m hne
      by_cases hk0 : k = 0
      · subst hk0
        have hU_eq : U = {v} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
          rw [hz] at hvU ⊢
          rw [Finset.mem_singleton.mp hvU]
        have hfilt_empty : U.filter (fun w => G.Adj v w) = ∅ := by
          rw [hU_eq]
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hw_eq, hadj⟩
          subst hw_eq
          exact G.loopless.irrefl w hadj
        have hmv : 3 ≤ m v := by
          have hd := hdeg v hvU
          rw [hfilt_empty, Finset.card_empty, zero_add] at hd
          exact hd
        exact Or.inr (Or.inl ⟨v, hvU, hmv⟩)
      · let U' : Finset (Fin n) := U.erase v
        have hcard' : U'.card = k := by
          rw [Finset.card_erase_of_mem hvU, hcard]
          omega
        have hne' : U'.Nonempty := Finset.card_pos.mp (by omega)
        let m' : Fin n → ℕ := fun u => if G.Adj v u then m u + 1 else m u
        have hdeg' : ∀ u ∈ U', 3 ≤ (U'.filter (fun w => G.Adj u w)).card + m' u := by
          intro u hu'
          have huU : u ∈ U := Finset.mem_of_mem_erase hu'
          have hd := hdeg u huU
          by_cases hadj : G.Adj v u
          · have hadj' : G.Adj u v := hadj.symm
            have hv_in : v ∈ U.filter (fun w => G.Adj u w) :=
              Finset.mem_filter.mpr ⟨hvU, hadj'⟩
            have hfeq : U'.filter (fun w => G.Adj u w) =
                (U.filter (fun w => G.Adj u w)).erase v := by
              ext w
              simp only [U', Finset.mem_filter, Finset.mem_erase]
              tauto
            have hfc : (U'.filter (fun w => G.Adj u w)).card + 1 =
                (U.filter (fun w => G.Adj u w)).card := by
              rw [hfeq]
              exact Finset.card_erase_add_one hv_in
            simp only [m', if_pos hadj]
            omega
          · have hadj' : ¬ G.Adj u v := fun h => hadj h.symm
            have hfeq : U'.filter (fun w => G.Adj u w) = U.filter (fun w => G.Adj u w) := by
              ext w
              simp only [U', Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hwU⟩, hwu⟩; exact ⟨hwU, hwu⟩
              · rintro ⟨hwU, hwu⟩
                refine ⟨⟨?_, hwU⟩, hwu⟩
                rintro rfl
                exact hadj' hwu
            simp only [m', if_neg hadj, hfeq]
            exact hd
        rcases ih U' m' hcard' hne' hdeg' with hCyc | hA | hB | hC
        · exact Or.inl hCyc
        · rcases hA with ⟨x, hxU', hmx'⟩
          have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
          have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
          by_cases hadj : G.Adj v x
          · simp only [m', if_pos hadj] at hmx'
            have hmx2 : 2 ≤ m x := by omega
            have hmv2 : 2 ≤ m v := le_trans hmx2 (hv_max x hxU)
            let P : G.Walk x v := SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil
            have hP_path : P.IsPath := by simp [P, hxv]
            have hP_U : ∀ w ∈ P.support, w ∈ U := by
              intro w hw
              simp only [P, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact hxU
              · exact hvU
            exact Or.inr (Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx2, hmv2, P, hP_path, hP_U⟩))
          · simp only [m', if_neg hadj] at hmx'
            exact Or.inr (Or.inl ⟨x, hxU, hmx'⟩)
        · rcases hB with ⟨x, hxU', y, hyU', hxy, hmx', hmy', P, hP_path, hP_U'⟩
          have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
          have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
          have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
          have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
          have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hP_U' v hv)).1 rfl
          have hP_U : ∀ w ∈ P.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hP_U' w hw)
          by_cases hvx : G.Adj v x
          · by_cases hvy : G.Adj v y
            · simp only [m', if_pos hvx] at hmx'
              simp only [m', if_pos hvy] at hmy'
              have hmx1 : 1 ≤ m x := by omega
              have hmy1 : 1 ≤ m y := by omega
              have hmv1 : 1 ≤ m v := le_trans hmx1 (hv_max x hxU)
              let P_vxvy : G.Walk x y :=
                SimpleGraph.Walk.cons hvx.symm
                  (SimpleGraph.Walk.cons hvy SimpleGraph.Walk.nil)
              have hP_vxvy_path : P_vxvy.IsPath := by
                rw [SimpleGraph.Walk.cons_isPath_iff]
                refine ⟨by simp [hvy.ne], ?_⟩
                simp [hxv, hxy]
              have hP_vxvy_U : ∀ w ∈ P_vxvy.support, w ∈ U := by
                intro w hw
                simp only [P_vxvy, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl
                · exact hxU
                · exact hvU
                · exact hyU
              let P_vxP : G.Walk v y := SimpleGraph.Walk.cons hvx P
              have hP_vxP_path : P_vxP.IsPath := hP_path.cons hv_not_P
              have hP_vxP_U : ∀ w ∈ P_vxP.support, w ∈ U := by
                intro w hw
                simp only [P_vxP, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · exact hvU
                · exact hP_U w hw'
              let P_vy : G.Walk v y := SimpleGraph.Walk.cons hvy SimpleGraph.Walk.nil
              have hP_vy_path : P_vy.IsPath := by simp [P_vy, hvy.ne]
              have hP_vy_U : ∀ w ∈ P_vy.support, w ∈ U := by
                intro w hw
                simp only [P_vy, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · exact hvU
                · exact hyU
              let P_Pyv : G.Walk x v := P.concat hvy.symm
              have hP_Pyv_path : P_Pyv.IsPath := hP_path.concat hv_not_P hvy.symm
              have hP_Pyv_U : ∀ w ∈ P_Pyv.support, w ∈ U := by
                intro w hw
                simp only [P_Pyv, SimpleGraph.Walk.support_concat, List.concat_eq_append,
                  List.mem_append, List.mem_singleton] at hw
                rcases hw with hw' | rfl
                · exact hP_U w hw'
                · exact hvU
              let P_xv : G.Walk x v := SimpleGraph.Walk.cons hvx.symm SimpleGraph.Walk.nil
              have hP_xv_path : P_xv.IsPath := by simp [P_xv, hxv]
              have hP_xv_U : ∀ w ∈ P_xv.support, w ∈ U := by
                intro w hw
                simp only [P_xv, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · exact hxU
                · exact hvU
              by_cases heq1 : (P.support.map wv).sum + (P.edges.map we).sum =
                  (P_vxvy.support.map wv).sum + (P_vxvy.edges.map we).sum
              · by_cases heq2 : (P_vxP.support.map wv).sum + (P_vxP.edges.map we).sum =
                    (P_vy.support.map wv).sum + (P_vy.edges.map we).sum
                · by_cases heq3 : (P_Pyv.support.map wv).sum + (P_Pyv.edges.map we).sum =
                      (P_xv.support.map wv).sum + (P_xv.edges.map we).sum
                  · obtain ⟨hCyc, hCyc_w⟩ :=
                      cons_concat_isCycle_and_weight wv we P hP_path hxy hv_not_P hvx hvy.symm
                    refine Or.inl ⟨v, SimpleGraph.Walk.cons hvx (P.concat hvy.symm), hCyc, ?_⟩
                    rw [hCyc_w]
                    set wP : A := (P.support.map wv).sum + (P.edges.map we).sum
                    have hs_xv : s(x, v) = s(v, x) := Sym2.eq_swap
                    have hs_vy : s(v, y) = s(y, v) := Sym2.eq_swap
                    have hw_vxvy : (P_vxvy.support.map wv).sum + (P_vxvy.edges.map we).sum =
                        wv x + wv v + wv y + we s(v, x) + we s(y, v) := by
                      simp only [P_vxvy, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                        SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
                        hs_xv, hs_vy]
                      abel
                    have hw_vxP : (P_vxP.support.map wv).sum + (P_vxP.edges.map we).sum =
                        wv v + we s(v, x) + wP := by
                      simp only [P_vxP, wP, SimpleGraph.Walk.support_cons,
                        SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
                      abel
                    have hw_vy : (P_vy.support.map wv).sum + (P_vy.edges.map we).sum =
                        wv v + wv y + we s(y, v) := by
                      simp only [P_vy, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                        SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, hs_vy]
                    have hw_Pyv : (P_Pyv.support.map wv).sum + (P_Pyv.edges.map we).sum =
                        wP + wv v + we s(y, v) := by
                      simp only [P_Pyv, wP, SimpleGraph.Walk.support_concat,
                        SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.map_append,
                        List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
                        add_zero]
                      abel
                    have hw_xv : (P_xv.support.map wv).sum + (P_xv.edges.map we).sum =
                        wv x + wv v + we s(v, x) := by
                      simp only [P_xv, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                        SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, hs_xv]
                    have hE1 : (wv x + wv v + wv y + we s(v, x) + we s(y, v)) - wP = 0 := by
                      rw [← hw_vxvy, ← heq1, sub_self]
                    have hE2 : (wv v + we s(v, x) + wP) - (wv v + wv y + we s(y, v)) = 0 := by
                      rw [← hw_vxP, ← hw_vy, heq2, sub_self]
                    have hE3 : (wP + wv v + we s(y, v)) - (wv x + wv v + we s(v, x)) = 0 := by
                      rw [← hw_Pyv, ← hw_xv, heq3, sub_self]
                    calc
                      wP + wv v + we s(v, x) + we s(y, v)
                        = ((wv x + wv v + wv y + we s(v, x) + we s(y, v)) - wP) +
                            ((wv v + we s(v, x) + wP) - (wv v + wv y + we s(y, v))) +
                            ((wP + wv v + we s(y, v)) - (wv x + wv v + we s(v, x))) := by abel
                      _ = 0 := by rw [hE1, hE2, hE3, add_zero, add_zero]
                  · exact Or.inr (Or.inr (Or.inr ⟨x, hxU, v, hvU, hxv, hmx1, hmv1,
                      P_Pyv, P_xv, hP_Pyv_path, hP_xv_path, hP_Pyv_U, hP_xv_U, heq3⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨v, hvU, y, hyU, hyv_ne.symm, hmv1, hmy1,
                    P_vxP, P_vy, hP_vxP_path, hP_vy_path, hP_vxP_U, hP_vy_U, heq2⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨x, hxU, y, hyU, hxy, hmx1, hmy1,
                  P, P_vxvy, hP_path, hP_vxvy_path, hP_U, hP_vxvy_U, heq1⟩))
            · simp only [m', if_neg hvy] at hmy'
              have hmv2 : 2 ≤ m v := le_trans hmy' (hv_max y hyU)
              let P' : G.Walk v y := SimpleGraph.Walk.cons hvx P
              have hP'_path : P'.IsPath := hP_path.cons hv_not_P
              have hP'_U : ∀ w ∈ P'.support, w ∈ U := by
                intro w hw
                simp only [P', SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · exact hvU
                · exact hP_U w hw'
              exact Or.inr (Or.inr (Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy',
                P', hP'_path, hP'_U⟩))
          · simp only [m', if_neg hvx] at hmx'
            by_cases hvy : G.Adj v y
            · have hmv2 : 2 ≤ m v := le_trans hmx' (hv_max x hxU)
              let P' : G.Walk x v := P.concat hvy.symm
              have hP'_path : P'.IsPath := hP_path.concat hv_not_P hvy.symm
              have hP'_U : ∀ w ∈ P'.support, w ∈ U := by
                intro w hw
                simp only [P', SimpleGraph.Walk.support_concat, List.concat_eq_append,
                  List.mem_append, List.mem_singleton] at hw
                rcases hw with hw' | rfl
                · exact hP_U w hw'
                · exact hvU
              exact Or.inr (Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx', hmv2,
                P', hP'_path, hP'_U⟩))
            · simp only [m', if_neg hvy] at hmy'
              exact Or.inr (Or.inr (Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy', P, hP_path, hP_U⟩))
        · rcases hC with ⟨x, hxU', y, hyU', hxy, hmx', hmy',
            P₁, P₂, hP₁_path, hP₂_path, hP₁_U', hP₂_U', hne_w⟩
          have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
          have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
          have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
          have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
          have hv_not_P₁ : v ∉ P₁.support := fun hv => (Finset.mem_erase.mp (hP₁_U' v hv)).1 rfl
          have hv_not_P₂ : v ∉ P₂.support := fun hv => (Finset.mem_erase.mp (hP₂_U' v hv)).1 rfl
          have hP₁_U : ∀ w ∈ P₁.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hP₁_U' w hw)
          have hP₂_U : ∀ w ∈ P₂.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hP₂_U' w hw)
          by_cases hvx : G.Adj v x
          · by_cases hvy : G.Adj v y
            · obtain ⟨hC₁, hC₁_w⟩ :=
                cons_concat_isCycle_and_weight wv we P₁ hP₁_path hxy hv_not_P₁ hvx hvy.symm
              obtain ⟨hC₂, hC₂_w⟩ :=
                cons_concat_isCycle_and_weight wv we P₂ hP₂_path hxy hv_not_P₂ hvx hvy.symm
              let C₁ : G.Walk v v := SimpleGraph.Walk.cons hvx (P₁.concat hvy.symm)
              let C₂ : G.Walk v v := SimpleGraph.Walk.cons hvx (P₂.concat hvy.symm)
              have hC_ne : OMA.S_arxiv_2407_01198.cycleWeight G wv we C₁ ≠
                  OMA.S_arxiv_2407_01198.cycleWeight G wv we C₂ := by
                intro heqC
                rw [hC₁_w, hC₂_w] at heqC
                apply hne_w
                have hsub :
                    (((P₁.support.map wv).sum + (P₁.edges.map we).sum) +
                      wv v + we s(v, x) + we s(y, v)) -
                    (((P₂.support.map wv).sum + (P₂.edges.map we).sum) +
                      wv v + we s(v, x) + we s(y, v)) = 0 := sub_eq_zero.mpr heqC
                have hsub2 : ((P₁.support.map wv).sum + (P₁.edges.map we).sum) -
                    ((P₂.support.map wv).sum + (P₂.edges.map we).sum) = 0 := by
                  calc
                    ((P₁.support.map wv).sum + (P₁.edges.map we).sum) -
                        ((P₂.support.map wv).sum + (P₂.edges.map we).sum)
                      = (((P₁.support.map wv).sum + (P₁.edges.map we).sum) +
                          wv v + we s(v, x) + we s(y, v)) -
                        (((P₂.support.map wv).sum + (P₂.edges.map we).sum) +
                          wv v + we s(v, x) + we s(y, v)) := by abel
                    _ = 0 := hsub
                exact sub_eq_zero.mp hsub2
              rcases zero_or_zero_of_card_two hcardA hC_ne with h01 | h02
              · exact Or.inl ⟨v, C₁, hC₁, h01⟩
              · exact Or.inl ⟨v, C₂, hC₂, h02⟩
            · simp only [m', if_neg hvy] at hmy'
              have hmv1 : 1 ≤ m v := le_trans hmy' (hv_max y hyU)
              let Q₁ : G.Walk v y := SimpleGraph.Walk.cons hvx P₁
              let Q₂ : G.Walk v y := SimpleGraph.Walk.cons hvx P₂
              have hQ₁_U : ∀ w ∈ Q₁.support, w ∈ U := by
                intro w hw
                simp only [Q₁, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · exact hvU
                · exact hP₁_U w hw'
              have hQ₂_U : ∀ w ∈ Q₂.support, w ∈ U := by
                intro w hw
                simp only [Q₂, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · exact hvU
                · exact hP₂_U w hw'
              have hQ_ne : (Q₁.support.map wv).sum + (Q₁.edges.map we).sum ≠
                  (Q₂.support.map wv).sum + (Q₂.edges.map we).sum := by
                intro heqQ
                apply hne_w
                simp only [Q₁, Q₂, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons,
                  List.map_cons, List.sum_cons] at heqQ
                have hsub :
                    ((wv v + (P₁.support.map wv).sum) + (we s(v, x) + (P₁.edges.map we).sum)) -
                    ((wv v + (P₂.support.map wv).sum) + (we s(v, x) + (P₂.edges.map we).sum)) = 0 :=
                  sub_eq_zero.mpr heqQ
                have hsub2 : ((P₁.support.map wv).sum + (P₁.edges.map we).sum) -
                    ((P₂.support.map wv).sum + (P₂.edges.map we).sum) = 0 := by
                  calc
                    ((P₁.support.map wv).sum + (P₁.edges.map we).sum) -
                        ((P₂.support.map wv).sum + (P₂.edges.map we).sum)
                      = ((wv v + (P₁.support.map wv).sum) + (we s(v, x) + (P₁.edges.map we).sum)) -
                        ((wv v + (P₂.support.map wv).sum) + (we s(v, x) + (P₂.edges.map we).sum)) := by abel
                    _ = 0 := hsub
                exact sub_eq_zero.mp hsub2
              exact Or.inr (Or.inr (Or.inr ⟨v, hvU, y, hyU, hyv_ne.symm, hmv1, hmy',
                Q₁, Q₂, hP₁_path.cons hv_not_P₁, hP₂_path.cons hv_not_P₂, hQ₁_U, hQ₂_U, hQ_ne⟩))
          · simp only [m', if_neg hvx] at hmx'
            by_cases hvy : G.Adj v y
            · have hmv1 : 1 ≤ m v := le_trans hmx' (hv_max x hxU)
              let Q₁ : G.Walk x v := P₁.concat hvy.symm
              let Q₂ : G.Walk x v := P₂.concat hvy.symm
              have hQ₁_U : ∀ w ∈ Q₁.support, w ∈ U := by
                intro w hw
                simp only [Q₁, SimpleGraph.Walk.support_concat, List.concat_eq_append,
                  List.mem_append, List.mem_singleton] at hw
                rcases hw with hw' | rfl
                · exact hP₁_U w hw'
                · exact hvU
              have hQ₂_U : ∀ w ∈ Q₂.support, w ∈ U := by
                intro w hw
                simp only [Q₂, SimpleGraph.Walk.support_concat, List.concat_eq_append,
                  List.mem_append, List.mem_singleton] at hw
                rcases hw with hw' | rfl
                · exact hP₂_U w hw'
                · exact hvU
              have hQ_ne : (Q₁.support.map wv).sum + (Q₁.edges.map we).sum ≠
                  (Q₂.support.map wv).sum + (Q₂.edges.map we).sum := by
                intro heqQ
                apply hne_w
                simp only [Q₁, Q₂, SimpleGraph.Walk.support_concat, SimpleGraph.Walk.edges_concat,
                  List.concat_eq_append, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons, List.map_nil, List.sum_nil, add_zero] at heqQ
                have hsub :
                    (((P₁.support.map wv).sum + wv v) + ((P₁.edges.map we).sum + we s(y, v))) -
                    (((P₂.support.map wv).sum + wv v) + ((P₂.edges.map we).sum + we s(y, v))) = 0 :=
                  sub_eq_zero.mpr heqQ
                have hsub2 : ((P₁.support.map wv).sum + (P₁.edges.map we).sum) -
                    ((P₂.support.map wv).sum + (P₂.edges.map we).sum) = 0 := by
                  calc
                    ((P₁.support.map wv).sum + (P₁.edges.map we).sum) -
                        ((P₂.support.map wv).sum + (P₂.edges.map we).sum)
                      = (((P₁.support.map wv).sum + wv v) + ((P₁.edges.map we).sum + we s(y, v))) -
                        (((P₂.support.map wv).sum + wv v) + ((P₂.edges.map we).sum + we s(y, v))) := by abel
                    _ = 0 := hsub
                exact sub_eq_zero.mp hsub2
              exact Or.inr (Or.inr (Or.inr ⟨x, hxU, v, hvU, hxv, hmx', hmv1,
                Q₁, Q₂, hP₁_path.concat hv_not_P₁ hvy.symm, hP₂_path.concat hv_not_P₂ hvy.symm,
                hQ₁_U, hQ₂_U, hQ_ne⟩))
            · simp only [m', if_neg hvy] at hmy'
              exact Or.inr (Or.inr (Or.inr ⟨x, hxU, y, hyU, hxy, hmx', hmy',
                P₁, P₂, hP₁_path, hP₂_path, hP₁_U, hP₂_U, hne_w⟩))

lemma case_card_two_fin {A : Type} [AddCommGroup A] [Fintype A]
    (hcardA : Fintype.card A = 2) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A)
    (hconn : G.Connected) (hmin : 3 ≤ G.minDegree) :
    ∃ (u : Fin n) (c : G.Walk u u),
      c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0 := by
  haveI : Nonempty (Fin n) := hconn.nonempty
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  have hdeg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      3 ≤ (Finset.univ.filter (fun w => G.Adj u w)).card + 0 := by
    intro u _
    have hfilt : Finset.univ.filter (fun w => G.Adj u w) = G.neighborFinset u := by
      rw [SimpleGraph.neighborFinset_eq_filter]
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, add_zero]
    exact le_trans hmin (G.minDegree_le_degree u)
  rcases deficit_induction_z2 hcardA G wv we n Finset.univ (fun _ => 0)
      (by simp) hne hdeg with hCyc | ⟨_, _, hm3⟩ | ⟨_, _, _, _, _, hm2, _⟩ | ⟨_, _, _, _, _, hm1, _⟩
  · exact hCyc
  · omega
  · omega
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_01198.main := by
  intro h1 h2 A _ _ V _ _ G _ wv we hcardA hmin
  have hpos : 1 ≤ G.minDegree := by omega
  obtain ⟨n, G₂, dec₂, wv₂, we₂, hconn₂, hmin_le, hlift⟩ :=
    exists_connected_fin_reduction G wv we hpos
  letI : DecidableRel G₂.Adj := dec₂
  apply hlift
  by_cases hcard2 : Fintype.card A = 2
  · exact case_card_two_fin hcard2 G₂ wv₂ we₂ hconn₂ (by omega)
  · have hcard3 : 3 ≤ Fintype.card A := by omega
    by_cases hhigh : 2 * Fintype.card A ≤ G₂.minDegree + 1
    · exact h1 A n G₂ wv₂ we₂ hconn₂ hcard3 hhigh
    · exact h2 A n G₂ wv₂ we₂ hconn₂ hcard3 (by omega) (by omega)

end OMA.R_arxiv_2407_01198_R1
