import OMAReductions.R_Erdos82_erdos_82_R2

-- Reduction Erdos82.erdos_82.R2.H2.R1 of step Erdos82.erdos_82.R2.H2
-- Credit: @danwahl

/-!
# Complement Symmetry, Ramsey-Tight, and Seinsche-Cograph Reduction for Erdős Problem 82 (`R2.H2`)

Reduces `Erdos82.erdos_82.R2.H2` (general `n`) by eliminating four structural regimes directly:
1. **Finset-to-`Erdos82.F` bridge** (`le_F_of_forall_finset_reg`): converts any uniform `Finset`
   regular induced subgraph bound on all `G : SimpleGraph (Fin n)` into a lower bound on
   `Erdos82.F n` via `(⊤ : Subgraph G).induce` and `le_csSup`.
2. **Complement symmetry** (`regular_of_compl`, `edge_card_add_compl`): reduces to the sparse
   half `4 * G.edgeFinset.card ≤ n * (n - 1)`.
3. **Large independent sets, cliques, regular graphs, and `M = 0`** (`regular_of_indep`,
   `regular_of_clique`): forces `1 ≤ M`, `G.indepNum < M * (Nat.log 2 n + 1)`,
   `G.cliqueNum < M * (Nat.log 2 n + 1)`, and `G` non-regular.
4. **All cographs (`P_4`-free graphs)** (`p4_free_indep_mul_clique`, Seinsche 1974): since
   `(M * (Nat.log 2 n + 1)) ^ 2 ≤ n` for all sufficiently large `n`, every remaining graph
   contains an induced `P_4`.

Splits the remaining sparse, non-regular, Ramsey-tight, non-cograph graphs (`1 ≤ M`) into:
- `H1`: disconnected graphs (`¬ G.Connected`);
- `H2`: connected graphs (`G.Connected`).
-/

namespace OMA.R_Erdos82_erdos_82_R2_H2_R1

open SimpleGraph Finset Filter Erdos82
open scoped Classical

private lemma regular_of_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (d : ℕ) (hreg : ∀ u ∈ S, (S.filter fun v => Gᶜ.Adj u v).card = d) :
    ∃ d' : ℕ, ∀ u ∈ S, (S.filter fun v => G.Adj u v).card = d' := by
  refine ⟨S.card - 1 - d, fun u hu => ?_⟩
  have hdisj : Disjoint (S.filter fun v => G.Adj u v) (S.filter fun v => Gᶜ.Adj u v) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hunion : (S.filter fun v => G.Adj u v) ∪ (S.filter fun v => Gᶜ.Adj u v) = S.erase u := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro (⟨hvS, hadj⟩ | ⟨hvS, hne, _⟩)
      · exact ⟨(G.ne_of_adj hadj).symm, hvS⟩
      · exact ⟨hne.symm, hvS⟩
    · rintro ⟨hvu, hvS⟩
      by_cases h : G.Adj u v
      · exact Or.inl ⟨hvS, h⟩
      · exact Or.inr ⟨hvS, hvu.symm, h⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hu, hreg u hu] at hcard
  omega

private lemma edge_card_add_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) = Fintype.card V * (Fintype.card V - 1) := by
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at h1 h2
      exact h2.2 h1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
      have : G.Adj u v → u ≠ v := G.ne_of_adj
      tauto
  have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = (⊤ : SimpleGraph V).edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hsum]
  have htop : (⊤ : SimpleGraph V).edgeFinset.card = (Fintype.card V).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
  rw [htop, Nat.choose_two_right]
  have hev : Even (Fintype.card V * (Fintype.card V - 1)) := Nat.even_mul_pred_self (Fintype.card V)
  obtain ⟨r, hr⟩ := hev
  omega

private lemma regular_of_indep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {t : ℕ} (ht : t ≤ G.indepNum) :
    ∃ S : Finset V, t ≤ S.card ∧ ∃ d : ℕ, ∀ u ∈ S, (S.filter fun v => G.Adj u v).card = d := by
  obtain ⟨S, hS_ind, hS_card⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨S, by omega, 0, fun u hu => ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv hadj
  exact hS_ind hu hv (G.ne_of_adj hadj) hadj

private lemma regular_of_clique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {t : ℕ} (ht : t ≤ G.cliqueNum) :
    ∃ S : Finset V, t ≤ S.card ∧ ∃ d : ℕ, ∀ u ∈ S, (S.filter fun v => G.Adj u v).card = d := by
  obtain ⟨S, hS_clq, hS_card⟩ := G.exists_isNClique_cliqueNum
  refine ⟨S, by omega, S.card - 1, fun u hu => ?_⟩
  have hfilt : S.filter (fun v => G.Adj u v) = S.erase u := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hvS, hadj⟩; exact ⟨(G.ne_of_adj hadj).symm, hvS⟩
    · rintro ⟨hvu, hvS⟩; exact ⟨hvS, hS_clq hu hvS hvu.symm⟩
  rw [hfilt, Finset.card_erase_of_mem hu]

private lemma p4_free_compl {V : Type*} (G : SimpleGraph V)
    (hP4 : ¬ ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) :
    ¬ ∃ a b c d : V, Gᶜ.Adj a b ∧ Gᶜ.Adj b c ∧ Gᶜ.Adj c d ∧
      ¬ Gᶜ.Adj a c ∧ ¬ Gᶜ.Adj a d ∧ ¬ Gᶜ.Adj b d := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hne_ac : a ≠ c := fun h => hnad (h ▸ hcd)
  have hne_bd : b ≠ d := fun h => hnad (h ▸ hab)
  have hne_ad : a ≠ d := fun h => hnac (h ▸ hcd.symm)
  have hac : G.Adj a c := by by_contra h; exact hnac ⟨hne_ac, h⟩
  have had : G.Adj a d := by by_contra h; exact hnad ⟨hne_ad, h⟩
  have hbd : G.Adj b d := by by_contra h; exact hnbd ⟨hne_bd, h⟩
  exact hP4 ⟨b, d, a, c, hbd, had.symm, hac, fun h => hab.2 h.symm, hbc.2, fun h => hcd.2 h.symm⟩

private lemma seinsche_step {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V)
    (hP4 : ¬ ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d)
    (v : V) (hG' : ¬ (G.induce ({w : V | w ≠ v})).Connected)
    (hGc : G.Connected) (hGcc : Gᶜ.Connected) : False := by
  let S : Set V := {w : V | w ≠ v}
  let G' : SimpleGraph ↥S := G.induce S
  have hex_nonadj : ∃ w : ↥S, ¬ G.Adj v w.1 := by
    by_contra hall; push Not at hall
    have hne : Nonempty ↥S := by
      have hpos : 0 < (Finset.univ.erase v : Finset V).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩⟩
    obtain ⟨w⟩ := hne
    obtain ⟨p⟩ := hGcc v w.1
    generalize hwe : w.1 = w' at p
    cases p with
    | nil => exact w.2 hwe
    | @cons _ u _ hvu _ =>
      have huS : u ∈ S := fun h => Gᶜ.loopless.irrefl v (h ▸ hvu)
      exact hvu.2 (hall ⟨u, huS⟩)
  obtain ⟨w0, hw0_nadj⟩ := hex_nonadj
  have hex_adj_in_C0 : ∃ u : ↥S, G'.Reachable w0 u ∧ G.Adj v u.1 := by
    obtain ⟨p⟩ := hGc w0.1 v
    have hex_k : ∃ k : ℕ, k ≤ p.length ∧ p.getVert k = v := ⟨p.length, le_rfl, Walk.getVert_length p⟩
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_pos : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have h1 := hk_spec.2; change p.getVert k = v at h1
      rw [hk0, Walk.getVert_zero] at h1; exact w0.2 h1
    let u_val : V := p.getVert (k - 1)
    have hu_ne : u_val ≠ v := fun h => Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, h⟩
    have hu_adj : G.Adj v u_val := by
      have h1 := p.adj_getVert_succ (show k - 1 < p.length by omega)
      have h2 := hk_spec.2; change p.getVert k = v at h2
      rw [show k - 1 + 1 = k by omega, h2] at h1; exact h1.symm
    refine ⟨⟨u_val, hu_ne⟩, ?_, hu_adj⟩
    have hreach_j : ∀ j : ℕ, (hj : j ≤ k - 1) →
        ∃ hjS : p.getVert j ∈ S, G'.Reachable w0 ⟨p.getVert j, hjS⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨by rw [Walk.getVert_zero]; exact w0.2, ?_⟩
        have heq : (⟨p.getVert 0, by rw [Walk.getVert_zero]; exact w0.2⟩ : ↥S) = w0 := Subtype.ext (Walk.getVert_zero p)
        rw [heq]
      | succ j ihj =>
        intro hj
        obtain ⟨hjS, hreach⟩ := ihj (by omega)
        have hsucc_ne : p.getVert (j + 1) ≠ v := fun h => Nat.find_min hex_k (by omega : j + 1 < k) ⟨by omega, h⟩
        refine ⟨hsucc_ne, hreach.trans (SimpleGraph.Adj.reachable (p.adj_getVert_succ (by omega)))⟩
    exact (hreach_j (k - 1) le_rfl).2
  obtain ⟨u0, hu0_reach, hu0_adj⟩ := hex_adj_in_C0
  obtain ⟨q⟩ := hu0_reach.symm
  have hex_xy : ∃ x y : ↥S, G'.Reachable w0 x ∧ G'.Reachable w0 y ∧ G'.Adj x y ∧ G.Adj v x.1 ∧ ¬ G.Adj v y.1 := by
    have hex_j : ∃ j : ℕ, j ≤ q.length ∧ ¬ G.Adj v (q.getVert j).1 :=
      ⟨q.length, le_rfl, by rw [Walk.getVert_length]; exact hw0_nadj⟩
    let j := Nat.find hex_j
    have hj_spec := Nat.find_spec hex_j
    have hj_pos : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      have h1 := hj_spec.2; change ¬ G.Adj v (q.getVert j).1 at h1
      rw [hj0, Walk.getVert_zero] at h1; exact h1 hu0_adj
    let x := q.getVert (j - 1)
    let y := q.getVert j
    have hx_adj : G.Adj v x.1 := by by_contra hna; exact Nat.find_min hex_j (by omega : j - 1 < j) ⟨by omega, hna⟩
    have hxy_adj : G'.Adj x y := by
      have h1 := q.adj_getVert_succ (show j - 1 < q.length by omega)
      rw [show j - 1 + 1 = j by omega] at h1; exact h1
    have hx_reach : G'.Reachable w0 x := hu0_reach.trans (Walk.reachable (q.takeUntil x (Walk.getVert_mem_support q (j - 1))))
    exact ⟨x, y, hx_reach, hx_reach.trans hxy_adj.reachable, hxy_adj, hx_adj, hj_spec.2⟩
  obtain ⟨x, y, hx_r, hy_r, hxy_adj, hvx, hvy⟩ := hex_xy
  have hex_w1 : ∃ w1 : ↥S, ¬ G'.Reachable w0 w1 := by
    by_contra hall; push Not at hall; apply hG'
    have : Nonempty ↥S := ⟨w0⟩
    exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
  obtain ⟨w1, hw1_nr⟩ := hex_w1
  have hex_z : ∃ z : ↥S, G'.Reachable w1 z ∧ G.Adj v z.1 := by
    obtain ⟨p⟩ := hGc w1.1 v
    have hex_k : ∃ k : ℕ, k ≤ p.length ∧ p.getVert k = v := ⟨p.length, le_rfl, Walk.getVert_length p⟩
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_pos : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have h1 := hk_spec.2; change p.getVert k = v at h1
      rw [hk0, Walk.getVert_zero] at h1; exact w1.2 h1
    let z_val : V := p.getVert (k - 1)
    have hz_ne : z_val ≠ v := fun h => Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, h⟩
    have hz_adj : G.Adj v z_val := by
      have h1 := p.adj_getVert_succ (show k - 1 < p.length by omega)
      have h2 := hk_spec.2; change p.getVert k = v at h2
      rw [show k - 1 + 1 = k by omega, h2] at h1; exact h1.symm
    refine ⟨⟨z_val, hz_ne⟩, ?_, hz_adj⟩
    have hreach_j : ∀ j : ℕ, (hj : j ≤ k - 1) →
        ∃ hjS : p.getVert j ∈ S, G'.Reachable w1 ⟨p.getVert j, hjS⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨by rw [Walk.getVert_zero]; exact w1.2, ?_⟩
        have heq : (⟨p.getVert 0, by rw [Walk.getVert_zero]; exact w1.2⟩ : ↥S) = w1 := Subtype.ext (Walk.getVert_zero p)
        rw [heq]
      | succ j ihj =>
        intro hj
        obtain ⟨hjS, hreach⟩ := ihj (by omega)
        have hsucc_ne : p.getVert (j + 1) ≠ v := fun h => Nat.find_min hex_k (by omega : j + 1 < k) ⟨by omega, h⟩
        refine ⟨hsucc_ne, hreach.trans (SimpleGraph.Adj.reachable (p.adj_getVert_succ (by omega)))⟩
    exact (hreach_j (k - 1) le_rfl).2
  obtain ⟨z, hz_r, hvz⟩ := hex_z
  have hnzx : ¬ G.Adj z.1 x.1 := fun hadj =>
    hw1_nr (hx_r.trans ((SimpleGraph.Adj.reachable (show G'.Adj z x from hadj)).symm.trans hz_r.symm))
  have hnzy : ¬ G.Adj z.1 y.1 := fun hadj =>
    hw1_nr (hy_r.trans ((SimpleGraph.Adj.reachable (show G'.Adj z y from hadj)).symm.trans hz_r.symm))
  exact hP4 ⟨z.1, v, x.1, y.1, hvz.symm, hvx, hxy_adj, hnzx, hnzy, hvy⟩

private lemma seinsche_disconnected_or_compl :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = k → 2 ≤ k →
      (¬ ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro V _ _ G hcard hk2 hP4
    by_cases hk2_eq : k = 2
    · obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (by rw [Finset.card_univ, hcard, hk2_eq] : (Finset.univ : Finset V).card = 2)
      by_cases hadj : G.Adj u v
      · right; intro hcc; obtain ⟨p⟩ := hcc u v
        cases p with
        | nil => exact huv rfl
        | @cons _ w _ huw _ =>
          have hw : w = u ∨ w = v := by have : w ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ w; simpa using this
          rcases hw with hwu | hwv
          · rw [hwu] at huw; exact Gᶜ.loopless.irrefl u huw
          · rw [hwv] at huw; exact huw.2 hadj
      · left; intro hc; obtain ⟨p⟩ := hc u v
        cases p with
        | nil => exact huv rfl
        | @cons _ w _ huw _ =>
          have hw : w = u ∨ w = v := by have : w ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ w; simpa using this
          rcases hw with hwu | hwv
          · rw [hwu] at huw; exact G.loopless.irrefl u huw
          · rw [hwv] at huw; exact hadj huw
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      let S : Set V := {w : V | w ≠ v}
      have hS_card : Fintype.card ↥S = k - 1 := by
        have heq : (Finset.univ.erase v : Finset V).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        rw [← heq, ← Fintype.card_coe (Finset.univ.erase v)]
        exact Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩,
          fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
      have hP4' : ¬ ∃ a b c d : ↥S, (G.induce S).Adj a b ∧ (G.induce S).Adj b c ∧ (G.induce S).Adj c d ∧
          ¬ (G.induce S).Adj a c ∧ ¬ (G.induce S).Adj a d ∧ ¬ (G.induce S).Adj b d := by
        rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩; exact hP4 ⟨a.1, b.1, c.1, d.1, h1, h2, h3, h4, h5, h6⟩
      have hrec := ihk (k - 1) (by omega) (G.induce S) hS_card (by omega) hP4'
      by_contra hboth; push Not at hboth; obtain ⟨hGc, hGcc⟩ := hboth
      rcases hrec with hG' | hG'c
      · exact seinsche_step G (by omega) hP4 v hG' hGc hGcc
      · have hG'c_eq : ¬ (Gᶜ.induce S).Connected := by
          intro hconn; apply hG'c
          have : Nonempty ↥S := hconn.nonempty
          refine ⟨fun a b => ?_⟩
          obtain ⟨p⟩ := hconn a b
          let hom : (Gᶜ.induce S) →g (G.induce S)ᶜ :=
            ⟨id, fun {x y} h => ⟨fun heq => h.1 (congrArg Subtype.val heq), h.2⟩⟩
          exact Walk.reachable (p.map hom)
        have hGcc_c : (Gᶜ)ᶜ.Connected := by rwa [compl_compl]
        exact seinsche_step Gᶜ (by omega) (p4_free_compl G hP4) v hG'c_eq hGcc hGcc_c

private lemma p4_free_indep_mul_clique :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = k →
      (¬ ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      k ≤ G.indepNum * G.cliqueNum := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro V _ _ G hcard hP4
    by_cases hk0 : k = 0
    · omega
    · by_cases hk1 : k = 1
      · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
        have h1 : 1 ≤ G.indepNum := by
          have hi : G.IsIndepSet ({v} : Finset V) := by simp [SimpleGraph.isIndepSet_iff]
          have := hi.card_le_indepNum; simp at this; omega
        have h2 : 1 ≤ G.cliqueNum := by
          have hc : G.IsClique ({v} : Finset V) := by simp [SimpleGraph.isClique_iff]
          have := hc.card_le_cliqueNum; simp at this; omega
        nlinarith
      · have hdisconn : ∀ (G0 : SimpleGraph V),
            (¬ ∃ a b c d : V, G0.Adj a b ∧ G0.Adj b c ∧ G0.Adj c d ∧
              ¬ G0.Adj a c ∧ ¬ G0.Adj a d ∧ ¬ G0.Adj b d) →
            ¬ G0.Connected → k ≤ G0.indepNum * G0.cliqueNum := by
          intro G0 hP40 hnc
          obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
          let V₁ : Finset V := Finset.univ.filter fun w => G0.Reachable v₀ w
          let V₂ : Finset V := V₁ᶜ
          have hV1_pos : 1 ≤ V₁.card := Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
          have hV2_pos : 1 ≤ V₂.card := by
            by_contra h0
            have hV2_emp : V₂ = ∅ := Finset.card_eq_zero.mp (by omega)
            have hV1_univ : V₁ = Finset.univ := by
              ext w; simp only [Finset.mem_univ, iff_true]
              by_contra hnot; exact Finset.notMem_empty w (hV2_emp ▸ Finset.mem_compl.mpr hnot)
            apply hnc; have : Nonempty V := ⟨v₀⟩
            exact ⟨fun a b => ((Finset.mem_filter.mp (hV1_univ ▸ Finset.mem_univ a)).2).symm.trans
              ((Finset.mem_filter.mp (hV1_univ ▸ Finset.mem_univ b)).2)⟩
          have hsum : V₁.card + V₂.card = k := by
            dsimp only [V₂]; rw [Finset.card_compl, hcard]; have := Finset.card_le_univ V₁; omega
          have hno_edge : ∀ u ∈ V₁, ∀ w ∈ V₂, ¬ G0.Adj u w := fun u hu w hw hadj =>
            (Finset.mem_compl.mp hw) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans hadj.reachable⟩)
          have hP4_1 : ¬ ∃ a b c d : ↥V₁, (G0.induce (V₁ : Set V)).Adj a b ∧ (G0.induce (V₁ : Set V)).Adj b c ∧
              (G0.induce (V₁ : Set V)).Adj c d ∧ ¬ (G0.induce (V₁ : Set V)).Adj a c ∧
              ¬ (G0.induce (V₁ : Set V)).Adj a d ∧ ¬ (G0.induce (V₁ : Set V)).Adj b d := by
            rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩; exact hP40 ⟨a.1, b.1, c.1, d.1, h1, h2, h3, h4, h5, h6⟩
          have hP4_2 : ¬ ∃ a b c d : ↥V₂, (G0.induce (V₂ : Set V)).Adj a b ∧ (G0.induce (V₂ : Set V)).Adj b c ∧
              (G0.induce (V₂ : Set V)).Adj c d ∧ ¬ (G0.induce (V₂ : Set V)).Adj a c ∧
              ¬ (G0.induce (V₂ : Set V)).Adj a d ∧ ¬ (G0.induce (V₂ : Set V)).Adj b d := by
            rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩; exact hP40 ⟨a.1, b.1, c.1, d.1, h1, h2, h3, h4, h5, h6⟩
          have hrec1 := ihk V₁.card (by omega) (G0.induce (V₁ : Set V)) (Fintype.card_coe V₁) hP4_1
          have hrec2 := ihk V₂.card (by omega) (G0.induce (V₂ : Set V)) (Fintype.card_coe V₂) hP4_2
          have hind_add : (G0.induce (V₁ : Set V)).indepNum + (G0.induce (V₂ : Set V)).indepNum ≤ G0.indepNum := by
            obtain ⟨S1, hS1_ind, hS1_card⟩ := (G0.induce (V₁ : Set V)).exists_isNIndepSet_indepNum
            obtain ⟨S2, hS2_ind, hS2_card⟩ := (G0.induce (V₂ : Set V)).exists_isNIndepSet_indepNum
            let U1 : Finset V := S1.image Subtype.val
            let U2 : Finset V := S2.image Subtype.val
            have hdisj : Disjoint U1 U2 := by
              rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_image] at hx1 hx2
              obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, hb⟩ := hx2
              exact (Finset.mem_compl.mp b.2) (hb ▸ a.2)
            have hU_ind : G0.IsIndepSet ((U1 ∪ U2 : Finset V) : Set V) := by
              intro x hx y hy hxy hadj
              simp only [Finset.mem_coe, Finset.mem_union, U1, U2, Finset.mem_image] at hx hy
              rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
              · exact hS1_ind ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
              · exact hno_edge a.1 a.2 b.1 b.2 hadj
              · exact hno_edge b.1 b.2 a.1 a.2 hadj.symm
              · exact hS2_ind ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
            have hle := hU_ind.card_le_indepNum
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S1 Subtype.val_injective,
              Finset.card_image_of_injective S2 Subtype.val_injective] at hle; omega
          have hclq1 : (G0.induce (V₁ : Set V)).cliqueNum ≤ G0.cliqueNum := by
            obtain ⟨C, hC_clq, hC_card⟩ := (G0.induce (V₁ : Set V)).exists_isNClique_cliqueNum
            have hC' : G0.IsClique ((C.image Subtype.val : Finset V) : Set V) := by
              intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_image] at hx hy
              obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
              exact hC_clq ha hb (fun h => hxy (congrArg Subtype.val h))
            have hle := hC'.card_le_cliqueNum; rw [Finset.card_image_of_injective C Subtype.val_injective] at hle; omega
          have hclq2 : (G0.induce (V₂ : Set V)).cliqueNum ≤ G0.cliqueNum := by
            obtain ⟨C, hC_clq, hC_card⟩ := (G0.induce (V₂ : Set V)).exists_isNClique_cliqueNum
            have hC' : G0.IsClique ((C.image Subtype.val : Finset V) : Set V) := by
              intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_image] at hx hy
              obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
              exact hC_clq ha hb (fun h => hxy (congrArg Subtype.val h))
            have hle := hC'.card_le_cliqueNum; rw [Finset.card_image_of_injective C Subtype.val_injective] at hle; omega
          nlinarith
        rcases seinsche_disconnected_or_compl k G hcard (by omega) hP4 with hnc | hncc
        · exact hdisconn G hP4 hnc
        · have hres := hdisconn Gᶜ (p4_free_compl G hP4) hncc
          rw [G.indepNum_compl, G.cliqueNum_compl, mul_comm] at hres; exact hres

private lemma pow_two_ge_sq_mul (M : ℕ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (M * k) ^ 2 ≤ 2 ^ k := by
  -- Use 2^k ≥ k^3 / 6 for k ≥ 6 (or induction: for k ≥ 2*M + 10, (M*k)^2 ≤ 2^k)
  have hbase : ∀ n : ℕ, 10 ≤ n → n ^ 3 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ihm =>
      have hm2 : 100 ≤ m ^ 2 := by nlinarith
      have h1 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by nlinarith
      rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
      omega
  refine ⟨max 10 (M ^ 2), fun k hk => ?_⟩
  have hk10 : 10 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : M ^ 2 ≤ k := le_trans (le_max_right _ _) hk
  have h1 : (M * k) ^ 2 = M ^ 2 * k ^ 2 := Nat.mul_pow M k 2
  have h2 : M ^ 2 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hkM
  have h3 : k * k ^ 2 = k ^ 3 := by ring
  have h4 := hbase k hk10
  omega

private lemma le_F_of_forall_finset_reg (n t : ℕ)
    (h : ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n),
      t ≤ S.card ∧ ∃ d : ℕ, ∀ u ∈ S, (S.filter fun v => G.Adj u v).card = d) :
    t ≤ Erdos82.F n := by
  unfold Erdos82.F
  refine le_csSup ?_ ?_
  · refine ⟨n, fun k hk => ?_⟩
    obtain ⟨S, _, hle⟩ := hk (⊥ : SimpleGraph (Fin n))
    have h1 : S.verts.ncard ≤ n := by
      have hsub : S.verts ⊆ Set.univ := Set.subset_univ _
      have := Set.ncard_le_ncard hsub Set.finite_univ
      rwa [Set.ncard_univ, Nat.card_fin] at this
    omega
  · intro G
    obtain ⟨S, hScard, d, hd⟩ := h G
    let subG : Subgraph G := (⊤ : Subgraph G).induce (S : Set (Fin n))
    refine ⟨subG, ⟨?_, d, ?_⟩, ?_⟩
    · intro v hv w hw hvw
      exact ⟨hv, hw, hvw⟩
    · intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hbij : (subG.coe.neighborFinset u).card = (S.filter fun v => G.Adj u.1 v).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          have hadj : subG.coe.Adj u w := (SimpleGraph.mem_neighborFinset subG.coe u w).mp hw
          exact Finset.mem_filter.mpr ⟨w.2, hadj.2.2⟩
        · intro w₁ _ w₂ _ heq
          exact Subtype.ext heq
        · intro v hv
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          have huv : G.Adj u.1 v := (Finset.mem_filter.mp hv).2
          refine ⟨⟨v, hvS⟩, ?_, rfl⟩
          exact (SimpleGraph.mem_neighborFinset subG.coe u ⟨v, hvS⟩).mpr ⟨u.2, hvS, huv⟩
      convert hbij.trans (hd u.1 u.2)
    · change t ≤ (S : Set (Fin n)).ncard
      rw [Set.ncard_coe_finset]
      exact hScard

private lemma nat_ge_sq_mul_log (M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (M * (Nat.log 2 n + 1)) ^ 2 ≤ n := by
  obtain ⟨K, hK⟩ := pow_two_ge_sq_mul (2 * M)
  refine ⟨2 ^ max K 2, fun n hn => ?_⟩
  have hK2 : 2 ≤ max K 2 := le_max_right K 2
  have hn_pos : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn
  let l : ℕ := Nat.log 2 n
  have hl_ge : max K 2 ≤ l := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hn
  have h2l_le : 2 ^ l ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hl_K : K ≤ l := le_trans (le_max_left K 2) hl_ge
  have hsq := hK l hl_K
  have h1 : M * (l + 1) ≤ 2 * M * l := by nlinarith
  have h2 : (M * (l + 1)) ^ 2 ≤ (2 * M * l) ^ 2 := Nat.pow_le_pow_left h1 2
  dsimp only [l] at h2 h2l_le hsq
  omega

def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      G.indepNum < M * (Nat.log 2 n + 1) → G.cliqueNum < M * (Nat.log 2 n + 1) →
      4 * G.edgeFinset.card ≤ n * (n - 1) →
      (¬ ∃ d : ℕ, ∀ u : Fin n, (Finset.univ.filter fun v => G.Adj u v).card = d) →
      (∃ a b c d : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      ¬ G.Connected →
      ∃ S : Finset (Fin n),
        M * (Nat.log 2 n + 1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      G.indepNum < M * (Nat.log 2 n + 1) → G.cliqueNum < M * (Nat.log 2 n + 1) →
      4 * G.edgeFinset.card ≤ n * (n - 1) →
      (¬ ∃ d : ℕ, ∀ u : Fin n, (Finset.univ.filter fun v => G.Adj u v).card = d) →
      (∃ a b c d : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      G.Connected →
      ∃ S : Finset (Fin n),
        M * (Nat.log 2 n + 1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

theorem main : H1 → H2 → OMA.R_Erdos82_erdos_82_R2.H2 := by
  intro h1 h2 M
  by_cases hM0 : M = 0
  · refine ⟨0, fun n _ => ?_⟩
    simp [hM0]
  · have hM1 : 1 ≤ M := by omega
    obtain ⟨N1, hN1⟩ := h1 M hM1
    obtain ⟨N2, hN2⟩ := h2 M hM1
    obtain ⟨N3, hN3⟩ := nat_ge_sq_mul_log M
    refine ⟨max (max N1 N2) (max N3 1), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hsq : (M * (Nat.log 2 n + 1)) ^ 2 ≤ n := hN3 n hn3
    have hlin : M * (Nat.log 2 n + 1) ≤ n := by nlinarith
    refine le_F_of_forall_finset_reg n (M * (Nat.log 2 n + 1)) fun G => ?_
    have hsparse : ∀ G0 : SimpleGraph (Fin n),
        4 * G0.edgeFinset.card ≤ n * (n - 1) →
        ∃ S : Finset (Fin n),
          M * (Nat.log 2 n + 1) ≤ S.card ∧ ∃ d : ℕ, ∀ u ∈ S, (S.filter fun v => G0.Adj u v).card = d := by
      intro G0 hsp
      by_cases hind : M * (Nat.log 2 n + 1) ≤ G0.indepNum
      · exact regular_of_indep G0 hind
      · by_cases hclq : M * (Nat.log 2 n + 1) ≤ G0.cliqueNum
        · exact regular_of_clique G0 hclq
        · by_cases hreg : ∃ d : ℕ, ∀ u : Fin n, (Finset.univ.filter fun v => G0.Adj u v).card = d
          · obtain ⟨d, hd⟩ := hreg
            exact ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; exact hlin, d, fun u _ => hd u⟩
          · have hP4 : ∃ a b c d : Fin n, G0.Adj a b ∧ G0.Adj b c ∧ G0.Adj c d ∧
                ¬ G0.Adj a c ∧ ¬ G0.Adj a d ∧ ¬ G0.Adj b d := by
              by_contra hno
              have hmul := p4_free_indep_mul_clique n G0 (Fintype.card_fin n) hno
              nlinarith
            by_cases hconn : G0.Connected
            · exact hN2 n hn2 G0 (by omega) (by omega) hsp hreg hP4 hconn
            · exact hN1 n hn1 G0 (by omega) (by omega) hsp hreg hP4 hconn
    by_cases hsp : 4 * G.edgeFinset.card ≤ n * (n - 1)
    · exact hsparse G hsp
    · have hsum := edge_card_add_compl G
      rw [Fintype.card_fin] at hsum
      have hsp_c : 4 * Gᶜ.edgeFinset.card ≤ n * (n - 1) := by omega
      obtain ⟨S, hScard, d, hd⟩ := hsparse Gᶜ (by convert hsp_c)
      obtain ⟨d', hd'⟩ := regular_of_compl G S d (by intro u hu; convert hd u hu)
      exact ⟨S, hScard, d', hd'⟩

end OMA.R_Erdos82_erdos_82_R2_H2_R1
