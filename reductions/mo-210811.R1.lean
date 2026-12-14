import OMAStatements.S_mo_210811
import Mathlib

-- Reduction mo-210811.R1 of Small degree vertices in an epsilon-tough graph
-- Credit: @minimumnz
--
-- Mathematical overview:
-- MathOverflow 210811 (and the t <= 1/2 case of the Katona-Varga conjecture) asks
-- whether there exists eps > 0 such that every finite minimally eps-tough graph on
-- n >= 2 vertices has a vertex of degree 1.
--
-- In this reduction we prove unconditionally:
-- 1. Connectivity & K_3 threshold bound: t > 0 toughness forces connectivity
--    (connected_of_tough), and the triangle K_3 forces eps <= 1/2 for any valid
--    threshold (eps_le_one_half_of_k3).
-- 2. Monotonicity & Walk-Boundary Toughness Theorem: toughness is upward-monotone
--    in the subgraph order (tough_mono), and every connected graph H on Fin n with
--    maximum degree <= d (where eps * d <= 1) is eps-tough (tough_of_connected_max_deg),
--    proved directly via a walk-boundary surjection from N_H(S) \ S onto the
--    connected components of H - S.
-- 3. Spanning-Tree Leaf-Forcing Theorem: for any eps > 0 and d >= 1 with eps * d <= 1,
--    every minimally eps-tough graph G on n >= 2 vertices admitting a spanning tree
--    T <= G of maximum degree <= d must equal T itself and hence possess a vertex of
--    degree 1 (has_leaf_of_minTough_spanning_tree_max_deg). This resolves
--    unconditionally all graphs of maximum degree <= floor(1/eps) and all vertex
--    counts 2 <= n <= floor(1/eps) + 1.
-- 4. Clean split into H1 (the extremal spanning-tree leaf-exchange bound for
--    connected leafless graphs of cycle rank <= d) and H2 (the open high-cycle-rank
--    core where n >= floor(1/eps) + 2, cycle rank > floor(1/eps), and every spanning
--    tree has maximum degree > floor(1/eps)).

namespace OMA.R_mo_210811_R1

def H1 : Prop :=
  ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      (∀ v : Fin n, 2 ≤ G.degree v) →
      G.edgeFinset.card + 1 ≤ n + d →
      ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧
        ∀ u : Fin n, Nat.card (T.neighborSet u) ≤ d

def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ (n : ℕ), Nat.floor (1 / ε) + 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        OMA.S_mo_210811.MinTough G ε →
        n + Nat.floor (1 / ε) < G.edgeFinset.card + 1 →
        (∀ T : SimpleGraph (Fin n), T ≤ G → T.IsTree →
          ∃ u : Fin n, Nat.floor (1 / ε) < Nat.card (T.neighborSet u)) →
        ∃ v : Fin n, G.degree v = 1

-- Part 1: Monotonicity and connectivity of t-tough graphs

lemma comps_le_of_le {n : ℕ} {H G : SimpleGraph (Fin n)} (h : H ≤ G) (S : Finset (Fin n)) :
    OMA.S_mo_210811.comps G S ≤ OMA.S_mo_210811.comps H S := by
  have hind : H.induce ((S : Set (Fin n))ᶜ) ≤ G.induce ((S : Set (Fin n))ᶜ) :=
    fun _ _ hadj => h hadj
  exact SimpleGraph.ConnectedComponent.card_le_card_of_le hind

lemma tough_mono {n : ℕ} {H G : SimpleGraph (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (h : H ≤ G) (hH : OMA.S_mo_210811.Tough H t) : OMA.S_mo_210811.Tough G t := by
  intro S hS
  have hle : OMA.S_mo_210811.comps G S ≤ OMA.S_mo_210811.comps H S := comps_le_of_le h S
  have hHS : t * (OMA.S_mo_210811.comps H S : ℝ) ≤ (S.card : ℝ) := hH S (hS.trans hle)
  have hmul : t * (OMA.S_mo_210811.comps G S : ℝ) ≤ t * (OMA.S_mo_210811.comps H S : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) ht
  exact hmul.trans hHS

lemma connected_of_tough {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)} {t : ℝ}
    (ht : 0 < t) (hG : OMA.S_mo_210811.Tough G t) : G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, inferInstance⟩
  intro u v
  by_contra huv
  let U : Set (Fin n) := ((∅ : Finset (Fin n)) : Set (Fin n))ᶜ
  have huU : u ∈ U := by simp [U]
  have hvU : v ∈ U := by simp [U]
  let cu : (G.induce U).ConnectedComponent := (G.induce U).connectedComponentMk ⟨u, huU⟩
  let cv : (G.induce U).ConnectedComponent := (G.induce U).connectedComponentMk ⟨v, hvU⟩
  have hcne : cu ≠ cv := by
    intro hce
    have hr : (G.induce U).Reachable ⟨u, huU⟩ ⟨v, hvU⟩ :=
      SimpleGraph.ConnectedComponent.exact hce
    obtain ⟨p⟩ := hr
    exact huv ⟨p.map (SimpleGraph.Embedding.induce U).toHom⟩
  have htwo : 2 ≤ OMA.S_mo_210811.comps G ∅ := by
    dsimp [OMA.S_mo_210811.comps]
    rw [Nat.card_eq_fintype_card]
    have : Nontrivial (G.induce U).ConnectedComponent := ⟨⟨cu, cv, hcne⟩⟩
    exact Fintype.one_lt_card
  have hbad := hG ∅ htwo
  simp only [Finset.card_empty, Nat.cast_zero] at hbad
  have hpos : (0 : ℝ) < t * (OMA.S_mo_210811.comps G ∅ : ℝ) := by
    have hcpos : (0 : ℝ) < (OMA.S_mo_210811.comps G ∅ : ℝ) := by
      exact_mod_cast (by omega : 0 < OMA.S_mo_210811.comps G ∅)
    exact mul_pos ht hcpos
  linarith

-- Part 2: Sharp threshold necessity eps <= 1/2 via K_3

lemma eps_le_one_half_of_k3 {ε : ℝ}
    (hmain3 : ∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj],
      OMA.S_mo_210811.MinTough G ε → ∃ v : Fin 3, G.degree v = 1) :
    ε ≤ 1 / 2 := by
  by_contra hgt
  have hgt' : 1 / 2 < ε := lt_of_not_ge hgt
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hToughK3 : OMA.S_mo_210811.Tough K3 ε := by
    intro S hS
    exfalso
    have hsub : Subsingleton (K3.induce ((S : Set (Fin 3))ᶜ)).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
      by_cases hxy : x = y
      · rw [hxy]
      · apply SimpleGraph.ConnectedComponent.sound
        have hadj : (K3.induce ((S : Set (Fin 3))ᶜ)).Adj x y := by
          change (⊤ : SimpleGraph (Fin 3)).Adj x.1 y.1
          exact fun hval => hxy (Subtype.ext hval)
        exact hadj.reachable
    have hle1 : OMA.S_mo_210811.comps K3 S ≤ 1 := by
      dsimp [OMA.S_mo_210811.comps]
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  have hMinK3 : OMA.S_mo_210811.MinTough K3 ε := by
    refine ⟨hToughK3, ?_⟩
    intro e he hTe
    induction e using Sym2.ind with
    | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    have huv : u ≠ v := he
    have hexw : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
      fin_cases u <;> fin_cases v
      · exact False.elim (huv rfl)
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact False.elim (huv rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact False.elim (huv rfl)
    obtain ⟨w, hwu, hwv⟩ := hexw
    let S : Finset (Fin 3) := {w}
    let H : SimpleGraph (Fin 3) := K3.deleteEdges {s(u, v)}
    let U : Set (Fin 3) := (S : Set (Fin 3))ᶜ
    have huU : u ∈ U := by simp [U, S, Ne.symm hwu]
    have hvU : v ∈ U := by simp [U, S, Ne.symm hwv]
    have hmem_uv : ∀ z : Fin 3, z ≠ w → z = u ∨ z = v := by
      intro z hzw
      have hne_uv : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hne_wu : w.val ≠ u.val := fun h => hwu (Fin.ext h)
      have hne_wv : w.val ≠ v.val := fun h => hwv (Fin.ext h)
      have hne_zw : z.val ≠ w.val := fun h => hzw (Fin.ext h)
      have hlt_z := z.isLt
      have hlt_u := u.isLt
      have hlt_v := v.isLt
      have hlt_w := w.isLt
      have hor : z.val = u.val ∨ z.val = v.val := by omega
      exact hor.imp Fin.ext Fin.ext
    have hno_adj : ∀ a b : U, ¬ H.Adj a.1 b.1 := by
      intro a b hab
      have ha : a.1 = u ∨ a.1 = v := hmem_uv a.1 (by simpa [U, S] using a.2)
      have hb : b.1 = u ∨ b.1 = v := hmem_uv b.1 (by simpa [U, S] using b.2)
      rw [SimpleGraph.deleteEdges_adj] at hab
      rcases hab with ⟨hab_ne, hnot_mem⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hab_ne (ha.trans hb.symm)
      · rw [ha, hb] at hnot_mem
        exact hnot_mem (Set.mem_singleton _)
      · rw [ha, hb, Sym2.eq_swap] at hnot_mem
        exact hnot_mem (Set.mem_singleton _)
      · exact hab_ne (ha.trans hb.symm)
    have hc_ne : (H.induce U).connectedComponentMk ⟨u, huU⟩ ≠
        (H.induce U).connectedComponentMk ⟨v, hvU⟩ := by
      intro hce
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hce
      have hp_eq : ∀ {x y : U}, (H.induce U).Walk x y → x = y := by
        intro x y q
        induction q with
        | nil => rfl
        | @cons x z _ hadj _ _ => exact False.elim (hno_adj x z hadj)
      exact huv (congr_arg Subtype.val (hp_eq p))
    have htwo : 2 ≤ OMA.S_mo_210811.comps H S := by
      dsimp [OMA.S_mo_210811.comps]
      rw [Nat.card_eq_fintype_card]
      have : Nontrivial (H.induce U).ConnectedComponent := ⟨⟨_, _, hc_ne⟩⟩
      exact Fintype.one_lt_card
    have hineq := hTe S htwo
    have hcard : (S.card : ℝ) = 1 := by simp [S]
    have hc_real : (2 : ℝ) ≤ (OMA.S_mo_210811.comps H S : ℝ) := by exact_mod_cast htwo
    nlinarith
  obtain ⟨v, hv⟩ := hmain3 K3 hMinK3
  have hdeg2 : K3.degree v = 2 := by
    fin_cases v <;> decide
  omega

-- Part 3: Walk-boundary surjection and bounded-degree toughness theorem

lemma walk_hits_boundary {n : ℕ} {H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {u v : Fin n} (p : H.Walk u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ (w : Fin n) (hw : w ∈ ((S : Set (Fin n))ᶜ)),
      (∃ s ∈ S, H.Adj s w) ∧
      (H.induce ((S : Set (Fin n))ᶜ)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  induction p with
  | nil => exact False.elim (hu hv)
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ S
    · exact ⟨a, hu, ⟨b, hb, hadj.symm⟩, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨w, hw, hsw, hreach⟩ := ih hb hv
      have hadj_ind : (H.induce ((S : Set (Fin n))ᶜ)).Adj ⟨a, hu⟩ ⟨b, hb⟩ := hadj
      exact ⟨w, hw, hsw, hadj_ind.reachable.trans hreach⟩

lemma comps_empty_le_one_of_connected {n : ℕ} {H : SimpleGraph (Fin n)} (hconn : H.Connected) :
    OMA.S_mo_210811.comps H ∅ ≤ 1 := by
  let U : Set (Fin n) := ((∅ : Finset (Fin n)) : Set (Fin n))ᶜ
  have hwalk : ∀ {a b : Fin n} (p : H.Walk a b) (ha : a ∈ U) (hb : b ∈ U),
      (H.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | @nil x =>
      intro hx _
      exact SimpleGraph.Reachable.refl (⟨x, hx⟩ : U)
    | @cons x y z hadj q ih =>
      intro hx hz
      have hy : y ∈ U := by simp [U]
      have hadj_ind : (H.induce U).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
      exact hadj_ind.reachable.trans (ih hy hz)
  have : Subsingleton (H.induce U).ConnectedComponent := by
    refine ⟨fun c₁ c₂ => ?_⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
    obtain ⟨p⟩ := hconn x.1 y.1
    exact SimpleGraph.ConnectedComponent.sound (hwalk p x.2 y.2)
  dsimp [OMA.S_mo_210811.comps]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

lemma comps_le_mul_of_connected_max_deg {n d : ℕ} {H : SimpleGraph (Fin n)}
    (hconn : H.Connected) (hd : ∀ v : Fin n, Nat.card (H.neighborSet v) ≤ d)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    OMA.S_mo_210811.comps H S ≤ d * S.card := by
  classical
  let B : Finset (Fin n) := S.biUnion (fun s => H.neighborFinset s) \ S
  let U : Set (Fin n) := (S : Set (Fin n))ᶜ
  let f : {w : Fin n // w ∈ B} → (H.induce U).ConnectedComponent :=
    fun w => (H.induce U).connectedComponentMk ⟨w.1, (Finset.mem_sdiff.mp w.2).2⟩
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    obtain ⟨s₀, hs₀⟩ := hS
    obtain ⟨p⟩ := hconn x.1 s₀
    obtain ⟨w, hw, ⟨s, hs, hadj⟩, hreach⟩ := walk_hits_boundary p x.2 hs₀
    have hwB : w ∈ B := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨s, hs, (H.mem_neighborFinset s w).mpr hadj⟩, hw⟩
    refine ⟨⟨w, hwB⟩, ?_⟩
    exact SimpleGraph.ConnectedComponent.sound hreach.symm
  have hle_B : OMA.S_mo_210811.comps H S ≤ B.card := by
    dsimp [OMA.S_mo_210811.comps]
    have h1 := Nat.card_le_card_of_surjective f hsurj
    simpa [Nat.card_eq_fintype_card] using h1
  have hB_le : B.card ≤ d * S.card := by
    have hsub : B.card ≤ (S.biUnion (fun s => H.neighborFinset s)).card :=
      Finset.card_le_card Finset.sdiff_subset
    have hbi : (S.biUnion (fun s => H.neighborFinset s)).card ≤
        ∑ s ∈ S, (H.neighborFinset s).card := Finset.card_biUnion_le
    have hsum : ∑ s ∈ S, (H.neighborFinset s).card ≤ ∑ _s ∈ S, d := by
      refine Finset.sum_le_sum (fun s _ => ?_)
      have hnc := hd s
      rw [Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree] at hnc
      exact hnc
    have hconst : (∑ _s ∈ S, d) = d * S.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  exact hle_B.trans hB_le

lemma tough_of_connected_max_deg {n d : ℕ} {H : SimpleGraph (Fin n)} {ε : ℝ}
    (hε : 0 < ε) (hεd : ε * (d : ℝ) ≤ 1)
    (hconn : H.Connected) (hd : ∀ v : Fin n, Nat.card (H.neighborSet v) ≤ d) :
    OMA.S_mo_210811.Tough H ε := by
  intro S hS2
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hle1 := comps_empty_le_one_of_connected hconn
    omega
  have hc_le := comps_le_mul_of_connected_max_deg hconn hd hSne
  have hc_real : (OMA.S_mo_210811.comps H S : ℝ) ≤ (d : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hc_le
  calc ε * (OMA.S_mo_210811.comps H S : ℝ)
      ≤ ε * ((d : ℝ) * (S.card : ℝ)) := mul_le_mul_of_nonneg_left hc_real hε.le
    _ = (ε * (d : ℝ)) * (S.card : ℝ) := by ring
    _ ≤ 1 * (S.card : ℝ) := mul_le_mul_of_nonneg_right hεd (Nat.cast_nonneg _)
    _ = (S.card : ℝ) := one_mul _

-- Part 4: Spanning-tree leaf-forcing theorem for minimally eps-tough graphs

lemma eq_of_minTough_of_tough_le {n : ℕ} {T G : SimpleGraph (Fin n)} {ε : ℝ}
    (hε : 0 ≤ ε) (hTG : T ≤ G) (hT : OMA.S_mo_210811.Tough T ε)
    (hMin : OMA.S_mo_210811.MinTough G ε) : T = G := by
  by_contra hne
  have hex : ∃ u v : Fin n, G.Adj u v ∧ ¬ T.Adj u v := by
    by_contra hall
    apply hne
    ext u v
    exact ⟨fun h => hTG h, fun h => by
      by_contra hnot
      exact hall ⟨u, v, h, hnot⟩⟩
  obtain ⟨u, v, hadjG, hnotT⟩ := hex
  have he : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadjG
  have hle_del : T ≤ G.deleteEdges {s(u, v)} := by
    intro a b habT
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hTG habT, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnotT habT
    · exact hnotT habT.symm
  exact hMin.2 s(u, v) he (tough_mono hε hle_del hT)

lemma has_leaf_of_minTough_spanning_tree_max_deg {n d : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {ε : ℝ}
    (hε : 0 < ε) (hεd : ε * (d : ℝ) ≤ 1)
    (hMin : OMA.S_mo_210811.MinTough G ε)
    {T : SimpleGraph (Fin n)} (hTG : T ≤ G) (hTree : T.IsTree)
    (hd : ∀ u : Fin n, Nat.card (T.neighborSet u) ≤ d) :
    ∃ v : Fin n, G.degree v = 1 := by
  have hToughT : OMA.S_mo_210811.Tough T ε :=
    tough_of_connected_max_deg hε hεd hTree.connected hd
  have hEq : T = G := eq_of_minTough_of_tough_le hε.le hTG hToughT hMin
  have hGTree : G.IsTree := hEq ▸ hTree
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simpa using congr_arg Fin.val h⟩⟩
  exact hGTree.exists_vert_degree_one_of_nontrivial

lemma degree_ge_two_of_connected_no_leaf {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hno_leaf : ¬ ∃ v : Fin n, G.degree v = 1) :
    ∀ v : Fin n, 2 ≤ G.degree v := by
  intro v
  have hexw : ∃ w : Fin n, v ≠ w := by
    by_cases hv0 : v.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hval := congr_arg Fin.val h
      dsimp at hval
      omega
    · refine ⟨⟨0, by omega⟩, fun h => hv0 ?_⟩
      exact congr_arg Fin.val h
  obtain ⟨w, hvw⟩ := hexw
  obtain ⟨p⟩ := hconn v w
  have hpos : 1 ≤ G.degree v := by
    cases p with
    | nil => exact False.elim (hvw rfl)
    | @cons _ b _ hadj _ =>
      have hb : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hadj
      exact Finset.card_pos.mpr ⟨b, hb⟩
  have hne1 : G.degree v ≠ 1 := fun h1 => hno_leaf ⟨v, h1⟩
  omega

-- Part 5: Assembling the main theorem from H1 and H2

theorem main : H1 → H2 → type_of% @OMA.S_mo_210811.main := by
  intro h1 h2
  obtain ⟨ε, hε0, hε_half, hH2⟩ := h2
  refine ⟨ε, hε0, ?_⟩
  let d : ℕ := Nat.floor (1 / ε)
  have hdiv_ge2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hd_ge2 : 2 ≤ d := Nat.le_floor hdiv_ge2
  have hd_le : (d : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hεd : ε * (d : ℝ) ≤ 1 := by
    calc ε * (d : ℝ) ≤ ε * (1 / ε) := mul_le_mul_of_nonneg_left hd_le hε0.le
      _ = 1 := mul_one_div_cancel hε0.ne'
  intro n hn G _ hMin
  by_contra hno_leaf
  have hconn : G.Connected := connected_of_tough (by omega) hε0 hMin.1
  have hdeg2 : ∀ v : Fin n, 2 ≤ G.degree v :=
    degree_ge_two_of_connected_no_leaf hn hconn hno_leaf
  have htrees : ∀ T : SimpleGraph (Fin n), T ≤ G → T.IsTree →
      ∃ u : Fin n, d < Nat.card (T.neighborSet u) := by
    intro T hTG hTree
    by_contra hnot_ex
    have hle : ∀ u : Fin n, Nat.card (T.neighborSet u) ≤ d :=
      fun u => le_of_not_gt (fun hgt => hnot_ex ⟨u, hgt⟩)
    exact hno_leaf (has_leaf_of_minTough_spanning_tree_max_deg hn hε0 hεd hMin hTG hTree hle)
  have hn_large : d + 2 ≤ n := by
    by_contra hsmall
    have hsmall' : n ≤ d + 1 := le_of_not_gt hsmall
    obtain ⟨T, hTG, hTree⟩ := hconn.exists_isTree_le
    obtain ⟨u, hu⟩ := htrees T hTG hTree
    have hcard_le : Nat.card (T.neighborSet u) ≤ n - 1 := by
      classical
      rw [Nat.card_eq_fintype_card]
      have hsub : (Set.toFinset (T.neighborSet u)) ⊆ Finset.univ.erase u := by
        intro x hx
        rw [Set.mem_toFinset] at hx
        exact Finset.mem_erase.mpr ⟨(T.ne_of_adj hx).symm, Finset.mem_univ x⟩
      have hc := Finset.card_le_card hsub
      rw [Set.toFinset_card, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_fin] at hc
      exact hc
    omega
  have hrank : n + d < G.edgeFinset.card + 1 := by
    by_contra hrank_not
    have hrank_le : G.edgeFinset.card + 1 ≤ n + d := le_of_not_gt hrank_not
    obtain ⟨T, hTG, hTree, hdT⟩ := h1 n d hn hd_ge2 G hconn hdeg2 hrank_le
    obtain ⟨u, hu⟩ := htrees T hTG hTree
    have hle_u := hdT u
    omega
  exact hno_leaf (hH2 n hn_large G hMin hrank htrees)

end OMA.R_mo_210811_R1
