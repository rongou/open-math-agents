import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1

/-!
# Structural Reduction for Consecutive Bidegreed Graphs in Graph Reconstruction

This reduction analyzes the bidegreed residual case of the graph reconstruction
conjecture where every vertex-deleted card has a mixed degree class:

1. **Consecutive-degree forcing and global domination laws**: From non-regularity,
   at most two distinct degrees, and the mixed-card condition, we prove unconditionally
   that the degree set is `{d, d + 1}` for a unique natural number `d`, every vertex has
   a neighbor of degree `d + 1`, every vertex has a distinct non-neighbor of degree `d`,
   both degree classes have cardinality at least `2`, and `n * d + |V_{d+1}|` is even.
2. **Unconditional path reconstruction (`d = 1`)**: We prove that any finite connected
   graph with degrees in `{1, 2}` and at least one vertex of degree `1` is isomorphic to
   the canonical path graph, prove that connectedness transfers across hypomorphism when
   every vertex has positive degree and some card is connected, and thereby completely
   discharge `d = 1`.
3. **Exact complement duality**: Complementation preserves hypomorphism, connectivity
   hypotheses, and the mixed-card consecutive bidegreed structure while sending `d` to
   `n - 2 - d` and swapping the two degree classes. This immediately discharges
   `d = n - 3`, all `n ≤ 5`, and cuts the parameter space in half to `2 * d + 2 ≤ n`
   (and `|V_{d+1}| ≤ |V_d|` when `2 * d + 2 = n`).
4. **Complete elimination of order `n = 6`**: The unique remaining order-6 parameter
   (`d = 2`, `|V_3| = 2`, `|V_2| = 4`) forces the graph to be either two triangles joined
   by a bridge (reconstructed directly from the disconnected card `K_3 ⊔ K_2`) or a
   `6`-cycle with an antipodal chord (reconstructed directly from the path card `P_5`
   and triangle-freeness of all cards).
5. **Connectivity split**: Every remaining instance has `7 ≤ |V|`, `2 ≤ d`,
   `2 * d + 2 ≤ |V|`, and splits cleanly into separable graphs (having a cut-vertex, `H1`)
   versus `2`-connected graphs (`H2`).
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1

open SimpleGraph ReconstructionConjecture Finset Classical

section Helpers

private def complement_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Gᶜ ≃g Hᶜ) : G ≃g H where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    have hne : f a ≠ f b ↔ a ≠ b := f.toEquiv.injective.ne_iff
    have hc := f.map_rel_iff' (a := a) (b := b)
    simp only [compl_adj] at hc
    by_cases hab : a = b
    · subst hab; simp
    · have hfab : f a ≠ f b := hne.mpr hab
      tauto

private lemma induce_compl_iso {V : Type} (G : SimpleGraph V) (s : Set V) :
    (Gᶜ).induce s = (G.induce s)ᶜ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp [SimpleGraph.compl_adj, Subtype.mk.injEq]

private lemma complement_hypomorphic {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Hypomorphic G H) : Hypomorphic Gᶜ Hᶜ := by
  obtain ⟨σ, cards⟩ := h
  refine ⟨σ, fun v => ?_⟩
  obtain ⟨f⟩ := cards v
  rw [induce_compl_iso, induce_compl_iso]
  exact ⟨{
    toEquiv := f.toEquiv
    map_rel_iff' := by
      intro a b
      have hne : f a ≠ f b ↔ a ≠ b := f.toEquiv.injective.ne_iff
      have hf := f.map_rel_iff' (a := a) (b := b)
      simp only [compl_adj] at *
      tauto
  }⟩

private lemma card_deg_compl {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype (Gᶜ.neighborSet v)] [Fintype (G.neighborSet v)] :
    Gᶜ.degree v + G.degree v + 1 = Fintype.card V := by
  have hdisj : Disjoint (Gᶜ.neighborFinset v) (G.neighborFinset v) := by
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    rw [mem_neighborFinset] at hu1 hu2
    exact hu1.2 hu2
  have hunion : Gᶜ.neighborFinset v ∪ G.neighborFinset v = Finset.univ.erase v := by
    ext u
    simp only [mem_union, mem_neighborFinset, compl_adj, mem_erase, mem_univ, and_true]
    by_cases huv : v = u
    · subst huv; simp
    · tauto
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hc
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private lemma induce_degree_eq {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (u : ({v}ᶜ : Set V)) :
    (G.induce {v}ᶜ).degree u + (if G.Adj u v then 1 else 0) = G.degree u :=
  OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2.induce_degree G v u

private lemma deg_ge_one_of_connected {V : Type} [Fintype V] {G : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) (hconn : G.Connected) (v : V) :
    1 ≤ G.degree v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
      rw [hall a, hall b]
    omega
  obtain ⟨w, hw⟩ := hex
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    have hmem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u, hmem⟩

private lemma bidegreed_consecutive_structure {V : Type} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V)
    (_hirreg : ¬ ∃ d, G.IsRegularOfDegree d)
    (hmixed : ∀ v : V, ∃ u w : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧ G.Adj u v ∧ ¬ G.Adj w v)
    (hdeg2 : (Finset.univ.image (fun v : V => G.degree v)).card ≤ 2) :
    ∃ d : ℕ,
      (∀ v : V, G.degree v = d ∨ G.degree v = d + 1) ∧
      (∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = d + 1) ∧
      (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w ∧ G.degree w = d) ∧
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card ∧
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d)).card ∧
      Even (Fintype.card V * d + (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card) := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hneV
  obtain ⟨u₀, w₀, heq0, hadj0, hnadj0⟩ := hmixed v₀
  have hu0 : (G.induce {v₀}ᶜ).degree u₀ + 1 = G.degree u₀.1 := by
    have h := induce_degree_eq G v₀ u₀
    simp [hadj0] at h
    exact h
  have hw0 : (G.induce {v₀}ᶜ).degree w₀ = G.degree w₀.1 := by
    have h := induce_degree_eq G v₀ w₀
    simp [hnadj0] at h
    exact h
  set d := G.degree w₀.1
  have hdu0 : G.degree u₀.1 = d + 1 := by omega
  have hsub : {d, d + 1} ⊆ Finset.univ.image (fun v : V => G.degree v) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_image.mpr ⟨w₀.1, mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨u₀.1, mem_univ _, hdu0⟩
  have hcard2 : ({d, d + 1} : Finset ℕ).card = 2 := by
    rw [card_pair (by omega)]
  have himg : Finset.univ.image (fun v : V => G.degree v) = {d, d + 1} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hall : ∀ v : V, G.degree v = d ∨ G.degree v = d + 1 := by
    intro v
    have hm : G.degree v ∈ Finset.univ.image (fun x : V => G.degree x) :=
      mem_image.mpr ⟨v, mem_univ v, rfl⟩
    rw [himg, mem_insert, mem_singleton] at hm
    exact hm
  have hdom : ∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = d + 1 := by
    intro v
    obtain ⟨u, w, heq, hadj, hnadj⟩ := hmixed v
    have hu := induce_degree_eq G v u
    have hw := induce_degree_eq G v w
    simp [hadj] at hu
    simp [hnadj] at hw
    rcases hall u.1 with hu_d | hu_d1 <;> rcases hall w.1 with hw_d | hw_d1 <;> try omega
    exact ⟨u.1, SimpleGraph.Adj.symm hadj, hu_d1⟩
  have hcodom : ∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w ∧ G.degree w = d := by
    intro v
    obtain ⟨u, w, heq, hadj, hnadj⟩ := hmixed v
    have hu := induce_degree_eq G v u
    have hw := induce_degree_eq G v w
    simp [hadj] at hu
    simp [hnadj] at hw
    rcases hall u.1 with hu_d | hu_d1 <;> rcases hall w.1 with hw_d | hw_d1 <;> try omega
    refine ⟨w.1, w.2, fun h => hnadj (SimpleGraph.Adj.symm h), hw_d⟩
  have hhi2 : 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card := by
    obtain ⟨u₁, hadj1, hdu1⟩ := hdom u₀.1
    have hne : u₁ ≠ u₀.1 := fun h => G.loopless.irrefl u₀.1 (h ▸ hadj1)
    have hpair : ({u₀.1, u₁} : Finset V) ⊆ Finset.univ.filter (fun v : V => G.degree v = d + 1) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨mem_univ _, hdu0⟩
      · exact ⟨mem_univ _, hdu1⟩
    have hc := Finset.card_le_card hpair
    rw [card_pair hne.symm] at hc
    exact hc
  have hlo2 : 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d)).card := by
    obtain ⟨w₁, hne1, _, hdw1⟩ := hcodom w₀.1
    have hpair : ({w₀.1, w₁} : Finset V) ⊆ Finset.univ.filter (fun v : V => G.degree v = d) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨mem_univ _, rfl⟩
      · exact ⟨mem_univ _, hdw1⟩
    have hc := Finset.card_le_card hpair
    rw [card_pair hne1.symm] at hc
    exact hc
  have heven : Even (Fintype.card V * d +
      (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card) := by
    have hsum : ∑ v : V, G.degree v =
        Fintype.card V * d + (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card := by
      have hterm : ∀ v : V, G.degree v = d + if G.degree v = d + 1 then 1 else 0 := by
        intro v
        rcases hall v with hd | hd1
        · simp [hd]
        · simp [hd1]
      calc
        ∑ v : V, G.degree v
            = ∑ v : V, (d + if G.degree v = d + 1 then 1 else 0) :=
              Finset.sum_congr rfl fun v _ => hterm v
        _ = (∑ _v : V, d) + ∑ v : V, (if G.degree v = d + 1 then 1 else 0) :=
              Finset.sum_add_distrib
        _ = Fintype.card V * d + (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card := by
              simp [Finset.sum_const, Finset.sum_boole]
    rw [← hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  exact ⟨d, hall, hdom, hcodom, hhi2, hlo2, heven⟩

/- ### Path reconstruction (`d = 1`) -/

private def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

private lemma adj_unique_of_deg_one {V : Type} [Fintype V] {G : SimpleGraph V}
    {v u₁ u₂ : V} (hd : G.degree v = 1) (h1 : G.Adj v u₁) (h2 : G.Adj v u₂) :
    u₁ = u₂ := by
  have hm1 : u₁ ∈ G.neighborFinset v := (mem_neighborFinset G v u₁).mpr h1
  have hm2 : u₂ ∈ G.neighborFinset v := (mem_neighborFinset G v u₂).mpr h2
  have hc : (G.neighborFinset v).card = 1 := by rwa [card_neighborFinset_eq_degree]
  exact Finset.card_le_one.mp hc.le u₁ hm1 u₂ hm2

private lemma adj_mem_pair_of_deg_two {V : Type} [Fintype V] {G : SimpleGraph V}
    {v u₁ u₂ w : V} (hd : G.degree v = 2) (hne : u₁ ≠ u₂)
    (h1 : G.Adj v u₁) (h2 : G.Adj v u₂) (hw : G.Adj v w) :
    w = u₁ ∨ w = u₂ := by
  have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have heq : G.neighborFinset v = {u₁, u₂} :=
    (Finset.eq_of_subset_of_card_le hsub (by
      rw [card_neighborFinset_eq_degree, hd, card_pair hne])).symm
  have hmw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hw
  rw [heq, mem_insert, mem_singleton] at hmw
  exact hmw

private lemma exists_other_neighbor_of_deg_two {V : Type} [Fintype V] {G : SimpleGraph V}
    {v u : V} (hd : G.degree v = 2) (hu : G.Adj v u) :
    ∃ w : V, w ≠ u ∧ G.Adj v w := by
  have hcard : ((G.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr hu),
      card_neighborFinset_eq_degree, hd]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase u).card)
  rw [mem_erase, mem_neighborFinset] at hw
  exact ⟨w, hw.1, hw.2⟩

private lemma exists_path_list {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v = 1 ∨ G.degree v = 2)
    (v₀ : V) (hv₀ : G.degree v₀ = 1) :
    ∃ (L : List V),
      L.Nodup ∧
      L.length = Fintype.card V ∧
      (∀ i : Fin L.length, i.val = 0 → L.get i = v₀) ∧
      (∀ i j : Fin L.length, G.Adj (L.get i) (L.get j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  -- Build a maximal simple path starting at v₀
  have hstart : ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ L.head? = some v₀ ∧
      (∀ (k : ℕ) (hk : k + 1 < L.length), G.Adj L[k] L[k + 1]) := by
    refine ⟨[v₀], by simp, by simp, rfl, ?_⟩
    intro k hk; simp at hk
  -- Choose a path of maximum length among valid simple paths starting at v₀
  have hbound : ∀ L : List V, L.Nodup → L.length ≤ Fintype.card V := fun L hnd => by
    have hsub : L.toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ] at hc
    exact hc
  let P (m : ℕ) : Prop :=
    ∃ L : List V, L.length = m ∧ L.Nodup ∧ L.head? = some v₀ ∧
      (∀ (k : ℕ) (hk : k + 1 < L.length), G.Adj L[k] L[k + 1])
  have hex1 : P 1 := ⟨[v₀], rfl, by simp, rfl, fun k hk => by simp at hk⟩
  have hle_all : ∀ m, P m → m ≤ Fintype.card V := by
    rintro m ⟨L, rfl, hnd, _, _⟩
    exact hbound L hnd
  -- Pick maximal m with P m
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hle_all 1 hex1; omega), hex1⟩⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hmP : P m := (Finset.mem_filter.mp hm_mem).2
  have hm_max : ∀ k, P k → k ≤ m := fun k hk =>
    Finset.le_max' S k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hle_all k hk; omega), hk⟩)
  obtain ⟨L, hLlen, hLnd, hLhead, hLadj⟩ := hmP
  have hLpos : 0 < L.length := by
    have h1m : 1 ≤ m := hm_max 1 hex1
    omega
  have hL0 : L[0] = v₀ := by
    cases L with
    | nil => simp at hLpos
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hLhead
      exact hLhead
  -- No edge leaves L: first show the last vertex of L has all its neighbors in L
  -- and every interior vertex of L already has degree 2 with its two path neighbors.
  have hclosed : ∀ x ∈ L, ∀ y : V, G.Adj x y → y ∈ L := by
    intro x hx y hxy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hi0 : i = 0
    · subst hi0
      rw [hL0] at hxy
      -- Since G.degree v₀ = 1, L cannot have length 1 (else we could extend by y)
      by_cases hlen1 : L.length = 1
      · exfalso
        have hy_ne : y ≠ v₀ := fun h => G.loopless.irrefl v₀ (h ▸ hxy)
        have hL_eq : L = [v₀] := by
          cases L with
          | nil => simp at hlen1
          | cons a t =>
            simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen1
            subst hlen1
            simp only [List.head?_cons, Option.some.injEq] at hLhead
            rw [hLhead]
        have hP2 : P 2 := by
          refine ⟨[v₀, y], rfl, by simp [hy_ne.symm], rfl, ?_⟩
          intro k hk
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0
          exact hxy
        have := hm_max 2 hP2
        omega
      · have h1lt : 1 < L.length := by omega
        have hadj01 : G.Adj v₀ L[1] := by
          simpa [hL0] using hLadj 0 h1lt
        have hy_eq : y = L[1] := adj_unique_of_deg_one hv₀ hxy hadj01
        rw [hy_eq]
        exact List.getElem_mem h1lt
    · by_cases hilast : i + 1 = L.length
      · -- Last vertex of L: if y ∉ L we can append y to L, contradicting maximality of m!
        by_contra hynot
        let L' := L ++ [y]
        have hnd' : L'.Nodup := by
          rw [List.nodup_append]
          exact ⟨hLnd, List.nodup_singleton y, fun a ha b hb => by
            simp only [List.mem_singleton] at hb
            subst hb
            exact fun h => hynot (h ▸ ha)⟩
        have hhead' : L'.head? = some v₀ := by
          cases L with
          | nil => simp at hLpos
          | cons a t => simpa [L'] using hLhead
        have hadj' : ∀ (k : ℕ) (hk : k + 1 < L'.length), G.Adj L'[k] L'[k + 1] := by
          intro k hk
          have hlen' : L'.length = L.length + 1 := by simp [L']
          by_cases hkl : k + 1 < L.length
          · simp only [L', List.getElem_append_left (by omega : k < L.length),
              List.getElem_append_left hkl]
            exact hLadj k hkl
          · have hkeq : k = i := by omega
            have h1 : L'[k] = L[i] := by
              simp only [L']
              rw [List.getElem_append_left (by omega : k < L.length)]
              simp [hkeq]
            have h2 : L'[k + 1] = y := by
              have hge : L.length ≤ k + 1 := by omega
              simp only [L', List.getElem_append_right hge]
              have hz : k + 1 - L.length = 0 := by omega
              simp [hz]
            rw [h1, h2]
            exact hxy
        have hPm1 : P (m + 1) := ⟨L', by simp [L', hLlen], hnd', hhead', hadj'⟩
        have := hm_max (m + 1) hPm1
        omega
      · -- Interior vertex `0 < i` and `i + 1 < L.length`:
        -- has two distinct neighbors L[i-1] and L[i+1], so deg = 2 and y must be one of them!
        have hprev : G.Adj L[i] L[i - 1] := by
          have := hLadj (i - 1) (by omega)
          have hsub : i - 1 + 1 = i := by omega
          simpa [hsub] using SimpleGraph.Adj.symm this
        have hnext : G.Adj L[i] L[i + 1] := hLadj i (by omega)
        have hne_pn : L[i - 1]'(by omega) ≠ L[i + 1]'(by omega) := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hLnd).mp heq
          omega
        have hdeg2 : G.degree L[i] = 2 := by
          rcases hdeg L[i] with hd1 | hd2
          · exact absurd (adj_unique_of_deg_one hd1 hprev hnext) hne_pn
          · exact hd2
        rcases adj_mem_pair_of_deg_two hdeg2 hne_pn hprev hnext hxy with rfl | rfl
        · exact List.getElem_mem (by omega)
        · exact List.getElem_mem (by omega)
  -- Since L is nonempty (contains v₀), closed under adjacency, and G is connected, every v ∈ L!
  have hmem_all : ∀ v : V, v ∈ L := by
    intro v
    obtain ⟨w⟩ := hconn v₀ v
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ L → b ∈ L := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons u₁ u₂ u₃ hadj _ ih =>
        intro hu₁
        exact ih (hclosed u₁ hu₁ u₂ hadj)
    exact hwalk w (by rw [← hL0]; exact List.getElem_mem hLpos)
  have hlen_eq : L.length = Fintype.card V := by
    have hto : L.toFinset = Finset.univ := by
      ext v
      simp [hmem_all v]
    rw [← List.toFinset_card_of_nodup hLnd, hto, Finset.card_univ]
  refine ⟨L, hLnd, hlen_eq, ?_, ?_⟩
  · intro i hi
    simp only [List.get_eq_getElem, hi]
    exact hL0
  · intro i j
    constructor
    · intro hadj
      simp only [List.get_eq_getElem] at hadj
      by_cases hi0 : i.val = 0
      · have hlen2 : 1 < L.length := by
          by_contra hle
          have hj0 : j.val = 0 := by omega
          have hij : i = j := Fin.ext (by omega)
          exact G.loopless.irrefl _ (hij ▸ hadj)
        have h01 : G.Adj L[0] L[1] := hLadj 0 hlen2
        have hdi : G.degree L[0] = 1 := by rwa [hL0]
        have heq : L[j.val] = L[1] := adj_unique_of_deg_one hdi (by simpa [hi0] using hadj) h01
        have hj1 : j.val = 1 := (List.Nodup.getElem_inj_iff hLnd).mp heq
        omega
      · by_cases hilast : i.val + 1 = L.length
        · -- Last vertex: show its degree is 1 (if it had degree 2, its other neighbor would be
          -- some L[k] with k < i - 1; k = 0 impossible if i ≥ 2 since deg(L[0]) = 1, and
          -- 0 < k < i - 1 impossible since L[k] already has neighbors L[k-1], L[k+1]!)
          have hprev : G.Adj L[i.val] L[i.val - 1] := by
            have := hLadj (i.val - 1) (by omega)
            have hsub : i.val - 1 + 1 = i.val := by omega
            simpa [hsub] using SimpleGraph.Adj.symm this
          by_cases hjprev : j.val + 1 = i.val
          · exact Or.inr hjprev
          · exfalso
            have hj_ne_i : j.val ≠ i.val := fun h =>
              G.loopless.irrefl _ ((Fin.ext h : j = i) ▸ hadj)
            have hj_lt : j.val + 1 < i.val := by omega
            by_cases hj0 : j.val = 0
            · have h01 : G.Adj L[0] L[1] := hLadj 0 (by omega)
              have hdi : G.degree L[0] = 1 := by rwa [hL0]
              have heq : L[i.val] = L[1] := adj_unique_of_deg_one hdi
                (by simpa [hj0] using SimpleGraph.Adj.symm hadj) h01
              have := (List.Nodup.getElem_inj_iff hLnd).mp heq
              omega
            · have hjp : G.Adj L[j.val] L[j.val - 1] := by
                have := hLadj (j.val - 1) (by omega)
                have hsub : j.val - 1 + 1 = j.val := by omega
                simpa [hsub] using SimpleGraph.Adj.symm this
              have hjn : G.Adj L[j.val] L[j.val + 1] := hLadj j.val (by omega)
              have hne_pn : L[j.val - 1]'(by omega) ≠ L[j.val + 1]'(by omega) := by
                intro heq
                have := (List.Nodup.getElem_inj_iff hLnd).mp heq
                omega
              have hdegj : G.degree L[j.val] = 2 := by
                rcases hdeg L[j.val] with hd1 | hd2
                · exact absurd (adj_unique_of_deg_one hd1 hjp hjn) hne_pn
                · exact hd2
              rcases adj_mem_pair_of_deg_two hdegj hne_pn hjp hjn (SimpleGraph.Adj.symm hadj) with heq | heq
              · have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
              · have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
        · have hprev : G.Adj L[i.val] L[i.val - 1] := by
            have := hLadj (i.val - 1) (by omega)
            have hsub : i.val - 1 + 1 = i.val := by omega
            simpa [hsub] using SimpleGraph.Adj.symm this
          have hnext : G.Adj L[i.val] L[i.val + 1] := hLadj i.val (by omega)
          have hne_pn : L[i.val - 1]'(by omega) ≠ L[i.val + 1]'(by omega) := by
            intro heq
            have := (List.Nodup.getElem_inj_iff hLnd).mp heq
            omega
          have hdegi : G.degree L[i.val] = 2 := by
            rcases hdeg L[i.val] with hd1 | hd2
            · exact absurd (adj_unique_of_deg_one hd1 hprev hnext) hne_pn
            · exact hd2
          rcases adj_mem_pair_of_deg_two hdegi hne_pn hprev hnext hadj with heq | heq
          · have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
          · have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
    · rintro (h | h)
      · simp only [List.get_eq_getElem]
        have := hLadj i.val (by omega)
        simpa [h] using this
      · simp only [List.get_eq_getElem]
        have := hLadj j.val (by omega)
        simpa [h] using SimpleGraph.Adj.symm this

private lemma path_iso_of_connected_deg12 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v = 1 ∨ G.degree v = 2)
    (v₀ : V) (hv₀ : G.degree v₀ = 1) :
    Nonempty (pathGraph (Fintype.card V) ≃g G) ∧ (G.induce {v₀}ᶜ).Connected := by
  obtain ⟨L, hLnd, hLlen, hL0, hLadj⟩ := exists_path_list G hconn hdeg v₀ hv₀
  let f : Fin L.length → V := fun i => L.get i
  have hf_inj : Function.Injective f := by
    intro i j hij
    simp only [f, List.get_eq_getElem] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp hij)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hLlen]⟩
  let e : Fin (Fintype.card V) ≃ V :=
    (finCongr hLlen.symm).trans (Equiv.ofBijective f hf_bij)
  have hiso : pathGraph (Fintype.card V) ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro i j
      simpa [e, f, pathGraph] using hLadj (finCongr hLlen.symm i) (finCongr hLlen.symm j)
  }
  have hcard_pos : 2 ≤ L.length := by
    by_contra hlt
    have hL1 : L.length = 1 := by
      have : 0 < L.length := by
        rw [hLlen]
        exact Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    have hV1 : Fintype.card V = 1 := by omega
    have hdeg0 : G.degree v₀ = 0 := by
      rw [← card_neighborFinset_eq_degree]
      have hemp : G.neighborFinset v₀ = ∅ := by
        ext u
        simp only [mem_neighborFinset, notMem_empty, iff_false]
        intro hadj
        have heq : u = v₀ := Fintype.card_le_one_iff.mp (by omega) u v₀
        exact G.loopless.irrefl v₀ (heq ▸ hadj)
      simp [hemp]
    omega
  have hcard_conn : (G.induce {v₀}ᶜ).Connected := by
    have hne : Nonempty ({v₀}ᶜ : Set V) := by
      refine ⟨⟨L.get ⟨1, hcard_pos⟩, ?_⟩⟩
      intro heq
      have h0 : L.get ⟨0, by omega⟩ = v₀ := hL0 ⟨0, by omega⟩ rfl
      have := hf_inj (heq.trans h0.symm)
      simp at this
    refine ⟨fun a b => ?_⟩
    -- Pull a, b back to indices in {1, ..., L.length - 1}
    have ha_idx : ∃ i : Fin L.length, 0 < i.val ∧ f i = a.1 := by
      let i := (Equiv.ofBijective f hf_bij).symm a.1
      have hfi : f i = a.1 := (Equiv.ofBijective f hf_bij).apply_symm_apply a.1
      refine ⟨i, ?_, hfi⟩
      by_contra h0
      have hi0 : i.val = 0 := by omega
      exact a.2 (hfi.symm.trans (hL0 i hi0))
    have hb_idx : ∃ j : Fin L.length, 0 < j.val ∧ f j = b.1 := by
      let j := (Equiv.ofBijective f hf_bij).symm b.1
      have hfj : f j = b.1 := (Equiv.ofBijective f hf_bij).apply_symm_apply b.1
      refine ⟨j, ?_, hfj⟩
      by_contra h0
      have hj0 : j.val = 0 := by omega
      exact b.2 (hfj.symm.trans (hL0 j hj0))
    obtain ⟨i, hi, hfi⟩ := ha_idx
    obtain ⟨j, hj, hfj⟩ := hb_idx
    let mkSub (k : ℕ) (hk : k < L.length) (hk0 : 0 < k) : ({v₀}ᶜ : Set V) :=
      ⟨f ⟨k, hk⟩, fun h => by
        have := hf_inj (h.trans (hL0 ⟨0, by omega⟩ rfl).symm); simp at this; omega⟩
    have hstep : ∀ (k : ℕ) (hk : k + 1 < L.length) (hk0 : 0 < k),
        (G.induce {v₀}ᶜ).Reachable (mkSub k (by omega) hk0) (mkSub (k + 1) hk (by omega)) := by
      intro k hk hk0
      exact SimpleGraph.Adj.reachable ((hLadj ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr (Or.inl rfl))
    have hreach_le : ∀ (d k : ℕ) (hk0 : 0 < k) (hdk : k + d < L.length),
        (G.induce {v₀}ᶜ).Reachable (mkSub k (by omega) hk0) (mkSub (k + d) hdk (by omega)) := by
      intro d
      induction d with
      | zero => intro k _ _; exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        intro k hk0 hdk
        exact (ih k hk0 (by omega)).trans (hstep (k + d) hdk (by omega))
    rcases le_total i.val j.val with hij | hji
    · have hr := hreach_le (j.val - i.val) i.val hi (by omega)
      have ha_eq : mkSub i.val i.isLt hi = a := Subtype.ext hfi
      have hb_eq : mkSub (i.val + (j.val - i.val)) (by omega) (by omega) = b := by
        apply Subtype.ext
        show f ⟨i.val + (j.val - i.val), _⟩ = b.1
        have hidx : (⟨i.val + (j.val - i.val), by omega⟩ : Fin L.length) = j := Fin.ext (by dsimp; omega)
        rw [hidx, hfj]
      exact ha_eq ▸ hb_eq ▸ hr
    · have hr := hreach_le (i.val - j.val) j.val hj (by omega)
      have hb_eq : mkSub j.val j.isLt hj = b := Subtype.ext hfj
      have ha_eq : mkSub (j.val + (i.val - j.val)) (by omega) (by omega) = a := by
        apply Subtype.ext
        show f ⟨j.val + (i.val - j.val), _⟩ = a.1
        have hidx : (⟨j.val + (i.val - j.val), by omega⟩ : Fin L.length) = i := Fin.ext (by dsimp; omega)
        rw [hidx, hfi]
      exact (hb_eq ▸ ha_eq ▸ hr).symm
  exact ⟨⟨hiso⟩, hcard_conn⟩

private lemma connected_of_hyp_pos_deg_conn_card {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hdegH : ∀ w : W, 1 ≤ H.degree w)
    (v₀ : V) (hconn_card : (G.induce {v₀}ᶜ).Connected)
    (σ : V ≃ W) (hc : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    H.Connected := by
  have hH_card : (H.induce {σ v₀}ᶜ).Connected := by
    obtain ⟨f⟩ := hc v₀
    exact f.connected_iff.mp hconn_card
  by_contra hnot
  have : Nonempty W := ⟨σ v₀⟩
  have hpre : ¬ H.Preconnected := fun hp => hnot ⟨hp⟩
  unfold SimpleGraph.Preconnected at hpre
  push Not at hpre
  obtain ⟨a, b, hab⟩ := hpre
  -- Pick a' ≠ σ v₀ reachable from a, and b' ≠ σ v₀ reachable from b
  have pick : ∀ x : W, ∃ x' : W, x' ≠ σ v₀ ∧ H.Reachable x x' := by
    intro x
    by_cases hx : x = σ v₀
    · have hpos : 0 < (H.neighborFinset x).card := by
        rw [card_neighborFinset_eq_degree]
        exact hdegH x
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      rw [mem_neighborFinset] at hy
      exact ⟨y, fun h => H.loopless.irrefl y (by rw [hx, ← h] at hy; exact hy), hy.reachable⟩
    · exact ⟨x, hx, SimpleGraph.Reachable.refl x⟩
  obtain ⟨a', ha'ne, ha'r⟩ := pick a
  obtain ⟨b', hb'ne, hb'r⟩ := pick b
  obtain ⟨p⟩ := hH_card ⟨a', ha'ne⟩ ⟨b', hb'ne⟩
  have hr' : H.Reachable a' b' :=
    ⟨p.map (SimpleGraph.Embedding.induce ({σ v₀}ᶜ : Set W)).toHom⟩
  exact hab (ha'r.trans (hr'.trans hb'r.symm))

private lemma reconstruct_d_eq_one {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hconn : G.Connected) (hh : Hypomorphic G H)
    (hdeg : ∀ v : V, G.degree v = 1 ∨ G.degree v = 2)
    (hv₀ : ∃ v₀ : V, G.degree v₀ = 1) :
    Nonempty (G ≃g H) := by
  obtain ⟨v₀, hdv₀⟩ := hv₀
  obtain ⟨⟨isoG⟩, hcardG⟩ := path_iso_of_connected_deg12 G hconn hdeg v₀ hdv₀
  obtain ⟨σ, hc⟩ := hh
  have hdeg_eq : ∀ v : V, H.degree (σ v) = G.degree v :=
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2.deg_hyp hV G H σ hc
  have hdegH : ∀ w : W, H.degree w = 1 ∨ H.degree w = 2 := by
    intro w
    have h := hdeg_eq (σ.symm w)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact hdeg (σ.symm w)
  have hdegH1 : ∀ w : W, 1 ≤ H.degree w := by
    intro w
    rcases hdegH w with h1 | h2 <;> omega
  have hconnH : H.Connected := connected_of_hyp_pos_deg_conn_card hdegH1 v₀ hcardG σ hc
  have hdw₀ : H.degree (σ v₀) = 1 := by rw [hdeg_eq v₀, hdv₀]
  obtain ⟨⟨isoH⟩, _⟩ := path_iso_of_connected_deg12 H hconnH hdegH (σ v₀) hdw₀
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hisoP : pathGraph (Fintype.card V) ≃g pathGraph (Fintype.card W) := {
    toEquiv := finCongr hcard
    map_rel_iff' := by intro i j; simp [pathGraph]
  }
  exact ⟨(isoG.symm.trans hisoP).trans isoH⟩

/- ### Complete elimination of order `n = 6` (`d = 2`, `|V_3| = 2`, `|V_2| = 4`) -/

private lemma card_iso_extend_of_adj_equiv {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) (w : W) (f : G.induce {v}ᶜ ≃g H.induce {w}ᶜ)
    (hadj : ∀ u : ({v}ᶜ : Set V), G.Adj v u.1 ↔ H.Adj w (f u).1) :
    Nonempty (G ≃g H) := by
  let e : V ≃ W := {
    toFun := fun x => if hx : x = v then w else (f ⟨x, hx⟩).1
    invFun := fun y => if hy : y = w then v else (f.symm ⟨y, hy⟩).1
    left_inv := fun x => by
      by_cases hx : x = v
      · simp [hx]
      · have hne : (f ⟨x, hx⟩).1 ≠ w := (f ⟨x, hx⟩).2
        simp [hx, hne]
    right_inv := fun y => by
      by_cases hy : y = w
      · simp [hy]
      · have hne : (f.symm ⟨y, hy⟩).1 ≠ v := (f.symm ⟨y, hy⟩).2
        simp [hy, hne]
  }
  refine ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro x y
      by_cases hx : x = v <;> by_cases hy : y = v
      · subst hx hy; simp [e]
      · subst hx
        simp only [e, Equiv.coe_fn_mk, dite_true, dite_false, hy]
        exact (hadj ⟨y, hy⟩).symm
      · subst hy
        simp only [e, Equiv.coe_fn_mk, dite_true, dite_false, hx]
        rw [G.adj_comm, H.adj_comm]
        exact (hadj ⟨x, hx⟩).symm
      · simp only [e, Equiv.coe_fn_mk, dite_false, hx, hy]
        exact f.map_rel_iff' (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
  }⟩

private lemma has_triangle_iff_iso {X Y : Type} {K : SimpleGraph X} {L : SimpleGraph Y}
    (f : K ≃g L) :
    (∃ a b c : X, K.Adj a b ∧ K.Adj b c ∧ K.Adj a c) ↔
      (∃ a b c : Y, L.Adj a b ∧ L.Adj b c ∧ L.Adj a c) := by
  constructor
  · rintro ⟨a, b, c, h1, h2, h3⟩
    exact ⟨f a, f b, f c, f.map_rel_iff.mpr h1, f.map_rel_iff.mpr h2, f.map_rel_iff.mpr h3⟩
  · rintro ⟨a, b, c, h1, h2, h3⟩
    exact ⟨f.symm a, f.symm b, f.symm c,
      f.symm.map_rel_iff.mpr h1, f.symm.map_rel_iff.mpr h2, f.symm.map_rel_iff.mpr h3⟩

private lemma triangle_free_transfer {V W : Type} [Fintype V] [Fintype W]
    (hV : 4 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : V ≃ W) (hc : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hGtf : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) :
    ∀ a b c : W, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c) := by
  rintro a b c ⟨hab, hbc, hac⟩
  have hcardW : 4 ≤ Fintype.card W := by rwa [← Fintype.card_congr σ]
  have hex : ∃ z : W, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset W) ⊆ {a, b, c} := by
      intro z _
      simp only [mem_insert, mem_singleton]
      by_cases hza : z = a
      · exact Or.inl hza
      · by_cases hzb : z = b
        · exact Or.inr (Or.inl hzb)
        · exact Or.inr (Or.inr (hall z hza hzb))
    have hc3 := (Finset.card_le_card hsub).trans (Finset.card_le_three)
    rw [Finset.card_univ] at hc3
    omega
  obtain ⟨z, hza, hzb, hzc⟩ := hex
  obtain ⟨f⟩ := hc (σ.symm z)
  have hz_eq : σ (σ.symm z) = z := σ.apply_symm_apply z
  rw [hz_eq] at f
  have htriH : ∃ x y u : ({z}ᶜ : Set W),
      (H.induce {z}ᶜ).Adj x y ∧ (H.induce {z}ᶜ).Adj y u ∧ (H.induce {z}ᶜ).Adj x u :=
    ⟨⟨a, hza.symm⟩, ⟨b, hzb.symm⟩, ⟨c, hzc.symm⟩, hab, hbc, hac⟩
  obtain ⟨x, y, u, h1, h2, h3⟩ := (has_triangle_iff_iso f).mpr htriH
  exact hGtf x.1 y.1 u.1 ⟨h1, h2, h3⟩

private lemma reconstruct_n6_d2_hi2 {V W : Type} [Fintype V] [Fintype W]
    (hV6 : Fintype.card V = 6) (G : SimpleGraph V) (H : SimpleGraph W)
    (hh : Hypomorphic G H)
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3)
    (hdom : ∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = 3)
    (hhi : (Finset.univ.filter (fun v : V => G.degree v = 3)).card = 2) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ, hc⟩ := hh
  have hV3 : 3 ≤ Fintype.card V := by omega
  have hdeg_eq : ∀ v : V, H.degree (σ v) = G.degree v :=
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2.deg_hyp hV3 G H σ hc
  -- Extract the two degree-3 vertices x, y
  obtain ⟨x, y, hxy_ne, hhi_eq⟩ := Finset.card_eq_two.mp hhi
  have hx_mem : x ∈ Finset.univ.filter (fun v : V => G.degree v = 3) := by rw [hhi_eq]; simp
  have hy_mem : y ∈ Finset.univ.filter (fun v : V => G.degree v = 3) := by rw [hhi_eq]; simp
  have hdx : G.degree x = 3 := (Finset.mem_filter.mp hx_mem).2
  have hdy : G.degree y = 3 := (Finset.mem_filter.mp hy_mem).2
  -- Every vertex has a degree-3 neighbor, so x ~ y
  have hxy_adj : G.Adj x y := by
    obtain ⟨u, hxu, hdu⟩ := hdom x
    have hu_mem : u ∈ ({x, y} : Finset V) := by
      rw [← hhi_eq, mem_filter]
      exact ⟨mem_univ u, hdu⟩
    simp only [mem_insert, mem_singleton] at hu_mem
    rcases hu_mem with h | h <;> rw [h] at hxu
    · exact absurd hxu (G.loopless.irrefl x)
    · exact hxu
  -- Let N_x = N(x) \ {y} and N_y = N(y) \ {x}; each has size 2 and lives in S_lo (size 4).
  -- Every v ∈ S_lo has a neighbor in {x, y}, so N_x ∪ N_y = S_lo, hence N_x and N_y are disjoint!
  let S_lo := Finset.univ.filter (fun v : V => G.degree v = 2)
  have hSlo_card : S_lo.card = 4 := by
    have hdisj : Disjoint (Finset.univ.filter (fun v : V => G.degree v = 3)) S_lo := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    have hunion : Finset.univ.filter (fun v : V => G.degree v = 3) ∪ S_lo = Finset.univ := by
      ext v
      simp only [S_lo, mem_union, mem_filter, mem_univ, true_and, iff_true]
      rcases hdeg v with h2 | h3
      · exact Or.inr h2
      · exact Or.inl h3
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hV6, hhi] at hc
    omega
  let Nx := (G.neighborFinset x).erase y
  let Ny := (G.neighborFinset y).erase x
  have hNx_card : Nx.card = 2 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G x y).mpr hxy_adj),
      card_neighborFinset_eq_degree, hdx]
  have hNy_card : Ny.card = 2 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G y x).mpr (SimpleGraph.Adj.symm hxy_adj)),
      card_neighborFinset_eq_degree, hdy]
  have hNx_sub : Nx ⊆ S_lo := by
    intro v hv
    rw [mem_erase, mem_neighborFinset] at hv
    rw [mem_filter]
    refine ⟨mem_univ v, ?_⟩
    rcases hdeg v with h2 | h3
    · exact h2
    · exfalso
      have hm : v ∈ ({x, y} : Finset V) := by
        rw [← hhi_eq, mem_filter]; exact ⟨mem_univ v, h3⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact G.loopless.irrefl x (h ▸ hv.2)
      · exact hv.1 h
  have hNy_sub : Ny ⊆ S_lo := by
    intro v hv
    rw [mem_erase, mem_neighborFinset] at hv
    rw [mem_filter]
    refine ⟨mem_univ v, ?_⟩
    rcases hdeg v with h2 | h3
    · exact h2
    · exfalso
      have hm : v ∈ ({x, y} : Finset V) := by
        rw [← hhi_eq, mem_filter]; exact ⟨mem_univ v, h3⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact hv.1 h
      · exact G.loopless.irrefl y (h ▸ hv.2)
  have hunion_lo : Nx ∪ Ny = S_lo := by
    apply Finset.Subset.antisymm (Finset.union_subset hNx_sub hNy_sub)
    intro v hv
    obtain ⟨u, hvu, hdu⟩ := hdom v
    have hu_mem : u ∈ ({x, y} : Finset V) := by
      rw [← hhi_eq, mem_filter]; exact ⟨mem_univ u, hdu⟩
    have hv_deg2 : G.degree v = 2 := (mem_filter.mp hv).2
    have hv_nex : v ≠ x := fun h => by rw [h, hdx] at hv_deg2; omega
    have hv_ney : v ≠ y := fun h => by rw [h, hdy] at hv_deg2; omega
    simp only [mem_insert, mem_singleton] at hu_mem
    rw [mem_union]
    rcases hu_mem with h | h <;> rw [h] at hvu
    · exact Or.inl (mem_erase.mpr ⟨hv_ney, (mem_neighborFinset G x v).mpr (SimpleGraph.Adj.symm hvu)⟩)
    · exact Or.inr (mem_erase.mpr ⟨hv_nex, (mem_neighborFinset G y v).mpr (SimpleGraph.Adj.symm hvu)⟩)
  have hdisj_xy : Disjoint Nx Ny := by
    have hc := Finset.card_union_add_card_inter Nx Ny
    rw [hunion_lo, hSlo_card, hNx_card, hNy_card] at hc
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  -- Extract Nx = {a₁, a₂} and Ny = {b₁, b₂}
  obtain ⟨a₁, a₂, ha12, hNx_eq⟩ := Finset.card_eq_two.mp hNx_card
  obtain ⟨b₁, b₂, hb12, hNy_eq⟩ := Finset.card_eq_two.mp hNy_card
  have ha1_Nx : a₁ ∈ Nx := hNx_eq ▸ mem_insert_self a₁ {a₂}
  have ha2_Nx : a₂ ∈ Nx := hNx_eq ▸ mem_insert_of_mem (mem_singleton_self a₂)
  have hb1_Ny : b₁ ∈ Ny := hNy_eq ▸ mem_insert_self b₁ {b₂}
  have hb2_Ny : b₂ ∈ Ny := hNy_eq ▸ mem_insert_of_mem (mem_singleton_self b₂)
  have hxa1 : G.Adj x a₁ := (mem_neighborFinset G x a₁).mp (mem_erase.mp ha1_Nx).2
  have hxa2 : G.Adj x a₂ := (mem_neighborFinset G x a₂).mp (mem_erase.mp ha2_Nx).2
  have hyb1 : G.Adj y b₁ := (mem_neighborFinset G y b₁).mp (mem_erase.mp hb1_Ny).2
  have hyb2 : G.Adj y b₂ := (mem_neighborFinset G y b₂).mp (mem_erase.mp hb2_Ny).2
  have ha1_deg : G.degree a₁ = 2 := (mem_filter.mp (hNx_sub ha1_Nx)).2
  have ha2_deg : G.degree a₂ = 2 := (mem_filter.mp (hNx_sub ha2_Nx)).2
  have hb1_deg : G.degree b₁ = 2 := (mem_filter.mp (hNy_sub hb1_Ny)).2
  have hb2_deg : G.degree b₂ = 2 := (mem_filter.mp (hNy_sub hb2_Ny)).2
  have ha1_ny : ¬ G.Adj y a₁ := fun h => by
    have hmem : a₁ ∈ Ny := mem_erase.mpr ⟨fun heq => by rw [heq, hdx] at ha1_deg; omega,
      (mem_neighborFinset G y a₁).mpr h⟩
    exact Finset.disjoint_left.mp hdisj_xy ha1_Nx hmem
  have ha2_ny : ¬ G.Adj y a₂ := fun h => by
    have hmem : a₂ ∈ Ny := mem_erase.mpr ⟨fun heq => by rw [heq, hdx] at ha2_deg; omega,
      (mem_neighborFinset G y a₂).mpr h⟩
    exact Finset.disjoint_left.mp hdisj_xy ha2_Nx hmem
  have hb1_nx : ¬ G.Adj x b₁ := fun h => by
    have hmem : b₁ ∈ Nx := mem_erase.mpr ⟨fun heq => by rw [heq, hdy] at hb1_deg; omega,
      (mem_neighborFinset G x b₁).mpr h⟩
    exact Finset.disjoint_right.mp hdisj_xy hb1_Ny hmem
  have hb2_nx : ¬ G.Adj x b₂ := fun h => by
    have hmem : b₂ ∈ Nx := mem_erase.mpr ⟨fun heq => by rw [heq, hdy] at hb2_deg; omega,
      (mem_neighborFinset G x b₂).mpr h⟩
    exact Finset.disjoint_right.mp hdisj_xy hb2_Ny hmem
  -- Every vertex v ∈ V is one of x, y, a₁, a₂, b₁, b₂
  have hall6 : ∀ v : V, v = x ∨ v = y ∨ v = a₁ ∨ v = a₂ ∨ v = b₁ ∨ v = b₂ := by
    intro v
    rcases hdeg v with h2 | h3
    · have hv : v ∈ Nx ∪ Ny := hunion_lo ▸ mem_filter.mpr ⟨mem_univ v, h2⟩
      rw [mem_union, hNx_eq, hNy_eq] at hv
      simp only [mem_insert, mem_singleton] at hv
      tauto
    · have hv : v ∈ ({x, y} : Finset V) := hhi_eq ▸ mem_filter.mpr ⟨mem_univ v, h3⟩
      simp only [mem_insert, mem_singleton] at hv
      tauto
  -- Look at the card G - x and the isomorphism f : G - x ≃g H - σ x
  obtain ⟨f⟩ := hc x
  have hHdeg_ge2 : ∀ w : W, 2 ≤ H.degree w := by
    intro w
    have h := hdeg_eq (σ.symm w)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    rcases hdeg (σ.symm w) with h2 | h3 <;> omega
  have hHdeg_sx : H.degree (σ x) = 3 := by rw [hdeg_eq x, hdx]
  -- In G - x, a₁ and a₂ have degree 1, while y, b₁, b₂ have degree 2!
  have hcard_deg : ∀ u : ({x}ᶜ : Set V),
      (H.induce {σ x}ᶜ).degree (f u) = (G.induce {x}ᶜ).degree u := fun u =>
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2.iso_degree f u
  have hdeg_in_Gx : ∀ (u : ({x}ᶜ : Set V)),
      (G.induce {x}ᶜ).degree u = G.degree u.1 - (if G.Adj u.1 x then 1 else 0) := by
    intro u
    have h := induce_degree_eq G x u
    omega
  have ha1_nex : a₁ ≠ x := fun h => G.loopless.irrefl x (h ▸ hxa1)
  have ha2_nex : a₂ ≠ x := fun h => G.loopless.irrefl x (h ▸ hxa2)
  have hb1_nex : b₁ ≠ x := fun h => by rw [h, hdx] at hb1_deg; omega
  have hb2_nex : b₂ ≠ x := fun h => by rw [h, hdx] at hb2_deg; omega
  have hdeg_Gx_a1 : (G.induce {x}ᶜ).degree ⟨a₁, ha1_nex⟩ = 1 := by
    rw [hdeg_in_Gx]; simp [SimpleGraph.Adj.symm hxa1, ha1_deg]
  have hdeg_Gx_a2 : (G.induce {x}ᶜ).degree ⟨a₂, ha2_nex⟩ = 1 := by
    rw [hdeg_in_Gx]; simp [SimpleGraph.Adj.symm hxa2, ha2_deg]
  -- Therefore in H, σ x MUST be adjacent to f(a₁) and f(a₂)!
  have hH_adj_fa1 : H.Adj (σ x) (f ⟨a₁, ha1_nex⟩).1 := by
    have hind := induce_degree_eq H (σ x) (f ⟨a₁, ha1_nex⟩)
    rw [hcard_deg, hdeg_Gx_a1] at hind
    have hge := hHdeg_ge2 (f ⟨a₁, ha1_nex⟩).1
    by_contra hn
    have hn' : ¬ H.Adj (f ⟨a₁, ha1_nex⟩).1 (σ x) := fun h => hn (SimpleGraph.Adj.symm h)
    simp [hn'] at hind
    omega
  have hH_adj_fa2 : H.Adj (σ x) (f ⟨a₂, ha2_nex⟩).1 := by
    have hind := induce_degree_eq H (σ x) (f ⟨a₂, ha2_nex⟩)
    rw [hcard_deg, hdeg_Gx_a2] at hind
    have hge := hHdeg_ge2 (f ⟨a₂, ha2_nex⟩).1
    by_contra hn
    have hn' : ¬ H.Adj (f ⟨a₂, ha2_nex⟩).1 (σ x) := fun h => hn (SimpleGraph.Adj.symm h)
    simp [hn'] at hind
    omega
  -- Since H.degree (σ x) = 3, σ x has EXACTLY ONE neighbor among {f y, f b₁, f b₂}!
  have hne_fa12 : (f ⟨a₁, ha1_nex⟩).1 ≠ (f ⟨a₂, ha2_nex⟩).1 := fun h =>
    ha12 (congrArg Subtype.val (f.injective (Subtype.ext h)))
  have hcard_rem : (((H.neighborFinset (σ x)).erase (f ⟨a₁, ha1_nex⟩).1).erase
      (f ⟨a₂, ha2_nex⟩).1).card = 1 := by
    rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hne_fa12.symm,
          (mem_neighborFinset H (σ x) _).mpr hH_adj_fa2⟩),
      Finset.card_erase_of_mem ((mem_neighborFinset H (σ x) _).mpr hH_adj_fa1),
      card_neighborFinset_eq_degree, hHdeg_sx]
  obtain ⟨z0, hz0_mem⟩ := Finset.card_pos.mp (by omega : 0 <
    (((H.neighborFinset (σ x)).erase (f ⟨a₁, ha1_nex⟩).1).erase (f ⟨a₂, ha2_nex⟩).1).card)
  have hz0_ne2 : z0 ≠ (f ⟨a₂, ha2_nex⟩).1 := (mem_erase.mp hz0_mem).1
  have hz0_ne1 : z0 ≠ (f ⟨a₁, ha1_nex⟩).1 := (mem_erase.mp (mem_erase.mp hz0_mem).2).1
  have hz0_adj : H.Adj (σ x) z0 := (mem_neighborFinset H (σ x) z0).mp
    (mem_erase.mp (mem_erase.mp hz0_mem).2).2
  have hz0_nesx : z0 ≠ σ x := fun h => H.loopless.irrefl (σ x) (h ▸ hz0_adj)
  -- Every neighbor of σ x in H is one of f(a₁), f(a₂), z0!
  have hH_nbr_iff : ∀ w : W, H.Adj (σ x) w ↔
      w = (f ⟨a₁, ha1_nex⟩).1 ∨ w = (f ⟨a₂, ha2_nex⟩).1 ∨ w = z0 := by
    intro w
    have hsub : ({(f ⟨a₁, ha1_nex⟩).1, (f ⟨a₂, ha2_nex⟩).1, z0} : Finset W) ⊆
        H.neighborFinset (σ x) := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rw [mem_neighborFinset]
      rcases ht with rfl | rfl | rfl
      · exact hH_adj_fa1
      · exact hH_adj_fa2
      · exact hz0_adj
    have hcard3 : ({(f ⟨a₁, ha1_nex⟩).1, (f ⟨a₂, ha2_nex⟩).1, z0} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hz0_ne2.symm]
      simp [hne_fa12, hz0_ne1.symm]
    have heq : H.neighborFinset (σ x) = {(f ⟨a₁, ha1_nex⟩).1, (f ⟨a₂, ha2_nex⟩).1, z0} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hHdeg_sx, hcard3])).symm
    rw [← mem_neighborFinset, heq]
    simp only [mem_insert, mem_singleton]
  -- Pull z0 back to v_z ∈ {y, b₁, b₂} via f.symm
  let uz : ({x}ᶜ : Set V) := f.symm ⟨z0, hz0_nesx⟩
  have hf_uz : (f uz).1 = z0 := by simp [uz]
  have huz_cases : uz.1 = y ∨ uz.1 = b₁ ∨ uz.1 = b₂ := by
    rcases hall6 uz.1 with h | h | h | h | h | h
    · exact absurd h uz.2
    · exact Or.inl h
    · exfalso; apply hz0_ne1; rw [← hf_uz]; exact congrArg Subtype.val (congrArg f (Subtype.ext h))
    · exfalso; apply hz0_ne2; rw [← hf_uz]; exact congrArg Subtype.val (congrArg f (Subtype.ext h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- Case split on whether G.Adj a₁ a₂!
  by_cases ha12_adj : G.Adj a₁ a₂
  · -- Case 1: G.Adj a₁ a₂ -> then {b₁, b₂} must also be adjacent (so {y, b₁, b₂} is a K₃!)
    -- Why? b₁ has degree 2, neighbor y, cannot be adjacent to x, a₁, a₂ (since a₁ already has
    -- neighbors x, a₂ and a₂ already has neighbors x, a₁)!
    have hb1_na1 : ¬ G.Adj a₁ b₁ := by
      intro h
      rcases adj_mem_pair_of_deg_two ha1_deg (fun heq => ha2_nex heq.symm)
        (SimpleGraph.Adj.symm hxa1) ha12_adj h with heq | heq
      · exact hb1_nex heq
      · exact Finset.disjoint_left.mp hdisj_xy ha2_Nx (heq ▸ hb1_Ny)
    have hb1_na2 : ¬ G.Adj a₂ b₁ := by
      intro h
      rcases adj_mem_pair_of_deg_two ha2_deg (fun heq => ha1_nex heq.symm)
        (SimpleGraph.Adj.symm hxa2) (SimpleGraph.Adj.symm ha12_adj) h with heq | heq
      · exact hb1_nex heq
      · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (heq ▸ hb1_Ny)
    have hb12_adj : G.Adj b₁ b₂ := by
      obtain ⟨w, hw_ney, hbw⟩ := exists_other_neighbor_of_deg_two hb1_deg (SimpleGraph.Adj.symm hyb1)
      rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (SimpleGraph.Adj.symm hbw) hb1_nx
      · exact absurd rfl hw_ney
      · exact absurd (SimpleGraph.Adj.symm hbw) hb1_na1
      · exact absurd (SimpleGraph.Adj.symm hbw) hb1_na2
      · exact absurd hbw (G.loopless.irrefl _)
      · exact hbw
    -- In G - x, {y, b₁, b₂} is a K₃, isolated from {a₁, a₂}!
    -- So we can swap y with uz.1 inside {y, b₁, b₂} (an automorphism τ of G - x!)
    -- sending y to uz.1 and fixing a₁, a₂!
    have hdisj_ab : ∀ u v : V, (u = a₁ ∨ u = a₂) → (v = y ∨ v = b₁ ∨ v = b₂) → ¬ G.Adj u v := by
      intro u v hu hv hadj
      rcases hu with rfl | rfl
      · rcases adj_mem_pair_of_deg_two ha1_deg (fun heq => ha2_nex heq.symm)
          (SimpleGraph.Adj.symm hxa1) ha12_adj hadj with rfl | rfl
        · rcases hv with h | h | h
          · exact hxy_ne h
          · exact hb1_nex h.symm
          · exact hb2_nex h.symm
        · rcases hv with h | h | h
          · rw [h, hdy] at ha2_deg; omega
          · exact Finset.disjoint_left.mp hdisj_xy ha2_Nx (h ▸ hb1_Ny)
          · exact Finset.disjoint_left.mp hdisj_xy ha2_Nx (h ▸ hb2_Ny)
      · rcases adj_mem_pair_of_deg_two ha2_deg (fun heq => ha1_nex heq.symm)
          (SimpleGraph.Adj.symm hxa2) (SimpleGraph.Adj.symm ha12_adj) hadj with rfl | rfl
        · rcases hv with h | h | h
          · exact hxy_ne h
          · exact hb1_nex h.symm
          · exact hb2_nex h.symm
        · rcases hv with h | h | h
          · rw [h, hdy] at ha1_deg; omega
          · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (h ▸ hb1_Ny)
          · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (h ▸ hb2_Ny)
    have hK3 : ∀ u v : V, (u = y ∨ u = b₁ ∨ u = b₂) → (v = y ∨ v = b₁ ∨ v = b₂) →
        u ≠ v → G.Adj u v := by
      intro u v hu hv hne
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hyb1
      · exact hyb2
      · exact SimpleGraph.Adj.symm hyb1
      · exact absurd rfl hne
      · exact hb12_adj
      · exact SimpleGraph.Adj.symm hyb2
      · exact SimpleGraph.Adj.symm hb12_adj
      · exact absurd rfl hne
    -- Build automorphism τ of G.induce {x}ᶜ swapping ⟨y, _⟩ and uz
    let y' : ({x}ᶜ : Set V) := ⟨y, hxy_ne.symm⟩
    let τ_eq : ({x}ᶜ : Set V) ≃ ({x}ᶜ : Set V) := Equiv.swap y' uz
    have hτ_adj : ∀ u v : ({x}ᶜ : Set V),
        (G.induce {x}ᶜ).Adj (τ_eq u) (τ_eq v) ↔ (G.induce {x}ᶜ).Adj u v := by
      intro u v
      -- Helper: any element of {x}ᶜ is either in {a₁, a₂} or in {y, b₁, b₂}
      have hpart : ∀ t : ({x}ᶜ : Set V),
          (t.1 = a₁ ∨ t.1 = a₂) ∨ (t.1 = y ∨ t.1 = b₁ ∨ t.1 = b₂) := by
        intro t
        rcases hall6 t.1 with h | h | h | h | h | h
        · exact absurd h t.2
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      -- τ_eq fixes {a₁, a₂} and preserves {y, b₁, b₂}
      have hfix_a : ∀ t : ({x}ᶜ : Set V), (t.1 = a₁ ∨ t.1 = a₂) → τ_eq t = t := by
        intro t ht
        apply Equiv.swap_apply_of_ne_of_ne
        · intro heq
          have h1 : t.1 = y := congrArg Subtype.val heq
          rcases ht with h | h
          · rw [h1] at h; rw [← h, hdy] at ha1_deg; omega
          · rw [h1] at h; rw [← h, hdy] at ha2_deg; omega
        · intro heq
          have h1 : t.1 = uz.1 := congrArg Subtype.val heq
          rcases ht with h | h <;> rcases huz_cases with hu | hu | hu
          · rw [h1, hu] at h; rw [← h, hdy] at ha1_deg; omega
          · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (h ▸ h1 ▸ hu ▸ hb1_Ny)
          · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (h ▸ h1 ▸ hu ▸ hb2_Ny)
          · rw [h1, hu] at h; rw [← h, hdy] at ha2_deg; omega
          · exact Finset.disjoint_left.mp hdisj_xy ha2_Nx (h ▸ h1 ▸ hu ▸ hb1_Ny)
          · exact Finset.disjoint_left.mp hdisj_xy ha2_Nx (h ▸ h1 ▸ hu ▸ hb2_Ny)
      have hpres_b : ∀ t : ({x}ᶜ : Set V), (t.1 = y ∨ t.1 = b₁ ∨ t.1 = b₂) →
          ((τ_eq t).1 = y ∨ (τ_eq t).1 = b₁ ∨ (τ_eq t).1 = b₂) := by
        intro t ht
        by_cases h1 : t = y'
        · rw [h1, Equiv.swap_apply_left]; exact huz_cases
        · by_cases h2 : t = uz
          · rw [h2, Equiv.swap_apply_right]; exact Or.inl rfl
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ht
      rcases hpart u with hu | hu <;> rcases hpart v with hv | hv
      · rw [hfix_a u hu, hfix_a v hv]
      · rw [hfix_a u hu]
        have h1 := hdisj_ab u.1 v.1 hu hv
        have h2 := hdisj_ab u.1 (τ_eq v).1 hu (hpres_b v hv)
        change G.Adj u.1 (τ_eq v).1 ↔ G.Adj u.1 v.1
        exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
      · rw [hfix_a v hv]
        have h1 := hdisj_ab v.1 u.1 hv hu
        have h2 := hdisj_ab v.1 (τ_eq u).1 hv (hpres_b u hu)
        change G.Adj (τ_eq u).1 v.1 ↔ G.Adj u.1 v.1
        exact ⟨fun h => absurd (SimpleGraph.Adj.symm h) h2,
               fun h => absurd (SimpleGraph.Adj.symm h) h1⟩
      · have hne_iff : (τ_eq u).1 ≠ (τ_eq v).1 ↔ u.1 ≠ v.1 := by
          constructor <;> intro h heq
          · exact h (congrArg Subtype.val (congrArg τ_eq (Subtype.ext heq)))
          · exact h (congrArg Subtype.val (τ_eq.injective (Subtype.ext heq)))
        change G.Adj (τ_eq u).1 (τ_eq v).1 ↔ G.Adj u.1 v.1
        constructor
        · intro hadj
          exact hK3 u.1 v.1 hu hv (hne_iff.mp (G.ne_of_adj hadj))
        · intro hadj
          exact hK3 (τ_eq u).1 (τ_eq v).1 (hpres_b u hu) (hpres_b v hv)
            (hne_iff.mpr (G.ne_of_adj hadj))
    let τ : G.induce {x}ᶜ ≃g G.induce {x}ᶜ := { toEquiv := τ_eq, map_rel_iff' := fun {a b} => hτ_adj a b }
    refine card_iso_extend_of_adj_equiv x (σ x) (τ.trans f) ?_
    intro u
    rw [hH_nbr_iff]
    -- Show G.Adj x u.1 ↔ u.1 = a₁ ∨ u.1 = a₂ ∨ u.1 = y
    have hGx_iff : G.Adj x u.1 ↔ u.1 = a₁ ∨ u.1 = a₂ ∨ u.1 = y := by
      constructor
      · intro hadj
        by_cases huy : u.1 = y
        · exact Or.inr (Or.inr huy)
        · have hm : u.1 ∈ Nx := mem_erase.mpr ⟨huy, (mem_neighborFinset G x u.1).mpr hadj⟩
          rw [hNx_eq, mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      · rintro (h | h | h) <;> rw [h]
        · exact hxa1
        · exact hxa2
        · exact hxy_adj
    rw [hGx_iff]
    have ha1_fix : τ ⟨a₁, ha1_nex⟩ = ⟨a₁, ha1_nex⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have h1 : a₁ = y := congrArg Subtype.val h; rw [h1, hdy] at ha1_deg; omega
      · intro h
        have h1 : a₁ = uz.1 := congrArg Subtype.val h
        rcases huz_cases with hu | hu | hu
        · rw [h1, hu, hdy] at ha1_deg; omega
        · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (h1 ▸ hu ▸ hb1_Ny)
        · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (h1 ▸ hu ▸ hb2_Ny)
    have ha2_fix : τ ⟨a₂, ha2_nex⟩ = ⟨a₂, ha2_nex⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have h1 : a₂ = y := congrArg Subtype.val h; rw [h1, hdy] at ha2_deg; omega
      · intro h
        have h1 : a₂ = uz.1 := congrArg Subtype.val h
        rcases huz_cases with hu | hu | hu
        · rw [h1, hu, hdy] at ha2_deg; omega
        · exact Finset.disjoint_left.mp hdisj_xy ha2_Nx (h1 ▸ hu ▸ hb1_Ny)
        · exact Finset.disjoint_left.mp hdisj_xy ha2_Nx (h1 ▸ hu ▸ hb2_Ny)
    have hτy : τ y' = uz := Equiv.swap_apply_left y' uz
    constructor
    · rintro (h | h | h)
      · left; have hu : u = ⟨a₁, ha1_nex⟩ := Subtype.ext h; simp [hu, ha1_fix]
      · right; left; have hu : u = ⟨a₂, ha2_nex⟩ := Subtype.ext h; simp [hu, ha2_fix]
      · right; right; have hu : u = y' := Subtype.ext h; simp [hu, hτy, hf_uz]
    · rintro (h | h | h)
      · left
        have heq : τ u = ⟨a₁, ha1_nex⟩ := f.injective (Subtype.ext h)
        have : u = ⟨a₁, ha1_nex⟩ := τ.injective (heq.trans ha1_fix.symm)
        exact congrArg Subtype.val this
      · right; left
        have heq : τ u = ⟨a₂, ha2_nex⟩ := f.injective (Subtype.ext h)
        have : u = ⟨a₂, ha2_nex⟩ := τ.injective (heq.trans ha2_fix.symm)
        exact congrArg Subtype.val this
      · right; right
        have heq : τ u = uz := f.injective (Subtype.ext (h.trans hf_uz.symm))
        have : u = y' := τ.injective (heq.trans hτy.symm)
        exact congrArg Subtype.val this
  · -- Case 2: ¬ G.Adj a₁ a₂ -> G is a 6-cycle with antipodal chord xy (triangle-free!).
    -- First show a₁'s second neighbor is in {b₁, b₂}, and a₂'s second neighbor is the OTHER of {b₁, b₂}!
    obtain ⟨w1, hw1_nex, ha1w1⟩ := exists_other_neighbor_of_deg_two ha1_deg (SimpleGraph.Adj.symm hxa1)
    have hw1_b : w1 = b₁ ∨ w1 = b₂ := by
      rcases hall6 w1 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hw1_nex
      · exact absurd (SimpleGraph.Adj.symm ha1w1) ha1_ny
      · exact absurd ha1w1 (G.loopless.irrefl _)
      · exact absurd ha1w1 ha12_adj
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨w2, hw2_nex, ha2w2⟩ := exists_other_neighbor_of_deg_two ha2_deg (SimpleGraph.Adj.symm hxa2)
    have hw2_b : w2 = b₁ ∨ w2 = b₂ := by
      rcases hall6 w2 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hw2_nex
      · exact absurd (SimpleGraph.Adj.symm ha2w2) ha2_ny
      · exact absurd (SimpleGraph.Adj.symm ha2w2) ha12_adj
      · exact absurd ha2w2 (G.loopless.irrefl _)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hw1_ne_w2 : w1 ≠ w2 := by
      intro heq
      subst heq
      -- Then w1 has neighbors y, a₁, a₂ -> degree ≥ 3, contradicting deg(w1) = 2!
      have hw1_deg : G.degree w1 = 2 := by
        rcases hw1_b with rfl | rfl
        · exact hb1_deg
        · exact hb2_deg
      have hyw1 : G.Adj w1 y := by
        rcases hw1_b with rfl | rfl
        · exact SimpleGraph.Adj.symm hyb1
        · exact SimpleGraph.Adj.symm hyb2
      have hne_ya1 : y ≠ a₁ := fun h => by rw [← h, hdy] at ha1_deg; omega
      rcases adj_mem_pair_of_deg_two hw1_deg hne_ya1 hyw1 (SimpleGraph.Adj.symm ha1w1) (SimpleGraph.Adj.symm ha2w2) with h | h
      · rw [h, hdy] at ha2_deg; omega
      · exact ha12 h.symm
    -- Show ¬ G.Adj b₁ b₂ (both b₁, b₂ already have neighbors y and one of a₁, a₂!)
    have hb12_nadj : ¬ G.Adj b₁ b₂ := by
      intro h
      rcases hw1_b with rfl | rfl
      · have hne : y ≠ a₁ := fun h => by rw [← h, hdy] at ha1_deg; omega
        rcases adj_mem_pair_of_deg_two hb1_deg hne (SimpleGraph.Adj.symm hyb1) (SimpleGraph.Adj.symm ha1w1) h with heq | heq
        · rw [heq, hdy] at hb2_deg; omega
        · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (heq ▸ hb2_Ny)
      · have hne : y ≠ a₁ := fun h => by rw [← h, hdy] at ha1_deg; omega
        rcases adj_mem_pair_of_deg_two hb2_deg hne (SimpleGraph.Adj.symm hyb2) (SimpleGraph.Adj.symm ha1w1) (SimpleGraph.Adj.symm h) with heq | heq
        · rw [heq, hdy] at hb1_deg; omega
        · exact Finset.disjoint_left.mp hdisj_xy ha1_Nx (heq ▸ hb1_Ny)
    -- Therefore G is completely triangle-free!
    have hG_tf : ∀ p q r : V, ¬ (G.Adj p q ∧ G.Adj q r ∧ G.Adj p r) := by
      -- Every edge of G goes between {x, b₁, b₂} and {y, a₁, a₂} (G is bipartite!)
      let color : V → Bool := fun v => v == x || v == b₁ || v == b₂
      have hcol_x : color x = true := by simp [color]
      have hcol_b1 : color b₁ = true := by simp [color]
      have hcol_b2 : color b₂ = true := by simp [color]
      have hcol_y : color y = false := by
        simp only [color, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨⟨hxy_ne.symm, fun h => by rw [← h, hdy] at hb1_deg; omega⟩,
          fun h => by rw [← h, hdy] at hb2_deg; omega⟩
      have hcol_a1 : color a₁ = false := by
        simp only [color, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨⟨ha1_nex, fun h => Finset.disjoint_left.mp hdisj_xy ha1_Nx (h ▸ hb1_Ny)⟩,
          fun h => Finset.disjoint_left.mp hdisj_xy ha1_Nx (h ▸ hb2_Ny)⟩
      have hcol_a2 : color a₂ = false := by
        simp only [color, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨⟨ha2_nex, fun h => Finset.disjoint_left.mp hdisj_xy ha2_Nx (h ▸ hb1_Ny)⟩,
          fun h => Finset.disjoint_left.mp hdisj_xy ha2_Nx (h ▸ hb2_Ny)⟩
      have hbip : ∀ u v : V, G.Adj u v → color u ≠ color v := by
        intro u v huv
        have htrue_false : ∀ {a b : V}, G.Adj a b → (a = x ∨ a = b₁ ∨ a = b₂) →
            (b = y ∨ b = a₁ ∨ b = a₂) := by
          intro a b hab ha
          rcases hall6 b with rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso
            rcases ha with rfl | rfl | rfl
            · exact G.loopless.irrefl _ hab
            · exact hb1_nx (SimpleGraph.Adj.symm hab)
            · exact hb2_nx (SimpleGraph.Adj.symm hab)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exfalso
            rcases ha with rfl | rfl | rfl
            · exact hb1_nx hab
            · exact G.loopless.irrefl _ hab
            · exact hb12_nadj (SimpleGraph.Adj.symm hab)
          · exfalso
            rcases ha with rfl | rfl | rfl
            · exact hb2_nx hab
            · exact hb12_nadj hab
            · exact G.loopless.irrefl _ hab
        have hfalse_true : ∀ {a b : V}, G.Adj a b → (a = y ∨ a = a₁ ∨ a = a₂) →
            (b = x ∨ b = b₁ ∨ b = b₂) := by
          intro a b hab ha
          rcases hall6 b with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso
            rcases ha with rfl | rfl | rfl
            · exact G.loopless.irrefl _ hab
            · exact ha1_ny (SimpleGraph.Adj.symm hab)
            · exact ha2_ny (SimpleGraph.Adj.symm hab)
          · exfalso
            rcases ha with rfl | rfl | rfl
            · exact ha1_ny hab
            · exact G.loopless.irrefl _ hab
            · exact ha12_adj (SimpleGraph.Adj.symm hab)
          · exfalso
            rcases ha with rfl | rfl | rfl
            · exact ha2_ny hab
            · exact ha12_adj hab
            · exact G.loopless.irrefl _ hab
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hall6 u with hu | hu | hu | hu | hu | hu
        · rw [hu] at huv ⊢
          rcases htrue_false huv (Or.inl rfl) with hv | hv | hv <;>
            rw [hv, hcol_x] <;> simp only [hcol_y, hcol_a1, hcol_a2] <;> decide
        · rw [hu] at huv ⊢
          rcases hfalse_true huv (Or.inl rfl) with hv | hv | hv <;>
            rw [hv, hcol_y] <;> simp only [hcol_x, hcol_b1, hcol_b2] <;> decide
        · rw [hu] at huv ⊢
          rcases hfalse_true huv (Or.inr (Or.inl rfl)) with hv | hv | hv <;>
            rw [hv, hcol_a1] <;> simp only [hcol_x, hcol_b1, hcol_b2] <;> decide
        · rw [hu] at huv ⊢
          rcases hfalse_true huv (Or.inr (Or.inr rfl)) with hv | hv | hv <;>
            rw [hv, hcol_a2] <;> simp only [hcol_x, hcol_b1, hcol_b2] <;> decide
        · rw [hu] at huv ⊢
          rcases htrue_false huv (Or.inr (Or.inl rfl)) with hv | hv | hv <;>
            rw [hv, hcol_b1] <;> simp only [hcol_y, hcol_a1, hcol_a2] <;> decide
        · rw [hu] at huv ⊢
          rcases htrue_false huv (Or.inr (Or.inr rfl)) with hv | hv | hv <;>
            rw [hv, hcol_b2] <;> simp only [hcol_y, hcol_a1, hcol_a2] <;> decide
      rintro p q r ⟨hpq, hqr, hpr⟩
      have h1 := hbip p q hpq
      have h2 := hbip q r hqr
      have h3 := hbip p r hpr
      cases hp : color p <;> cases hq : color q <;> cases hr : color r
      all_goals (
        try rw [hp, hq] at h1
        try rw [hq, hr] at h2
        try rw [hp, hr] at h3
        first | exact h1 rfl | exact h2 rfl | exact h3 rfl)
    -- By triangle-free transfer, H is also triangle-free!
    have hH_tf : ∀ p q r : W, ¬ (H.Adj p q ∧ H.Adj q r ∧ H.Adj p r) :=
      triangle_free_transfer (by omega) σ hc hG_tf
    -- Therefore uz CANNOT be b₁ or b₂ (each is adjacent in G - x to a₁ or a₂, which would
    -- create a triangle {σ x, f(a_i), z0} in H!). Hence uz.1 = y!
    have huz_y : uz.1 = y := by
      rcases huz_cases with hy | hb1 | hb2
      · exact hy
      · exfalso
        rcases hw1_b with h1 | h2
        · have hadjG : (G.induce {x}ᶜ).Adj ⟨a₁, ha1_nex⟩ uz := by
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
            rw [hb1, ← h1]; exact ha1w1
          have hadjH : H.Adj (f ⟨a₁, ha1_nex⟩).1 z0 := by
            rw [← hf_uz]; exact f.map_rel_iff.mpr hadjG
          exact hH_tf (σ x) (f ⟨a₁, ha1_nex⟩).1 z0 ⟨hH_adj_fa1, hadjH, hz0_adj⟩
        · have hw2_b1 : w2 = b₁ := by rcases hw2_b with h | h; exact h; exact absurd (h2.trans h.symm) hw1_ne_w2
          have hadjG : (G.induce {x}ᶜ).Adj ⟨a₂, ha2_nex⟩ uz := by
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
            rw [hb1, ← hw2_b1]; exact ha2w2
          have hadjH : H.Adj (f ⟨a₂, ha2_nex⟩).1 z0 := by
            rw [← hf_uz]; exact f.map_rel_iff.mpr hadjG
          exact hH_tf (σ x) (f ⟨a₂, ha2_nex⟩).1 z0 ⟨hH_adj_fa2, hadjH, hz0_adj⟩
      · exfalso
        rcases hw1_b with h1 | h2
        · have hw2_b2 : w2 = b₂ := by rcases hw2_b with h | h; exact absurd (h1.trans h.symm) hw1_ne_w2; exact h
          have hadjG : (G.induce {x}ᶜ).Adj ⟨a₂, ha2_nex⟩ uz := by
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
            rw [hb2, ← hw2_b2]; exact ha2w2
          have hadjH : H.Adj (f ⟨a₂, ha2_nex⟩).1 z0 := by
            rw [← hf_uz]; exact f.map_rel_iff.mpr hadjG
          exact hH_tf (σ x) (f ⟨a₂, ha2_nex⟩).1 z0 ⟨hH_adj_fa2, hadjH, hz0_adj⟩
        · have hadjG : (G.induce {x}ᶜ).Adj ⟨a₁, ha1_nex⟩ uz := by
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
            rw [hb2, ← h2]; exact ha1w1
          have hadjH : H.Adj (f ⟨a₁, ha1_nex⟩).1 z0 := by
            rw [← hf_uz]; exact f.map_rel_iff.mpr hadjG
          exact hH_tf (σ x) (f ⟨a₁, ha1_nex⟩).1 z0 ⟨hH_adj_fa1, hadjH, hz0_adj⟩
    -- Since uz = ⟨y, _⟩, f directly extends to G ≃g H!
    refine card_iso_extend_of_adj_equiv x (σ x) f ?_
    intro u
    rw [hH_nbr_iff]
    have hGx_iff : G.Adj x u.1 ↔ u.1 = a₁ ∨ u.1 = a₂ ∨ u.1 = y := by
      constructor
      · intro hadj
        by_cases huy : u.1 = y
        · exact Or.inr (Or.inr huy)
        · have hm : u.1 ∈ Nx := mem_erase.mpr ⟨huy, (mem_neighborFinset G x u.1).mpr hadj⟩
          rw [hNx_eq, mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      · rintro (h | h | h) <;> rw [h]
        · exact hxa1
        · exact hxa2
        · exact hxy_adj
    rw [hGx_iff]
    have huz_eq : uz = ⟨y, hxy_ne.symm⟩ := Subtype.ext huz_y
    constructor
    · rintro (h | h | h)
      · left; exact congrArg Subtype.val (congrArg f (Subtype.ext h))
      · right; left; exact congrArg Subtype.val (congrArg f (Subtype.ext h))
      · right; right
        have hu : u = uz := Subtype.ext (h.trans huz_y.symm)
        rw [hu, hf_uz]
    · rintro (h | h | h)
      · left; exact congrArg Subtype.val (f.injective (Subtype.ext h))
      · right; left; exact congrArg Subtype.val (f.injective (Subtype.ext h))
      · right; right
        have hu : u = uz := f.injective (Subtype.ext (h.trans hf_uz.symm))
        rw [hu, huz_y]

end Helpers

/-- Separable consecutive bidegreed graphs (`|V| ≥ 7`, `2 ≤ d`, `2d + 2 ≤ |V|`)
having a cut-vertex. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 7 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ),
      2 ≤ d → 2 * d + 2 ≤ Fintype.card V →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, G.degree v = d ∨ G.degree v = d + 1) →
      (∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = d + 1) →
      (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w ∧ G.degree w = d) →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d)).card →
      Even (Fintype.card V * d + (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card) →
      (∃ v : V, ¬ (G.induce {v}ᶜ).Connected) →
      Nonempty (G ≃g H)

/-- `2`-connected consecutive bidegreed graphs (`|V| ≥ 7`, `2 ≤ d`, `2d + 2 ≤ |V|`). -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 7 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ),
      2 ≤ d → 2 * d + 2 ≤ Fintype.card V →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, G.degree v = d ∨ G.degree v = d + 1) →
      (∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = d + 1) →
      (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w ∧ G.degree w = d) →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d)).card →
      Even (Fintype.card V * d + (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card) →
      (∀ v : V, (G.induce {v}ᶜ).Connected) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1.H1 := by
  intro h1 h2
  have solve_normalized :
      ∀ {V W : Type} [Fintype V] [Fintype W]
        (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ)
        (hconn : G.Connected) (hcconn : Gᶜ.Connected) (hh : Hypomorphic G H)
        (hall : ∀ v : V, G.degree v = d ∨ G.degree v = d + 1)
        (hdom : ∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = d + 1)
        (hcodom : ∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w ∧ G.degree w = d)
        (hhi2 : 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card)
        (hlo2 : 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = d)).card)
        (heven : Even (Fintype.card V * d + (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card))
        (hd_le : 2 * d + 2 ≤ Fintype.card V),
        Nonempty (G ≃g H) := by
    intro V W _ _ hV G H d hconn hcconn hh hall hdom hcodom hhi2 hlo2 heven hd_le
    have hd_ge1 : 1 ≤ d := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v : V => G.degree v = d)).card)
      have hdv : G.degree v = d := (mem_filter.mp hv).2
      have hpos := deg_ge_one_of_connected (by omega) hconn v
      omega
    by_cases hd1 : d = 1
    · subst hd1
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v : V => G.degree v = 1)).card)
      exact reconstruct_d_eq_one hV G H hconn hh hall ⟨v, (mem_filter.mp hv).2⟩
    · have hd2 : 2 ≤ d := by omega
      have hV6_ge : 6 ≤ Fintype.card V := by omega
      by_cases hV6 : Fintype.card V = 6
      · have hd_eq2 : d = 2 := by omega
        subst hd_eq2
        -- On n = 6, d = 2, |S_hi| is even and 2 ≤ |S_hi| ≤ 4, so |S_hi| = 2 or |S_hi| = 4
        have hsum_hi_lo : (Finset.univ.filter (fun v : V => G.degree v = 3)).card +
            (Finset.univ.filter (fun v : V => G.degree v = 2)).card = 6 := by
          have hdisj : Disjoint (Finset.univ.filter (fun v : V => G.degree v = 3))
              (Finset.univ.filter (fun v : V => G.degree v = 2)) := by
            refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hunion : Finset.univ.filter (fun v : V => G.degree v = 3) ∪
              Finset.univ.filter (fun v : V => G.degree v = 2) = Finset.univ := by
            ext v; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
            rcases hall v with h | h <;> [exact Or.inr h; exact Or.inl h]
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hV6]
        have hhi2' : 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 3)).card := hhi2
        have hlo2' : 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 2)).card := hlo2
        obtain ⟨k, hk⟩ := heven
        rw [hV6] at hk
        change 6 * 2 + (Finset.univ.filter (fun v : V => G.degree v = 3)).card = k + k at hk
        have hhi_cases : (Finset.univ.filter (fun v : V => G.degree v = 3)).card = 2 ∨
            (Finset.univ.filter (fun v : V => G.degree v = 3)).card = 4 := by omega
        rcases hhi_cases with hhi_2 | hhi_4
        · exact reconstruct_n6_d2_hi2 hV6 G H hh hall hdom hhi_2
        · -- Complement has d' = 2 and |S_hi(Gᶜ)| = |S_lo(G)| = 2!
          have hcompl : ∀ (K : SimpleGraph V), K = Gᶜ → Nonempty (K ≃g Hᶜ) := by
            intro K hK
            have hdegK : ∀ v : V, K.degree v + G.degree v + 1 = Fintype.card V := by
              intro v; subst hK; convert card_deg_compl G v
            have hcdeg : ∀ v : V, K.degree v = 2 ∨ K.degree v = 3 := by
              intro v; have hc := hdegK v; rcases hall v with h | h <;> omega
            have hcdom : ∀ v : V, ∃ u : V, K.Adj v u ∧ K.degree u = 3 := by
              intro v
              obtain ⟨w, hne, hnadj, hdw⟩ := hcodom v
              have hc := hdegK w
              refine ⟨w, ?_, by omega⟩
              rw [hK]; exact ⟨hne.symm, hnadj⟩
            have hchi2 : (Finset.univ.filter (fun v : V => K.degree v = 3)).card = 2 := by
              have heq : Finset.univ.filter (fun v : V => K.degree v = 3) =
                  Finset.univ.filter (fun v : V => G.degree v = 2) := by
                ext v
                simp only [mem_filter, mem_univ, true_and]
                have hc := hdegK v
                omega
              rw [heq]; omega
            have hhh : Hypomorphic K Hᶜ := by rw [hK]; exact complement_hypomorphic hh
            exact reconstruct_n6_d2_hi2 hV6 K Hᶜ hhh hcdeg hcdom hchi2
          obtain ⟨f⟩ := hcompl Gᶜ rfl
          exact ⟨complement_iso f⟩
      · have hV7 : 7 ≤ Fintype.card V := by omega
        by_cases hsep : ∃ v : V, ¬ (G.induce {v}ᶜ).Connected
        · exact h1 hV7 G H d hd2 hd_le hconn hcconn hh hall hdom hcodom hhi2 hlo2 heven hsep
        · push Not at hsep
          exact h2 hV7 G H d hd2 hd_le hconn hcconn hh hall hdom hcodom hhi2 hlo2 heven hsep
  intro V W _ _ hV G H hirreg hconn hcconn hh hmixed hdeg2
  obtain ⟨d, hall, hdom, hcodom, hhi2, hlo2, heven⟩ :=
    bidegreed_consecutive_structure hV G hirreg hmixed hdeg2
  by_cases hd_le : 2 * d + 2 ≤ Fintype.card V
  · exact solve_normalized hV G H d hconn hcconn hh hall hdom hcodom hhi2 hlo2 heven hd_le
  · -- Apply complement duality via abstract K = Gᶜ to avoid Fintype instance mismatch
    have hcompl : ∀ (K : SimpleGraph V), K = Gᶜ → Nonempty (K ≃g Hᶜ) := by
      intro K hK
      have hdegK : ∀ v : V, K.degree v + G.degree v + 1 = Fintype.card V := by
        intro v; subst hK; convert card_deg_compl G v
      have hKconn : K.Connected := by rwa [hK]
      have hKcc : Kᶜ.Connected := by rw [hK]; simpa only [compl_compl] using hconn
      have hd_upper : d + 3 ≤ Fintype.card V := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp
          (by omega : 0 < (Finset.univ.filter (fun v : V => G.degree v = d + 1)).card)
        have hdv : G.degree v = d + 1 := (mem_filter.mp hv).2
        have hpos := deg_ge_one_of_connected (by omega) hKconn v
        have hc := hdegK v
        omega
      set d' := Fintype.card V - 2 - d
      have hd'_le : 2 * d' + 2 ≤ Fintype.card V := by omega
      have hall' : ∀ v : V, K.degree v = d' ∨ K.degree v = d' + 1 := by
        intro v; have hc := hdegK v; rcases hall v with h | h <;> omega
      have hdom' : ∀ v : V, ∃ u : V, K.Adj v u ∧ K.degree u = d' + 1 := by
        intro v
        obtain ⟨w, hne, hnadj, hdw⟩ := hcodom v
        have hc := hdegK w
        refine ⟨w, ?_, by omega⟩
        rw [hK]; exact ⟨hne.symm, hnadj⟩
      have hcodom' : ∀ v : V, ∃ w : V, w ≠ v ∧ ¬ K.Adj v w ∧ K.degree w = d' := by
        intro v
        obtain ⟨u, hadj, hdu⟩ := hdom v
        have hc := hdegK u
        refine ⟨u, (G.ne_of_adj hadj).symm, ?_, by omega⟩
        rw [hK]; exact fun hc' => hc'.2 hadj
      have hhi_eq : Finset.univ.filter (fun v : V => K.degree v = d' + 1) =
          Finset.univ.filter (fun v : V => G.degree v = d) := by
        ext v; simp only [mem_filter, mem_univ, true_and]; have hc := hdegK v; omega
      have hlo_eq : Finset.univ.filter (fun v : V => K.degree v = d') =
          Finset.univ.filter (fun v : V => G.degree v = d + 1) := by
        ext v; simp only [mem_filter, mem_univ, true_and]; have hc := hdegK v; omega
      have hhi2' : 2 ≤ (Finset.univ.filter (fun v : V => K.degree v = d' + 1)).card := by
        rw [hhi_eq]; exact hlo2
      have hlo2' : 2 ≤ (Finset.univ.filter (fun v : V => K.degree v = d')).card := by
        rw [hlo_eq]; exact hhi2
      have heven' : Even (Fintype.card V * d' +
          (Finset.univ.filter (fun v : V => K.degree v = d' + 1)).card) := by
        have hsum : ∑ v : V, K.degree v =
            Fintype.card V * d' + (Finset.univ.filter (fun v : V => K.degree v = d' + 1)).card := by
          have hterm : ∀ v : V, K.degree v = d' + if K.degree v = d' + 1 then 1 else 0 := by
            intro v; rcases hall' v with h | h <;> simp [h]
          calc
            ∑ v : V, K.degree v
                = ∑ v : V, (d' + if K.degree v = d' + 1 then 1 else 0) :=
                  Finset.sum_congr rfl fun v _ => hterm v
            _ = (∑ _v : V, d') + ∑ v : V, (if K.degree v = d' + 1 then 1 else 0) :=
                  Finset.sum_add_distrib
            _ = Fintype.card V * d' +
                  (Finset.univ.filter (fun v : V => K.degree v = d' + 1)).card := by
                  simp [Finset.sum_const, Finset.sum_boole]
        rw [← hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
        exact even_two_mul _
      have hhh : Hypomorphic K Hᶜ := by rw [hK]; exact complement_hypomorphic hh
      exact solve_normalized hV K Hᶜ d' hKconn hKcc hhh
        hall' hdom' hcodom' hhi2' hlo2' heven' hd'_le
    obtain ⟨f⟩ := hcompl Gᶜ rfl
    exact ⟨complement_iso f⟩

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1
