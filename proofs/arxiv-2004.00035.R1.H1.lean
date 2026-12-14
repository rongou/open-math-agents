import OMAReductions.R_arxiv_2004_00035_R1

namespace OMA.P_arxiv_2004_00035_R1_H1

open OMA.S_arxiv_2004_00035 Finset

/-! ## Step 1: Handshake helper and minimum-degree induced subgraph -/

private lemma twice_card_edges_eq_sum_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : V, (Finset.univ.filter (G.Adj v)).card := by
  have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborSet]

private lemma sum_deg_erase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (hv : v ∈ S) :
    (∑ u ∈ S.erase v, ((S.erase v).filter (G.Adj u)).card) +
      2 * (S.filter (G.Adj v)).card =
    ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  have hS : ∑ u ∈ S, (S.filter (G.Adj u)).card =
      (S.filter (G.Adj v)).card + ∑ u ∈ S.erase v, (S.filter (G.Adj u)).card := by
    rw [← Finset.add_sum_erase S (fun u => (S.filter (G.Adj u)).card) hv]
  have hstep : ∀ u ∈ S.erase v,
      (S.filter (G.Adj u)).card =
        ((S.erase v).filter (G.Adj u)).card + if G.Adj u v then 1 else 0 := by
    intro u _
    have hsplit : S.filter (G.Adj u) =
        if G.Adj u v then insert v ((S.erase v).filter (G.Adj u))
        else (S.erase v).filter (G.Adj u) := by
      split_ifs with huv
      · ext w
        simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨hwS, huw⟩
          by_cases hwv : w = v
          · left; exact hwv
          · right; exact ⟨⟨hwv, hwS⟩, huw⟩
        · rintro (rfl | ⟨⟨_, hwS⟩, huw⟩)
          · exact ⟨hv, huv⟩
          · exact ⟨hwS, huw⟩
      · ext w
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hwS, huw⟩
          exact ⟨⟨fun h => huv (h ▸ huw), hwS⟩, huw⟩
        · rintro ⟨⟨_, hwS⟩, huw⟩
          exact ⟨hwS, huw⟩
    rw [hsplit]
    split_ifs with huv
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  have hsum_adj : (∑ u ∈ S.erase v, if G.Adj u v then 1 else 0) = (S.filter (G.Adj v)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, huS⟩, huv⟩; exact ⟨huS, (G.adj_comm _ _).mp huv⟩
    · rintro ⟨huS, hvu⟩; exact ⟨⟨(G.ne_of_adj hvu).symm, huS⟩, (G.adj_comm _ _).mp hvu⟩
  have hsum_eq : ∑ u ∈ S.erase v, (S.filter (G.Adj u)).card =
      (∑ u ∈ S.erase v, ((S.erase v).filter (G.Adj u)).card) + (S.filter (G.Adj v)).card := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hsum_adj]
  omega

private lemma exists_min_deg_sub {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D)
    (havg : (D : ℚ) ≤ avgDegree G) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, D ≤ 2 * (S.filter (G.Adj v)).card := by
  have hcard_pos : 0 < Fintype.card V := by
    by_contra! h0
    have hV0 : Nat.card V = 0 := by rw [Nat.card_eq_fintype_card]; omega
    unfold avgDegree at havg
    rw [hV0] at havg
    simp only [Nat.cast_zero, div_zero] at havg
    have : (1 : ℚ) ≤ D := by exact_mod_cast hD
    linarith
  have huniv_good : D * (Finset.univ : Finset V).card ≤
      ∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card := by
    unfold avgDegree at havg
    rw [Nat.card_eq_fintype_card] at havg
    have hpos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hcard_pos
    have hmul : (D : ℚ) * (Fintype.card V : ℚ) ≤ 2 * (G.edgeSet.ncard : ℚ) :=
      (le_div_iff₀ hpos).mp havg
    have hnat : D * Fintype.card V ≤ 2 * G.edgeSet.ncard := by exact_mod_cast hmul
    rw [twice_card_edges_eq_sum_deg G] at hnat
    simpa [Finset.card_univ] using hnat
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset V, S.card = k ∧ S.Nonempty ∧ D * S.card ≤ ∑ v ∈ S, (S.filter (G.Adj v)).card
  have hex : ∃ k, P k := ⟨Fintype.card V, Finset.univ, Finset.card_univ,
    Finset.card_pos.mp (by simpa using hcard_pos), huniv_good⟩
  let k0 := Nat.find hex
  obtain ⟨S, hScard, hSne, hSgood⟩ := Nat.find_spec hex
  refine ⟨S, hSne, fun v hv => ?_⟩
  by_contra! hlt
  let S' := S.erase v
  have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
  have hsum := sum_deg_erase G S v hv
  have hS'good : D * S'.card < ∑ u ∈ S', (S'.filter (G.Adj u)).card := by
    have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hmul : D * S.card = D * S'.card + D := by
      rw [hS'card]; have : S.card = (S.card - 1) + 1 := by omega
      nth_rw 1 [this]; ring
    change D * S'.card < ∑ u ∈ S.erase v, ((S.erase v).filter (G.Adj u)).card
    omega
  have hS'ne : S'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hS'good
  have hmin := Nat.find_min hex (show S'.card < k0 by
    have := Finset.card_pos.mpr hSne; omega)
  exact hmin ⟨S', rfl, hS'ne, le_of_lt hS'good⟩

/-! ## Step 2: BFS layers and elementary Chebyshev subsampling -/

private lemma chebyshev_zero_hit {Z : Type*} [Fintype Z] [DecidableEq Z]
    (M : ℕ) (hM : 1 ≤ M) (S : Finset Z) (r : ℕ)
    (hmu1 : 2 * r * M ≤ S.card) (hmu2 : 8 * M ≤ S.card) :
    Fintype.card (Z → Fin M) ≤
      2 * (Finset.univ.filter fun φ : Z → Fin M =>
        r ≤ (S.filter fun z => (φ z : ℕ) = 0).card).card := by
  have : NeZero M := ⟨by omega⟩
  let N : ℕ := Fintype.card (Z → Fin M)
  have hN_eq : N = M ^ Fintype.card Z := by simp [N, Fintype.card_fin]
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  let ind (z : Z) (φ : Z → Fin M) : ℚ := if (φ z : ℕ) = 0 then (M : ℚ) - 1 else -1
  have hinner1 : ∑ c : Fin M, (if (c : ℕ) = 0 then (M : ℚ) - 1 else -1) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M))]
    have hrest : ∑ c ∈ Finset.univ.erase (0 : Fin M), (if (c : ℕ) = 0 then (M : ℚ) - 1 else -1) =
        ∑ _c ∈ Finset.univ.erase (0 : Fin M), (-1 : ℚ) :=
      Finset.sum_congr rfl fun c hc => by
        have hne : (c : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
        simp [hne]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
    simp only [Fin.val_zero, ↓reduceIte, this]
    ring
  have hsum_ind : ∀ z : Z, ∑ φ : Z → Fin M, ind z φ = 0 := by
    intro z
    let e : (Z → Fin M) ≃ Fin M × ({w : Z // w ≠ z} → Fin M) :=
      { toFun := fun φ => (φ z, fun w => φ w.1)
        invFun := fun p w => if h : w = z then p.1 else p.2 ⟨w, h⟩
        left_inv := fun φ => by ext w; by_cases h : w = z <;> simp [h]
        right_inv := fun ⟨c, g⟩ => by
          apply Prod.ext
          · simp
          · ext w; simp [w.2] }
    dsimp only [ind]
    rw [Fintype.sum_equiv e
      (fun φ => if (φ z : ℕ) = 0 then (M : ℚ) - 1 else -1)
      (fun p => if (p.1 : ℕ) = 0 then (M : ℚ) - 1 else -1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hinner1]
    exact Finset.sum_const_zero
  have hsum_sq : ∀ z : Z, ∑ φ : Z → Fin M, (ind z φ) ^ 2 = ((M : ℚ) - 1) * (N : ℚ) := by
    intro z
    let e : (Z → Fin M) ≃ Fin M × ({w : Z // w ≠ z} → Fin M) :=
      { toFun := fun φ => (φ z, fun w => φ w.1)
        invFun := fun p w => if h : w = z then p.1 else p.2 ⟨w, h⟩
        left_inv := fun φ => by ext w; by_cases h : w = z <;> simp [h]
        right_inv := fun ⟨c, g⟩ => by
          apply Prod.ext
          · simp
          · ext w; simp [w.2] }
    dsimp only [ind]
    rw [Fintype.sum_equiv e
      (fun φ => (if (φ z : ℕ) = 0 then (M : ℚ) - 1 else -1) ^ 2)
      (fun p => (if (p.1 : ℕ) = 0 then (M : ℚ) - 1 else -1) ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∑ c : Fin M, (if (c : ℕ) = 0 then (M : ℚ) - 1 else -1) ^ 2 =
        ((M : ℚ) - 1) * (M : ℚ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M))]
      have hrest : ∑ c ∈ Finset.univ.erase (0 : Fin M), (if (c : ℕ) = 0 then (M : ℚ) - 1 else -1) ^ 2 =
          ∑ _c ∈ Finset.univ.erase (0 : Fin M), (1 : ℚ) :=
        Finset.sum_congr rfl fun c hc => by
          have hne : (c : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
          simp [hne]
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
      simp only [Fin.val_zero, ↓reduceIte, this]
      ring
    have hcard_rest : Fintype.card ({w : Z // w ≠ z} → Fin M) * M = N := by
      have := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at this
      exact this.symm
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcast : (Fintype.card ({w : Z // w ≠ z} → Fin M) : ℚ) * (M : ℚ) = (N : ℚ) := by
      exact_mod_cast hcard_rest
    calc
      (Fintype.card ({w : Z // w ≠ z} → Fin M) : ℚ) * (((M : ℚ) - 1) * (M : ℚ))
          = ((M : ℚ) - 1) * ((Fintype.card ({w : Z // w ≠ z} → Fin M) : ℚ) * (M : ℚ)) := by ring
      _ = ((M : ℚ) - 1) * (N : ℚ) := by rw [hcast]
  have hsum_cross : ∀ z₁ z₂ : Z, z₁ ≠ z₂ → ∑ φ : Z → Fin M, ind z₁ φ * ind z₂ φ = 0 := by
    intro z₁ z₂ hne
    let e : (Z → Fin M) ≃ Fin M × (Fin M × ({w : Z // w ≠ z₁ ∧ w ≠ z₂} → Fin M)) :=
      { toFun := fun φ => (φ z₁, φ z₂, fun w => φ w.1)
        invFun := fun p w =>
          if h1 : w = z₁ then p.1
          else if h2 : w = z₂ then p.2.1
          else p.2.2 ⟨w, h1, h2⟩
        left_inv := fun φ => by ext w; by_cases h1 : w = z₁ <;> by_cases h2 : w = z₂ <;> simp [h1, h2, hne.symm]
        right_inv := fun ⟨c1, c2, g⟩ => by
          apply Prod.ext
          · simp
          · apply Prod.ext
            · simp [hne.symm]
            · ext w; simp [w.2.1, w.2.2] }
    dsimp only [ind]
    rw [Fintype.sum_equiv e
      (fun φ => (if (φ z₁ : ℕ) = 0 then (M : ℚ) - 1 else -1) *
                (if (φ z₂ : ℕ) = 0 then (M : ℚ) - 1 else -1))
      (fun p => (if (p.1 : ℕ) = 0 then (M : ℚ) - 1 else -1) *
                (if (p.2.1 : ℕ) = 0 then (M : ℚ) - 1 else -1)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hpull : ∀ a : Fin M, ∑ p : Fin M × ({w : Z // w ≠ z₁ ∧ w ≠ z₂} → Fin M),
        (if (a : ℕ) = 0 then (M : ℚ) - 1 else -1) *
        (if (p.1 : ℕ) = 0 then (M : ℚ) - 1 else -1) = 0 := by
      intro a
      rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hinner1]
      rw [Finset.sum_const_zero, mul_zero]
    simp_rw [hpull, Finset.sum_const_zero]
  -- Variance identity: sum_φ (M * X(φ) - |S|)^2 = |S| * (M - 1) * N
  have hvar : ∑ φ : Z → Fin M,
      ((M : ℚ) * ((S.filter fun z => (φ z : ℕ) = 0).card : ℚ) - (S.card : ℚ)) ^ 2 =
      (S.card : ℚ) * ((M : ℚ) - 1) * (N : ℚ) := by
    have hpoint : ∀ φ : Z → Fin M,
        (M : ℚ) * ((S.filter fun z => (φ z : ℕ) = 0).card : ℚ) - (S.card : ℚ) =
        ∑ z ∈ S, ind z φ := by
      intro φ
      have hcard : ((S.filter fun z => (φ z : ℕ) = 0).card : ℚ) =
          ∑ z ∈ S, if (φ z : ℕ) = 0 then (1 : ℚ) else 0 := by
        rw [Finset.sum_boole]
      have hScard : (S.card : ℚ) = ∑ _z ∈ S, (1 : ℚ) := by simp
      rw [hcard, hScard, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold ind
      split_ifs <;> ring
    simp_rw [hpoint, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ z₁ ∈ S, ∑ φ : Z → Fin M, ∑ z₂ ∈ S, ind z₁ φ * ind z₂ φ
          = ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ φ : Z → Fin M, ind z₁ φ * ind z₂ φ := by
              refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
      _ = ∑ z₁ ∈ S, ((M : ℚ) - 1) * (N : ℚ) := by
              refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
              rw [Finset.sum_eq_single z₁]
              · simp_rw [← sq]; exact hsum_sq z₁
              · intro z₂ _ hne; exact hsum_cross z₁ z₂ hne.symm
              · intro hnot; exact absurd hz₁ hnot
      _ = (S.card : ℚ) * ((M : ℚ) - 1) * (N : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
  let bad := Finset.univ.filter fun φ : Z → Fin M =>
    (S.filter fun z => (φ z : ℕ) = 0).card < r
  let good := Finset.univ.filter fun φ : Z → Fin M =>
    r ≤ (S.filter fun z => (φ z : ℕ) = 0).card
  have hbad_lb : (bad.card : ℚ) * ((S.card : ℚ) / 2) ^ 2 ≤
      (S.card : ℚ) * ((M : ℚ) - 1) * (N : ℚ) := by
    rw [← hvar]
    calc
      (bad.card : ℚ) * ((S.card : ℚ) / 2) ^ 2
          = ∑ _φ ∈ bad, ((S.card : ℚ) / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ φ ∈ bad, ((M : ℚ) * ((S.filter fun z => (φ z : ℕ) = 0).card : ℚ) - (S.card : ℚ)) ^ 2 := by
            refine Finset.sum_le_sum fun φ hφ => ?_
            have hlt : (S.filter fun z => (φ z : ℕ) = 0).card < r := (Finset.mem_filter.mp hφ).2
            have h1 : (M : ℚ) * ((S.filter fun z => (φ z : ℕ) = 0).card : ℚ) ≤ (S.card : ℚ) / 2 := by
              have hnat : 2 * (M * (S.filter fun z => (φ z : ℕ) = 0).card) ≤ S.card := by
                have hle_r : (S.filter fun z => (φ z : ℕ) = 0).card ≤ r := le_of_lt hlt
                nlinarith only [hle_r, hmu1]
              have hq : (2 : ℚ) * ((M : ℚ) * ((S.filter fun z => (φ z : ℕ) = 0).card : ℚ)) ≤ (S.card : ℚ) := by
                exact_mod_cast hnat
              linarith
            have hSnn : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
            nlinarith only [h1, hSnn]
      _ ≤ ∑ φ : Z → Fin M, ((M : ℚ) * ((S.filter fun z => (φ z : ℕ) = 0).card : ℚ) - (S.card : ℚ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hbad_le : 2 * bad.card ≤ N := by
    have hSpos : (0 : ℚ) < (S.card : ℚ) := by
      have : 0 < S.card := by omega
      exact_mod_cast this
    have h8M : 8 * (M : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hmu2
    have hq : 2 * (bad.card : ℚ) ≤ (N : ℚ) := by
      have h1 : (bad.card : ℚ) * (S.card : ℚ) ^ 2 ≤ 4 * (S.card : ℚ) * ((M : ℚ) - 1) * (N : ℚ) := by
        nlinarith only [hbad_lb]
      have h2 : (bad.card : ℚ) * (S.card : ℚ) ≤ 4 * ((M : ℚ) - 1) * (N : ℚ) := by
        nlinarith only [h1, hSpos]
      have h3 : (bad.card : ℚ) * (8 * (M : ℚ)) ≤ (bad.card : ℚ) * (S.card : ℚ) :=
        mul_le_mul_of_nonneg_left h8M (Nat.cast_nonneg _)
      have hNnn : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg _
      have h4 : 4 * ((M : ℚ) - 1) * (N : ℚ) ≤ 4 * (M : ℚ) * (N : ℚ) := by
        nlinarith only [hNnn]
      nlinarith only [h2, h3, h4, hMpos]
    exact_mod_cast hq
  have hpart : bad.card + good.card = N := by
    have hdisj : Disjoint bad good := by
      rw [Finset.disjoint_left]; intro φ h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : bad ∪ good = Finset.univ := by
      ext φ; simp only [bad, good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  dsimp only [N, good] at hbad_le hpart ⊢
  omega

private lemma sum_filter_zero_card {Z : Type*} [Fintype Z] [DecidableEq Z]
    (M : ℕ) (hM : 1 ≤ M) :
    M * (∑ φ : Z → Fin M, (Finset.univ.filter fun z : Z => (φ z : ℕ) = 0).card) =
      Fintype.card Z * Fintype.card (Z → Fin M) := by
  have : NeZero M := ⟨by omega⟩
  have h1 : ∑ φ : Z → Fin M, (Finset.univ.filter fun z : Z => (φ z : ℕ) = 0).card =
      ∑ z : Z, (Finset.univ.filter fun φ : Z → Fin M => (φ z : ℕ) = 0).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, Finset.mul_sum]
  have heach : ∀ z : Z, M * (Finset.univ.filter fun φ : Z → Fin M => (φ z : ℕ) = 0).card =
      Fintype.card (Z → Fin M) := by
    intro z
    let e : (Z → Fin M) ≃ Fin M × ({w : Z // w ≠ z} → Fin M) :=
      { toFun := fun φ => (φ z, fun w => φ w.1)
        invFun := fun p w => if h : w = z then p.1 else p.2 ⟨w, h⟩
        left_inv := fun φ => by ext w; by_cases h : w = z <;> simp [h]
        right_inv := fun ⟨c, g⟩ => by
          apply Prod.ext
          · simp
          · ext w; simp [w.2] }
    have hcard_eq : (Finset.univ.filter fun φ : Z → Fin M => (φ z : ℕ) = 0).card =
        Fintype.card ({w : Z // w ≠ z} → Fin M) := by
      refine Finset.card_bij (fun φ _ w => φ w.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro φ₁ h₁ φ₂ h₂ heq
        ext w
        by_cases hw : w = z
        · subst hw
          have h10 : (φ₁ w : ℕ) = 0 := (Finset.mem_filter.mp h₁).2
          have h20 : (φ₂ w : ℕ) = 0 := (Finset.mem_filter.mp h₂).2
          exact h10.trans h20.symm
        · exact congrArg Fin.val (congrFun heq ⟨w, hw⟩)
      · intro g _
        refine ⟨fun w => if h : w = z then ⟨0, hM⟩ else g ⟨w, h⟩, ?_, ?_⟩
        · simp
        · ext w; simp [w.2]
    rw [hcard_eq]
    have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin] at this
    exact this.symm
  rw [Finset.sum_congr rfl fun z _ => heach z, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma exists_unbalanced_bip {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : G.Coloring (Fin 2))
    {r K : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K)
    {S : Finset V} (hSne : S.Nonempty)
    (hmin : ∀ v ∈ S, 8 * (16 * K ^ 2) * max (2 * r) 8 ≤ 2 * (S.filter (G.Adj v)).card) :
    ∃ X Y : Finset V, Disjoint X Y ∧
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧
      X.Nonempty ∧ Y.Nonempty ∧
      K * Y.card ≤ X.card ∧
      ∀ x ∈ X, r ≤ (Y.filter (G.Adj x)).card := by
  let M : ℕ := 16 * K ^ 2
  let D : ℕ := 8 * M * max (2 * r) 8
  have hM_pos : 1 ≤ M := by dsimp [M]; nlinarith only [hK]
  have hD_half : ∀ v ∈ S, 4 * M * max (2 * r) 8 ≤ (S.filter (G.Adj v)).card := by
    intro v hv
    have h1 := hmin v hv
    have h2 : 8 * (16 * K ^ 2) * max (2 * r) 8 = 2 * (4 * M * max (2 * r) 8) := by dsimp [M]; ring
    omega
  obtain ⟨v0, hv0⟩ := hSne
  -- Define BFS layers in S from v0
  let bfs : ℕ → Finset V × Finset V := Nat.rec ({v0}, {v0}) fun _ prev =>
    let next := (S \ prev.2).filter fun w => ∃ u ∈ prev.1, G.Adj u w
    (next, prev.2 ∪ next)
  let L (i : ℕ) : Finset V := (bfs i).1
  let seen (i : ℕ) : Finset V := (bfs i).2
  have hL0 : L 0 = {v0} := rfl
  have hseen0 : seen 0 = {v0} := rfl
  have hL_succ : ∀ i, L (i + 1) = (S \ seen i).filter fun w => ∃ u ∈ L i, G.Adj u w := fun _ => rfl
  have hseen_succ : ∀ i, seen (i + 1) = seen i ∪ L (i + 1) := fun _ => rfl
  have hL_sub_seen : ∀ i, L i ⊆ seen i := by
    intro i; cases i with
    | zero => exact Subset.rfl
    | succ i => rw [hseen_succ]; exact subset_union_right
  have hseen_mono : ∀ {i j}, i ≤ j → seen i ⊆ seen j := by
    intro i j hij
    induction hij with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (by rw [hseen_succ]; exact subset_union_left)
  have hL_sub_S : ∀ i, L i ⊆ S := by
    intro i; cases i with
    | zero => rw [hL0]; exact singleton_subset_iff.mpr hv0
    | succ i =>
      rw [hL_succ]
      intro w hw; exact (mem_sdiff.mp (mem_filter.mp hw).1).1
  have hL_disj : ∀ {i j}, i < j → Disjoint (L i) (L j) := by
    intro i j hij
    rw [disjoint_left]
    intro w hwi hwj
    have hj_pos : 1 ≤ j := by omega
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hw_seen : w ∈ seen k := hseen_mono (by omega) (hL_sub_seen i hwi)
    rw [hL_succ] at hwj
    exact (mem_sdiff.mp (mem_filter.mp hwj).1).2 hw_seen
  have hL_color : ∀ i, ∀ u ∈ L i, col u = if Even i then col v0 else 1 - col v0 := by
    intro i
    induction i with
    | zero =>
      intro u hu
      rw [hL0, mem_singleton] at hu
      subst hu; simp
    | succ i ih =>
      intro w hw
      rw [hL_succ, mem_filter] at hw
      obtain ⟨_, u, hu, huw⟩ := hw
      have hcu := ih u hu
      have hne : col u ≠ col w := col.valid huw
      have hfin2 : ∀ a b : Fin 2, a ≠ b → b = 1 - a := by decide
      have hfin2' : ∀ a : Fin 2, 1 - (1 - a) = a := by decide
      rw [hfin2 (col u) (col w) hne, hcu]
      by_cases he : Even i
      · have hnot : ¬ Even (i + 1) := by simp [Nat.even_add_one, he]
        simp [he, hnot]
      · have he' : Even (i + 1) := by simp [Nat.even_add_one, he]
        simp [he, he', hfin2']
  have hL_indep : ∀ i, ∀ u ∈ L i, ∀ v ∈ L i, ¬ G.Adj u v := by
    intro i u hu v hv huv
    exact col.valid huv ((hL_color i u hu).trans (hL_color i v hv).symm)
  have hL_adj : ∀ i, 1 ≤ i → ∀ u ∈ L i, ∀ w ∈ S, G.Adj u w → w ∈ L (i - 1) ∪ L (i + 1) := by
    intro i hi u hu w hwS huw
    by_cases hw_seen : w ∈ seen i
    · have hseen_eq : ∀ k, seen k = (Finset.range (k + 1)).biUnion L := by
        intro k
        induction k with
        | zero => simp [hseen0, hL0]
        | succ k ih =>
          rw [hseen_succ, ih, Finset.range_add_one (n := k + 1), Finset.biUnion_insert, Finset.union_comm]
      rw [hseen_eq, Finset.mem_biUnion] at hw_seen
      obtain ⟨j, hj_lt, hwj⟩ := hw_seen
      rw [Finset.mem_range] at hj_lt
      by_cases hji : j = i - 1
      · exact mem_union_left _ (hji ▸ hwj)
      · exfalso
        by_cases hjeq : j = i
        · subst hjeq; exact hL_indep _ u hu w hwj huw
        · have hj_le : j + 1 < i := by omega
          have hu_not_seen : u ∉ seen j := by
            intro hus
            have : u ∈ seen (i - 1) := hseen_mono (by omega) hus
            obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
            rw [hL_succ, mem_filter, mem_sdiff] at hu
            exact hu.1.2 (by simpa using this)
          have hu_in_next : u ∈ L (j + 1) := by
            rw [hL_succ, mem_filter, mem_sdiff]
            exact ⟨⟨hL_sub_S i hu, hu_not_seen⟩, w, hwj, (G.adj_comm _ _).mp huw⟩
          exact (disjoint_left.mp (hL_disj hj_le)) hu_in_next hu
    · exact mem_union_right _ (by
        rw [hL_succ, mem_filter, mem_sdiff]
        exact ⟨⟨hwS, hw_seen⟩, u, hu, huw⟩)
  -- Layer 1 has size >= 2 * K * |L 0|
  have hL1_card : 2 * K * (L 0).card ≤ (L 1).card := by
    have hL1_eq : L 1 = S.filter (G.Adj v0) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, hL_succ, hseen0, hL0]
      ext w
      simp only [mem_filter, mem_sdiff, mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨⟨hwS, _⟩, h⟩; exact ⟨hwS, h⟩
      · rintro ⟨hwS, h⟩; exact ⟨⟨hwS, fun he => G.ne_of_adj h he.symm⟩, h⟩
    rw [hL0, card_singleton, mul_one, hL1_eq]
    have h1 := hD_half v0 hv0
    have h2 : 2 * K ≤ 4 * M * max (2 * r) 8 := by
      have h8 : 8 ≤ max (2 * r) 8 := le_max_right _ _
      dsimp [M]; nlinarith only [hK, h8]
    omega
  -- There exists i >= 1 with |L (i + 1)| < 2 * K * |L i|
  have hex_stop : ∃ i : ℕ, 1 ≤ i ∧ (L (i + 1)).card < 2 * K * (L i).card := by
    by_contra! hall
    have hgrow : ∀ i, 2 ^ i ≤ (L i).card := by
      intro i
      induction i with
      | zero => rw [hL0, card_singleton]; norm_num
      | succ i ih =>
        cases i with
        | zero =>
          have : 2 ≤ 2 * K * (L 0).card := by rw [hL0, card_singleton]; omega
          change 2 ^ 1 ≤ (L 1).card
          omega
        | succ i =>
          have hstep := hall (i + 1) (by omega)
          have h2 : 2 * (L (i + 1)).card ≤ 2 * K * (L (i + 1)).card := by nlinarith only [hK]
          rw [pow_succ']
          omega
    have hcard_le : (L (S.card + 1)).card ≤ S.card := card_le_card (hL_sub_S (S.card + 1))
    have hpow := hgrow (S.card + 1)
    have hlt : S.card < 2 ^ (S.card + 1) := lt_trans Nat.lt_two_pow_self (by
      rw [pow_succ']; have : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow; omega)
    omega
  let i0 := Nat.find hex_stop
  obtain ⟨hi0_ge1, hi0_stop⟩ := Nat.find_spec hex_stop
  have hi0_prev : 2 * K * (L (i0 - 1)).card ≤ (L i0).card := by
    by_cases h1 : i0 = 1
    · rw [h1]; exact hL1_card
    · have hlt : i0 - 1 < i0 := by omega
      have hnot := Nat.find_min hex_stop hlt
      push Not at hnot
      have hge := hnot (by omega)
      rwa [show i0 - 1 + 1 = i0 by omega] at hge
  have hL_prev_ne : (L (i0 - 1)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall_ne : ∀ j < i0, (L j).Nonempty := by
      intro j hj
      induction j with
      | zero => rw [hL0]; exact singleton_nonempty v0
      | succ j ih =>
        have hprev_ne := ih (by omega)
        have hstep : 2 * K * (L j).card ≤ (L (j + 1)).card := by
          cases j with
          | zero => exact hL1_card
          | succ j =>
            have hnot := Nat.find_min hex_stop (show j + 1 < i0 by omega)
            push Not at hnot; exact hnot (by omega)
        have : 0 < (L (j + 1)).card := by
          have hp := Finset.card_pos.mpr hprev_ne; nlinarith only [hK, hp, hstep]
        exact Finset.card_pos.mp this
    exact (Finset.not_nonempty_iff_eq_empty.mpr hempty) (hall_ne (i0 - 1) (by omega))
  have hLi0_ne : (L i0).Nonempty := by
    have hp := Finset.card_pos.mpr hL_prev_ne
    exact Finset.card_pos.mp (by nlinarith only [hK, hp, hi0_prev])
  -- Split L i0 by whether deg into L (i0 - 1) or L (i0 + 1) is >= 2 * M * max (2 * r) 8
  let thresh := 2 * M * max (2 * r) 8
  let A1 := (L i0).filter fun x => thresh ≤ ((L (i0 - 1)).filter (G.Adj x)).card
  let A2 := (L i0).filter fun x => thresh ≤ ((L (i0 + 1)).filter (G.Adj x)).card
  have hcov : L i0 ⊆ A1 ∪ A2 := by
    intro x hx
    rw [mem_union, mem_filter, mem_filter]
    have hdeg := hD_half x (hL_sub_S i0 hx)
    have hsub : S.filter (G.Adj x) ⊆
        (L (i0 - 1)).filter (G.Adj x) ∪ (L (i0 + 1)).filter (G.Adj x) := by
      intro w hw
      rw [mem_filter] at hw
      rw [mem_union, mem_filter, mem_filter]
      rcases mem_union.mp (hL_adj i0 hi0_ge1 x hx w hw.1 hw.2) with h1 | h2
      · exact Or.inl ⟨h1, hw.2⟩
      · exact Or.inr ⟨h2, hw.2⟩
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    by_cases h1 : thresh ≤ ((L (i0 - 1)).filter (G.Adj x)).card
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, by
        have h2t : 4 * M * max (2 * r) 8 = 2 * thresh := by dsimp [thresh]; ring
        omega⟩
  have hsum_card : (L i0).card ≤ A1.card + A2.card := (card_le_card hcov).trans (card_union_le _ _)
  by_cases hcase1 : (L i0).card ≤ 2 * A1.card
  · -- Case 1: X = A1, Y = L (i0 - 1)
    refine ⟨A1, L (i0 - 1), ?_, ?_, hL_indep (i0 - 1), ?_, hL_prev_ne, ?_, ?_⟩
    · exact Disjoint.mono_left (filter_subset _ _) (hL_disj (by omega)).symm
    · intro u hu v hv; exact hL_indep i0 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
    · have := Finset.card_pos.mpr hLi0_ne; exact Finset.card_pos.mp (by omega)
    · have h2 : 2 * (K * (L (i0 - 1)).card) = 2 * K * (L (i0 - 1)).card := by ring
      omega
    · intro x hx
      have h1 := (mem_filter.mp hx).2
      have : r ≤ thresh := by
        have h2r : 2 * r ≤ max (2 * r) 8 := le_max_left _ _
        dsimp [thresh]; nlinarith only [hM_pos, h2r]
      omega
  · -- Case 2: 2 * A2.card >= (L i0).card, subsample Z = L (i0 + 1) via Chebyshev
    have hA2_big : (L i0).card ≤ 2 * A2.card := by omega
    have hA2_ne : A2.Nonempty := by
      have := Finset.card_pos.mpr hLi0_ne; exact Finset.card_pos.mp (by omega)
    let Z := L (i0 + 1)
    have hZ_lt : Z.card < 4 * K * A2.card := by
      dsimp only [Z, i0] at hA2_big ⊢
      nlinarith only [hi0_stop, hA2_big]
    let Yφ (φ : Z → Fin M) : Finset V :=
      (Finset.univ.filter fun z : Z => (φ z : ℕ) = 0).map ⟨Subtype.val, Subtype.val_injective⟩
    let Aφ (φ : Z → Fin M) : Finset V :=
      A2.filter fun x => r ≤ ((Yφ φ).filter (G.Adj x)).card
    let N : ℕ := Fintype.card (Z → Fin M)
    have hN_pos : 0 < N := by
      simp only [N, Fintype.card_fun, Fintype.card_fin]
      exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    -- Lower bound sum_φ |Aφ φ| >= (1/2) * |A2| * N
    have hsum_A : A2.card * N ≤ 2 * ∑ φ : Z → Fin M, (Aφ φ).card := by
      have hswap : ∑ φ : Z → Fin M, (Aφ φ).card =
          ∑ x ∈ A2, (Finset.univ.filter fun φ : Z → Fin M =>
            r ≤ ((Yφ φ).filter (G.Adj x)).card).card := by
        simp_rw [Aφ, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      calc
        A2.card * N = ∑ _x ∈ A2, N := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ A2, 2 * (Finset.univ.filter fun φ : Z → Fin M =>
              r ≤ ((Yφ φ).filter (G.Adj x)).card).card := by
            refine Finset.sum_le_sum fun x hx => ?_
            let Sx : Finset Z := Finset.univ.filter fun z : Z => G.Adj x z.1
            have hSx_card : Sx.card = (Z.filter (G.Adj x)).card := by
              refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
              · intro z hz; exact mem_filter.mpr ⟨z.2, (mem_filter.mp hz).2⟩
              · intro w hw; exact ⟨⟨w, (mem_filter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩
            have hSx_ge : thresh ≤ Sx.card := by rw [hSx_card]; exact (mem_filter.mp hx).2
            have hmu1 : 2 * r * M ≤ Sx.card := by
              have h2r : 2 * r ≤ max (2 * r) 8 := le_max_left _ _
              dsimp [thresh] at hSx_ge; nlinarith only [h2r, hSx_ge, hM_pos]
            have hmu2 : 8 * M ≤ Sx.card := by
              have h8 : 8 ≤ max (2 * r) 8 := le_max_right _ _
              dsimp [thresh] at hSx_ge; nlinarith only [h8, hSx_ge, hM_pos]
            have hcheb := chebyshev_zero_hit M hM_pos Sx r hmu1 hmu2
            have hfilt_eq : ∀ φ : Z → Fin M,
                ((Yφ φ).filter (G.Adj x)).card =
                (Sx.filter fun z : Z => (φ z : ℕ) = 0).card := by
              intro φ
              refine Finset.card_bij
                (fun w hw => ⟨w, by
                  have h1 := (mem_filter.mp hw).1
                  rw [mem_map] at h1
                  obtain ⟨z, _, rfl⟩ := h1
                  exact z.2⟩)
                ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
              · intro w hw
                rw [mem_filter] at hw
                rw [mem_map] at hw
                obtain ⟨⟨z, hz, rfl⟩, hadj⟩ := hw
                rw [mem_filter] at hz
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hadj⟩, hz.2⟩
              · intro z hz
                rw [mem_filter, mem_filter] at hz
                refine ⟨z.1, mem_filter.mpr ⟨mem_map.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz.2⟩, rfl⟩, hz.1.2⟩, rfl⟩
            simp_rw [hfilt_eq]
            exact hcheb
    -- Upper bound sum_φ K * |Yφ φ| < (1/4) * |A2| * N
    have hsum_Y : 4 * (∑ φ : Z → Fin M, K * (Yφ φ).card) < A2.card * N := by
      have hY_eq : ∀ φ : Z → Fin M,
          (Yφ φ).card = (Finset.univ.filter fun z : Z => (φ z : ℕ) = 0).card := by
        intro φ; exact card_map _
      simp_rw [← Finset.mul_sum, hY_eq]
      have htot := sum_filter_zero_card (Z := Z) M hM_pos
      rw [Fintype.card_coe] at htot
      have h1 : M * (4 * (K * ∑ φ : Z → Fin M, (Finset.univ.filter fun z : Z => (φ z : ℕ) = 0).card)) =
          4 * K * Z.card * N := by
        calc
          M * (4 * (K * ∑ φ : Z → Fin M, (Finset.univ.filter fun z : Z => (φ z : ℕ) = 0).card))
              = 4 * K * (M * ∑ φ : Z → Fin M, (Finset.univ.filter fun z : Z => (φ z : ℕ) = 0).card) := by ring
          _ = 4 * K * (Z.card * N) := by rw [htot]
          _ = 4 * K * Z.card * N := by ring
      have h2 : 4 * K * Z.card * N < M * (A2.card * N) := by
        have : 4 * K * Z.card < 16 * K ^ 2 * A2.card := by nlinarith only [hZ_lt, hK]
        dsimp [M]
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right this hN_pos
      have h3 : M * (4 * (K * ∑ φ : Z → Fin M, (Finset.univ.filter fun z : Z => (φ z : ℕ) = 0).card)) <
          M * (A2.card * N) := h1 ▸ h2
      exact Nat.lt_of_mul_lt_mul_left h3
    -- Hence there exists φ with K * |Yφ φ| < |Aφ φ|
    have hex_φ : ∃ φ : Z → Fin M, K * (Yφ φ).card < (Aφ φ).card := by
      by_contra! hall
      have hle : ∑ φ : Z → Fin M, (Aφ φ).card ≤ ∑ φ : Z → Fin M, K * (Yφ φ).card :=
        Finset.sum_le_sum fun φ _ => hall φ
      have hA2_pos : 0 < A2.card * N := Nat.mul_pos (Finset.card_pos.mpr hA2_ne) hN_pos
      omega
    obtain ⟨φ, hφ⟩ := hex_φ
    have hAφ_ne : (Aφ φ).Nonempty := Finset.card_pos.mp (by omega)
    have hYφ_sub : Yφ φ ⊆ Z := by
      intro w hw; rw [mem_map] at hw; obtain ⟨z, _, rfl⟩ := hw; exact z.2
    have hYφ_ne : (Yφ φ).Nonempty := by
      obtain ⟨x, hx⟩ := hAφ_ne
      have hdeg := (mem_filter.mp hx).2
      have hne : ((Yφ φ).filter (G.Adj x)).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, (mem_filter.mp hy).1⟩
    refine ⟨Aφ φ, Yφ φ, ?_, ?_, ?_, hAφ_ne, hYφ_ne, le_of_lt hφ, fun x hx => (mem_filter.mp hx).2⟩
    · exact Disjoint.mono ((filter_subset _ _).trans (filter_subset _ _)) hYφ_sub (hL_disj (show i0 < i0 + 1 by omega))
    · intro u hu v hv
      exact hL_indep i0 u (mem_filter.mp (mem_filter.mp hu).1).1 v (mem_filter.mp (mem_filter.mp hv).1).1
    · intro u hu v hv
      exact hL_indep (i0 + 1) u (hYφ_sub hu) v (hYφ_sub hv)

/-! ## Step 3: Exact hypergeometric identity and `r`-regular unbalanced extraction -/

private lemma finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (S : Finset α) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

private lemma sum_choose_split (n d r : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) (_hdn : d ≤ n) :
    ∑ t ∈ Finset.Icc r n, (t - 1).choose (r - 1) * (n - t).choose (d - r) = n.choose d := by
  -- Bijection: choosing a d-subset S of Fin n, partitioned by its r-th smallest element (index t - 1)!
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard d).card = n.choose d := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  -- Partition powersetCard d by the value of the (r - 1)-th element of S.sort (· ≤ ·)
  let rth (S : Finset (Fin n)) : ℕ :=
    if h : r - 1 < (S.sort (· ≤ ·)).length then ((S.sort (· ≤ ·))[r - 1]'h).val + 1 else 0
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, rth S ∈ Finset.Icc r n := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hlen : (S.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hS.2]
    have hlt : r - 1 < (S.sort (· ≤ ·)).length := by omega
    simp only [rth, dif_pos hlt, mem_Icc]
    have hge : r - 1 ≤ ((S.sort (· ≤ ·))[r - 1]'hlt).val := by
      have haux : ∀ k (hk : k < (S.sort (· ≤ ·)).length), k ≤ ((S.sort (· ≤ ·))[k]'hk).val := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hk' : k < (S.sort (· ≤ ·)).length := by omega
          have h1 := ih hk'
          have h2 : (S.sort (· ≤ ·))[k]'hk' < (S.sort (· ≤ ·))[k + 1]'hk :=
            List.pairwise_iff_getElem.mp (finset_sort_pairwise_lt S) k (k + 1) hk' hk (Nat.lt_succ_self k)
          have h3 : ((S.sort (· ≤ ·))[k]'hk').val < ((S.sort (· ≤ ·))[k + 1]'hk).val := h2
          omega
      exact haux (r - 1) hlt
    have hlt_n := ((S.sort (· ≤ ·))[r - 1]'hlt).isLt
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [mem_Icc] at ht
  let lo : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < t - 1
  let hi : Finset (Fin n) := Finset.univ.filter fun i : Fin n => t - 1 < i.val
  have hlo_card : lo.card = t - 1 := by
    refine Finset.card_bij (fun i _ => i.val) (fun i hi' => Finset.mem_range.mpr (mem_filter.mp hi').2)
      (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, by rw [mem_range] at hm; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩) |>.trans (Finset.card_range (t - 1))
  have hhi_card : hi.card = n - t := by
    refine Finset.card_bij (fun i _ => i.val - t)
      (fun i hi' => Finset.mem_range.mpr (by have := (mem_filter.mp hi').2; have := i.isLt; omega))
      (fun i₁ h₁ i₂ h₂ h => by
        have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; exact Fin.ext (by omega))
      (fun m hm => ⟨⟨m + t, by rw [mem_range] at hm; omega⟩,
        mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩) |>.trans (Finset.card_range (n - t))
  have hprod_card : (lo.powersetCard (r - 1) ×ˢ hi.powersetCard (d - r)).card =
      (t - 1).choose (r - 1) * (n - t).choose (d - r) := by
    rw [card_product, card_powersetCard, card_powersetCard, hlo_card, hhi_card]
  rw [← hprod_card]
  let pivot : Fin n := ⟨t - 1, by omega⟩
  refine Finset.card_bij
    (fun p _ => insert pivot (p.1 ∪ p.2))
    ?_ ?_ ?_
  · intro p hp
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hp
    obtain ⟨⟨hp1, hc1⟩, ⟨hp2, hc2⟩⟩ := hp
    have hdisj12 : Disjoint p.1 p.2 := by
      rw [disjoint_left]
      intro x hx1 hx2
      have h1 := (mem_filter.mp (hp1 hx1)).2
      have h2 := (mem_filter.mp (hp2 hx2)).2
      omega
    have hpiv1 : pivot ∉ p.1 := fun h => by have := (mem_filter.mp (hp1 h)).2; dsimp [pivot] at this; omega
    have hpiv2 : pivot ∉ p.2 := fun h => by have := (mem_filter.mp (hp2 h)).2; dsimp [pivot] at this; omega
    have hcard_ins : (insert pivot (p.1 ∪ p.2)).card = d := by
      rw [card_insert_of_notMem (by simp [hpiv1, hpiv2]), card_union_of_disjoint hdisj12, hc1, hc2]
      omega
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, hcard_ins⟩, ?_⟩
    set S := insert pivot (p.1 ∪ p.2)
    have hlen : (S.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hcard_ins]
    have hlt : r - 1 < (S.sort (· ≤ ·)).length := by omega
    simp only [rth, dif_pos hlt]
    -- Show (S.sort (· ≤ ·))[r - 1] = pivot by counting elements < pivot in S (= r - 1)
    have hpiv_mem : pivot ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr (mem_insert_self _ _)
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpiv_mem
    have hlt_count : (S.filter fun x => x < pivot).card = r - 1 := by
      have heq : S.filter (fun x => x < pivot) = p.1 := by
        ext x
        simp only [S, mem_filter, mem_insert, mem_union]
        constructor
        · rintro ⟨rfl | hx1 | hx2, hxlt⟩
          · exact absurd hxlt (lt_irrefl _)
          · exact hx1
          · have h2 := (mem_filter.mp (hp2 hx2)).2
            have : x.val < t - 1 := hxlt
            omega
        · intro hx1
          exact ⟨Or.inr (Or.inl hx1), (mem_filter.mp (hp1 hx1)).2⟩
      rw [heq, hc1]
    have hk_eq : k = r - 1 := by
      have hbij : (S.filter fun x => x < pivot).card = k := by
        refine Finset.card_bij
          (fun x hx => (S.sort (· ≤ ·)).idxOf x)
          ?_ ?_ ?_ |>.trans (Finset.card_range k)
        · intro x hx
          have hxS := (mem_filter.mp hx).1
          have hxlt := (mem_filter.mp hx).2
          have hxm : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr hxS
          have hidx_lt : (S.sort (· ≤ ·)).idxOf x < (S.sort (· ≤ ·)).length :=
            List.idxOf_lt_length_of_mem hxm
          rw [mem_range]
          by_contra! hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · have : x = pivot := by
              rw [← List.getElem_idxOf hidx_lt, ← hget]; congr 1; exact heq.symm
            exact (lt_irrefl _) (this ▸ hxlt)
          · have hord := List.pairwise_iff_getElem.mp (finset_sort_pairwise_lt S) k
              ((S.sort (· ≤ ·)).idxOf x) hk hidx_lt hgt
            rw [hget, List.getElem_idxOf hidx_lt] at hord
            exact lt_asymm hxlt hord
        · intro x₁ h₁ x₂ h₂ heq
          have hm1 : x₁ ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr (mem_filter.mp h₁).1
          have hm2 : x₂ ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr (mem_filter.mp h₂).1
          have hl1 := List.idxOf_lt_length_of_mem hm1
          have hl2 := List.idxOf_lt_length_of_mem hm2
          rw [← List.getElem_idxOf hl1, ← List.getElem_idxOf hl2]
          congr 1
        · intro j hj
          rw [mem_range] at hj
          have hj_lt : j < (S.sort (· ≤ ·)).length := by omega
          let x := (S.sort (· ≤ ·))[j]'hj_lt
          have hxS : x ∈ S := (Finset.mem_sort _).mp (List.getElem_mem hj_lt)
          have hxlt : x < pivot := by
            have := List.pairwise_iff_getElem.mp (finset_sort_pairwise_lt S) j k hj_lt hk hj
            rwa [hget] at this
          refine ⟨x, mem_filter.mpr ⟨hxS, hxlt⟩, ?_⟩
          exact List.Nodup.idxOf_getElem (S.sort_nodup (· ≤ ·)) j hj_lt
      omega
    have : ((S.sort (· ≤ ·))[r - 1]'hlt) = pivot := by
      rw [← hget]; congr 1; exact hk_eq.symm
    rw [this]; dsimp [pivot]; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hp₁ hp₂
    apply Prod.ext
    · ext x
      constructor <;> intro hx
      · have h1 := (mem_filter.mp (hp₁.1.1 hx)).2
        have hmem : x ∈ insert pivot (p₂.1 ∪ p₂.2) := heq ▸ mem_insert_of_mem (mem_union_left _ hx)
        rcases mem_insert.mp hmem with rfl | hmem2
        · dsimp [pivot] at h1; omega
        · rcases mem_union.mp hmem2 with h | h
          · exact h
          · have h2 := (mem_filter.mp (hp₂.2.1 h)).2; omega
      · have h1 := (mem_filter.mp (hp₂.1.1 hx)).2
        have hmem : x ∈ insert pivot (p₁.1 ∪ p₁.2) := heq.symm ▸ mem_insert_of_mem (mem_union_left _ hx)
        rcases mem_insert.mp hmem with rfl | hmem2
        · dsimp [pivot] at h1; omega
        · rcases mem_union.mp hmem2 with h | h
          · exact h
          · have h2 := (mem_filter.mp (hp₁.2.1 h)).2; omega
    · ext x
      constructor <;> intro hx
      · have h1 := (mem_filter.mp (hp₁.2.1 hx)).2
        have hmem : x ∈ insert pivot (p₂.1 ∪ p₂.2) := heq ▸ mem_insert_of_mem (mem_union_right _ hx)
        rcases mem_insert.mp hmem with rfl | hmem2
        · dsimp [pivot] at h1; omega
        · rcases mem_union.mp hmem2 with h | h
          · have h2 := (mem_filter.mp (hp₂.1.1 h)).2; omega
          · exact h
      · have h1 := (mem_filter.mp (hp₂.2.1 hx)).2
        have hmem : x ∈ insert pivot (p₁.1 ∪ p₁.2) := heq.symm ▸ mem_insert_of_mem (mem_union_right _ hx)
        rcases mem_insert.mp hmem with rfl | hmem2
        · dsimp [pivot] at h1; omega
        · rcases mem_union.mp hmem2 with h | h
          · have h2 := (mem_filter.mp (hp₁.1.1 h)).2; omega
          · exact h
  · intro S hS
    rw [mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨_, hScard⟩, hrth⟩ := hS
    have hlen : (S.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hScard]
    have hlt : r - 1 < (S.sort (· ≤ ·)).length := by omega
    simp only [rth, dif_pos hlt] at hrth
    have hpiv_get : (S.sort (· ≤ ·))[r - 1]'hlt = pivot := Fin.ext (by dsimp [pivot]; omega)
    have hpiv_mem : pivot ∈ S := (Finset.mem_sort _).mp (hpiv_get ▸ List.getElem_mem hlt)
    let p1 := S.filter fun x => x < pivot
    let p2 := S.filter fun x => pivot < x
    have hp1_card : p1.card = r - 1 := by
      refine Finset.card_bij (fun x _ => (S.sort (· ≤ ·)).idxOf x) ?_ ?_ ?_ |>.trans (Finset.card_range (r - 1))
      · intro x hx
        have hxm : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr (mem_filter.mp hx).1
        have hidx := List.idxOf_lt_length_of_mem hxm
        rw [mem_range]
        by_contra! hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have : x = pivot := by rw [← List.getElem_idxOf hidx, ← hpiv_get]; congr 1; exact heq.symm
          exact (lt_irrefl _) (this ▸ (mem_filter.mp hx).2)
        · have hord := List.pairwise_iff_getElem.mp (finset_sort_pairwise_lt S) (r - 1)
            ((S.sort (· ≤ ·)).idxOf x) hlt hidx hgt
          rw [hpiv_get, List.getElem_idxOf hidx] at hord
          exact lt_asymm (mem_filter.mp hx).2 hord
      · intro x₁ h₁ x₂ h₂ heq
        have hm1 : x₁ ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mp h₁).1
        have hm2 : x₂ ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mp h₂).1
        rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1),
            ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)]
        congr 1
      · intro j hj
        rw [mem_range] at hj
        have hj_lt : j < (S.sort (· ≤ ·)).length := by omega
        let x := (S.sort (· ≤ ·))[j]'hj_lt
        have hxlt : x < pivot := by
          have := List.pairwise_iff_getElem.mp (finset_sort_pairwise_lt S) j (r - 1) hj_lt hlt hj
          rwa [hpiv_get] at this
        refine ⟨x, mem_filter.mpr ⟨(Finset.mem_sort _).mp (List.getElem_mem hj_lt), hxlt⟩,
          List.Nodup.idxOf_getElem (S.sort_nodup (· ≤ ·)) j hj_lt⟩
    have hS_eq : insert pivot (p1 ∪ p2) = S := by
      ext x
      simp only [p1, p2, mem_insert, mem_union, mem_filter]
      constructor
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
      · intro hx
        rcases lt_trichotomy x pivot with h1 | rfl | h2
        · exact Or.inr (Or.inl ⟨hx, h1⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hx, h2⟩)
    have hdisj : Disjoint p1 p2 := by
      rw [disjoint_left]; intro x h1 h2; exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hpiv_not : pivot ∉ p1 ∪ p2 := by simp [p1, p2]
    have hp2_card : p2.card = d - r := by
      have := congrArg Finset.card hS_eq
      rw [card_insert_of_notMem hpiv_not, card_union_of_disjoint hdisj, hp1_card, hScard] at this
      omega
    refine ⟨(p1, p2), ?_, hS_eq⟩
    rw [mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, hp1_card⟩,
            ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, hp2_card⟩⟩

private lemma hypergeom_inv_sum_Icc (n d r : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) (hdn : d ≤ n) :
    ∑ t ∈ Finset.Icc r n,
      ((d.choose r * (n - d).choose (t - r) : ℕ) : ℚ) / ((t * n.choose t : ℕ) : ℚ) =
    (1 : ℚ) / (r : ℚ) := by
  have hnd_pos : (0 : ℚ) < (n.choose d : ℚ) := by exact_mod_cast Nat.choose_pos hdn
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hterm : ∀ t ∈ Finset.Icc r n,
      ((d.choose r * (n - d).choose (t - r) : ℕ) : ℚ) / ((t * n.choose t : ℕ) : ℚ) =
      (((t - 1).choose (r - 1) * (n - t).choose (d - r) : ℕ) : ℚ) / ((r * n.choose d : ℕ) : ℚ) := by
    intro t ht
    rw [mem_Icc] at ht
    have hnt_pos : (0 : ℚ) < (t * n.choose t : ℕ) := by
      exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos ht.2)
    have hrnd_pos : (0 : ℚ) < (r * n.choose d : ℕ) := by
      exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos hdn)
    rw [div_eq_div_iff (ne_of_gt hnt_pos) (ne_of_gt hrnd_pos)]
    -- Prove the natural number identity via factorials!
    suffices hnat : d.choose r * (n - d).choose (t - r) * (r * n.choose d) =
        (t - 1).choose (r - 1) * (n - t).choose (d - r) * (t * n.choose t) by
      exact_mod_cast hnat
    have h1 : r * t.choose r = t * (t - 1).choose (r - 1) := by
      have := Nat.add_one_mul_choose_eq (t - 1) (r - 1)
      have ht1 : t - 1 + 1 = t := by omega
      have hr1 : r - 1 + 1 = r := by omega
      rw [ht1, hr1] at this
      linarith
    -- Cross-identity: choose d r * choose (n - d) (t - r) * choose n d = choose t r * choose (n - t) (d - r) * choose n t
    have h2 : d.choose r * (n - d).choose (t - r) * n.choose d =
        t.choose r * (n - t).choose (d - r) * n.choose t := by
      -- Multiply both sides by (r! * (d - r)! * (t - r)! * (n - d - (t - r))!)
      have hsub1 : n - d - (t - r) = n - t - (d - r) := by omega
      by_cases hle : t - r ≤ n - d
      · have hle2 : d - r ≤ n - t := by omega
        have hA := Nat.choose_mul_factorial_mul_factorial hrd
        have hB := Nat.choose_mul_factorial_mul_factorial hle
        have hC := Nat.choose_mul_factorial_mul_factorial hdn
        have hD := Nat.choose_mul_factorial_mul_factorial ht.1
        have hE := Nat.choose_mul_factorial_mul_factorial hle2
        have hF := Nat.choose_mul_factorial_mul_factorial ht.2
        have hpos : 0 < r.factorial * (d - r).factorial * (t - r).factorial *
            (n - d - (t - r)).factorial * d.factorial * (n - d).factorial *
            t.factorial * (n - t).factorial := by positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        have hlhs : d.choose r * (n - d).choose (t - r) * n.choose d *
            (r.factorial * (d - r).factorial * (t - r).factorial *
              (n - d - (t - r)).factorial * d.factorial * (n - d).factorial *
              t.factorial * (n - t).factorial) =
            d.factorial * (n - d).factorial * n.factorial * t.factorial * (n - t).factorial := by
          calc
            _ = (d.choose r * r.factorial * (d - r).factorial) *
                ((n - d).choose (t - r) * (t - r).factorial * (n - d - (t - r)).factorial) *
                (n.choose d * d.factorial * (n - d).factorial) * t.factorial * (n - t).factorial := by ring
            _ = d.factorial * (n - d).factorial * n.factorial * t.factorial * (n - t).factorial := by
                rw [hA, hB, hC]
        have hrhs : t.choose r * (n - t).choose (d - r) * n.choose t *
            (r.factorial * (d - r).factorial * (t - r).factorial *
              (n - d - (t - r)).factorial * d.factorial * (n - d).factorial *
              t.factorial * (n - t).factorial) =
            t.factorial * (n - t).factorial * n.factorial * d.factorial * (n - d).factorial := by
          calc
            _ = (t.choose r * r.factorial * (t - r).factorial) *
                ((n - t).choose (d - r) * (d - r).factorial * (n - t - (d - r)).factorial) *
                (n.choose t * t.factorial * (n - t).factorial) * d.factorial * (n - d).factorial := by
                rw [hsub1]; ring
            _ = t.factorial * (n - t).factorial * n.factorial * d.factorial * (n - d).factorial := by
                rw [hD, hE, hF]
        rw [hlhs, hrhs]; ring
      · have hgt1 : n - d < t - r := by omega
        have hgt2 : n - t < d - r := by omega
        rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
        simp
    calc
      d.choose r * (n - d).choose (t - r) * (r * n.choose d)
          = r * (d.choose r * (n - d).choose (t - r) * n.choose d) := by ring
      _ = r * (t.choose r * (n - t).choose (d - r) * n.choose t) := by rw [h2]
      _ = (r * t.choose r) * (n - t).choose (d - r) * n.choose t := by ring
      _ = (t * (t - 1).choose (r - 1)) * (n - t).choose (d - r) * n.choose t := by rw [h1]
      _ = (t - 1).choose (r - 1) * (n - t).choose (d - r) * (t * n.choose t) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum := sum_choose_split n d r hr hrd hdn
  have hsum_q : (∑ t ∈ Finset.Icc r n, (((t - 1).choose (r - 1) * (n - t).choose (d - r) : ℕ) : ℚ)) =
      (n.choose d : ℚ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hsum
  rw [hsum_q]
  push_cast
  field_simp [ne_of_gt hnd_pos, ne_of_gt hr_pos]

private lemma exists_regular_of_unbalanced {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} {r lam : ℕ} (hr : 1 ≤ r) (hlam : 1 ≤ lam)
    (_hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hsize : r * lam * Y.card ≤ X.card)
    (hdeg : ∀ x ∈ X, r ≤ (Y.filter (G.Adj x)).card) :
    ∃ A B : Finset V, A ⊆ X ∧ B ⊆ Y ∧ A.Nonempty ∧ B.Nonempty ∧
      lam * B.card ≤ A.card ∧ ∀ a ∈ A, (B.filter (G.Adj a)).card = r := by
  let n := Y.card
  have hn_pos : 1 ≤ n := Finset.card_pos.mpr hYne
  let Aof (B : Finset V) : Finset V := X.filter fun x => (B.filter (G.Adj x)).card = r
  -- Compute exact double sum over t ∈ Icc 1 n and B ∈ Y.powersetCard t
  have havg_sum :
      ∑ t ∈ Finset.Icc 1 n,
        (∑ B ∈ Y.powersetCard t, ((Aof B).card : ℚ)) / ((t * n.choose t : ℕ) : ℚ) =
      (X.card : ℚ) / (r : ℚ) := by
    have hinner : ∀ t ∈ Finset.Icc 1 n,
        (∑ B ∈ Y.powersetCard t, ((Aof B).card : ℚ)) =
        ∑ x ∈ X, if t < r then (0 : ℚ) else
          (((Y.filter (G.Adj x)).card.choose r * (n - (Y.filter (G.Adj x)).card).choose (t - r) : ℕ) : ℚ) := by
      intro t ht
      have hswap : ∑ B ∈ Y.powersetCard t, ((Aof B).card : ℚ) =
          ∑ x ∈ X, (((Y.powersetCard t).filter fun B => (B.filter (G.Adj x)).card = r).card : ℚ) := by
        simp_rw [Aof, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with htr
      · have hempty : ((Y.powersetCard t).filter fun B => (B.filter (G.Adj x)).card = r) = ∅ := by
          ext B; simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
          intro hB hcard
          have := (card_le_card (filter_subset (G.Adj x) B)).trans_eq hB.2
          omega
        simp [hempty]
      · push Not at htr
        let Sx := Y.filter (G.Adj x)
        let Tx := Y \ Sx
        have hTx_card : Tx.card = n - Sx.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (filter_subset (G.Adj x) Y)]
        have hprod : (Sx.powersetCard r ×ˢ Tx.powersetCard (t - r)).card =
            Sx.card.choose r * (n - Sx.card).choose (t - r) := by
          rw [card_product, card_powersetCard, card_powersetCard, hTx_card]
        suffices hnat : ((Y.powersetCard t).filter fun B => (B.filter (G.Adj x)).card = r).card =
            (Sx.powersetCard r ×ˢ Tx.powersetCard (t - r)).card by
          rw [hnat, hprod]
        refine Finset.card_bij (fun B _ => (B ∩ Sx, B \ Sx)) ?_ ?_ ?_
        · intro B hB
          rw [mem_filter, mem_powersetCard] at hB
          obtain ⟨⟨hBY, hBt⟩, hBr⟩ := hB
          have hBSx : B ∩ Sx = B.filter (G.Adj x) := by
            ext y; simp only [mem_inter, mem_filter, Sx]; exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, hBY a, c⟩⟩
          have hcard1 : (B ∩ Sx).card = r := by rw [hBSx, hBr]
          have hcard2 : (B \ Sx).card = t - r := by
            have := Finset.card_sdiff_add_card_inter B Sx
            omega
          rw [mem_product, mem_powersetCard, mem_powersetCard]
          exact ⟨⟨inter_subset_right, hcard1⟩, ⟨sdiff_subset_sdiff hBY Subset.rfl, hcard2⟩⟩
        · intro B₁ _ B₂ _ heq
          have h1 : B₁ ∩ Sx = B₂ ∩ Sx := congrArg Prod.fst heq
          have h2 : B₁ \ Sx = B₂ \ Sx := congrArg Prod.snd heq
          rw [← Finset.sdiff_union_inter B₁ Sx, ← Finset.sdiff_union_inter B₂ Sx, h1, h2]
        · intro p hp
          rw [mem_product, mem_powersetCard, mem_powersetCard] at hp
          obtain ⟨⟨hp1, hc1⟩, ⟨hp2, hc2⟩⟩ := hp
          have hdisj : Disjoint p.1 p.2 := Disjoint.mono hp1 hp2 disjoint_sdiff_self_right
          have hsubY : p.1 ∪ p.2 ⊆ Y := union_subset (hp1.trans (filter_subset _ _)) (hp2.trans sdiff_subset)
          have hcard_u : (p.1 ∪ p.2).card = t := by
            rw [card_union_of_disjoint hdisj, hc1, hc2]; omega
          have hinter : (p.1 ∪ p.2) ∩ Sx = p.1 := by
            ext y; simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨h1 | h2, hS⟩
              · exact h1
              · exact absurd hS (mem_sdiff.mp (hp2 h2)).2
            · intro h1; exact ⟨Or.inl h1, hp1 h1⟩
          have hsdiff : (p.1 ∪ p.2) \ Sx = p.2 := by
            ext y; simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨h1 | h2, hS⟩
              · exact absurd (hp1 h1) hS
              · exact h2
            · intro h2; exact ⟨Or.inr h2, (mem_sdiff.mp (hp2 h2)).2⟩
          have hfilt : (p.1 ∪ p.2).filter (G.Adj x) = p.1 := by
            suffices (p.1 ∪ p.2).filter (G.Adj x) = (p.1 ∪ p.2) ∩ Sx by exact this.trans hinter
            ext y; simp only [mem_filter, mem_inter, Sx]
            exact ⟨fun ⟨a, c⟩ => ⟨a, hsubY a, c⟩, fun ⟨a, _, c⟩ => ⟨a, c⟩⟩
          exact ⟨p.1 ∪ p.2, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubY, hcard_u⟩, by rw [hfilt, hc1]⟩,
            Prod.ext hinter hsdiff⟩
    calc
      ∑ t ∈ Finset.Icc 1 n, (∑ B ∈ Y.powersetCard t, ((Aof B).card : ℚ)) / ((t * n.choose t : ℕ) : ℚ)
          = ∑ t ∈ Finset.Icc 1 n, ∑ x ∈ X,
              (if t < r then (0 : ℚ) else
                (((Y.filter (G.Adj x)).card.choose r * (n - (Y.filter (G.Adj x)).card).choose (t - r) : ℕ) : ℚ)) /
                ((t * n.choose t : ℕ) : ℚ) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [hinner t ht, Finset.sum_div]
      _ = ∑ x ∈ X, ∑ t ∈ Finset.Icc 1 n,
              (if t < r then (0 : ℚ) else
                (((Y.filter (G.Adj x)).card.choose r * (n - (Y.filter (G.Adj x)).card).choose (t - r) : ℕ) : ℚ)) /
                ((t * n.choose t : ℕ) : ℚ) := Finset.sum_comm
      _ = ∑ x ∈ X, (1 : ℚ) / (r : ℚ) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hrd : r ≤ (Y.filter (G.Adj x)).card := hdeg x hx
              have hdn : (Y.filter (G.Adj x)).card ≤ n := card_le_card (filter_subset _ _)
              have hsplit : ∑ t ∈ Finset.Icc 1 n,
                  (if t < r then (0 : ℚ) else
                    (((Y.filter (G.Adj x)).card.choose r * (n - (Y.filter (G.Adj x)).card).choose (t - r) : ℕ) : ℚ)) /
                    ((t * n.choose t : ℕ) : ℚ) =
                  ∑ t ∈ Finset.Icc r n,
                    (((Y.filter (G.Adj x)).card.choose r * (n - (Y.filter (G.Adj x)).card).choose (t - r) : ℕ) : ℚ) /
                    ((t * n.choose t : ℕ) : ℚ) := by
                rw [← Finset.sum_subset (show Finset.Icc r n ⊆ Finset.Icc 1 n by
                  intro t ht; rw [mem_Icc] at ht ⊢; omega)]
                · refine Finset.sum_congr rfl fun t ht => ?_
                  rw [mem_Icc] at ht; simp [show ¬ t < r by omega]
                · intro t ht hnot
                  rw [mem_Icc] at ht hnot
                  simp [show t < r by omega]
              rw [hsplit]
              exact hypergeom_inv_sum_Icc n (Y.filter (G.Adj x)).card r hr hrd hdn
      _ = (X.card : ℚ) / (r : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Compare with sum of lam (= lam * n)
  have hlam_sum :
      ∑ t ∈ Finset.Icc 1 n,
        (∑ B ∈ Y.powersetCard t, ((lam * B.card : ℕ) : ℚ)) / ((t * n.choose t : ℕ) : ℚ) =
      (lam : ℚ) * (n : ℚ) := by
    have heach : ∀ t ∈ Finset.Icc 1 n,
        (∑ B ∈ Y.powersetCard t, ((lam * B.card : ℕ) : ℚ)) / ((t * n.choose t : ℕ) : ℚ) =
        (lam : ℚ) := by
      intro t ht
      rw [mem_Icc] at ht
      have hconst : ∑ B ∈ Y.powersetCard t, ((lam * B.card : ℕ) : ℚ) =
          (n.choose t : ℚ) * (lam : ℚ) * (t : ℚ) := by
        have h1 : ∑ B ∈ Y.powersetCard t, ((lam * B.card : ℕ) : ℚ) =
            ∑ _B ∈ Y.powersetCard t, (lam : ℚ) * (t : ℚ) := by
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [(mem_powersetCard.mp hB).2]; push_cast; rfl
        rw [h1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
      rw [hconst]
      have htpos : (t : ℚ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have hcpos : (n.choose t : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht.2).ne'
      push_cast
      field_simp [htpos, hcpos]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp [show n + 1 - 1 = n by omega, mul_comm]
  have hge : ∑ t ∈ Finset.Icc 1 n,
        (∑ B ∈ Y.powersetCard t, ((lam * B.card : ℕ) : ℚ)) / ((t * n.choose t : ℕ) : ℚ) ≤
      ∑ t ∈ Finset.Icc 1 n,
        (∑ B ∈ Y.powersetCard t, ((Aof B).card : ℚ)) / ((t * n.choose t : ℕ) : ℚ) := by
    rw [hlam_sum, havg_sum]
    have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    rw [le_div_iff₀ hrpos]
    have hq : (r : ℚ) * (lam : ℚ) * (n : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast hsize
    linarith
  have hex_tB : ∃ t ∈ Finset.Icc 1 n, ∃ B ∈ Y.powersetCard t, lam * B.card ≤ (Aof B).card := by
    by_contra! hall
    have hlt_all : ∀ t ∈ Finset.Icc 1 n,
        (∑ B ∈ Y.powersetCard t, ((Aof B).card : ℚ)) / ((t * n.choose t : ℕ) : ℚ) <
        (∑ B ∈ Y.powersetCard t, ((lam * B.card : ℕ) : ℚ)) / ((t * n.choose t : ℕ) : ℚ) := by
      intro t ht
      rw [mem_Icc] at ht
      have hden : (0 : ℚ) < ((t * n.choose t : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos ht.2)
      refine div_lt_div_of_pos_right ?_ hden
      have hne : (Y.powersetCard t).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_powersetCard]; exact Nat.choose_pos ht.2)
      exact Finset.sum_lt_sum_of_nonempty hne fun B hB => by
        exact_mod_cast hall t (mem_Icc.mpr ht) B hB
    have hlt_sum := Finset.sum_lt_sum_of_nonempty (⟨1, mem_Icc.mpr ⟨le_rfl, hn_pos⟩⟩) hlt_all
    linarith
  obtain ⟨t, ht, B, hB, hcard_ge⟩ := hex_tB
  rw [mem_Icc] at ht
  rw [mem_powersetCard] at hB
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hAne : (Aof B).Nonempty := Finset.card_pos.mp (by nlinarith only [hlam, hB, ht, hcard_ge])
  exact ⟨Aof B, B, filter_subset _ _, hB.1, hAne, hBne, hcard_ge, fun a ha => (mem_filter.mp ha).2⟩

/-! ## Step 4: Random `R`-partition and 15-line iterative light-fiber pruning -/

private lemma exists_rpart {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {R : ℕ} (hR : 1 ≤ R)
    (hreg : ∀ a ∈ A, (B.filter (G.Adj a)).card = R) :
    ∃ (φ : B → Fin R) (A0 : Finset V), A0 ⊆ A ∧
      A.card ≤ R ^ R * A0.card ∧
      ∀ a ∈ A0, ∀ i : Fin R, ∃! b : B, G.Adj a b.1 ∧ φ b = i := by
  have : NeZero R := ⟨by omega⟩
  let good (φ : B → Fin R) : Finset V :=
    A.filter fun a => ∀ i : Fin R, ∃ b : B, G.Adj a b.1 ∧ φ b = i
  have huniq : ∀ (φ : B → Fin R) (a : V), a ∈ good φ →
      ∀ i : Fin R, ∃! b : B, G.Adj a b.1 ∧ φ b = i := by
    intro φ a ha i
    obtain ⟨haA, hsurj⟩ := mem_filter.mp ha
    let S : Finset B := Finset.univ.filter fun b : B => G.Adj a b.1
    have hS_card : S.card = R := by
      rw [← hreg a haA]
      refine Finset.card_bij (fun b _ => b.1) (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (mem_filter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
    have hmap : S.image φ = Finset.univ := by
      ext j; simp only [mem_image, mem_univ, iff_true]
      obtain ⟨b, hadj, hφb⟩ := hsurj j
      exact ⟨b, mem_filter.mpr ⟨mem_univ _, hadj⟩, hφb⟩
    have hinj : Set.InjOn φ S := by
      have hcard_eq : (S.image φ).card = S.card := by
        rw [hmap, card_univ, Fintype.card_fin, hS_card]
      exact Finset.injOn_of_card_image_eq hcard_eq
    obtain ⟨b, hadj, hφb⟩ := hsurj i
    refine ⟨b, ⟨hadj, hφb⟩, fun b' ⟨hadj', hφb'⟩ => ?_⟩
    exact hinj (mem_filter.mpr ⟨mem_univ _, hadj'⟩) (mem_filter.mpr ⟨mem_univ _, hadj⟩) (hφb'.trans hφb.symm)
  -- For each a ∈ A, count φ : B → Fin R with a ∈ good φ: at least R^(|B| - R) (in fact R! * R^(|B|-R))
  have hcount_each : ∀ a ∈ A,
      Fintype.card (B → Fin R) ≤ R ^ R * (Finset.univ.filter fun φ : B → Fin R => a ∈ good φ).card := by
    intro a ha
    let S : Finset B := Finset.univ.filter fun b : B => G.Adj a b.1
    have hS_card : S.card = R := by
      rw [← hreg a ha]
      refine Finset.card_bij (fun b _ => b.1) (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (mem_filter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
    let eS : S ≃ Fin R := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])
    let T := {b : B // b ∉ S}
    have hT_card : Fintype.card T + R = Fintype.card B := by
      have h1 : Fintype.card T = (Finset.univ \ S).card := by
        rw [Fintype.card_subtype]
        congr 1; ext b; simp
      rw [h1, Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ S), Finset.card_univ, hS_card]
      have : R ≤ Fintype.card B := hS_card ▸ card_le_univ S
      omega
    -- Every ψ : T → Fin R extends to a good φ (using eS on S)!
    have hle_good : Fintype.card (T → Fin R) ≤ (Finset.univ.filter fun φ : B → Fin R => a ∈ good φ).card := by
      refine Finset.card_le_card_of_injOn
        (fun ψ b => if hb : b ∈ S then eS ⟨b, hb⟩ else ψ ⟨b, hb⟩) ?_ ?_
      · intro ψ _
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, mem_filter.mpr ⟨ha, fun i => ?_⟩⟩
        let b := (eS.symm i).1
        have hbS : b ∈ S := (eS.symm i).2
        refine ⟨b, (mem_filter.mp hbS).2, ?_⟩
        simp [b, hbS]
      · intro ψ₁ _ ψ₂ _ heq
        ext ⟨b, hb⟩
        have := congrFun heq b
        simp [hb] at this
        exact congrArg Fin.val this
    have htot : Fintype.card (B → Fin R) = R ^ R * Fintype.card (T → Fin R) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [← hT_card, pow_add, mul_comm]
    rw [htot]
    exact Nat.mul_le_mul_left (R ^ R) hle_good
  have hsum : A.card * Fintype.card (B → Fin R) ≤ R ^ R * ∑ φ : B → Fin R, (good φ).card := by
    have hswap : ∑ φ : B → Fin R, (good φ).card =
        ∑ a ∈ A, (Finset.univ.filter fun φ : B → Fin R => a ∈ good φ).card := by
      simp_rw [good, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      refine Finset.sum_congr rfl fun φ _ => ?_
      simp only [mem_filter, ha, true_and]
    rw [hswap, Finset.mul_sum]
    calc
      A.card * Fintype.card (B → Fin R) = ∑ _a ∈ A, Fintype.card (B → Fin R) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A, R ^ R * (Finset.univ.filter fun φ : B → Fin R => a ∈ good φ).card :=
        Finset.sum_le_sum hcount_each
  have hex_φ : ∃ φ : B → Fin R, A.card ≤ R ^ R * (good φ).card := by
    by_contra! hall
    have hlt : ∑ φ : B → Fin R, R ^ R * (good φ).card <
        ∑ _φ : B → Fin R, A.card := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun φ _ => hall φ
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
    nlinarith only [hsum, hlt]
  obtain ⟨φ, hφ⟩ := hex_φ
  exact ⟨φ, good φ, filter_subset _ _, hφ, huniq φ⟩

/-- 15-line iterative light-fiber pruning (strong pairwise Füredi lemma). -/
private lemma pairwise_partition {V : Type} [DecidableEq V] {R t : ℕ}
    (hR : 1 ≤ R) (ht : 2 ≤ t) (f : Fin R → V → V) :
    ∀ (k : ℕ) (P : Finset (Fin R × Fin R)), P.card = k →
      ∀ (A : Finset V),
        (∀ p : Fin R × Fin R, p.1 < p.2 → p ∉ P →
          ∀ a₁ ∈ A, ∀ a₂ ∈ A, f p.1 a₁ = f p.1 a₂ → f p.2 a₁ = f p.2 a₂ → a₁ = a₂) →
        ∃ (A' : Finset V) (P' : Finset (Fin R × Fin R)),
          A' ⊆ A ∧ P' ⊆ P ∧
          A.card ≤ (2 * R ^ 2 * t) ^ k * A'.card ∧
          (∀ p : Fin R × Fin R, p.1 < p.2 → p ∉ P' →
            ∀ a₁ ∈ A', ∀ a₂ ∈ A', f p.1 a₁ = f p.1 a₂ → f p.2 a₁ = f p.2 a₂ → a₁ = a₂) ∧
          (∀ p ∈ P', ∀ a ∈ A',
            t ≤ (A'.filter fun a' => f p.1 a' = f p.1 a ∧ f p.2 a' = f p.2 a).card) := by
  intro k
  induction k with
  | zero =>
    intro P hP A hinj
    have hPe : P = ∅ := Finset.card_eq_zero.mp hP
    subst hPe
    exact ⟨A, ∅, Subset.rfl, Subset.rfl, by simp, hinj, fun p hp => by cases hp⟩
  | succ k ih =>
    intro P hP A hinj
    -- Iterative pruning on A: maintain current set G and deleted-per-pair buckets D : Fin R × Fin R → Finset V
    -- Invariant: every bucket D p has ALL fibers of size < t, and for each p, distinct deleted fibers have distinct values!
    -- Even cleaner: track `rep : Fin R × Fin R → Finset V` (at most 1 representative per deleted fiber!)
    -- with invariant:
    --   (1) G ⊆ A
    --   (2) ∀ p ∈ P, rep p ⊆ A ∧ (a ↦ (f p.1 a, f p.2 a)) is injective on rep p
    --   (3) ∀ p ∈ P, ∀ a ∈ rep p, ∀ g ∈ G, ¬ (f p.1 g = f p.1 a ∧ f p.2 g = f p.2 a)
    --   (4) A.card ≤ G.card + t * ∑ p ∈ P, (rep p).card
    have hprune : ∀ (m : ℕ) (G : Finset V) (rep : Fin R × Fin R → Finset V),
        G.card = m → G ⊆ A →
        (∀ p ∈ P, rep p ⊆ A ∧
          (∀ a₁ ∈ rep p, ∀ a₂ ∈ rep p, f p.1 a₁ = f p.1 a₂ → f p.2 a₁ = f p.2 a₂ → a₁ = a₂) ∧
          (∀ a ∈ rep p, ∀ g ∈ G, ¬ (f p.1 g = f p.1 a ∧ f p.2 g = f p.2 a))) →
        A.card ≤ G.card + t * ∑ p ∈ P, (rep p).card →
        ∃ (G' : Finset V) (rep' : Fin R × Fin R → Finset V),
          G' ⊆ A ∧
          (∀ p ∈ P, rep' p ⊆ A ∧
            (∀ a₁ ∈ rep' p, ∀ a₂ ∈ rep' p, f p.1 a₁ = f p.1 a₂ → f p.2 a₁ = f p.2 a₂ → a₁ = a₂)) ∧
          A.card ≤ G'.card + t * ∑ p ∈ P, (rep' p).card ∧
          (∀ p ∈ P, ∀ g ∈ G',
            t ≤ (G'.filter fun g' => f p.1 g' = f p.1 g ∧ f p.2 g' = f p.2 g).card) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro G rep hGm hGA hinv hbound
        by_cases hbad : ∃ p ∈ P, ∃ g ∈ G,
            (G.filter fun g' => f p.1 g' = f p.1 g ∧ f p.2 g' = f p.2 g).card < t
        · obtain ⟨p0, hp0, g0, hg0, hlt⟩ := hbad
          let F := G.filter fun g' => f p0.1 g' = f p0.1 g0 ∧ f p0.2 g' = f p0.2 g0
          have hg0F : g0 ∈ F := mem_filter.mpr ⟨hg0, rfl, rfl⟩
          have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨g0, hg0F⟩
          let G1 := G \ F
          have hFsub : F ⊆ G := filter_subset _ G
          have hG1_lt : G1.card < m := by
            dsimp only [G1]
            have := Finset.card_sdiff_add_card_eq_card hFsub
            omega
          have hg0_not : g0 ∉ rep p0 := fun h => (hinv p0 hp0).2.2 g0 h g0 hg0 ⟨rfl, rfl⟩
          let rep1 : Fin R × Fin R → Finset V := fun p => if p = p0 then insert g0 (rep p0) else rep p
          have hsum_rep : ∑ p ∈ P, (rep1 p).card = (∑ p ∈ P, (rep p).card) + 1 := by
            rw [← Finset.add_sum_erase P (fun p => (rep1 p).card) hp0,
                ← Finset.add_sum_erase P (fun p => (rep p).card) hp0]
            have hrest : ∑ p ∈ P.erase p0, (rep1 p).card = ∑ p ∈ P.erase p0, (rep p).card := by
              refine Finset.sum_congr rfl fun p hp => ?_
              simp [rep1, (mem_erase.mp hp).1]
            rw [hrest]
            simp only [rep1, ↓reduceIte, card_insert_of_notMem hg0_not]
            omega
          have hG1_bound : A.card ≤ G1.card + t * ∑ p ∈ P, (rep1 p).card := by
            have hG1_card : G1.card + F.card = G.card :=
              Finset.card_sdiff_add_card_eq_card (filter_subset _ G)
            have hFlt : F.card < t := hlt
            rw [hsum_rep, Nat.mul_add, mul_one]
            omega
          refine ihm G1.card hG1_lt G1 rep1 rfl (sdiff_subset.trans hGA) ?_ hG1_bound
          intro p hp
          by_cases hpp : p = p0
          · subst hpp
            simp only [rep1, ↓reduceIte]
            refine ⟨insert_subset (hGA hg0) (hinv p hp).1, ?_, ?_⟩
            · intro a₁ ha₁ a₂ ha₂ h1 h2
              rcases mem_insert.mp ha₁ with rfl | ha₁' <;> rcases mem_insert.mp ha₂ with rfl | ha₂'
              · rfl
              · exact absurd ⟨h1, h2⟩ ((hinv p hp).2.2 a₂ ha₂' a₁ hg0)
              · exact absurd ⟨h1.symm, h2.symm⟩ ((hinv p hp).2.2 a₁ ha₁' a₂ hg0)
              · exact (hinv p hp).2.1 a₁ ha₁' a₂ ha₂' h1 h2
            · intro a ha g hg ⟨h1, h2⟩
              have hgG : g ∈ G := (mem_sdiff.mp hg).1
              have hgnotF : g ∉ F := (mem_sdiff.mp hg).2
              rcases mem_insert.mp ha with rfl | ha'
              · exact hgnotF (mem_filter.mpr ⟨hgG, h1, h2⟩)
              · exact (hinv p hp).2.2 a ha' g hgG ⟨h1, h2⟩
          · simp only [rep1, hpp, ↓reduceIte]
            exact ⟨(hinv p hp).1, (hinv p hp).2.1, fun a ha g hg => (hinv p hp).2.2 a ha g (mem_sdiff.mp hg).1⟩
        · push Not at hbad
          exact ⟨G, rep, hGA, fun p hp => ⟨(hinv p hp).1, (hinv p hp).2.1⟩, hbound, hbad⟩
    obtain ⟨G', rep', hG'A, hrep', hbound, hG'heavy⟩ :=
      hprune A.card A (fun _ => ∅) rfl Subset.rfl (fun _ _ => ⟨empty_subset _, by simp, by simp⟩) (by simp)
    by_cases hhalf : A.card ≤ 2 * G'.card
    · refine ⟨G', P, hG'A, Subset.rfl, ?_, ?_, hG'heavy⟩
      · have h1 : 2 ≤ (2 * R ^ 2 * t) ^ (k + 1) := by
          have hb : 2 ≤ 2 * R ^ 2 * t := by nlinarith only [hR, ht]
          exact le_trans hb (Nat.le_self_pow (by omega) _)
        exact hhalf.trans (Nat.mul_le_mul_right G'.card h1)
      · intro p hlt hp a₁ ha₁ a₂ ha₂; exact hinj p hlt hp a₁ (hG'A ha₁) a₂ (hG'A ha₂)
    · -- At least half deleted: pigeonhole over p ∈ P!
      have hdel : A.card ≤ 2 * (t * ∑ p ∈ P, (rep' p).card) := by omega
      have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
      have hex_p : ∃ p0 ∈ P, A.card ≤ 2 * P.card * t * (rep' p0).card := by
        by_contra! hall
        have hlt := Finset.sum_lt_sum_of_nonempty hPne fun p hp => hall p hp
        rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hlt
        have hle_mul : P.card * A.card ≤ 2 * P.card * t * ∑ p ∈ P, (rep' p).card := by
          calc
            P.card * A.card ≤ P.card * (2 * (t * ∑ p ∈ P, (rep' p).card)) := Nat.mul_le_mul_left _ hdel
            _ = 2 * P.card * t * ∑ p ∈ P, (rep' p).card := by ring
        omega
      obtain ⟨p0, hp0, hp0_big⟩ := hex_p
      have hP_le : P.card ≤ R ^ 2 := by
        have hsub : P ⊆ (Finset.univ : Finset (Fin R × Fin R)) := subset_univ P
        exact (card_le_card hsub).trans (by simp [sq])
      have hstep_size : A.card ≤ 2 * R ^ 2 * t * (rep' p0).card := by
        calc
          A.card ≤ 2 * P.card * t * (rep' p0).card := hp0_big
          _ ≤ 2 * R ^ 2 * t * (rep' p0).card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hP_le))
      let P1 := P.erase p0
      have hP1_card : P1.card = k := by rw [card_erase_of_mem hp0, hP]; omega
      have hinj1 : ∀ p : Fin R × Fin R, p.1 < p.2 → p ∉ P1 →
          ∀ a₁ ∈ rep' p0, ∀ a₂ ∈ rep' p0, f p.1 a₁ = f p.1 a₂ → f p.2 a₁ = f p.2 a₂ → a₁ = a₂ := by
        intro p hlt hp a₁ ha₁ a₂ ha₂ h1 h2
        by_cases hpp : p = p0
        · subst hpp; exact (hrep' p hp0).2 a₁ ha₁ a₂ ha₂ h1 h2
        · have hpnotP : p ∉ P := fun hm => hp (mem_erase.mpr ⟨hpp, hm⟩)
          exact hinj p hlt hpnotP a₁ ((hrep' p0 hp0).1 ha₁) a₂ ((hrep' p0 hp0).1 ha₂) h1 h2
      obtain ⟨A', P', hA'sub, hP'sub, hA'size, hA'inj, hA'heavy⟩ := ih P1 hP1_card (rep' p0) hinj1
      refine ⟨A', P', hA'sub.trans (hrep' p0 hp0).1, hP'sub.trans (erase_subset _ _), ?_, hA'inj, hA'heavy⟩
      rw [pow_succ']
      calc
        A.card ≤ 2 * R ^ 2 * t * (rep' p0).card := hstep_size
        _ ≤ 2 * R ^ 2 * t * ((2 * R ^ 2 * t) ^ k * A'.card) := Nat.mul_le_mul_left _ hA'size
        _ = 2 * R ^ 2 * t * (2 * R ^ 2 * t) ^ k * A'.card := by ring

/-! ## Step 5: Greedy independent set / high-degree vertex, girth 6, and `prop_g6` -/

private lemma graph_indep_or_deg {R r : ℕ} (_hr : 1 ≤ r) (hR : r * r ≤ R)
    (adj : Fin R → Fin R → Prop) [DecidableRel adj] (hsym : ∀ {x y}, adj x y → adj y x) :
    (∃ I : Finset (Fin R), I.card = r ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ adj i j) ∨
    (∃ k : Fin R, ∃ J : Finset (Fin R), k ∉ J ∧ J.card = r ∧ ∀ j ∈ J, adj k j) := by
  by_cases hdeg : ∃ k : Fin R, r ≤ (Finset.univ.filter fun j : Fin R => j ≠ k ∧ adj k j).card
  · right
    obtain ⟨k, hk⟩ := hdeg
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hk
    refine ⟨k, J, fun hm => (mem_filter.mp (hJsub hm)).2.1 rfl, hJcard,
      fun j hj => (mem_filter.mp (hJsub hj)).2.2⟩
  · left
    push Not at hdeg
    -- Build independent set of size m <= r greedily from remaining pool of size >= R - m * r
    have hbuild : ∀ m ≤ r,
        ∃ I : Finset (Fin R), I.card = m ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ adj i j) := by
      intro m hm
      induction m with
      | zero => exact ⟨∅, rfl, by simp⟩
      | succ m ih =>
        obtain ⟨I, hIcard, hIindep⟩ := ih (by omega)
        let bad : Finset (Fin R) :=
          I.biUnion fun i => insert i (Finset.univ.filter fun j : Fin R => j ≠ i ∧ adj i j)
        have hbad_card : bad.card ≤ m * r := by
          calc
            bad.card ≤ ∑ i ∈ I, (insert i (Finset.univ.filter fun j : Fin R => j ≠ i ∧ adj i j)).card :=
              card_biUnion_le
            _ ≤ ∑ _i ∈ I, r := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := card_insert_le i (Finset.univ.filter fun j : Fin R => j ≠ i ∧ adj i j)
              have h2 := hdeg i
              omega
            _ = m * r := by rw [Finset.sum_const, smul_eq_mul, hIcard]
        have hrem_pos : 0 < ((Finset.univ : Finset (Fin R)) \ bad).card := by
          rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]
          have hlt : bad.card < R := by nlinarith only [hR, hm, hbad_card]
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hrem_pos
        have hv_not : v ∉ bad := (mem_sdiff.mp hv).2
        have hv_notI : v ∉ I := fun h => hv_not (mem_biUnion.mpr ⟨v, h, mem_insert_self _ _⟩)
        refine ⟨insert v I, by rw [card_insert_of_notMem hv_notI, hIcard], ?_⟩
        intro i hi j hj hne hadj
        rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
        · exact hne rfl
        · exact hv_not (mem_biUnion.mpr ⟨j, hj', mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hne, hsym hadj⟩)⟩)
        · exact hv_not (mem_biUnion.mpr ⟨i, hi', mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hne.symm, hadj⟩)⟩)
        · exact hIindep i hi' j hj' hne hadj
    exact hbuild r le_rfl

private lemma walk_parity_bipartite {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {s : Set V} (hs : s = (A ∪ B : Finset V))
    {u v : s} (w : (G.induce s).Walk u v) :
    (u.1 ∈ A ↔ v.1 ∈ A) ↔ Even w.length := by
  have hflip : ∀ {x y : s}, (G.induce s).Adj x y → (x.1 ∈ A ↔ y.1 ∉ A) := by
    intro x y hxy
    have hx : x.1 ∈ A ∨ x.1 ∈ B := mem_union.mp (by rw [← Finset.mem_coe, ← hs]; exact x.2)
    have hy : y.1 ∈ A ∨ y.1 ∈ B := mem_union.mp (by rw [← Finset.mem_coe, ← hs]; exact y.2)
    rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
    · exact absurd hxy (hA x.1 hxA y.1 hyA)
    · exact ⟨fun _ hyA' => (disjoint_left.mp hdisj) hyA' hyB, fun _ => hxA⟩
    · exact ⟨fun hxA' => absurd hxA' (disjoint_right.mp hdisj hxB), fun hy' => absurd hyA hy'⟩
    · exact absurd hxy (hB x.1 hxB y.1 hyB)
  induction w with
  | nil => simp
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    have hf := hflip hxy
    tauto

private lemma egirth_ge_six_of_c4_free {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC4 : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
      G.Adj a₁ b₁ → G.Adj a₁ b₂ → G.Adj a₂ b₁ → G.Adj a₂ b₂ → a₁ = a₂ ∨ b₁ = b₂) :
    (6 : ℕ∞) ≤ (G.induce ((A ∪ B : Finset V) : Set V)).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v w hw
  have hge3 : 3 ≤ w.length := hw.three_le_length
  have heven : Even w.length :=
    (walk_parity_bipartite hdisj hA hB rfl w).mp Iff.rfl
  suffices h6 : 6 ≤ w.length by exact_mod_cast h6
  by_contra! hlt
  have hlen4 : w.length = 4 := by
    obtain ⟨m, hm⟩ := heven; omega
  -- Destructure walk of length 4: v -> x1 -> x2 -> x3 -> v
  cases w with
  | nil => simp at hlen4
  | cons h1 w1 =>
    cases w1 with
    | nil => simp at hlen4
    | cons h2 w2 =>
      cases w2 with
      | nil => simp at hlen4
      | cons h3 w3 =>
        cases w3 with
        | nil => simp at hlen4
        | cons h4 w4 =>
          cases w4 with
          | cons _ _ => simp at hlen4
          | nil =>
            -- Vertices are v, x1, x2, x3
            have hnodup := hw.support_nodup
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
            obtain ⟨⟨hx12, hx13, _⟩, ⟨hx23, hx2v⟩, _, _⟩ := hnodup
            have hne_v2 : v.1 ≠ _ := fun h => hx2v (Subtype.ext h.symm)
            have hne_13 : _ ≠ _ := fun h => hx13 (Subtype.ext h)
            have hmem : ∀ z : ((A ∪ B : Finset V) : Set V), z.1 ∈ A ∨ z.1 ∈ B := fun z =>
              mem_union.mp (Finset.mem_coe.mp z.2)
            rcases hmem v with hvA | hvB
            · -- v ∈ A ⇒ x1 ∈ B, x2 ∈ A, x3 ∈ B
              have hx1B : _ ∈ B := (hmem _).resolve_left fun h => hA _ hvA _ h h1
              have hx2A : _ ∈ A := (hmem _).resolve_right fun h => hB _ hx1B _ h h2
              have hx3B : _ ∈ B := (hmem _).resolve_left fun h => hA _ hx2A _ h h3
              rcases hC4 _ hvA _ hx2A _ hx1B _ hx3B h1 ((G.adj_comm _ _).mp h4) ((G.adj_comm _ _).mp h2) h3 with heq | heq
              · exact hne_v2 heq
              · exact hne_13 heq
            · -- v ∈ B ⇒ x1 ∈ A, x2 ∈ B, x3 ∈ A
              have hx1A : _ ∈ A := (hmem _).resolve_right fun h => hB _ hvB _ h h1
              have hx2B : _ ∈ B := (hmem _).resolve_left fun h => hA _ hx1A _ h h2
              have hx3A : _ ∈ A := (hmem _).resolve_right fun h => hB _ hx2B _ h h3
              rcases hC4 _ hx1A _ hx3A _ hvB _ hx2B ((G.adj_comm _ _).mp h1) h2 h4 ((G.adj_comm _ _).mp h3) with heq | heq
              · exact hne_13 heq
              · exact hne_v2 heq

private lemma avgDegree_induce_bip_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {r : ℕ} (hAne : A.Nonempty) (hBA : B.card ≤ A.card)
    (hreg : ∀ a ∈ A, (B.filter (G.Adj a)).card = r) :
    (r : ℚ) ≤ avgDegree (G.induce ((A ∪ B : Finset V) : Set V)) := by
  let S : Finset V := A ∪ B
  let H := G.induce (S : Set V)
  have hVcard : Nat.card (S : Set V) = S.card := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card S = S.card
    exact Fintype.card_coe S
  have hSpos : 0 < S.card := by
    rw [card_union_of_disjoint hdisj]
    have := Finset.card_pos.mpr hAne; omega
  have h2E : 2 * H.edgeSet.ncard = ∑ v : (S : Set V), (Finset.univ.filter (H.Adj v)).card :=
    twice_card_edges_eq_sum_deg H
  -- Every a ∈ A has r neighbors in B ⊆ S, and edges between A and B contribute 2 * r * |A| to sum of degrees
  have hsum_deg : 2 * r * A.card ≤ ∑ v : (S : Set V), (Finset.univ.filter (H.Adj v)).card := by
    have hsplit : ∑ v : (S : Set V), (Finset.univ.filter (H.Adj v)).card =
        ∑ v ∈ S, (S.filter (G.Adj v)).card := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_bij (fun v _ => v) (fun _ _ => mem_univ _) (fun _ _ _ _ h => h)
        (fun v _ => ⟨v, mem_univ _, rfl⟩) fun v _ => ?_
      refine Finset.card_bij (fun w _ => w.1)
        (fun w hw => mem_filter.mpr ⟨w.2, (mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => ⟨⟨u, (mem_filter.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩)
    rw [hsplit, Finset.sum_union hdisj]
    have hAdeg : ∀ a ∈ A, (S.filter (G.Adj a)).card = r := by
      intro a ha
      rw [← hreg a ha]
      congr 1; ext w
      simp only [S, mem_filter, mem_union]
      exact ⟨fun ⟨h, hadj⟩ => ⟨h.resolve_left fun hwA => hA a ha w hwA hadj, hadj⟩,
             fun ⟨hwB, hadj⟩ => ⟨Or.inr hwB, hadj⟩⟩
    have hBdeg : ∑ b ∈ B, (S.filter (G.Adj b)).card = r * A.card := by
      have h1 : ∀ b ∈ B, (S.filter (G.Adj b)).card = (A.filter (G.Adj b)).card := by
        intro b hb; congr 1; ext w
        simp only [S, mem_filter, mem_union]
        exact ⟨fun ⟨h, hadj⟩ => ⟨h.resolve_right fun hwB => hB b hb w hwB hadj, hadj⟩,
               fun ⟨hwA, hadj⟩ => ⟨Or.inl hwA, hadj⟩⟩
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have h2 : ∀ a ∈ A, (∑ b ∈ B, if G.Adj b a then 1 else 0) = r := by
        intro a ha
        rw [← hreg a ha, Finset.card_filter]
        refine Finset.sum_congr rfl fun b _ => by simp [G.adj_comm]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hAdeg, Finset.sum_const, smul_eq_mul, hBdeg]
    ring_nf; omega
  have hScard : S.card ≤ 2 * A.card := by rw [card_union_of_disjoint hdisj]; omega
  unfold avgDegree
  rw [hVcard]
  have hSpos_q : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast hSpos
  rw [le_div_iff₀ hSpos_q]
  have hnat : r * S.card ≤ 2 * H.edgeSet.ncard := by rw [h2E]; nlinarith only [hScard, hsum_deg]
  exact_mod_cast hnat

private def R_step (r : ℕ) : ℕ := r * r

private def Lam_step (r lam : ℕ) : ℕ :=
  let R := R_step r
  let t := lam * r + 1
  R ^ R * (2 * R ^ 2 * t) ^ (R ^ 2)

private lemma prop_g6 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {r lam : ℕ} (hr : 1 ≤ r) (hlam : 1 ≤ lam)
    (_hAne : A.Nonempty) (hBne : B.Nonempty)
    (hsize : Lam_step r lam * B.card ≤ A.card)
    (hreg : ∀ a ∈ A, (B.filter (G.Adj a)).card = R_step r) :
    (∃ s : Set V, (r : ℚ) ≤ avgDegree (G.induce s) ∧ (6 : ℕ∞) ≤ (G.induce s).egirth) ∨
    (∃ b ∈ B, ∃ A' B' : Finset V,
      A' ⊆ A ∧ B' ⊆ B.erase b ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (∀ a ∈ A', G.Adj a b) ∧
      lam * B'.card ≤ A'.card ∧
      ∀ a ∈ A', (B'.filter (G.Adj a)).card = r) := by
  let R := R_step r
  let t := lam * r + 1
  have hR : 1 ≤ R := by dsimp [R, R_step]; nlinarith only [hr]
  have ht : 2 ≤ t := by dsimp [t]; nlinarith only [hr, hlam]
  obtain ⟨φ, A0, hA0A, hA0size, hA0uniq⟩ := exists_rpart G hR hreg
  -- Define coordinate maps f : Fin R → V → V on A0
  let f (i : Fin R) (a : V) : V :=
    if h : a ∈ A0 then (Classical.choose (hA0uniq a h i)).1 else a
  have hf_spec : ∀ a ∈ A0, ∀ i : Fin R,
      ∃ hb : f i a ∈ B, G.Adj a (f i a) ∧ φ ⟨f i a, hb⟩ = i := by
    intro a ha i
    have hsp := (Classical.choose_spec (hA0uniq a ha i)).1
    refine ⟨by simp [f, ha], ?_, ?_⟩
    · simp only [f, ha, ↓reduceDIte]; exact hsp.1
    · simp only [f, ha, ↓reduceDIte]; exact hsp.2
  have hf_uniq : ∀ a ∈ A0, ∀ i : Fin R, ∀ b : B, G.Adj a b.1 → φ b = i → b.1 = f i a := by
    intro a ha i b hadj hφb
    have hu := (Classical.choose_spec (hA0uniq a ha i)).2 b ⟨hadj, hφb⟩
    simp only [f, ha, ↓reduceDIte]
    exact congrArg Subtype.val hu
  let Pall : Finset (Fin R × Fin R) := Finset.univ.filter fun p => p.1 < p.2
  have hPall_le : Pall.card ≤ R ^ 2 := by
    exact (card_le_card (subset_univ _)).trans (by simp [sq])
  obtain ⟨A1, P', hA1sub, hP'sub, hA1size, hA1inj, hA1heavy⟩ :=
    pairwise_partition hR ht f Pall.card Pall rfl A0 (fun p hlt hnot => absurd (mem_filter.mpr ⟨mem_univ p, hlt⟩) hnot)
  have hA1_ge_B : B.card ≤ A1.card := by
    have h1 : Lam_step r lam * B.card ≤ R ^ R * ((2 * R ^ 2 * t) ^ Pall.card * A1.card) := by
      calc
        Lam_step r lam * B.card ≤ A.card := hsize
        _ ≤ R ^ R * A0.card := hA0size
        _ ≤ R ^ R * ((2 * R ^ 2 * t) ^ Pall.card * A1.card) := Nat.mul_le_mul_left _ hA1size
    have hbase : 1 ≤ 2 * R ^ 2 * t := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hR)) (by omega)
    have h2 : R ^ R * (2 * R ^ 2 * t) ^ Pall.card ≤ Lam_step r lam := by
      change R ^ R * (2 * R ^ 2 * t) ^ Pall.card ≤ R ^ R * (2 * R ^ 2 * t) ^ (R ^ 2)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase hPall_le)
    have hpos : 0 < Lam_step r lam := by
      change 0 < R ^ R * (2 * R ^ 2 * t) ^ (R ^ 2)
      exact Nat.mul_pos (Nat.pow_pos hR) (Nat.pow_pos hbase)
    have h3 : Lam_step r lam * B.card ≤ Lam_step r lam * A1.card := by
      calc
        Lam_step r lam * B.card ≤ R ^ R * (2 * R ^ 2 * t) ^ Pall.card * A1.card := by linarith
        _ ≤ Lam_step r lam * A1.card := Nat.mul_le_mul_right _ h2
    exact Nat.le_of_mul_le_mul_left h3 hpos
  have hA1ne : A1.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hBne) hA1_ge_B)
  -- Auxiliary graph H on Fin R
  let adjH (i j : Fin R) : Prop := (i, j) ∈ P' ∨ (j, i) ∈ P'
  have hsymH : ∀ {x y}, adjH x y → adjH y x := fun h => h.symm
  rcases @graph_indep_or_deg R r hr (le_refl (r * r)) adjH
      (fun i j => inferInstanceAs (Decidable ((i, j) ∈ P' ∨ (j, i) ∈ P'))) hsymH with
    ⟨I, hIcard, hIindep⟩ | ⟨k, J, hkJ, hJcard, hJadj⟩
  · -- Outcome (i): independent set I of size r gives C4-free induced subgraph of avgDeg >= r
    left
    let B' : Finset V := (Finset.univ.filter fun b : B => φ b ∈ I).map ⟨Subtype.val, Subtype.val_injective⟩
    have hB'sub : B' ⊆ B := by
      intro w hw; rw [mem_map] at hw; obtain ⟨b, _, rfl⟩ := hw; exact b.2
    have hB'reg : ∀ a ∈ A1, (B'.filter (G.Adj a)).card = r := by
      intro a ha1
      have ha0 : a ∈ A0 := hA1sub ha1
      rw [← hIcard]
      refine Finset.card_bij (fun b hb => φ ⟨b, hB'sub (mem_filter.mp hb).1⟩) ?_ ?_ ?_
      · intro b hb
        have hbB' := (mem_filter.mp hb).1
        rw [mem_map] at hbB'
        obtain ⟨b', hb', rfl⟩ := hbB'
        exact (mem_filter.mp hb').2
      · intro b₁ h₁ b₂ h₂ heq
        have h1 := mem_filter.mp h₁
        have h2 := mem_filter.mp h₂
        have hb1 := hf_uniq a ha0 _ ⟨b₁, hB'sub h1.1⟩ h1.2 rfl
        have hb2 := hf_uniq a ha0 _ ⟨b₂, hB'sub h2.1⟩ h2.2 heq.symm
        exact hb1.trans hb2.symm
      · intro i hi
        obtain ⟨hb, hadj, hφb⟩ := hf_spec a ha0 i
        refine ⟨f i a, mem_filter.mpr ⟨mem_map.mpr ⟨⟨f i a, hb⟩,
          mem_filter.mpr ⟨mem_univ _, hφb.symm ▸ hi⟩, rfl⟩, hadj⟩, hφb⟩
    refine ⟨((A1 ∪ B' : Finset V) : Set V), ?_, ?_⟩
    · exact avgDegree_induce_bip_ge G
        (Disjoint.mono (hA1sub.trans hA0A) hB'sub hdisj)
        (fun u hu v hv => hA u (hA0A (hA1sub hu)) v (hA0A (hA1sub hv)))
        (fun u hu v hv => hB u (hB'sub hu) v (hB'sub hv))
        hA1ne ((card_le_card hB'sub).trans hA1_ge_B) hB'reg
    · refine egirth_ge_six_of_c4_free G
        (Disjoint.mono (hA1sub.trans hA0A) hB'sub hdisj)
        (fun u hu v hv => hA u (hA0A (hA1sub hu)) v (hA0A (hA1sub hv)))
        (fun u hu v hv => hB u (hB'sub hu) v (hB'sub hv)) ?_
      intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ h11 h12 h21 h22
      by_cases hbe : b₁ = b₂
      · exact Or.inr hbe
      · left
        have hb1B := hB'sub hb₁
        have hb2B := hB'sub hb₂
        let i₁ := φ ⟨b₁, hb1B⟩
        let i₂ := φ ⟨b₂, hb2B⟩
        have hi1 : i₁ ∈ I := by
          rw [mem_map] at hb₁; obtain ⟨b, hb, rfl⟩ := hb₁; exact (mem_filter.mp hb).2
        have hi2 : i₂ ∈ I := by
          rw [mem_map] at hb₂; obtain ⟨b, hb, rfl⟩ := hb₂; exact (mem_filter.mp hb).2
        have h11' := hf_uniq a₁ (hA1sub ha₁) i₁ ⟨b₁, hb1B⟩ h11 rfl
        have h12' := hf_uniq a₁ (hA1sub ha₁) i₂ ⟨b₂, hb2B⟩ h12 rfl
        have h21' := hf_uniq a₂ (hA1sub ha₂) i₁ ⟨b₁, hb1B⟩ h21 rfl
        have h22' := hf_uniq a₂ (hA1sub ha₂) i₂ ⟨b₂, hb2B⟩ h22 rfl
        have hine : i₁ ≠ i₂ := fun he => hbe (h11'.trans (he ▸ h12'.symm))
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · have hnotP : (i₁, i₂) ∉ P' := fun hm => hIindep i₁ hi1 i₂ hi2 hine (Or.inl hm)
          exact hA1inj (i₁, i₂) hlt hnotP a₁ ha₁ a₂ ha₂ (h11'.symm.trans h21') (h12'.symm.trans h22')
        · have hnotP : (i₂, i₁) ∉ P' := fun hm => hIindep i₁ hi1 i₂ hi2 hine (Or.inr hm)
          exact hA1inj (i₂, i₁) hgt hnotP a₁ ha₁ a₂ ha₂ (h12'.symm.trans h22') (h11'.symm.trans h21')
  · -- Outcome (ii): vertex k with r neighbors J in H
    right
    obtain ⟨a0, ha0⟩ := hA1ne
    obtain ⟨hb_mem, _, hφb⟩ := hf_spec a0 (hA1sub ha0) k
    let b := f k a0
    let A' : Finset V := A1.filter fun a => f k a = b
    let B' : Finset V := A'.biUnion fun a => J.image fun j => f j a
    have ha0A' : a0 ∈ A' := mem_filter.mpr ⟨ha0, rfl⟩
    have hA'ne : A'.Nonempty := ⟨a0, ha0A'⟩
    have hA'sub : A' ⊆ A := (filter_subset _ _).trans (hA1sub.trans hA0A)
    have hA'adj : ∀ a ∈ A', G.Adj a b := by
      intro a ha
      have ha1 := (mem_filter.mp ha).1
      have hfk := (mem_filter.mp ha).2
      rw [← hfk]
      exact (hf_spec a (hA1sub ha1) k).2.1
    have hB'sub : B' ⊆ B.erase b := by
      intro u hu
      rw [mem_biUnion] at hu
      obtain ⟨a, ha, huJ⟩ := hu
      rw [mem_image] at huJ
      obtain ⟨j, hj, rfl⟩ := huJ
      obtain ⟨huB, _, hφu⟩ := hf_spec a (hA1sub (mem_filter.mp ha).1) j
      refine mem_erase.mpr ⟨fun heq => hkJ ?_, huB⟩
      have : j = k := by
        rw [← hφu, ← hφb]
        congr 1
        exact Subtype.ext heq
      rwa [← this]
    have hB'reg : ∀ a ∈ A', (B'.filter (G.Adj a)).card = r := by
      intro a ha
      have ha0' : a ∈ A0 := hA1sub (mem_filter.mp ha).1
      rw [← hJcard]
      refine Finset.card_bij (fun u hu => φ ⟨u, (mem_erase.mp (hB'sub (mem_filter.mp hu).1)).2⟩) ?_ ?_ ?_
      · intro u hu
        have huB' := (mem_filter.mp hu).1
        rw [mem_biUnion] at huB'
        obtain ⟨a', ha', huJ⟩ := huB'
        rw [mem_image] at huJ
        obtain ⟨j, hj, rfl⟩ := huJ
        have hφu := (hf_spec a' (hA1sub (mem_filter.mp ha').1) j).2.2
        rwa [hφu]
      · intro u₁ h₁ u₂ h₂ heq
        have h1 := mem_filter.mp h₁
        have h2 := mem_filter.mp h₂
        have hu1 := hf_uniq a ha0' _ ⟨u₁, (mem_erase.mp (hB'sub h1.1)).2⟩ h1.2 rfl
        have hu2 := hf_uniq a ha0' _ ⟨u₂, (mem_erase.mp (hB'sub h2.1)).2⟩ h2.2 heq.symm
        exact hu1.trans hu2.symm
      · intro j hj
        obtain ⟨huB, hadj, hφu⟩ := hf_spec a ha0' j
        refine ⟨f j a, mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨j, hj, rfl⟩⟩, hadj⟩, hφu⟩
    have hB'ne : B'.Nonempty := by
      have hcard := hB'reg a0 ha0A'
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (B'.filter (G.Adj a0)).card by omega)
      exact ⟨u, (mem_filter.mp hu).1⟩
    -- Every u ∈ B' has >= t neighbors in A'!
    have hB'deg : ∀ u ∈ B', t ≤ (A'.filter fun a => G.Adj a u).card := by
      intro u hu
      rw [mem_biUnion] at hu
      obtain ⟨a, ha, huJ⟩ := hu
      rw [mem_image] at huJ
      obtain ⟨j, hj, rfl⟩ := huJ
      have ha1 := (mem_filter.mp ha).1
      have hfk := (mem_filter.mp ha).2
      have hsub : (A1.filter fun a' => f k a' = f k a ∧ f j a' = f j a) ⊆
          (A'.filter fun a' => G.Adj a' (f j a)) := by
        intro a' ha'
        rw [mem_filter] at ha'
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha'.1, ha'.2.1.trans hfk⟩, ?_⟩
        rw [← ha'.2.2]
        exact (hf_spec a' (hA1sub ha'.1) j).2.1
      rcases hJadj j hj with hkj | hjk
      · exact (hA1heavy (k, j) hkj a ha1).trans (card_le_card hsub)
      · have hcomm : (A1.filter fun a' => f j a' = f j a ∧ f k a' = f k a) =
            (A1.filter fun a' => f k a' = f k a ∧ f j a' = f j a) := by
          ext a'; simp only [mem_filter]; tauto
        exact (hA1heavy (j, k) hjk a ha1).trans (by rw [hcomm]; exact card_le_card hsub)
    -- Double count edges between A' and B': r * |A'| >= t * |B'| >= lam * r * |B'|
    have hdouble : t * B'.card ≤ r * A'.card := by
      calc
        t * B'.card = ∑ _u ∈ B', t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ B', (A'.filter fun a => G.Adj a u).card := Finset.sum_le_sum hB'deg
        _ = ∑ a ∈ A', (B'.filter (G.Adj a)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ = r * A'.card := by
            rw [Finset.sum_congr rfl hB'reg, Finset.sum_const, smul_eq_mul, mul_comm]
    have hratio : lam * B'.card ≤ A'.card := by
      have : r * (lam * B'.card) ≤ r * A'.card := by dsimp [t] at hdouble; nlinarith only [hdouble]
      exact Nat.le_of_mul_le_mul_left this hr
    exact ⟨b, hb_mem, A', B', hA'sub, hB'sub, hA'ne, hB'ne, hA'adj, hratio, hB'reg⟩

/-! ## Step 6: Recursive `K_{t, s}` extraction and final theorem -/

private def paramsT (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (t, t)
  | s + 1 =>
    let p := paramsT t s
    (R_step p.1, Lam_step p.1 p.2)

private lemma paramsT_ge (t s : ℕ) (ht : 1 ≤ t) :
    t ≤ (paramsT t s).1 ∧ 1 ≤ (paramsT t s).2 := by
  induction s with
  | zero => exact ⟨le_rfl, ht⟩
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih
    dsimp [paramsT, R_step, Lam_step]
    refine ⟨by nlinarith only [h1, ht], ?_⟩
    have hR : 1 ≤ (paramsT t s).1 * (paramsT t s).1 := by nlinarith only [h1, ht]
    have h1p : 1 ≤ ((paramsT t s).1 * (paramsT t s).1) ^ ((paramsT t s).1 * (paramsT t s).1) :=
      Nat.one_le_pow _ _ hR
    have h2p : 1 ≤ (2 * ((paramsT t s).1 * (paramsT t s).1) ^ 2 * ((paramsT t s).2 * (paramsT t s).1 + 1)) ^
        ((paramsT t s).1 * (paramsT t s).1) ^ 2 :=
      Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hR)) (Nat.succ_pos _))
    exact Nat.mul_pos h1p h2p

private lemma extract_Kts {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    ∀ s : ℕ, ∀ A B : Finset V, Disjoint A B →
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
      A.Nonempty → B.Nonempty →
      (paramsT t s).2 * B.card ≤ A.card →
      (∀ a ∈ A, (B.filter (G.Adj a)).card = (paramsT t s).1) →
      (∃ u : Set V, (t : ℚ) ≤ avgDegree (G.induce u) ∧ (6 : ℕ∞) ≤ (G.induce u).egirth) ∨
      (∃ (A' : Finset V) (B' : Finset V),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.card = t ∧ B'.card = s ∧ ∀ a ∈ A', ∀ b ∈ B', G.Adj a b) := by
  intro s
  induction s with
  | zero =>
    intro A B _ _ _ _ hBne hsize _
    right
    have hAt : t ≤ A.card := by
      have hBpos := Finset.card_pos.mpr hBne
      dsimp [paramsT] at hsize
      nlinarith only [hBpos, hsize]
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hAt
    exact ⟨A', ∅, hA'sub, empty_subset _, hA'card, rfl, fun _ _ _ hb => by cases hb⟩
  | succ s ih =>
    intro A B hdisj hA hB hAne hBne hsize hreg
    obtain ⟨hr_ge, hlam_ge⟩ := paramsT_ge t s ht
    have hr1 : 1 ≤ (paramsT t s).1 := le_trans ht hr_ge
    rcases prop_g6 G hdisj hA hB hr1 hlam_ge hAne hBne hsize hreg with
      ⟨u, havg, hgirth⟩ | ⟨b, hbB, A1, B1, hA1A, hB1B, hA1ne, hB1ne, hA1adj, hratio, hreg1⟩
    · left
      refine ⟨u, le_trans (by exact_mod_cast hr_ge) havg, hgirth⟩
    · rcases ih A1 B1
        (Disjoint.mono hA1A (hB1B.trans (erase_subset _ _)) hdisj)
        (fun x hx y hy => hA x (hA1A hx) y (hA1A hy))
        (fun x hx y hy => hB x ((erase_subset _ _) (hB1B hx)) y ((erase_subset _ _) (hB1B hy)))
        hA1ne hB1ne hratio hreg1 with
        hleft | ⟨A', B', hA'sub, hB'sub, hA'card, hB'card, hKts⟩
      · exact Or.inl hleft
      · right
        have hb_not : b ∉ B' := fun hm => (mem_erase.mp (hB1B (hB'sub hm))).1 rfl
        refine ⟨A', insert b B', hA'sub.trans hA1A,
          insert_subset hbB (hB'sub.trans (hB1B.trans (erase_subset _ _))),
          hA'card, by rw [card_insert_of_notMem hb_not, hB'card], ?_⟩
        intro a ha b' hb'
        rcases mem_insert.mp hb' with rfl | hb''
        · exact hA1adj a (hA'sub ha)
        · exact hKts a ha b' hb''

private def fBound (t _k : ℕ) : ℕ :=
  let p := paramsT (max t 1) (max t 1)
  let r := p.1
  let K := r * p.2
  8 * (16 * K ^ 2) * max (2 * r) 8

theorem main_proof : OMA.R_arxiv_2004_00035_R1.H1 := by
  refine ⟨fBound, ?_⟩
  intro t k ht hk V _ G hbip havg
  have : Fintype V := Fintype.ofFinite V
  classical
  have hcol : Nonempty (G.Coloring (Fin 2)) := hbip
  obtain ⟨col⟩ := hcol
  let p := paramsT t t
  have hmax : max t 1 = t := Nat.max_eq_left ht
  have hp_ge := paramsT_ge t t ht
  have hr1 : 1 ≤ p.1 := le_trans ht hp_ge.1
  have hK1 : 1 ≤ p.1 * p.2 := Nat.mul_pos hr1 hp_ge.2
  let D := 8 * (16 * (p.1 * p.2) ^ 2) * max (2 * p.1) 8
  have hD_eq : fBound t k = D := by simp [fBound, hmax, p, D]
  rw [hD_eq] at havg
  have hD1 : 1 ≤ D := by
    have h8 : 8 ≤ max (2 * p.1) 8 := le_max_right _ _
    dsimp [D]; nlinarith only [hK1, h8]
  obtain ⟨S, hSne, hSmin⟩ := exists_min_deg_sub G hD1 havg
  obtain ⟨X, Y, hXYdisj, hXindep, hYindep, hXne, hYne, hXYsize, hXYdeg⟩ :=
    exists_unbalanced_bip G col hr1 hK1 hSne hSmin
  obtain ⟨A, B, hAX, hBY, hAne, hBne, hABsize, hABreg⟩ :=
    exists_regular_of_unbalanced G hr1 hp_ge.2 hXne hYne hXYsize hXYdeg
  have hABdisj : Disjoint A B := Disjoint.mono hAX hBY hXYdisj
  have hAindep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv => hXindep u (hAX hu) v (hAX hv)
  have hBindep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := fun u hu v hv => hYindep u (hBY hu) v (hBY hv)
  rcases extract_Kts G ht t A B hABdisj hAindep hBindep hAne hBne hABsize hABreg with
    ⟨u, havg_u, hgirth_u⟩ | ⟨A', B', hA'sub, hB'sub, hA'card, hB'card, hKtt⟩
  · right
    refine ⟨u, havg_u, le_trans ?_ hgirth_u⟩
    exact_mod_cast hk
  · left
    let eA : Fin t ≃ A' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA'card])).symm
    let eB : Fin t ≃ B' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB'card])).symm
    have hdisj' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub hABdisj
    refine ⟨⟨Sum.elim (fun i => (eA i).1) (fun j => (eB j).1), ?_⟩, ?_⟩
    · rintro (a | a) (b | b) hab
      · simp [completeBipartiteGraph] at hab
      · exact hKtt _ (eA a).2 _ (eB b).2
      · exact (G.adj_comm _ _).mp (hKtt _ (eA b).2 _ (eB a).2)
      · simp [completeBipartiteGraph] at hab
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (eA.injective (Subtype.ext h))
      · dsimp at h; exact absurd (eA a).2 (disjoint_right.mp hdisj' (h ▸ (eB b).2))
      · dsimp at h; exact absurd (eB a).2 (disjoint_left.mp hdisj' (h ▸ (eA b).2))
      · exact congrArg Sum.inr (eB.injective (Subtype.ext h))

end OMA.P_arxiv_2004_00035_R1_H1

theorem OMA.solution : OMA.R_arxiv_2004_00035_R1.H1 :=
  OMA.P_arxiv_2004_00035_R1_H1.main_proof
