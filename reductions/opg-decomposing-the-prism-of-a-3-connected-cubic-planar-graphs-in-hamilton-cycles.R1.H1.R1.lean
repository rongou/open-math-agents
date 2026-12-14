import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1

-- Reduction opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R1.H1.R1
-- Splits the Hamiltonian planar cubic prism-decomposition step into:
--   H1: Unconditional prism decomposition for all cubic Hamiltonian graphs admitting a
--       Rosenfeld-Xiang B-Y chord-gadget partition (Gadgets G1, G3, G5_1, G6).
--   H2: The genuinely open residual class (order >= 6 with no single-cycle B-Y gadget partition;
--       Rosenfeld-Xiang 2015, Section 3(iv)).
-- Proves the canonical cycle-chord involution representation for every 3-connected cubic
-- Hamiltonian graph and resolves K_4 (order 4) unconditionally via H1.

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

private theorem exists_half_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : IsKVertexConnected G 3) (hr : G.IsRegularOfDegree 3) :
    ∃ n : ℕ, 2 ≤ n ∧ Fintype.card V = 2 * n := by
  have hgt : 3 < Fintype.card V := hc.1
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, G.degree v = 3 := fun v => hr v
  have hconst : ∑ v : V, G.degree v = Fintype.card V * 3 := by
    simp [hdeg]
  refine ⟨Fintype.card V / 2, ?_, ?_⟩ <;> omega

private theorem exists_cycle_equiv {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : 2 ≤ n) (hcard : Fintype.card V = 2 * n)
    (hh : G.IsHamiltonian) :
    ∃ φ : Fin (2 * n) ≃ V,
      ∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := by
  have hne1 : Fintype.card V ≠ 1 := by omega
  obtain ⟨v₀, p, hp⟩ := hh hne1
  have hlen : p.length = 2 * n := by rw [hp.length_eq, hcard]
  obtain ⟨emb⟩ := (cycleGraph_isContained_iff (n := 2 * n) (by omega)).mpr ⟨v₀, p, hp.isCycle, hlen⟩
  have hbij : Function.Bijective emb := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨emb.injective, by simp [hcard]⟩
  refine ⟨Equiv.ofBijective emb hbij, fun i => ?_⟩
  apply emb.toHom.map_adj
  rw [cycleGraph_adj']
  right
  let j : Fin (2 * n) := ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  change (j - i).val = 1
  by_cases hlast : i.1 + 1 = 2 * n
  · have hj0 : j.1 = 0 := by dsimp [j]; rw [hlast, Nat.mod_self]
    rw [Fin.sub_def]
    dsimp
    rw [hj0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hj1 : j.1 = i.1 + 1 := by dsimp [j]; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.sub_def]
    dsimp
    have hsum : 2 * n - i.1 + j.1 = 2 * n + 1 := by omega
    rw [hsum]
    have hmod : (2 * n + 1) % (2 * n) = 1 % (2 * n) := Nat.add_mod_left (2 * n) 1
    rw [hmod, Nat.mod_eq_of_lt (by omega)]

private theorem mod_succ_val (n : ℕ) (i : Fin (2 * n)) :
    (i.1 + 1) % (2 * n) = if i.1 + 1 = 2 * n then 0 else i.1 + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem exists_chord_involution {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (hn : 2 ≤ n) (φ : Fin (2 * n) ≃ V)
    (hr : G.IsRegularOfDegree 3)
    (hcyc : ∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) :
    ∃ τ : Fin (2 * n) → Fin (2 * n),
      ∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
        (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n) ∧ G.Adj (φ i) (φ (τ i)) := by
  let nxt : Fin (2 * n) → Fin (2 * n) := fun i => ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  let prv : Fin (2 * n) → Fin (2 * n) := fun i =>
    if _ : i.1 = 0 then ⟨2 * n - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hnxt_prv : ∀ i : Fin (2 * n), nxt (prv i) = i := by
    intro i
    ext
    dsimp [nxt, prv]
    rw [mod_succ_val n]
    split_ifs with h0 h1 h2 <;> simp_all <;> omega
  have hprv_nxt : ∀ i : Fin (2 * n), prv (nxt i) = i := by
    intro i
    ext
    dsimp [prv, nxt]
    have hms := mod_succ_val n i
    split_ifs with h0
    · split_ifs at hms with hlast <;> simp_all
      omega
    · split_ifs at hms with hlast <;> simp_all
  have hprv_adj : ∀ i : Fin (2 * n), G.Adj (φ i) (φ (prv i)) := by
    intro i
    have h1 := hcyc (prv i)
    change G.Adj (φ (prv i)) (φ (nxt (prv i))) at h1
    rw [hnxt_prv i] at h1
    exact h1.symm
  have hne_np : ∀ i : Fin (2 * n), prv i ≠ nxt i := by
    intro i h
    have hv : (prv i).1 = (nxt i).1 := congrArg Fin.val h
    have hms := mod_succ_val n i
    have hpv : (prv i).1 = if i.1 = 0 then 2 * n - 1 else i.1 - 1 := by
      dsimp [prv]; split_ifs <;> rfl
    have hnv : (nxt i).1 = (i.1 + 1) % (2 * n) := rfl
    rw [hpv, hnv, hms] at hv
    split_ifs at hv <;> omega
  let rem : Fin (2 * n) → Finset (Fin (2 * n)) := fun i =>
    (((G.neighborFinset (φ i)).map φ.symm.toEmbedding).erase (nxt i)).erase (prv i)
  have hmem_map : ∀ i j : Fin (2 * n),
      j ∈ (G.neighborFinset (φ i)).map φ.symm.toEmbedding ↔ G.Adj (φ i) (φ j) := by
    intro i j
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_neighborFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hadj; exact ⟨φ j, hadj, by simp⟩
  have hmem_rem : ∀ i j : Fin (2 * n),
      j ∈ rem i ↔ j ≠ prv i ∧ j ≠ nxt i ∧ G.Adj (φ i) (φ j) := by
    intro i j
    simp only [rem, Finset.mem_erase, hmem_map]
  have hcard1 : ∀ i : Fin (2 * n), (rem i).card = 1 := by
    intro i
    have hcard_nb : ((G.neighborFinset (φ i)).map φ.symm.toEmbedding).card = 3 := by
      rw [Finset.card_map, G.card_neighborFinset_eq_degree, hr (φ i)]
    have hmem_n : nxt i ∈ (G.neighborFinset (φ i)).map φ.symm.toEmbedding :=
      (hmem_map i (nxt i)).mpr (hcyc i)
    have hmem_p : prv i ∈ ((G.neighborFinset (φ i)).map φ.symm.toEmbedding).erase (nxt i) := by
      rw [Finset.mem_erase]
      exact ⟨hne_np i, (hmem_map i (prv i)).mpr (hprv_adj i)⟩
    dsimp [rem]
    rw [Finset.card_erase_of_mem hmem_p, Finset.card_erase_of_mem hmem_n, hcard_nb]
  have hex : ∀ i : Fin (2 * n), ∃ t : Fin (2 * n), rem i = {t} :=
    fun i => Finset.card_eq_one.mp (hcard1 i)
  let τ : Fin (2 * n) → Fin (2 * n) := fun i => Classical.choose (hex i)
  have hτ_spec : ∀ i j : Fin (2 * n), j = τ i ↔ j ≠ prv i ∧ j ≠ nxt i ∧ G.Adj (φ i) (φ j) := by
    intro i j
    have hset : rem i = {τ i} := Classical.choose_spec (hex i)
    rw [← Finset.mem_singleton, ← hset, hmem_rem]
  refine ⟨τ, fun i => ?_⟩
  have hself := (hτ_spec i (τ i)).mp rfl
  have h_not_nxt : (τ i).1 ≠ (i.1 + 1) % (2 * n) := by
    intro h
    apply hself.2.1
    ext
    exact h
  have h_not_prv : i.1 ≠ ((τ i).1 + 1) % (2 * n) := by
    intro h
    have h1 : nxt (τ i) = i := by ext; exact h.symm
    exact hself.1 ((hprv_nxt (τ i)).symm.trans (congrArg prv h1))
  have h_inv : τ (τ i) = i := by
    symm
    rw [hτ_spec (τ i) i]
    refine ⟨?_, ?_, hself.2.2.symm⟩
    · intro h
      have h1 := congrArg nxt h
      rw [hnxt_prv (τ i)] at h1
      exact hself.2.1 h1.symm
    · intro h
      exact h_not_prv (congrArg Fin.val h)
  have h_ne : τ i ≠ i := by
    intro h
    have hadj := hself.2.2
    rw [h] at hadj
    exact G.ne_of_adj hadj rfl
  exact ⟨h_inv, h_ne, h_not_nxt, h_not_prv, hself.2.2⟩

private theorem order_four_gadget (τ : Fin 4 → Fin 4)
    (hτ : ∀ i : Fin 4, τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % 4 ∧ i.1 ≠ ((τ i).1 + 1) % 4) :
    ∃ S : Finset (Fin 4), (∀ i, i ∈ S ↔ τ i ∈ S) ∧
      ∀ (b : Bool) (u : Fin 4), (u ∈ S ↔ b = true) → u < τ u →
        (∀ c₁ c₂ : Fin 4, (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
          (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
          ((u < c₁ ∧ c₁ < τ u ∧ τ u < τ c₁) ∨ (c₁ < u ∧ u < τ c₁ ∧ τ c₁ < τ u)) →
          ((u < c₂ ∧ c₂ < τ u ∧ τ u < τ c₂) ∨ (c₂ < u ∧ u < τ c₂ ∧ τ c₂ < τ u)) → c₁ = c₂) ∧
        ((∀ c : Fin 4, (c ∈ S ↔ b = true) → c < τ c →
            ¬((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u))) →
          u.1 % 2 = (τ u).1 % 2) ∧
        (∀ c : Fin 4, (c ∈ S ↔ b = true) → c < τ c →
          ((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u)) →
          u.1 % 2 ≠ (τ u).1 % 2 ∨ c.1 % 2 ≠ (τ c).1 % 2) := by
  have h0 : τ 0 = 2 := by
    have h := hτ 0
    revert h; generalize τ 0 = x; intro h; fin_cases x <;> simp_all
  have h1 : τ 1 = 3 := by
    have h := hτ 1
    revert h; generalize τ 1 = x; intro h; fin_cases x <;> simp_all
  have h2 : τ 2 = 0 := by
    have h := hτ 2
    revert h; generalize τ 2 = x; intro h; fin_cases x <;> simp_all
  have h3 : τ 3 = 1 := by
    have h := hτ 3
    revert h; generalize τ 3 = x; intro h; fin_cases x <;> simp_all
  refine ⟨{0, 2}, ?_, ?_⟩
  · intro i
    fin_cases i
    · dsimp; simp [h0]
    · dsimp; simp [h1]
    · dsimp; simp [h2]
    · dsimp; simp [h3]
  · intro b u hu hult
    cases b <;> fin_cases u <;> dsimp at hu hult ⊢
    · exfalso; simp at hu
    · refine ⟨?_, ?_, ?_⟩
      · intro c₁ c₂ hc₁ hc₁lt hc₂ hc₂lt hcr₁ _
        fin_cases c₁ <;> dsimp at hc₁ hc₁lt hcr₁ <;> simp_all
      · intro _; rw [h1]; decide
      · intro c hc hclt hcr
        fin_cases c <;> dsimp at hc hclt hcr <;> simp_all
    · exfalso; simp at hu
    · exfalso; rw [h3] at hult; exact absurd hult (by decide)
    · refine ⟨?_, ?_, ?_⟩
      · intro c₁ c₂ hc₁ hc₁lt hc₂ hc₂lt hcr₁ _
        fin_cases c₁ <;> dsimp at hc₁ hc₁lt hcr₁ <;> simp_all
      · intro _; rw [h0]; decide
      · intro c hc hclt hcr
        fin_cases c <;> dsimp at hc hclt hcr <;> simp_all
    · exfalso; simp at hu
    · exfalso; rw [h2] at hult; exact absurd hult (by decide)
    · exfalso; simp at hu

/-- Constructive Rosenfeld-Xiang B-Y chord-gadget prism decomposition theorem:
every finite cubic graph with a Hamilton cycle `φ` and chord involution `τ` whose chords
partition into two `τ`-invariant sets `S` and `Sᶜ` with crossing degree at most `1`, uncrossed
chords of even cycle-distance (`u % 2 = τ u % 2`), and crossing chord pairs not both of even
cycle-distance admits a decomposition of `G □ K₂` into two edge-disjoint Hamilton cycles. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ), 2 ≤ n → ∀ (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)),
    G.IsRegularOfDegree 3 →
    (∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) →
    (∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n) ∧ G.Adj (φ i) (φ (τ i))) →
    (∃ S : Finset (Fin (2 * n)), (∀ i, i ∈ S ↔ τ i ∈ S) ∧
      ∀ (b : Bool) (u : Fin (2 * n)), (u ∈ S ↔ b = true) → u < τ u →
        (∀ c₁ c₂ : Fin (2 * n), (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
          (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
          ((u < c₁ ∧ c₁ < τ u ∧ τ u < τ c₁) ∨ (c₁ < u ∧ u < τ c₁ ∧ τ c₁ < τ u)) →
          ((u < c₂ ∧ c₂ < τ u ∧ τ u < τ c₂) ∨ (c₂ < u ∧ u < τ c₂ ∧ τ c₂ < τ u)) → c₁ = c₂) ∧
        ((∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
            ¬((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u))) →
          u.1 % 2 = (τ u).1 % 2) ∧
        (∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
          ((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u)) →
          u.1 % 2 ≠ (τ u).1 % 2 ∨ c.1 % 2 ≠ (τ c).1 % 2)) →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

/-- Residual open core (Rosenfeld-Xiang 2015, Section 3(iv)): 3-connected planar cubic graphs
of even order `2 * n ≥ 6` (`3 ≤ n`) equipped with a canonical Hamilton cycle `φ` and chord
involution `τ` that admit no single-cycle B-Y chord-gadget partition. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ), 3 ≤ n → ∀ (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)),
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
    (∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) →
    (∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n) ∧ G.Adj (φ i) (φ (τ i))) →
    ¬(∃ S : Finset (Fin (2 * n)), (∀ i, i ∈ S ↔ τ i ∈ S) ∧
      ∀ (b : Bool) (u : Fin (2 * n)), (u ∈ S ↔ b = true) → u < τ u →
        (∀ c₁ c₂ : Fin (2 * n), (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
          (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
          ((u < c₁ ∧ c₁ < τ u ∧ τ u < τ c₁) ∨ (c₁ < u ∧ u < τ c₁ ∧ τ c₁ < τ u)) →
          ((u < c₂ ∧ c₂ < τ u ∧ τ u < τ c₂) ∨ (c₂ < u ∧ u < τ c₂ ∧ τ c₂ < τ u)) → c₁ = c₂) ∧
        ((∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
            ¬((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u))) →
          u.1 % 2 = (τ u).1 % 2) ∧
        (∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
          ((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u)) →
          u.1 % 2 ≠ (τ u).1 % 2 ∨ c.1 % 2 ≠ (τ c).1 % 2)) →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

theorem main : H1 → H2 → OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1.H1 := by
  intro h1 h2 V _ _ G _ hc hr hp hh
  obtain ⟨n, hn, hcard⟩ := exists_half_card G hc hr
  obtain ⟨φ, hcyc⟩ := exists_cycle_equiv G n hn hcard hh
  obtain ⟨τ, hτ⟩ := exists_chord_involution G n hn φ hr hcyc
  by_cases hn2 : n = 2
  · subst hn2
    have hτ' : ∀ i : Fin 4, τ (τ i) = i ∧ τ i ≠ i ∧
        (τ i).1 ≠ (i.1 + 1) % 4 ∧ i.1 ≠ ((τ i).1 + 1) % 4 :=
      fun i => ⟨(hτ i).1, (hτ i).2.1, (hτ i).2.2.1, (hτ i).2.2.2.1⟩
    exact h1 V G 2 (by omega) φ τ hr hcyc hτ (order_four_gadget τ hτ')
  · have hn3 : 3 ≤ n := by omega
    by_cases hgad : ∃ S : Finset (Fin (2 * n)), (∀ i, i ∈ S ↔ τ i ∈ S) ∧
      ∀ (b : Bool) (u : Fin (2 * n)), (u ∈ S ↔ b = true) → u < τ u →
        (∀ c₁ c₂ : Fin (2 * n), (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
          (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
          ((u < c₁ ∧ c₁ < τ u ∧ τ u < τ c₁) ∨ (c₁ < u ∧ u < τ c₁ ∧ τ c₁ < τ u)) →
          ((u < c₂ ∧ c₂ < τ u ∧ τ u < τ c₂) ∨ (c₂ < u ∧ u < τ c₂ ∧ τ c₂ < τ u)) → c₁ = c₂) ∧
        ((∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
            ¬((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u))) →
          u.1 % 2 = (τ u).1 % 2) ∧
        (∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
          ((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u)) →
          u.1 % 2 ≠ (τ u).1 % 2 ∨ c.1 % 2 ≠ (τ c).1 % 2)
    · exact h1 V G n hn φ τ hr hcyc hτ hgad
    · exact h2 V G n hn3 φ τ hc hr hp hcyc hτ hgad

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R1
