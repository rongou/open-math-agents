import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1

/-! Ordered rainbow block extraction and minimum-degree pruning. -/
namespace OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1

open scoped Classical

/-- Bin the ordered vertices into consecutive ranges. A block lost to a
repeated bin consumes a private pair inside that range. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k M : ℕ, 0 < k ∧ 0 < M ∧
    ∀ (α β : Type) [DecidableEq α] (L : Finset α) (P : Finset β)
      (key : α → ℝ) (B : β → Finset α),
      M ≤ L.card → Set.InjOn key (L : Set α) →
      (∀ p ∈ P, B p ⊆ L ∧ (B p).card = 4) →
      (∀ p ∈ P, ∀ q ∈ P, 2 ≤ (B p ∩ B q).card → p = q) →
      ∃ c : α → Fin k,
        (∀ a ∈ L, ∀ b ∈ L, c a < c b → key a < key b) ∧
        (P.card : ℝ) ≤ ((P.filter (fun p => Set.InjOn c (B p : Set α))).card : ℝ) +
          ε * (L.card : ℝ) ^ 2

/-- Group rainbow blocks by their increasing tuple of four colors. -/
def H2 : Prop :=
  ∀ (α β : Type) (k : ℕ) (c : α → Fin k) (B : β → Finset α) (Q : Finset β),
    Q.Nonempty → (∀ p ∈ Q, (B p).card = 4 ∧ Set.InjOn c (B p : Set α)) →
    ∃ (s : Fin 4 → Fin k) (W : Finset β), StrictMono s ∧ W ⊆ Q ∧
      (Q.card : ℝ) ≤ (k : ℝ) ^ 4 * W.card ∧
      ∀ p ∈ W, ∀ i, ∃ a ∈ B p, c a = s i

/-- Peeling a vertex of degree below t costs fewer than t edges.
A positive surplus therefore leaves a nonempty induced core. -/
def H3 : Prop :=
  ∀ (α β : Type) [DecidableEq α] (L : Finset α) (W : Finset β)
    (B : β → Finset α) (t : ℝ), 0 ≤ t → t * L.card < W.card →
    (∀ p ∈ W, B p ⊆ L) →
    ∃ (U : Finset α) (V : Finset β), U ⊆ L ∧ V ⊆ W ∧ V.Nonempty ∧
      (∀ p ∈ V, B p ⊆ U) ∧ ∀ a ∈ U, t ≤ (V.filter (fun p => a ∈ B p)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1.H2 := by
  classical
  intro bins pattern peel η hη _
  obtain ⟨k, M, hk, hM, partition⟩ := bins (η / 2) (by positivity)
  let δ := η / (4 * (k : ℝ) ^ 4)
  have hk' : 0 < (k : ℝ) ^ 4 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, M, ?_⟩
  intro α β _ L P key B hsize hinj hdense hblock hpack
  obtain ⟨c, hord, hcount⟩ := partition α β L P key B hsize hinj hblock hpack
  let Q := P.filter (fun p => Set.InjOn c (B p : Set α))
  change (P.card : ℝ) ≤ Q.card + _ at hcount
  have hn : 0 < (L.card : ℝ) := by exact_mod_cast hM.trans_le hsize
  have hq : η / 2 * (L.card : ℝ) ^ 2 ≤ Q.card := by linarith
  have hqpos : 0 < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hq
  have hQ : Q.Nonempty := Finset.card_pos.mp (by exact_mod_cast hqpos)
  obtain ⟨s, W, hs, hw, hbound, hmeet⟩ := pattern α β k c B Q hQ (by
    intro p hp
    obtain ⟨hpP, hi⟩ := Finset.mem_filter.mp hp
    exact ⟨(hblock p hpP).2, hi⟩)
  have hWP : W ⊆ P := hw.trans (Finset.filter_subset ..)
  have hgap : δ * (L.card : ℝ) * L.card < W.card := by
    apply lt_of_mul_lt_mul_left (a := (k : ℝ) ^ 4) _ hk'.le
    have he : (k : ℝ) ^ 4 * (δ * (L.card : ℝ) * L.card) =
        η / 4 * (L.card : ℝ) ^ 2 := by dsimp [δ]; field_simp
    rw [he]
    have hpos : 0 < η * (L.card : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨U, V, hu, hv, hne, hclosed, hdegree⟩ :=
    peel α β L W B (δ * L.card) (by positivity) hgap (fun p hp => (hblock p (hWP hp)).1)
  refine ⟨fun i => U.filter (fun a => c a = s i), V, hv.trans hWP, hne,
    fun _ => (Finset.filter_subset ..).trans hu, ?_, ?_, ?_⟩
  · intro i j hij a ha b hb
    obtain ⟨haU, hai⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbU, hbj⟩ := Finset.mem_filter.mp hb
    exact hord a (hu haU) b (hu hbU) (by rw [hai, hbj]; exact hs hij)
  · intro p hp i
    obtain ⟨a, ha, hc⟩ := hmeet p (hv hp) i
    exact ⟨a, Finset.mem_filter.mpr ⟨hclosed p hp ha, hc⟩, ha⟩
  · intro i a ha
    exact hdegree a (Finset.mem_filter.mp ha).1

end OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1
