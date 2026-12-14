import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1

/-! Dense common neighbourhoods of block edges and averaging over pivot pairs. -/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1

open scoped Classical

/-- Triangle removal in the shadow graph, followed by discarding edges of
small codegree. Each block accounts for at most six surviving edges. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ,
    ∀ (α β : Type) [DecidableEq α] [DecidableEq β]
      (U : Finset α) (C : Finset β) (B : β → Finset α),
      N ≤ U.card → ε * (U.card : ℝ) ^ 2 ≤ C.card →
      (∀ n ∈ C, B n ⊆ U ∧ (B n).card = 4) →
      (∀ n ∈ C, ∀ m ∈ C, ∀ x ∈ B n, ∀ y ∈ B n,
        x ≠ y → x ∈ B m → y ∈ B m → n = m) →
      let adj := fun x y => x ≠ y ∧ ∃ n ∈ C, x ∈ B n ∧ y ∈ B n
      ∃ D ⊆ C, ∃ W : β → Finset α,
        a * (U.card : ℝ) ^ 2 ≤ D.card ∧
        ∀ n ∈ D, W n ⊆ U ∧ a * U.card ≤ (W n).card ∧
          ∃ x ∈ B n, ∃ y ∈ B n, x ≠ y ∧ ∀ p ∈ W n, adj p x ∧ adj p y

/-- Double count ordered distinct pairs within dense subsets of a ground set. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
    ∀ (α β : Type) [DecidableEq α] [DecidableEq β]
      (U : Finset α) (D : Finset β) (W : β → Finset α),
      N ≤ U.card → a * (U.card : ℝ) ^ 2 ≤ D.card →
      (∀ n ∈ D, W n ⊆ U ∧ a * U.card ≤ (W n).card) →
      ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧
        b * (U.card : ℝ) ^ 2 ≤ (D.filter (fun n => p ∈ W n ∧ q ∈ W n)).card

/-- The blocks through a single vertex have disjoint sets of other vertices.
A union bound over the exceptional set therefore costs at most four times
the ground set size. -/
def H3 : Prop :=
  ∀ (α β : Type) [DecidableEq α] [DecidableEq β]
    (U : Finset α) (G : Finset β) (B : β → Finset α),
    (∀ n ∈ G, B n ⊆ U ∧ 2 ≤ (B n).card) →
    (∀ n ∈ G, ∀ m ∈ G, ∀ x ∈ B n, ∀ y ∈ B n,
      x ≠ y → x ∈ B m → y ∈ B m → n = m) →
    ∀ T : Finset α, T.card ≤ 4 →
      G.card ≤ (G.filter (fun n => Disjoint (B n) T)).card + 4 * U.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H1 := by
  classical
  intro hRich hPair hDelete ε hε
  obtain ⟨a, ha, N, hN⟩ := hRich ε hε
  obtain ⟨b, hb, M, hM⟩ := hPair a ha
  obtain ⟨K, hK⟩ := exists_nat_ge (8 / b)
  refine ⟨b / 2, by positivity, max N (max M K), ?_⟩
  intro α β _ _ U C B hsize hdense hB hlin
  obtain ⟨D, hDC, W, hD, hW⟩ := hN α β U C B (by omega) hdense hB hlin
  obtain ⟨p, hp, q, hq, hpq, hG⟩ := hM α β U D W (by omega) hD
    (fun n hn => ⟨(hW n hn).1, (hW n hn).2.1⟩)
  refine ⟨p, hp, q, hq, hpq, ?_⟩
  intro T hT
  let G := D.filter (fun n => p ∈ W n ∧ q ∈ W n)
  have hGC : G ⊆ C := fun _ hn => hDC (Finset.mem_filter.mp hn).1
  have hloss := hDelete α β U G B (fun n hn =>
    ⟨(hB n (hGC hn)).1, by rw [(hB n (hGC hn)).2]; decide⟩)
    (fun n hn m hm => hlin n (hGC hn) m (hGC hm)) T hT
  apply le_trans _ (Nat.cast_le.mpr (Finset.card_le_card (s := G.filter
    (fun n => Disjoint (B n) T)) ?_))
  · have hk : (K : ℝ) ≤ U.card := by exact_mod_cast (show K ≤ U.card by omega)
    have hscale := (div_le_iff₀ hb).mp (hK.trans hk)
    have hbudget := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg U.card (α := ℝ))
    change b * (U.card : ℝ) ^ 2 ≤ G.card at hG
    have hl : (G.card : ℝ) ≤ (G.filter (fun n => Disjoint (B n) T)).card +
        4 * (U.card : ℝ) := by exact_mod_cast hloss
    nlinarith
  · intro n hn
    obtain ⟨hng, hdis⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnd, hpn, hqn⟩ := Finset.mem_filter.mp hng
    obtain ⟨x, hx, y, hy, hxy, hw⟩ := (hW n hnd).2.2
    refine Finset.mem_filter.mpr ⟨hDC hnd, hdis, ?_⟩
    apply Finset.one_lt_card.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, (hw p hpn).1, (hw q hqn).1⟩,
      y, Finset.mem_filter.mpr ⟨hy, (hw p hpn).2, (hw q hqn).2⟩, hxy⟩

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1
