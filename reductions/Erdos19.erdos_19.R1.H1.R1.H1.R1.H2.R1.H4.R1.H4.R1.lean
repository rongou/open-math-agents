import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1

/-!
# Purely Analytic Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1`

Reduces the `n = 12` high-block-count full-support all-triples core
`OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4` (`36 ≤ |L|`, `5 ≤ |L_{≥3}| ≤ 15`,
`∀ b ∈ L, b.card ≤ 3`, `|⋃ L_{≥3}| = 12`, peeled 12-core `M` outside `|M| ≤ 18`, `E_2(M) = ∅`,
`Δ(G_2(M)) ≤ 3`, and Peeled-Core Fournier) by exporting reusable all-triples `Fin 12`
Match-Absorb-Fournier / Deficit-1 / degeneracy / clique machinery (`E19H4R1Analytic`) and proving
unconditionally inside `main`:

1. **Universal Deficit-1 Matching + Fournier (`E19H4R1Analytic.color_of_deficit_one_12`)**:
   - Whenever every vertex lies in at least `d` triples (`∀ v, d ≤ deg₃(v)`) and `L₃` admits a
     proper `k`-coloring with `k ≤ 2 * d + 1` (`k ≤ 12`), sequential maximal matchings in the
     tight set `D = {v : deg₃(v) = d}` leave an independent residual tight set, closed directly
     by `E19Fournier.fournier_edge_coloring`.
   - Closes ALL `χ(L₃) ≤ 3` (`d = 1`), ALL `d_min ≥ 2` with `χ(L₃) ≤ 5` (`d = 2`), and
     ALL `d_min ≥ 3` with `χ(L₃) ≤ 7` (`d = 3`).
2. **All `|L₃| = 5` (`E19H4R1Analytic.close_m5_12`)**:
   - Either `∀ v, deg₃(v) ≤ 3`, in which case `L₃` is `2`-degenerate (`∑ deg(b) ≤ 9 < 12`), hence
     `3`-colorable and closed by Deficit-1; or `L₃` is `star4 + 1` (unique `deg₃ = 4` vertex plus
     one disjoint triple), closed by an explicit 3-matching absorption leaving an empty tight set.
3. **All `|L₃| = 6, ¬ 4-colorable` (`E19H4R1Analytic.close_m6_ge5_12`)**:
   - Any non-`4`-colorable `6`-vertex intersection graph contains a `K₅`; full support rules out
     `support ≤ 7`, forcing `L₃` to be `star5 + 1`, closed by an explicit 4-matching absorption
     leaving an empty tight set.
4. **All `|L₃| = 7, ¬ 5-colorable` (`E19H4R1Analytic.five_colorable_of_card_seven_12`)**:
   - Any non-`5`-colorable `7`-vertex intersection graph contains a `K₆`; every linear `3`-uniform
     `K₆` lies inside `≤ 7` points, so `7` triples cover `≤ 10 < 12` points, contradicting full
     support.
5. **All `d_min ≥ 2, |L₃| ≤ 9` (`E19H4R1Analytic.close_dmin2_le9_12`)**:
   - Forces `|L₃| ∈ {8, 9}` and `4`-degeneracy of the intersection graph of `L₃`, hence
     `5`-colorability and closure by Deficit-1 (`d = 2`).
6. **All `d_min ≥ 3, |L₃| ≤ 13` (`E19H4R1Analytic.close_dmin3_le13_12`)**:
   - Forces `|L₃| ∈ {12, 13}` and `6`-degeneracy of the intersection graph of `L₃` (`m = 12` is
     `6`-regular; `m = 13` eliminates both `(5, 4, 3¹⁰)` and `(4³, 3⁹)` via pair counting), hence
     `7`-colorability and closure by Deficit-1 (`d = 3`).

Splits the surviving core into four disjoint, true, non-vacuous sub-leaves:
- `H1`: `d_min = 1`, `χ(L₃) = 4` (`∃ v, deg_{L₂}(v) = 9`, `¬ 3-col`, `4-col`, `6 ≤ |L₃| ≤ 15`);
- `H2`: `d_min = 1`, `χ(L₃) = 5` (`∃ v, deg_{L₂}(v) = 9`, `¬ 4-col`, `5-col`, `7 ≤ |L₃| ≤ 15`);
- `H3`: `d_min = 1`, `6 ≤ χ(L₃)` (`∃ v, deg_{L₂}(v) = 9`, `¬ 5-col`, `8 ≤ |L₃| ≤ 15`);
- `H4`: `d_min ≥ 2`, `6 ≤ χ(L₃)` (`∀ v, deg_{L₂}(v) ≤ 7`, `¬ 5-col`, `10 ≤ |L₃| ≤ 15`, and
  `(∀ v, deg_{L₂}(v) ≤ 5) → 14 ≤ |L₃| ∧ ¬ 7-col`).
-/

section

namespace E19H4R1Analytic

open Finset

section StarCanonical

private lemma ne_finset_of_mem {a b : Finset (Fin 12)} (x : Fin 12) (h1 : x ∈ a) (h2 : x ∉ b) : a ≠ b :=
  fun h => h2 (h ▸ h1)

private lemma card_ge_one_of_mem {α : Type*} {s : Finset α} (a : α) (ha : a ∈ s) : 1 ≤ s.card :=
  Finset.card_pos.mpr ⟨a, ha⟩

private lemma card_ge_two_of_mem {α : Type*} [DecidableEq α] {s : Finset α} (a b : α)
    (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) : 2 ≤ s.card := by
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({a, b} : Finset α).card := (Finset.card_pair hab).symm
    _ ≤ s.card := Finset.card_le_card hsub

private lemma card_ge_three_of_mem {α : Type*} [DecidableEq α] {s : Finset α} (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    3 ≤ s.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ s := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact h3 ▸ Finset.card_le_card hsub

private def star4Triples : Finset (Finset (Fin 12)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 7, 8}, {9, 10, 11}}

private def star4Color (b : Finset (Fin 12)) : Fin 4 :=
  if (3 : Fin 12) ∈ b then 1
  else if (5 : Fin 12) ∈ b then 2
  else if (7 : Fin 12) ∈ b then 3
  else 0

private def star4Match : Fin 4 → Finset (Finset (Fin 12))
  | 0 => {{3, 5}, {4, 7}, {6, 8}}
  | 1 => {{1, 9}, {2, 10}, {5, 11}, {6, 7}}
  | 2 => {{1, 10}, {2, 11}, {3, 9}, {4, 8}}
  | 3 => ∅

private lemma star4_hc3 : ∀ a ∈ star4Triples, ∀ b ∈ star4Triples,
    a ≠ b → (∃ x ∈ a, x ∈ b) → star4Color a ≠ star4Color b := by
  intro a ha b hb hne ⟨x, hxa, hxb⟩
  simp only [star4Triples, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact (hne rfl).elim
      | (simp [star4Color]; done)
      | (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb;
         rcases hxa with rfl | rfl | rfl <;> simp at hxb)

private lemma star4_hNm : ∀ c : Fin 4, ∀ e₁ ∈ star4Match c, ∀ e₂ ∈ star4Match c,
    e₁ ≠ e₂ → ∀ x ∈ e₁, x ∉ e₂ := by
  intro c e₁ he₁ e₂ he₂ hne x hx1 hx2
  fin_cases c
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;>
      first | exact hne rfl | (simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> simp at hx2)
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | (simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> simp at hx2)
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | (simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> simp at hx2)
  · exact Finset.notMem_empty _ he₁

private lemma star4_hNL3 : ∀ a ∈ star4Triples, ∀ e ∈ star4Match (star4Color a),
    ∀ x ∈ a, x ∉ e := by
  intro a ha e he x hxa hxe
  simp only [star4Triples, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · have hc : star4Color {0, 1, 2} = 0 := by simp [star4Color]
    rw [hc] at he; simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)
  · have hc : star4Color {0, 3, 4} = 1 := by simp [star4Color]
    rw [hc] at he; simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)
  · have hc : star4Color {0, 5, 6} = 2 := by simp [star4Color]
    rw [hc] at he; simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)
  · have hc : star4Color {0, 7, 8} = 3 := by simp [star4Color]
    rw [hc] at he; exact Finset.notMem_empty _ he
  · have hc : star4Color {9, 10, 11} = 0 := by simp [star4Color]
    rw [hc] at he; simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)

private lemma star4_hN_card2 : ∀ c : Fin 4, ∀ e ∈ star4Match c, e.card = 2 := by
  intro c e he
  fin_cases c
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  · exact (Finset.notMem_empty _ he).elim

private lemma star4_hN_no_tri : ∀ c : Fin 4, ∀ e ∈ star4Match c,
    ∀ t ∈ star4Triples, ¬ (∀ x ∈ e, x ∈ t) := by
  intro c e he t ht hsub
  have hpair_not : ∀ (u v : Fin 12), ({u, v} : Finset (Fin 12)) = e → ¬ (u ∈ t ∧ v ∈ t) → False :=
    fun u v heq h => h ⟨hsub u (heq ▸ Finset.mem_insert_self _ _),
      hsub v (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  simp only [star4Triples, Finset.mem_insert, Finset.mem_singleton] at ht
  fin_cases c
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      exact hpair_not _ _ rfl (by simp)
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      exact hpair_not _ _ rfl (by simp)
  · simp only [star4Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      exact hpair_not _ _ rfl (by simp)
  · exact Finset.notMem_empty _ he

private lemma star4_hdeg : ∀ v : Fin 12,
    4 ≤ 2 * (star4Triples.filter fun b => v ∈ b).card +
      ((Finset.univ.biUnion star4Match).filter fun e => v ∈ e).card := by
  intro v
  have hM : ∀ (c : Fin 4) (e : Finset (Fin 12)), e ∈ star4Match c → e ∈ Finset.univ.biUnion star4Match :=
    fun c e he => Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, he⟩
  fin_cases v
  · have h1 : 2 ≤ (star4Triples.filter fun b => (0 : Fin 12) ∈ b).card :=
      card_ge_two_of_mem {0, 1, 2} {0, 3, 4} (ne_finset_of_mem 1 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
        (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    exact le_trans (by decide : 4 ≤ 2 * 2 + 0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h1) (Nat.zero_le _))
  · have h1 : 1 ≤ (star4Triples.filter fun b => (1 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 1, 2} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (1 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {1, 9} {1, 10} (ne_finset_of_mem 9 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 1 {1, 9} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {1, 10} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (2 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 1, 2} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (2 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {2, 10} {2, 11} (ne_finset_of_mem 10 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 1 {2, 10} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {2, 11} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (3 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 3, 4} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (3 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {3, 5} {3, 9} (ne_finset_of_mem 5 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {3, 5} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {3, 9} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (4 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 3, 4} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (4 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {4, 7} {4, 8} (ne_finset_of_mem 7 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {4, 7} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {4, 8} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (5 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 5, 6} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (5 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {3, 5} {5, 11} (ne_finset_of_mem 3 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {3, 5} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {5, 11} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (6 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 5, 6} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (6 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {6, 8} {6, 7} (ne_finset_of_mem 8 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {6, 8} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {6, 7} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (7 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 7, 8} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (7 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {4, 7} {6, 7} (ne_finset_of_mem 4 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {4, 7} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {6, 7} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (8 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 7, 8} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (8 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {6, 8} {4, 8} (ne_finset_of_mem 6 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {6, 8} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {4, 8} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (9 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {9, 10, 11} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (9 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {1, 9} {3, 9} (ne_finset_of_mem 1 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 1 {1, 9} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {3, 9} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (10 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {9, 10, 11} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (10 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {2, 10} {1, 10} (ne_finset_of_mem 2 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 1 {2, 10} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {1, 10} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star4Triples.filter fun b => (11 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {9, 10, 11} (Finset.mem_filter.mpr ⟨by simp [star4Triples], by simp⟩)
    have h2 : 2 ≤ ((Finset.univ.biUnion star4Match).filter fun e => (11 : Fin 12) ∈ e).card :=
      card_ge_two_of_mem {5, 11} {2, 11} (ne_finset_of_mem 5 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 1 {5, 11} (by simp [star4Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {2, 11} (by simp [star4Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2

private def star5Triples : Finset (Finset (Fin 12)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 7, 8}, {0, 9, 10}, {1, 3, 11}}

private def star5Color (b : Finset (Fin 12)) : Fin 5 :=
  if (2 : Fin 12) ∈ b then 0
  else if (4 : Fin 12) ∈ b then 1
  else if (7 : Fin 12) ∈ b then 3
  else if (9 : Fin 12) ∈ b then 4
  else 2

private def star5Match : Fin 5 → Finset (Finset (Fin 12))
  | 0 => {{5, 11}, {6, 8}, {7, 10}, {4, 9}}
  | 1 => {{6, 11}, {2, 5}, {8, 9}, {1, 7}}
  | 2 => {{7, 9}, {2, 4}, {8, 10}}
  | 3 => {{6, 10}, {2, 3}, {4, 5}, {9, 11}}
  | 4 => ∅

private lemma star5_hc3 : ∀ a ∈ star5Triples, ∀ b ∈ star5Triples,
    a ≠ b → (∃ x ∈ a, x ∈ b) → star5Color a ≠ star5Color b := by
  intro a ha b hb hne ⟨x, hxa, hxb⟩
  simp only [star5Triples, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact (hne rfl).elim
      | (simp [star5Color]; done)
      | (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb;
         rcases hxa with rfl | rfl | rfl <;> simp at hxb)

private lemma star5_hNm : ∀ c : Fin 5, ∀ e₁ ∈ star5Match c, ∀ e₂ ∈ star5Match c,
    e₁ ≠ e₂ → ∀ x ∈ e₁, x ∉ e₂ := by
  intro c e₁ he₁ e₂ he₂ hne x hx1 hx2
  fin_cases c
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | (simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> simp at hx2)
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | (simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> simp at hx2)
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;>
      first | exact hne rfl | (simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> simp at hx2)
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | (simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> simp at hx2)
  · exact Finset.notMem_empty _ he₁

private lemma star5_hNL3 : ∀ a ∈ star5Triples, ∀ e ∈ star5Match (star5Color a),
    ∀ x ∈ a, x ∉ e := by
  intro a ha e he x hxa hxe
  simp only [star5Triples, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : star5Color {0, 1, 2} = 0 := by simp [star5Color]
    rw [hc] at he; simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)
  · have hc : star5Color {0, 3, 4} = 1 := by simp [star5Color]
    rw [hc] at he; simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)
  · have hc : star5Color {0, 5, 6} = 2 := by simp [star5Color]
    rw [hc] at he; simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)
  · have hc : star5Color {0, 7, 8} = 3 := by simp [star5Color]
    rw [hc] at he; simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)
  · have hc : star5Color {0, 9, 10} = 4 := by simp [star5Color]
    rw [hc] at he; exact Finset.notMem_empty _ he
  · have hc : star5Color {1, 3, 11} = 2 := by simp [star5Color]
    rw [hc] at he; simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxe; rcases hxa with rfl | rfl | rfl <;> simp at hxe)

private lemma star5_hN_card2 : ∀ c : Fin 5, ∀ e ∈ star5Match c, e.card = 2 := by
  intro c e he
  fin_cases c
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  · exact (Finset.notMem_empty _ he).elim

private lemma star5_hN_no_tri : ∀ c : Fin 5, ∀ e ∈ star5Match c,
    ∀ t ∈ star5Triples, ¬ (∀ x ∈ e, x ∈ t) := by
  intro c e he t ht hsub
  have hpair_not : ∀ (u v : Fin 12), ({u, v} : Finset (Fin 12)) = e → ¬ (u ∈ t ∧ v ∈ t) → False :=
    fun u v heq h => h ⟨hsub u (heq ▸ Finset.mem_insert_self _ _),
      hsub v (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  simp only [star5Triples, Finset.mem_insert, Finset.mem_singleton] at ht
  fin_cases c
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hpair_not _ _ rfl (by simp)
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hpair_not _ _ rfl (by simp)
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hpair_not _ _ rfl (by simp)
  · simp only [star5Match, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hpair_not _ _ rfl (by simp)
  · exact Finset.notMem_empty _ he

private lemma star5_hdeg : ∀ v : Fin 12,
    5 ≤ 2 * (star5Triples.filter fun b => v ∈ b).card +
      ((Finset.univ.biUnion star5Match).filter fun e => v ∈ e).card := by
  intro v
  have hM : ∀ (c : Fin 5) (e : Finset (Fin 12)), e ∈ star5Match c → e ∈ Finset.univ.biUnion star5Match :=
    fun c e he => Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, he⟩
  fin_cases v
  · have h1 : 3 ≤ (star5Triples.filter fun b => (0 : Fin 12) ∈ b).card :=
      card_ge_three_of_mem {0, 1, 2} {0, 3, 4} {0, 5, 6}
        (ne_finset_of_mem 1 (by simp) (by simp))
        (ne_finset_of_mem 1 (by simp) (by simp))
        (ne_finset_of_mem 3 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
        (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
        (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    exact le_trans (by decide : 5 ≤ 2 * 3 + 0) (Nat.add_le_add (Nat.mul_le_mul_left 2 h1) (Nat.zero_le _))
  · have h1 : 2 ≤ (star5Triples.filter fun b => (1 : Fin 12) ∈ b).card :=
      card_ge_two_of_mem {0, 1, 2} {1, 3, 11} (ne_finset_of_mem 0 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
        (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 1 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (1 : Fin 12) ∈ e).card :=
      card_ge_one_of_mem {1, 7} (Finset.mem_filter.mpr ⟨hM 1 {1, 7} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (2 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 1, 2} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (2 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {2, 5} {2, 4} {2, 3}
        (ne_finset_of_mem 5 (by simp) (by simp))
        (ne_finset_of_mem 5 (by simp) (by simp))
        (ne_finset_of_mem 4 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 1 {2, 5} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {2, 4} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 3 {2, 3} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 2 ≤ (star5Triples.filter fun b => (3 : Fin 12) ∈ b).card :=
      card_ge_two_of_mem {0, 3, 4} {1, 3, 11} (ne_finset_of_mem 0 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
        (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 1 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (3 : Fin 12) ∈ e).card :=
      card_ge_one_of_mem {2, 3} (Finset.mem_filter.mpr ⟨hM 3 {2, 3} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (4 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 3, 4} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (4 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {4, 9} {2, 4} {4, 5}
        (ne_finset_of_mem 9 (by simp) (by simp))
        (ne_finset_of_mem 9 (by simp) (by simp))
        (ne_finset_of_mem 2 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {4, 9} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {2, 4} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 3 {4, 5} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (5 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 5, 6} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (5 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {5, 11} {2, 5} {4, 5}
        (ne_finset_of_mem 11 (by simp) (by simp))
        (ne_finset_of_mem 11 (by simp) (by simp))
        (ne_finset_of_mem 2 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {5, 11} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {2, 5} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 3 {4, 5} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (6 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 5, 6} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (6 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {6, 8} {6, 11} {6, 10}
        (ne_finset_of_mem 8 (by simp) (by simp))
        (ne_finset_of_mem 8 (by simp) (by simp))
        (ne_finset_of_mem 11 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {6, 8} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {6, 11} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 3 {6, 10} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (7 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 7, 8} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (7 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {7, 10} {1, 7} {7, 9}
        (ne_finset_of_mem 10 (by simp) (by simp))
        (ne_finset_of_mem 10 (by simp) (by simp))
        (ne_finset_of_mem 1 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {7, 10} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {1, 7} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {7, 9} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (8 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 7, 8} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (8 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {6, 8} {8, 9} {8, 10}
        (ne_finset_of_mem 6 (by simp) (by simp))
        (ne_finset_of_mem 6 (by simp) (by simp))
        (ne_finset_of_mem 9 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {6, 8} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {8, 9} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {8, 10} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (9 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 9, 10} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (9 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {4, 9} {8, 9} {7, 9}
        (ne_finset_of_mem 4 (by simp) (by simp))
        (ne_finset_of_mem 4 (by simp) (by simp))
        (ne_finset_of_mem 8 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {4, 9} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {8, 9} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {7, 9} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (10 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {0, 9, 10} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (10 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {7, 10} {8, 10} {6, 10}
        (ne_finset_of_mem 7 (by simp) (by simp))
        (ne_finset_of_mem 7 (by simp) (by simp))
        (ne_finset_of_mem 8 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {7, 10} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 2 {8, 10} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 3 {6, 10} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
  · have h1 : 1 ≤ (star5Triples.filter fun b => (11 : Fin 12) ∈ b).card :=
      card_ge_one_of_mem {1, 3, 11} (Finset.mem_filter.mpr ⟨by simp [star5Triples], by simp⟩)
    have h2 : 3 ≤ ((Finset.univ.biUnion star5Match).filter fun e => (11 : Fin 12) ∈ e).card :=
      card_ge_three_of_mem {5, 11} {6, 11} {9, 11}
        (ne_finset_of_mem 5 (by simp) (by simp))
        (ne_finset_of_mem 5 (by simp) (by simp))
        (ne_finset_of_mem 6 (by simp) (by simp))
        (Finset.mem_filter.mpr ⟨hM 0 {5, 11} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 1 {6, 11} (by simp [star5Match]), by simp⟩)
        (Finset.mem_filter.mpr ⟨hM 3 {9, 11} (by simp [star5Match]), by simp⟩)
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2

end StarCanonical

open scoped Classical

/- ### Section 1: Basic All-Triples `Fin 12` Linear-Space Identities -/

lemma card_eq_three_of_mem_L3 {L : Finset (Finset (Fin 12))}
    (hle3 : ∀ b ∈ L, b.card ≤ 3) {b : Finset (Fin 12)}
    (hb : b ∈ L.filter fun a => 3 ≤ a.card) : b.card = 3 := by
  have h1 := Finset.mem_filter.mp hb
  have h2 := hle3 b h1.1
  omega

lemma mem_support_of_full_support_12 (L : Finset (Finset (Fin 12)))
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) (v : Fin 12) :
    ∃ b ∈ L.filter (fun b => 3 ≤ b.card), v ∈ b := by
  have huniv : (L.filter fun b => 3 ≤ b.card).biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hw12)
  have hv : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id := by rw [huniv]; exact Finset.mem_univ v
  exact Finset.mem_biUnion.mp hv

lemma deg2_add_two_deg3_eq_11 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 12) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 11 := by
  have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hfilt : L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) =
      (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b := by
    ext b; simp only [Finset.mem_filter]; exact and_assoc.symm
  rw [hfilt] at hdeg
  have hsum : ∑ a ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (a.card - 1) =
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
    calc ∑ a ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (a.card - 1)
        = ∑ _a ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), 2 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha3 := card_eq_three_of_mem_L3 hle3 (Finset.mem_filter.mp ha).1
          omega
      _ = 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

lemma deg3_pos_of_full_support_12 (L : Finset (Finset (Fin 12)))
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) (v : Fin 12) :
    1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  obtain ⟨b, hb, hvb⟩ := mem_support_of_full_support_12 L hw12 v
  exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩⟩

lemma deg2_le_9_of_full_support_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) (v : Fin 12) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 := by
  have h1 := deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
  have h2 := deg3_pos_of_full_support_12 L hw12 v
  omega

lemma deg3_le_5_of_all_triples (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 12) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5 := by
  have h1 := deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
  omega

lemma sum_deg_eq_three_mul (H : Finset (Finset (Fin 12)))
    (h3 : ∀ b ∈ H, b.card = 3) :
    ∑ v : Fin 12, (H.filter fun b => v ∈ b).card = 3 * H.card := by
  have h := E19Wave5.sum_card_eq_sum_deg H
  have hl : ∑ b ∈ H, b.card = 3 * H.card := by
    calc ∑ b ∈ H, b.card = ∑ _b ∈ H, 3 := Finset.sum_congr rfl fun b hb => h3 b hb
      _ = 3 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

lemma pair_eq_block_of_lin {K : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    {u v : Fin 12} (huv : u ≠ v)
    {a b : Finset (Fin 12)} (ha : a ∈ K) (hb : b ∈ K)
    (hua : u ∈ a) (hva : v ∈ a) (hub : u ∈ b) (hvb : v ∈ b) : a = b := by
  by_contra hne
  have hle := hlin a ha b hb hne
  have hsub : ({u, v} : Finset (Fin 12)) ⊆ a ∩ b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hua, hub⟩
    · exact Finset.mem_inter.mpr ⟨hva, hvb⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    calc 2 = ({u, v} : Finset (Fin 12)).card := (Finset.card_pair huv).symm
      _ ≤ (a ∩ b).card := Finset.card_le_card hsub
  omega

lemma pair_mem_L2_of_no_triple (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v)
    (hno : ∀ b ∈ L.filter (fun a => 3 ≤ a.card), ¬ (u ∈ b ∧ v ∈ b)) :
    ({u, v} : Finset (Fin 12)) ∈ L.filter (fun e => e.card = 2) := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have h2 := hsize e heL
  have he2 : e.card = 2 := by
    by_contra hne2
    exact hno e (Finset.mem_filter.mpr ⟨heL, by omega⟩) ⟨hue, hve⟩
  have heq : e = {u, v} := by
    have hsub : ({u, v} : Finset (Fin 12)) ⊆ e := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, he2])).symm
  rw [← heq]
  exact Finset.mem_filter.mpr ⟨heL, he2⟩

lemma block_inter_deg_eq {H : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    {b : Finset (Fin 12)} (hb : b ∈ H) :
    ((H.erase b).filter fun a => (b ∩ a).Nonempty).card =
      ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) := by
  have hunion : (H.erase b).filter (fun a => (b ∩ a).Nonempty) =
      b.biUnion (fun v => (H.erase b).filter fun a => v ∈ a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨ha, ⟨v, hvb, hva⟩⟩
      exact ⟨v, hvb, ha, hva⟩
    · rintro ⟨v, hvb, ha, hva⟩
      exact ⟨ha, ⟨v, hvb, hva⟩⟩
  have hdisj : Set.PairwiseDisjoint (b : Set (Fin 12))
      (fun v => (H.erase b).filter fun a => v ∈ a) := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro a hau hav
    have hau' := Finset.mem_filter.mp hau
    have hav' := Finset.mem_filter.mp hav
    have hba := pair_eq_block_of_lin hlin huv (Finset.mem_of_mem_erase hau'.1) hb
      hau'.2 hav'.2 hu hv
    exact (Finset.mem_erase.mp hau'.1).1 hba
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun v hv => ?_
  have heq : (H.erase b).filter (fun a => v ∈ a) = (H.filter fun a => v ∈ a).erase b := by
    ext a; simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hv⟩)]

lemma sum_choose_two_inter_le {H : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    (U : Finset (Fin 12)) :
    ∑ b ∈ H, (b ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  have hdisj : Set.PairwiseDisjoint (H : Set (Finset (Fin 12)))
      (fun b => (b ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    have hpa' := Finset.mem_powersetCard.mp hpa
    have hpb' := Finset.mem_powersetCard.mp hpb
    have hsub : p ⊆ a ∩ b := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hpa'.1 hx)).1, (Finset.mem_inter.mp (hpb'.1 hx)).1⟩
    have h2 : 2 ≤ (a ∩ b).card := hpa'.2 ▸ Finset.card_le_card hsub
    have hle := hlin a ha b hb hab
    omega
  have hsubU : H.biUnion (fun b => (b ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
    have hpb' := Finset.mem_powersetCard.mp hpb
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx => (Finset.mem_inter.mp (hpb'.1 hx)).2, hpb'.2⟩
  calc ∑ b ∈ H, (b ∩ U).card.choose 2
      = ∑ b ∈ H, ((b ∩ U).powersetCard 2).card := by
        refine Finset.sum_congr rfl fun b _ => (Finset.card_powersetCard 2 (b ∩ U)).symm
    _ = (H.biUnion fun b => (b ∩ U).powersetCard 2).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.powersetCard 2).card := Finset.card_le_card hsubU
    _ = U.card.choose 2 := Finset.card_powersetCard 2 U

lemma deg_le_of_subset {H : Finset (Finset (Fin 12))}
    (h3 : ∀ b ∈ H, b.card = 3)
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    {W : Finset (Fin 12)} (hsub : ∀ b ∈ H, b ⊆ W) (v : Fin 12) (hv : v ∈ W) :
    2 * (H.filter fun b => v ∈ b).card ≤ W.card - 1 := by
  have hdisj : Set.PairwiseDisjoint (H.filter (fun b => v ∈ b) : Set (Finset (Fin 12)))
      (fun b => b.erase v) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have hxa' := Finset.mem_erase.mp hxa
    have hxb' := Finset.mem_erase.mp hxb
    exact hab (pair_eq_block_of_lin hlin hxa'.1 ha'.1 hb'.1 hxa'.2 ha'.2 hxb'.2 hb'.2)
  have hinc : (H.filter fun b => v ∈ b).biUnion (fun b => b.erase v) ⊆ W.erase v := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
    have hb' := Finset.mem_filter.mp hb
    have hxb' := Finset.mem_erase.mp hxb
    exact Finset.mem_erase.mpr ⟨hxb'.1, hsub b hb'.1 hxb'.2⟩
  have hle := Finset.card_le_card hinc
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hv] at hle
  have hsum : ∑ b ∈ H.filter (fun b => v ∈ b), (b.erase v).card =
      2 * (H.filter fun b => v ∈ b).card := by
    calc ∑ b ∈ H.filter (fun b => v ∈ b), (b.erase v).card
        = ∑ _b ∈ H.filter (fun b => v ∈ b), 2 := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hb' := Finset.mem_filter.mp hb
          rw [Finset.card_erase_of_mem hb'.2, h3 b hb'.1]
      _ = 2 * (H.filter fun b => v ∈ b).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/- ### Section 2: Match-Absorb-Fournier, Maximal Matching, & Deficit-1 -/

/-- **Match-Absorb-Fournier on `Fin 12`**: given a proper `k`-coloring `c3` of `L_{≥3}` (`k ≤ 12`)
and matchings `N : Fin k → Finset (Finset (Fin 12))` (each disjoint from color class `c`) such that
`G_rem = L₂ \ ⋃ N` has `Δ(G_rem) ≤ 12 - k` and `{v : deg_{G_rem}(v) = 12 - k}` acyclic, `L` admits
a proper `12`-coloring. -/
theorem color_of_match_absorb_fournier_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (N : Fin k → Finset (Finset (Fin 12)))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNL3 : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 12)),
      e ∈ N (c3 A) → Disjoint A.1 e)
    (hdeg : ∀ v : Fin 12,
      k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 12)
    (hforest : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 12) →
      B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L2 := L.filter fun e => e.card = 2
  let U := Finset.univ.biUnion N
  let E := L2 \ U
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hfilt_eq : ∀ v : Fin 12,
      E.filter (fun e => v ∈ e) = (L.filter fun e => e.card = 2 ∧ v ∈ e) \ U := by
    intro v; ext e; simp only [E, L2, Finset.mem_filter, Finset.mem_sdiff]; exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, h2, h4⟩, h3⟩, fun ⟨⟨h1, h2, h4⟩, h3⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
  have hdegE : ∀ v : Fin 12, (E.filter fun e => v ∈ e).card ≤ 12 - k := by
    intro v; rw [hfilt_eq v]; dsimp only [U]; have := hdeg v; omega
  have hforE : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v => (E.filter fun e => v ∈ e).card = 12 - k) →
      B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hB hBne
    refine hforest B (fun v hv => ?_) hBne
    have hvE := (Finset.mem_filter.mp (hB hv)).2
    rw [hfilt_eq v] at hvE; dsimp only [U] at hvE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨c2, hc2⟩ := E19Fournier.fournier_edge_coloring E (12 - k) h2E hdegE hforE
  have hpick : ∀ e : Finset (Fin 12), e ∈ U → ∃ c : Fin k, e ∈ N c := fun e he => by
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he; exact ⟨c, hec⟩
  let col : L → Fin 12 := fun a =>
    if h3 : 3 ≤ a.1.card then
      ⟨(c3 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h3⟩⟩).1,
        by have := (c3 ⟨a.1, Finset.mem_filter.mpr ⟨a.2, h3⟩⟩).2; omega⟩
    else if hU : a.1 ∈ U then
      let c := (hpick a.1 hU).choose
      ⟨c.1, by have := c.2; omega⟩
    else
      have haE : a.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨a.2, by have := hsize a.1 a.2; omega⟩, hU⟩
      ⟨k + (c2 ⟨a.1, haE⟩).1, by have := (c2 ⟨a.1, haE⟩).2; omega⟩
  refine ⟨col, fun A B hne hmeet heq => ?_⟩
  obtain ⟨z, hz⟩ := hmeet
  have hzA : z ∈ A.1 := (Finset.mem_inter.mp hz).1
  have hzB : z ∈ B.1 := (Finset.mem_inter.mp hz).2
  have hval := congrArg Fin.val heq
  dsimp only [col] at hval
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · simp only [dif_pos hA3, dif_pos hB3] at hval
    exact hc3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) ⟨z, hz⟩ (Fin.ext hval)
  · by_cases hBU : B.1 ∈ U
    · simp only [dif_pos hA3, dif_neg hB3, dif_pos hBU] at hval
      have hce : c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ = (hpick B.1 hBU).choose := Fin.ext hval
      have hdisj := hNL3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ B.1
        (hce ▸ (hpick B.1 hBU).choose_spec)
      exact Finset.disjoint_left.mp hdisj hzA hzB
    · simp only [dif_pos hA3, dif_neg hB3, dif_neg hBU] at hval
      have := (c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩).2; omega
  · by_cases hAU : A.1 ∈ U
    · simp only [dif_neg hA3, dif_pos hAU, dif_pos hB3] at hval
      have hce : c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ = (hpick A.1 hAU).choose := Fin.ext hval.symm
      have hdisj := hNL3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ A.1
        (hce ▸ (hpick A.1 hAU).choose_spec)
      exact Finset.disjoint_left.mp hdisj hzB hzA
    · simp only [dif_neg hA3, dif_neg hAU, dif_pos hB3] at hval
      have := (c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩).2; omega
  · by_cases hAU : A.1 ∈ U <;> by_cases hBU : B.1 ∈ U
    · simp only [dif_neg hA3, dif_neg hB3, dif_pos hAU, dif_pos hBU] at hval
      have hce : (hpick A.1 hAU).choose = (hpick B.1 hBU).choose := Fin.ext hval
      have hdisj := hNmatch (hpick A.1 hAU).choose A.1 (hpick A.1 hAU).choose_spec
        B.1 (hce ▸ (hpick B.1 hBU).choose_spec) (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hdisj hzA hzB
    · simp only [dif_neg hA3, dif_neg hB3, dif_pos hAU, dif_neg hBU] at hval
      have := (hpick A.1 hAU).choose.2; omega
    · simp only [dif_neg hA3, dif_neg hB3, dif_neg hAU, dif_pos hBU] at hval
      have := (hpick B.1 hBU).choose.2; omega
    · simp only [dif_neg hA3, dif_neg hB3, dif_neg hAU, dif_neg hBU] at hval
      have haE : A.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨A.2, by have := hsize A.1 A.2; omega⟩, hAU⟩
      have hbE : B.1 ∈ E := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨B.2, by have := hsize B.1 B.2; omega⟩, hBU⟩
      exact hc2 ⟨A.1, haE⟩ ⟨B.1, hbE⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
        ⟨z, hz⟩ (Fin.ext (by omega))

/-- Every simple edge set `E` on a subset `U ⊆ Fin n` contains an inclusion-maximal matching `M`:
no edge of `E` lies completely inside `U \ ⋃ M`. -/
theorem exists_maximal_matching {n : ℕ} (E : Finset (Finset (Fin n)))
    (h2 : ∀ e ∈ E, e.card = 2) (U : Finset (Fin n)) :
    ∃ M ⊆ E, (∀ e ∈ M, e ⊆ U) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e ∈ E, ¬ (e ⊆ U \ M.biUnion id)) := by
  suffices h : ∀ k : ℕ, ∀ V : Finset (Fin n), V.card ≤ k →
      ∃ M ⊆ E, (∀ e ∈ M, e ⊆ V) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ e ∈ E, ¬ (e ⊆ V \ M.biUnion id)) from h U.card U (le_refl _)
  intro k
  induction k with
  | zero =>
    intro V hV
    refine ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim, fun e heE hsub => ?_⟩
    have hle : e.card ≤ (V \ (∅ : Finset (Finset (Fin n))).biUnion id).card := Finset.card_le_card hsub
    have h2e := h2 e heE
    have hVs : (V \ (∅ : Finset (Finset (Fin n))).biUnion id).card ≤ V.card :=
      Finset.card_le_card Finset.sdiff_subset
    omega
  | succ k ih =>
    intro V hV
    by_cases hex : ∃ e ∈ E, e ⊆ V
    · obtain ⟨e₀, he₀E, he₀V⟩ := hex
      have hcard : (V \ e₀).card ≤ k := by
        rw [Finset.card_sdiff_of_subset he₀V, h2 e₀ he₀E]; omega
      obtain ⟨M', hM'E, hM'V, hM'disj, hM'max⟩ := ih (V \ e₀) hcard
      refine ⟨insert e₀ M', Finset.insert_subset_iff.mpr ⟨he₀E, hM'E⟩, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heM'
        · exact he₀V
        · exact (hM'V e heM').trans Finset.sdiff_subset
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp he₂ with rfl | h2'
        · exact (hne rfl).elim
        · exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
            (Finset.mem_sdiff.mp (hM'V e₂ h2' hz2)).2 hz1
        · exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
            (Finset.mem_sdiff.mp (hM'V e₁ h1 hz1)).2 hz2
        · exact hM'disj e₁ h1 e₂ h2' hne
      · intro e heE hsub
        refine hM'max e heE (fun z hz => ?_)
        have hz' := hsub hz
        obtain ⟨hzV, hzNot⟩ := Finset.mem_sdiff.mp hz'
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzV, fun hze0 => hzNot ?_⟩, fun hzM' => hzNot ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_insert_self _ _, hze0⟩
        · obtain ⟨e', he'M', hze'⟩ := Finset.mem_biUnion.mp hzM'
          exact Finset.mem_biUnion.mpr ⟨e', Finset.mem_insert_of_mem he'M', hze'⟩
    · push Not at hex
      refine ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, fun e heE hsub => hex e heE ?_⟩
      simpa using hsub

/-- **Universal Deficit-1 Matching + Fournier Theorem on `Fin 12`**:
If `L` is an all-triples linear space on `Fin 12` (`2 ≤ |a| ≤ 3`) where every vertex lies in at
least `d` triples (`∀ v, d ≤ deg₃(v)`) and `L₃` admits a proper `k`-coloring with `k ≤ 2 * d + 1`
and `k ≤ 12`, then `L` admits a proper `12`-coloring. -/
theorem color_of_deficit_one_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (d k : ℕ) (hk : k ≤ 2 * d + 1) (hk12 : k ≤ 12)
    (hd : ∀ v : Fin 12, d ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let D : Finset (Fin 12) := Finset.univ.filter fun v => (L3.filter fun b => v ∈ b).card = d
  let S : Fin k → Finset (Fin 12) := fun c =>
    (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  have h2L2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  -- Build sequential vertex-disjoint matchings inside D \ S_c by induction on i ≤ k
  have hseq : ∀ i : ℕ, i ≤ k →
      ∃ N : Fin k → Finset (Finset (Fin 12)),
        (∀ c : Fin k, N c ⊆ L2) ∧
        (∀ c : Fin k, i ≤ c.1 → N c = ∅) ∧
        (∀ c : Fin k, ∀ e ∈ N c, e ⊆ D \ S c) ∧
        (∀ c : Fin k, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ c : Fin k, c.1 < i →
          ∀ e ∈ L2, ¬ (e ⊆ (D \ (Finset.univ.biUnion N).biUnion id) \ S c)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun c hc => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨N, hNL2, hNzero, hNsub, hNmatch, hNmax⟩ := ih (by omega)
      let ci : Fin k := ⟨i, by omega⟩
      let R : Finset (Fin 12) := D \ (Finset.univ.biUnion N).biUnion id
      obtain ⟨Mi, hMiL2, hMiU, hMimatch, hMimax⟩ := exists_maximal_matching L2 h2L2 (R \ S ci)
      let N' : Fin k → Finset (Finset (Fin 12)) := fun c => if c = ci then Mi else N c
      have hU_sub : (Finset.univ.biUnion N).biUnion id ⊆ (Finset.univ.biUnion N').biUnion id := by
        intro v hv
        obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
        have hcne : c ≠ ci := by
          intro hceq
          rw [hceq] at hec
          rw [hNzero ci (le_refl _)] at hec
          exact Finset.notMem_empty _ hec
        refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, ?_⟩, hve⟩
        dsimp only [N']; rw [if_neg hcne]; exact hec
      refine ⟨N', ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs; exact hMiL2; exact hNL2 c
      · intro c hc; dsimp only [N']
        have hne : c ≠ ci := fun h => by have := congrArg Fin.val h; dsimp only [ci] at this; omega
        rw [if_neg hne]; exact hNzero c (by omega)
      · intro c e he; dsimp only [N'] at he; split_ifs at he with hceq
        · subst hceq
          have h1 := hMiU e he
          exact fun z hz => Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (h1 hz)).1).1, (Finset.mem_sdiff.mp (h1 hz)).2⟩
        · exact hNsub c e he
      · intro c; dsimp only [N']; split_ifs; exact hMimatch; exact hNmatch c
      · intro c hc e heL2 hsub
        by_cases hceq : c = ci
        · subst hceq
          refine hMimax e heL2 (fun z hz => ?_)
          have hz1 := Finset.mem_sdiff.mp (hsub hz)
          have hz2 := Finset.mem_sdiff.mp hz1.1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz2.1, ?_⟩, hz1.2⟩, ?_⟩
          · intro hmem; exact hz2.2 (hU_sub hmem)
          · intro hmem
            obtain ⟨e', he', hze'⟩ := Finset.mem_biUnion.mp hmem
            exact hz2.2 (Finset.mem_biUnion.mpr ⟨e',
              Finset.mem_biUnion.mpr ⟨ci, Finset.mem_univ _, by dsimp only [N']; rw [if_pos rfl]; exact he'⟩, hze'⟩)
        · have hlt : c.1 < i := by
            have : c.1 ≠ i := fun h => hceq (Fin.ext h)
            omega
          refine hNmax c hlt e heL2 (fun z hz => ?_)
          have hz1 := Finset.mem_sdiff.mp (hsub hz)
          have hz2 := Finset.mem_sdiff.mp hz1.1
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz2.1, fun hmem => hz2.2 (hU_sub hmem)⟩, hz1.2⟩
  obtain ⟨N, hNL2, _, hNsub, hNmatch, hNmax⟩ := hseq k (le_refl k)
  let U := Finset.univ.biUnion N
  have hNL3 : ∀ (A : ↑L3) (e : Finset (Fin 12)), e ∈ N (c3 A) → Disjoint A.1 e := by
    intro A e he
    rw [Finset.disjoint_left]
    intro v hvA hve
    have hvS : v ∈ S (c3 A) := Finset.mem_biUnion.mpr
      ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hvA⟩
    exact (Finset.mem_sdiff.mp (hNsub (c3 A) e he hve)).2 hvS
  have hdeg_le : ∀ v : Fin 12,
      k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card ≤ 12 := by
    intro v
    have hrel := deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
    have hdv := hd v
    have hsub_le : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card ≤
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card := Finset.card_le_card Finset.sdiff_subset
    omega
  have htight_sub : ∀ v : Fin 12,
      k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card = 12 →
      k = 2 * d + 1 ∧ v ∈ D ∧ v ∉ U.biUnion id := by
    intro v hv
    have hrel := deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
    change _ + 2 * (L3.filter fun b => v ∈ b).card = 11 at hrel
    have hdv := hd v
    change d ≤ (L3.filter fun b => v ∈ b).card at hdv
    have hsub_le : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card ≤
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card := Finset.card_le_card Finset.sdiff_subset
    have hk_eq : k = 2 * d + 1 := by omega
    have hdv_eq : (L3.filter fun b => v ∈ b).card = d := by omega
    have hvD : v ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv_eq⟩
    have hvNotU : v ∉ U.biUnion id := by
      intro hmem
      obtain ⟨e, heU, hve⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp heU
      have heL2 := hNL2 c hec
      have he_in : e ∈ L.filter (fun e => e.card = 2 ∧ v ∈ e) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heL2).1, (Finset.mem_filter.mp heL2).2, hve⟩
      have hlt : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card <
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
        have : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) \ U := by rw [heq]; exact he_in
        exact (Finset.mem_sdiff.mp this).2 heU
      omega
    exact ⟨hk_eq, hvD, hvNotU⟩
  have hfor : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card = 12) →
      B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ U).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hBT hBne
    obtain ⟨x, hxB⟩ := hBne
    refine ⟨x, hxB, ?_⟩
    have hzero : (((L.filter fun e => e.card = 2) \ U).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have he' := Finset.mem_filter.mp he
      have heL2 : e ∈ L2 := (Finset.mem_sdiff.mp he'.1).1
      have heB : e ⊆ B := he'.2.2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (h2L2 e heL2)
      have huT := htight_sub u (Finset.mem_filter.mp (hBT (heB (by simp)))).2
      have hvT := htight_sub v (Finset.mem_filter.mp (hBT (heB (by simp)))).2
      -- Both u and v lie in exactly d triples, so together hit ≤ 2d < 2d + 1 = k colors!
      let Cu : Finset (Fin k) := Finset.univ.filter fun c => u ∈ S c
      let Cv : Finset (Fin k) := Finset.univ.filter fun c => v ∈ S c
      have hCu_le : ∀ w : Fin 12, w ∈ D → (Finset.univ.filter fun c : Fin k => w ∈ S c).card ≤ d := by
        intro w hwD
        have hsubC : (Finset.univ.filter fun c : Fin k => w ∈ S c) ⊆
            (L3.attach.filter fun A => w ∈ A.1).image c3 := by
          intro c hc
          have hwSc := (Finset.mem_filter.mp hc).2
          obtain ⟨A, hA, hwA⟩ := Finset.mem_biUnion.mp hwSc
          exact Finset.mem_image.mpr
            ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hwA⟩, (Finset.mem_filter.mp hA).2⟩
        have hcard_eq : (L3.attach.filter fun A => w ∈ A.1).card = (L3.filter fun b => w ∈ b).card := by
          refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro A₁ _ A₂ _ heq; exact Subtype.ext heq
          · intro b hb; have hb' := Finset.mem_filter.mp hb
            exact ⟨⟨b, hb'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb'.2⟩, rfl⟩
        calc (Finset.univ.filter fun c : Fin k => w ∈ S c).card
            ≤ ((L3.attach.filter fun A => w ∈ A.1).image c3).card := Finset.card_le_card hsubC
          _ ≤ (L3.attach.filter fun A => w ∈ A.1).card := Finset.card_image_le
          _ = (L3.filter fun b => w ∈ b).card := hcard_eq
          _ = d := (Finset.mem_filter.mp hwD).2
      have hlt_univ : (Cu ∪ Cv).card < (Finset.univ : Finset (Fin k)).card := by
        have h1 := Finset.card_union_le Cu Cv
        have h2 := hCu_le u huT.2.1
        have h3 := hCu_le v hvT.2.1
        have hk_eq := huT.1
        rw [Finset.card_univ, Fintype.card_fin]
        dsimp only [Cu, Cv] at h1 ⊢
        omega
      have hne_univ : Cu ∪ Cv ≠ Finset.univ := fun heq => by rw [heq] at hlt_univ; omega
      obtain ⟨c, hcNot⟩ : ∃ c : Fin k, c ∉ Cu ∪ Cv := by
        by_contra hall; push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      have huNotS : u ∉ S c := fun h => hcNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hvNotS : v ∉ S c := fun h => hcNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      refine hNmax c c.2 {u, v} heL2 (fun z hz => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huT.2.1, huT.2.2⟩, huNotS⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvT.2.1, hvT.2.2⟩, hvNotS⟩
    rw [hzero]; simp
  exact color_of_match_absorb_fournier_12 L hsize k hk12 c3 N hc3 hNmatch hNL3 hdeg_le hfor

/- ### Section 3: Degeneracy Coloring & Clique Lemmas -/

/-- Greedy `k`-coloring from `(k - 1)`-degeneracy of the block intersection graph. -/
theorem exists_coloring_of_degen (K : Finset (Finset (Fin 12))) (k : ℕ)
    (hdegen : ∀ H ⊆ K, H.Nonempty →
      ∃ b ∈ H, ((H.erase b).filter fun a => (b ∩ a).Nonempty).card < k) :
    ∃ c : ↑K → Fin k, ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  suffices h : ∀ m : ℕ, ∀ H : Finset (Finset (Fin 12)), H ⊆ K → H.card ≤ m →
      ∃ c : ↑H → Fin k, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B from
    h K.card K (Subset.refl _) (le_refl _)
  intro m
  induction m with
  | zero =>
    intro H _ hH0
    have hemp : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hH0)
    subst hemp
    exact ⟨fun A => (Finset.notMem_empty _ A.2).elim, fun A => (Finset.notMem_empty _ A.2).elim⟩
  | succ m ih =>
    intro H hHK hHm
    by_cases hemp : H = ∅
    · subst hemp
      exact ⟨fun A => (Finset.notMem_empty _ A.2).elim, fun A => (Finset.notMem_empty _ A.2).elim⟩
    · obtain ⟨b, hbH, hdeg⟩ := hdegen H hHK (Finset.nonempty_iff_ne_empty.mpr hemp)
      have hcard' : (H.erase b).card ≤ m := by
        rw [Finset.card_erase_of_mem hbH]; omega
      obtain ⟨c', hc'⟩ := ih (H.erase b) ((Finset.erase_subset b H).trans hHK) hcard'
      let N_b := (H.erase b).filter fun a => (b ∩ a).Nonempty
      let used : Finset (Fin k) :=
        ((H.erase b).attach.filter fun A => (b ∩ A.1).Nonempty).image c'
      have hcard_att : ((H.erase b).attach.filter fun A => (b ∩ A.1).Nonempty).card = N_b.card := by
        refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
        · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
        · intro A₁ _ A₂ _ heq; exact Subtype.ext heq
        · intro a ha; have ha' := Finset.mem_filter.mp ha
          exact ⟨⟨a, ha'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha'.2⟩, rfl⟩
      have hused_lt : used.card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc used.card ≤ ((H.erase b).attach.filter fun A => (b ∩ A.1).Nonempty).card :=
              Finset.card_image_le
          _ = N_b.card := hcard_att
          _ < k := hdeg
      obtain ⟨γ, hγ⟩ : ∃ γ : Fin k, γ ∉ used := by
        by_contra hall; push Not at hall
        have heq : used = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [heq] at hused_lt; omega
      let c : ↑H → Fin k := fun A =>
        if hAb : A.1 = b then γ else c' ⟨A.1, Finset.mem_erase.mpr ⟨hAb, A.2⟩⟩
      refine ⟨c, fun A B hne hmeet heq => ?_⟩
      dsimp only [c] at heq
      by_cases hA : A.1 = b <;> by_cases hB : B.1 = b
      · exact hne (Subtype.ext (hA.trans hB.symm))
      · simp only [dif_pos hA, dif_neg hB] at heq
        have hB' : B.1 ∈ H.erase b := Finset.mem_erase.mpr ⟨hB, B.2⟩
        apply hγ
        rw [heq]
        exact Finset.mem_image.mpr ⟨⟨B.1, hB'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hA ▸ hmeet⟩, rfl⟩
      · simp only [dif_neg hA, dif_pos hB] at heq
        have hA' : A.1 ∈ H.erase b := Finset.mem_erase.mpr ⟨hA, A.2⟩
        apply hγ
        rw [← heq]
        have hmeet' : (b ∩ A.1).Nonempty := by rw [Finset.inter_comm, ← hB]; exact hmeet
        exact Finset.mem_image.mpr ⟨⟨A.1, hA'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmeet'⟩, rfl⟩
      · simp only [dif_neg hA, dif_neg hB] at heq
        exact hc' ⟨A.1, Finset.mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, Finset.mem_erase.mpr ⟨hB, B.2⟩⟩
          (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet heq

/-- Any `t + 1`-block family (`2 ≤ t`) that is NOT `(t - 1)`-colorable contains a `t`-clique
(a subset of `t` pairwise intersecting blocks). -/
lemma exists_clique_of_card_not_colorable (K : Finset (Finset (Fin 12))) (t : ℕ)
    (ht : 2 ≤ t) (hcard : K.card = t + 1)
    (hno : ¬ ∃ c : ↑K → Fin (t - 1), ∀ A B : ↑K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ F ⊆ K, F.card = t ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
  -- Helper: any subset R of K with |R| ≤ t - 1 is (t - 1)-colorable by injection
  have hcol_of_split : ∀ (C0 C1 : Finset (Finset (Fin 12))),
      (∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint a b) →
      (∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → Disjoint a b) →
      Disjoint C0 C1 →
      (K \ (C0 ∪ C1)).card + (if C0.Nonempty then 1 else 0) + (if C1.Nonempty then 1 else 0) ≤ t - 1 →
      False := by
    intro C0 C1 hC0 hC1 h01 hcnt
    let R := K \ (C0 ∪ C1)
    let eR : ↑R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
    let k0 := if C0.Nonempty then 1 else 0
    let k1 := if C1.Nonempty then 1 else 0
    have hlt0 : C0.Nonempty → 0 < t - 1 := fun h => by
      have : k0 = 1 := if_pos h; omega
    have hlt1 : C1.Nonempty → k0 < t - 1 := fun h => by
      have : k1 = 1 := if_pos h; omega
    let col : ↑K → Fin (t - 1) := fun A =>
      if hA0 : A.1 ∈ C0 then ⟨0, hlt0 ⟨A.1, hA0⟩⟩
      else if hA1 : A.1 ∈ C1 then ⟨k0, hlt1 ⟨A.1, hA1⟩⟩
      else
        have hAR : A.1 ∈ R := Finset.mem_sdiff.mpr ⟨A.2, fun h => by
          rcases Finset.mem_union.mp h with h0 | h1
          · exact hA0 h0
          · exact hA1 h1⟩
        ⟨k0 + k1 + (eR ⟨A.1, hAR⟩).1, by have := (eR ⟨A.1, hAR⟩).2; dsimp only [R, k0, k1] at this ⊢; omega⟩
    refine hno ⟨col, fun A B hne hmeet heq => ?_⟩
    have hval := congrArg Fin.val heq
    dsimp only [col] at hval
    by_cases hA0 : A.1 ∈ C0 <;> by_cases hB0 : B.1 ∈ C0
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet
        (hC0 A.1 hA0 B.1 hB0 (fun h => hne (Subtype.ext h)))
    · by_cases hB1 : B.1 ∈ C1
      · simp only [dif_pos hA0, dif_neg hB0, dif_pos hB1] at hval
        have : k0 = 1 := if_pos ⟨A.1, hA0⟩; omega
      · simp only [dif_pos hA0, dif_neg hB0, dif_neg hB1] at hval
        have : k0 = 1 := if_pos ⟨A.1, hA0⟩; omega
    · by_cases hA1 : A.1 ∈ C1
      · simp only [dif_neg hA0, dif_pos hA1, dif_pos hB0] at hval
        have : k0 = 1 := if_pos ⟨B.1, hB0⟩; omega
      · simp only [dif_neg hA0, dif_neg hA1, dif_pos hB0] at hval
        have : k0 = 1 := if_pos ⟨B.1, hB0⟩; omega
    · by_cases hA1 : A.1 ∈ C1 <;> by_cases hB1 : B.1 ∈ C1
      · exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet
          (hC1 A.1 hA1 B.1 hB1 (fun h => hne (Subtype.ext h)))
      · simp only [dif_neg hA0, dif_neg hB0, dif_pos hA1, dif_neg hB1] at hval
        have : k1 = 1 := if_pos ⟨A.1, hA1⟩; omega
      · simp only [dif_neg hA0, dif_neg hB0, dif_neg hA1, dif_pos hB1] at hval
        have : k1 = 1 := if_pos ⟨B.1, hB1⟩; omega
      · simp only [dif_neg hA0, dif_neg hB0, dif_neg hA1, dif_neg hB1] at hval
        have hAR : A.1 ∈ R := Finset.mem_sdiff.mpr ⟨A.2, fun h => by
          rcases Finset.mem_union.mp h with h0 | h1; exact hA0 h0; exact hA1 h1⟩
        have hBR : B.1 ∈ R := Finset.mem_sdiff.mpr ⟨B.2, fun h => by
          rcases Finset.mem_union.mp h with h0 | h1; exact hB0 h0; exact hB1 h1⟩
        have hidx : eR ⟨A.1, hAR⟩ = eR ⟨B.1, hBR⟩ := Fin.ext (by omega)
        have hsubeq := eR.injective hidx
        exact hne (Subtype.ext (Subtype.mk.inj hsubeq))
  by_contra hnoCliq
  push Not at hnoCliq
  -- First, K cannot be a clique (else erasing any block gives a t-clique)
  have hex_disj : ∃ a₁ ∈ K, ∃ a₂ ∈ K, a₁ ≠ a₂ ∧ Disjoint a₁ a₂ := by
    by_contra hall
    push Not at hall
    obtain ⟨x, hxK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    obtain ⟨a, ha, b, hb, hab, hnot⟩ := hnoCliq (K.erase x) (Finset.erase_subset x K)
      (by rw [Finset.card_erase_of_mem hxK, hcard]; omega)
    exact hall a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
      (Finset.disjoint_iff_inter_eq_empty.mpr hnot)
  obtain ⟨a₁, ha₁K, a₂, ha₂K, ha₁₂, hdisj12⟩ := hex_disj
  let R := (K.erase a₁).erase a₂
  have hRcard : R.card = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₁₂.symm, ha₂K⟩),
      Finset.card_erase_of_mem ha₁K, hcard]
    omega
  by_cases hRdisj : ∃ b₁ ∈ R, ∃ b₂ ∈ R, b₁ ≠ b₂ ∧ Disjoint b₁ b₂
  · obtain ⟨b₁, hb₁R, b₂, hb₂R, hb₁₂, hdb⟩ := hRdisj
    have hdisjC : Disjoint ({a₁, a₂} : Finset (Finset (Fin 12))) {b₁, b₂} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      have h1 := Finset.mem_erase.mp hb₁R
      have h1' := Finset.mem_erase.mp h1.2
      have h2 := Finset.mem_erase.mp hb₂R
      have h2' := Finset.mem_erase.mp h2.2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp_all
    have hsubK : ({a₁, a₂} : Finset (Finset (Fin 12))) ∪ {b₁, b₂} ⊆ K := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
      · rcases h with rfl | rfl <;> assumption
      · rcases h with rfl | rfl
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₁R)
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₂R)
    have hsz4 : (({a₁, a₂} : Finset (Finset (Fin 12))) ∪ {b₁, b₂}).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisjC, Finset.card_pair ha₁₂, Finset.card_pair hb₁₂]
    refine hcol_of_split {a₁, a₂} {b₁, b₂} ?_ ?_ hdisjC ?_
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hdisj12
      · exact hdisj12.symm
      · exact (hxy rfl).elim
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hdb
      · exact hdb.symm
      · exact (hxy rfl).elim
    · have h4le : 4 ≤ t + 1 := by have := Finset.card_le_card hsubK; omega
      rw [Finset.card_sdiff_of_subset hsubK, hcard, hsz4]
      have hne1 : ({a₁, a₂} : Finset (Finset (Fin 12))).Nonempty := ⟨a₁, by simp⟩
      have hne2 : ({b₁, b₂} : Finset (Finset (Fin 12))).Nonempty := ⟨b₁, by simp⟩
      simp only [hne1, hne2, ↓reduceIte]
      omega
  · -- R is a (t - 1)-clique; neither insert a₁ R nor insert a₂ R can be a t-clique!
    push Not at hRdisj
    have hRcliq : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (x ∩ y).Nonempty := fun x hx y hy hxy =>
      Finset.not_disjoint_iff_nonempty_inter.mp (hRdisj x hx y hy hxy)
    have ha₁NotR : a₁ ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have ha₂NotR : a₂ ∉ R := fun h => (Finset.mem_erase.mp h).1 rfl
    have hmiss : ∀ a ∈ K, a ∉ R → ∃ b ∈ R, Disjoint a b := by
      intro a haK haNotR
      have hsub : insert a R ⊆ K := Finset.insert_subset_iff.mpr
        ⟨haK, (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)⟩
      have hct : (insert a R).card = t := by
        rw [Finset.card_insert_of_notMem haNotR, hRcard]; omega
      obtain ⟨x, hx, y, hy, hxy, hnot⟩ := hnoCliq (insert a R) hsub hct
      have hd : Disjoint x y := Finset.disjoint_iff_inter_eq_empty.mpr hnot
      rcases Finset.mem_insert.mp hx with rfl | hxR <;>
      rcases Finset.mem_insert.mp hy with rfl | hyR
      · exact (hxy rfl).elim
      · exact ⟨y, hyR, hd⟩
      · exact ⟨x, hxR, hd.symm⟩
      · exact (Finset.not_nonempty_empty (hnot ▸ hRcliq x hxR y hyR hxy)).elim
    obtain ⟨b₁, hb₁R, hdb1⟩ := hmiss a₁ ha₁K ha₁NotR
    obtain ⟨b₂, hb₂R, hdb2⟩ := hmiss a₂ ha₂K ha₂NotR
    have hb₁K : b₁ ∈ K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₁R)
    have hb₂K : b₂ ∈ K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₂R)
    have ha1b1 : a₁ ≠ b₁ := fun h => ha₁NotR (h ▸ hb₁R)
    have ha2b2 : a₂ ≠ b₂ := fun h => ha₂NotR (h ▸ hb₂R)
    have ha1b2 : a₁ ≠ b₂ := fun h => ha₁NotR (h ▸ hb₂R)
    have ha2b1 : a₂ ≠ b₁ := fun h => ha₂NotR (h ▸ hb₁R)
    by_cases hb12 : b₁ = b₂
    · subst hb12
      -- {a₁, a₂, b₁} are three pairwise disjoint blocks!
      let C0 : Finset (Finset (Fin 12)) := {a₁, a₂, b₁}
      have hC0sub : C0 ⊆ K := by
        intro x hx; simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hC0card : C0.card = 3 := by
        dsimp only [C0]
        rw [Finset.card_insert_of_notMem (by simp [ha₁₂, ha1b1]), Finset.card_pair ha2b1]
      refine hcol_of_split C0 ∅ ?_ (fun _ h => (Finset.notMem_empty _ h).elim)
        (Finset.disjoint_empty_right _) ?_
      · intro x hx y hy hxy
        simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact hdisj12
        · exact hdb1
        · exact hdisj12.symm
        · exact (hxy rfl).elim
        · exact hdb2
        · exact hdb1.symm
        · exact hdb2.symm
        · exact (hxy rfl).elim
      · simp only [Finset.union_empty, Finset.not_nonempty_empty, ↓reduceIte]
        rw [Finset.card_sdiff_of_subset hC0sub, hcard, hC0card]
        have hne0 : C0.Nonempty := ⟨a₁, by simp [C0]⟩
        simp only [hne0, ↓reduceIte]
        omega
    · -- {a₁, b₁} and {a₂, b₂} are two disjoint pairs!
      have hdisjC : Disjoint ({a₁, b₁} : Finset (Finset (Fin 12))) {a₂, b₂} := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact ha₁₂ h
        · exact ha1b2 h
        · exact ha2b1 h.symm
        · exact hb12 h
      have hsubK : ({a₁, b₁} : Finset (Finset (Fin 12))) ∪ {a₂, b₂} ⊆ K := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
        · rcases h with rfl | rfl <;> assumption
        · rcases h with rfl | rfl <;> assumption
      have hsz4 : (({a₁, b₁} : Finset (Finset (Fin 12))) ∪ {a₂, b₂}).card = 4 := by
        rw [Finset.card_union_of_disjoint hdisjC, Finset.card_pair ha1b1, Finset.card_pair ha2b2]
      refine hcol_of_split {a₁, b₁} {a₂, b₂} ?_ ?_ hdisjC ?_
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hdb1
        · exact hdb1.symm
        · exact (hxy rfl).elim
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hdb2
        · exact hdb2.symm
        · exact (hxy rfl).elim
      · have h4le : 4 ≤ t + 1 := by have := Finset.card_le_card hsubK; omega
        rw [Finset.card_sdiff_of_subset hsubK, hcard, hsz4]
        have hne1 : ({a₁, b₁} : Finset (Finset (Fin 12))).Nonempty := ⟨a₁, by simp⟩
        have hne2 : ({a₂, b₂} : Finset (Finset (Fin 12))).Nonempty := ⟨a₂, by simp⟩
        simp only [hne1, hne2, ↓reduceIte]
        omega

/-- Every linear `3`-uniform clique `F` on `Fin 12` with `5 ≤ |F|` is either a `5`-star
(`|F| = 5` and all blocks share one vertex `v₀`) or has support size `≤ 7`. -/
lemma clique_five_star_or_supp_le_seven (F : Finset (Finset (Fin 12)))
    (h3 : ∀ b ∈ F, b.card = 3)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcliq : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty)
    (h5 : 5 ≤ F.card) :
    (F.card = 5 ∧ ∃ v₀ : Fin 12, ∀ b ∈ F, v₀ ∈ b) ∨ (F.biUnion id).card ≤ 7 := by
  obtain ⟨v₀, _, hv₀max⟩ := Finset.exists_max_image Finset.univ
    (fun v : Fin 12 => (F.filter fun b => v ∈ b).card) Finset.univ_nonempty
  set d := (F.filter fun b => v₀ ∈ b).card
  have hd_le5 : d ≤ 5 := by
    have h := deg_le_of_subset h3 hlin (fun _ _ => Finset.subset_univ _) v₀ (Finset.mem_univ v₀)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  by_cases hd2 : d ≤ 2
  · -- Impossible: any block b₀ ∈ F intersects at most 3*(2-1) = 3 other blocks, so |F| ≤ 4
    exfalso
    obtain ⟨b₀, hb₀F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hall : (F.erase b₀).filter (fun a => (b₀ ∩ a).Nonempty) = F.erase b₀ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => h.1, fun h => ⟨h, hcliq b₀ hb₀F a h.2 h.1.symm⟩⟩
    have hdeg := block_inter_deg_eq hlin hb₀F
    rw [hall, Finset.card_erase_of_mem hb₀F] at hdeg
    have hsum : ∑ v ∈ b₀, ((F.filter fun a => v ∈ a).card - 1) ≤ ∑ _v ∈ b₀, 1 :=
      Finset.sum_le_sum fun v _ => by have := hv₀max v (Finset.mem_univ v); omega
    rw [Finset.sum_const, smul_eq_mul, mul_one, h3 b₀ hb₀F] at hsum
    omega
  · by_cases hd3 : d = 3
    · -- Support of F lies in the 7-point union of the 3 blocks through v₀!
      right
      let S0 := F.filter fun b => v₀ ∈ b
      let W := S0.biUnion id
      have hW_card : W.card ≤ 7 := by
        have hsub : W ⊆ insert v₀ (S0.biUnion fun b => b.erase v₀) := by
          intro x hx
          obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
          by_cases hxv : x = v₀
          · exact hxv ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_erase.mpr ⟨hxv, hxb⟩⟩)
        calc W.card ≤ (insert v₀ (S0.biUnion fun b => b.erase v₀)).card := Finset.card_le_card hsub
          _ ≤ (S0.biUnion fun b => b.erase v₀).card + 1 := Finset.card_insert_le _ _
          _ ≤ (∑ b ∈ S0, (b.erase v₀).card) + 1 := by
              have := Finset.card_biUnion_le (s := S0) (t := fun b => b.erase v₀); omega
          _ = (∑ _b ∈ S0, 2) + 1 := by
              congr 1; refine Finset.sum_congr rfl fun b hb => ?_
              have hb' := Finset.mem_filter.mp hb
              rw [Finset.card_erase_of_mem hb'.2, h3 b hb'.1]
          _ = 7 := by rw [Finset.sum_const, smul_eq_mul]; change d * 2 + 1 = 7; omega
      have hFsubW : F.biUnion id ⊆ W := by
        intro x hx
        obtain ⟨b, hbF, hxb⟩ := Finset.mem_biUnion.mp hx
        by_cases hv0b : v₀ ∈ b
        · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbF, hv0b⟩, hxb⟩
        · -- b intersects all 3 blocks of S0 at 3 distinct points of W, so b ⊆ W!
          have hpick : ∀ a ∈ S0, ∃ y ∈ b ∩ W, y ∈ a.erase v₀ := by
            intro a ha
            have ha' := Finset.mem_filter.mp ha
            have hne : a ≠ b := fun h => hv0b (h ▸ ha'.2)
            obtain ⟨y, hy⟩ := hcliq a ha'.1 b hbF hne
            have hy' := Finset.mem_inter.mp hy
            have hyv : y ≠ v₀ := fun h => hv0b (h ▸ hy'.2)
            exact ⟨y, Finset.mem_inter.mpr ⟨hy'.2, Finset.mem_biUnion.mpr ⟨a, ha, hy'.1⟩⟩,
              Finset.mem_erase.mpr ⟨hyv, hy'.1⟩⟩
          choose g hgBW hgA using hpick
          have h3le : 3 ≤ (b ∩ W).card := by
            have hinj : S0.card ≤ (b ∩ W).card := by
              refine Finset.card_le_card_of_injOn
                (fun a => if h : a ∈ S0 then g a h else ⟨0, by omega⟩) ?_ ?_
              · intro a ha; have hai := Finset.mem_coe.mp ha; simp only [hai, dite_true]; exact hgBW a hai
              · intro a₁ h1 a₂ h2 heq
                have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
                simp only [h1', h2', dite_true] at heq
                have ha1 := Finset.mem_filter.mp h1'; have ha2 := Finset.mem_filter.mp h2'
                exact pair_eq_block_of_lin hlin (Finset.mem_erase.mp (hgA a₁ h1')).1 ha1.1 ha2.1
                  (Finset.mem_erase.mp (hgA a₁ h1')).2 ha1.2
                  (Finset.mem_erase.mp (heq ▸ hgA a₂ h2')).2 ha2.2
            change d ≤ (b ∩ W).card at hinj; omega
          have hbeq : b ∩ W = b :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3 b hbF]; omega)
          exact (Finset.mem_inter.mp (hbeq.symm ▸ hxb)).2
      exact (Finset.card_le_card hFsubW).trans hW_card
    · -- d ≥ 4: NO block b ∈ F can miss v₀ (it has only 3 points, can't hit ≥ 4 star arms!)
      have hd4 : 4 ≤ d := by omega
      left
      let S0 := F.filter fun b => v₀ ∈ b
      have hall : ∀ b ∈ F, v₀ ∈ b := by
        intro b hbF
        by_contra hv0b
        have hpick : ∀ a ∈ S0, ∃ y ∈ b, y ∈ a.erase v₀ := by
          intro a ha
          have ha' := Finset.mem_filter.mp ha
          have hne : a ≠ b := fun h => hv0b (h ▸ ha'.2)
          obtain ⟨y, hy⟩ := hcliq a ha'.1 b hbF hne
          have hy' := Finset.mem_inter.mp hy
          exact ⟨y, hy'.2, Finset.mem_erase.mpr ⟨fun h => hv0b (h ▸ hy'.2), hy'.1⟩⟩
        choose g hgb hgA using hpick
        have hle : S0.card ≤ b.card := by
          refine Finset.card_le_card_of_injOn
            (fun a => if h : a ∈ S0 then g a h else ⟨0, by omega⟩) ?_ ?_
          · intro a ha; have hai := Finset.mem_coe.mp ha; simp only [hai, dite_true]; exact hgb a hai
          · intro a₁ h1 a₂ h2 heq
            have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
            simp only [h1', h2', dite_true] at heq
            have ha1 := Finset.mem_filter.mp h1'; have ha2 := Finset.mem_filter.mp h2'
            exact pair_eq_block_of_lin hlin (Finset.mem_erase.mp (hgA a₁ h1')).1 ha1.1 ha2.1
              (Finset.mem_erase.mp (hgA a₁ h1')).2 ha1.2
              (Finset.mem_erase.mp (heq ▸ hgA a₂ h2')).2 ha2.2
        have hb3 := h3 b hbF
        change d ≤ b.card at hle; omega
      have hFeq : F = S0 := by
        ext b; simp only [S0, Finset.mem_filter]
        exact ⟨fun h => ⟨h, hall b h⟩, fun h => h.1⟩
      have hFcard : F.card = 5 := by rw [hFeq] at h5 ⊢; change 5 ≤ d at h5; change d = 5; omega
      exact ⟨hFcard, v₀, hall⟩

/-- **Analytic Closure 4 (`|L₃| = 7`)**: Every full-support all-triples linear space on `Fin 12`
with `|L₃| = 7` has `χ(L₃) ≤ 5`. -/
theorem five_colorable_of_card_seven_12 (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hm7 : (L.filter fun b => 3 ≤ b.card).card = 7)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  by_contra hno5
  obtain ⟨F, hFL3, hF6, hFcliq⟩ := exists_clique_of_card_not_colorable L3 6 (by omega) hm7 hno5
  have h3F : ∀ b ∈ F, b.card = 3 := fun b hb => card_eq_three_of_mem_L3 hle3 (hFL3 hb)
  have hlinF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (Finset.mem_filter.mp (hFL3 ha)).1 b (Finset.mem_filter.mp (hFL3 hb)).1
  rcases clique_five_star_or_supp_le_seven F h3F hlinF hFcliq (by omega) with ⟨h5, _⟩ | hsupp7
  · omega
  · have hrem : (L3 \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFL3, hm7, hF6]
    obtain ⟨B, hBeq⟩ := Finset.card_eq_one.mp hrem
    have hBL3 : B ∈ L3 := (Finset.mem_sdiff.mp (hBeq.symm ▸ Finset.mem_singleton_self B)).1
    have hB3 : B.card = 3 := card_eq_three_of_mem_L3 hle3 hBL3
    have hunion : L3.biUnion id ⊆ F.biUnion id ∪ B := by
      intro x hx
      obtain ⟨b, hbL3, hxb⟩ := Finset.mem_biUnion.mp hx
      by_cases hbF : b ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hbF, hxb⟩)
      · have hbB : b = B := Finset.mem_singleton.mp (hBeq ▸ Finset.mem_sdiff.mpr ⟨hbL3, hbF⟩)
        exact Finset.mem_union_right _ (hbB ▸ hxb)
    have hle10 : (L3.biUnion id).card ≤ 10 := by
      calc (L3.biUnion id).card ≤ (F.biUnion id ∪ B).card := Finset.card_le_card hunion
        _ ≤ (F.biUnion id).card + B.card := Finset.card_union_le _ _
        _ ≤ 7 + 3 := by omega
    omega

/- ### Section 4: Equiv Transport & Explicit Closures for `m = 5` and `m = 6, ¬ 4-col` -/

private lemma colorable_of_equiv (L : Finset (Finset (Fin 12))) (σ : Fin 12 ≃ Fin 12)
    (hcol : ∃ c : ↑(L.image (fun b => b.image σ)) → Fin 12,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨c', hc'⟩ := hcol
  refine ⟨fun A => c' ⟨A.1.image σ, Finset.mem_image.mpr ⟨A.1, A.2, rfl⟩⟩, fun A B hne hmeet => ?_⟩
  have hne' : (⟨A.1.image σ, Finset.mem_image.mpr ⟨A.1, A.2, rfl⟩⟩ :
      ↑(L.image (fun b => b.image σ))) ≠ ⟨B.1.image σ, Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩⟩ := by
    intro heq
    have himg : A.1.image σ = B.1.image σ := Subtype.mk.inj heq
    apply hne; apply Subtype.ext
    ext x
    constructor
    · intro hx
      have : σ x ∈ B.1.image σ := himg ▸ Finset.mem_image_of_mem σ hx
      obtain ⟨y, hyB, hy⟩ := Finset.mem_image.mp this
      exact σ.injective hy ▸ hyB
    · intro hx
      have : σ x ∈ A.1.image σ := himg.symm ▸ Finset.mem_image_of_mem σ hx
      obtain ⟨y, hyA, hy⟩ := Finset.mem_image.mp this
      exact σ.injective hy ▸ hyA
  obtain ⟨z, hz⟩ := hmeet
  have hmeet' : (A.1.image σ ∩ B.1.image σ).Nonempty :=
    ⟨σ z, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem σ (Finset.mem_inter.mp hz).1,
      Finset.mem_image_of_mem σ (Finset.mem_inter.mp hz).2⟩⟩
  exact hc' _ _ hne' hmeet'

private lemma lin_space_image_equiv (L : Finset (Finset (Fin 12))) (σ : Fin 12 ≃ Fin 12)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) :
    let L' := L.image fun b => b.image σ
    (∀ a ∈ L', 2 ≤ a.card) ∧
    (∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1) ∧
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L', i ∈ e ∧ j ∈ e) ∧
    (∀ b ∈ L', b.card ≤ 3) ∧
    L'.filter (fun b => 3 ≤ b.card) = (L.filter fun b => 3 ≤ b.card).image (fun b => b.image σ) := by
  intro L'
  have hinj_img : ∀ b : Finset (Fin 12), (b.image σ).card = b.card :=
    fun b => Finset.card_image_of_injective b σ.injective
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; rw [hinj_img]; exact hsize b hb
  · intro a ha b hb hab
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne : a₀ ≠ b₀ := fun h => hab (h ▸ rfl)
    have hinter : a₀.image σ ∩ b₀.image σ = (a₀ ∩ b₀).image σ := by
      ext y; simp only [Finset.mem_inter, Finset.mem_image]
      exact ⟨fun ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩ => ⟨x₁, ⟨hx₁, σ.injective (h1.trans h2.symm) ▸ hx₂⟩, h1⟩,
        fun ⟨x, ⟨hx₁, hx₂⟩, h⟩ => ⟨⟨x, hx₁, h⟩, ⟨x, hx₂, h⟩⟩⟩
    rw [hinter, hinj_img]
    exact hlin a₀ ha₀ b₀ hb₀ hne
  · intro i j hij
    have hne : σ.symm i ≠ σ.symm j := fun h => hij (by simpa using congrArg σ h)
    obtain ⟨e, heL, hi, hj⟩ := hcov (σ.symm i) (σ.symm j) hne
    exact ⟨e.image σ, Finset.mem_image.mpr ⟨e, heL, rfl⟩,
      Finset.mem_image.mpr ⟨σ.symm i, hi, σ.apply_symm_apply i⟩,
      Finset.mem_image.mpr ⟨σ.symm j, hj, σ.apply_symm_apply j⟩⟩
  · intro a ha; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; rw [hinj_img]; exact hle3 b hb
  · ext a; simp only [L', Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h3⟩; exact ⟨b, ⟨hb, by rwa [hinj_img] at h3⟩, rfl⟩
    · rintro ⟨b, ⟨hb, h3⟩, rfl⟩; exact ⟨⟨b, hb, rfl⟩, by rwa [hinj_img]⟩

private lemma close_star4_canonical (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3 : L.filter (fun b => 3 ≤ b.card) = star4Triples) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hU_sub : Finset.univ.biUnion star4Match ⊆ L.filter (fun e => e.card = 2) := by
    intro e he
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (star4_hN_card2 c e hec)
    exact pair_mem_L2_of_no_triple L hsize hcov huv fun b hb ⟨hu, hv⟩ =>
      star4_hN_no_tri c {u, v} hec b (hL3 ▸ hb) fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
  have hdeg_le11 : ∀ v : Fin 12,
      4 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion star4Match).card ≤ 11 := by
    intro v
    have hrel := deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
    rw [hL3] at hrel
    have hsub_v : (Finset.univ.biUnion star4Match).filter (fun e => v ∈ e) ⊆
        L.filter (fun e => e.card = 2 ∧ v ∈ e) := fun e he => by
      have he' := Finset.mem_filter.mp he
      have heL2 := Finset.mem_filter.mp (hU_sub he'.1)
      exact Finset.mem_filter.mpr ⟨heL2.1, heL2.2, he'.2⟩
    have hsdiff_eq : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion star4Match =
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \
          (Finset.univ.biUnion star4Match).filter (fun e => v ∈ e) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, h3⟩, fun h => h4 h.1⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, h3⟩, fun h => h4 ⟨h, h3⟩⟩⟩
    rw [hsdiff_eq, Finset.card_sdiff_of_subset hsub_v]
    have hle_card := Finset.card_le_card hsub_v
    have hok : 4 ≤ 2 * (star4Triples.filter fun b => v ∈ b).card +
        ((Finset.univ.biUnion star4Match).filter fun e => v ∈ e).card := by
      convert star4_hdeg v
    omega
  refine color_of_match_absorb_fournier_12 L hsize 4 (by omega)
    (fun A => star4Color A.1) star4Match ?_ ?_ ?_ ?_ ?_
  · intro A B hne ⟨x, hx⟩
    have hx' := Finset.mem_inter.mp hx
    exact star4_hc3 A.1 (hL3 ▸ A.2) B.1 (hL3 ▸ B.2) (fun h => hne (Subtype.ext h)) ⟨x, hx'.1, hx'.2⟩
  · intro c e₁ he₁ e₂ he₂ hne
    exact Finset.disjoint_left.mpr (star4_hNm c e₁ he₁ e₂ he₂ hne)
  · intro A e he
    exact Finset.disjoint_left.mpr (star4_hNL3 A.1 (hL3 ▸ A.2) e he)
  · intro v; have := hdeg_le11 v; omega
  · intro B hB hBne
    exfalso
    obtain ⟨v, hvB⟩ := hBne
    have hv12 := (Finset.mem_filter.mp (hB hvB)).2
    have := hdeg_le11 v
    omega

/-- **Analytic Closure 2 (`|L₃| = 5`)**: Every full-support all-triples linear space on `Fin 12`
with `|L₃| = 5` is `12`-colorable. -/
theorem close_m5_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hm5 : (L.filter fun b => 3 ≤ b.card).card = 5)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  have h3L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => card_eq_three_of_mem_L3 hle3 hb
  have hlinL3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hsum_deg : ∑ v : Fin 12, (L3.filter fun b => v ∈ b).card = 15 := by
    have := sum_deg_eq_three_mul L3 h3L3; omega
  have hdeg_pos : ∀ v : Fin 12, 1 ≤ (L3.filter fun b => v ∈ b).card :=
    deg3_pos_of_full_support_12 L hw12
  by_cases hle3deg : ∀ v : Fin 12, (L3.filter fun b => v ∈ b).card ≤ 3
  · -- 2-degenerate => 3-colorable => closed by Deficit-1!
    have hdegen : ∀ H ⊆ L3, H.Nonempty →
        ∃ b ∈ H, ((H.erase b).filter fun a => (b ∩ a).Nonempty).card < 3 := by
      intro H hHL3 hHne
      by_contra hall; push Not at hall
      have hH4 : 4 ≤ H.card := by
        obtain ⟨b, hbH⟩ := hHne
        have h1 := hall b hbH
        have h2 : ((H.erase b).filter fun a => (b ∩ a).Nonempty).card ≤ (H.erase b).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_erase_of_mem hbH] at h2; omega
      have hsum_ge : 12 ≤ ∑ b ∈ H, ((H.erase b).filter fun a => (b ∩ a).Nonempty).card := by
        calc 12 ≤ 3 * H.card := by omega
          _ = ∑ _b ∈ H, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ b ∈ H, ((H.erase b).filter fun a => (b ∩ a).Nonempty).card :=
              Finset.sum_le_sum fun b hb => hall b hb
      have hsum_le : ∑ b ∈ H, ((H.erase b).filter fun a => (b ∩ a).Nonempty).card ≤
          ∑ v : Fin 12, ((L3.filter fun b => v ∈ b).card * ((L3.filter fun b => v ∈ b).card - 1)) := by
        calc ∑ b ∈ H, ((H.erase b).filter fun a => (b ∩ a).Nonempty).card
            ≤ ∑ b ∈ L3, ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card := by
              refine (Finset.sum_le_sum fun b hb => Finset.card_le_card fun a ha => ?_).trans
                (Finset.sum_le_sum_of_subset hHL3)
              have ha' := Finset.mem_filter.mp ha
              have hae := Finset.mem_erase.mp ha'.1
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hae.1, hHL3 hae.2⟩, ha'.2⟩
          _ = ∑ b ∈ L3, ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 1) :=
              Finset.sum_congr rfl fun b hb => block_inter_deg_eq hlinL3 hb
          _ = ∑ v : Fin 12, ∑ b ∈ L3.filter (fun a => v ∈ a), ((L3.filter fun a => v ∈ a).card - 1) := by
              trans ∑ b ∈ L3, ∑ v : Fin 12, if v ∈ b then ((L3.filter fun a => v ∈ a).card - 1) else 0
              · refine Finset.sum_congr rfl fun b _ => ?_
                rw [← Finset.sum_filter]
                congr 1; ext v; simp
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
          _ = ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card * ((L3.filter fun a => v ∈ a).card - 1)) := by
              refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_const, smul_eq_mul]
      have hsum_9 : ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card * ((L3.filter fun a => v ∈ a).card - 1)) ≤ 9 := by
        have hstep : ∀ v : Fin 12,
            (L3.filter fun a => v ∈ a).card * ((L3.filter fun a => v ∈ a).card - 1) ≤
            3 * ((L3.filter fun a => v ∈ a).card - 1) := by
          intro v; have := hle3deg v; exact Nat.mul_le_mul_right _ this
        calc ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card * ((L3.filter fun a => v ∈ a).card - 1))
            ≤ ∑ v : Fin 12, 3 * ((L3.filter fun a => v ∈ a).card - 1) :=
              Finset.sum_le_sum fun v _ => hstep v
          _ = 3 * ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card - 1) := (Finset.mul_sum _ _ _).symm
          _ = 9 := by
              have hsub : ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card - 1) + 12 =
                  ∑ v : Fin 12, (L3.filter fun a => v ∈ a).card := by
                calc ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card - 1) + 12
                    = ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card - 1) + ∑ _v : Fin 12, 1 := by simp
                  _ = ∑ v : Fin 12, (((L3.filter fun a => v ∈ a).card - 1) + 1) := Finset.sum_add_distrib.symm
                  _ = ∑ v : Fin 12, (L3.filter fun a => v ∈ a).card :=
                      Finset.sum_congr rfl fun v _ => by have := hdeg_pos v; omega
              omega
      omega
    obtain ⟨c3, hc3⟩ := exists_coloring_of_degen L3 3 hdegen
    exact color_of_deficit_one_12 L hsize hlin hcov hle3 1 3 (by omega) (by omega) hdeg_pos c3 hc3
  · -- Some v₀ has deg₃(v₀) ≥ 4 => unique star4 + 1 disjoint triple!
    push Not at hle3deg
    obtain ⟨v₀, hv₀4⟩ := hle3deg
    have hv₀_eq4 : (L3.filter fun b => v₀ ∈ b).card = 4 := by
      have h1 : (L3.filter fun b => v₀ ∈ b).card +
          ∑ v ∈ Finset.univ.erase v₀, (L3.filter fun b => v ∈ b).card = 15 := by
        rw [Finset.add_sum_erase Finset.univ (fun v : Fin 12 => (L3.filter fun b => v ∈ b).card)
          (Finset.mem_univ v₀)]; exact hsum_deg
      have h2 : 11 ≤ ∑ v ∈ Finset.univ.erase v₀, (L3.filter fun b => v ∈ b).card := by
        calc 11 = ∑ _v ∈ Finset.univ.erase v₀, 1 := by simp
          _ ≤ ∑ v ∈ Finset.univ.erase v₀, (L3.filter fun b => v ∈ b).card :=
              Finset.sum_le_sum fun v _ => hdeg_pos v
      omega
    have hother_deg1 : ∀ v : Fin 12, v ≠ v₀ → (L3.filter fun b => v ∈ b).card = 1 := by
      intro v hvv0
      by_contra hne1
      have hge2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by have := hdeg_pos v; omega
      have h1 : (L3.filter fun b => v₀ ∈ b).card + (L3.filter fun b => v ∈ b).card +
          ∑ u ∈ (Finset.univ.erase v₀).erase v, (L3.filter fun b => u ∈ b).card = 15 := by
        rw [add_assoc,
          Finset.add_sum_erase (Finset.univ.erase v₀) (fun u : Fin 12 => (L3.filter fun b => u ∈ b).card)
            (Finset.mem_erase.mpr ⟨hvv0, Finset.mem_univ v⟩),
          Finset.add_sum_erase Finset.univ (fun u : Fin 12 => (L3.filter fun b => u ∈ b).card)
            (Finset.mem_univ v₀)]
        exact hsum_deg
      have h2 : 10 ≤ ∑ u ∈ (Finset.univ.erase v₀).erase v, (L3.filter fun b => u ∈ b).card := by
        calc 10 = ∑ _u ∈ (Finset.univ.erase v₀).erase v, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvv0, Finset.mem_univ v⟩),
                Finset.card_erase_of_mem (Finset.mem_univ v₀)]; simp
          _ ≤ ∑ u ∈ (Finset.univ.erase v₀).erase v, (L3.filter fun b => u ∈ b).card :=
              Finset.sum_le_sum fun u _ => hdeg_pos u
      omega
    -- Extract the 4 star triples T0..T3 and the unique 5th triple B
    let Star := L3.filter fun b => v₀ ∈ b
    have hStar4 : Star.card = 4 := hv₀_eq4
    let eS : Fin 4 ≃ ↑Star := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hStar4])).symm
    let T : Fin 4 → Finset (Fin 12) := fun i => (eS i).1
    have hTL3 : ∀ i, T i ∈ L3 := fun i => (Finset.mem_filter.mp (eS i).2).1
    have hv0T : ∀ i, v₀ ∈ T i := fun i => (Finset.mem_filter.mp (eS i).2).2
    have hTinj : Function.Injective T := fun i j h => eS.injective (Subtype.ext h)
    have hRem1 : (L3 \ Star).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hm5, hStar4]
    obtain ⟨B, hBeq⟩ := Finset.card_eq_one.mp hRem1
    have hBL3 : B ∈ L3 := (Finset.mem_sdiff.mp (hBeq.symm ▸ Finset.mem_singleton_self B)).1
    have hv0NotB : v₀ ∉ B := fun h =>
      (Finset.mem_sdiff.mp (hBeq.symm ▸ Finset.mem_singleton_self B)).2 (Finset.mem_filter.mpr ⟨hBL3, h⟩)
    -- Pick the 2 non-v₀ vertices of each T i, and the 3 vertices of B
    have hTpair : ∀ i : Fin 4, ∃ x y : Fin 12, x ≠ y ∧ (T i).erase v₀ = {x, y} := fun i =>
      Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem (hv0T i), h3L3 (T i) (hTL3 i)])
    choose tx ty htxy hTeq using hTpair
    obtain ⟨b0, b1, b2, hb01, hb02, hb12, hB3eq⟩ := Finset.card_eq_three.mp (h3L3 B hBL3)
    -- Define x : Fin 12 → Fin 12 and prove injectivity using unique block membership for v ≠ v₀
    let x : Fin 12 → Fin 12 := fun k =>
      match k with
      | ⟨0, _⟩ => v₀
      | ⟨1, _⟩ => tx 0 | ⟨2, _⟩ => ty 0
      | ⟨3, _⟩ => tx 1 | ⟨4, _⟩ => ty 1
      | ⟨5, _⟩ => tx 2 | ⟨6, _⟩ => ty 2
      | ⟨7, _⟩ => tx 3 | ⟨8, _⟩ => ty 3
      | ⟨9, _⟩ => b0   | ⟨10, _⟩ => b1 | ⟨11, _⟩ => b2
    have huniq_blk : ∀ v : Fin 12, v ≠ v₀ → ∀ a ∈ L3, ∀ b ∈ L3, v ∈ a → v ∈ b → a = b := by
      intro v hvv a ha b hb hva hvb
      have h1 := hother_deg1 v hvv
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
      have ha' : a ∈ ({c} : Finset _) := hc ▸ Finset.mem_filter.mpr ⟨ha, hva⟩
      have hb' : b ∈ ({c} : Finset _) := hc ▸ Finset.mem_filter.mpr ⟨hb, hvb⟩
      exact (Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm
    have htx_mem : ∀ i, tx i ∈ T i ∧ tx i ≠ v₀ := fun i => by
      have hm : tx i ∈ (T i).erase v₀ := by rw [hTeq i]; simp
      exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
    have hty_mem : ∀ i, ty i ∈ T i ∧ ty i ≠ v₀ := fun i => by
      have hm : ty i ∈ (T i).erase v₀ := by rw [hTeq i]; simp
      exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
    have hB_mem : ∀ u, u ∈ B → u ≠ v₀ := fun u hu h => hv0NotB (h ▸ hu)
    have hB_ne_T : ∀ i, B ≠ T i := fun i h => hv0NotB (h ▸ hv0T i)
    have h_diff_T : ∀ i j, i ≠ j → tx i ≠ tx j ∧ tx i ≠ ty j ∧ ty i ≠ ty j := by
      intro i j hij
      refine ⟨fun h => hij (hTinj (huniq_blk (tx i) (htx_mem i).2 (T i) (hTL3 i) (T j) (hTL3 j) (htx_mem i).1 (h ▸ (htx_mem j).1))),
        fun h => hij (hTinj (huniq_blk (tx i) (htx_mem i).2 (T i) (hTL3 i) (T j) (hTL3 j) (htx_mem i).1 (h ▸ (hty_mem j).1))),
        fun h => hij (hTinj (huniq_blk (ty i) (hty_mem i).2 (T i) (hTL3 i) (T j) (hTL3 j) (hty_mem i).1 (h ▸ (hty_mem j).1)))⟩
    have h_B_ne_t : ∀ u, u ∈ B → ∀ i, u ≠ tx i ∧ u ≠ ty i := fun u hu i =>
      ⟨fun h => hB_ne_T i (huniq_blk u (hB_mem u hu) B hBL3 (T i) (hTL3 i) hu (h ▸ (htx_mem i).1)),
       fun h => hB_ne_T i (huniq_blk u (hB_mem u hu) B hBL3 (T i) (hTL3 i) hu (h ▸ (hty_mem i).1))⟩
    have hb0B : b0 ∈ B := by rw [hB3eq]; simp
    have hb1B : b1 ∈ B := by rw [hB3eq]; simp
    have hb2B : b2 ∈ B := by rw [hB3eq]; simp
    let bkt : Fin 12 → Fin 5 := fun k =>
      match k with
      | ⟨1, _⟩ | ⟨2, _⟩ => 0
      | ⟨3, _⟩ | ⟨4, _⟩ => 1
      | ⟨5, _⟩ | ⟨6, _⟩ => 2
      | ⟨7, _⟩ | ⟨8, _⟩ => 3
      | _ => 4
    let blkOf : Fin 5 → Finset (Fin 12) := fun r =>
      match r with
      | ⟨0, _⟩ => T 0 | ⟨1, _⟩ => T 1 | ⟨2, _⟩ => T 2 | ⟨3, _⟩ => T 3 | ⟨4, _⟩ => B
    have hblk_inj : Function.Injective blkOf := by
      intro r s hrs
      fin_cases r <;> fin_cases s <;> simp only [blkOf] at hrs <;>
        first
          | rfl
          | exact (hB_ne_T _ hrs).elim
          | exact (hB_ne_T _ hrs.symm).elim
          | exact (by have h := congrArg Fin.val (hTinj hrs); simp at h)
    have hx_ne0 : ∀ k : Fin 12, k ≠ 0 → x k ≠ v₀ := by
      intro k hk; fin_cases k
      · exact (hk rfl).elim
      · exact (htx_mem 0).2
      · exact (hty_mem 0).2
      · exact (htx_mem 1).2
      · exact (hty_mem 1).2
      · exact (htx_mem 2).2
      · exact (hty_mem 2).2
      · exact (htx_mem 3).2
      · exact (hty_mem 3).2
      · exact hB_mem b0 hb0B
      · exact hB_mem b1 hb1B
      · exact hB_mem b2 hb2B
    have hx_mem_blk : ∀ k : Fin 12, k ≠ 0 → x k ∈ blkOf (bkt k) ∧ blkOf (bkt k) ∈ L3 := by
      intro k hk; fin_cases k
      · exact (hk rfl).elim
      · exact ⟨(htx_mem 0).1, hTL3 0⟩
      · exact ⟨(hty_mem 0).1, hTL3 0⟩
      · exact ⟨(htx_mem 1).1, hTL3 1⟩
      · exact ⟨(hty_mem 1).1, hTL3 1⟩
      · exact ⟨(htx_mem 2).1, hTL3 2⟩
      · exact ⟨(hty_mem 2).1, hTL3 2⟩
      · exact ⟨(htx_mem 3).1, hTL3 3⟩
      · exact ⟨(hty_mem 3).1, hTL3 3⟩
      · exact ⟨hb0B, hBL3⟩
      · exact ⟨hb1B, hBL3⟩
      · exact ⟨hb2B, hBL3⟩
    have hx_inj : Function.Injective x := by
      intro i j hij
      by_cases hi0 : i = 0
      · subst hi0; by_contra hj0; exact hx_ne0 j (Ne.symm hj0) hij.symm
      by_cases hj0 : j = 0
      · subst hj0; exact (hx_ne0 i hi0 hij).elim
      have hbi := hx_mem_blk i hi0
      have hbj := hx_mem_blk j hj0
      have hbkt : bkt i = bkt j := hblk_inj
        (huniq_blk (x i) (hx_ne0 i hi0) _ hbi.2 _ hbj.2 hbi.1 (hij ▸ hbj.1))
      by_contra hne
      have hbkt_val : ∀ k : Fin 12, k ≠ 0 → (bkt k).1 = if k.1 ≤ 8 then (k.1 - 1) / 2 else 4 := by
        intro k hk; fin_cases k
        · exact (hk rfl).elim
        all_goals rfl
      have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
      have hi11 : i.1 ≤ 11 := by have := i.2; omega
      have hj11 : j.1 ≤ 11 := by have := j.2; omega
      have hne_v : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      have hbv := congrArg Fin.val hbkt
      rw [hbkt_val i hi0, hbkt_val j hj0] at hbv
      by_cases hi8 : i.1 ≤ 8 <;> by_cases hj8 : j.1 ≤ 8
      · simp only [hi8, hj8, ↓reduceIte] at hbv
        interval_cases hi : i.1
        · have hj : j.1 = 2 := by omega
          rw [show i = 1 from Fin.ext hi, show j = 2 from Fin.ext hj] at hij; exact htxy 0 hij
        · have hj : j.1 = 1 := by omega
          rw [show i = 2 from Fin.ext hi, show j = 1 from Fin.ext hj] at hij; exact htxy 0 hij.symm
        · have hj : j.1 = 4 := by omega
          rw [show i = 3 from Fin.ext hi, show j = 4 from Fin.ext hj] at hij; exact htxy 1 hij
        · have hj : j.1 = 3 := by omega
          rw [show i = 4 from Fin.ext hi, show j = 3 from Fin.ext hj] at hij; exact htxy 1 hij.symm
        · have hj : j.1 = 6 := by omega
          rw [show i = 5 from Fin.ext hi, show j = 6 from Fin.ext hj] at hij; exact htxy 2 hij
        · have hj : j.1 = 5 := by omega
          rw [show i = 6 from Fin.ext hi, show j = 5 from Fin.ext hj] at hij; exact htxy 2 hij.symm
        · have hj : j.1 = 8 := by omega
          rw [show i = 7 from Fin.ext hi, show j = 8 from Fin.ext hj] at hij; exact htxy 3 hij
        · have hj : j.1 = 7 := by omega
          rw [show i = 8 from Fin.ext hi, show j = 7 from Fin.ext hj] at hij; exact htxy 3 hij.symm
      · simp only [hi8, hj8, ↓reduceIte] at hbv; omega
      · simp only [hi8, hj8, ↓reduceIte] at hbv; omega
      · simp only [hi8, hj8, ↓reduceIte] at hbv
        interval_cases hi : i.1
        · have hj : j.1 = 10 ∨ j.1 = 11 := by omega
          rcases hj with hj | hj
          · rw [show i = 9 from Fin.ext hi, show j = 10 from Fin.ext hj] at hij; exact hb01 hij
          · rw [show i = 9 from Fin.ext hi, show j = 11 from Fin.ext hj] at hij; exact hb02 hij
        · have hj : j.1 = 9 ∨ j.1 = 11 := by omega
          rcases hj with hj | hj
          · rw [show i = 10 from Fin.ext hi, show j = 9 from Fin.ext hj] at hij; exact hb01 hij.symm
          · rw [show i = 10 from Fin.ext hi, show j = 11 from Fin.ext hj] at hij; exact hb12 hij
        · have hj : j.1 = 9 ∨ j.1 = 10 := by omega
          rcases hj with hj | hj
          · rw [show i = 11 from Fin.ext hi, show j = 9 from Fin.ext hj] at hij; exact hb02 hij.symm
          · rw [show i = 11 from Fin.ext hi, show j = 10 from Fin.ext hj] at hij; exact hb12 hij.symm
    let e_x : Fin 12 ≃ Fin 12 := Equiv.ofBijective x (Finite.injective_iff_bijective.mp hx_inj)
    let σ : Fin 12 ≃ Fin 12 := e_x.symm
    have hσx : ∀ k : Fin 12, σ (x k) = k := fun k => e_x.symm_apply_apply k
    have hTeq3 : ∀ i : Fin 4, T i = {v₀, tx i, ty i} := fun i => by
      rw [← Finset.insert_erase (hv0T i), hTeq i]
    have hL3_img : L3.image (fun b => b.image σ) = star4Triples := by
      have hL3_list : L3 = {T 0, T 1, T 2, T 3, B} := by
        ext b
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hb
          by_cases hS : b ∈ Star
          · obtain ⟨i, hi⟩ := eS.surjective ⟨b, hS⟩
            have hbi : T i = b := Subtype.mk.inj hi
            fin_cases i
            · left; exact hbi.symm
            · right; left; exact hbi.symm
            · right; right; left; exact hbi.symm
            · right; right; right; left; exact hbi.symm
          · right; right; right; right
            exact Finset.mem_singleton.mp (hBeq ▸ Finset.mem_sdiff.mpr ⟨hb, hS⟩)
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact hTL3 0
          · exact hTL3 1
          · exact hTL3 2
          · exact hTL3 3
          · exact hBL3
      rw [hL3_list]
      simp only [Finset.image_insert, Finset.image_singleton, hTeq3, hB3eq]
      change {{σ (x 0), σ (x 1), σ (x 2)}, {σ (x 0), σ (x 3), σ (x 4)},
        {σ (x 0), σ (x 5), σ (x 6)}, {σ (x 0), σ (x 7), σ (x 8)},
        {σ (x 9), σ (x 10), σ (x 11)}} = star4Triples
      simp only [hσx]; rfl
    obtain ⟨hs', hl', hc', hle3', hL3'⟩ := lin_space_image_equiv L σ hsize hlin hcov hle3
    exact colorable_of_equiv L σ (close_star4_canonical _ hs' hl' hc' hle3' (hL3'.trans hL3_img))

private lemma close_star5_canonical (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3 : L.filter (fun b => 3 ≤ b.card) = star5Triples) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hU_sub : Finset.univ.biUnion star5Match ⊆ L.filter (fun e => e.card = 2) := by
    intro e he
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (star5_hN_card2 c e hec)
    exact pair_mem_L2_of_no_triple L hsize hcov huv fun b hb ⟨hu, hv⟩ =>
      star5_hN_no_tri c {u, v} hec b (hL3 ▸ hb) fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
  have hdeg_le11 : ∀ v : Fin 12,
      5 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion star5Match).card ≤ 11 := by
    intro v
    have hrel := deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
    rw [hL3] at hrel
    have hsub_v : (Finset.univ.biUnion star5Match).filter (fun e => v ∈ e) ⊆
        L.filter (fun e => e.card = 2 ∧ v ∈ e) := fun e he => by
      have he' := Finset.mem_filter.mp he
      have heL2 := Finset.mem_filter.mp (hU_sub he'.1)
      exact Finset.mem_filter.mpr ⟨heL2.1, heL2.2, he'.2⟩
    have hsdiff_eq : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion star5Match =
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \
          (Finset.univ.biUnion star5Match).filter (fun e => v ∈ e) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, h3⟩, fun h => h4 h.1⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, h3⟩, fun h => h4 ⟨h, h3⟩⟩⟩
    rw [hsdiff_eq, Finset.card_sdiff_of_subset hsub_v]
    have hle_card := Finset.card_le_card hsub_v
    have hok : 5 ≤ 2 * (star5Triples.filter fun b => v ∈ b).card +
        ((Finset.univ.biUnion star5Match).filter fun e => v ∈ e).card := by
      convert star5_hdeg v
    omega
  refine color_of_match_absorb_fournier_12 L hsize 5 (by omega)
    (fun A => star5Color A.1) star5Match ?_ ?_ ?_ ?_ ?_
  · intro A B hne ⟨x, hx⟩
    have hx' := Finset.mem_inter.mp hx
    exact star5_hc3 A.1 (hL3 ▸ A.2) B.1 (hL3 ▸ B.2) (fun h => hne (Subtype.ext h)) ⟨x, hx'.1, hx'.2⟩
  · intro c e₁ he₁ e₂ he₂ hne
    exact Finset.disjoint_left.mpr (star5_hNm c e₁ he₁ e₂ he₂ hne)
  · intro A e he
    exact Finset.disjoint_left.mpr (star5_hNL3 A.1 (hL3 ▸ A.2) e he)
  · intro v; have := hdeg_le11 v; omega
  · intro B hB hBne
    exfalso
    obtain ⟨v, hvB⟩ := hBne
    have hv12 := (Finset.mem_filter.mp (hB hvB)).2
    have := hdeg_le11 v
    omega

/-- **Analytic Closure 3 (`|L₃| = 6, ¬ 4-colorable`)**: Every non-`4`-colorable full-support
all-triples linear space on `Fin 12` with `|L₃| = 6` is `star5 + 1`, hence `12`-colorable. -/
theorem close_m6_ge5_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hm6 : (L.filter fun b => 3 ≤ b.card).card = 6)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (hno4 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  have h3L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => card_eq_three_of_mem_L3 hle3 hb
  have hlinL3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  obtain ⟨F, hFL3, hF5, hFcliq⟩ := exists_clique_of_card_not_colorable L3 5 (by omega) hm6 hno4
  have h3F : ∀ b ∈ F, b.card = 3 := fun b hb => h3L3 b (hFL3 hb)
  have hlinF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlinL3 a (hFL3 ha) b (hFL3 hb)
  have hrem1 : (L3 \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFL3, hm6, hF5]
  obtain ⟨B, hBeq⟩ := Finset.card_eq_one.mp hrem1
  have hBL3 : B ∈ L3 := (Finset.mem_sdiff.mp (hBeq.symm ▸ Finset.mem_singleton_self B)).1
  have hBNotF : B ∉ F := (Finset.mem_sdiff.mp (hBeq.symm ▸ Finset.mem_singleton_self B)).2
  have hB3 : B.card = 3 := h3L3 B hBL3
  rcases clique_five_star_or_supp_le_seven F h3F hlinF hFcliq (by omega) with ⟨_, v₀, hv₀F⟩ | hsupp7
  · -- F is a 5-star centered at v₀ (covering 11 points), and B covers the 12th point w!
    have hv0NotB : v₀ ∉ B := by
      intro hv0B
      have hdeg := deg3_le_5_of_all_triples L hsize hlin hcov hle3 v₀
      change (L3.filter fun b => v₀ ∈ b).card ≤ 5 at hdeg
      have hsub : insert B F ⊆ L3.filter (fun b => v₀ ∈ b) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbF
        · exact Finset.mem_filter.mpr ⟨hBL3, hv0B⟩
        · exact Finset.mem_filter.mpr ⟨hFL3 hbF, hv₀F b hbF⟩
      have h6 : 6 ≤ (L3.filter fun b => v₀ ∈ b).card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hBNotF, hF5] at this; exact this
      omega
    have hF_disj_arms : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (a.erase v₀) (b.erase v₀) := by
      intro a ha b hb hab
      rw [Finset.disjoint_left]
      intro z hza hzb
      have hza' := Finset.mem_erase.mp hza
      have hzb' := Finset.mem_erase.mp hzb
      exact hab (pair_eq_block_of_lin hlinF hza'.1 ha hb hza'.2 (hv₀F a ha) hzb'.2 (hv₀F b hb))
    have hF_supp_card : (F.biUnion id).card = 11 := by
      have heq : F.biUnion id = insert v₀ (F.biUnion fun b => b.erase v₀) := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase, id_eq]
        constructor
        · rintro ⟨b, hb, hzb⟩
          by_cases h : z = v₀; exact Or.inl h; exact Or.inr ⟨b, hb, h, hzb⟩
        · rintro (rfl | ⟨b, hb, _, hzb⟩)
          · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
            exact ⟨b, hb, hv₀F b hb⟩
          · exact ⟨b, hb, hzb⟩
      have hv0NotU : v₀ ∉ F.biUnion (fun b => b.erase v₀) := by
        intro h; obtain ⟨b, _, hvb⟩ := Finset.mem_biUnion.mp h
        exact (Finset.mem_erase.mp hvb).1 rfl
      rw [heq, Finset.card_insert_of_notMem hv0NotU, Finset.card_biUnion (fun a ha b hb hab => hF_disj_arms a ha b hb hab)]
      have hsum : ∑ b ∈ F, (b.erase v₀).card = 10 := by
        calc ∑ b ∈ F, (b.erase v₀).card
            = ∑ _b ∈ F, 2 := Finset.sum_congr rfl fun b hb => by
                rw [Finset.card_erase_of_mem (hv₀F b hb), h3F b hb]
          _ = 10 := by rw [Finset.sum_const, smul_eq_mul, hF5]
      omega
    have hU_eq : L3.biUnion id = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hw12)
    have hcomp1 : (Finset.univ \ F.biUnion id).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hF_supp_card]
    obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hcomp1
    have hwNotF : w ∉ F.biUnion id :=
      (Finset.mem_sdiff.mp (hweq.symm ▸ Finset.mem_singleton_self w)).2
    have hwB : w ∈ B := by
      have hwL3 : w ∈ L3.biUnion id := by rw [hU_eq]; exact Finset.mem_univ w
      obtain ⟨b, hbL3, hwb⟩ := Finset.mem_biUnion.mp hwL3
      by_cases hbF : b ∈ F
      · exact (hwNotF (Finset.mem_biUnion.mpr ⟨b, hbF, hwb⟩)).elim
      · have hbB : b = B := Finset.mem_singleton.mp (hBeq ▸ Finset.mem_sdiff.mpr ⟨hbL3, hbF⟩)
        exact hbB ▸ hwb
    -- The other 2 vertices a0, b0 of B lie in F.biUnion id \ {v₀} and in TWO DISTINCT arms T0, T1 ∈ F!
    obtain ⟨a0, b0, hab0, hBeq2⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hwB, hB3])
    have ha0B : a0 ∈ B ∧ a0 ≠ w := by
      have hm : a0 ∈ B.erase w := by rw [hBeq2]; simp
      exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
    have hb0B : b0 ∈ B ∧ b0 ≠ w := by
      have hm : b0 ∈ B.erase w := by rw [hBeq2]; simp
      exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
    have ha0F : a0 ∈ F.biUnion id := by
      by_contra h
      have : a0 ∈ ({w} : Finset _) := hweq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
      exact ha0B.2 (Finset.mem_singleton.mp this)
    have hb0F : b0 ∈ F.biUnion id := by
      by_contra h
      have : b0 ∈ ({w} : Finset _) := hweq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
      exact hb0B.2 (Finset.mem_singleton.mp this)
    obtain ⟨T0, hT0F, ha0T0⟩ := Finset.mem_biUnion.mp ha0F
    obtain ⟨T1, hT1F, hb0T1⟩ := Finset.mem_biUnion.mp hb0F
    dsimp only [id] at ha0T0 hb0T1
    have hT01 : T0 ≠ T1 := by
      intro heq; subst heq
      exact hBNotF (pair_eq_block_of_lin hlinL3 hab0 hBL3 (hFL3 hT0F) ha0B.1 hb0B.1 ha0T0 hb0T1 ▸ hT0F)
    -- Remaining 3 arms of F \ {T0, T1}
    have hF3card : ((F.erase T0).erase T1).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hT01.symm, hT1F⟩),
        Finset.card_erase_of_mem hT0F, hF5]
    obtain ⟨T2, T3, T4, hT23, hT24, hT34, hF3eq⟩ := Finset.card_eq_three.mp hF3card
    have hT2F : T2 ∈ F ∧ T2 ≠ T0 ∧ T2 ≠ T1 := by
      have hm : T2 ∈ (F.erase T0).erase T1 := by rw [hF3eq]; simp
      have h1 := Finset.mem_erase.mp hm; have h2 := Finset.mem_erase.mp h1.2
      exact ⟨h2.2, h2.1, h1.1⟩
    have hT3F : T3 ∈ F ∧ T3 ≠ T0 ∧ T3 ≠ T1 := by
      have hm : T3 ∈ (F.erase T0).erase T1 := by rw [hF3eq]; simp
      have h1 := Finset.mem_erase.mp hm; have h2 := Finset.mem_erase.mp h1.2
      exact ⟨h2.2, h2.1, h1.1⟩
    have hT4F : T4 ∈ F ∧ T4 ≠ T0 ∧ T4 ≠ T1 := by
      have hm : T4 ∈ (F.erase T0).erase T1 := by rw [hF3eq]; simp
      have h1 := Finset.mem_erase.mp hm; have h2 := Finset.mem_erase.mp h1.2
      exact ⟨h2.2, h2.1, h1.1⟩
    have ha0v0 : a0 ≠ v₀ := fun h => hv0NotB (h ▸ ha0B.1)
    have hb0v0 : b0 ≠ v₀ := fun h => hv0NotB (h ▸ hb0B.1)
    have hwv0 : w ≠ v₀ := fun h => hwNotF (Finset.mem_biUnion.mpr ⟨T0, hT0F, h ▸ hv₀F T0 hT0F⟩)
    -- Extract remaining arm vertices: a1 from T0, b1 from T1, (c0,c1) from T2, (d0,d1) from T3, (e0,e1) from T4
    obtain ⟨a1, ha1eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha0v0, ha0T0⟩),
        Finset.card_erase_of_mem (hv₀F T0 hT0F), h3F T0 hT0F])
    obtain ⟨b1, hb1eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb0v0, hb0T1⟩),
        Finset.card_erase_of_mem (hv₀F T1 hT1F), h3F T1 hT1F])
    obtain ⟨c0, c1, hc01, hT2eq⟩ := Finset.card_eq_two.mp (by
      rw [Finset.card_erase_of_mem (hv₀F T2 hT2F.1), h3F T2 hT2F.1])
    obtain ⟨d0, d1, hd01, hT3eq⟩ := Finset.card_eq_two.mp (by
      rw [Finset.card_erase_of_mem (hv₀F T3 hT3F.1), h3F T3 hT3F.1])
    obtain ⟨e0, e1, he01, hT4eq⟩ := Finset.card_eq_two.mp (by
      rw [Finset.card_erase_of_mem (hv₀F T4 hT4F.1), h3F T4 hT4F.1])
    have hT0eq : T0.erase v₀ = {a0, a1} := by
      have ha0e : a0 ∈ T0.erase v₀ := Finset.mem_erase.mpr ⟨ha0v0, ha0T0⟩
      rw [← Finset.insert_erase ha0e, ha1eq]
    have hT1eq : T1.erase v₀ = {b0, b1} := by
      have hb0e : b0 ∈ T1.erase v₀ := Finset.mem_erase.mpr ⟨hb0v0, hb0T1⟩
      rw [← Finset.insert_erase hb0e, hb1eq]
    have ha01 : a0 ≠ a1 := fun h =>
      (Finset.mem_erase.mp (ha1eq.symm ▸ Finset.mem_singleton_self a1)).1 h.symm
    have hb01 : b0 ≠ b1 := fun h =>
      (Finset.mem_erase.mp (hb1eq.symm ▸ Finset.mem_singleton_self b1)).1 h.symm
    -- Collect membership in arms T0..T4 \ {v₀}
    have hm_a0 : a0 ∈ T0.erase v₀ := by rw [hT0eq]; simp
    have hm_a1 : a1 ∈ T0.erase v₀ := by rw [hT0eq]; simp
    have hm_b0 : b0 ∈ T1.erase v₀ := by rw [hT1eq]; simp
    have hm_b1 : b1 ∈ T1.erase v₀ := by rw [hT1eq]; simp
    have hm_c0 : c0 ∈ T2.erase v₀ := by rw [hT2eq]; simp
    have hm_c1 : c1 ∈ T2.erase v₀ := by rw [hT2eq]; simp
    have hm_d0 : d0 ∈ T3.erase v₀ := by rw [hT3eq]; simp
    have hm_d1 : d1 ∈ T3.erase v₀ := by rw [hT3eq]; simp
    have hm_e0 : e0 ∈ T4.erase v₀ := by rw [hT4eq]; simp
    have hm_e1 : e1 ∈ T4.erase v₀ := by rw [hT4eq]; simp
    have hne_v0 : ∀ {T' : Finset (Fin 12)} {u : Fin 12}, u ∈ T'.erase v₀ → u ≠ v₀ := fun h => (Finset.mem_erase.mp h).1
    have hne_w : ∀ {T' : Finset (Fin 12)} {u : Fin 12}, T' ∈ F → u ∈ T'.erase v₀ → u ≠ w := fun {T' _} hTF hu heq =>
      hwNotF (Finset.mem_biUnion.mpr ⟨T', hTF, heq ▸ (Finset.mem_erase.mp hu).2⟩)
    have hne_arm : ∀ {Ta Tb : Finset (Fin 12)} {u v : Fin 12}, Ta ∈ F → Tb ∈ F → Ta ≠ Tb →
        u ∈ Ta.erase v₀ → v ∈ Tb.erase v₀ → u ≠ v := fun {Ta Tb _ _} hTa hTb hne hu hv heq =>
      Finset.disjoint_left.mp (hF_disj_arms Ta hTa Tb hTb hne) hu (heq ▸ hv)
    let x : Fin 12 → Fin 12 := fun k =>
      match k with
      | ⟨0, _⟩ => v₀
      | ⟨1, _⟩ => a0 | ⟨2, _⟩ => a1
      | ⟨3, _⟩ => b0 | ⟨4, _⟩ => b1
      | ⟨5, _⟩ => c0 | ⟨6, _⟩ => c1
      | ⟨7, _⟩ => d0 | ⟨8, _⟩ => d1
      | ⟨9, _⟩ => e0 | ⟨10, _⟩ => e1
      | ⟨11, _⟩ => w
    let arm : Fin 5 → Finset (Fin 12) := fun r =>
      match r with
      | ⟨0, _⟩ => T0 | ⟨1, _⟩ => T1 | ⟨2, _⟩ => T2 | ⟨3, _⟩ => T3 | ⟨4, _⟩ => T4
    have harmF : ∀ r : Fin 5, arm r ∈ F := by
      intro r; fin_cases r
      · exact hT0F
      · exact hT1F
      · exact hT2F.1
      · exact hT3F.1
      · exact hT4F.1
    have harm_inj : Function.Injective arm := by
      intro r s hrs
      fin_cases r <;> fin_cases s <;> simp only [arm] at hrs <;>
        first
          | rfl
          | exact (hT01 hrs).elim | exact (hT01 hrs.symm).elim
          | exact (hT2F.2.1 hrs).elim | exact (hT2F.2.1 hrs.symm).elim
          | exact (hT2F.2.2 hrs).elim | exact (hT2F.2.2 hrs.symm).elim
          | exact (hT3F.2.1 hrs).elim | exact (hT3F.2.1 hrs.symm).elim
          | exact (hT3F.2.2 hrs).elim | exact (hT3F.2.2 hrs.symm).elim
          | exact (hT4F.2.1 hrs).elim | exact (hT4F.2.1 hrs.symm).elim
          | exact (hT4F.2.2 hrs).elim | exact (hT4F.2.2 hrs.symm).elim
          | exact (hT23 hrs).elim | exact (hT23 hrs.symm).elim
          | exact (hT24 hrs).elim | exact (hT24 hrs.symm).elim
          | exact (hT34 hrs).elim | exact (hT34 hrs.symm).elim
    let bkt5 : Fin 12 → Fin 5 := fun k =>
      match k with
      | ⟨1, _⟩ | ⟨2, _⟩ => 0
      | ⟨3, _⟩ | ⟨4, _⟩ => 1
      | ⟨5, _⟩ | ⟨6, _⟩ => 2
      | ⟨7, _⟩ | ⟨8, _⟩ => 3
      | _ => 4
    have hx_arm : ∀ k : Fin 12, k ≠ 0 → k ≠ 11 → x k ∈ (arm (bkt5 k)).erase v₀ := by
      intro k hk0 hk11; fin_cases k
      · exact (hk0 rfl).elim
      · exact hm_a0
      · exact hm_a1
      · exact hm_b0
      · exact hm_b1
      · exact hm_c0
      · exact hm_c1
      · exact hm_d0
      · exact hm_d1
      · exact hm_e0
      · exact hm_e1
      · exact (hk11 rfl).elim
    have hx_ne0 : ∀ k : Fin 12, k ≠ 0 → x k ≠ v₀ := fun k hk0 => by
      by_cases hk11 : k = 11
      · subst hk11; exact hwv0
      · exact hne_v0 (hx_arm k hk0 hk11)
    have hx_new : ∀ k : Fin 12, k ≠ 11 → x k ≠ w := fun k hk11 => by
      by_cases hk0 : k = 0
      · subst hk0; exact hwv0.symm
      · exact hne_w (harmF (bkt5 k)) (hx_arm k hk0 hk11)
    have hx_inj : Function.Injective x := by
      intro i j hij
      by_cases hi0 : i = 0
      · subst hi0; by_contra hj0; exact hx_ne0 j (Ne.symm hj0) hij.symm
      by_cases hj0 : j = 0
      · subst hj0; exact (hx_ne0 i hi0 hij).elim
      by_cases hi11 : i = 11
      · subst hi11; by_contra hj11; exact hx_new j (Ne.symm hj11) hij.symm
      by_cases hj11 : j = 11
      · subst hj11; exact (hx_new i hi11 hij).elim
      have hbkt : bkt5 i = bkt5 j := by
        by_contra hne
        exact hne_arm (harmF (bkt5 i)) (harmF (bkt5 j)) (fun h => hne (harm_inj h))
          (hx_arm i hi0 hi11) (hx_arm j hj0 hj11) hij
      by_contra hne
      have hbkt5_val : ∀ k : Fin 12, k ≠ 0 → k ≠ 11 → (bkt5 k).1 = (k.1 - 1) / 2 := by
        intro k hk0 hk11; fin_cases k
        · exact (hk0 rfl).elim
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact (hk11 rfl).elim
      have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
      have hi10 : i.1 ≤ 10 := by have := i.2; have h11 : i.1 ≠ 11 := fun h => hi11 (Fin.ext h); omega
      have hj10 : j.1 ≤ 10 := by have := j.2; have h11 : j.1 ≠ 11 := fun h => hj11 (Fin.ext h); omega
      have hne_v : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      have hbv := congrArg Fin.val hbkt
      rw [hbkt5_val i hi0 hi11, hbkt5_val j hj0 hj11] at hbv
      interval_cases hi : i.1
      · have hj : j.1 = 2 := by omega
        rw [show i = 1 from Fin.ext hi, show j = 2 from Fin.ext hj] at hij; exact ha01 hij
      · have hj : j.1 = 1 := by omega
        rw [show i = 2 from Fin.ext hi, show j = 1 from Fin.ext hj] at hij; exact ha01 hij.symm
      · have hj : j.1 = 4 := by omega
        rw [show i = 3 from Fin.ext hi, show j = 4 from Fin.ext hj] at hij; exact hb01 hij
      · have hj : j.1 = 3 := by omega
        rw [show i = 4 from Fin.ext hi, show j = 3 from Fin.ext hj] at hij; exact hb01 hij.symm
      · have hj : j.1 = 6 := by omega
        rw [show i = 5 from Fin.ext hi, show j = 6 from Fin.ext hj] at hij; exact hc01 hij
      · have hj : j.1 = 5 := by omega
        rw [show i = 6 from Fin.ext hi, show j = 5 from Fin.ext hj] at hij; exact hc01 hij.symm
      · have hj : j.1 = 8 := by omega
        rw [show i = 7 from Fin.ext hi, show j = 8 from Fin.ext hj] at hij; exact hd01 hij
      · have hj : j.1 = 7 := by omega
        rw [show i = 8 from Fin.ext hi, show j = 7 from Fin.ext hj] at hij; exact hd01 hij.symm
      · have hj : j.1 = 10 := by omega
        rw [show i = 9 from Fin.ext hi, show j = 10 from Fin.ext hj] at hij; exact he01 hij
      · have hj : j.1 = 9 := by omega
        rw [show i = 10 from Fin.ext hi, show j = 9 from Fin.ext hj] at hij; exact he01 hij.symm
    let e_x : Fin 12 ≃ Fin 12 := Equiv.ofBijective x (Finite.injective_iff_bijective.mp hx_inj)
    let σ : Fin 12 ≃ Fin 12 := e_x.symm
    have hσx : ∀ k : Fin 12, σ (x k) = k := fun k => e_x.symm_apply_apply k
    have hL3_list : L3 = {T0, T1, T2, T3, T4, B} := by
      ext b; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hb
        by_cases hbF : b ∈ F
        · by_cases h0 : b = T0
          · exact Or.inl h0
          · by_cases h1 : b = T1
            · exact Or.inr (Or.inl h1)
            · have hm : b ∈ (F.erase T0).erase T1 :=
                Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hbF⟩⟩
              rw [hF3eq] at hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Finset.mem_singleton.mp (hBeq ▸ Finset.mem_sdiff.mpr ⟨hb, hbF⟩))))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hFL3 hT0F
        · exact hFL3 hT1F
        · exact hFL3 hT2F.1
        · exact hFL3 hT3F.1
        · exact hFL3 hT4F.1
        · exact hBL3
    have hT0_3 : T0 = {v₀, a0, a1} := by rw [← Finset.insert_erase (hv₀F T0 hT0F), hT0eq]
    have hT1_3 : T1 = {v₀, b0, b1} := by rw [← Finset.insert_erase (hv₀F T1 hT1F), hT1eq]
    have hT2_3 : T2 = {v₀, c0, c1} := by rw [← Finset.insert_erase (hv₀F T2 hT2F.1), hT2eq]
    have hT3_3 : T3 = {v₀, d0, d1} := by rw [← Finset.insert_erase (hv₀F T3 hT3F.1), hT3eq]
    have hT4_3 : T4 = {v₀, e0, e1} := by rw [← Finset.insert_erase (hv₀F T4 hT4F.1), hT4eq]
    have hB_3 : B = {w, a0, b0} := by rw [← Finset.insert_erase hwB, hBeq2]
    have hL3_img : L3.image (fun b => b.image σ) = star5Triples := by
      rw [hL3_list]
      simp only [Finset.image_insert, Finset.image_singleton, hT0_3, hT1_3, hT2_3, hT3_3, hT4_3, hB_3]
      change {{σ (x 0), σ (x 1), σ (x 2)}, {σ (x 0), σ (x 3), σ (x 4)},
        {σ (x 0), σ (x 5), σ (x 6)}, {σ (x 0), σ (x 7), σ (x 8)},
        {σ (x 0), σ (x 9), σ (x 10)}, {σ (x 11), σ (x 1), σ (x 3)}} = star5Triples
      simp only [hσx]
      have hB_img : ({11, 1, 3} : Finset (Fin 12)) = {1, 3, 11} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
          fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      rw [hB_img]; rfl
    obtain ⟨hs', hl', hc', hle3', hL3'⟩ := lin_space_image_equiv L σ hsize hlin hcov hle3
    exact colorable_of_equiv L σ (close_star5_canonical _ hs' hl' hc' hle3' (hL3'.trans hL3_img))
  · -- Support ≤ 7 contradicts full support (7 + 3 = 10 < 12)
    exfalso
    have hunion : L3.biUnion id ⊆ F.biUnion id ∪ B := by
      intro x hx
      obtain ⟨b, hbL3, hxb⟩ := Finset.mem_biUnion.mp hx
      by_cases hbF : b ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hbF, hxb⟩)
      · have hbB : b = B := Finset.mem_singleton.mp (hBeq ▸ Finset.mem_sdiff.mpr ⟨hbL3, hbF⟩)
        exact Finset.mem_union_right _ (hbB ▸ hxb)
    have hle10 : (L3.biUnion id).card ≤ 10 := by
      calc (L3.biUnion id).card ≤ (F.biUnion id ∪ B).card := Finset.card_le_card hunion
        _ ≤ (F.biUnion id).card + B.card := Finset.card_union_le _ _
        _ ≤ 7 + 3 := by omega
    omega

/- ### Section 5: Degeneracy Closures for `d_min ≥ 2, |L₃| ≤ 9` and `d_min ≥ 3, |L₃| ≤ 13` -/

/-- **Analytic Closure 5 (`d_min ≥ 2, |L₃| ≤ 9`)**: Every all-triples linear space on `Fin 12`
with `∀ v, deg_{L₂}(v) ≤ 7` and `|L₃| ≤ 9` is `5`-colorable on `L₃` (via `4`-degeneracy), hence
`12`-colorable by Deficit-1 (`d = 2`). -/
theorem close_dmin2_le9_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hdeg7 : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7)
    (hm9 : (L.filter fun b => 3 ≤ b.card).card ≤ 9) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  have h3L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => card_eq_three_of_mem_L3 hle3 hb
  have hlinL3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hd2 : ∀ v : Fin 12, 2 ≤ (L3.filter fun b => v ∈ b).card := fun v => by
    have hrel := deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
    change _ + 2 * (L3.filter fun b => v ∈ b).card = 11 at hrel
    have := hdeg7 v; omega
  have hsum := sum_deg_eq_three_mul L3 h3L3
  have hm8 : 8 ≤ L3.card := by
    have h24 : 24 ≤ ∑ v : Fin 12, (L3.filter fun b => v ∈ b).card := by
      calc 24 = ∑ _v : Fin 12, 2 := by simp
        _ ≤ ∑ v : Fin 12, (L3.filter fun b => v ∈ b).card := Finset.sum_le_sum fun v _ => hd2 v
    omega
  have hdegen : ∀ H ⊆ L3, H.Nonempty →
      ∃ b ∈ H, ((H.erase b).filter fun a => (b ∩ a).Nonempty).card < 5 := by
    intro H hHL3 hHne
    by_contra hall; push Not at hall
    have hH6 : 6 ≤ H.card := by
      obtain ⟨b, hbH⟩ := hHne
      have h1 := hall b hbH
      have h2 : ((H.erase b).filter fun a => (b ∩ a).Nonempty).card ≤ (H.erase b).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_erase_of_mem hbH] at h2; omega
    -- Excess sum ∑ (d_3(v) - 2) = 3 * |L3| - 24 ≤ 3
    have hex_sum : ∑ v : Fin 12, ((L3.filter fun b => v ∈ b).card - 2) ≤ 3 := by
      have hadd : ∑ v : Fin 12, ((L3.filter fun b => v ∈ b).card - 2) + 24 =
          ∑ v : Fin 12, (L3.filter fun b => v ∈ b).card := by
        have h24 : (24 : ℕ) = ∑ _v : Fin 12, 2 := by simp
        rw [h24, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by have := hd2 v; omega
      omega
    -- Every b ∈ H has ∑_{v ∈ b} (d_3(v) - 2) ≥ 2
    have hb_ex2 : ∀ b ∈ H, 2 ≤ ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 2) := by
      intro b hbH
      have h1 := hall b hbH
      have hle_L3 : ((H.erase b).filter fun a => (b ∩ a).Nonempty).card ≤
          ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card :=
        Finset.card_le_card fun a ha => by
          have ha' := Finset.mem_filter.mp ha; have hae := Finset.mem_erase.mp ha'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hae.1, hHL3 hae.2⟩, ha'.2⟩
      have hdeg := block_inter_deg_eq hlinL3 (hHL3 hbH)
      have hadd : ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 2) + 3 =
          ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 1) := by
        have h3b : (3 : ℕ) = ∑ _v ∈ b, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, h3L3 b (hHL3 hbH)]
        rw [h3b, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by have := hd2 v; omega
      omega
    by_cases hex4 : ∃ v₀ : Fin 12, 4 ≤ (L3.filter fun b => v₀ ∈ b).card
    · obtain ⟨v₀, hv₀4⟩ := hex4
      have hHsub : H ⊆ L3.filter fun b => v₀ ∈ b := by
        intro b hbH
        refine Finset.mem_filter.mpr ⟨hHL3 hbH, ?_⟩
        by_contra hv0b
        have hsub : b ⊆ Finset.univ.erase v₀ := fun v hv =>
          Finset.mem_erase.mpr ⟨fun h => hv0b (h ▸ hv), Finset.mem_univ v⟩
        have hle1 : ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 2) ≤ 1 := by
          have h1 := Finset.sum_le_sum_of_subset (f := fun v : Fin 12 => (L3.filter fun a => v ∈ a).card - 2) hsub
          have h2 : ((L3.filter fun a => v₀ ∈ a).card - 2) +
              ∑ v ∈ Finset.univ.erase v₀, ((L3.filter fun a => v ∈ a).card - 2) ≤ 3 := by
            rw [Finset.add_sum_erase Finset.univ (fun v : Fin 12 => (L3.filter fun a => v ∈ a).card - 2)
              (Finset.mem_univ v₀)]; exact hex_sum
          omega
        have := hb_ex2 b hbH; omega
      have hle5 := (Finset.card_le_card hHsub).trans (deg3_le_5_of_all_triples L hsize hlin hcov hle3 v₀)
      omega
    · push Not at hex4
      let S := Finset.univ.filter fun v : Fin 12 => (L3.filter fun b => v ∈ b).card = 3
      have hS_le3 : S.card ≤ 3 := by
        have hle : S.card ≤ ∑ v : Fin 12, ((L3.filter fun b => v ∈ b).card - 2) := by
          calc S.card = ∑ _v ∈ S, 1 := by simp
            _ = ∑ v ∈ S, ((L3.filter fun b => v ∈ b).card - 2) :=
                Finset.sum_congr rfl fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
            _ ≤ ∑ v : Fin 12, ((L3.filter fun b => v ∈ b).card - 2) :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      have hH_inter2 : ∀ b ∈ H, 2 ≤ (b ∩ S).card := by
        intro b hbH
        have heq : ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 2) = (b ∩ S).card := by
          calc ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 2)
              = ∑ v ∈ b, if v ∈ S then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                have h2 := hd2 v; have h3 := hex4 v
                by_cases hvS : v ∈ S
                · rw [if_pos hvS]; have := (Finset.mem_filter.mp hvS).2; omega
                · rw [if_neg hvS]
                  have hne3 : (L3.filter fun a => v ∈ a).card ≠ 3 :=
                    fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  omega
            _ = (b.filter fun v => v ∈ S).card := by rw [Finset.sum_boole, Nat.cast_id]
            _ = (b ∩ S).card := by congr 1
        have := hb_ex2 b hbH; omega
      have hpair := sum_choose_two_inter_le
        (fun a ha b hb => hlinL3 a (hHL3 ha) b (hHL3 hb)) S
      have hH_le : H.card ≤ ∑ b ∈ H, (b ∩ S).card.choose 2 := by
        calc H.card = ∑ _b ∈ H, 1 := by simp
          _ ≤ ∑ b ∈ H, (b ∩ S).card.choose 2 := Finset.sum_le_sum fun b hb => by
              have h2 := hH_inter2 b hb
              have : 1 = (2 : ℕ).choose 2 := rfl
              rw [this]; exact Nat.choose_le_choose 2 h2
      have hSchoose : S.card.choose 2 ≤ 3 := by
        have : (3 : ℕ).choose 2 = 3 := rfl
        rw [← this]; exact Nat.choose_le_choose 2 hS_le3
      omega
  obtain ⟨c3, hc3⟩ := exists_coloring_of_degen L3 5 hdegen
  exact color_of_deficit_one_12 L hsize hlin hcov hle3 2 5 (by omega) (by omega) hd2 c3 hc3

/-- **Analytic Closure 6 (`d_min ≥ 3, |L₃| ≤ 13`)**: Every all-triples linear space on `Fin 12`
with `∀ v, deg_{L₂}(v) ≤ 5` and `|L₃| ≤ 13` is `7`-colorable on `L₃` (via `6`-degeneracy), hence
`12`-colorable by Deficit-1 (`d = 3`). -/
theorem close_dmin3_le13_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hdeg5 : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 5)
    (hm13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  set L3 := L.filter fun b => 3 ≤ b.card
  have h3L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => card_eq_three_of_mem_L3 hle3 hb
  have hlinL3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hd3 : ∀ v : Fin 12, 3 ≤ (L3.filter fun b => v ∈ b).card := fun v => by
    have hrel := deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
    change _ + 2 * (L3.filter fun b => v ∈ b).card = 11 at hrel
    have := hdeg5 v; omega
  have hd5 : ∀ v : Fin 12, (L3.filter fun b => v ∈ b).card ≤ 5 :=
    deg3_le_5_of_all_triples L hsize hlin hcov hle3
  have hsum := sum_deg_eq_three_mul L3 h3L3
  have hm12 : 12 ≤ L3.card := by
    have h36 : 36 ≤ ∑ v : Fin 12, (L3.filter fun b => v ∈ b).card := by
      calc 36 = ∑ _v : Fin 12, 3 := by simp
        _ ≤ ∑ v : Fin 12, (L3.filter fun b => v ∈ b).card := Finset.sum_le_sum fun v _ => hd3 v
    omega
  have hdegen : ∀ H ⊆ L3, H.Nonempty →
      ∃ b ∈ H, ((H.erase b).filter fun a => (b ∩ a).Nonempty).card < 7 := by
    intro H hHL3 hHne
    by_cases hm12_eq : L3.card = 12
    · -- Every vertex has deg₃ = 3, so every block has intersection degree ≤ 6!
      obtain ⟨b, hbH⟩ := hHne
      refine ⟨b, hbH, ?_⟩
      have hall3 : ∀ v : Fin 12, (L3.filter fun a => v ∈ a).card = 3 := by
        intro v; by_contra hne
        have hge4 : 4 ≤ (L3.filter fun a => v ∈ a).card := by have := hd3 v; omega
        have h1 : (L3.filter fun a => v ∈ a).card +
            ∑ u ∈ Finset.univ.erase v, (L3.filter fun a => u ∈ a).card = 36 := by
          rw [Finset.add_sum_erase Finset.univ (fun u : Fin 12 => (L3.filter fun a => u ∈ a).card)
            (Finset.mem_univ v)]; omega
        have h2 : 33 ≤ ∑ u ∈ Finset.univ.erase v, (L3.filter fun a => u ∈ a).card := by
          calc 33 = ∑ _u ∈ Finset.univ.erase v, 3 := by simp
            _ ≤ ∑ u ∈ Finset.univ.erase v, (L3.filter fun a => u ∈ a).card :=
                Finset.sum_le_sum fun u _ => hd3 u
        omega
      have hle_L3 : ((H.erase b).filter fun a => (b ∩ a).Nonempty).card ≤
          ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card :=
        Finset.card_le_card fun a ha => by
          have ha' := Finset.mem_filter.mp ha; have hae := Finset.mem_erase.mp ha'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hae.1, hHL3 hae.2⟩, ha'.2⟩
      have hdeg := block_inter_deg_eq hlinL3 (hHL3 hbH)
      have hsum6 : ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 1) = 6 := by
        calc ∑ v ∈ b, ((L3.filter fun a => v ∈ a).card - 1)
            = ∑ _v ∈ b, 2 := Finset.sum_congr rfl fun v _ => by rw [hall3 v]
          _ = 6 := by rw [Finset.sum_const, smul_eq_mul, h3L3 b (hHL3 hbH)]
      omega
    · -- L3.card = 13: ∑ (deg₃(v) - 3) = 3
      have hm13_eq : L3.card = 13 := by omega
      by_contra hall; push Not at hall
      have hH8 : 8 ≤ H.card := by
        obtain ⟨b, hbH⟩ := hHne
        have h1 := hall b hbH
        have h2 : ((H.erase b).filter fun a => (b ∩ a).Nonempty).card ≤ (H.erase b).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_erase_of_mem hbH] at h2; omega
      have hlinH : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1 :=
        fun a ha b hb => hlinL3 a (hHL3 ha) b (hHL3 hb)
      have hdegH_le : ∀ v : Fin 12, (H.filter fun a => v ∈ a).card ≤ (L3.filter fun a => v ∈ a).card :=
        fun v => Finset.card_le_card (Finset.filter_subset_filter _ hHL3)
      have hb_sum10 : ∀ b ∈ H, 10 ≤ ∑ v ∈ b, (H.filter fun a => v ∈ a).card := by
        intro b hbH
        have h1 := hall b hbH
        have hdeg := block_inter_deg_eq hlinH hbH
        have hpos : ∀ v ∈ b, 1 ≤ (H.filter fun a => v ∈ a).card := fun v hv =>
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbH, hv⟩⟩
        have hadd : ∑ v ∈ b, ((H.filter fun a => v ∈ a).card - 1) + 3 =
            ∑ v ∈ b, (H.filter fun a => v ∈ a).card := by
          have h3b : (3 : ℕ) = ∑ _v ∈ b, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, h3L3 b (hHL3 hbH)]
          rw [h3b, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v hv => by have := hpos v hv; omega
        omega
      have hex_sum : ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card - 3) = 3 := by
        have hadd : ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card - 3) + 36 =
            ∑ v : Fin 12, (L3.filter fun a => v ∈ a).card := by
          have h36 : (36 : ℕ) = ∑ _v : Fin 12, 3 := by simp
          rw [h36, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by have := hd3 v; omega
        omega
      let S := Finset.univ.filter fun v : Fin 12 => 4 ≤ (L3.filter fun a => v ∈ a).card
      let T := Finset.univ \ S
      let T0 := T.filter fun v : Fin 12 => (H.filter fun a => v ∈ a).card = 3
      let T1 := T.filter fun v : Fin 12 => (H.filter fun a => v ∈ a).card ≤ 2
      have hT_deg3 : ∀ v ∈ T, (L3.filter fun a => v ∈ a).card = 3 := fun v hv => by
        have h1 := hd3 v
        have h2 : ¬ 4 ≤ (L3.filter fun a => v ∈ a).card := fun h =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hT0_full : ∀ v ∈ T0, ∀ b ∈ L3, v ∈ b → b ∈ H := by
        intro v hv b hbL3 hvb
        have hvT := (Finset.mem_filter.mp hv).1
        have hH3 := (Finset.mem_filter.mp hv).2
        have hL3_3 := hT_deg3 v hvT
        have heq : H.filter (fun a => v ∈ a) = L3.filter (fun a => v ∈ a) :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hHL3) (by omega)
        exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨hbL3, hvb⟩)).1
      have hR_no_T0 : ∀ b ∈ L3 \ H, Disjoint b T0 := by
        intro b hb
        rw [Finset.disjoint_left]
        intro v hvb hvT0
        exact (Finset.mem_sdiff.mp hb).2 (hT0_full v hvT0 b (Finset.mem_sdiff.mp hb).1 hvb)
      by_cases hex5 : ∃ v₀ : Fin 12, (L3.filter fun a => v₀ ∈ a).card = 5
      · -- Profile A: one deg-5 vertex v₀, one deg-4 vertex v₁, ten deg-3 vertices T!
        obtain ⟨v₀, hv₀5⟩ := hex5
        have hrem1 : ∑ v ∈ Finset.univ.erase v₀, ((L3.filter fun a => v ∈ a).card - 3) = 1 := by
          have := Finset.add_sum_erase Finset.univ (fun v : Fin 12 => (L3.filter fun a => v ∈ a).card - 3)
            (Finset.mem_univ v₀)
          omega
        obtain ⟨v₁, hv₁ne, hv₁4⟩ : ∃ v₁ : Fin 12, v₁ ≠ v₀ ∧ (L3.filter fun a => v₁ ∈ a).card = 4 := by
          by_contra hall0; push Not at hall0
          have h0 : ∑ v ∈ Finset.univ.erase v₀, ((L3.filter fun a => v ∈ a).card - 3) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            have hvne := (Finset.mem_erase.mp hv).1
            have hle1 : (L3.filter fun a => v ∈ a).card - 3 ≤ 1 := by
              have := Finset.single_le_sum (f := fun u : Fin 12 => (L3.filter fun a => u ∈ a).card - 3)
                (fun _ _ => Nat.zero_le _) hv
              omega
            have hne4 := hall0 v hvne
            have := hd3 v; omega
          omega
        have hS_eq : S = {v₀, v₁} := by
          ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro h4
            by_contra hne
            push Not at hne
            have hv_in : v ∈ (Finset.univ.erase v₀).erase v₁ :=
              Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, Finset.mem_univ _⟩⟩
            have hsum_ge2 : 2 ≤ ∑ u ∈ Finset.univ.erase v₀, ((L3.filter fun a => u ∈ a).card - 3) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv₁ne, Finset.mem_univ v₁⟩)]
              have := Finset.single_le_sum (f := fun u : Fin 12 => (L3.filter fun a => u ∈ a).card - 3)
                (fun _ _ => Nat.zero_le _) hv_in
              omega
            omega
          · rintro (rfl | rfl) <;> omega
        have hT_card : T.card = 10 := by
          simp only [T, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hS_eq, Finset.card_pair hv₁ne.symm]
        -- Every b ∈ H must hit {v₀, v₁}
        let H0 := H.filter fun b => v₀ ∈ b
        let H1 := H.filter fun b => v₀ ∉ b
        have hH0_le5 : H0.card ≤ 5 := by
          have := hdegH_le v₀; dsimp only [H0]; omega
        have hH_split : H0.card + H1.card = H.card := by
          have hdisj : Disjoint H0 H1 := by
            rw [Finset.disjoint_left]; intro b h0 h1
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
          have hun : H0 ∪ H1 = H := by
            ext b; simp only [H0, H1, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun hb => if h : v₀ ∈ b then Or.inl ⟨hb, h⟩ else Or.inr ⟨hb, h⟩⟩
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have hH1_ge3 : 3 ≤ H1.card := by omega
        -- Every b ∈ H1 contains v₁ and TWO vertices of T0, AND deg_H(v₁) = 4!
        have hH1_prop : ∀ b ∈ H1, v₁ ∈ b ∧ (b.erase v₁ ⊆ T0) ∧ (H.filter fun a => v₁ ∈ a).card = 4 := by
          intro b hb1
          have hbH := (Finset.mem_filter.mp hb1).1
          have hv0b := (Finset.mem_filter.mp hb1).2
          have hb10 := hb_sum10 b hbH
          have hv1b : v₁ ∈ b := by
            by_contra hv1b
            have hle9 : ∑ v ∈ b, (H.filter fun a => v ∈ a).card ≤ 9 := by
              calc ∑ v ∈ b, (H.filter fun a => v ∈ a).card
                  ≤ ∑ _v ∈ b, 3 := Finset.sum_le_sum fun v hv => by
                    have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                      rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
                      rintro (rfl | rfl); exact hv0b hv; exact hv1b hv⟩
                    exact (hdegH_le v).trans_eq (hT_deg3 v hvT)
                _ = 9 := by rw [Finset.sum_const, smul_eq_mul, h3L3 b (hHL3 hbH)]
            omega
          have hsum_er : (H.filter fun a => v₁ ∈ a).card +
              ∑ v ∈ b.erase v₁, (H.filter fun a => v ∈ a).card =
              ∑ v ∈ b, (H.filter fun a => v ∈ a).card :=
            Finset.add_sum_erase b (fun v => (H.filter fun a => v ∈ a).card) hv1b
          have hdegv1_le : (H.filter fun a => v₁ ∈ a).card ≤ 4 := by
            have := hdegH_le v₁; omega
          have h_er_le3 : ∀ v ∈ b.erase v₁, v ∈ T ∧ (H.filter fun a => v ∈ a).card ≤ 3 := by
            intro v hv
            have hv' := Finset.mem_erase.mp hv
            have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl); exact hv0b hv'.2; exact hv'.1 rfl⟩
            exact ⟨hvT, (hdegH_le v).trans_eq (hT_deg3 v hvT)⟩
          have her_card : (b.erase v₁).card = 2 := by
            rw [Finset.card_erase_of_mem hv1b, h3L3 b (hHL3 hbH)]
          have hsum_er_le6 : ∑ v ∈ b.erase v₁, (H.filter fun a => v ∈ a).card ≤ 6 := by
            calc ∑ v ∈ b.erase v₁, (H.filter fun a => v ∈ a).card
                ≤ ∑ _v ∈ b.erase v₁, 3 := Finset.sum_le_sum fun v hv => (h_er_le3 v hv).2
              _ = 6 := by rw [Finset.sum_const, smul_eq_mul, her_card]
          have hdv1_eq4 : (H.filter fun a => v₁ ∈ a).card = 4 := by omega
          have hsubT0 : b.erase v₁ ⊆ T0 := by
            intro v hv
            refine Finset.mem_filter.mpr ⟨(h_er_le3 v hv).1, ?_⟩
            by_contra hne3
            have hle2 : (H.filter fun a => v ∈ a).card ≤ 2 := by have := (h_er_le3 v hv).2; omega
            have hlt6 : ∑ u ∈ b.erase v₁, (H.filter fun a => u ∈ a).card ≤ 5 := by
              rw [← Finset.add_sum_erase _ _ hv]
              have h1 : ((b.erase v₁).erase v).card = 1 := by
                rw [Finset.card_erase_of_mem hv, her_card]
              have h2 : ∑ u ∈ (b.erase v₁).erase v, (H.filter fun a => u ∈ a).card ≤ 3 := by
                calc _ ≤ ∑ _u ∈ (b.erase v₁).erase v, 3 :=
                      Finset.sum_le_sum fun u hu => (h_er_le3 u (Finset.mem_of_mem_erase hu)).2
                  _ = 3 := by rw [Finset.sum_const, smul_eq_mul, h1]
              omega
            omega
          exact ⟨hv1b, hsubT0, hdv1_eq4⟩
        have hH1_le4 : H1.card ≤ 4 := by
          have hsub : H1 ⊆ L3.filter fun b => v₁ ∈ b := fun b hb =>
            Finset.mem_filter.mpr ⟨hHL3 (Finset.mem_filter.mp hb).1, (hH1_prop b hb).1⟩
          exact (Finset.card_le_card hsub).trans_eq hv₁4
        -- Triples in H1 are pairwise disjoint outside v₁, giving 2 * |H1| ≤ |T0|
        have h2H1_le_T0 : 2 * H1.card ≤ T0.card := by
          have hdisj : Set.PairwiseDisjoint (H1 : Set (Finset (Fin 12))) (fun b => b.erase v₁) := by
            intro a ha b hb hab
            rw [Function.onFun, Finset.disjoint_left]
            intro z hza hzb
            have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb
            exact hab (pair_eq_block_of_lin hlinH (Finset.mem_erase.mp hza).1
              (Finset.mem_filter.mp ha').1 (Finset.mem_filter.mp hb').1
              (Finset.mem_erase.mp hza).2 (hH1_prop a ha').1
              (Finset.mem_erase.mp hzb).2 (hH1_prop b hb').1)
          have hsub : H1.biUnion (fun b => b.erase v₁) ⊆ T0 := by
            intro z hz; obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hz
            exact (hH1_prop b hb).2.1 hzb
          have hle := Finset.card_le_card hsub
          rw [Finset.card_biUnion hdisj] at hle
          have hsum2 : ∑ b ∈ H1, (b.erase v₁).card = 2 * H1.card := by
            calc ∑ b ∈ H1, (b.erase v₁).card
                = ∑ _b ∈ H1, 2 := Finset.sum_congr rfl fun b hb => by
                    rw [Finset.card_erase_of_mem (hH1_prop b hb).1,
                      h3L3 b (hHL3 (Finset.mem_filter.mp hb).1)]
              _ = 2 * H1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        -- Also v₁ has ALL 4 of its triples in H!
        obtain ⟨b_wit, hb_wit⟩ := Finset.card_pos.mp (by omega : 0 < H1.card)
        have hv1_full : ∀ b ∈ L3 \ H, v₁ ∉ b := by
          intro b hb hv1b
          have heq : H.filter (fun a => v₁ ∈ a) = L3.filter (fun a => v₁ ∈ a) :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hHL3)
              (by rw [(hH1_prop b_wit hb_wit).2.2, hv₁4])
          exact (Finset.mem_sdiff.mp hb).2
            (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hv1b⟩)).1
        have hT01_sum : T0.card + T1.card = 10 := by
          have hpart : T0 ∪ T1 = T := by
            ext v; simp only [T0, T1, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hvT; have hle := (hdegH_le v).trans_eq (hT_deg3 v hvT)
              by_cases h3 : (H.filter fun a => v ∈ a).card = 3
              · exact Or.inl ⟨hvT, h3⟩
              · exact Or.inr ⟨hvT, by omega⟩
          have hdisj : Disjoint T0 T1 := by
            rw [Finset.disjoint_left]; intro v h0 h1
            have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
          rw [← Finset.card_union_of_disjoint hdisj, hpart, hT_card]
        have hR_ge4 : 4 ≤ (L3 \ H).card := by
          rw [Finset.card_sdiff_of_subset hHL3, hm13_eq]; omega
        by_cases hH1_4 : H1.card = 4
        · -- |T0| ≥ 8 => |T1| ≤ 2 => L3 \ H lies in {v₀} ∪ T1 (size ≤ 3) => ≤ 1 triple, contradicts ≥ 4!
          have hT1_le2 : T1.card ≤ 2 := by omega
          have hR_sub : ∀ b ∈ L3 \ H, b ⊆ insert v₀ T1 := by
            intro b hb v hvb
            by_cases hv0 : v = v₀
            · exact hv0 ▸ Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩)
              · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | rfl)
                · exact hv0 rfl
                · exact hv1_full b hb hvb
              · by_contra hgt2
                have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                  rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
                  rintro (rfl | rfl); exact hv0 rfl; exact hv1_full b hb hvb⟩
                have hle3v := (hdegH_le v).trans_eq (hT_deg3 v hvT)
                have hvT0 : v ∈ T0 := Finset.mem_filter.mpr ⟨hvT, by omega⟩
                exact Finset.disjoint_left.mp (hR_no_T0 b hb) hvb hvT0
          have hpair := sum_choose_two_inter_le
            (H := L3 \ H) (fun a ha b hb => hlinL3 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1)
            (insert v₀ T1)
          have hlhs : 3 * (L3 \ H).card = ∑ b ∈ L3 \ H, (b ∩ insert v₀ T1).card.choose 2 := by
            calc 3 * (L3 \ H).card = ∑ _b ∈ L3 \ H, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ = ∑ b ∈ L3 \ H, (b ∩ insert v₀ T1).card.choose 2 := Finset.sum_congr rfl fun b hb => by
                  rw [Finset.inter_eq_left.mpr (hR_sub b hb), h3L3 b (Finset.mem_sdiff.mp hb).1]; rfl
          have hrhs : (insert v₀ T1).card.choose 2 ≤ 3 := by
            have hle3c : (insert v₀ T1).card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
            have : (3 : ℕ).choose 2 = 3 := rfl
            rw [← this]; exact Nat.choose_le_choose 2 hle3c
          omega
        · -- |H1| = 3 => |H0| = 5 => v₀ ALSO has all 5 triples in H => L3 \ H lies in T1 (|T1| ≤ 4) => C(4,2) = 6 < 12!
          have hH1_3 : H1.card = 3 := by omega
          have hH0_5 : H0.card = 5 := by omega
          have hv0_full : ∀ b ∈ L3 \ H, v₀ ∉ b := by
            intro b hb hv0b
            have heq : H0 = L3.filter (fun a => v₀ ∈ a) :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hHL3) (by rw [hH0_5, hv₀5])
            exact (Finset.mem_sdiff.mp hb).2
              (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hv0b⟩)).1
          have hT1_le4 : T1.card ≤ 4 := by omega
          have hR_sub : ∀ b ∈ L3 \ H, b ⊆ T1 := by
            intro b hb v hvb
            have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl); exact hv0_full b hb hvb; exact hv1_full b hb hvb⟩
            refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
            by_contra hgt2
            have hle3v := (hdegH_le v).trans_eq (hT_deg3 v hvT)
            exact Finset.disjoint_left.mp (hR_no_T0 b hb) hvb (Finset.mem_filter.mpr ⟨hvT, by omega⟩)
          have hpair := sum_choose_two_inter_le
            (H := L3 \ H) (fun a ha b hb => hlinL3 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1) T1
          have hlhs : 3 * (L3 \ H).card = ∑ b ∈ L3 \ H, (b ∩ T1).card.choose 2 := by
            calc 3 * (L3 \ H).card = ∑ _b ∈ L3 \ H, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ = ∑ b ∈ L3 \ H, (b ∩ T1).card.choose 2 := Finset.sum_congr rfl fun b hb => by
                  rw [Finset.inter_eq_left.mpr (hR_sub b hb), h3L3 b (Finset.mem_sdiff.mp hb).1]; rfl
          have hrhs : T1.card.choose 2 ≤ 6 := by
            have : (4 : ℕ).choose 2 = 6 := rfl
            rw [← this]; exact Nat.choose_le_choose 2 hT1_le4
          omega
      · -- Profile B: |S| = 3 (all deg 4), |T| = 9 (all deg 3) -> 8-equation pair-count contradiction!
        push Not at hex5
        have hS_deg4 : ∀ v ∈ S, (L3.filter fun a => v ∈ a).card = 4 := fun v hv => by
          have h4 := (Finset.mem_filter.mp hv).2
          have h5 := hd5 v; have hne5 := hex5 v; omega
        have hS_card : S.card = 3 := by
          have heq : ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card - 3) = S.card := by
            calc ∑ v : Fin 12, ((L3.filter fun a => v ∈ a).card - 3)
                = ∑ v : Fin 12, if v ∈ S then 1 else 0 := by
                  refine Finset.sum_congr rfl fun v _ => ?_
                  by_cases hvS : v ∈ S
                  · rw [if_pos hvS, hS_deg4 v hvS]
                  · rw [if_neg hvS]
                    have hT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩
                    rw [hT_deg3 v hT]
              _ = S.card := by rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v; simp
          omega
        have hT_card : T.card = 9 := by
          simp only [T, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hS_card]
        have hT01_sum : T0.card + T1.card = 9 := by
          have hpart : T0 ∪ T1 = T := by
            ext v; simp only [T0, T1, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hvT; have hle := (hdegH_le v).trans_eq (hT_deg3 v hvT)
              by_cases h3 : (H.filter fun a => v ∈ a).card = 3
              · exact Or.inl ⟨hvT, h3⟩
              · exact Or.inr ⟨hvT, by omega⟩
          have hdisj : Disjoint T0 T1 := by
            rw [Finset.disjoint_left]; intro v h0 h1
            have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
          rw [← Finset.card_union_of_disjoint hdisj, hpart, hT_card]
        -- Partition H by |(b ∩ S)| ∈ {1, 2, 3} and (for 2) whether the third vertex is in T0 or T1
        have hH_hitS : ∀ b ∈ H, 1 ≤ (b ∩ S).card := by
          intro b hbH
          by_contra h0
          have hdisjS : Disjoint b S := Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.card_eq_zero.mp (by omega))
          have hle9 : ∑ v ∈ b, (H.filter fun a => v ∈ a).card ≤ 9 := by
            calc ∑ v ∈ b, (H.filter fun a => v ∈ a).card
                ≤ ∑ _v ∈ b, 3 := Finset.sum_le_sum fun v hv =>
                  (hdegH_le v).trans_eq (hT_deg3 v (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisjS hv⟩))
              _ = 9 := by rw [Finset.sum_const, smul_eq_mul, h3L3 b (hHL3 hbH)]
          have := hb_sum10 b hbH; omega
        have hH_s1_T0 : ∀ b ∈ H, (b ∩ S).card = 1 → (b ∩ T0).card = 2 := by
          intro b hbH hs1
          have hbT_sub : b \ S ⊆ T0 := by
            intro v hv
            have hv' := Finset.mem_sdiff.mp hv
            have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv'.2⟩
            refine Finset.mem_filter.mpr ⟨hvT, ?_⟩
            by_contra hne3
            have hle2 : (H.filter fun a => v ∈ a).card ≤ 2 := by
              have := (hdegH_le v).trans_eq (hT_deg3 v hvT); omega
            -- Sum over b is ≤ 4 + 3 + 2 = 9 < 10
            have hsum_split : ∑ u ∈ b, (H.filter fun a => u ∈ a).card =
                ∑ u ∈ b ∩ S, (H.filter fun a => u ∈ a).card +
                ∑ u ∈ b \ S, (H.filter fun a => u ∈ a).card := by
              have hdisj_is : Disjoint (b ∩ S) (b \ S) :=
                Finset.disjoint_left.mpr fun x hx1 hx2 =>
                  (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
              have hun_is : (b ∩ S) ∪ (b \ S) = b := by
                ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                by_cases hx : x ∈ S <;> simp [hx]
              rw [← Finset.sum_union hdisj_is, hun_is]
            have hS_le4 : ∑ u ∈ b ∩ S, (H.filter fun a => u ∈ a).card ≤ 4 := by
              calc _ ≤ ∑ _u ∈ b ∩ S, 4 := Finset.sum_le_sum fun u hu =>
                    (hdegH_le u).trans_eq (hS_deg4 u (Finset.mem_inter.mp hu).2)
                _ = 4 := by rw [Finset.sum_const, smul_eq_mul, hs1]
            have hT_card2 : (b \ S).card = 2 := by
              have := Finset.card_sdiff_add_card_inter b S; rw [h3L3 b (hHL3 hbH), hs1] at this; omega
            have hT_le5 : ∑ u ∈ b \ S, (H.filter fun a => u ∈ a).card ≤ 5 := by
              rw [← Finset.add_sum_erase _ _ hv]
              have h1 : ((b \ S).erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hT_card2]
              have h2 : ∑ u ∈ (b \ S).erase v, (H.filter fun a => u ∈ a).card ≤ 3 := by
                calc _ ≤ ∑ _u ∈ (b \ S).erase v, 3 := Finset.sum_le_sum fun u hu => by
                      have hu' := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)
                      exact (hdegH_le u).trans_eq (hT_deg3 u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu'.2⟩))
                  _ = 3 := by rw [Finset.sum_const, smul_eq_mul, h1]
              omega
            have := hb_sum10 b hbH; omega
          have heq : b ∩ T0 = b \ S := by
            ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨hvb, hvT0⟩ => ⟨hvb, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvT0).1).2⟩,
              fun hv => ⟨hv.1, hbT_sub (Finset.mem_sdiff.mpr hv)⟩⟩
          rw [heq]
          have := Finset.card_sdiff_add_card_inter b S; rw [h3L3 b (hHL3 hbH), hs1] at this; omega
        -- Define the 8 nonnegative counts: q, p0, p1, pS in H; a3, a2, a1, a0 in R = L3 \ H
        let R := L3 \ H
        let Hq := H.filter fun b => (b ∩ S).card = 1
        let Hp0 := H.filter fun b => (b ∩ S).card = 2 ∧ (b ∩ T0).card = 1
        let Hp1 := H.filter fun b => (b ∩ S).card = 2 ∧ (b ∩ T1).card = 1
        let HpS := H.filter fun b => (b ∩ S).card = 3
        let Ra3 := R.filter fun b => (b ∩ S).card = 0
        let Ra2 := R.filter fun b => (b ∩ S).card = 1
        let Ra1 := R.filter fun b => (b ∩ S).card = 2
        let Ra0 := R.filter fun b => (b ∩ S).card = 3
        have hb_part_T : ∀ b ∈ L3, (b ∩ S).card + (b ∩ T0).card + (b ∩ T1).card = 3 := by
          intro b hb
          have hST : Disjoint S T := Finset.disjoint_sdiff
          have hT01 : Disjoint T0 T1 := by
            rw [Finset.disjoint_left]; intro v h0 h1
            have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
          have hST0 : Disjoint (b ∩ S) (b ∩ T0) :=
            hST.mono Finset.inter_subset_right
              (Finset.inter_subset_right.trans (Finset.filter_subset _ _))
          have hST1 : Disjoint (b ∩ S ∪ b ∩ T0) (b ∩ T1) := by
            rw [Finset.disjoint_union_left]
            exact ⟨hST.mono Finset.inter_subset_right
                (Finset.inter_subset_right.trans (Finset.filter_subset _ _)),
              hT01.mono Finset.inter_subset_right Finset.inter_subset_right⟩
          have hun : (b ∩ S ∪ b ∩ T0) ∪ b ∩ T1 = b := by
            ext v; simp only [Finset.mem_union, Finset.mem_inter, T0, T1, T, Finset.mem_filter,
              Finset.mem_sdiff, Finset.mem_univ, true_and]
            constructor
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
            · intro hvb
              by_cases hvS : v ∈ S
              · exact Or.inl (Or.inl ⟨hvb, hvS⟩)
              · have hle := (hdegH_le v).trans_eq (hT_deg3 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩))
                by_cases h3 : (H.filter fun a => v ∈ a).card = 3
                · exact Or.inl (Or.inr ⟨hvb, hvS, h3⟩)
                · exact Or.inr ⟨hvb, hvS, by omega⟩
          rw [← Finset.card_union_of_disjoint hST0, ← Finset.card_union_of_disjoint hST1, hun, h3L3 b hb]
        have hR_T0_zero : ∀ b ∈ R, (b ∩ T0).card = 0 := fun b hb =>
          Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (hR_no_T0 b hb))
        -- General incidence helper: ∑_{b ∈ F} |(b ∩ U)| = ∑_{v ∈ U} (F.filter (v ∈ ·)).card
        have hinc_eq : ∀ (F : Finset (Finset (Fin 12))) (U : Finset (Fin 12)),
            ∑ b ∈ F, (b ∩ U).card = ∑ v ∈ U, (F.filter fun b => v ∈ b).card := by
          intro F U
          calc ∑ b ∈ F, (b ∩ U).card
              = ∑ b ∈ F, ∑ v ∈ U, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun b _ => by
                  rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
            _ = ∑ v ∈ U, ∑ b ∈ F, if v ∈ b then 1 else 0 := Finset.sum_comm
            _ = ∑ v ∈ U, (F.filter fun b => v ∈ b).card := Finset.sum_congr rfl fun v _ => by
                  rw [Finset.sum_boole, Nat.cast_id]
        -- Equation 1 (pairs inside S): p0 + p1 + 3*pS + a1 + 3*a0 ≤ 3
        have heq1 : Hp0.card + Hp1.card + 3 * HpS.card + Ra1.card + 3 * Ra0.card ≤ 3 := by
          have hpairS := sum_choose_two_inter_le hlinL3 S
          have hSc : S.card.choose 2 = 3 := by rw [hS_card]; rfl
          have hsplit : ∑ b ∈ L3, (b ∩ S).card.choose 2 =
              ∑ b ∈ H, (b ∩ S).card.choose 2 + ∑ b ∈ R, (b ∩ S).card.choose 2 := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHL3]
          have hH_sum : ∑ b ∈ H, (b ∩ S).card.choose 2 = Hp0.card + Hp1.card + 3 * HpS.card := by
            have h1 : ∑ b ∈ H, (b ∩ S).card.choose 2 =
                ∑ b ∈ H, ((if b ∈ Hp0 then 1 else 0) + (if b ∈ Hp1 then 1 else 0) + (if b ∈ HpS then 3 else 0)) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hp := hb_part_T b (hHL3 hb)
              have hs1 := hH_hitS b hb
              simp only [Hp0, Hp1, HpS, Finset.mem_filter, hb, true_and]
              have hsc : (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
              rcases hsc with h | h | h <;> rw [h]
              · simp
              · have h01 : ((b ∩ T0).card = 1 ∧ (b ∩ T1).card = 0) ∨ ((b ∩ T0).card = 0 ∧ (b ∩ T1).card = 1) := by omega
                rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
              · simp
            rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hsub0 : Hp0 ⊆ H := Finset.filter_subset _ _
            have hsub1 : Hp1 ⊆ H := Finset.filter_subset _ _
            have hsubS : HpS ⊆ H := Finset.filter_subset _ _
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub0, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub1, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsubS, Finset.sum_const, smul_eq_mul, mul_comm]
          have hR_sum : ∑ b ∈ R, (b ∩ S).card.choose 2 = Ra1.card + 3 * Ra0.card := by
            have h1 : ∑ b ∈ R, (b ∩ S).card.choose 2 =
                ∑ b ∈ R, ((if b ∈ Ra1 then 1 else 0) + (if b ∈ Ra0 then 3 else 0)) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hp := hb_part_T b (Finset.mem_sdiff.mp hb).1
              simp only [Ra1, Ra0, Finset.mem_filter, hb, true_and]
              have hsc : (b ∩ S).card = 0 ∨ (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
              rcases hsc with h | h | h | h <;> rw [h] <;> simp
            rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        -- Equation 2 (pairs inside T1): 3*a3 + a2 ≤ T1.card.choose 2
        have heq2 : 3 * Ra3.card + Ra2.card ≤ T1.card.choose 2 := by
          have hpairT1 := sum_choose_two_inter_le
            (H := R) (fun a ha b hb => hlinL3 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1) T1
          have hR_sum : ∑ b ∈ R, (b ∩ T1).card.choose 2 = 3 * Ra3.card + Ra2.card := by
            have h1 : ∑ b ∈ R, (b ∩ T1).card.choose 2 =
                ∑ b ∈ R, ((if b ∈ Ra3 then 3 else 0) + (if b ∈ Ra2 then 1 else 0)) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hp := hb_part_T b (Finset.mem_sdiff.mp hb).1
              have hz := hR_T0_zero b hb
              simp only [Ra3, Ra2, Finset.mem_filter, hb, true_and]
              have hsc : (b ∩ S).card = 0 ∨ (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
              rcases hsc with h | h | h | h
              · have ht1 : (b ∩ T1).card = 3 := by omega
                rw [h, ht1]; simp
              · have ht1 : (b ∩ T1).card = 2 := by omega
                rw [h, ht1]; simp
              · have ht1 : (b ∩ T1).card = 1 := by omega
                rw [h, ht1]; simp
              · have ht1 : (b ∩ T1).card = 0 := by omega
                rw [h, ht1]; simp
            rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, smul_eq_mul, mul_comm,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, smul_eq_mul, mul_one]
          omega
        -- Equation 3 (incidences on T0): 2*q + p0 = 3*T0.card
        have heq3 : 2 * Hq.card + Hp0.card = 3 * T0.card := by
          have hi := hinc_eq H T0
          have hrhs : ∑ v ∈ T0, (H.filter fun b => v ∈ b).card = 3 * T0.card := by
            calc ∑ v ∈ T0, (H.filter fun b => v ∈ b).card
                = ∑ _v ∈ T0, 3 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
              _ = 3 * T0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have hlhs : ∑ b ∈ H, (b ∩ T0).card = 2 * Hq.card + Hp0.card := by
            have h1 : ∑ b ∈ H, (b ∩ T0).card =
                ∑ b ∈ H, ((if b ∈ Hq then 2 else 0) + (if b ∈ Hp0 then 1 else 0)) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hp := hb_part_T b (hHL3 hb)
              have hs1 := hH_hitS b hb
              simp only [Hq, Hp0, Finset.mem_filter, hb, true_and]
              have hsc : (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
              rcases hsc with h | h | h
              · have ht0 := hH_s1_T0 b hb h; rw [h, ht0]; simp
              · by_cases ht0 : (b ∩ T0).card = 1
                · rw [h, ht0]; simp
                · have ht0' : (b ∩ T0).card = 0 := by omega
                  rw [h, ht0']; simp
              · have ht0' : (b ∩ T0).card = 0 := by omega
                rw [h, ht0']; simp
            rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, smul_eq_mul, mul_comm,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, smul_eq_mul, mul_one]
          omega
        -- Equation 4 (incidences on T1): 3*a3 + 2*a2 + a1 + p1 = 3*T1.card
        have heq4 : 3 * Ra3.card + 2 * Ra2.card + Ra1.card + Hp1.card = 3 * T1.card := by
          have hi := hinc_eq L3 T1
          have hrhs : ∑ v ∈ T1, (L3.filter fun b => v ∈ b).card = 3 * T1.card := by
            calc ∑ v ∈ T1, (L3.filter fun b => v ∈ b).card
                = ∑ _v ∈ T1, 3 := Finset.sum_congr rfl fun v hv => hT_deg3 v (Finset.mem_filter.mp hv).1
              _ = 3 * T1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have hsplit : ∑ b ∈ L3, (b ∩ T1).card = ∑ b ∈ H, (b ∩ T1).card + ∑ b ∈ R, (b ∩ T1).card := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHL3]
          have hH_t1 : ∑ b ∈ H, (b ∩ T1).card = Hp1.card := by
            have h1 : ∑ b ∈ H, (b ∩ T1).card = ∑ b ∈ H, if b ∈ Hp1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hp := hb_part_T b (hHL3 hb)
              have hs1 := hH_hitS b hb
              simp only [Hp1, Finset.mem_filter, hb, true_and]
              have hsc : (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
              rcases hsc with h | h | h
              · have ht0 := hH_s1_T0 b hb h
                have ht1 : (b ∩ T1).card = 0 := by omega
                rw [h, ht1]; simp
              · by_cases ht1 : (b ∩ T1).card = 1
                · rw [h, ht1]; simp
                · have ht1' : (b ∩ T1).card = 0 := by omega
                  rw [h, ht1']; simp
              · have ht1' : (b ∩ T1).card = 0 := by omega
                rw [h, ht1']; simp
            rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, smul_eq_mul, mul_one]
          have hR_t1 : ∑ b ∈ R, (b ∩ T1).card = 3 * Ra3.card + 2 * Ra2.card + Ra1.card := by
            have h1 : ∑ b ∈ R, (b ∩ T1).card =
                ∑ b ∈ R, ((if b ∈ Ra3 then 3 else 0) + (if b ∈ Ra2 then 2 else 0) + (if b ∈ Ra1 then 1 else 0)) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hp := hb_part_T b (Finset.mem_sdiff.mp hb).1
              have hz := hR_T0_zero b hb
              simp only [Ra3, Ra2, Ra1, Finset.mem_filter, hb, true_and]
              have hsc : (b ∩ S).card = 0 ∨ (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
              rcases hsc with h | h | h | h
              · have ht1 : (b ∩ T1).card = 3 := by omega
                rw [h, ht1]; simp
              · have ht1 : (b ∩ T1).card = 2 := by omega
                rw [h, ht1]; simp
              · have ht1 : (b ∩ T1).card = 1 := by omega
                rw [h, ht1]; simp
              · have ht1 : (b ∩ T1).card = 0 := by omega
                rw [h, ht1]; simp
            rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul]
            dsimp only [Ra3, Ra2, Ra1]; omega
          omega
        -- Equation 5 (incidences on S): q + 2*p0 + 2*p1 + 3*pS + a2 + 2*a1 + 3*a0 = 12
        have heq5 : Hq.card + 2 * Hp0.card + 2 * Hp1.card + 3 * HpS.card +
            Ra2.card + 2 * Ra1.card + 3 * Ra0.card = 12 := by
          have hi := hinc_eq L3 S
          have hrhs : ∑ v ∈ S, (L3.filter fun b => v ∈ b).card = 12 := by
            calc ∑ v ∈ S, (L3.filter fun b => v ∈ b).card
                = ∑ _v ∈ S, 4 := Finset.sum_congr rfl fun v hv => hS_deg4 v hv
              _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hS_card]
          have hsplit : ∑ b ∈ L3, (b ∩ S).card = ∑ b ∈ H, (b ∩ S).card + ∑ b ∈ R, (b ∩ S).card := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHL3]
          have hH_s : ∑ b ∈ H, (b ∩ S).card = Hq.card + 2 * Hp0.card + 2 * Hp1.card + 3 * HpS.card := by
            have h1 : ∑ b ∈ H, (b ∩ S).card =
                ∑ b ∈ H, ((if b ∈ Hq then 1 else 0) + (if b ∈ Hp0 then 2 else 0) +
                  (if b ∈ Hp1 then 2 else 0) + (if b ∈ HpS then 3 else 0)) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hp := hb_part_T b (hHL3 hb)
              have hs1 := hH_hitS b hb
              simp only [Hq, Hp0, Hp1, HpS, Finset.mem_filter, hb, true_and]
              have hsc : (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
              rcases hsc with h | h | h <;> rw [h]
              · simp
              · have h01 : ((b ∩ T0).card = 1 ∧ (b ∩ T1).card = 0) ∨ ((b ∩ T0).card = 0 ∧ (b ∩ T1).card = 1) := by omega
                rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
              · simp
            rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul]
            dsimp only [Hq, Hp0, Hp1, HpS]; omega
          have hR_s : ∑ b ∈ R, (b ∩ S).card = Ra2.card + 2 * Ra1.card + 3 * Ra0.card := by
            have h1 : ∑ b ∈ R, (b ∩ S).card =
                ∑ b ∈ R, ((if b ∈ Ra2 then 1 else 0) + (if b ∈ Ra1 then 2 else 0) + (if b ∈ Ra0 then 3 else 0)) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hp := hb_part_T b (Finset.mem_sdiff.mp hb).1
              simp only [Ra2, Ra1, Ra0, Finset.mem_filter, hb, true_and]
              have hsc : (b ∩ S).card = 0 ∨ (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
              rcases hsc with h | h | h | h <;> rw [h] <;> simp
            rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul]
            dsimp only [Ra2, Ra1, Ra0]; omega
          omega
        -- Equations 6 & 7: |H| = q + p0 + p1 + pS ≥ 8 and |R| = a3 + a2 + a1 + a0 = 13 - |H|
        have heq6 : H.card = Hq.card + Hp0.card + Hp1.card + HpS.card := by
          have h1 : ∑ _b ∈ H, (1 : ℕ) =
              ∑ b ∈ H, ((if b ∈ Hq then 1 else 0) + (if b ∈ Hp0 then 1 else 0) +
                (if b ∈ Hp1 then 1 else 0) + (if b ∈ HpS then 1 else 0)) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hp := hb_part_T b (hHL3 hb)
            have hs1 := hH_hitS b hb
            simp only [Hq, Hp0, Hp1, HpS, Finset.mem_filter, hb, true_and]
            have hsc : (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
            rcases hsc with h | h | h <;> rw [h]
            · simp
            · have h01 : ((b ∩ T0).card = 1 ∧ (b ∩ T1).card = 0) ∨ ((b ∩ T0).card = 0 ∧ (b ∩ T1).card = 1) := by omega
              rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
            · simp
          rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
          rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one]
        have heq7 : R.card = Ra3.card + Ra2.card + Ra1.card + Ra0.card := by
          have h1 : ∑ _b ∈ R, (1 : ℕ) =
              ∑ b ∈ R, ((if b ∈ Ra3 then 1 else 0) + (if b ∈ Ra2 then 1 else 0) +
                (if b ∈ Ra1 then 1 else 0) + (if b ∈ Ra0 then 1 else 0)) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hp := hb_part_T b (Finset.mem_sdiff.mp hb).1
            simp only [Ra3, Ra2, Ra1, Ra0, Finset.mem_filter, hb, true_and]
            have hsc : (b ∩ S).card = 0 ∨ (b ∩ S).card = 1 ∨ (b ∩ S).card = 2 ∨ (b ∩ S).card = 3 := by omega
            rcases hsc with h | h | h | h <;> rw [h] <;> simp
          rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
          rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one]
        have hHR13 : H.card + R.card = 13 := by
          rw [Finset.card_sdiff_of_subset hHL3]; have := Finset.card_le_card hHL3; omega
        -- Close all 10 cases of T1.card ∈ {0..9} cleanly by omega!
        have hT1_le9 : T1.card ≤ 9 := by omega
        rw [Nat.choose_two_right] at heq2
        interval_cases T1.card <;> omega
  obtain ⟨c3, hc3⟩ := exists_coloring_of_degen L3 7 hdegen
  exact color_of_deficit_one_12 L hsize hlin hcov hle3 3 7 (by omega) (by omega) hd3 c3 hc3

end E19H4R1Analytic

end

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-- H1: `n = 12` full-support all-triples `χ(L₃) = 4` core (`d_min = 1`, `∃ v, deg_{L₂}(v) = 9`,
`6 ≤ |L₃| ≤ 15`, `¬ 3-colorable`, `4-colorable`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    36 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 12` full-support all-triples `χ(L₃) = 5` core (`d_min = 1`, `∃ v, deg_{L₂}(v) = 9`,
`7 ≤ |L₃| ≤ 15`, `¬ 4-colorable`, `5-colorable`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    36 ≤ L.card →
    7 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 12` full-support all-triples `6 ≤ χ(L₃)` core with `d_min = 1` (`∃ v, deg_{L₂}(v) = 9`,
`8 ≤ |L₃| ≤ 15`, `¬ 5-colorable`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    36 ≤ L.card →
    8 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∃ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `n = 12` full-support all-triples `d_min ≥ 2`, `6 ≤ χ(L₃)` core (`∀ v, deg_{L₂}(v) ≤ 7`,
`10 ≤ |L₃| ≤ 15`, `¬ 5-colorable`, and if `d_min ≥ 3` then `14 ≤ |L₃|` and `¬ 7-colorable`). -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    36 ≤ L.card →
    10 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ((∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 5) →
      14 ≤ (L.filter fun b => 3 ≤ b.card).card ∧
      ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M.card ∧
      (∃ e ∈ M, e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hle3 h36 hm5 hm15 hw12 hMpack
  -- Closure 2: |L₃| = 5
  by_cases hm5_eq : (L.filter fun b => 3 ≤ b.card).card = 5
  · exact E19H4R1Analytic.close_m5_12 L hsize hlin hcov hle3 hm5_eq hw12
  have hm6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card := by omega
  -- Split by d_min ≥ 2 (∀ v, deg₂(v) ≤ 7) vs d_min = 1 (∃ v, deg₂(v) = 9)
  by_cases hdeg7 : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7
  · -- Closure 1 (d = 2): χ(L₃) ≤ 5
    by_cases h5col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
    · obtain ⟨c3, hc3⟩ := h5col
      have hd2 : ∀ v : Fin 12, 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := fun v => by
        have := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
        have := hdeg7 v; omega
      exact E19H4R1Analytic.color_of_deficit_one_12 L hsize hlin hcov hle3 2 5 (by omega) (by omega) hd2 c3 hc3
    -- Closure 5: d_min ≥ 2, |L₃| ≤ 9
    by_cases hm9 : (L.filter fun b => 3 ≤ b.card).card ≤ 9
    · exact E19H4R1Analytic.close_dmin2_le9_12 L hsize hlin hcov hle3 hdeg7 hm9
    have hm10 : 10 ≤ (L.filter fun b => 3 ≤ b.card).card := by omega
    -- Closure 6 + Closure 1 (d = 3): if d_min ≥ 3, close |L₃| ≤ 13 and χ(L₃) ≤ 7
    by_cases hdeg5 : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 5
    · by_cases hm13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13
      · exact E19H4R1Analytic.close_dmin3_le13_12 L hsize hlin hcov hle3 hdeg5 hm13
      by_cases h7col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
          ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
      · obtain ⟨c3, hc3⟩ := h7col
        have hd3 : ∀ v : Fin 12, 3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := fun v => by
          have := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
          have := hdeg5 v; omega
        exact E19H4R1Analytic.color_of_deficit_one_12 L hsize hlin hcov hle3 3 7 (by omega) (by omega) hd3 c3 hc3
      exact h4 L hsize hlin hcov hle3 h36 hm10 hm15 hw12 hdeg7 h5col (fun _ => ⟨by omega, h7col⟩) hMpack
    · exact h4 L hsize hlin hcov hle3 h36 hm10 hm15 hw12 hdeg7 h5col (fun h => (hdeg5 h).elim) hMpack
  · -- d_min = 1: some vertex has deg₂(v) = 9
    have hex9 : ∃ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9 := by
      push Not at hdeg7
      obtain ⟨v, hv⟩ := hdeg7
      have hrel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 v
      have hpos := E19H4R1Analytic.deg3_pos_of_full_support_12 L hw12 v
      exact ⟨v, by omega⟩
    -- Closure 1 (d = 1): χ(L₃) ≤ 3
    by_cases h3col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 3,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
    · obtain ⟨c3, hc3⟩ := h3col
      exact E19H4R1Analytic.color_of_deficit_one_12 L hsize hlin hcov hle3 1 3 (by omega) (by omega)
        (E19H4R1Analytic.deg3_pos_of_full_support_12 L hw12) c3 hc3
    -- Leaf H1: χ(L₃) = 4
    by_cases h4col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
    · exact h1 L hsize hlin hcov hle3 h36 hm6 hm15 hw12 hex9 h3col h4col hMpack
    -- Closure 3: |L₃| = 6, ¬ 4-colorable
    by_cases hm6_eq : (L.filter fun b => 3 ≤ b.card).card = 6
    · exact E19H4R1Analytic.close_m6_ge5_12 L hsize hlin hcov hle3 hm6_eq hw12 h4col
    have hm7 : 7 ≤ (L.filter fun b => 3 ≤ b.card).card := by omega
    -- Leaf H2: χ(L₃) = 5
    by_cases h5col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
    · exact h2 L hsize hlin hcov hle3 h36 hm7 hm15 hw12 hex9 h4col h5col hMpack
    -- Closure 4: |L₃| = 7, ¬ 5-colorable
    by_cases hm7_eq : (L.filter fun b => 3 ≤ b.card).card = 7
    · exact (h5col (E19H4R1Analytic.five_colorable_of_card_seven_12 L hlin hle3 hm7_eq hw12)).elim
    have hm8 : 8 ≤ (L.filter fun b => 3 ≤ b.card).card := by omega
    -- Leaf H3: 6 ≤ χ(L₃), d_min = 1
    exact h3 L hsize hlin hcov hle3 h36 hm8 hm15 hw12 hex9 h5col hMpack

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
