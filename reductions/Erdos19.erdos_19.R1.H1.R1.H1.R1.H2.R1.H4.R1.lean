import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.Hall.Finite

/-!
# Analytic Reduction `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1`

Analytically reduces the `n = 12`, `b_max ≤ 5`, `4 ≤ |L_{≥3}|` leaf
`OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1.H4` by proving unconditionally inside `main`:

1. **Spectral Tutte-Berge pair-coloring (`E19Wave5`) + maximal peeled 12-core (`E19H2Core`)**:
   - Closes all maximal 12-cores `M` with `M.card ≤ 18` (`r = 2`, `4 * |M| ≤ 6 * 12`);
   - Closes all maximal 12-cores `M` containing no 2-blocks (`r = 3`, `n = 12 ≤ 14` cutoff);
   - Supplies an unconditional `12`-coloring (and size-`≤ 2` pair-coloring) of `L_{≥3}` on `Fin 12`.
2. **Full Theorem A on the peeled core (`E19H4Analytic.extend_of_deg2_le_three_on_core`)**:
   - Via `E19Agent9Subcubic.list_color_subcubic_edges` and `E19Agent9.vizing_edge_coloring`,
     closes every space whose peeled 12-core `M` satisfies `Δ(G_2(M)) ≤ 3`.
3. **Peeled-Core Fournier (`E19H4Analytic.color_of_fournier_on_core`)**:
   - Via `E19Fournier.fournier_edge_coloring`, closes every space where `L_{≥3}` admits a proper
     `k`-coloring with `k + deg_{M_2}(v) ≤ 12` for all `v` and the vertices achieving equality
     induce a forest in `G_2(M)` (strictly strengthening peeled-core Vizing).
4. **Universal Pair-Coloring Cone Lift on `Fin 12` (`E19H4Analytic.color_of_cone_vertex_12`)**:
   - Via Hall's Marriage Theorem and `E19Wave5` on `Fin 11`, closes every space with a cone vertex
     `v₀ ∉ ⋃ L_{≥3}` whenever `L.card ≤ 27` or `∀ a ∈ L, v₀ ∉ a → 3 ≤ a.card`.
5. **Exact `n = 12` linear-space counting (`E19H4Analytic`)**:
   - Proves `2 * ∑ |b| + n_4 + 3 * n_5 = 3 * |L| + 66` (so `|L| ≤ 35 ↔ ∑ |b| ≤ 85`, the exact
     Kempe Rule 1 threshold eliminating `(7, 7)` 2-edges), `|L_{≥3}| ≤ 15` for `36 ≤ |L|`,
     `|L_{≥3}| ≤ 13` when `∃ b ∈ L, 4 ≤ |b|` and `36 ≤ |L|`, and `5 ≤ |L_{≥3}|` for full-support
     all-triples spaces.

Splits the surviving pruned core into four clean sub-hypotheses:
- `H1`: Low-block-count core (`19 ≤ L.card ≤ 35`, covering all `16 ≤ |L_{≥3}| ≤ 20`);
- `H2`: High-block-count small-support / cone-vertex core (`36 ≤ L.card`, `4 ≤ |L_{≥3}| ≤ 15`,
  `|⋃ L_{≥3}| ≤ 11`);
- `H3`: High-block-count full-support core with a 4- or 5-block (`36 ≤ L.card`,
  `4 ≤ |L_{≥3}| ≤ 13`, `|⋃ L_{≥3}| = 12`, `∃ b ∈ L, 4 ≤ b.card`);
- `H4`: High-block-count full-support all-triples core (`36 ≤ L.card`, `5 ≤ |L_{≥3}| ≤ 15`,
  `|⋃ L_{≥3}| = 12`, `∀ b ∈ L, b.card ≤ 3`).
-/

section

namespace E19Wave5

open Finset Matrix
open scoped Classical

/- ## Section 1: Degree Counting, Hit Bounds, and Matching-to-Coloring -/

lemma vertex_deg_le {n r : ℕ} (H : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin n) :
    (H.filter (fun A => v ∈ A)).card * (r - 1) ≤ n - 1 := by
  let S := H.filter (fun A => v ∈ A)
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hAB
    have hAH : A ∈ H := (Finset.mem_filter.mp hA).1
    have hBH : B ∈ H := (Finset.mem_filter.mp hB).1
    have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
    have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
    change Disjoint (A.erase v) (B.erase v)
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨huv, huA'⟩ := Finset.mem_erase.mp huA
    obtain ⟨_, huB'⟩ := Finset.mem_erase.mp huB
    have hsub : ({v, u} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hvA, hvB⟩
      · exact Finset.mem_inter.mpr ⟨huA', huB'⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hp : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm huv)
      exact hp ▸ Finset.card_le_card hsub
    have := hlin A hAH B hBH hAB
    omega
  have hsub : S.biUnion (fun A => A.erase v) ⊆ (Finset.univ : Finset (Fin n)).erase v := by
    intro u hu
    obtain ⟨A, _, huA⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huA).1, Finset.mem_univ u⟩
  have hlo : S.card * (r - 1) ≤ ∑ A ∈ S, (A.erase v).card := by
    calc S.card * (r - 1)
        = ∑ _A ∈ S, (r - 1) := by simp
      _ ≤ ∑ A ∈ S, (A.erase v).card := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAH : A ∈ H := (Finset.mem_filter.mp hA).1
          have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
          rw [Finset.card_erase_of_mem hvA]
          have := hsize A hAH
          omega
  calc S.card * (r - 1)
      ≤ ∑ A ∈ S, (A.erase v).card := hlo
    _ = (S.biUnion (fun A => A.erase v)).card := (Finset.card_biUnion hpw).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).erase v).card := Finset.card_le_card hsub
    _ = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

lemma vertex_deg_outside_block_le {n r : ℕ} (H : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {e₀ : Finset (Fin n)} (he₀ : e₀ ∈ H) {v : Fin n} (hv : v ∈ e₀) :
    ((H.erase e₀).filter (fun A => v ∈ A)).card * (r - 1) ≤ n - e₀.card := by
  let S := (H.erase e₀).filter (fun A => v ∈ A)
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hAB
    have hAH : A ∈ H := Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1
    have hBH : B ∈ H := Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1
    have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
    have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
    change Disjoint (A.erase v) (B.erase v)
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨huv, huA'⟩ := Finset.mem_erase.mp huA
    obtain ⟨_, huB'⟩ := Finset.mem_erase.mp huB
    have hsub : ({v, u} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hvA, hvB⟩
      · exact Finset.mem_inter.mpr ⟨huA', huB'⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hp : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm huv)
      exact hp ▸ Finset.card_le_card hsub
    have := hlin A hAH B hBH hAB
    omega
  have hsub : S.biUnion (fun A => A.erase v) ⊆ (Finset.univ : Finset (Fin n)) \ e₀ := by
    intro u hu
    obtain ⟨A, hAS, huA⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hAe, hvA⟩ := Finset.mem_filter.mp hAS
    obtain ⟨hAne, hAH⟩ := Finset.mem_erase.mp hAe
    obtain ⟨huv, huA'⟩ := Finset.mem_erase.mp huA
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩
    intro hue₀
    have hsub2 : ({v, u} : Finset (Fin n)) ⊆ e₀ ∩ A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hv, hvA⟩
      · exact Finset.mem_inter.mpr ⟨hue₀, huA'⟩
    have h2 : 2 ≤ (e₀ ∩ A).card := by
      have hp : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm huv)
      exact hp ▸ Finset.card_le_card hsub2
    have := hlin e₀ he₀ A hAH (Ne.symm hAne)
    omega
  have hlo : S.card * (r - 1) ≤ ∑ A ∈ S, (A.erase v).card := by
    calc S.card * (r - 1)
        = ∑ _A ∈ S, (r - 1) := by simp
      _ ≤ ∑ A ∈ S, (A.erase v).card := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAH : A ∈ H := Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1
          have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
          rw [Finset.card_erase_of_mem hvA]
          have := hsize A hAH
          omega
  calc S.card * (r - 1)
      ≤ ∑ A ∈ S, (A.erase v).card := hlo
    _ = (S.biUnion (fun A => A.erase v)).card := (Finset.card_biUnion hpw).symm
    _ ≤ ((Finset.univ : Finset (Fin n)) \ e₀).card := Finset.card_le_card hsub
    _ = n - e₀.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ e₀), Finset.card_univ, Fintype.card_fin]

lemma sum_card_eq_sum_deg {n : ℕ} (H : Finset (Finset (Fin n))) :
    ∑ A ∈ H, A.card = ∑ v : Fin n, (H.filter (fun A => v ∈ A)).card := by
  have h1 : ∀ A ∈ H, A.card = ∑ v : Fin n, if v ∈ A then 1 else 0 := by
    intro A _; rw [Finset.sum_boole]; simp
  calc ∑ A ∈ H, A.card
      = ∑ A ∈ H, ∑ v : Fin n, if v ∈ A then 1 else 0 := Finset.sum_congr rfl h1
    _ = ∑ v : Fin n, ∑ A ∈ H, if v ∈ A then 1 else 0 := Finset.sum_comm
    _ = ∑ v : Fin n, (H.filter (fun A => v ∈ A)).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_boole]; simp

lemma sum_card_le_of_n_le_cutoff {n r : ℕ} (H : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : n ≤ 2 * r * r - r - 1)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    (∀ v : Fin n, (H.filter (fun A => v ∈ A)).card ≤ 2 * r) ∧
    ∑ A ∈ H, A.card ≤ 2 * r * n ∧
    H.card ≤ 2 * n := by
  have hdeg : ∀ v : Fin n, (H.filter (fun A => v ∈ A)).card ≤ 2 * r := by
    intro v
    have h1 := vertex_deg_le H hsize hlin v
    have h2 : n - 1 < (2 * r + 1) * (r - 1) := by
      have hexp : (2 * r + 1) * (r - 1) + r + 1 = 2 * r * r := by
        have h1' : (2 * r + 1) * (r - 1) = (2 * r + 1) * r - (2 * r + 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have h2' : 2 * r + 1 ≤ (2 * r + 1) * r := Nat.le_mul_of_pos_right _ (by omega)
        have h3' : (2 * r + 1) * r = 2 * r * r + r := by ring
        omega
      have hpos : 0 < n := Fin.pos v
      omega
    have h3 : (H.filter (fun A => v ∈ A)).card * (r - 1) < (2 * r + 1) * (r - 1) := lt_of_le_of_lt h1 h2
    have h4 : (H.filter (fun A => v ∈ A)).card < 2 * r + 1 :=
      Nat.lt_of_mul_lt_mul_right h3
    omega
  have hsum : ∑ A ∈ H, A.card ≤ 2 * r * n := by
    rw [sum_card_eq_sum_deg]
    calc ∑ v : Fin n, (H.filter (fun A => v ∈ A)).card
        ≤ ∑ _v : Fin n, 2 * r := Finset.sum_le_sum fun v _ => hdeg v
      _ = n * (2 * r) := by simp
      _ = 2 * r * n := by ring
  have hcard : H.card ≤ 2 * n := by
    have hlo : r * H.card ≤ ∑ A ∈ H, A.card := by
      calc r * H.card = ∑ _A ∈ H, r := by simp [mul_comm]
        _ ≤ ∑ A ∈ H, A.card := Finset.sum_le_sum fun A hA => hsize A hA
    have hmul : r * H.card ≤ r * (2 * n) := by
      calc r * H.card ≤ ∑ A ∈ H, A.card := hlo
        _ ≤ 2 * r * n := hsum
        _ = r * (2 * n) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  exact ⟨hdeg, hsum, hcard⟩

lemma hit_card_le_sum_deg_outside {n : ℕ} (H C : Finset (Finset (Fin n)))
    (e₀ : Finset (Fin n)) (hC : C ⊆ H.erase e₀)
    (hmeet : ∀ A ∈ C, (e₀ ∩ A).Nonempty) :
    C.card ≤ ∑ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card := by
  have hsub : C ⊆ e₀.biUnion (fun v => (H.erase e₀).filter (fun A => v ∈ A)) := by
    intro A hA
    obtain ⟨v, hv⟩ := hmeet A hA
    obtain ⟨hve₀, hvA⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_biUnion.mpr ⟨v, hve₀, Finset.mem_filter.mpr ⟨hC hA, hvA⟩⟩
  calc C.card
      ≤ (e₀.biUnion (fun v => (H.erase e₀).filter (fun A => v ∈ A))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card := Finset.card_biUnion_le

/-- Convert a disjoint matching of size `K.card - n` in `K` into a proper `n`-coloring of `K`. -/
lemma coloring_of_disjoint_matching {n : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * n)
    (L R : Fin (K.card - n) → Finset (Fin n))
    (hLmem : ∀ i, L i ∈ K) (hRmem : ∀ i, R i ∈ K)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLRne : ∀ i j, L i ≠ R j) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hKn : K.card ≤ n
  · let e : {A // A ∈ K} ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun A => Fin.castLE hKn (e A), fun A B hne _ hceq => ?_⟩
    exact hne (e.injective (Fin.castLE_injective hKn hceq))
  · let m := K.card - n
    have hm_le : m ≤ n := by omega
    let ML : Finset (Finset (Fin n)) := Finset.univ.image L
    let MR : Finset (Finset (Fin n)) := Finset.univ.image R
    have hML_card : ML.card = m := by
      rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ, Fintype.card_fin]
    have hMR_card : MR.card = m := by
      rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_fin]
    have hML_sub : ML ⊆ K := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hLmem i
    have hMR_sub : MR ⊆ K := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hRmem i
    have hMLR_disj : Disjoint ML MR := by
      rw [Finset.disjoint_left]
      intro A hAL hAR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hAL
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hAR
      exact hLRne i j hEq.symm
    let Rest : Finset (Finset (Fin n)) := K \ (ML ∪ MR)
    have hRest_card : Rest.card = n - m := by
      have hsub : ML ∪ MR ⊆ K := Finset.union_subset hML_sub hMR_sub
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hMLR_disj, hML_card, hMR_card]
      omega
    let eR : {A // A ∈ Rest} ≃ Fin (n - m) := Fintype.equivFinOfCardEq (by simp [hRest_card])
    let c : {A // A ∈ K} → Fin n := fun A =>
      if hL : ∃ i : Fin m, L i = A.1 then ⟨hL.choose.1, by have := hL.choose.isLt; omega⟩
      else if hR : ∃ i : Fin m, R i = A.1 then ⟨hR.choose.1, by have := hR.choose.isLt; omega⟩
      else
        have hmem : A.1 ∈ Rest := by
          refine Finset.mem_sdiff.mpr ⟨A.2, ?_⟩
          intro hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
            exact hL ⟨i, hi⟩
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
            exact hR ⟨i, hi⟩
        ⟨m + (eR ⟨A.1, hmem⟩).1, by have := (eR ⟨A.1, hmem⟩).isLt; omega⟩
    refine ⟨c, fun A B hAB hne_inter hcEq => ?_⟩
    have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hnot_disj : ¬ Disjoint A.1 B.1 := Finset.not_disjoint_iff_nonempty_inter.mpr hne_inter
    by_cases hAL : ∃ i : Fin m, L i = A.1
    · have hcA : (c A).1 = hAL.choose.1 := by simp only [c, dif_pos hAL]
      have hAL_eq : L hAL.choose = A.1 := hAL.choose_spec
      by_cases hBL : ∃ j : Fin m, L j = B.1
      · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
        have hi_eq : hAL.choose = hBL.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
        exact hAB_val (hAL_eq.symm.trans (congrArg L hi_eq |>.trans hBL.choose_spec))
      · by_cases hBR : ∃ j : Fin m, R j = B.1
        · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
          have hi_eq : hAL.choose = hBR.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
          have hd := hdisj hAL.choose
          rw [hAL_eq, hi_eq, hBR.choose_spec] at hd
          exact hnot_disj hd
        · have hcB_ge : m ≤ (c B).1 := by simp only [c, dif_neg hBL, dif_neg hBR]; omega
          have hlt := hAL.choose.isLt
          have := congrArg Fin.val hcEq
          omega
    · by_cases hAR : ∃ i : Fin m, R i = A.1
      · have hcA : (c A).1 = hAR.choose.1 := by simp only [c, dif_neg hAL, dif_pos hAR]
        have hAR_eq : R hAR.choose = A.1 := hAR.choose_spec
        by_cases hBL : ∃ j : Fin m, L j = B.1
        · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
          have hi_eq : hAR.choose = hBL.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
          have hd := (hdisj hBL.choose).symm
          rw [← hi_eq, hAR_eq, hi_eq, hBL.choose_spec] at hd
          exact hnot_disj hd
        · by_cases hBR : ∃ j : Fin m, R j = B.1
          · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
            have hi_eq : hAR.choose = hBR.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
            exact hAB_val (hAR_eq.symm.trans (congrArg R hi_eq |>.trans hBR.choose_spec))
          · have hcB_ge : m ≤ (c B).1 := by simp only [c, dif_neg hBL, dif_neg hBR]; omega
            have hlt := hAR.choose.isLt
            have := congrArg Fin.val hcEq
            omega
      · have hcA_ge : m ≤ (c A).1 := by simp only [c, dif_neg hAL, dif_neg hAR]; omega
        by_cases hBL : ∃ j : Fin m, L j = B.1
        · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
          have hlt := hBL.choose.isLt
          have := congrArg Fin.val hcEq
          omega
        · by_cases hBR : ∃ j : Fin m, R j = B.1
          · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
            have hlt := hBR.choose.isLt
            have := congrArg Fin.val hcEq
            omega
          · have hArest : A.1 ∈ Rest := by
              refine Finset.mem_sdiff.mpr ⟨A.2, ?_⟩
              intro hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hAL ⟨i, hi⟩
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hAR ⟨i, hi⟩
            have hBrest : B.1 ∈ Rest := by
              refine Finset.mem_sdiff.mpr ⟨B.2, ?_⟩
              intro hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hBL ⟨i, hi⟩
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hBR ⟨i, hi⟩
            have hcA_eq : (c A).1 = m + (eR ⟨A.1, hArest⟩).1 := by simp only [c, dif_neg hAL, dif_neg hAR]
            have hcB_eq : (c B).1 = m + (eR ⟨B.1, hBrest⟩).1 := by simp only [c, dif_neg hBL, dif_neg hBR]
            have heq_val : (eR ⟨A.1, hArest⟩).1 = (eR ⟨B.1, hBrest⟩).1 := by
              have := congrArg Fin.val hcEq; omega
            have heq_sub : (⟨A.1, hArest⟩ : {X // X ∈ Rest}) = ⟨B.1, hBrest⟩ :=
              eR.injective (Fin.ext heq_val)
            exact hAB_val (congrArg (Subtype.val (p := fun X => X ∈ Rest)) heq_sub)

/- ## Section 2: Disjointness Graph and Tutte-Berge Apex-Graph Reduction -/

/-- Disjointness simple graph on a family `H` of blocks on `Fin n`. -/
private def disjGraph {n : ℕ} (H : Finset (Finset (Fin n))) : SimpleGraph {A : Finset (Fin n) // A ∈ H} where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma tutte_matching_or_violator {n : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * n)
    (hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n) :
    ∃ L R : Fin (K.card - n) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧ ∀ i, Disjoint (L i) (R i) := by
  by_cases hKn : K.card ≤ n
  · have hzero : K.card - n = 0 := by omega
    have hemp : ∀ i : Fin (K.card - n), False := fun i => by have := i.isLt; omega
    exact ⟨fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim⟩
  let V := {A : Finset (Fin n) // A ∈ K}
  let d := 2 * n - K.card
  let W := V ⊕ Fin d
  have hW_card : Fintype.card W = 2 * n := by
    simp only [W, V, d, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl a, Sum.inl b => (disjGraph K).Adj a b
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr i, Sum.inr j => i ≠ j
    symm := ⟨by
      rintro (a | i) (b | j) h
      · exact (disjGraph K).adj_symm h
      · trivial
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (a | i) h
      · exact (disjGraph K).loopless.irrefl a h
      · exact h rfl⟩
  }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hmiss : ∃ i : Fin d, Sum.inr i ∉ U
    · obtain ⟨i, hi⟩ := hmiss
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr i, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          GU.connectedComponentMk x = GU.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr i)
          rcases hx : x.1 with a | j
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro c _
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = GU.connectedComponentMk x :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : GU.oddComponents.ncard ≤ 1 := by
        calc GU.oddComponents.ncard
            ≤ ({GU.connectedComponentMk w0} : Set GU.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub_comp (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, hW_card]
          exact even_two_mul n
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := by
          intro ho
          have hvo := (SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho
          exact Nat.not_odd_iff_even.mpr heven_verts hvo
        have heven_oc : Even GU.oddComponents.ncard := Nat.not_odd_iff_even.mp hnot_odd
        rcases heven_oc with ⟨m, hm⟩
        omega
      · omega
    · push Not at hmiss
      let H : Finset (Finset (Fin n)) :=
        K.filter (fun A => ∀ hA : A ∈ K, Sum.inl ⟨A, hA⟩ ∉ U)
      have hHK : H ⊆ K := Finset.filter_subset _ _
      have hU_card : U.ncard = 2 * n - H.card := by
        let Uc : Set W := Set.univ \ U
        have hdisj : Disjoint Uc U := disjoint_sdiff_self_left
        have hunion : Uc ∪ U = (Set.univ : Set W) := Set.sdiff_union_of_subset (Set.subset_univ U)
        have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card, hW_card] at hadd
        have hUc_eq : Uc.ncard = H.card := by
          have hbij : Uc = (fun A : {A // A ∈ H} => Sum.inl ⟨A.1, hHK A.2⟩) '' Set.univ := by
            ext x
            simp only [Uc, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_image]
            constructor
            · intro hxU
              rcases x with ⟨A, hAK⟩ | i
              · refine ⟨⟨A, Finset.mem_filter.mpr ⟨hAK, fun _ => hxU⟩⟩, rfl⟩
              · exact absurd (hmiss i) hxU
            · rintro ⟨⟨A, hAH⟩, rfl⟩
              exact (Finset.mem_filter.mp hAH).2 (hHK hAH)
          rw [hbij, Set.ncard_image_of_injective]
          · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
          · intro a b hab
            injection hab with hab'
            have hval : a.1 = b.1 := congrArg (Subtype.val (p := fun A => A ∈ K)) hab'
            exact Subtype.ext hval
        omega
      have hV_eq : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          ∃ (A : Finset (Fin n)) (hAH : A ∈ H), x.1 = Sum.inl ⟨A, hHK hAH⟩ := by
        intro x
        have hxU : x.1 ∉ U := x.2.2
        rcases hx : x.1 with ⟨A, hAK⟩ | i
        · refine ⟨A, Finset.mem_filter.mpr ⟨hAK, fun _ => hx ▸ hxU⟩, rfl⟩
        · exact absurd (hmiss i) (hx ▸ hxU)
      let iso : GU ≃g disjGraph H := {
        toFun := fun x => ⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩
        invFun := fun A =>
          ⟨Sum.inl ⟨A.1, hHK A.2⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, (Finset.mem_filter.mp A.2).2 (hHK A.2)⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact (hV_eq x).choose_spec.choose_spec.symm
        right_inv := fun A => by
          apply Subtype.ext
          have hspec := (hV_eq ⟨Sum.inl ⟨A.1, hHK A.2⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, (Finset.mem_filter.mp A.2).2 (hHK A.2)⟩⟩).choose_spec.choose_spec
          injection hspec with h1
          exact (congrArg Subtype.val h1).symm
        map_rel_iff' := by
          intro x y
          have hx := (hV_eq x).choose_spec.choose_spec
          have hy := (hV_eq y).choose_spec.choose_spec
          constructor
          · intro hadj
            refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, y.2.2, ?_⟩)
            change Gaux.Adj x.1 y.1
            rw [hx, hy]
            change (⟨(hV_eq x).choose, _⟩ : V) ≠ ⟨(hV_eq y).choose, _⟩ ∧
              Disjoint (hV_eq x).choose (hV_eq y).choose
            have hadj' : (⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩ : {A // A ∈ H}) ≠
                ⟨(hV_eq y).choose, (hV_eq y).choose_spec.choose⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := hadj
            exact ⟨fun hEq => hadj'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ K)) hEq)), hadj'.2⟩
          · intro hadj
            have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj x.1 y.1 := hadj
            have hg : Gaux.Adj x.1 y.1 := hsub_adj.adj_sub
            rw [hx, hy] at hg
            have hg' : (⟨(hV_eq x).choose, _⟩ : V) ≠ ⟨(hV_eq y).choose, _⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := hg
            exact ⟨fun hEq => hg'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ H)) hEq)), hg'.2⟩
      }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent → (disjGraph H).ConnectedComponent := fun c => c.map iso.toHom
        have hf_mk : ∀ x, f (GU.connectedComponentMk x) = (disjGraph H).connectedComponentMk (iso x) :=
          fun _ => rfl
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ hEq
          obtain ⟨x₁, hx₁⟩ := c₁.nonempty_supp
          obtain ⟨x₂, hx₂⟩ := c₂.nonempty_supp
          have hc₁ : c₁ = GU.connectedComponentMk x₁ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x₁).mp hx₁).symm
          have hc₂ : c₂ = GU.connectedComponentMk x₂ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂).symm
          rw [hc₁, hc₂] at hEq ⊢
          rw [hf_mk, hf_mk, SimpleGraph.ConnectedComponent.eq] at hEq
          rw [SimpleGraph.ConnectedComponent.eq]
          have hreach := hEq.map iso.symm.toHom
          simpa using hreach
        have hsupp_card : ∀ c : GU.ConnectedComponent, (f c).supp.ncard = c.supp.ncard := by
          intro c
          obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
          have hc : c = GU.connectedComponentMk x₀ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c x₀).mp hx₀).symm
          rw [hc, hf_mk]
          have himg : ((disjGraph H).connectedComponentMk (iso x₀)).supp =
              iso '' (GU.connectedComponentMk x₀).supp := by
            ext y
            simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
              Set.mem_image]
            constructor
            · intro hreach
              refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
              have h1 := hreach.map iso.symm.toHom
              simpa using h1
            · rintro ⟨x, hx, rfl⟩
              exact hx.map iso.toHom
          rw [himg, Set.ncard_image_of_injective _ iso.injective]
        have hf_img : f '' GU.oddComponents = (disjGraph H).oddComponents := by
          ext d'
          simp only [Set.mem_image, SimpleGraph.oddComponents, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨c, hc, rfl⟩
            rwa [hsupp_card c]
          · intro hd'
            obtain ⟨y₀, hy₀⟩ := d'.nonempty_supp
            have hd'eq : d' = (disjGraph H).connectedComponentMk y₀ :=
              ((SimpleGraph.ConnectedComponent.mem_supp_iff d' y₀).mp hy₀).symm
            let c := GU.connectedComponentMk (iso.symm y₀)
            have hfc : f c = d' := by
              rw [hd'eq, hf_mk, iso.apply_symm_apply]
            refine ⟨c, ?_, hfc⟩
            rw [← hsupp_card c, hfc]
            exact hd'
        rw [← hf_img, Set.ncard_image_of_injective _ hf_inj]
      have hbound := hno_viol H hHK
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hmate_ex : ∀ w : W, ∃! w', M.Adj w w' := fun w => hM.1 (hM.2 w)
  let mate : W → W := fun w => (hmate_ex w).choose
  have hmate_adj : ∀ w : W, M.Adj w (mate w) := fun w => (hmate_ex w).choose_spec.1
  have hmate_uniq : ∀ w w' : W, M.Adj w w' → w' = mate w := fun w w' h => (hmate_ex w).choose_spec.2 w' h
  have hmate_inv : ∀ w : W, mate (mate w) = w := fun w => (hmate_uniq (mate w) w (hmate_adj w).symm).symm
  have hmate_inj : Function.Injective mate := fun w₁ w₂ h => by
    have := congrArg mate h; rwa [hmate_inv, hmate_inv] at this
  let S : Finset V := Finset.univ.filter (fun a : V => ∃ b : V, mate (Sum.inl a) = Sum.inl b)
  let Bad : Finset V := Finset.univ.filter (fun a : V => ¬ ∃ b : V, mate (Sum.inl a) = Sum.inl b)
  have hS_add_Bad : S.card + Bad.card = K.card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun a : V => ∃ b : V, mate (Sum.inl a) = Sum.inl b)
    simpa [S, Bad, V] using this
  have hBad_le : Bad.card ≤ d := by
    by_cases hd0 : d = 0
    · have hBad0 : Bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have hnot := (Finset.mem_filter.mp ha).2
        rcases hm : mate (Sum.inl a) with b | i
        · exact hnot ⟨b, hm⟩
        · have := i.isLt; omega
      simp [hBad0]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hex_i : ∀ a ∈ Bad, ∃ i : Fin d, mate (Sum.inl a) = Sum.inr i := by
        intro a ha
        have hnot := (Finset.mem_filter.mp ha).2
        rcases hm : mate (Sum.inl a) with b | i
        · exact absurd ⟨b, hm⟩ hnot
        · exact ⟨i, rfl⟩
      choose g hg using hex_i
      have hle : Bad.card ≤ (Finset.univ : Finset (Fin d)).card := by
        refine Finset.card_le_card_of_injOn (fun a => if h : a ∈ Bad then g a h else ⟨0, hdpos⟩) ?_ ?_
        · intro a _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ hEq
          simp only [Finset.mem_coe] at ha₁ ha₂
          simp only [ha₁, ha₂, dite_true] at hEq
          have h1 : mate (Sum.inl a₁) = mate (Sum.inl a₂) := by rw [hg a₁ ha₁, hg a₂ ha₂, hEq]
          have h2 := hmate_inj h1
          injection h2
      simpa using hle
  have hS_ge : 2 * (K.card - n) ≤ S.card := by omega
  let f : V → V := fun a => match mate (Sum.inl a) with | Sum.inl b => b | Sum.inr _ => a
  have hf_mem : ∀ a ∈ S, f a ∈ S := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_⟩
    rw [← hb, hmate_inv]
  have hf_inv : ∀ a ∈ S, f (f a) = a := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    have hmb : mate (Sum.inl b) = Sum.inl a := by rw [← hb, hmate_inv]
    simp [f, hmb]
  have hf_adj : ∀ a ∈ S, (disjGraph K).Adj a (f a) := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    have hadj : Gaux.Adj (Sum.inl a) (Sum.inl b) := hb ▸ M.adj_sub (hmate_adj (Sum.inl a))
    exact hadj
  let idx : V ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp [V])
  let Left : Finset V := S.filter (fun a => idx a < idx (f a))
  let Right : Finset V := S.filter (fun a => idx (f a) < idx a)
  have hLR_disj : Disjoint Left Right := by
    rw [Finset.disjoint_left]
    intro a hL hR
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hLR_union : Left ∪ Right = S := by
    ext a
    simp only [Finset.mem_union, Left, Right, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      have hne : a ≠ f a := ((hf_adj a ha) : a ≠ f a ∧ Disjoint a.1 (f a).1).1
      have hne_idx : idx a ≠ idx (f a) := fun h => hne (idx.injective h)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact Or.inl ⟨ha, hlt⟩
      · exact Or.inr ⟨ha, hgt⟩
  have hLR_card : Left.card = Right.card := by
    refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haS, hlt⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hf_mem a haS, ?_⟩
      rwa [hf_inv a haS]
    · intro a₁ ha₁ a₂ ha₂ hEq
      have ha₁S := (Finset.mem_filter.mp ha₁).1
      have ha₂S := (Finset.mem_filter.mp ha₂).1
      have := congrArg f hEq
      rwa [hf_inv a₁ ha₁S, hf_inv a₂ ha₂S] at this
    · intro b hb
      obtain ⟨hbS, hlt⟩ := Finset.mem_filter.mp hb
      refine ⟨f b, Finset.mem_filter.mpr ⟨hf_mem b hbS, ?_⟩, hf_inv b hbS⟩
      rwa [hf_inv b hbS]
  have hLeft_ge : K.card - n ≤ Left.card := by
    have hsum : Left.card + Right.card = S.card := by
      rw [← Finset.card_union_of_disjoint hLR_disj, hLR_union]
    omega
  let eL : Fin Left.card ≃ {a : V // a ∈ Left} := (Fintype.equivFinOfCardEq (Fintype.card_coe Left)).symm
  let emb : Fin (K.card - n) → {a : V // a ∈ Left} := fun i => eL (Fin.castLE hLeft_ge i)
  have hemb_inj : Function.Injective emb := fun i j h =>
    Fin.castLE_injective hLeft_ge (eL.injective h)
  refine ⟨fun i => (emb i).1.1, fun i => (f (emb i).1).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (emb i).1.2
  · intro i; exact (f (emb i).1).2
  · intro i j hEq
    exact hemb_inj (Subtype.ext (Subtype.ext hEq))
  · intro i j hEq
    have h1 : f (emb i).1 = f (emb j).1 := Subtype.ext hEq
    have hiS : (emb i).1 ∈ S := (Finset.mem_filter.mp (emb i).2).1
    have hjS : (emb j).1 ∈ S := (Finset.mem_filter.mp (emb j).2).1
    have h2 := congrArg f h1
    rw [hf_inv _ hiS, hf_inv _ hjS] at h2
    exact hemb_inj (Subtype.ext h2)
  · intro i j hEq
    have h1 : (emb i).1 = f (emb j).1 := Subtype.ext hEq
    have hLi : (emb i).1 ∈ Left := (emb i).2
    have hRj : f (emb j).1 ∈ Right := by
      obtain ⟨hjS, hlt⟩ := Finset.mem_filter.mp (emb j).2
      refine Finset.mem_filter.mpr ⟨hf_mem _ hjS, ?_⟩
      rwa [hf_inv _ hjS]
    rw [h1] at hLi
    exact Finset.disjoint_left.mp hLR_disj hLi hRj
  · intro i
    have hiS : (emb i).1 ∈ S := (Finset.mem_filter.mp (emb i).2).1
    exact ((hf_adj _ hiS) : (emb i).1 ≠ f (emb i).1 ∧ Disjoint (emb i).1.1 (f (emb i).1).1).2

/- ## Section 3: Gram and Shifted Gram Matrices + Hermitian Identities -/

private noncomputable def incMat {n : ℕ} (H : Finset (Finset (Fin n))) :
    Matrix {A : Finset (Fin n) // A ∈ H} (Fin n) ℝ :=
  Matrix.of fun A v => if v ∈ A.1 then (1 : ℝ) else 0

private noncomputable def gramMat {n : ℕ} (H : Finset (Finset (Fin n))) :
    Matrix {A : Finset (Fin n) // A ∈ H} {A : Finset (Fin n) // A ∈ H} ℝ :=
  incMat H * (incMat H)ᵀ

private def allOnesMat (α : Type*) : Matrix α α ℝ := Matrix.of fun _ _ => (1 : ℝ)

private noncomputable def sMat {n : ℕ} (H : Finset (Finset (Fin n))) :
    Matrix {A : Finset (Fin n) // A ∈ H} {A : Finset (Fin n) // A ∈ H} ℝ :=
  Matrix.of fun A B =>
    if A = B then (A.1.card : ℝ) - 1
    else if (disjGraph H).Adj A B then -1
    else 0

private noncomputable def sMatComp {n : ℕ} (H : Finset (Finset (Fin n)))
    (C : (disjGraph H).ConnectedComponent) :
    Matrix C.supp C.supp ℝ :=
  Matrix.of fun A B => sMat H A.1 B.1

lemma gramMat_apply {n : ℕ} (H : Finset (Finset (Fin n)))
    (A B : {A : Finset (Fin n) // A ∈ H}) :
    gramMat H A B = ((A.1 ∩ B.1).card : ℝ) := by
  simp only [gramMat, Matrix.mul_apply, incMat, Matrix.of_apply, Matrix.transpose_apply]
  have h1 : ∀ v : Fin n, (if v ∈ A.1 then (1 : ℝ) else 0) * (if v ∈ B.1 then 1 else 0) =
      if v ∈ A.1 ∩ B.1 then (1 : ℝ) else 0 := by
    intro v
    by_cases hA : v ∈ A.1 <;> by_cases hB : v ∈ B.1 <;> simp [hA, hB]
  simp_rw [h1]
  rw [Finset.sum_boole]
  congr 2; ext v; simp

lemma gramMat_eq_allOnes_add_sMat {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    gramMat H = allOnesMat {A // A ∈ H} + sMat H := by
  ext A B
  rw [gramMat_apply, Matrix.add_apply]
  simp only [allOnesMat, sMat, Matrix.of_apply]
  by_cases hEq : A = B
  · subst hEq; simp
  · simp only [hEq, ↓reduceIte]
    have hne : A.1 ≠ B.1 := fun h => hEq (Subtype.ext h)
    have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 A.2 B.1 B.2 hne
    by_cases hdisj : Disjoint A.1 B.1
    · have hadj : (disjGraph H).Adj A B := ⟨hEq, hdisj⟩
      have hemp : A.1 ∩ B.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      simp [hadj, hemp]
    · have hnadj : ¬ (disjGraph H).Adj A B := fun h => hdisj h.2
      have hne_inter : (A.1 ∩ B.1).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
      have hge1 : 1 ≤ (A.1 ∩ B.1).card := Finset.card_pos.mpr hne_inter
      have hcard1 : (A.1 ∩ B.1).card = 1 := by omega
      simp [hnadj, hcard1]

lemma gramMat_quad_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x (gramMat H *ᵥ x) =
      dotProduct ((incMat H)ᵀ *ᵥ x) ((incMat H)ᵀ *ᵥ x) := by
  calc dotProduct x (gramMat H *ᵥ x)
      = dotProduct x (incMat H *ᵥ ((incMat H)ᵀ *ᵥ x)) := by rw [gramMat, Matrix.mulVec_mulVec]
    _ = dotProduct (x ᵥ* incMat H) ((incMat H)ᵀ *ᵥ x) := Matrix.dotProduct_mulVec x (incMat H) _
    _ = dotProduct ((incMat H)ᵀ *ᵥ x) ((incMat H)ᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]

lemma gramMat_psd {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    0 ≤ dotProduct x (gramMat H *ᵥ x) := by
  rw [gramMat_quad_eq]
  exact Finset.sum_nonneg fun v _ => mul_self_nonneg _

lemma gramMat_rank_le {n : ℕ} (H : Finset (Finset (Fin n))) :
    (gramMat H).rank ≤ n := by
  change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (gramMat H))) ≤ n
  have hcomp : Matrix.mulVecLin (gramMat H) =
      (Matrix.mulVecLin (incMat H)).comp (Matrix.mulVecLin (incMat H)ᵀ) := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp [gramMat]
  rw [hcomp, LinearMap.range_comp]
  calc Module.finrank ℝ (Submodule.map (Matrix.mulVecLin (incMat H))
          (LinearMap.range (Matrix.mulVecLin (incMat H)ᵀ)))
      ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (incMat H)ᵀ)) :=
        Submodule.finrank_map_le _ _
    _ ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
    _ = n := by simp

lemma sMat_isHermitian {n : ℕ} (H : Finset (Finset (Fin n))) : (sMat H).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, star_trivial, sMat, Matrix.of_apply]
  by_cases hEq : A = B
  · subst hEq; simp
  · have hEq' : B ≠ A := Ne.symm hEq
    simp only [hEq, hEq', ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj B A
    · simp [hadj, (disjGraph H).adj_symm hadj]
    · have hn : ¬ (disjGraph H).Adj A B := fun h => hadj ((disjGraph H).adj_symm h)
      simp [hadj, hn]

lemma sMatComp_isHermitian {n : ℕ} (H : Finset (Finset (Fin n)))
    (C : (disjGraph H).ConnectedComponent) : (sMatComp H C).IsHermitian := by
  ext A B
  have h := congrFun (congrFun (sMat_isHermitian H) A.1) B.1
  simpa [sMatComp, Matrix.conjTranspose_apply] using h

lemma sMat_eq_zero_of_diff_comp {n : ℕ} (H : Finset (Finset (Fin n)))
    {A B : {A : Finset (Fin n) // A ∈ H}}
    (hdiff : (disjGraph H).connectedComponentMk A ≠ (disjGraph H).connectedComponentMk B) :
    sMat H A B = 0 := by
  simp only [sMat, Matrix.of_apply]
  have hne : A ≠ B := fun h => hdiff (by rw [h])
  have hnadj : ¬ (disjGraph H).Adj A B := fun h =>
    hdiff (SimpleGraph.ConnectedComponent.eq.mpr h.reachable)
  simp [hne, hnadj]

lemma dotProduct_gramMat_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x (gramMat H *ᵥ x) = (∑ A, x A) ^ 2 + dotProduct x (sMat H *ᵥ x) := by
  rw [gramMat_eq_allOnes_add_sMat H hlin, Matrix.add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, Matrix.mulVec, allOnesMat, Matrix.of_apply, one_mul, sq]
  rw [Finset.sum_mul]

lemma psd_mulVec_eq_zero_of_quad_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hH : M.IsHermitian) (hpsd : ∀ x : α → ℝ, 0 ≤ dotProduct x (M *ᵥ x))
    {v : α → ℝ} (hv : dotProduct v (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  have hsym : ∀ x y : α → ℝ, dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
    intro x y
    have hT : Mᵀ = M := by
      ext i j
      have h := congrFun (congrFun hH i) j
      simpa [Matrix.conjTranspose_apply] using h
    calc dotProduct x (M *ᵥ y) = dotProduct (x ᵥ* M) y := Matrix.dotProduct_mulVec x M y
      _ = dotProduct (Mᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (M *ᵥ x) y := by rw [hT]
      _ = dotProduct y (M *ᵥ x) := dotProduct_comm _ _
  ext i
  let w : α → ℝ := M *ᵥ v
  by_contra hne
  have hww : 0 < dotProduct w w := by
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (w j)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_self_pos.mpr hne
  let a : ℝ := dotProduct w (M *ᵥ w)
  have ha : 0 ≤ a := hpsd w
  let t : ℝ := -(dotProduct w w) / (a + 1)
  have hquad_t : dotProduct (v + t • w) (M *ᵥ (v + t • w)) =
      2 * t * dotProduct w w + t ^ 2 * a := by
    have hvw : dotProduct v (M *ᵥ w) = dotProduct w w := hsym v w
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hv, hvw]
    have hwv : dotProduct w (M *ᵥ v) = dotProduct w w := rfl
    have hwmw : dotProduct w (M *ᵥ w) = a := rfl
    rw [hwv, hwmw]; ring
  have hge0 := hpsd (v + t • w)
  rw [hquad_t] at hge0
  have hden : 0 < a + 1 := by linarith
  have hcalc : 2 * t * dotProduct w w + t ^ 2 * a =
      -((dotProduct w w) ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    dsimp only [t]; field_simp [ne_of_gt hden]; ring
  rw [hcalc] at hge0
  have hnum : 0 < (dotProduct w w) ^ 2 * (a + 2) := mul_pos (sq_pos_of_pos hww) (by linarith)
  have hneg : -((dotProduct w w) ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hden)
  linarith

lemma sMatComp_quad_abs_le {n : ℕ} (H : Finset (Finset (Fin n)))
    (C : (disjGraph H).ConnectedComponent) (v : C.supp → ℝ) :
    dotProduct (fun e => |v e|) (sMatComp H C *ᵥ (fun e => |v e|)) ≤
      dotProduct v (sMatComp H C *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
  simp only [sMatComp, sMat, Matrix.of_apply]
  by_cases hEq : A.1 = B.1
  · have hAB : A = B := Subtype.ext hEq
    subst hAB
    simp only [↓reduceIte]
    have hsq : |v A| * (((A.1.1.card : ℝ) - 1) * |v A|) = ((A.1.1.card : ℝ) - 1) * (v A) ^ 2 := by
      rw [mul_left_comm, ← sq, sq_abs]
    have hsq2 : v A * (((A.1.1.card : ℝ) - 1) * v A) = ((A.1.1.card : ℝ) - 1) * (v A) ^ 2 := by ring
    linarith
  · simp only [hEq, ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]
      have h1 : v A * v B ≤ |v A| * |v B| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith
    · simp [hadj]

lemma sMat_quad_split {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x (sMat H *ᵥ x) =
      ∑ C : (disjGraph H).ConnectedComponent,
        dotProduct (fun e : C.supp => x e.1) (sMatComp H C *ᵥ (fun e : C.supp => x e.1)) := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  have hsum_comp : ∀ (C : Comp) (f : V → ℝ),
      ∑ e : C.supp, f e.1 =
        ∑ A ∈ (Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C), f A := by
    intro C f
    refine Finset.sum_bij (fun (e : C.supp) _ => e.1)
      (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,
        (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun A hA => ⟨⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr
        (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hpart : ∀ A : V, (sMat H *ᵥ x) A =
      ∑ B ∈ (Finset.univ : Finset V).filter (fun B =>
        (disjGraph H).connectedComponentMk B = (disjGraph H).connectedComponentMk A),
        sMat H A B * x B := by
    intro A
    simp only [Matrix.mulVec, dotProduct]
    symm
    refine Finset.sum_subset (Finset.filter_subset
      (fun B : V => (disjGraph H).connectedComponentMk B = (disjGraph H).connectedComponentMk A) Finset.univ) ?_
    intro B _ hB
    have hdiff : (disjGraph H).connectedComponentMk A ≠ (disjGraph H).connectedComponentMk B := by
      intro hEq; exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hEq.symm⟩)
    rw [sMat_eq_zero_of_diff_comp H hdiff, zero_mul]
  have hcomp_term : ∀ C : Comp,
      dotProduct (fun e : C.supp => x e.1) (sMatComp H C *ᵥ (fun e : C.supp => x e.1)) =
        ∑ A ∈ (Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C),
          x A * (sMat H *ᵥ x) A := by
    intro C
    have hinner : ∀ e : C.supp, (sMatComp H C *ᵥ (fun e' : C.supp => x e'.1)) e = (sMat H *ᵥ x) e.1 := by
      intro e
      have hAC : (disjGraph H).connectedComponentMk e.1 = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2
      rw [hpart e.1, hAC]
      simp only [Matrix.mulVec, dotProduct, sMatComp, Matrix.of_apply]
      exact hsum_comp C (fun B => sMat H e.1 B * x B)
    simp only [dotProduct]
    simp_rw [hinner]
    exact hsum_comp C (fun A => x A * (sMat H *ᵥ x) A)
  simp_rw [hcomp_term]
  rw [Finset.sum_fiberwise_of_maps_to (g := (disjGraph H).connectedComponentMk)
    (fun _ _ => Finset.mem_univ _)]
  rfl

lemma hermitian_spectral_identities {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix α α ℝ} (hN : N.IsHermitian) :
    (∀ x : α → ℝ,
      let y : α → ℝ := (hN.eigenvectorUnitary : Matrix α α ℝ)ᵀ *ᵥ x
      dotProduct x x = ∑ i : α, (y i) ^ 2 ∧
      dotProduct x (N *ᵥ x) = ∑ i : α, hN.eigenvalues i * (y i) ^ 2) ∧
    (N * N).trace = ∑ i : α, (hN.eigenvalues i) ^ 2 := by
  let U : Matrix α α ℝ := (hN.eigenvectorUnitary : Matrix α α ℝ)
  let ev : α → ℝ := hN.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hN.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hN.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : N = U * Matrix.diagonal ev * Uᵀ := by
    have h := hN.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  constructor
  · intro x
    let y : α → ℝ := Uᵀ *ᵥ x
    have hnorm : dotProduct x x = ∑ i : α, (y i) ^ 2 := by
      have h1 : dotProduct y y = dotProduct x x := by
        calc dotProduct y y
            = dotProduct (x ᵥ* U) (Uᵀ *ᵥ x) := by rw [← Matrix.mulVec_transpose]
          _ = dotProduct x (U *ᵥ (Uᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x U _).symm
          _ = dotProduct x ((U * Uᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct x x := by rw [hU_mul, Matrix.one_mulVec]
      rw [← h1]; simp [dotProduct, sq]
    have hquad : dotProduct x (N *ᵥ x) = ∑ i : α, ev i * (y i) ^ 2 := by
      have h1 : N *ᵥ x = U *ᵥ (Matrix.diagonal ev *ᵥ y) := by
        calc N *ᵥ x = (U * Matrix.diagonal ev * Uᵀ) *ᵥ x := by rw [hspec]
          _ = (U * (Matrix.diagonal ev * Uᵀ)) *ᵥ x := by rw [Matrix.mul_assoc]
          _ = U *ᵥ ((Matrix.diagonal ev * Uᵀ) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = U *ᵥ (Matrix.diagonal ev *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
      calc dotProduct x (N *ᵥ x)
          = dotProduct x (U *ᵥ (Matrix.diagonal ev *ᵥ y)) := by rw [h1]
        _ = dotProduct (x ᵥ* U) (Matrix.diagonal ev *ᵥ y) := Matrix.dotProduct_mulVec x U _
        _ = dotProduct y (Matrix.diagonal ev *ᵥ y) := by
              have : x ᵥ* U = y := (Matrix.mulVec_transpose U x).symm
              rw [this]
        _ = ∑ i : α, ev i * (y i) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ => by ring
    exact ⟨hnorm, hquad⟩
  · have hN2 : N * N = U * Matrix.diagonal (fun i => (ev i) ^ 2) * Uᵀ := by
      calc N * N
          = (U * Matrix.diagonal ev * Uᵀ) * (U * Matrix.diagonal ev * Uᵀ) := by rw [hspec]
        _ = U * Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal ev * Matrix.diagonal ev) * Uᵀ := by
              rw [hUt_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (ev i) ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
    rw [hN2, Matrix.trace_mul_cycle, hUt_mul, Matrix.one_mul, Matrix.trace_diagonal]

lemma hermitian_eigenvector_orthonormal {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix α α ℝ} (hN : N.IsHermitian) (i j : α) :
    dotProduct (⇑(hN.eigenvectorBasis i)) (⇑(hN.eigenvectorBasis j)) = if i = j then 1 else 0 := by
  let U : Matrix α α ℝ := (hN.eigenvectorUnitary : Matrix α α ℝ)
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hN.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hij := congrFun (congrFun hUt_mul i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
  simpa [dotProduct, U, hN.eigenvectorUnitary_apply] using hij

/- ## Section 4: Unconditional (`htri`-Free) Case B Refutation -/

/-- For ANY PSD component `C` of `disjGraph H` with `2 ≤ r`, normalized Cauchy-Schwarz gives
`(r - 1) * |C| ≤ r * rank(S[C])`, hence `|C| + (if Odd |C| then 1 else 0) ≤ 2 * rank(S[C])`. -/
lemma caseB_comp_rank_bound {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (C : (disjGraph H).ConnectedComponent)
    (hpsd : ∀ v : C.supp → ℝ, 0 ≤ dotProduct v (sMatComp H C *ᵥ v)) :
    Fintype.card C.supp + (if Odd (Fintype.card C.supp) then 1 else 0) ≤ 2 * (sMatComp H C).rank := by
  let k : ℕ := Fintype.card C.supp
  have hk_pos : 0 < k := by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  let dvec : C.supp → ℝ := fun e => (e.1.1.card : ℝ) - 1
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hd_ge : ∀ e : C.supp, (r : ℝ) - 1 ≤ dvec e := by
    intro e
    have : (r : ℝ) ≤ (e.1.1.card : ℝ) := by exact_mod_cast hsize e.1.1 e.1.2
    dsimp only [dvec]; linarith
  have hd_pos : ∀ e : C.supp, 0 < dvec e := fun e => lt_of_lt_of_le hrm1_pos (hd_ge e)
  let dinv : C.supp → ℝ := fun e => (Real.sqrt (dvec e))⁻¹
  have hdinv_pos : ∀ e : C.supp, 0 < dinv e := fun e => inv_pos.mpr (Real.sqrt_pos.mpr (hd_pos e))
  let Dinv : Matrix C.supp C.supp ℝ := Matrix.diagonal dinv
  let N : Matrix C.supp C.supp ℝ := Dinv * sMatComp H C * Dinv
  have hN_apply : ∀ A B : C.supp, N A B = dinv A * sMatComp H C A B * dinv B := by
    intro A B; simp [N, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hN_diag : ∀ A : C.supp, N A A = 1 := by
    intro A
    rw [hN_apply]
    have hdiagS : sMatComp H C A A = dvec A := by simp [sMatComp, sMat, dvec]
    rw [hdiagS]
    have hne : Real.sqrt (dvec A) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos A))
    have hsq : Real.sqrt (dvec A) * Real.sqrt (dvec A) = dvec A := Real.mul_self_sqrt (le_of_lt (hd_pos A))
    calc (Real.sqrt (dvec A))⁻¹ * dvec A * (Real.sqrt (dvec A))⁻¹
        = (Real.sqrt (dvec A))⁻¹ * (Real.sqrt (dvec A) * Real.sqrt (dvec A)) * (Real.sqrt (dvec A))⁻¹ := by
            rw [hsq]
      _ = ((Real.sqrt (dvec A))⁻¹ * Real.sqrt (dvec A)) * (Real.sqrt (dvec A) * (Real.sqrt (dvec A))⁻¹) := by
            ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, one_mul]
  have hN_off : ∀ A B : C.supp, A ≠ B →
      N A B = if (disjGraph H).Adj A.1 B.1 then -(dinv A * dinv B) else 0 := by
    intro A B hne
    rw [hN_apply]
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    simp only [sMatComp, sMat, Matrix.of_apply, hne1, ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]; ring
    · simp [hadj]
  have hN_herm : N.IsHermitian := by
    ext A B
    simp only [Matrix.conjTranspose_apply, star_trivial, hN_apply]
    have hS : sMatComp H C B A = sMatComp H C A B := by
      have h := congrFun (congrFun (sMatComp_isHermitian H C) A) B
      simpa [Matrix.conjTranspose_apply] using h
    rw [hS]; ring
  have hN_rank : N.rank = (sMatComp H C).rank := by
    let Dpos : Matrix C.supp C.supp ℝ := Matrix.diagonal (fun e => Real.sqrt (dvec e))
    have hDmul : Dinv * Dpos = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext A B
      by_cases hAB : A = B
      · subst hAB; simp [dinv, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos A)))]
      · simp [hAB]
    have hDmul' : Dpos * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext A B
      by_cases hAB : A = B
      · subst hAB; simp [dinv, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos A)))]
      · simp [hAB]
    have hle1 : N.rank ≤ (sMatComp H C).rank := by
      have hNdef : N = Dinv * (sMatComp H C * Dinv) := Matrix.mul_assoc _ _ _
      rw [hNdef]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    have hle2 : (sMatComp H C).rank ≤ N.rank := by
      have hrec : Dpos * (N * Dpos) = sMatComp H C := by
        calc Dpos * (N * Dpos)
            = (Dpos * Dinv) * sMatComp H C * (Dinv * Dpos) := by
                dsimp only [N]; simp only [Matrix.mul_assoc]
          _ = sMatComp H C := by rw [hDmul', hDmul, Matrix.one_mul, Matrix.mul_one]
      rw [← hrec]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    exact le_antisymm hle1 hle2
  have hN_psd : ∀ x : C.supp → ℝ, 0 ≤ dotProduct x (N *ᵥ x) := by
    intro x
    have hxv : x ᵥ* Dinv = Dinv *ᵥ x := by
      rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
    have hNmul : N *ᵥ x = Dinv *ᵥ (sMatComp H C *ᵥ (Dinv *ᵥ x)) := by
      calc N *ᵥ x = (Dinv * (sMatComp H C * Dinv)) *ᵥ x := by dsimp only [N]; rw [Matrix.mul_assoc]
        _ = Dinv *ᵥ ((sMatComp H C * Dinv) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Dinv *ᵥ (sMatComp H C *ᵥ (Dinv *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
    calc (0 : ℝ) ≤ dotProduct (Dinv *ᵥ x) (sMatComp H C *ᵥ (Dinv *ᵥ x)) := hpsd (Dinv *ᵥ x)
      _ = dotProduct (x ᵥ* Dinv) (sMatComp H C *ᵥ (Dinv *ᵥ x)) := by rw [hxv]
      _ = dotProduct x (Dinv *ᵥ (sMatComp H C *ᵥ (Dinv *ᵥ x))) := (Matrix.dotProduct_mulVec x Dinv _).symm
      _ = dotProduct x (N *ᵥ x) := by rw [hNmul]
  obtain ⟨_, htrN2⟩ := hermitian_spectral_identities hN_herm
  have heig_nn : ∀ i : C.supp, 0 ≤ hN_herm.eigenvalues i := by
    intro i
    let ei : C.supp → ℝ := ⇑(hN_herm.eigenvectorBasis i)
    have hNei : N *ᵥ ei = hN_herm.eigenvalues i • ei := hN_herm.mulVec_eigenvectorBasis i
    have heii : dotProduct ei ei = 1 := by simpa using hermitian_eigenvector_orthonormal hN_herm i i
    have hge := hN_psd ei
    rw [hNei, dotProduct_smul, heii, smul_eq_mul, mul_one] at hge
    exact hge
  let PosSet : Finset C.supp := Finset.univ.filter (fun i => 0 < hN_herm.eigenvalues i)
  have hrank_eq : (sMatComp H C).rank = PosSet.card := by
    rw [← hN_rank, hN_herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PosSet]
    exact ⟨fun hne => lt_of_le_of_ne (heig_nn i) (Ne.symm hne), fun hpos => ne_of_gt hpos⟩
  have htrN_eq_k : N.trace = (k : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, hN_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, k]
  have hsum_pos : ∑ i ∈ PosSet, hN_herm.eigenvalues i = (k : ℝ) := by
    have htr2 : (k : ℝ) = ∑ i : C.supp, hN_herm.eigenvalues i := by
      have h := hN_herm.trace_eq_sum_eigenvalues
      simpa [htrN_eq_k] using h
    rw [htr2]
    refine Finset.sum_subset (Finset.subset_univ PosSet) fun i _ hi => ?_
    simp only [PosSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (heig_nn i)
  have hsum_sq_pos : ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 = (N * N).trace := by
    rw [htrN2]
    refine Finset.sum_subset (Finset.subset_univ PosSet) fun i _ hi => ?_
    simp only [PosSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have h0 : hN_herm.eigenvalues i = 0 := le_antisymm hi (heig_nn i)
    rw [h0]; norm_num
  let S1 : ℝ := ∑ A : C.supp, ∑ B : C.supp, if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0
  have hS1_le : S1 ≤ (k : ℝ) := by
    let ones : C.supp → ℝ := fun _ => 1
    have hge := hN_psd ones
    have hquad : dotProduct ones (N *ᵥ ones) = (k : ℝ) - S1 := by
      simp only [dotProduct, Matrix.mulVec, ones, one_mul, mul_one, S1]
      have hrow : ∀ A : C.supp, ∑ B : C.supp, N A B =
          1 - ∑ B : C.supp, if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0 := by
        intro A
        have hterm : ∀ B : C.supp, N A B =
            (if B = A then (1 : ℝ) else 0) -
            (if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0) := by
          intro B
          by_cases hBA : B = A
          · subst hBA; simp [hN_diag B]
          · rw [hN_off A B (Ne.symm hBA)]
            by_cases hadj : (disjGraph H).Adj A.1 B.1 <;> simp [hBA, hadj]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib]; simp
      simp_rw [hrow, Finset.sum_sub_distrib]
      congr 1; simp [k]
    linarith
  have htrN2_le : (N * N).trace ≤ (k : ℝ) + S1 / ((r : ℝ) - 1) := by
    have hNsym : ∀ A B : C.supp, N B A = N A B := by
      intro A B
      have h := congrFun (congrFun hN_herm A) B
      simpa [Matrix.conjTranspose_apply] using h
    have hfrob : (N * N).trace = ∑ A : C.supp, ∑ B : C.supp, (N A B) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      rw [hNsym A B, sq]
    rw [hfrob]
    have hsplit : ∀ A : C.supp, ∑ B : C.supp, (N A B) ^ 2 =
        1 + ∑ B : C.supp, if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0 := by
      intro A
      have hterm : ∀ B : C.supp, (N A B) ^ 2 =
          (if B = A then (1 : ℝ) else 0) +
          (if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0) := by
        intro B
        by_cases hBA : B = A
        · subst hBA; simp [hN_diag B]
        · rw [hN_off A B (Ne.symm hBA)]
          by_cases hadj : (disjGraph H).Adj A.1 B.1
          · simp only [hBA, hadj, ↓reduceIte, zero_add]; ring
          · simp [hBA, hadj]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]; simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ _A : C.supp, (1 : ℝ)) = (k : ℝ) := by simp [k]
    rw [h1]
    suffices hcmp : ∑ A : C.supp, ∑ B : C.supp,
          (if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0) ≤ S1 / ((r : ℝ) - 1) by
      linarith
    dsimp only [S1]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun B _ => ?_
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]
      have hmul : (r : ℝ) - 1 ≤ Real.sqrt (dvec A) * Real.sqrt (dvec B) := by
        calc (r : ℝ) - 1 = Real.sqrt ((r : ℝ) - 1) * Real.sqrt ((r : ℝ) - 1) :=
              (Real.mul_self_sqrt (le_of_lt hrm1_pos)).symm
          _ ≤ Real.sqrt (dvec A) * Real.sqrt (dvec B) :=
              mul_le_mul (Real.sqrt_le_sqrt (hd_ge A)) (Real.sqrt_le_sqrt (hd_ge B))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hposAB : 0 < Real.sqrt (dvec A) * Real.sqrt (dvec B) :=
        mul_pos (Real.sqrt_pos.mpr (hd_pos A)) (Real.sqrt_pos.mpr (hd_pos B))
      have hdinv_le : dinv A * dinv B ≤ 1 / ((r : ℝ) - 1) := by
        dsimp only [dinv]
        rw [← mul_inv, one_div, inv_le_inv₀ hposAB hrm1_pos]
        exact hmul
      have hnn : 0 ≤ dinv A * dinv B := mul_nonneg (le_of_lt (hdinv_pos A)) (le_of_lt (hdinv_pos B))
      have hsq_eq : dinv A ^ 2 * dinv B ^ 2 = (dinv A * dinv B) * (dinv A * dinv B) := by ring
      rw [hsq_eq]
      calc (dinv A * dinv B) * (dinv A * dinv B)
          ≤ (dinv A * dinv B) * (1 / ((r : ℝ) - 1)) := mul_le_mul_of_nonneg_left hdinv_le hnn
        _ = dinv A * dinv B / ((r : ℝ) - 1) := by ring
    · simp [hadj]
  have htrN2_k : (N * N).trace ≤ (k : ℝ) * (r : ℝ) / ((r : ℝ) - 1) := by
    have hdiv : S1 / ((r : ℝ) - 1) ≤ (k : ℝ) / ((r : ℝ) - 1) :=
      div_le_div_of_nonneg_right hS1_le (le_of_lt hrm1_pos)
    have hadd : (k : ℝ) + (k : ℝ) / ((r : ℝ) - 1) = (k : ℝ) * (r : ℝ) / ((r : ℝ) - 1) := by
      field_simp [ne_of_gt hrm1_pos]; ring
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := PosSet) (f := hN_herm.eigenvalues)
  rw [hsum_pos, hsum_sq_pos, ← hrank_eq] at hcs
  have hcs2 : (k : ℝ) ^ 2 ≤ ((sMatComp H C).rank : ℝ) * ((k : ℝ) * (r : ℝ) / ((r : ℝ) - 1)) :=
    hcs.trans (mul_le_mul_of_nonneg_left htrN2_k (Nat.cast_nonneg _))
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hrat : (k : ℝ) * ((r : ℝ) - 1) ≤ ((sMatComp H C).rank : ℝ) * (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcs2 (le_of_lt hrm1_pos)
    have hrhs : ((sMatComp H C).rank : ℝ) * ((k : ℝ) * (r : ℝ) / ((r : ℝ) - 1)) * ((r : ℝ) - 1) =
        (k : ℝ) * (((sMatComp H C).rank : ℝ) * (r : ℝ)) := by
      field_simp [ne_of_gt hrm1_pos]
    rw [hrhs] at hmul
    have hlhs : (k : ℝ) ^ 2 * ((r : ℝ) - 1) = (k : ℝ) * ((k : ℝ) * ((r : ℝ) - 1)) := by ring
    rw [hlhs] at hmul
    exact le_of_mul_le_mul_left hmul hkR_pos
  have hnat_ineq : k * (r - 1) ≤ (sMatComp H C).rank * r := by
    have h1 : (((k * (r - 1) : ℕ) : ℝ)) ≤ (((sMatComp H C).rank * r : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, Nat.cast_mul]
      exact hrat
    exact_mod_cast h1
  have h12 : k ≤ 2 * (sMatComp H C).rank := by
    have h1 : r ≤ 2 * (r - 1) := by omega
    have h2 : k * r ≤ (2 * (sMatComp H C).rank) * r := by
      calc k * r ≤ k * (2 * (r - 1)) := Nat.mul_le_mul_left k h1
        _ = 2 * (k * (r - 1)) := by ring
        _ ≤ 2 * ((sMatComp H C).rank * r) := Nat.mul_le_mul_left 2 hnat_ineq
        _ = (2 * (sMatComp H C).rank) * r := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  change k + (if Odd k then 1 else 0) ≤ 2 * (sMatComp H C).rank
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]
    rcases hodd with ⟨t, ht⟩
    omega
  · simp only [hodd, ↓reduceIte, add_zero]
    omega

/-- Block-diagonal rank inequality: `∑ C, rank(S[C]) ≤ rank(S_H)`. -/
lemma sum_comp_rank_le_sMat_rank {n : ℕ} (H : Finset (Finset (Fin n))) :
    ∑ C : (disjGraph H).ConnectedComponent, (sMatComp H C).rank ≤ (sMat H).rank := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  let res : LinearMap.ker (Matrix.mulVecLin (sMat H)) →ₗ[ℝ]
      (∀ C : Comp, LinearMap.ker (Matrix.mulVecLin (sMatComp H C))) := {
    toFun := fun x C =>
      ⟨fun e => x.1 e.1, by
        ext e
        have hrow := congrFun x.2 e.1
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
          sMatComp, Matrix.of_apply] at hrow ⊢
        rw [← hrow]; symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun B : V => B ∈ C.supp) Finset.univ)]
        · refine Finset.sum_bij (fun B hB => (⟨B, (Finset.mem_filter.mp hB).2⟩ : C.supp))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun e' _ => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e'.1, e'.2⟩, rfl⟩)
            (fun _ _ => rfl)
        · intro B _ hB
          have hdiff : (disjGraph H).connectedComponentMk e.1 ≠ (disjGraph H).connectedComponentMk B := by
            intro hEq
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2
            exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B,
              (SimpleGraph.ConnectedComponent.mem_supp_iff C B).mpr (hEq.symm.trans h1)⟩)
          rw [sMat_eq_zero_of_diff_comp H hdiff, zero_mul]⟩
    map_add' := fun _ _ => by funext C; apply Subtype.ext; ext e; rfl
    map_smul' := fun _ _ => by funext C; apply Subtype.ext; ext e; rfl
  }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext; ext A
    let C := (disjGraph H).connectedComponentMk A
    have hC := congrFun hx C
    exact congrFun (congrArg Subtype.val hC)
      ⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr rfl⟩
  have hker_le : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (sMat H))) ≤
      ∑ C : Comp, Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (sMatComp H C))) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hres_inj
    rwa [Module.finrank_pi_fintype] at h1
  have hcard_split : ∑ C : Comp, Fintype.card C.supp = H.card := by
    have h1 : ∀ C : Comp, Fintype.card C.supp =
        ((Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C)).card := by
      intro C
      refine Finset.card_bij (fun (e : C.supp) _ => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,
          (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr
          (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
    simp_rw [h1]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset Comp)) (f := (disjGraph H).connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
    rw [hV] at hfib
    exact hfib.symm
  have hfn_H : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (sMat H))) +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (sMat H))) = H.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (sMat H))
    have hdimV : Module.finrank ℝ ({A : Finset (Fin n) // A ∈ H} → ℝ) = H.card := by simp
    omega
  have hfn_sum : ∑ C : Comp, (sMatComp H C).rank +
      ∑ C : Comp, Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (sMatComp H C))) = H.card := by
    rw [← Finset.sum_add_distrib, ← hcard_split]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hfn_C := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (sMatComp H C))
    simpa [Matrix.rank] using hfn_C
  change ∑ C : Comp, (sMatComp H C).rank ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (sMat H)))
  omega

/-- Unconditional (`htri`-free) Case B Refutation: if every component `C` of `disjGraph H` has
`sMatComp H C` PSD, then `H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n`. -/
theorem caseB_bound {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hall_psd : ∀ (C : (disjGraph H).ConnectedComponent) (v : C.supp → ℝ),
      0 ≤ dotProduct v (sMatComp H C *ᵥ v)) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  have hsMat_psd : ∀ x : V → ℝ, 0 ≤ dotProduct x (sMat H *ᵥ x) := by
    intro x
    rw [sMat_quad_split H x]
    exact Finset.sum_nonneg fun C _ => hall_psd C _
  have hker_sub : LinearMap.ker (Matrix.mulVecLin (gramMat H)) ≤
      LinearMap.ker (Matrix.mulVecLin (sMat H)) := by
    intro x hx
    change sMat H *ᵥ x = 0
    have hgx : gramMat H *ᵥ x = 0 := hx
    have hq0 : dotProduct x (gramMat H *ᵥ x) = 0 := by rw [hgx, dotProduct_zero]
    rw [dotProduct_gramMat_eq H hlin x] at hq0
    have hs0 : dotProduct x (sMat H *ᵥ x) = 0 := by
      have h1 : 0 ≤ (∑ A : V, x A) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ dotProduct x (sMat H *ᵥ x) := hsMat_psd x
      linarith
    exact psd_mulVec_eq_zero_of_quad_eq_zero (sMat_isHermitian H) hsMat_psd hs0
  have hsMat_rank_le : (sMat H).rank ≤ n := by
    have hker_le := Submodule.finrank_mono hker_sub
    have hfn_S := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (sMat H))
    have hfn_G := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (gramMat H))
    have hG_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (gramMat H))) ≤ n :=
      gramMat_rank_le H
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (sMat H))) ≤ n
    omega
  have hcard_split : H.card = ∑ C : Comp, Fintype.card C.supp := by
    have h1 : ∀ C : Comp, Fintype.card C.supp =
        ((Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C)).card := by
      intro C
      refine Finset.card_bij (fun (e : C.supp) _ => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,
          (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr
          (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
    simp_rw [h1]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset Comp)) (f := (disjGraph H).connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
    rw [hV] at hfib
    exact hfib
  have hodd_split : (disjGraph H).oddComponents.ncard =
      ∑ C : Comp, if Odd (Fintype.card C.supp) then 1 else 0 := by
    have hset : (disjGraph H).oddComponents =
        ((Finset.univ.filter (fun C : Comp => Odd (Fintype.card C.supp)) : Finset Comp) : Set Comp) := by
      ext C
      simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hnc : C.supp.ncard = Fintype.card C.supp := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hnc]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  calc H.card + (disjGraph H).oddComponents.ncard
      = ∑ C : Comp, Fintype.card C.supp + ∑ C : Comp, (if Odd (Fintype.card C.supp) then 1 else 0) := by
          rw [hcard_split, hodd_split]
    _ = ∑ C : Comp, (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0) :=
          (Finset.sum_add_distrib).symm
    _ ≤ ∑ C : Comp, 2 * (sMatComp H C).rank :=
          Finset.sum_le_sum fun C _ => caseB_comp_rank_bound H hr hsize C (hall_psd C)
    _ = 2 * ∑ C : Comp, (sMatComp H C).rank := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (sMat H).rank := Nat.mul_le_mul_left 2 (sum_comp_rank_le_sMat_rank H)
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 hsMat_rank_le

/- ## Section 5: Upgraded Arbitrary-`rho` Case A Spectral Analysis -/

lemma caseA_other_comp_posDef {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v (sMatComp H Cstar *ᵥ v) < 0) :
    ∀ C : (disjGraph H).ConnectedComponent, C ≠ Cstar →
      ∀ w : C.supp → ℝ, w ≠ 0 → 0 < dotProduct w (sMatComp H C *ᵥ w) := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  obtain ⟨v0, hv0⟩ := hneg
  let u0 : Cstar.supp → ℝ := fun e => |v0 e|
  have hu0_neg : dotProduct u0 (sMatComp H Cstar *ᵥ u0) < 0 :=
    lt_of_le_of_lt (sMatComp_quad_abs_le H Cstar v0) hv0
  have hu0_sum_pos : 0 < ∑ e : Cstar.supp, u0 e := by
    have hne0 : ∃ e : Cstar.supp, 0 < u0 e := by
      by_contra hall; push Not at hall
      have h0 : u0 = 0 := funext fun e => le_antisymm (hall e) (abs_nonneg _)
      rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hu0_neg
      linarith
    exact Finset.sum_pos' (fun e _ => abs_nonneg _) ⟨hne0.choose, Finset.mem_univ _, hne0.choose_spec⟩
  intro C hCne w hw_ne
  by_contra hle; push Not at hle
  let y : C.supp → ℝ := fun e => |w e|
  have hy_le : dotProduct y (sMatComp H C *ᵥ y) ≤ 0 := (sMatComp_quad_abs_le H C w).trans hle
  have hy_sum_pos : 0 < ∑ e : C.supp, y e := by
    obtain ⟨e, he⟩ : ∃ e : C.supp, w e ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    exact Finset.sum_pos' (fun e' _ => abs_nonneg _) ⟨e, Finset.mem_univ _, abs_pos.mpr he⟩
  let su : ℝ := ∑ e : Cstar.supp, u0 e
  let sy : ℝ := ∑ e : C.supp, y e
  let z : V → ℝ := fun A =>
    if h1 : A ∈ Cstar.supp then sy * u0 ⟨A, h1⟩
    else if h2 : A ∈ C.supp then -(su * y ⟨A, h2⟩)
    else 0
  have hdisj_CC : ∀ A : V, A ∈ Cstar.supp → A ∉ C.supp := by
    intro A h1 h2
    exact hCne (((SimpleGraph.ConnectedComponent.mem_supp_iff C A).mp h2).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar A).mp h1))
  have hsum_fiber : ∀ (D : Comp) (f : V → ℝ),
      ∑ A ∈ Finset.univ.filter (fun A : V => (disjGraph H).connectedComponentMk A = D), f A =
        ∑ e : D.supp, f e.1 := by
    intro D f
    refine Finset.sum_bij (fun A hA => (⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff D A).mpr
      (Finset.mem_filter.mp hA).2⟩ : D.supp))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1,
        (SimpleGraph.ConnectedComponent.mem_supp_iff D e.1).mp e.2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hz_sum : ∑ A : V, z A = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := (disjGraph H).connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.sum_subset (Finset.subset_univ ({Cstar, C} : Finset Comp))]
    · rw [Finset.sum_pair hCne.symm, hsum_fiber Cstar z, hsum_fiber C z]
      have h1 : ∑ e : Cstar.supp, z e.1 = sy * su := by
        have hze : ∀ e : Cstar.supp, z e.1 = sy * u0 e := fun e => dif_pos e.2
        simp_rw [hze]; rw [← Finset.mul_sum]
      have h2 : ∑ e : C.supp, z e.1 = -(su * sy) := by
        have hze : ∀ e : C.supp, z e.1 = -(su * y e) := fun e => by
          have hnot : e.1 ∉ Cstar.supp := fun h => hdisj_CC e.1 h e.2
          dsimp only [z]; rw [dif_neg hnot, dif_pos e.2]
        simp_rw [hze]; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [h1, h2]; ring
    · intro D _ hD
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hD
      rw [hsum_fiber D z]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hAD := (SimpleGraph.ConnectedComponent.mem_supp_iff D e.1).mp e.2
      have h1' : e.1 ∉ Cstar.supp := fun h => hD.1 (hAD.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar e.1).mp h))
      have h2' : e.1 ∉ C.supp := fun h => hD.2 (hAD.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp h))
      dsimp only [z]; rw [dif_neg h1', dif_neg h2']
  have hz_quad : dotProduct z (sMat H *ᵥ z) < 0 := by
    rw [sMat_quad_split H z]
    rw [← Finset.sum_subset (Finset.subset_univ ({Cstar, C} : Finset Comp))]
    · rw [Finset.sum_pair hCne.symm]
      have hz1 : (fun e : Cstar.supp => z e.1) = sy • u0 := funext fun e => dif_pos e.2
      have hz2 : (fun e : C.supp => z e.1) = (-su) • y := funext fun e => by
        have hnot : e.1 ∉ Cstar.supp := fun h => hdisj_CC e.1 h e.2
        dsimp only [z]; rw [dif_neg hnot, dif_pos e.2]; simp
      rw [hz1, hz2, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hterm1 : sy * (sy * dotProduct u0 (sMatComp H Cstar *ᵥ u0)) < 0 :=
        mul_neg_of_pos_of_neg hy_sum_pos (mul_neg_of_pos_of_neg hy_sum_pos hu0_neg)
      have hterm2 : (-su) * ((-su) * dotProduct y (sMatComp H C *ᵥ y)) ≤ 0 := by
        have : (-su) * ((-su) * dotProduct y (sMatComp H C *ᵥ y)) =
            su ^ 2 * dotProduct y (sMatComp H C *ᵥ y) := by ring
        rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy_le
      linarith
    · intro D _ hD
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hD
      have hzD : (fun e : D.supp => z e.1) = 0 := funext fun e => by
        have hAD := (SimpleGraph.ConnectedComponent.mem_supp_iff D e.1).mp e.2
        have h1' : e.1 ∉ Cstar.supp := fun h => hD.1 (hAD.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar e.1).mp h))
        have h2' : e.1 ∉ C.supp := fun h => hD.2 (hAD.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp h))
        dsimp only [z]; rw [dif_neg h1', dif_neg h2']; rfl
      rw [hzD, Matrix.mulVec_zero, dotProduct_zero]
  have hge0 := gramMat_psd H z
  rw [dotProduct_gramMat_eq H hlin z, hz_sum] at hge0
  linarith

lemma caseA_rank_bound {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hother_pos : ∀ C : (disjGraph H).ConnectedComponent, C ≠ Cstar →
      ∀ w : C.supp → ℝ, w ≠ 0 → 0 < dotProduct w (sMatComp H C *ᵥ w)) :
    (sMatComp H Cstar).rank + (H.card - Fintype.card Cstar.supp) ≤ n + 1 := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let k : ℕ := Fintype.card Cstar.supp
  have hk_le : k ≤ H.card := by
    have h1 : k = (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card := by
      refine Finset.card_bij (fun (e : Cstar.supp) _ => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
    rw [h1]
    calc (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card
        ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
      _ = H.card := by simp [V]
  have hker_zero_out : ∀ x : V → ℝ, sMat H *ᵥ x = 0 → ∀ A : V, A ∉ Cstar.supp → x A = 0 := by
    intro x hx A hA
    let C := (disjGraph H).connectedComponentMk A
    have hCne : C ≠ Cstar := fun hEq => hA ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar A).mpr hEq)
    have hCx : sMatComp H C *ᵥ (fun e : C.supp => x e.1) = 0 := by
      ext e
      have hrow := congrFun hx e.1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, sMatComp, Matrix.of_apply] at hrow ⊢
      rw [← hrow]; symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun B : V => B ∈ C.supp) Finset.univ)]
      · refine Finset.sum_bij (fun B hB => (⟨B, (Finset.mem_filter.mp hB).2⟩ : C.supp))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e' _ => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e'.1, e'.2⟩, rfl⟩)
          (fun _ _ => rfl)
      · intro B _ hB
        have hdiff : (disjGraph H).connectedComponentMk e.1 ≠ (disjGraph H).connectedComponentMk B := by
          intro hEq
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2
          exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B,
            (SimpleGraph.ConnectedComponent.mem_supp_iff C B).mpr (hEq.symm.trans h1)⟩)
        rw [sMat_eq_zero_of_diff_comp H hdiff, zero_mul]
    have hzero : (fun e : C.supp => x e.1) = 0 := by
      by_contra hne
      have hpos := hother_pos C hCne (fun e : C.supp => x e.1) hne
      rw [hCx, dotProduct_zero] at hpos
      linarith
    exact congrFun hzero ⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr rfl⟩
  let res : LinearMap.ker (Matrix.mulVecLin (sMat H)) →ₗ[ℝ]
      LinearMap.ker (Matrix.mulVecLin (sMatComp H Cstar)) := {
    toFun := fun x => ⟨fun e => x.1 e.1, by
      ext e
      have hrow := congrFun x.2 e.1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, sMatComp, Matrix.of_apply] at hrow ⊢
      rw [← hrow]; symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun B : V => B ∈ Cstar.supp) Finset.univ)]
      · refine Finset.sum_bij (fun B hB => (⟨B, (Finset.mem_filter.mp hB).2⟩ : Cstar.supp))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e' _ => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e'.1, e'.2⟩, rfl⟩)
          (fun _ _ => rfl)
      · intro B _ hB
        have hdiff : (disjGraph H).connectedComponentMk e.1 ≠ (disjGraph H).connectedComponentMk B := by
          intro hEq
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar e.1).mp e.2
          exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B,
            (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar B).mpr (hEq.symm.trans h1)⟩)
        rw [sMat_eq_zero_of_diff_comp H hdiff, zero_mul]⟩
    map_add' := fun _ _ => by ext e; rfl
    map_smul' := fun _ _ => by ext e; rfl
  }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext; ext A
    by_cases hA : A ∈ Cstar.supp
    · exact congrFun (congrArg Subtype.val hx) ⟨A, hA⟩
    · exact hker_zero_out x.1 x.2 A hA
  have hker_le : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (sMat H))) ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (sMatComp H Cstar))) :=
    LinearMap.finrank_le_finrank_of_injective hres_inj
  have hfn_H := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (sMat H))
  have hfn_C := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (sMatComp H Cstar))
  have hdimV : Module.finrank ℝ (V → ℝ) = H.card := by simp [V]
  have hdimC : Module.finrank ℝ (Cstar.supp → ℝ) = k := by simp [k]
  rw [hdimV] at hfn_H
  rw [hdimC] at hfn_C
  have hrank_S_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (sMat H))) ≤ n + 1 := by
    let S_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin (sMat H))
    let G_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin (gramMat H))
    let J_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin (allOnesMat {A // A ∈ H}))
    have hsEq : Matrix.mulVecLin (sMat H) =
        Matrix.mulVecLin (gramMat H) - Matrix.mulVecLin (allOnesMat {A // A ∈ H}) := by
      refine LinearMap.ext fun x => funext fun A => ?_
      have h := congrFun (congrArg (fun M => M *ᵥ x) (gramMat_eq_allOnes_add_sMat H hlin)) A
      simp only [Matrix.add_mulVec, Pi.add_apply] at h
      simp only [LinearMap.sub_apply, Matrix.mulVecLin_apply, Pi.sub_apply]
      linarith
    have hsub : S_rg ≤ G_rg ⊔ J_rg := by
      rintro _ ⟨x, rfl⟩
      rw [hsEq, LinearMap.sub_apply]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
    have hrg_G : Module.finrank ℝ G_rg ≤ n := gramMat_rank_le H
    have hrg_J : Module.finrank ℝ J_rg ≤ 1 := by
      let f1 : ℝ →ₗ[ℝ] ({A // A ∈ H} → ℝ) := {
        toFun := fun c _ => c
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      have hle1 : J_rg ≤ LinearMap.range f1 := by
        rintro _ ⟨x, rfl⟩
        refine ⟨∑ B : {A // A ∈ H}, x B, ?_⟩
        ext A; simp [f1, allOnesMat, Matrix.mulVec, dotProduct]
      calc Module.finrank ℝ J_rg
          ≤ Module.finrank ℝ (LinearMap.range f1) := Submodule.finrank_mono hle1
        _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le f1
        _ = 1 := Module.finrank_self ℝ
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq G_rg J_rg
    have hmono : Module.finrank ℝ S_rg ≤ Module.finrank ℝ (G_rg ⊔ J_rg : Submodule ℝ ({A // A ∈ H} → ℝ)) :=
      Submodule.finrank_mono hsub
    change Module.finrank ℝ S_rg ≤ n + 1
    omega
  change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (sMatComp H Cstar))) + (H.card - k) ≤ n + 1
  omega

/-- Key edge-size lower bound: every disjoint edge `A, B` inside `Cstar` must be met by all
`R = H.card - |Cstar|` blocks outside `Cstar`, so linearity forces `R ≤ A.card * B.card`. -/
lemma adj_card_mul_ge_outside {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    {A B : Cstar.supp} (hadj : (disjGraph H).Adj A.1 B.1) :
    H.card - Fintype.card Cstar.supp ≤ A.1.1.card * B.1.1.card := by
  let V := {X : Finset (Fin n) // X ∈ H}
  let Rfin : Finset V := Finset.univ.filter (fun E : V => E ∉ Cstar.supp)
  have hRcard : Rfin.card = H.card - Fintype.card Cstar.supp := by
    have hCfin : (Finset.univ.filter (fun E : V => E ∈ Cstar.supp)).card = Fintype.card Cstar.supp := by
      refine Finset.card_bij (fun E hE => (⟨E, (Finset.mem_filter.mp hE).2⟩ : Cstar.supp))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun E : V => E ∈ Cstar.supp)
    have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
    rw [hCfin, hV] at hpart
    have hR_eq : (Finset.univ.filter (fun E : V => ¬ E ∈ Cstar.supp)).card = Rfin.card := rfl
    rw [hR_eq] at hpart
    omega
  rw [← hRcard]
  have hmeet : ∀ E ∈ Rfin, (E.1 ∩ A.1.1).Nonempty ∧ (E.1 ∩ B.1.1).Nonempty := by
    intro E hE
    have hEnot : E ∉ Cstar.supp := (Finset.mem_filter.mp hE).2
    have hnot_adj : ∀ X : Cstar.supp, (E.1 ∩ X.1.1).Nonempty := by
      intro X
      have hne : E ≠ X.1 := fun h => hEnot (h ▸ X.2)
      have hnadj : ¬ (disjGraph H).Adj E X.1 := by
        intro h
        have hr1 := SimpleGraph.ConnectedComponent.eq.mpr h.reachable
        have hr2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar X.1).mp X.2
        exact hEnot ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar E).mpr (hr1.trans hr2))
      by_contra hnot
      have hdisj : Disjoint E.1 X.1.1 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      exact hnadj ⟨hne, hdisj⟩
    exact ⟨hnot_adj A, hnot_adj B⟩
  have hpair : ∀ E ∈ Rfin, ∃ p : Fin n × Fin n, p ∈ A.1.1 ×ˢ B.1.1 ∧ p.1 ∈ E.1 ∧ p.2 ∈ E.1 := by
    intro E hE
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hmeet E hE
    exact ⟨(a, b), Finset.mem_product.mpr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2⟩,
      (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩
  by_cases hR0 : Rfin.card = 0
  · omega
  · obtain ⟨E0, hE0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hR0)
    obtain ⟨p0, hp0, _, _⟩ := hpair E0 hE0
    let phi : V → Fin n × Fin n := fun E => if h : E ∈ Rfin then (hpair E h).choose else p0
    have hle : Rfin.card ≤ (A.1.1 ×ˢ B.1.1).card := by
      refine Finset.card_le_card_of_injOn phi ?_ ?_
      · intro E hE
        simp only [Finset.mem_coe] at hE ⊢
        simp only [phi, dif_pos hE]
        exact (hpair E hE).choose_spec.1
      · intro E₁ hE₁ E₂ hE₂ hEq
        simp only [Finset.mem_coe] at hE₁ hE₂
        simp only [phi, dif_pos hE₁, dif_pos hE₂] at hEq
        set p₁ := (hpair E₁ hE₁).choose
        have hp₁ := (hpair E₁ hE₁).choose_spec
        have hp₂ := (hpair E₂ hE₂).choose_spec
        rw [← hEq] at hp₂
        have hne12 : p₁.1 ≠ p₁.2 := by
          intro heq
          have ha : p₁.1 ∈ A.1.1 := (Finset.mem_product.mp hp₁.1).1
          have hb : p₁.1 ∈ B.1.1 := heq ▸ (Finset.mem_product.mp hp₁.1).2
          exact Finset.disjoint_left.mp hadj.2 ha hb
        by_contra hEne
        have hval_ne : E₁.1 ≠ E₂.1 := fun h => hEne (Subtype.ext h)
        have hsub : ({p₁.1, p₁.2} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp₁.2.1, hp₂.2.1⟩
          · exact Finset.mem_inter.mpr ⟨hp₁.2.2, hp₂.2.2⟩
        have h2 : 2 ≤ (E₁.1 ∩ E₂.1).card := by
          have hp2 : ({p₁.1, p₁.2} : Finset (Fin n)).card = 2 := Finset.card_pair hne12
          exact hp2 ▸ Finset.card_le_card hsub
        have := hlin E₁.1 E₁.2 E₂.1 E₂.2 hval_ne
        omega
    simpa [Finset.card_product] using hle

/-- Pure real-algebraic complete-the-square core for arbitrary `rho > 0`. -/
private lemma spectral_cts_algebra_rho (k p rho eta X : ℝ) (hrho : 0 < rho) (hk : 0 < k) (hp : 0 < p)
    (hcs : (k + eta) ^ 2 ≤ p * (k + X / rho ^ 2 - eta ^ 2))
    (hX : X ≤ k * rho + k * (rho * eta)) :
    4 * rho * (rho + 1) * (k - p - 1) ≤ k * p := by
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho
  let mu : ℝ := rho * eta
  have hmain : (k * rho + mu) ^ 2 ≤ p * (k * rho ^ 2 + X - mu ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg rho)
    have hlhs : rho ^ 2 * (k + eta) ^ 2 = (k * rho + mu) ^ 2 := by dsimp only [mu]; ring
    have hrhs : rho ^ 2 * (p * (k + X / rho ^ 2 - eta ^ 2)) =
        p * (k * rho ^ 2 + X - mu ^ 2) := by
      dsimp only [mu]; field_simp [hrho_ne]
    rwa [hlhs, hrhs] at h1
  have hchain : (k * rho + mu) ^ 2 ≤ p * (k * rho ^ 2 + (k * rho + k * mu) - mu ^ 2) :=
    hmain.trans (mul_le_mul_of_nonneg_left (by dsimp only [mu]; linarith) (le_of_lt hp))
  have hcts :
      (2 * (p + 1) * mu - k * (p - 2 * rho)) ^ 2 +
      k * p * (4 * rho * (rho + 1) * (k - p - 1) - k * p) =
      4 * (p + 1) * ((k * rho + mu) ^ 2 -
        p * (k * rho ^ 2 + (k * rho + k * mu) - mu ^ 2)) := by ring
  have hsq_nn : 0 ≤ (2 * (p + 1) * mu - k * (p - 2 * rho)) ^ 2 := sq_nonneg _
  have hrhs_le0 : 4 * (p + 1) * ((k * rho + mu) ^ 2 -
      p * (k * rho ^ 2 + (k * rho + k * mu) - mu ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hprod_le0 : k * p * (4 * rho * (rho + 1) * (k - p - 1) - k * p) ≤ 0 := by linarith
  by_contra hgt; push Not at hgt
  have : 0 < k * p * (4 * rho * (rho + 1) * (k - p - 1) - k * p) :=
    mul_pos (mul_pos hk hp) (by linarith)
  linarith

/-- Upgraded Case A spectral inequality for ANY `rho > 0` satisfying
`rho ^ 2 ≤ (|A| - 1) * (|B| - 1)` on every edge `A ~ B` of `Cstar`. -/
lemma caseA_spectral_ineq_rho {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v (sMatComp H Cstar *ᵥ v) < 0)
    (rho : ℝ) (hrho_pos : 0 < rho)
    (hrho_edge : ∀ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 →
      rho ^ 2 ≤ ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) :
    let k := Fintype.card Cstar.supp
    let Rcard := H.card - k
    Rcard < n ∧
      4 * rho * (rho + 1) * ((k : ℝ) - ((n : ℝ) - (Rcard : ℝ)) - 1) ≤
        (k : ℝ) * ((n : ℝ) - (Rcard : ℝ)) ∧
      rho ^ 2 * (k : ℝ) * ((k : ℝ) - ((n : ℝ) - (Rcard : ℝ))) <
        (∑ A : Cstar.supp, ∑ B : Cstar.supp,
          if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * ((n : ℝ) - (Rcard : ℝ)) := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let k : ℕ := Fintype.card Cstar.supp
  let Rcard : ℕ := H.card - k
  have hother_pos := caseA_other_comp_posDef H hlin Cstar hneg
  have hrank_Scomp_le : (sMatComp H Cstar).rank + Rcard ≤ n + 1 :=
    caseA_rank_bound H hlin Cstar hother_pos
  let dvec : Cstar.supp → ℝ := fun e => (e.1.1.card : ℝ) - 1
  have hd_pos : ∀ e : Cstar.supp, 0 < dvec e := by
    intro e
    have hr3 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hge : (r : ℝ) ≤ (e.1.1.card : ℝ) := by exact_mod_cast hsize e.1.1 e.1.2
    dsimp only [dvec]; linarith
  let dinv : Cstar.supp → ℝ := fun e => (Real.sqrt (dvec e))⁻¹
  have hdinv_pos : ∀ e : Cstar.supp, 0 < dinv e := fun e => inv_pos.mpr (Real.sqrt_pos.mpr (hd_pos e))
  let Dinv : Matrix Cstar.supp Cstar.supp ℝ := Matrix.diagonal dinv
  let N : Matrix Cstar.supp Cstar.supp ℝ := Dinv * sMatComp H Cstar * Dinv
  have hN_apply : ∀ A B : Cstar.supp, N A B = dinv A * sMatComp H Cstar A B * dinv B := by
    intro A B; simp [N, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hN_diag : ∀ A : Cstar.supp, N A A = 1 := by
    intro A
    rw [hN_apply]
    have hdiagS : sMatComp H Cstar A A = dvec A := by simp [sMatComp, sMat, dvec]
    rw [hdiagS]
    have hne : Real.sqrt (dvec A) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos A))
    have hsq : Real.sqrt (dvec A) * Real.sqrt (dvec A) = dvec A := Real.mul_self_sqrt (le_of_lt (hd_pos A))
    calc (Real.sqrt (dvec A))⁻¹ * dvec A * (Real.sqrt (dvec A))⁻¹
        = (Real.sqrt (dvec A))⁻¹ * (Real.sqrt (dvec A) * Real.sqrt (dvec A)) * (Real.sqrt (dvec A))⁻¹ := by
            rw [hsq]
      _ = ((Real.sqrt (dvec A))⁻¹ * Real.sqrt (dvec A)) * (Real.sqrt (dvec A) * (Real.sqrt (dvec A))⁻¹) := by
            ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, one_mul]
  have hN_off : ∀ A B : Cstar.supp, A ≠ B →
      N A B = if (disjGraph H).Adj A.1 B.1 then -(dinv A * dinv B) else 0 := by
    intro A B hne
    rw [hN_apply]
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    simp only [sMatComp, sMat, Matrix.of_apply, hne1, ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]; ring
    · simp [hadj]
  have hN_herm : N.IsHermitian := by
    ext A B
    simp only [Matrix.conjTranspose_apply, star_trivial, hN_apply]
    have hS : sMatComp H Cstar B A = sMatComp H Cstar A B := by
      have h := congrFun (congrFun (sMatComp_isHermitian H Cstar) A) B
      simpa [Matrix.conjTranspose_apply] using h
    rw [hS]; ring
  have hN_rank : N.rank = (sMatComp H Cstar).rank := by
    let Dpos : Matrix Cstar.supp Cstar.supp ℝ := Matrix.diagonal (fun e => Real.sqrt (dvec e))
    have hDmul : Dinv * Dpos = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext A B
      by_cases hAB : A = B
      · subst hAB; simp [dinv, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos A)))]
      · simp [hAB]
    have hDmul' : Dpos * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext A B
      by_cases hAB : A = B
      · subst hAB; simp [dinv, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos A)))]
      · simp [hAB]
    have hle1 : N.rank ≤ (sMatComp H Cstar).rank := by
      have hNdef : N = Dinv * (sMatComp H Cstar * Dinv) := Matrix.mul_assoc _ _ _
      rw [hNdef]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    have hle2 : (sMatComp H Cstar).rank ≤ N.rank := by
      have hrec : Dpos * (N * Dpos) = sMatComp H Cstar := by
        calc Dpos * (N * Dpos)
            = (Dpos * Dinv) * sMatComp H Cstar * (Dinv * Dpos) := by
                dsimp only [N]; simp only [Matrix.mul_assoc]
          _ = sMatComp H Cstar := by rw [hDmul', hDmul, Matrix.one_mul, Matrix.mul_one]
      rw [← hrec]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    exact le_antisymm hle1 hle2
  obtain ⟨hquad_N, htrN2⟩ := hermitian_spectral_identities hN_herm
  obtain ⟨v0, hv0⟩ := hneg
  have hex_neg : ∃ i₀ : Cstar.supp, hN_herm.eigenvalues i₀ < 0 := by
    by_contra hall; push Not at hall
    let x0 : Cstar.supp → ℝ := fun e => Real.sqrt (dvec e) * v0 e
    have hDinv_x0 : Dinv *ᵥ x0 = v0 := by
      ext e; simp only [Dinv, Matrix.mulVec_diagonal, dinv, x0]
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd_pos e))), one_mul]
    have hquad_neg : dotProduct x0 (N *ᵥ x0) < 0 := by
      have hNmul : N *ᵥ x0 = Dinv *ᵥ (sMatComp H Cstar *ᵥ v0) := by
        calc N *ᵥ x0 = (Dinv * (sMatComp H Cstar * Dinv)) *ᵥ x0 := by dsimp only [N]; rw [Matrix.mul_assoc]
          _ = Dinv *ᵥ ((sMatComp H Cstar * Dinv) *ᵥ x0) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Dinv *ᵥ (sMatComp H Cstar *ᵥ v0) := by rw [← Matrix.mulVec_mulVec, hDinv_x0]
      have hxv : x0 ᵥ* Dinv = v0 := by
        rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]; exact hDinv_x0
      calc dotProduct x0 (N *ᵥ x0)
          = dotProduct x0 (Dinv *ᵥ (sMatComp H Cstar *ᵥ v0)) := by rw [hNmul]
        _ = dotProduct (x0 ᵥ* Dinv) (sMatComp H Cstar *ᵥ v0) := Matrix.dotProduct_mulVec x0 Dinv _
        _ = dotProduct v0 (sMatComp H Cstar *ᵥ v0) := by rw [hxv]
        _ < 0 := hv0
    have hquad_nn : 0 ≤ dotProduct x0 (N *ᵥ x0) := by
      rw [(hquad_N x0).2]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hall i) (sq_nonneg _)
    linarith
  obtain ⟨i₀, hi₀_neg⟩ := hex_neg
  have hN_rank1_psd : ∀ x : Cstar.supp → ℝ, 0 ≤ (dotProduct dinv x) ^ 2 + dotProduct x (N *ᵥ x) := by
    intro x
    let w : V → ℝ := fun A => if h : A ∈ Cstar.supp then dinv ⟨A, h⟩ * x ⟨A, h⟩ else 0
    have hw_sum : ∑ A : V, w A = dotProduct dinv x := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun A : V => A ∈ Cstar.supp) Finset.univ)]
      · refine Finset.sum_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : Cstar.supp))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
          (fun A hA => dif_pos (Finset.mem_filter.mp hA).2)
      · intro A _ hA
        have hnot : A ∉ Cstar.supp := fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
        exact dif_neg hnot
    have hw_quad : dotProduct w (sMat H *ᵥ w) = dotProduct x (N *ᵥ x) := by
      rw [sMat_quad_split H w, Finset.sum_eq_single Cstar]
      · have hwC : (fun e : Cstar.supp => w e.1) = Dinv *ᵥ x := funext fun e => by
          dsimp only [w]; rw [dif_pos e.2]; simp [Dinv, Matrix.mulVec_diagonal]
        have hxv : x ᵥ* Dinv = Dinv *ᵥ x := by
          rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
        have hNmul : N *ᵥ x = Dinv *ᵥ (sMatComp H Cstar *ᵥ (Dinv *ᵥ x)) := by
          calc N *ᵥ x = (Dinv * (sMatComp H Cstar * Dinv)) *ᵥ x := by dsimp only [N]; rw [Matrix.mul_assoc]
            _ = Dinv *ᵥ ((sMatComp H Cstar * Dinv) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = Dinv *ᵥ (sMatComp H Cstar *ᵥ (Dinv *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
        calc dotProduct (fun e : Cstar.supp => w e.1) (sMatComp H Cstar *ᵥ (fun e : Cstar.supp => w e.1))
            = dotProduct (Dinv *ᵥ x) (sMatComp H Cstar *ᵥ (Dinv *ᵥ x)) := by rw [hwC]
          _ = dotProduct (x ᵥ* Dinv) (sMatComp H Cstar *ᵥ (Dinv *ᵥ x)) := by rw [hxv]
          _ = dotProduct x (Dinv *ᵥ (sMatComp H Cstar *ᵥ (Dinv *ᵥ x))) := (Matrix.dotProduct_mulVec x Dinv _).symm
          _ = dotProduct x (N *ᵥ x) := by rw [hNmul]
      · intro C _ hCne
        have hw0 : (fun e : C.supp => w e.1) = 0 := funext fun e => by
          have hnot : e.1 ∉ Cstar.supp := fun h1 =>
            hCne (((SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2).symm.trans
              ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar e.1).mp h1))
          exact dif_neg hnot
        rw [hw0, Matrix.mulVec_zero, dotProduct_zero]
      · intro h; exact absurd (Finset.mem_univ Cstar) h
    have hge := gramMat_psd H w
    rw [dotProduct_gramMat_eq H hlin w, hw_sum, hw_quad] at hge
    exact hge
  have hall_other_nn : ∀ i : Cstar.supp, i ≠ i₀ → 0 ≤ hN_herm.eigenvalues i := by
    intro i₁ hi₁ne
    by_contra hi₁_neg; push Not at hi₁_neg
    let e0 : Cstar.supp → ℝ := ⇑(hN_herm.eigenvectorBasis i₀)
    let e1 : Cstar.supp → ℝ := ⇑(hN_herm.eigenvectorBasis i₁)
    have hNe0 : N *ᵥ e0 = hN_herm.eigenvalues i₀ • e0 := hN_herm.mulVec_eigenvectorBasis i₀
    have hNe1 : N *ᵥ e1 = hN_herm.eigenvalues i₁ • e1 := hN_herm.mulVec_eigenvectorBasis i₁
    have he00 : dotProduct e0 e0 = 1 := by simpa using hermitian_eigenvector_orthonormal hN_herm i₀ i₀
    have he11 : dotProduct e1 e1 = 1 := by simpa using hermitian_eigenvector_orthonormal hN_herm i₁ i₁
    have he01 : dotProduct e0 e1 = 0 := by simpa [hi₁ne.symm] using hermitian_eigenvector_orthonormal hN_herm i₀ i₁
    have he10 : dotProduct e1 e0 = 0 := by rw [dotProduct_comm]; exact he01
    by_cases hc0 : dotProduct dinv e0 = 0
    · have hge := hN_rank1_psd e0
      rw [hc0, hNe0, dotProduct_smul, he00, smul_eq_mul] at hge
      linarith
    · let c0 := dotProduct dinv e0
      let c1 := dotProduct dinv e1
      let x : Cstar.supp → ℝ := c1 • e0 - c0 • e1
      have hax : dotProduct dinv x = 0 := by
        simp only [x, dotProduct_sub, dotProduct_smul, smul_eq_mul]; dsimp only [c0, c1]; ring
      have hNx : dotProduct x (N *ᵥ x) =
          c1 ^ 2 * hN_herm.eigenvalues i₀ + c0 ^ 2 * hN_herm.eigenvalues i₁ := by
        simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, hNe0, hNe1,
          sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          he00, he11, he01, he10]
        ring
      have hge := hN_rank1_psd x
      rw [hax, hNx] at hge
      have h1 : c1 ^ 2 * hN_herm.eigenvalues i₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hi₀_neg)
      have h2 : c0 ^ 2 * hN_herm.eigenvalues i₁ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc0) hi₁_neg
      linarith
  let PosSet : Finset Cstar.supp := Finset.univ.filter (fun i => 0 < hN_herm.eigenvalues i)
  let qpos : ℕ := PosSet.card
  have htrN_eq_k : N.trace = (k : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, hN_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, k]
  have hrank_eq : N.rank = 1 + qpos := by
    rw [hN_herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hsplit : Finset.univ.filter (fun i : Cstar.supp => hN_herm.eigenvalues i ≠ 0) =
        insert i₀ PosSet := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, PosSet]
      constructor
      · intro hne
        by_cases hi : i = i₀
        · exact Or.inl hi
        · exact Or.inr (lt_of_le_of_ne (hall_other_nn i hi) (Ne.symm hne))
      · rintro (rfl | hpos)
        · exact ne_of_lt hi₀_neg
        · exact ne_of_gt hpos
    have hi₀_not : i₀ ∉ PosSet := by simp [PosSet]; linarith
    rw [hsplit, Finset.card_insert_of_notMem hi₀_not]
    omega
  have hqpos_pos : 1 ≤ qpos := by
    by_contra h0
    have hq0 : qpos = 0 := by omega
    have hPemp : PosSet = ∅ := Finset.card_eq_zero.mp hq0
    have hall_le0 : ∀ i : Cstar.supp, hN_herm.eigenvalues i ≤ 0 := by
      intro i; by_contra hgt; push Not at hgt
      have : i ∈ PosSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      rw [hPemp] at this; exact Finset.notMem_empty i this
    have htr_le : N.trace ≤ 0 := by
      rw [hN_herm.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonpos fun i _ => hall_le0 i
    have hk_pos : 0 < k := by
      obtain ⟨x, hx⟩ := Cstar.nonempty_supp
      exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    linarith
  have hqpos_add_R : qpos + Rcard ≤ n := by omega
  have hRlt : Rcard < n := by omega
  let eta : ℝ := -(hN_herm.eigenvalues i₀)
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho_pos
  let X : ℝ := ∑ A : Cstar.supp, ∑ B : Cstar.supp,
    if (disjGraph H).Adj A.1 B.1 then rho ^ 2 * (dinv A ^ 2 * dinv B ^ 2) else 0
  have hsum_pos_eig : ∑ i ∈ PosSet, hN_herm.eigenvalues i = (k : ℝ) + eta := by
    have htr2 : (k : ℝ) = ∑ i : Cstar.supp, hN_herm.eigenvalues i := by
      have h := hN_herm.trace_eq_sum_eigenvalues
      simpa [htrN_eq_k] using h
    have hsum_eq : ∑ i : Cstar.supp, hN_herm.eigenvalues i =
        hN_herm.eigenvalues i₀ + ∑ i ∈ PosSet, hN_herm.eigenvalues i := by
      rw [← Finset.sum_subset (Finset.subset_univ (insert i₀ PosSet))]
      · have hi₀_not : i₀ ∉ PosSet := by simp [PosSet]; linarith
        exact Finset.sum_insert hi₀_not
      · intro i _ hi_not
        simp only [Finset.mem_insert, PosSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi_not
        exact le_antisymm hi_not.2 (hall_other_nn i hi_not.1)
    rw [hsum_eq] at htr2
    dsimp only [eta]; linarith
  have hsum_sq_eig : (N * N).trace = eta ^ 2 + ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 := by
    rw [htrN2, ← Finset.sum_subset (Finset.subset_univ (insert i₀ PosSet))]
    · have hi₀_not : i₀ ∉ PosSet := by simp [PosSet]; linarith
      rw [Finset.sum_insert hi₀_not]; dsimp only [eta]; ring
    · intro i _ hi_not
      simp only [Finset.mem_insert, PosSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi_not
      have h0 : hN_herm.eigenvalues i = 0 := le_antisymm hi_not.2 (hall_other_nn i hi_not.1)
      rw [h0]; norm_num
  have htrN2_X : (N * N).trace = (k : ℝ) + X / rho ^ 2 := by
    have hNsym : ∀ A B : Cstar.supp, N B A = N A B := by
      intro A B
      have h := congrFun (congrFun hN_herm A) B
      simpa [Matrix.conjTranspose_apply] using h
    have hfrob : (N * N).trace = ∑ A : Cstar.supp, ∑ B : Cstar.supp, (N A B) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      rw [hNsym A B, sq]
    rw [hfrob]
    have hsplit : ∀ A : Cstar.supp, ∑ B : Cstar.supp, (N A B) ^ 2 =
        1 + ∑ B : Cstar.supp, if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0 := by
      intro A
      have hterm : ∀ B : Cstar.supp, (N A B) ^ 2 =
          (if B = A then (1 : ℝ) else 0) +
          (if (disjGraph H).Adj A.1 B.1 then dinv A ^ 2 * dinv B ^ 2 else 0) := by
        intro B
        by_cases hBA : B = A
        · subst hBA; simp [hN_diag B]
        · rw [hN_off A B (Ne.symm hBA)]
          by_cases hadj : (disjGraph H).Adj A.1 B.1
          · simp only [hBA, hadj, ↓reduceIte, zero_add]; ring
          · simp [hBA, hadj]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]; simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ _A : Cstar.supp, (1 : ℝ)) = (k : ℝ) := by simp [k]
    rw [h1]; congr 1
    dsimp only [X]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]; field_simp [hrho_ne]
    · simp [hadj]
  let p : ℝ := (n : ℝ) - (Rcard : ℝ)
  have hp_pos : 0 < p := by
    have : (Rcard : ℝ) < (n : ℝ) := by exact_mod_cast hRlt
    dsimp only [p]; linarith
  have hcs : ((k : ℝ) + eta) ^ 2 ≤ p * ((k : ℝ) + X / rho ^ 2 - eta ^ 2) := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := PosSet) (f := hN_herm.eigenvalues)
    rw [hsum_pos_eig] at hsq
    have hqle : (qpos : ℝ) ≤ p := by
      have : (qpos : ℝ) + (Rcard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqpos_add_R
      dsimp only [p]; linarith
    have hsum_nn : 0 ≤ ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : ((k : ℝ) + eta) ^ 2 ≤ p * ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 :=
      hsq.trans (mul_le_mul_of_nonneg_right hqle hsum_nn)
    have h2 : ∑ i ∈ PosSet, (hN_herm.eigenvalues i) ^ 2 = (k : ℝ) + X / rho ^ 2 - eta ^ 2 := by
      linarith [hsum_sq_eig, htrN2_X]
    rwa [h2] at h1
  have hX_le : X ≤ (k : ℝ) * rho + (k : ℝ) * (rho * eta) := by
    let ones : Cstar.supp → ℝ := fun _ => 1
    have hray_lo : -eta * (k : ℝ) ≤ dotProduct ones (N *ᵥ ones) := by
      obtain ⟨hnorm, hquad⟩ := hquad_N ones
      rw [hquad]
      have hone_norm : dotProduct ones ones = (k : ℝ) := by simp [dotProduct, ones, k]
      rw [← hone_norm, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hge : -eta ≤ hN_herm.eigenvalues i := by
        dsimp only [eta]
        by_cases hi : i = i₀
        · subst hi; linarith
        · linarith [hall_other_nn i hi]
      exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
    have hray_hi : dotProduct ones (N *ᵥ ones) ≤ (k : ℝ) - X / rho := by
      have h1 : dotProduct ones (N *ᵥ ones) =
          (k : ℝ) - ∑ A : Cstar.supp, ∑ B : Cstar.supp,
            if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0 := by
        simp only [dotProduct, Matrix.mulVec, ones, one_mul, mul_one]
        have hrow : ∀ A : Cstar.supp, ∑ B : Cstar.supp, N A B =
            1 - ∑ B : Cstar.supp, if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0 := by
          intro A
          have hterm : ∀ B : Cstar.supp, N A B =
              (if B = A then (1 : ℝ) else 0) -
              (if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0) := by
            intro B
            by_cases hBA : B = A
            · subst hBA; simp [hN_diag B]
            · rw [hN_off A B (Ne.symm hBA)]
              by_cases hadj : (disjGraph H).Adj A.1 B.1 <;> simp [hBA, hadj]
          simp_rw [hterm]; rw [Finset.sum_sub_distrib]; simp
        simp_rw [hrow, Finset.sum_sub_distrib]
        congr 1; simp [k]
      rw [h1]
      suffices hcmp : X / rho ≤
          ∑ A : Cstar.supp, ∑ B : Cstar.supp,
            if (disjGraph H).Adj A.1 B.1 then dinv A * dinv B else 0 by linarith
      dsimp only [X]
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun A _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun B _ => ?_
      by_cases hadj : (disjGraph H).Adj A.1 B.1
      · simp only [hadj, ↓reduceIte]
        have hsimp : rho ^ 2 * (dinv A ^ 2 * dinv B ^ 2) / rho =
            rho * (dinv A * dinv B) * (dinv A * dinv B) := by
          field_simp [hrho_ne]
        rw [hsimp]
        have hprod_le : rho * (dinv A * dinv B) ≤ 1 := by
          have hedge := hrho_edge A B hadj
          have hmul : rho ≤ Real.sqrt (dvec A) * Real.sqrt (dvec B) := by
            have h1 : Real.sqrt (rho ^ 2) ≤ Real.sqrt (dvec A * dvec B) := Real.sqrt_le_sqrt hedge
            rw [Real.sqrt_sq (le_of_lt hrho_pos), Real.sqrt_mul (le_of_lt (hd_pos A))] at h1
            exact h1
          have hposAB : 0 < Real.sqrt (dvec A) * Real.sqrt (dvec B) :=
            mul_pos (Real.sqrt_pos.mpr (hd_pos A)) (Real.sqrt_pos.mpr (hd_pos B))
          dsimp only [dinv]
          rw [← mul_inv, mul_inv_le_iff₀ hposAB, one_mul]
          exact hmul
        have hnn : 0 ≤ dinv A * dinv B := mul_nonneg (le_of_lt (hdinv_pos A)) (le_of_lt (hdinv_pos B))
        nlinarith
      · simp [hadj]
    have hcomb : -eta * (k : ℝ) ≤ (k : ℝ) - X / rho := hray_lo.trans hray_hi
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hrho_pos)
    have hdiv : rho * ((k : ℝ) - X / rho) = rho * (k : ℝ) - X := by
      field_simp [hrho_ne]
    rw [hdiv] at hmul
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    obtain ⟨x, hx⟩ := Cstar.nonempty_supp
    have hk0 : 0 < k := Fintype.card_pos_iff.mpr ⟨(⟨x, hx⟩ : Cstar.supp)⟩
    exact_mod_cast hk0
  have heta_pos : 0 < eta := by dsimp only [eta]; linarith
  have hX_le_Eord : X ≤ (∑ A : Cstar.supp, ∑ B : Cstar.supp,
      if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) := by
    dsimp only [X]
    refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]
      have hedge := hrho_edge A B hadj
      have hAB_pos : 0 < dvec A * dvec B := mul_pos (hd_pos A) (hd_pos B)
      have hsqA : dinv A ^ 2 = (dvec A)⁻¹ := by
        dsimp only [dinv]; rw [inv_pow, Real.sq_sqrt (le_of_lt (hd_pos A))]
      have hsqB : dinv B ^ 2 = (dvec B)⁻¹ := by
        dsimp only [dinv]; rw [inv_pow, Real.sq_sqrt (le_of_lt (hd_pos B))]
      rw [hsqA, hsqB, ← mul_inv, mul_inv_le_iff₀ hAB_pos, one_mul]
      exact hedge
    · simp [hadj]
  have hEord_gt : rho ^ 2 * (k : ℝ) * ((k : ℝ) - p) <
      (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * p := by
    have hk_lt : (k : ℝ) ^ 2 < ((k : ℝ) + eta) ^ 2 := by nlinarith
    have h1 : (k : ℝ) ^ 2 < p * ((k : ℝ) + X / rho ^ 2) := by
      have : p * ((k : ℝ) + X / rho ^ 2 - eta ^ 2) ≤ p * ((k : ℝ) + X / rho ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hp_pos)
      linarith
    have h2 : (k : ℝ) * ((k : ℝ) - p) < p * (X / rho ^ 2) := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hrho_pos)
    have h4 : rho ^ 2 * (p * (X / rho ^ 2)) = X * p := by field_simp [hrho_ne]
    rw [h4] at h3
    have h5 : X * p ≤ (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * p :=
      mul_le_mul_of_nonneg_right hX_le_Eord (le_of_lt hp_pos)
    linarith
  exact ⟨hRlt, spectral_cts_algebra_rho (k : ℝ) p rho eta X hrho_pos hk_pos hp_pos hcs hX_le, hEord_gt⟩

/-- **Master Spectral Tutte-Berge Violator Lower Bounds**:
Any linear hypergraph `H` on `Fin n` with `3 ≤ r`, `∀ A ∈ H, r ≤ A.card`, and
`2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard` MUST have a negative component `Cstar`
satisfying ALL of:
- `R = H.card - |Cstar| < n`, `p = n - R ≥ 2 * r * (r - 1)`,
- `2 * p + 1 ≤ |Cstar|`,
- `n + 2 * r * (r - 1) + 1 ≤ H.card`,
- `(5 * r - 4) * n < (3 * r - 2) * H.card`. -/
theorem violator_lower_bounds {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard) :
    ∃ Cstar : (disjGraph H).ConnectedComponent,
      let k := Fintype.card Cstar.supp
      let R := H.card - k
      let p := n - R
      k + R = H.card ∧
      R < n ∧
      2 * r * (r - 1) ≤ p ∧
      2 * p + 1 ≤ k ∧
      n + 2 * r * (r - 1) + 1 ≤ H.card ∧
      (5 * r - 4) * n < (3 * r - 2) * H.card ∧
      (∃ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1) ∧
      4 * (r - 1) * R ≤ r * (2 * p + 1) ∧
      ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - (p : ℝ)) <
        (∑ A : Cstar.supp, ∑ B : Cstar.supp,
          if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * (p : ℝ) := by
  have hneg_ex : ∃ C : (disjGraph H).ConnectedComponent,
      ∃ v : C.supp → ℝ, dotProduct v (sMatComp H C *ᵥ v) < 0 := by
    by_contra hall; push Not at hall
    have hle := caseB_bound H hr hsize hlin hall
    omega
  obtain ⟨Cstar, hneg⟩ := hneg_ex
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  let k : ℕ := Fintype.card Cstar.supp
  let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ Cstar.supp)
  have hk_add_R : k + Rfin.card = H.card := by
    have hCfin : (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card = k := by
      refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : Cstar.supp))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun A : V => A ∈ Cstar.supp)
    have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
    rw [hCfin, hV] at hpart
    exact hpart
  have hRcard : H.card - k = Rfin.card := by omega
  let R : ℕ := H.card - k
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  let rhoSq : ℝ := max (((r : ℝ) - 1) ^ 2) ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1))
  have hrhoSq_ge1 : ((r : ℝ) - 1) ^ 2 ≤ rhoSq := le_max_left _ _
  have hrhoSq_ge2 : (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) ≤ rhoSq := le_max_right _ _
  have hrhoSq_pos : 0 < rhoSq := lt_of_lt_of_le (sq_pos_of_pos hrm1_pos) hrhoSq_ge1
  let rho : ℝ := Real.sqrt rhoSq
  have hrho_pos : 0 < rho := Real.sqrt_pos.mpr hrhoSq_pos
  have hrho_sq : rho ^ 2 = rhoSq := Real.sq_sqrt (le_of_lt hrhoSq_pos)
  have hrho_ge_rm1 : (r : ℝ) - 1 ≤ rho := by
    have h1 := Real.sqrt_le_sqrt hrhoSq_ge1
    rwa [Real.sqrt_sq (le_of_lt hrm1_pos)] at h1
  have hrho_edge : ∀ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 →
      rho ^ 2 ≤ ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1) := by
    intro A B hadj
    rw [hrho_sq]
    have ha : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast hsize A.1.1 A.1.2
    have hb : (r : ℝ) ≤ (B.1.1.card : ℝ) := by exact_mod_cast hsize B.1.1 B.1.2
    have hmul_R : (R : ℝ) ≤ (A.1.1.card : ℝ) * (B.1.1.card : ℝ) := by
      have hnat := adj_card_mul_ge_outside H hlin Cstar hadj
      exact_mod_cast hnat
    apply max_le
    · nlinarith
    · have hident : (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) -
          ((r : ℝ) - 1) * ((A.1.1.card : ℝ) * (B.1.1.card : ℝ)) + (r : ℝ) * ((r : ℝ) - 1) =
          ((A.1.1.card : ℝ) - (r : ℝ)) * ((B.1.1.card : ℝ) - (r : ℝ)) := by ring
      have hnn : 0 ≤ ((A.1.1.card : ℝ) - (r : ℝ)) * ((B.1.1.card : ℝ) - (r : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      have hstep : ((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1) ≤
          (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hr_pos)
      have hsimp : (((r : ℝ) - 1) * (R : ℝ) - (r : ℝ) * ((r : ℝ) - 1)) / (r : ℝ) =
          (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) := by
        field_simp [ne_of_gt hr_pos]
      have hsimp2 : (r : ℝ) * (((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1)) / (r : ℝ) =
          ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1) := by
        field_simp [ne_of_gt hr_pos]
      linarith
  obtain ⟨hRlt, hdisc, hEord_gt⟩ := caseA_spectral_ineq_rho H hr hsize hlin Cstar hneg rho hrho_pos hrho_edge
  change R < n at hRlt
  change 4 * rho * (rho + 1) * ((k : ℝ) - ((n : ℝ) - (R : ℝ)) - 1) ≤
    (k : ℝ) * ((n : ℝ) - (R : ℝ)) at hdisc
  let p : ℕ := n - R
  have hp_pos : 1 ≤ p := by omega
  have hother_odd_le : ((disjGraph H).oddComponents \ {Cstar}).ncard ≤ Rfin.card := by
    let pick : Comp → V := fun C => C.nonempty_supp.choose
    have hpick_mem : ∀ C : Comp, pick C ∈ C.supp := fun C => C.nonempty_supp.choose_spec
    have hpick_inj : Function.Injective pick := by
      intro C₁ C₂ hEq
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ (pick C₁)).mp (hpick_mem C₁)
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ (pick C₂)).mp (hpick_mem C₂)
      rw [← h1, ← h2, hEq]
    have himg_sub : pick '' ((disjGraph H).oddComponents \ {Cstar}) ⊆ (Rfin : Set V) := by
      rintro _ ⟨C, hC, rfl⟩
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp (hpick_mem C)
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar (pick C)).mp hmem
      exact hC.2 (h1.symm.trans h2)
    calc ((disjGraph H).oddComponents \ {Cstar}).ncard
        = (pick '' ((disjGraph H).oddComponents \ {Cstar})).ncard :=
          (Set.ncard_image_of_injective _ hpick_inj).symm
      _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)
      _ = Rfin.card := Set.ncard_coe_finset Rfin
  have hCstar_ncard : Cstar.supp.ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hk_ge : 2 * p + 1 ≤ k := by
    by_cases hodd : Odd k
    · have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + Rfin.card := by
        have hsub : (disjGraph H).oddComponents ⊆ insert Cstar ((disjGraph H).oddComponents \ {Cstar}) := by
          intro C hC
          by_cases hEq : C = Cstar
          · exact Or.inl hEq
          · exact Or.inr ⟨hC, hEq⟩
        calc (disjGraph H).oddComponents.ncard
            ≤ (insert Cstar ((disjGraph H).oddComponents \ {Cstar})).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ ((disjGraph H).oddComponents \ {Cstar}).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ 1 + Rfin.card := by omega
      rcases hodd with ⟨t, ht⟩
      omega
    · have hCstar_not_odd : Cstar ∉ (disjGraph H).oddComponents := by
        intro hmem
        have : Odd Cstar.supp.ncard := hmem
        rw [hCstar_ncard] at this
        exact hodd this
      have hodd_le : (disjGraph H).oddComponents.ncard ≤ Rfin.card := by
        have hEq : (disjGraph H).oddComponents \ {Cstar} = (disjGraph H).oddComponents :=
          Set.sdiff_singleton_eq_self hCstar_not_odd
        rwa [← hEq]
      omega
  -- Key division-free deduction: 4 * rho * (rho + 1) ≤ 2 * p + 1
  have hp_cast : (p : ℝ) = (n : ℝ) - (R : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub (le_of_lt hRlt)]
  rw [← hp_cast] at hdisc
  have hk_geR : 2 * (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hp_posR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
  have hrho_quad_le : 4 * rho * (rho + 1) ≤ 2 * (p : ℝ) + 1 := by
    have hkp : (k : ℝ) * (p : ℝ) ≤ (2 * (p : ℝ) + 1) * ((k : ℝ) - (p : ℝ) - 1) := by
      have hid : (2 * (p : ℝ) + 1) * ((k : ℝ) - (p : ℝ) - 1) - (k : ℝ) * (p : ℝ) =
          ((p : ℝ) + 1) * ((k : ℝ) - 2 * (p : ℝ) - 1) := by ring
      nlinarith
    have hchain : 4 * rho * (rho + 1) * ((k : ℝ) - (p : ℝ) - 1) ≤
        (2 * (p : ℝ) + 1) * ((k : ℝ) - (p : ℝ) - 1) := hdisc.trans hkp
    have hpos_fac : 0 < (k : ℝ) - (p : ℝ) - 1 := by linarith
    exact le_of_mul_le_mul_right hchain hpos_fac
  -- Deduction 1: 2 * r * (r - 1) ≤ p
  have hp_ge_quad : 2 * r * (r - 1) ≤ p := by
    have h1 : 4 * ((r : ℝ) - 1) * (r : ℝ) ≤ 4 * rho * (rho + 1) := by nlinarith
    have h2 : 4 * ((r : ℝ) - 1) * (r : ℝ) ≤ 2 * (p : ℝ) + 1 := h1.trans hrho_quad_le
    have hnat : 4 * (r - 1) * r ≤ 2 * p + 1 := by
      have hcast : ((4 * (r - 1) * r : ℕ) : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
        linarith
      exact_mod_cast hcast
    have heven_eq : 4 * (r - 1) * r = 2 * (2 * r * (r - 1)) := by ring
    omega
  -- Deduction 2: n + 2 * r * (r - 1) + 1 ≤ H.card
  have hH_quad : n + 2 * r * (r - 1) + 1 ≤ H.card := by omega
  -- Deduction 3: (5 * r - 4) * n < (3 * r - 2) * H.card (exact +- 4*(r-1) cancellation!)
  have hH_frac : (5 * r - 4) * n < (3 * r - 2) * H.card := by
    have hcancel : 4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ)) ≤ 4 * rho * (rho + 1) := by
      have hsq_eq : 4 * rho * (rho + 1) = 4 * rho ^ 2 + 4 * rho := by ring
      rw [hsq_eq, hrho_sq]
      linarith
    have hstep1 : 4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ)) ≤ 2 * (p : ℝ) + 1 :=
      hcancel.trans hrho_quad_le
    have hmul_r := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hr_pos)
    have hsimp_l : (r : ℝ) * (4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ))) =
        4 * ((r : ℝ) - 1) * (R : ℝ) := by
      field_simp [ne_of_gt hr_pos]
    rw [hsimp_l] at hmul_r
    have hR_eq : (R : ℝ) = (n : ℝ) - (p : ℝ) := by linarith [hp_cast]
    rw [hR_eq] at hmul_r
    have hH_ge_np1 : (n : ℝ) + (p : ℝ) + 1 ≤ (H.card : ℝ) := by
      have : n + p + 1 ≤ H.card := by omega
      exact_mod_cast this
    have hreal : (5 * (r : ℝ) - 4) * (n : ℝ) < (3 * (r : ℝ) - 2) * (H.card : ℝ) := by
      nlinarith only [hrR, hH_ge_np1, hmul_r]
    have hcast : (((5 * r - 4) * n : ℕ) : ℝ) < (((3 * r - 2) * H.card : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 4 ≤ 5 * r by omega),
        Nat.cast_sub (show 2 ≤ 3 * r by omega)]
      push_cast; exact hreal
    exact_mod_cast hcast
  have hR_bound_nat : 4 * (r - 1) * R ≤ r * (2 * p + 1) := by
    have hcancel : 4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ)) ≤ 4 * rho * (rho + 1) := by
      have hsq_eq : 4 * rho * (rho + 1) = 4 * rho ^ 2 + 4 * rho := by ring
      rw [hsq_eq, hrho_sq]; linarith
    have hstep1 : 4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ)) ≤ 2 * (p : ℝ) + 1 :=
      hcancel.trans hrho_quad_le
    have hmul_r := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hr_pos)
    have hsimp_l : (r : ℝ) * (4 * ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ))) =
        4 * ((r : ℝ) - 1) * (R : ℝ) := by field_simp [ne_of_gt hr_pos]
    rw [hsimp_l] at hmul_r
    have hcast : ((4 * (r - 1) * R : ℕ) : ℝ) ≤ ((r * (2 * p + 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
      linarith
    exact_mod_cast hcast
  have hex_edge : ∃ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 := by
    by_contra hno_edge; push Not at hno_edge
    obtain ⟨v0, hv0⟩ := hneg
    have hdiag_quad : dotProduct v0 (sMatComp H Cstar *ᵥ v0) =
        ∑ A : Cstar.supp, ((A.1.1.card : ℝ) - 1) * (v0 A) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, sMatComp, sMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hrow : ∑ B : Cstar.supp,
          (if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * v0 B =
          ((A.1.1.card : ℝ) - 1) * v0 A := by
        rw [Finset.sum_eq_single A]
        · simp
        · intro B _ hBA
          have h1 : A.1 ≠ B.1 := fun h => hBA (Subtype.ext h.symm)
          simp [h1, hno_edge A B]
        · intro h; exact absurd (Finset.mem_univ A) h
      rw [hrow]; ring
    have hnn : 0 ≤ dotProduct v0 (sMatComp H Cstar *ᵥ v0) := by
      rw [hdiag_quad]
      refine Finset.sum_nonneg fun A _ => mul_nonneg ?_ (sq_nonneg _)
      have : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast hsize A.1.1 A.1.2
      linarith
    linarith
  have hEord_rho2 : ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - (p : ℝ)) <
      (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * (p : ℝ) := by
    change rho ^ 2 * (k : ℝ) * ((k : ℝ) - ((n : ℝ) - (R : ℝ))) <
      (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * ((n : ℝ) - (R : ℝ)) at hEord_gt
    rw [← hp_cast, hrho_sq] at hEord_gt
    have hk_sub_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - (p : ℝ)) := by nlinarith
    have hle_lhs : ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * ((k : ℝ) * ((k : ℝ) - (p : ℝ))) ≤
        rhoSq * ((k : ℝ) * ((k : ℝ) - (p : ℝ))) :=
      mul_le_mul_of_nonneg_right hrhoSq_ge2 hk_sub_nn
    linarith
  exact ⟨Cstar, by omega, hRlt, hp_ge_quad, hk_ge, hH_quad, hH_frac, hex_edge, hR_bound_nat, hEord_rho2⟩

/- ## Section 6: The Three Unconditional Pair-Coloring Theorems (ALL `r ≥ 3`, ALL `n`) -/

private lemma cutoff_arith_s_eq_2rm1 (n r s : ℕ) (hr : 3 ≤ r) (hn : n ≤ 2 * r * r - r - 1)
    (hs : s = 2 * r - 1) : n - s < (2 * r - 1) * (r - 1) := by
  have h1 : (2 * r - 1) * (r - 1) + (2 * r - 1) = (2 * r - 1) * r := by
    have : (2 * r - 1) * (r - 1) = (2 * r - 1) * r - (2 * r - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have : 2 * r - 1 ≤ (2 * r - 1) * r := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : (2 * r - 1) * r = 2 * r * r - r := by
    rw [Nat.sub_mul, one_mul]
  have h3 : r + 1 ≤ 2 * r * r := by nlinarith
  have hpos : 0 < (2 * r - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
  omega

private lemma cutoff_arith_hit_contra (r k : ℕ) (hr : 3 ≤ r)
    (hlo : 4 * r * (r - 1) + 1 ≤ k) (hhi : k ≤ (2 * r - 2) * (2 * r - 1)) : False := by
  have h1 : (2 * r - 2) * (2 * r - 1) < 4 * r * (r - 1) + 1 := by
    have ha : (2 * r - 2) * (2 * r - 1) = 2 * (r - 1) * (2 * r - 1) := by
      have : 2 * r - 2 = 2 * (r - 1) := by omega
      rw [this]
    have hb : 2 * (r - 1) * (2 * r - 1) ≤ 2 * (r - 1) * (2 * r) :=
      Nat.mul_le_mul_left _ (by omega)
    have hc : 2 * (r - 1) * (2 * r) = 4 * r * (r - 1) := by ring
    omega
  omega

private lemma cutoff_arith_quad_le (r : ℕ) (hr : 3 ≤ r) :
    2 * r * (r - 1) ≤ 2 * r * r - r - 1 := by
  have h1 : 2 * r * (r - 1) = 2 * r * r - 2 * r := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- **Theorem H1-1 (Sharp Zero-Peeling Closure of `n ≤ 2*r^2 - r - 1`)**:
Every linear hypergraph `K` on `Fin n` with `3 ≤ r`, `∀ A ∈ K, r ≤ A.card`, and
`n ≤ 2 * r * r - r - 1` is `n`-colorable by disjoint pairs alone! -/
theorem pair_color_of_n_le_cutoff {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : n ≤ 2 * r * r - r - 1)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hK_le_2n : K.card ≤ 2 * n := (sum_card_le_of_n_le_cutoff K hr hn hsize hlin).2.2
  have hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
    intro H hHK
    by_contra hgt
    have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
    have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
    obtain ⟨hdegH, hsumH, hcardH⟩ := sum_card_le_of_n_le_cutoff H hr hn hH_size hH_lin
    obtain ⟨Cstar, hadd, hRlt, hp_ge, hk_ge, _, _, _, _, _⟩ :=
      violator_lower_bounds H (by omega) hH_size hH_lin hviol
    let V := {A : Finset (Fin n) // A ∈ H}
    let k : ℕ := Fintype.card Cstar.supp
    let R : ℕ := H.card - k
    let p : ℕ := n - R
    change k + R = H.card at hadd
    change R < n at hRlt
    change 2 * r * (r - 1) ≤ p at hp_ge
    change 2 * p + 1 ≤ k at hk_ge
    have hR_pos : 1 ≤ R := by omega
    have hk_min : 4 * r * (r - 1) + 1 ≤ k := by
      have hmul4 : 4 * r * (r - 1) = 2 * (2 * r * (r - 1)) := by ring
      omega
    let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
    let Rset : Finset (Finset (Fin n)) := H \ Cfin
    have hCfin_card : Cfin.card = k := by
      refine Finset.card_bij (fun A hA =>
        (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
        (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
    have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
    have hRset_card : Rset.card = R := by
      rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]
    have hRset_ne : Rset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀R, he₀_min⟩ := Finset.exists_min_image Rset Finset.card hRset_ne
    have he₀H : e₀ ∈ H := (Finset.mem_sdiff.mp he₀R).1
    have he₀_notC : e₀ ∉ Cfin := (Finset.mem_sdiff.mp he₀R).2
    let s : ℕ := e₀.card
    -- Degree sum on H = Cfin ∪ Rset gives s ≤ 2 * r - 1
    have hs_le : s ≤ 2 * r - 1 := by
      have hdisj : Disjoint Cfin Rset := disjoint_sdiff_self_right
      have hunion : Cfin ∪ Rset = H := Finset.union_sdiff_of_subset hCfin_sub
      have hsplit_sum : ∑ A ∈ H, A.card = ∑ A ∈ Cfin, A.card + ∑ A ∈ Rset, A.card := by
        rw [← hunion, Finset.sum_union hdisj]
      have h1 : k * r ≤ ∑ A ∈ Cfin, A.card := by
        calc k * r = ∑ _A ∈ Cfin, r := by rw [Finset.sum_const, smul_eq_mul, hCfin_card]
          _ ≤ ∑ A ∈ Cfin, A.card := Finset.sum_le_sum fun A hA => hH_size A (hCfin_sub hA)
      have h2 : R * s ≤ ∑ A ∈ Rset, A.card := by
        calc R * s = ∑ _A ∈ Rset, s := by rw [Finset.sum_const, smul_eq_mul, hRset_card]
          _ ≤ ∑ A ∈ Rset, A.card := Finset.sum_le_sum fun A hA => he₀_min A hA
      have htot : k * r + R * s ≤ 2 * r * n := by linarith
      have hk_r : (2 * n - 2 * R + 1) * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
      have hRs_lt : R * s < R * (2 * r) := by
        have h1' : (2 * n - 2 * R + 1) * r + R * s ≤ 2 * r * n := by omega
        have h2R_le : 2 * R ≤ 2 * n := by omega
        zify [h2R_le] at h1' ⊢
        nlinarith
      have hs_lt : s < 2 * r := Nat.lt_of_mul_lt_mul_left hRs_lt
      omega
    -- Every block in Cfin meets e₀ (different components in disjGraph H)
    have hCfin_sub_erase : Cfin ⊆ H.erase e₀ := by
      intro A hA
      refine Finset.mem_erase.mpr ⟨fun hEq => he₀_notC (hEq ▸ hA), hCfin_sub hA⟩
    have hmeet : ∀ A ∈ Cfin, (e₀ ∩ A).Nonempty := by
      intro A hA
      have hAH : A ∈ H := hCfin_sub hA
      have hAC : (⟨A, hAH⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hA).2.choose_spec
      have he₀_notC' : (⟨e₀, he₀H⟩ : V) ∉ Cstar.supp := fun h =>
        he₀_notC (Finset.mem_filter.mpr ⟨he₀H, ⟨he₀H, h⟩⟩)
      have hne : (⟨e₀, he₀H⟩ : V) ≠ ⟨A, hAH⟩ := fun h => he₀_notC' (h ▸ hAC)
      have hnadj : ¬ (disjGraph H).Adj ⟨e₀, he₀H⟩ ⟨A, hAH⟩ := by
        intro hadj
        have hr1 := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        have hr2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨A, hAH⟩).mp hAC
        exact he₀_notC' ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨e₀, he₀H⟩).mpr (hr1.trans hr2))
      by_contra hnot
      have hdisj : Disjoint e₀ A :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      exact hnadj ⟨hne, hdisj⟩
    have hhit := hit_card_le_sum_deg_outside H Cfin e₀ hCfin_sub_erase hmeet
    rw [hCfin_card] at hhit
    -- Case split: s ≤ 2*r - 2 vs s = 2*r - 1
    by_cases hs_small : s ≤ 2 * r - 2
    · have hdeg_out : ∀ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card ≤ 2 * r - 1 := by
        intro v hv
        have h1 : (H.filter (fun A => v ∈ A)).card =
            ((H.erase e₀).filter (fun A => v ∈ A)).card + 1 := by
          have hmem : e₀ ∈ H.filter (fun A => v ∈ A) := Finset.mem_filter.mpr ⟨he₀H, hv⟩
          have heq : (H.erase e₀).filter (fun A => v ∈ A) = (H.filter (fun A => v ∈ A)).erase e₀ := by
            ext A; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          have := Finset.card_pos.mpr ⟨e₀, hmem⟩
          omega
        have := hdegH v
        omega
      have hk_ub : k ≤ (2 * r - 2) * (2 * r - 1) := by
        calc k ≤ ∑ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card := hhit
          _ ≤ ∑ _v ∈ e₀, (2 * r - 1) := Finset.sum_le_sum hdeg_out
          _ = s * (2 * r - 1) := by simp [s]
          _ ≤ (2 * r - 2) * (2 * r - 1) := Nat.mul_le_mul_right _ hs_small
      exact cutoff_arith_hit_contra r k hr hk_min hk_ub
    · have hs_eq : s = 2 * r - 1 := by omega
      have hdeg_out : ∀ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card ≤ 2 * r - 2 := by
        intro v hv
        have h1 := vertex_deg_outside_block_le H hH_size hH_lin he₀H hv
        have h2 : n - s < (2 * r - 1) * (r - 1) := cutoff_arith_s_eq_2rm1 n r s hr hn hs_eq
        have h3 : ((H.erase e₀).filter (fun A => v ∈ A)).card * (r - 1) < (2 * r - 1) * (r - 1) :=
          lt_of_le_of_lt h1 h2
        have h4 : ((H.erase e₀).filter (fun A => v ∈ A)).card < 2 * r - 1 :=
          Nat.lt_of_mul_lt_mul_right h3
        omega
      have hk_ub : k ≤ (2 * r - 2) * (2 * r - 1) := by
        calc k ≤ ∑ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card := hhit
          _ ≤ ∑ _v ∈ e₀, (2 * r - 2) := Finset.sum_le_sum hdeg_out
          _ = s * (2 * r - 2) := by simp [s]
          _ = (2 * r - 2) * (2 * r - 1) := by rw [hs_eq, mul_comm]
      exact cutoff_arith_hit_contra r k hr hk_min hk_ub
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator K hK_le_2n hno_viol
  exact coloring_of_disjoint_matching K hK_le_2n L R hL hR hLi hRi hLR hd

/-- **Theorem H1-2 (Universal Quadratic Cardinality Band `|K| ≤ n + 2*r*(r - 1)`)**:
Every linear hypergraph `K` on `Fin n` with `3 ≤ r`, `∀ A ∈ K, r ≤ A.card`, and
`K.card ≤ n + 2 * r * (r - 1)` is `n`-colorable by disjoint pairs alone! -/
theorem pair_color_of_card_le_quad {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hcard : K.card ≤ n + 2 * r * (r - 1))
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hn : n ≤ 2 * r * r - r - 1
  · exact pair_color_of_n_le_cutoff K hr hn hsize hlin
  · have hK_le_2n : K.card ≤ 2 * n := by
      have h1 := cutoff_arith_quad_le r hr
      omega
    have hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
        H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
      intro H hHK
      by_contra hgt
      have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
      obtain ⟨_, _, _, _, _, hH_quad, _, _, _, _⟩ := violator_lower_bounds H (by omega)
        (fun A hA => hsize A (hHK hA)) (fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne) hviol
      have hle : H.card ≤ K.card := Finset.card_le_card hHK
      omega
    obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator K hK_le_2n hno_viol
    exact coloring_of_disjoint_matching K hK_le_2n L R hL hR hLi hRi hLR hd

/-- **Theorem H1-3 (Universal Linear-Fraction Pair-Coloring `(3*r - 2) * |K| ≤ (5*r - 4) * n`)**:
For EVERY `r ≥ 3` and EVERY `n`, every linear hypergraph `K` on `Fin n` with `∀ A ∈ K, r ≤ A.card`
and `(3 * r - 2) * K.card ≤ (5 * r - 4) * n` is `n`-colorable by disjoint pairs alone! -/
theorem pair_color_of_card_le_linear_frac {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (hfrac : (3 * r - 2) * K.card ≤ (5 * r - 4) * n)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hK_le_2n : K.card ≤ 2 * n := by
    have h1 : (5 * r - 4) * n ≤ (3 * r - 2) * (2 * n) := by
      have : 5 * r - 4 ≤ (3 * r - 2) * 2 := by omega
      calc (5 * r - 4) * n ≤ ((3 * r - 2) * 2) * n := Nat.mul_le_mul_right n this
        _ = (3 * r - 2) * (2 * n) := by ring
    exact Nat.le_of_mul_le_mul_left (hfrac.trans h1) (by omega)
  have hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
    intro H hHK
    by_contra hgt
    have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    obtain ⟨_, _, _, _, _, _, hH_frac, _, _, _⟩ := violator_lower_bounds H hr
      (fun A hA => hsize A (hHK hA)) (fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne) hviol
    have hle : (3 * r - 2) * H.card ≤ (3 * r - 2) * K.card :=
      Nat.mul_le_mul_left (3 * r - 2) (Finset.card_le_card hHK)
    omega
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator K hK_le_2n hno_viol
  exact coloring_of_disjoint_matching K hK_le_2n L R hL hR hLi hRi hLR hd


/-- Enhanced `coloring_of_disjoint_matching` also certifying that every color class has size `≤ 2`. -/
lemma coloring_of_disjoint_matching_card_le_two {n : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * n)
    (L R : Fin (K.card - n) → Finset (Fin n))
    (hLmem : ∀ i, L i ∈ K) (hRmem : ∀ i, R i ∈ K)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLRne : ∀ i j, L i ≠ R j) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    ∃ c : K → Fin n,
      (∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      (∀ γ : Fin n, (K.attach.filter (fun A => c A = γ)).card ≤ 2) := by
  by_cases hKn : K.card ≤ n
  · let e : {A // A ∈ K} ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun A => Fin.castLE hKn (e A), ?_, ?_⟩
    · intro A B hne _ hceq
      exact hne (e.injective (Fin.castLE_injective hKn hceq))
    · intro γ
      have hle1 : (K.attach.filter (fun A => Fin.castLE hKn (e A) = γ)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun A hA B hB => ?_
        have h1 := (Finset.mem_filter.mp hA).2
        have h2 := (Finset.mem_filter.mp hB).2
        exact e.injective (Fin.castLE_injective hKn (h1.trans h2.symm))
      exact hle1.trans (by omega)
  · let m := K.card - n
    have hm_le : m ≤ n := by omega
    let ML : Finset (Finset (Fin n)) := Finset.univ.image L
    let MR : Finset (Finset (Fin n)) := Finset.univ.image R
    have hML_card : ML.card = m := by
      rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ, Fintype.card_fin]
    have hMR_card : MR.card = m := by
      rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_fin]
    have hML_sub : ML ⊆ K := fun A hA => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact hLmem i
    have hMR_sub : MR ⊆ K := fun A hA => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact hRmem i
    have hMLR_disj : Disjoint ML MR := by
      rw [Finset.disjoint_left]
      intro A hAL hAR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hAL
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hAR
      exact hLRne i j hEq.symm
    let Rest : Finset (Finset (Fin n)) := K \ (ML ∪ MR)
    have hRest_card : Rest.card = n - m := by
      have hsub : ML ∪ MR ⊆ K := Finset.union_subset hML_sub hMR_sub
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hMLR_disj, hML_card, hMR_card]
      omega
    let eR : {A // A ∈ Rest} ≃ Fin (n - m) := Fintype.equivFinOfCardEq (by simp [hRest_card])
    let c : {A // A ∈ K} → Fin n := fun A =>
      if hL : ∃ i : Fin m, L i = A.1 then ⟨hL.choose.1, by have := hL.choose.isLt; omega⟩
      else if hR : ∃ i : Fin m, R i = A.1 then ⟨hR.choose.1, by have := hR.choose.isLt; omega⟩
      else
        have hmem : A.1 ∈ Rest := by
          refine Finset.mem_sdiff.mpr ⟨A.2, ?_⟩
          intro hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hL ⟨i, hi⟩
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hR ⟨i, hi⟩
        ⟨m + (eR ⟨A.1, hmem⟩).1, by have := (eR ⟨A.1, hmem⟩).isLt; omega⟩
    refine ⟨c, ?_, ?_⟩
    · intro A B hAB hne_inter hcEq
      have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
      have hnot_disj : ¬ Disjoint A.1 B.1 := Finset.not_disjoint_iff_nonempty_inter.mpr hne_inter
      by_cases hAL : ∃ i : Fin m, L i = A.1
      · have hcA : (c A).1 = hAL.choose.1 := by simp only [c, dif_pos hAL]
        have hAL_eq : L hAL.choose = A.1 := hAL.choose_spec
        by_cases hBL : ∃ j : Fin m, L j = B.1
        · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
          have hi_eq : hAL.choose = hBL.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
          exact hAB_val (hAL_eq.symm.trans (congrArg L hi_eq |>.trans hBL.choose_spec))
        · by_cases hBR : ∃ j : Fin m, R j = B.1
          · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
            have hi_eq : hAL.choose = hBR.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
            have hd := hdisj hAL.choose
            rw [hAL_eq, hi_eq, hBR.choose_spec] at hd
            exact hnot_disj hd
          · have hcB_ge : m ≤ (c B).1 := by simp only [c, dif_neg hBL, dif_neg hBR]; omega
            have hlt := hAL.choose.isLt
            have := congrArg Fin.val hcEq
            omega
      · by_cases hAR : ∃ i : Fin m, R i = A.1
        · have hcA : (c A).1 = hAR.choose.1 := by simp only [c, dif_neg hAL, dif_pos hAR]
          have hAR_eq : R hAR.choose = A.1 := hAR.choose_spec
          by_cases hBL : ∃ j : Fin m, L j = B.1
          · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
            have hi_eq : hAR.choose = hBL.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
            have hd := (hdisj hAR.choose).symm
            rw [hAR_eq, hi_eq, hBL.choose_spec] at hd
            exact hnot_disj hd
          · by_cases hBR : ∃ j : Fin m, R j = B.1
            · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
              have hi_eq : hAR.choose = hBR.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
              exact hAB_val (hAR_eq.symm.trans (congrArg R hi_eq |>.trans hBR.choose_spec))
            · have hcB_ge : m ≤ (c B).1 := by simp only [c, dif_neg hBL, dif_neg hBR]; omega
              have hlt := hAR.choose.isLt
              have := congrArg Fin.val hcEq
              omega
        · have hcA_ge : m ≤ (c A).1 := by simp only [c, dif_neg hAL, dif_neg hAR]; omega
          by_cases hBL : ∃ j : Fin m, L j = B.1
          · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
            have hlt := hBL.choose.isLt
            have := congrArg Fin.val hcEq
            omega
          · by_cases hBR : ∃ j : Fin m, R j = B.1
            · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
              have hlt := hBR.choose.isLt
              have := congrArg Fin.val hcEq
              omega
            · have hA_rest : A.1 ∈ Rest := Finset.mem_sdiff.mpr ⟨A.2, fun hu => by
                rcases Finset.mem_union.mp hu with h1 | h2
                · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hAL ⟨i, hi⟩
                · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hAR ⟨i, hi⟩⟩
              have hB_rest : B.1 ∈ Rest := Finset.mem_sdiff.mpr ⟨B.2, fun hu => by
                rcases Finset.mem_union.mp hu with h1 | h2
                · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hBL ⟨i, hi⟩
                · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hBR ⟨i, hi⟩⟩
              have hcA : (c A).1 = m + (eR ⟨A.1, hA_rest⟩).1 := by simp only [c, dif_neg hAL, dif_neg hAR]
              have hcB : (c B).1 = m + (eR ⟨B.1, hB_rest⟩).1 := by simp only [c, dif_neg hBL, dif_neg hBR]
              have heq_eR : eR ⟨A.1, hA_rest⟩ = eR ⟨B.1, hB_rest⟩ :=
                Fin.ext (by linarith [congrArg Fin.val hcEq])
              exact hAB_val (Subtype.mk.inj (eR.injective heq_eR))
    · intro γ
      by_cases hgm : γ.1 < m
      · let i0 : Fin m := ⟨γ.1, hgm⟩
        have hsub : K.attach.filter (fun A => c A = γ) ⊆
            ({⟨L i0, hLmem i0⟩, ⟨R i0, hRmem i0⟩} : Finset K) := by
          intro A hA
          have hcA := (Finset.mem_filter.mp hA).2
          have hval : (c A).1 = γ.1 := congrArg Fin.val hcA
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hAL : ∃ i : Fin m, L i = A.1
          · left
            have hc1 : (c A).1 = hAL.choose.1 := by simp only [c, dif_pos hAL]
            have hi_eq : hAL.choose = i0 := Fin.ext (by dsimp only [i0]; omega)
            exact Subtype.ext (hAL.choose_spec.symm.trans (congrArg L hi_eq))
          · by_cases hAR : ∃ i : Fin m, R i = A.1
            · right
              have hc1 : (c A).1 = hAR.choose.1 := by simp only [c, dif_neg hAL, dif_pos hAR]
              have hi_eq : hAR.choose = i0 := Fin.ext (by dsimp only [i0]; omega)
              exact Subtype.ext (hAR.choose_spec.symm.trans (congrArg R hi_eq))
            · exfalso
              have hc1 : m ≤ (c A).1 := by simp only [c, dif_neg hAL, dif_neg hAR]; omega
              omega
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · have hle1 : (K.attach.filter (fun A => c A = γ)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun A hA B hB => ?_
          have hcA := (Finset.mem_filter.mp hA).2
          have hcB := (Finset.mem_filter.mp hB).2
          have hnotL : ∀ X : K, c X = γ → ¬ ∃ i : Fin m, L i = X.1 := fun X hX hXL => by
            have h1 : (c X).1 = hXL.choose.1 := by simp only [c, dif_pos hXL]
            have hlt := hXL.choose.isLt
            have := congrArg Fin.val hX
            omega
          have hnotR : ∀ X : K, c X = γ → ¬ ∃ i : Fin m, R i = X.1 := fun X hX hXR => by
            have h1 : (c X).1 = hXR.choose.1 := by simp only [c, dif_neg (hnotL X hX), dif_pos hXR]
            have hlt := hXR.choose.isLt
            have := congrArg Fin.val hX
            omega
          have hAL := hnotL A hcA; have hAR := hnotR A hcA
          have hBL := hnotL B hcB; have hBR := hnotR B hcB
          have hA_rest : A.1 ∈ Rest := Finset.mem_sdiff.mpr ⟨A.2, fun hu => by
            rcases Finset.mem_union.mp hu with h1 | h2
            · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hAL ⟨i, hi⟩
            · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hAR ⟨i, hi⟩⟩
          have hB_rest : B.1 ∈ Rest := Finset.mem_sdiff.mpr ⟨B.2, fun hu => by
            rcases Finset.mem_union.mp hu with h1 | h2
            · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hBL ⟨i, hi⟩
            · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hBR ⟨i, hi⟩⟩
          have hvA : (c A).1 = m + (eR ⟨A.1, hA_rest⟩).1 := by simp only [c, dif_neg hAL, dif_neg hAR]
          have hvB : (c B).1 = m + (eR ⟨B.1, hB_rest⟩).1 := by simp only [c, dif_neg hBL, dif_neg hBR]
          have heq_eR : eR ⟨A.1, hA_rest⟩ = eR ⟨B.1, hB_rest⟩ :=
            Fin.ext (by have := congrArg Fin.val (hcA.trans hcB.symm); omega)
          exact Subtype.ext (Subtype.mk.inj (eR.injective heq_eR))
        omega

/-- Pair-coloring version of `pair_color_of_n_le_cutoff` returning color classes of size `≤ 2`. -/
theorem pair_color_le2_of_n_le_cutoff {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : n ≤ 2 * r * r - r - 1)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n,
      (∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      (∀ γ : Fin n, (K.attach.filter (fun A => c A = γ)).card ≤ 2) := by
  have hK_le_2n : K.card ≤ 2 * n := (sum_card_le_of_n_le_cutoff K hr hn hsize hlin).2.2
  have hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
    intro H hHK
    by_contra hgt
    have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
    have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
    obtain ⟨hdegH, hsumH, hcardH⟩ := sum_card_le_of_n_le_cutoff H hr hn hH_size hH_lin
    obtain ⟨Cstar, hadd, hRlt, hp_ge, hk_ge, _, _, _, _, _⟩ :=
      violator_lower_bounds H (by omega) hH_size hH_lin hviol
    let V := {A : Finset (Fin n) // A ∈ H}
    let k : ℕ := Fintype.card Cstar.supp
    let R : ℕ := H.card - k
    let p : ℕ := n - R
    change k + R = H.card at hadd
    change R < n at hRlt
    change 2 * r * (r - 1) ≤ p at hp_ge
    change 2 * p + 1 ≤ k at hk_ge
    have hR_pos : 1 ≤ R := by omega
    have hk_min : 4 * r * (r - 1) + 1 ≤ k := by
      have hmul4 : 4 * r * (r - 1) = 2 * (2 * r * (r - 1)) := by ring
      omega
    let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
    let Rset : Finset (Finset (Fin n)) := H \ Cfin
    have hCfin_card : Cfin.card = k := by
      refine Finset.card_bij (fun A hA =>
        (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
        (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
    have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
    have hRset_card : Rset.card = R := by
      rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]
    have hRset_ne : Rset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀R, he₀_min⟩ := Finset.exists_min_image Rset Finset.card hRset_ne
    have he₀H : e₀ ∈ H := (Finset.mem_sdiff.mp he₀R).1
    have he₀_notC : e₀ ∉ Cfin := (Finset.mem_sdiff.mp he₀R).2
    let s : ℕ := e₀.card
    have hs_le : s ≤ 2 * r - 1 := by
      have hdisj : Disjoint Cfin Rset := disjoint_sdiff_self_right
      have hunion : Cfin ∪ Rset = H := Finset.union_sdiff_of_subset hCfin_sub
      have hsplit_sum : ∑ A ∈ H, A.card = ∑ A ∈ Cfin, A.card + ∑ A ∈ Rset, A.card := by
        rw [← hunion, Finset.sum_union hdisj]
      have h1 : k * r ≤ ∑ A ∈ Cfin, A.card := by
        calc k * r = ∑ _A ∈ Cfin, r := by rw [Finset.sum_const, smul_eq_mul, hCfin_card]
          _ ≤ ∑ A ∈ Cfin, A.card := Finset.sum_le_sum fun A hA => hH_size A (hCfin_sub hA)
      have h2 : R * s ≤ ∑ A ∈ Rset, A.card := by
        calc R * s = ∑ _A ∈ Rset, s := by rw [Finset.sum_const, smul_eq_mul, hRset_card]
          _ ≤ ∑ A ∈ Rset, A.card := Finset.sum_le_sum fun A hA => he₀_min A hA
      have htot : k * r + R * s ≤ 2 * r * n := by linarith
      have hk_r : (2 * n - 2 * R + 1) * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
      have hRs_lt : R * s < R * (2 * r) := by
        have h1' : (2 * n - 2 * R + 1) * r + R * s ≤ 2 * r * n := by omega
        have h2R_le : 2 * R ≤ 2 * n := by omega
        zify [h2R_le] at h1' ⊢
        nlinarith
      have hs_lt : s < 2 * r := Nat.lt_of_mul_lt_mul_left hRs_lt
      omega
    have hCfin_sub_erase : Cfin ⊆ H.erase e₀ := fun A hA =>
      Finset.mem_erase.mpr ⟨fun hEq => he₀_notC (hEq ▸ hA), hCfin_sub hA⟩
    have hmeet : ∀ A ∈ Cfin, (e₀ ∩ A).Nonempty := by
      intro A hA
      have hAH : A ∈ H := hCfin_sub hA
      have hAC : (⟨A, hAH⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hA).2.choose_spec
      have he₀_notC' : (⟨e₀, he₀H⟩ : V) ∉ Cstar.supp := fun h =>
        he₀_notC (Finset.mem_filter.mpr ⟨he₀H, ⟨he₀H, h⟩⟩)
      have hne : (⟨e₀, he₀H⟩ : V) ≠ ⟨A, hAH⟩ := fun h => he₀_notC' (h ▸ hAC)
      have hnadj : ¬ (disjGraph H).Adj ⟨e₀, he₀H⟩ ⟨A, hAH⟩ := by
        intro hadj
        have hr1 := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        have hr2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨A, hAH⟩).mp hAC
        exact he₀_notC' ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨e₀, he₀H⟩).mpr (hr1.trans hr2))
      by_contra hnot
      exact hnadj ⟨hne, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)⟩
    have hhit := hit_card_le_sum_deg_outside H Cfin e₀ hCfin_sub_erase hmeet
    rw [hCfin_card] at hhit
    by_cases hs_small : s ≤ 2 * r - 2
    · have hdeg_out : ∀ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card ≤ 2 * r - 1 := by
        intro v hv
        have h1 : (H.filter (fun A => v ∈ A)).card =
            ((H.erase e₀).filter (fun A => v ∈ A)).card + 1 := by
          have hmem : e₀ ∈ H.filter (fun A => v ∈ A) := Finset.mem_filter.mpr ⟨he₀H, hv⟩
          have heq : (H.erase e₀).filter (fun A => v ∈ A) = (H.filter (fun A => v ∈ A)).erase e₀ := by
            ext A; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          have := Finset.card_pos.mpr ⟨e₀, hmem⟩
          omega
        have := hdegH v
        omega
      have hk_ub : k ≤ (2 * r - 2) * (2 * r - 1) := by
        calc k ≤ ∑ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card := hhit
          _ ≤ ∑ _v ∈ e₀, (2 * r - 1) := Finset.sum_le_sum hdeg_out
          _ = s * (2 * r - 1) := by simp [s]
          _ ≤ (2 * r - 2) * (2 * r - 1) := Nat.mul_le_mul_right _ hs_small
      exact cutoff_arith_hit_contra r k hr hk_min hk_ub
    · have hs_eq : s = 2 * r - 1 := by omega
      have hdeg_out : ∀ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card ≤ 2 * r - 2 := by
        intro v hv
        have h1 := vertex_deg_outside_block_le H hH_size hH_lin he₀H hv
        have h2 : n - s < (2 * r - 1) * (r - 1) := cutoff_arith_s_eq_2rm1 n r s hr hn hs_eq
        have h3 : ((H.erase e₀).filter (fun A => v ∈ A)).card * (r - 1) < (2 * r - 1) * (r - 1) :=
          lt_of_le_of_lt h1 h2
        have h4 : ((H.erase e₀).filter (fun A => v ∈ A)).card < 2 * r - 1 :=
          Nat.lt_of_mul_lt_mul_right h3
        omega
      have hk_ub : k ≤ (2 * r - 2) * (2 * r - 1) := by
        calc k ≤ ∑ v ∈ e₀, ((H.erase e₀).filter (fun A => v ∈ A)).card := hhit
          _ ≤ ∑ _v ∈ e₀, (2 * r - 2) := Finset.sum_le_sum hdeg_out
          _ = s * (2 * r - 2) := by simp [s]
          _ = (2 * r - 2) * (2 * r - 1) := by rw [hs_eq, mul_comm]
      exact cutoff_arith_hit_contra r k hr hk_min hk_ub
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator K hK_le_2n hno_viol
  exact coloring_of_disjoint_matching_card_le_two K hK_le_2n L R hL hR hLi hRi hLR hd

/-- Pair-coloring version of `pair_color_of_card_le_linear_frac` returning color classes of size `≤ 2`. -/
theorem pair_color_le2_of_card_le_linear_frac {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (hfrac : (3 * r - 2) * K.card ≤ (5 * r - 4) * n)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n,
      (∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      (∀ γ : Fin n, (K.attach.filter (fun A => c A = γ)).card ≤ 2) := by
  have hK_le_2n : K.card ≤ 2 * n := by
    have h1 : (5 * r - 4) * n ≤ (3 * r - 2) * (2 * n) := by
      have : 5 * r - 4 ≤ (3 * r - 2) * 2 := by omega
      calc (5 * r - 4) * n ≤ ((3 * r - 2) * 2) * n := Nat.mul_le_mul_right n this
        _ = (3 * r - 2) * (2 * n) := by ring
    exact Nat.le_of_mul_le_mul_left (hfrac.trans h1) (by omega)
  have hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
    intro H hHK
    by_contra hgt
    have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    obtain ⟨_, _, _, _, _, _, hH_frac, _, _, _⟩ := violator_lower_bounds H hr
      (fun A hA => hsize A (hHK hA)) (fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne) hviol
    have hle : (3 * r - 2) * H.card ≤ (3 * r - 2) * K.card :=
      Nat.mul_le_mul_left (3 * r - 2) (Finset.card_le_card hHK)
    omega
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator K hK_le_2n hno_viol
  exact coloring_of_disjoint_matching_card_le_two K hK_le_2n L R hL hR hLi hRi hLR hd

end E19Wave5

end

section

open Finset
open scoped Classical

namespace E19Agent9Subcubic

/-- Reverse-BFS list-coloring on a connected line-graph `E'` rooted at `e₂ ∈ E'`:
if `deg_{E'}(e₂) < |avail' e₂|` and `∀ e ∈ E' \ {e₂}, deg_{E'}(e) ≤ |avail' e|`,
then `E'` admits a proper list-coloring from `avail'`. -/
private lemma list_color_connected_rooted {n : ℕ} :
    ∀ k : ℕ, ∀ (E' : Finset (Finset (Fin n))) (avail' : Finset (Fin n) → Finset (Fin n))
      (e₂ : Finset (Fin n)),
      E'.card = k →
      e₂ ∈ E' →
      (∀ e ∈ E', Relation.ReflTransGen
        (fun x y => x ∈ E' ∧ y ∈ E' ∧ x ≠ y ∧ (x ∩ y).Nonempty) e e₂) →
      ((E'.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail' e₂).card →
      (∀ e ∈ E', e ≠ e₂ →
        ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail' e).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ e ∈ E', c e ∈ avail' e) ∧
        (∀ a ∈ E', ∀ b ∈ E', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  intro k
  induction k with
  | zero =>
    intro E' _ e₂ hEc he₂ _ _ _
    have := Finset.card_pos.mpr ⟨e₂, he₂⟩; omega
  | succ k ih =>
    intro E' avail' e₂ hEc he₂ hconn hroot hdeg
    by_cases hE1 : E' = {e₂}
    · have hpos : 0 < (avail' e₂).card := by omega
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
      refine ⟨fun _ => γ, fun e he => ?_, fun a ha b hb hne => ?_⟩
      · rw [hE1, Finset.mem_singleton] at he; rw [he]; exact hγ
      · rw [hE1, Finset.mem_singleton] at ha hb; exact (hne (ha.trans hb.symm)).elim
    · let stepS : Finset (Fin n) → Finset (Fin n) → Prop :=
        fun x y => x ∈ E' ∧ y ∈ E' ∧ x ≠ y ∧ (x ∩ y).Nonempty
      have hwalk : ∀ e ∈ E', ∃ d : ℕ, ∃ p : ℕ → Finset (Fin n),
          p 0 = e ∧ p d = e₂ ∧ ∀ i < d, stepS (p i) (p (i + 1)) := by
        intro e he
        have hr := hconn e he
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨0, fun _ => e₂, rfl, rfl, fun _ hi => by omega⟩
        | @head a c hab _ ihw =>
          obtain ⟨d, p, hp0, hpd, hp⟩ := ihw hab.2.1
          refine ⟨d + 1, fun i => if i = 0 then a else p (i - 1), by simp, by simp [hpd], ?_⟩
          intro i hi
          rcases i with _ | i
          · simpa [hp0] using hab
          · simpa using hp i (by omega)
      let dist : Finset (Fin n) → ℕ := fun e =>
        if h : e ∈ E' then Nat.find (hwalk e h) else 0
      have hdist_spec : ∀ e (he : e ∈ E'),
          ∃ p : ℕ → Finset (Fin n), p 0 = e ∧ p (dist e) = e₂ ∧ ∀ i < dist e, stepS (p i) (p (i + 1)) := by
        intro e he; dsimp only [dist]; rw [dif_pos he]; exact Nat.find_spec (hwalk e he)
      have hdist_min : ∀ e (he : e ∈ E') (d : ℕ),
          (∃ p : ℕ → Finset (Fin n), p 0 = e ∧ p d = e₂ ∧ ∀ i < d, stepS (p i) (p (i + 1))) →
          dist e ≤ d := by
        intro e he d h; dsimp only [dist]; rw [dif_pos he]; exact Nat.find_min' (hwalk e he) h
      have hdist_e2 : dist e₂ = 0 := by
        have := hdist_min e₂ he₂ 0 ⟨fun _ => e₂, rfl, rfl, fun _ hi => by omega⟩
        omega
      obtain ⟨emax, hemaxE, hmax⟩ := Finset.exists_max_image E' dist ⟨e₂, he₂⟩
      have hemax_ne : emax ≠ e₂ := by
        intro heq
        have hother : (E'.erase e₂).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hE1; ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx; by_contra hne
            have : x ∈ E'.erase e₂ := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [h] at this; exact Finset.notMem_empty _ this
          · rintro rfl; exact he₂
        obtain ⟨y, hy⟩ := hother
        have hyE : y ∈ E' := Finset.mem_of_mem_erase hy
        have hyne : y ≠ e₂ := (Finset.mem_erase.mp hy).1
        have hdy_le : dist y ≤ dist emax := hmax y hyE
        rw [heq, hdist_e2] at hdy_le
        obtain ⟨p, hp0, hpd, _⟩ := hdist_spec y hyE
        have hdy0 : dist y = 0 := by omega
        rw [hdy0] at hpd
        exact hyne (hp0.symm.trans hpd)
      have hdist_pos : 0 < dist emax := by
        by_contra h0
        obtain ⟨p, hp0, hpd, _⟩ := hdist_spec emax hemaxE
        have : dist emax = 0 := by omega
        rw [this] at hpd
        exact hemax_ne (hp0.symm.trans hpd)
      obtain ⟨p, hp0, hpd, hpstep⟩ := hdist_spec emax hemaxE
      have hstep0 : stepS emax (p 1) := hp0 ▸ hpstep 0 hdist_pos
      have hdeg_emax_pos : 1 ≤ ((E'.erase emax).filter (fun e' => (e' ∩ emax).Nonempty)).card :=
        Finset.card_pos.mpr ⟨p 1, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hstep0.2.2.1.symm, hstep0.2.1⟩, by rw [Finset.inter_comm]; exact hstep0.2.2.2⟩⟩
      have hav_emax_pos : 0 < (avail' emax).card := by
        have := hdeg emax hemaxE hemax_ne; omega
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hav_emax_pos
      -- Color emax FIRST with γ, then update lists on E'' := E'.erase emax!
      let E'' := E'.erase emax
      let avail'' : Finset (Fin n) → Finset (Fin n) := fun e =>
        if (e ∩ emax).Nonempty then (avail' e).erase γ else avail' e
      have hEr_card : E''.card = k := by
        dsimp only [E'']; have := Finset.card_erase_of_mem hemaxE; omega
      have he₂Er : e₂ ∈ E'' := Finset.mem_erase.mpr ⟨hemax_ne.symm, he₂⟩
      have hEr_conn : ∀ e ∈ E'',
          Relation.ReflTransGen (fun x y => x ∈ E'' ∧ y ∈ E'' ∧ x ≠ y ∧ (x ∩ y).Nonempty) e e₂ := by
        intro e he
        have heE : e ∈ E' := Finset.mem_of_mem_erase he
        obtain ⟨q, hq0, hqd, hqstep⟩ := hdist_spec e heE
        have hq_ne : ∀ i ≤ dist e, q i ≠ emax := by
          intro i hi hqeq
          by_cases hi0 : i = 0
          · subst hi0; rw [hq0] at hqeq
            exact (Finset.mem_erase.mp he).1 hqeq
          · have hsub_walk : ∃ r : ℕ → Finset (Fin n), r 0 = emax ∧ r (dist e - i) = e₂ ∧
                ∀ j < dist e - i, stepS (r j) (r (j + 1)) := by
              refine ⟨fun j => q (i + j), by simpa using hqeq, ?_, ?_⟩
              · dsimp only; have : i + (dist e - i) = dist e := by omega
                rw [this]; exact hqd
              · intro j hj
                dsimp only; have h1 : i + (j + 1) = (i + j) + 1 := by omega
                rw [h1]; exact hqstep (i + j) (by omega)
            have hle1 := hdist_min emax hemaxE (dist e - i) hsub_walk
            have hle2 := hmax e heE
            omega
        have hq_in : ∀ i ≤ dist e, q i ∈ E'' := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨hq_ne i hi, ?_⟩
          by_cases hi_eq : i = dist e
          · rw [hi_eq, hqd]; exact he₂
          · exact (hqstep i (by omega)).1
        have hgo : ∀ m ≤ dist e,
            Relation.ReflTransGen (fun x y => x ∈ E'' ∧ y ∈ E'' ∧ x ≠ y ∧ (x ∩ y).Nonempty) (q (dist e - m)) e₂ := by
          intro m
          induction m with
          | zero => intro _; rw [Nat.sub_zero, hqd]
          | succ m ihm =>
            intro hm
            have hs := hqstep (dist e - (m + 1)) (by omega)
            have hidx : dist e - (m + 1) + 1 = dist e - m := by omega
            rw [hidx] at hs
            exact Relation.ReflTransGen.head
              ⟨hq_in _ (by omega), hq_in _ (by omega), hs.2.2.1, hs.2.2.2⟩
              (ihm (by omega))
        have hfull := hgo (dist e) le_rfl
        rw [Nat.sub_self, hq0] at hfull
        exact hfull
      have hdeg_drop : ∀ e ∈ E'',
          ((E''.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card +
            (if (e ∩ emax).Nonempty then 1 else 0) =
          ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card := by
        intro e he
        have hene : e ≠ emax := (Finset.mem_erase.mp he).1
        have hemax_in : emax ∈ E'.erase e := Finset.mem_erase.mpr ⟨hene.symm, hemaxE⟩
        have heq_er : E''.erase e = (E'.erase e).erase emax := Finset.erase_right_comm
        rw [heq_er]
        by_cases hm : (e ∩ emax).Nonempty
        · rw [if_pos hm]
          have hm' : (emax ∩ e).Nonempty := by rwa [Finset.inter_comm]
          have hmem : emax ∈ (E'.erase e).filter (fun e' => (e' ∩ e).Nonempty) :=
            Finset.mem_filter.mpr ⟨hemax_in, hm'⟩
          have hfeq : ((E'.erase e).erase emax).filter (fun e' => (e' ∩ e).Nonempty) =
              ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).erase emax := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfeq, Finset.card_erase_add_one hmem]
        · rw [if_neg hm, add_zero]
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hx⟩, hxm⟩; exact ⟨hx, hxm⟩
          · rintro ⟨hx, hxm⟩
            refine ⟨⟨?_, hx⟩, hxm⟩
            intro hxeq; subst hxeq
            exact hm (by rwa [Finset.inter_comm])
      have hav_drop : ∀ e : Finset (Fin n),
          (avail' e).card ≤ (avail'' e).card + (if (e ∩ emax).Nonempty then 1 else 0) := by
        intro e
        dsimp only [avail'']
        split_ifs with hm
        · by_cases hγe : γ ∈ avail' e
          · have := Finset.card_erase_add_one hγe; omega
          · rw [Finset.erase_eq_of_notMem hγe]; omega
        · omega
      have hroot'' : ((E''.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail'' e₂).card := by
        have hd := hdeg_drop e₂ he₂Er
        have ha := hav_drop e₂
        omega
      have hdeg'' : ∀ e ∈ E'', e ≠ e₂ →
          ((E''.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail'' e).card := by
        intro e he hne
        have hd := hdeg_drop e he
        have ha := hav_drop e
        have hde := hdeg e (Finset.mem_of_mem_erase he) hne
        omega
      obtain ⟨c'', hc''_mem, hc''_prop⟩ := ih E'' avail'' e₂ hEr_card he₂Er hEr_conn hroot'' hdeg''
      let c : Finset (Fin n) → Fin n := fun e => if e = emax then γ else c'' e
      refine ⟨c, ?_, ?_⟩
      · intro e he
        dsimp only [c]
        split_ifs with heq
        · rw [heq]; exact hγ
        · have he'' : e ∈ E'' := Finset.mem_erase.mpr ⟨heq, he⟩
          have hmem := hc''_mem e he''
          dsimp only [avail''] at hmem
          split_ifs at hmem with hm
          · exact Finset.mem_of_mem_erase hmem
          · exact hmem
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq
        by_cases hae : a = emax
        · rw [if_pos hae] at hceq
          have hbe : b ≠ emax := fun h => hne (hae.trans h.symm)
          rw [if_neg hbe] at hceq
          have hb'' : b ∈ E'' := Finset.mem_erase.mpr ⟨hbe, hb⟩
          have hmem := hc''_mem b hb''
          have hbm : (b ∩ emax).Nonempty := by rw [← hae, Finset.inter_comm]; exact hmeet
          dsimp only [avail''] at hmem
          rw [if_pos hbm] at hmem
          exact (Finset.mem_erase.mp hmem).1 hceq.symm
        · rw [if_neg hae] at hceq
          by_cases hbe : b = emax
          · rw [if_pos hbe] at hceq
            have ha'' : a ∈ E'' := Finset.mem_erase.mpr ⟨hae, ha⟩
            have hmem := hc''_mem a ha''
            have ham : (a ∩ emax).Nonempty := hbe ▸ hmeet
            dsimp only [avail''] at hmem
            rw [if_pos ham] at hmem
            exact (Finset.mem_erase.mp hmem).1 hceq
          · rw [if_neg hbe] at hceq
            exact hc''_prop a (Finset.mem_erase.mpr ⟨hae, ha⟩) b (Finset.mem_erase.mpr ⟨hbe, hb⟩) hne hmeet hceq

/-- **Full Subcubic Edge-List Coloring Theorem (Theorem A Engine)**:
For any 2-graph `E` on `Fin n` with `Δ(E) ≤ 3` and list assignment `avail` satisfying
`2 + deg_E(u) + deg_E(v) ≤ 2 * |avail {u, v}|` for every edge `{u, v} ∈ E`,
`E` admits a proper edge-coloring from `avail` (using Vizing's theorem on 3-regular constant-list
components / bridgeless leaf-blocks, and reverse-BFS greedy on non-constant-list components). -/
private theorem list_color_subcubic_edges {n : ℕ} (hn : 0 < n)
    (hvizing3 : ∀ (E₀ : Finset (Finset (Fin n))),
      (∀ e ∈ E₀, e.card = 2) → (∀ v : Fin n, (E₀.filter (fun e => v ∈ e)).card ≤ 3) →
      ∃ c : E₀ → Fin 4, ∀ e₁ e₂ : E₀, e₁ ≠ e₂ → (e₁.val ∩ e₂.val).Nonempty → c e₁ ≠ c e₂) :
    ∀ k : ℕ, ∀ (E : Finset (Finset (Fin n))) (avail : Finset (Fin n) → Finset (Fin n)),
      E.card = k →
      (∀ e ∈ E, e.card = 2) →
      (∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ 3) →
      (∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        2 + (E.filter (fun e' => u ∈ e')).card + (E.filter (fun e' => v ∈ e')).card ≤ 2 * (avail e).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ e ∈ E, c e ∈ avail e) ∧
        (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro E avail hEc h2 hdeg3 hlist
    by_cases hE0 : E = ∅
    · exact ⟨fun _ => ⟨0, hn⟩, fun _ h => False.elim (by rw [hE0] at h; exact Finset.notMem_empty _ h),
        fun _ h => False.elim (by rw [hE0] at h; exact Finset.notMem_empty _ h)⟩
    have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
    -- Helper: line-graph degree of e = {u, v} in E equals deg_E(u) + deg_E(v) - 2!
    have hline_deg : ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card =
          (E.filter (fun e' => u ∈ e')).card + (E.filter (fun e' => v ∈ e')).card - 2 := by
      intro e he u hu v hv huv
      have he_eq : e = {u, v} := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ e := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2 e he])).symm
      let Su := (E.erase e).filter (fun e' => u ∈ e')
      let Sv := (E.erase e).filter (fun e' => v ∈ e')
      have hdisj : Disjoint Su Sv := by
        rw [Finset.disjoint_left]; intro e' h1 h2'
        have he'ne : e' ≠ e := (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
        have he'E : e' ∈ E := Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1
        have hsub : ({u, v} : Finset (Fin n)) ⊆ e' := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (Finset.mem_filter.mp h1).2
          · exact (Finset.mem_filter.mp h2').2
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2 e' he'E])
        exact he'ne (heq.symm.trans he_eq.symm)
      have hunion : Su ∪ Sv = (E.erase e).filter (fun e' => (e' ∩ e).Nonempty) := by
        ext e'; simp only [Su, Sv, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, h1⟩ | ⟨h, h2'⟩)
          · exact ⟨h, ⟨u, Finset.mem_inter.mpr ⟨h1, hu⟩⟩⟩
          · exact ⟨h, ⟨v, Finset.mem_inter.mpr ⟨h2', hv⟩⟩⟩
        · rintro ⟨h, ⟨x, hx⟩⟩
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          rw [he_eq] at hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact Or.inl ⟨h, hx1⟩
          · exact Or.inr ⟨h, hx1⟩
      have hSu_card : Su.card + 1 = (E.filter (fun e' => u ∈ e')).card := by
        have hfeq : Su = (E.filter (fun e' => u ∈ e')).erase e := by
          ext x; simp only [Su, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hu⟩)]
      have hSv_card : Sv.card + 1 = (E.filter (fun e' => v ∈ e')).card := by
        have hfeq : Sv = (E.filter (fun e' => v ∈ e')).erase e := by
          ext x; simp only [Sv, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hv⟩)]
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj] at hc
      omega
    -- Sub-helper: IH applies to ANY strict subset E₁ ⊂ E automatically!
    have hIH_sub : ∀ E₁ ⊂ E,
        ∃ c : Finset (Fin n) → Fin n,
          (∀ e ∈ E₁, c e ∈ avail e) ∧
          (∀ a ∈ E₁, ∀ b ∈ E₁, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
      intro E₁ hss
      have hsub : E₁ ⊆ E := hss.1
      have hlt : E₁.card < k := hEc ▸ Finset.card_lt_card hss
      refine ih E₁.card hlt E₁ avail rfl (fun e he => h2 e (hsub he))
        (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg3 v)) ?_
      intro e he u hu v hv huv
      have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e' => u ∈ e') hsub)
      have h2' := Finset.card_le_card (Finset.filter_subset_filter (fun e' => v ∈ e') hsub)
      have hl := hlist e (hsub he) u hu v hv huv
      omega
    -- Case 1: There exists an edge e₀ ∈ E with line-degree < (avail e₀).card (greedy peel!)
    by_cases hpeel : ∃ e₀ ∈ E, ((E.erase e₀).filter (fun e' => (e' ∩ e₀).Nonempty)).card < (avail e₀).card
    · obtain ⟨e₀, he₀E, hlt⟩ := hpeel
      have hss : E.erase e₀ ⊂ E := Finset.erase_ssubset he₀E
      obtain ⟨c', hc'_mem, hc'_prop⟩ := hIH_sub (E.erase e₀) hss
      let nbrs := (E.erase e₀).filter (fun e' => (e' ∩ e₀).Nonempty)
      let forb := nbrs.image c'
      have hforb_lt : forb.card < (avail e₀).card := Finset.card_image_le.trans_lt hlt
      have hex_γ : (avail e₀ \ forb).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
        omega
      obtain ⟨γ, hγ⟩ := hex_γ
      obtain ⟨hγ_av, hγ_not⟩ := Finset.mem_sdiff.mp hγ
      let c : Finset (Fin n) → Fin n := fun e => if e = e₀ then γ else c' e
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; split_ifs with heq
        · rw [heq]; exact hγ_av
        · exact hc'_mem e (Finset.mem_erase.mpr ⟨heq, he⟩)
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq
        by_cases ha0 : a = e₀
        · rw [if_pos ha0] at hceq
          have hb0 : b ≠ e₀ := fun h => hne (ha0.trans h.symm)
          rw [if_neg hb0] at hceq
          have hbm : (b ∩ e₀).Nonempty := by rw [← ha0, Finset.inter_comm]; exact hmeet
          exact hγ_not (hceq ▸ Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb0, hb⟩, hbm⟩))
        · rw [if_neg ha0] at hceq
          by_cases hb0 : b = e₀
          · rw [if_pos hb0] at hceq
            exact hγ_not (hceq.symm ▸ Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, ha⟩, hb0 ▸ hmeet⟩))
          · rw [if_neg hb0] at hceq
            exact hc'_prop a (Finset.mem_erase.mpr ⟨ha0, ha⟩) b (Finset.mem_erase.mpr ⟨hb0, hb⟩) hne hmeet hceq
    -- Now Case 1 failed: EVERY edge e = {u, v} ∈ E has deg_E(u) = 3, deg_E(v) = 3, line-deg = 4, and (avail e).card = 4!
    push Not at hpeel
    have h4_all : ∀ e ∈ E, ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card = 4 ∧ (avail e).card = 4 ∧
        ∀ v ∈ e, (E.filter (fun e' => v ∈ e')).card = 3 := by
      intro e he
      obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp (h2 e he)
      have hu : u ∈ e := heq ▸ by simp
      have hv : v ∈ e := heq ▸ by simp
      have hld := hline_deg e he u hu v hv huv
      have hl := hlist e he u hu v hv huv
      have hge := hpeel e he
      have hdu := hdeg3 u
      have hdv := hdeg3 v
      have hdu1 : 1 ≤ (E.filter (fun e' => u ∈ e')).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
      have hdv1 : 1 ≤ (E.filter (fun e' => v ∈ e')).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
      refine ⟨by omega, by omega, fun w hw => ?_⟩
      rw [heq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> omega
    -- Helper: Vizing 4-coloring of any subset C ⊆ E with a constant 4-list S
    have hconst_color : ∀ C ⊆ E, ∀ S : Finset (Fin n), S.card = 4 →
        ∃ c : Finset (Fin n) → Fin n,
          (∀ e ∈ C, c e ∈ S) ∧
          (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
      intro C hCE S hSc
      obtain ⟨cV, hcV⟩ := hvizing3 C (fun e he => h2 e (hCE he))
        (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hCE)).trans (hdeg3 v))
      let eS : S ≃ Fin 4 := S.equivFin.trans (finCongr hSc)
      let c : Finset (Fin n) → Fin n := fun e => if h : e ∈ C then (eS.symm (cV ⟨e, h⟩)).1 else ⟨0, hn⟩
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; rw [dif_pos he]; exact (eS.symm (cV ⟨e, he⟩)).2
      · intro a ha b hb hne hmeet hceq
        dsimp only [c] at hceq; rw [dif_pos ha, dif_pos hb] at hceq
        have hcVeq : cV ⟨a, ha⟩ = cV ⟨b, hb⟩ := eS.symm.injective (Subtype.ext hceq)
        exact hcV ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (Subtype.mk.inj h)) hmeet hcVeq
    -- Define line-graph step on any subset F
    let adjF : Finset (Finset (Fin n)) → Finset (Fin n) → Finset (Fin n) → Prop :=
      fun F x y => x ∈ F ∧ y ∈ F ∧ x ≠ y ∧ (x ∩ y).Nonempty
    -- Case 2a: E is disconnected in the line graph!
    by_cases hconn : ∀ a ∈ E, ∀ b ∈ E, Relation.ReflTransGen (adjF E) a b
    · -- Connected 3-regular graph!
      -- Case 2b: All lists avail e are equal!
      obtain ⟨e₀, he₀E⟩ := hEne
      by_cases hconst : ∀ e ∈ E, avail e = avail e₀
      · obtain ⟨c, hcm, hcp⟩ := hconst_color E (Finset.Subset.refl E) (avail e₀) (h4_all e₀ he₀E).2.1
        exact ⟨c, fun e he => by rw [hconst e he]; exact hcm e he, hcp⟩
      -- Helper: if e₁, e₂ ∈ E are adjacent, avail e₁ ≠ avail e₂, AND E.erase e₁ is connected, DONE via list_color_connected_rooted!
      have hnoncut_win : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → avail e₁ ≠ avail e₂ →
          (∀ e ∈ E.erase e₁, Relation.ReflTransGen (adjF (E.erase e₁)) e e₂) →
          ∃ c : Finset (Fin n) → Fin n,
            (∀ e ∈ E, c e ∈ avail e) ∧
            (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
        intro e₁ he₁E e₂ he₂E hne12 hmeet12 hdiff hconnEr
        have hγ_ex : (avail e₁ \ avail e₂).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have hsub := Finset.sdiff_eq_empty_iff_subset.mp h
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [(h4_all e₁ he₁E).2.1, (h4_all e₂ he₂E).2.1])
          exact hdiff heq
        obtain ⟨γ, hγ⟩ := hγ_ex
        obtain ⟨hγ1, hγ2⟩ := Finset.mem_sdiff.mp hγ
        let E' := E.erase e₁
        let avail' : Finset (Fin n) → Finset (Fin n) := fun e =>
          if (e ∩ e₁).Nonempty then (avail e).erase γ else avail e
        have he₂E' : e₂ ∈ E' := Finset.mem_erase.mpr ⟨hne12.symm, he₂E⟩
        have hdrop : ∀ e ∈ E',
            ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card +
              (if (e ∩ e₁).Nonempty then 1 else 0) = 4 := by
          intro e he
          have hene : e ≠ e₁ := (Finset.mem_erase.mp he).1
          have heE : e ∈ E := Finset.mem_of_mem_erase he
          have he₁in : e₁ ∈ E.erase e := Finset.mem_erase.mpr ⟨hene.symm, he₁E⟩
          have heq_er : E'.erase e = (E.erase e).erase e₁ := Finset.erase_right_comm
          rw [heq_er]
          have h4 := (h4_all e heE).1
          by_cases hm : (e ∩ e₁).Nonempty
          · rw [if_pos hm]
            have hm' : (e₁ ∩ e).Nonempty := by rwa [Finset.inter_comm]
            have hmem : e₁ ∈ (E.erase e).filter (fun e' => (e' ∩ e).Nonempty) :=
              Finset.mem_filter.mpr ⟨he₁in, hm'⟩
            have hfeq : ((E.erase e).erase e₁).filter (fun e' => (e' ∩ e).Nonempty) =
                ((E.erase e).filter (fun e' => (e' ∩ e).Nonempty)).erase e₁ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [hfeq, Finset.card_erase_add_one hmem, h4]
          · rw [if_neg hm, add_zero, ← h4]
            congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hx⟩, hxm⟩; exact ⟨hx, hxm⟩
            · rintro ⟨hx, hxm⟩
              refine ⟨⟨?_, hx⟩, hxm⟩
              intro hxeq; subst hxeq; exact hm (by rwa [Finset.inter_comm])
        have hroot : ((E'.erase e₂).filter (fun e => (e ∩ e₂).Nonempty)).card < (avail' e₂).card := by
          have hd := hdrop e₂ he₂E'
          have hm2 : (e₂ ∩ e₁).Nonempty := by rwa [Finset.inter_comm]
          rw [if_pos hm2] at hd
          have hav2 : avail' e₂ = avail e₂ := by
            dsimp only [avail']; rw [if_pos hm2, Finset.erase_eq_of_notMem hγ2]
          rw [hav2, (h4_all e₂ he₂E).2.1]
          omega
        have hdeg' : ∀ e ∈ E', e ≠ e₂ →
            ((E'.erase e).filter (fun e' => (e' ∩ e).Nonempty)).card ≤ (avail' e).card := by
          intro e he _
          have hd := hdrop e he
          have h4 := (h4_all e (Finset.mem_of_mem_erase he)).2.1
          dsimp only [avail']
          split_ifs with hm
          · rw [if_pos hm] at hd
            by_cases hγe : γ ∈ avail e
            · have := Finset.card_erase_add_one hγe; omega
            · rw [Finset.erase_eq_of_notMem hγe]; omega
          · rw [if_neg hm] at hd; omega
        obtain ⟨c', hc'_mem, hc'_prop⟩ := list_color_connected_rooted E'.card E' avail' e₂ rfl he₂E' hconnEr hroot hdeg'
        let c : Finset (Fin n) → Fin n := fun e => if e = e₁ then γ else c' e
        refine ⟨c, ?_, ?_⟩
        · intro e he; dsimp only [c]; split_ifs with heq
          · rw [heq]; exact hγ1
          · have hmem := hc'_mem e (Finset.mem_erase.mpr ⟨heq, he⟩)
            dsimp only [avail'] at hmem; split_ifs at hmem
            · exact Finset.mem_of_mem_erase hmem
            · exact hmem
        · intro a ha b hb hne hmeet hceq
          dsimp only [c] at hceq
          by_cases ha1 : a = e₁
          · rw [if_pos ha1] at hceq
            have hb1 : b ≠ e₁ := fun h => hne (ha1.trans h.symm)
            rw [if_neg hb1] at hceq
            have hmem := hc'_mem b (Finset.mem_erase.mpr ⟨hb1, hb⟩)
            have hbm : (b ∩ e₁).Nonempty := by rw [← ha1, Finset.inter_comm]; exact hmeet
            dsimp only [avail'] at hmem; rw [if_pos hbm] at hmem
            exact (Finset.mem_erase.mp hmem).1 hceq.symm
          · rw [if_neg ha1] at hceq
            by_cases hb1 : b = e₁
            · rw [if_pos hb1] at hceq
              have hmem := hc'_mem a (Finset.mem_erase.mpr ⟨ha1, ha⟩)
              have ham : (a ∩ e₁).Nonempty := hb1 ▸ hmeet
              dsimp only [avail'] at hmem; rw [if_pos ham] at hmem
              exact (Finset.mem_erase.mp hmem).1 hceq
            · rw [if_neg hb1] at hceq
              exact hc'_prop a (Finset.mem_erase.mpr ⟨ha1, ha⟩) b (Finset.mem_erase.mpr ⟨hb1, hb⟩) hne hmeet hceq
      -- Helper: on any connected subset F ⊆ E where avail is not constant, there exist adjacent e₁, e₂ ∈ F with avail e₁ ≠ avail e₂!
      have hex_adj_diff : ∀ (F : Finset (Finset (Fin n))),
          (∀ a ∈ F, ∀ b ∈ F, Relation.ReflTransGen (adjF F) a b) →
          (∃ a ∈ F, ∃ b ∈ F, avail a ≠ avail b) →
          ∃ e₁ ∈ F, ∃ e₂ ∈ F, e₁ ≠ e₂ ∧ (e₁ ∩ e₂).Nonempty ∧ avail e₁ ≠ avail e₂ := by
        intro F hFc ⟨a, haF, b, hbF, hdiff⟩
        have hr := hFc a haF b hbF
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact (hdiff rfl).elim
        | @head x y hxy _ ihw =>
          by_cases hxy_d : avail x ≠ avail y
          · exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2.1, hxy.2.2.2, hxy_d⟩
          · push Not at hxy_d
            exact ihw hxy.2.1 (hxy_d ▸ hdiff)
      -- Case 2c: Check if E has ANY cut-edge (bridge in the line graph)!
      let cutPairs : Finset (Finset (Fin n) × Finset (Finset (Fin n))) :=
        (E ×ˢ E.powerset).filter (fun p =>
          p.2 ⊆ E.erase p.1 ∧ p.2.Nonempty ∧ ((E.erase p.1) \ p.2).Nonempty ∧
          ∀ x ∈ p.2, ∀ y ∈ (E.erase p.1) \ p.2, Disjoint x y)
      by_cases hnocut : cutPairs = ∅
      · -- E is bridgeless! Pick ANY adjacent pair (e₁, e₂) with avail e₁ ≠ avail e₂!
        push Not at hconst
        obtain ⟨e', he'E, hdiff'⟩ := hconst
        obtain ⟨e₁, he₁E, e₂, he₂E, hne12, hmeet12, hdiff12⟩ :=
          hex_adj_diff E hconn ⟨e', he'E, e₀, he₀E, hdiff'⟩
        have hconnEr : ∀ e ∈ E.erase e₁, Relation.ReflTransGen (adjF (E.erase e₁)) e e₂ := by
          intro e he
          by_contra hnot
          let C₁ := (E.erase e₁).filter (fun x => Relation.ReflTransGen (adjF (E.erase e₁)) x e₂)
          let C₂ := (E.erase e₁) \ C₁
          have hC1_sub : C₁ ⊆ E.erase e₁ := Finset.filter_subset _ _
          have hC1_ne : C₁.Nonempty := ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne12.symm, he₂E⟩, Relation.ReflTransGen.refl⟩⟩
          have hC2_ne : C₂.Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hnot (Finset.mem_filter.mp h).2⟩⟩
          have hdisjC : ∀ x ∈ C₁, ∀ y ∈ C₂, Disjoint x y := by
            intro x hx y hy
            by_contra hnd
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨v, hvx, hvy⟩ := hnd
            have hxEr : x ∈ E.erase e₁ := (Finset.mem_filter.mp hx).1
            have hyEr : y ∈ E.erase e₁ := (Finset.mem_sdiff.mp hy).1
            have hyNot : ¬ Relation.ReflTransGen (adjF (E.erase e₁)) y e₂ :=
              fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
            have hne_xy : y ≠ x := fun h => hyNot (h ▸ (Finset.mem_filter.mp hx).2)
            exact hyNot (Relation.ReflTransGen.head ⟨hyEr, hxEr, hne_xy, ⟨v, Finset.mem_inter.mpr ⟨hvy, hvx⟩⟩⟩
              (Finset.mem_filter.mp hx).2)
          have hmem_cut : (e₁, C₁) ∈ cutPairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁E, Finset.mem_powerset.mpr (hC1_sub.trans (Finset.erase_subset _ _))⟩,
              hC1_sub, hC1_ne, hC2_ne, hdisjC⟩
          rw [hnocut] at hmem_cut
          exact Finset.notMem_empty _ hmem_cut
        exact hnoncut_win e₁ he₁E e₂ he₂E hne12 hmeet12 hdiff12 hconnEr
      · -- E has a cut-edge! Pick (e₁, C₁) ∈ cutPairs minimizing C₁.card!
        have hcut_ne : cutPairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnocut
        obtain ⟨⟨e₁, C₁⟩, hcut_mem, hcut_min⟩ := Finset.exists_min_image cutPairs (fun p => p.2.card) hcut_ne
        obtain ⟨hprod, hC1_sub, hC1_ne, hC2_ne, hC12_disj⟩ := Finset.mem_filter.mp hcut_mem
        have he₁E : e₁ ∈ E := (Finset.mem_product.mp hprod).1
        let C₂ := (E.erase e₁) \ C₁
        have hC1_E : C₁ ⊆ E := hC1_sub.trans (Finset.erase_subset _ _)
        have hC2_E : C₂ ⊆ E := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
        -- Find the unique attachment vertex a ∈ e₁ touching C₁ (and b ∈ e₁ touching C₂)!
        obtain ⟨u₁, v₁, huv₁, he₁_eq⟩ := Finset.card_eq_two.mp (h2 e₁ he₁E)
        have hex_touch_C1 : ∃ x ∈ C₁, (x ∩ e₁).Nonempty := by
          obtain ⟨x0, hx0⟩ := hC1_ne
          have hr := hconn x0 (hC1_E hx0) e₁ he₁E
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact ((Finset.mem_erase.mp (hC1_sub hx0)).1 rfl).elim
          | @head x y hxy _ ihw =>
            by_cases hyC1 : y ∈ C₁
            · exact ihw hyC1
            · have hy_e1 : y = e₁ := by
                by_contra hne
                have hyC2 : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxy.2.1⟩, hyC1⟩
                exact Finset.not_disjoint_iff.mpr (by obtain ⟨w, hw⟩ := hxy.2.2.2; exact ⟨w, Finset.mem_inter.mp hw⟩)
                  (hC12_disj x hx0 y hyC2)
              exact ⟨x, hx0, hy_e1 ▸ hxy.2.2.2⟩
        have hex_touch_C2 : ∃ y ∈ C₂, (y ∩ e₁).Nonempty := by
          obtain ⟨y0, hy0⟩ := hC2_ne
          have hr := hconn y0 (hC2_E hy0) e₁ he₁E
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact ((Finset.mem_erase.mp (Finset.mem_sdiff.mp hy0).1).1 rfl).elim
          | @head x y hxy _ ihw =>
            by_cases hyC2 : y ∈ C₂
            · exact ihw hyC2
            · have hy_e1 : y = e₁ := by
                by_contra hne
                have hyC1 : y ∈ C₁ := by
                  have hyEr : y ∈ E.erase e₁ := Finset.mem_erase.mpr ⟨hne, hxy.2.1⟩
                  by_contra hnot
                  exact hyC2 (Finset.mem_sdiff.mpr ⟨hyEr, hnot⟩)
                exact Finset.not_disjoint_iff.mpr (by obtain ⟨w, hw⟩ := hxy.2.2.2; exact ⟨w, (Finset.mem_inter.mp hw).2, (Finset.mem_inter.mp hw).1⟩)
                  (hC12_disj y hyC1 x hy0)
              exact ⟨x, hy0, hy_e1 ▸ hxy.2.2.2⟩
        -- Deduce unique vertex a ∈ e₁ touched by C₁ (the other vertex b ∈ e₁ is NOT in any edge of C₁!)
        have hattach : ∃ a b : Fin n, a ≠ b ∧ e₁ = {a, b} ∧
            (∀ x ∈ C₁, b ∉ x) ∧ (∀ y ∈ C₂, a ∉ y) := by
          obtain ⟨x1, hx1C1, ⟨a, ha⟩⟩ := hex_touch_C1
          obtain ⟨hax1, hae1⟩ := Finset.mem_inter.mp ha
          obtain ⟨y2, hy2C2, ⟨b, hb⟩⟩ := hex_touch_C2
          obtain ⟨hby2, hbe1⟩ := Finset.mem_inter.mp hb
          have hab : a ≠ b := by
            intro heq; subst heq
            exact Finset.disjoint_left.mp (hC12_disj x1 hx1C1 y2 hy2C2) hax1 hby2
          have he1_ab : e₁ = {a, b} := by
            have hsub : ({a, b} : Finset (Fin n)) ⊆ e₁ := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, h2 e₁ he₁E])).symm
          exact ⟨a, b, hab, he1_ab,
            fun x hx hbx => Finset.disjoint_left.mp (hC12_disj x hx y2 hy2C2) hbx hby2,
            fun y hy hay => Finset.disjoint_left.mp (hC12_disj x1 hx1C1 y hy) hax1 hay⟩
        obtain ⟨a, b, hab, he1_ab, hC1_nob, hC2_noa⟩ := hattach
        -- Check whether avail is constant on C₁!
        obtain ⟨c₀, hc₀C1⟩ := hC1_ne
        by_cases hC1_const : ∀ e ∈ C₁, avail e = avail c₀
        · -- Case β: avail is CONSTANT (= S, |S| = 4) on C₁!
          -- Color E_rest := E \ C₁ by IH, then Vizing-color C₁ with S and swap c_rest(e₁) away from vertex a!
          let Erest := E \ C₁
          have hErest_ss : Erest ⊂ E := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have hc0_in : c₀ ∈ Erest := heq ▸ hC1_E hc₀C1
            exact (Finset.mem_sdiff.mp hc0_in).2 hc₀C1
          obtain ⟨c_rest, hcr_mem, hcr_prop⟩ := hIH_sub Erest hErest_ss
          let S := avail c₀
          have hSc : S.card = 4 := (h4_all c₀ (hC1_E hc₀C1)).2.1
          obtain ⟨c1, hc1_mem, hc1_prop⟩ := hconst_color C₁ hC1_E S hSc
          -- At vertex a, C₁ has at most 2 edges (since deg_E(a) = 3 and e₁ ∈ E \ C₁ contains a!)
          let used_a : Finset (Fin n) := (C₁.filter (fun e => a ∈ e)).image c1
          have hused_lt : used_a.card < S.card := by
            have he₁_notC1 : e₁ ∉ C₁ := fun h => (Finset.mem_erase.mp (hC1_sub h)).1 rfl
            have hsub_a : C₁.filter (fun e => a ∈ e) ⊆ (E.filter (fun e => a ∈ e)).erase e₁ := by
              intro e he
              obtain ⟨heC1, hae⟩ := Finset.mem_filter.mp he
              exact Finset.mem_erase.mpr ⟨fun h => he₁_notC1 (h ▸ heC1), Finset.mem_filter.mpr ⟨hC1_E heC1, hae⟩⟩
            have hle := Finset.card_le_card hsub_a
            have ha_e1 : a ∈ e₁ := he1_ab ▸ by simp
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₁E, ha_e1⟩), (h4_all e₁ he₁E).2.2 a ha_e1] at hle
            exact Finset.card_image_le.trans_lt (by omega)
          have hδ_ex : (S \ used_a).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
            omega
          obtain ⟨δ, hδ⟩ := hδ_ex
          obtain ⟨hδS, hδ_not⟩ := Finset.mem_sdiff.mp hδ
          let γ₀ := c_rest e₁
          -- Swap γ₀ ↔ δ in c1 (only if γ₀ ∈ S!)
          let c1' : Finset (Fin n) → Fin n := fun e =>
            if γ₀ ∈ S then
              if c1 e = γ₀ then δ else if c1 e = δ then γ₀ else c1 e
            else c1 e
          have hc1'_mem : ∀ e ∈ C₁, c1' e ∈ S := by
            intro e he; dsimp only [c1']
            split_ifs with h1 h2' h3
            · exact hδS
            · exact h1
            · exact hc1_mem e he
            · exact hc1_mem e he
          have hc1'_prop : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → (x ∩ y).Nonempty → c1' x ≠ c1' y := by
            intro x hx y hy hne hmeet heq
            have hne_c := hc1_prop x hx y hy hne hmeet
            dsimp only [c1'] at heq
            by_cases hγS : γ₀ ∈ S
            · rw [if_pos hγS, if_pos hγS] at heq
              apply hne_c
              by_cases hx1 : c1 x = γ₀
              · rw [if_pos hx1] at heq
                by_cases hy1 : c1 y = γ₀
                · exact hx1.trans hy1.symm
                · rw [if_neg hy1] at heq
                  by_cases hy2 : c1 y = δ
                  · rw [if_pos hy2] at heq; exact (hy1 (hy2.trans heq)).elim
                  · rw [if_neg hy2] at heq; exact (hy2 heq.symm).elim
              · rw [if_neg hx1] at heq
                by_cases hx2 : c1 x = δ
                · rw [if_pos hx2] at heq
                  by_cases hy1 : c1 y = γ₀
                  · rw [if_pos hy1] at heq; exact (hx1 (hx2.trans heq.symm)).elim
                  · rw [if_neg hy1] at heq
                    by_cases hy2 : c1 y = δ
                    · exact hx2.trans hy2.symm
                    · rw [if_neg hy2] at heq; exact (hy1 heq.symm).elim
                · rw [if_neg hx2] at heq
                  by_cases hy1 : c1 y = γ₀
                  · rw [if_pos hy1] at heq; exact (hx2 heq).elim
                  · rw [if_neg hy1] at heq
                    by_cases hy2 : c1 y = δ
                    · rw [if_pos hy2] at heq; exact (hx1 heq).elim
                    · rw [if_neg hy2] at heq; exact heq
            · rw [if_neg hγS, if_neg hγS] at heq; exact hne_c heq
          have hc1'_no_γ0 : ∀ e ∈ C₁, a ∈ e → c1' e ≠ γ₀ := by
            intro e he hae hceq
            have hne_δ : c1 e ≠ δ := fun h => hδ_not (h ▸ Finset.mem_image_of_mem c1 (Finset.mem_filter.mpr ⟨he, hae⟩))
            dsimp only [c1'] at hceq
            by_cases hγS : γ₀ ∈ S
            · rw [if_pos hγS] at hceq
              by_cases h1 : c1 e = γ₀
              · rw [if_pos h1] at hceq
                -- δ = γ₀, impossible because h1 says c1 e = γ₀ = δ contradicting hne_δ!
                exact hne_δ (h1.trans hceq.symm)
              · rw [if_neg h1, if_neg hne_δ] at hceq; exact h1 hceq
            · rw [if_neg hγS] at hceq
              exact hγS (hceq ▸ hc1_mem e he)
          -- Combine c1' on C₁ and c_rest on Erest!
          let c : Finset (Fin n) → Fin n := fun e => if e ∈ C₁ then c1' e else c_rest e
          refine ⟨c, ?_, ?_⟩
          · intro e he; dsimp only [c]; split_ifs with h
            · rw [hC1_const e h]; exact hc1'_mem e h
            · exact hcr_mem e (Finset.mem_sdiff.mpr ⟨he, h⟩)
          · intro x hx y hy hne hmeet hceq
            dsimp only [c] at hceq
            by_cases hx1 : x ∈ C₁ <;> by_cases hy1 : y ∈ C₁
            · rw [if_pos hx1, if_pos hy1] at hceq
              exact hc1'_prop x hx1 y hy1 hne hmeet hceq
            · rw [if_pos hx1, if_neg hy1] at hceq
              -- y ∈ Erest = C₂ ∪ {e₁}. Since x ∈ C₁ and y intersects x, y CANNOT be in C₂, so y = e₁!
              have hye1 : y = e₁ := by
                by_contra hney
                have hyC2 : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hney, hy⟩, hy1⟩
                obtain ⟨w, hw⟩ := hmeet
                exact Finset.disjoint_left.mp (hC12_disj x hx1 y hyC2) (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
              -- Since x ∈ C₁ intersects e₁ = {a, b} and b ∉ x, we must have a ∈ x!
              have hax : a ∈ x := by
                obtain ⟨w, hw⟩ := hmeet
                obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hw
                rw [hye1, he1_ab] at hwy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwy
                rcases hwy with rfl | rfl
                · exact hwx
                · exact (hC1_nob x hx1 hwx).elim
              rw [hye1] at hceq
              exact hc1'_no_γ0 x hx1 hax hceq
            · rw [if_neg hx1, if_pos hy1] at hceq
              have hxe1 : x = e₁ := by
                by_contra hnex
                have hxC2 : x ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hnex, hx⟩, hx1⟩
                obtain ⟨w, hw⟩ := hmeet
                exact Finset.disjoint_left.mp (hC12_disj y hy1 x hxC2) (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
              have hay : a ∈ y := by
                obtain ⟨w, hw⟩ := hmeet
                obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hw
                rw [hxe1, he1_ab] at hwx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwx
                rcases hwx with rfl | rfl
                · exact hwy
                · exact (hC1_nob y hy1 hwy).elim
              rw [hxe1] at hceq
              exact hc1'_no_γ0 y hy1 hay hceq.symm
            · rw [if_neg hx1, if_neg hy1] at hceq
              exact hcr_prop x (Finset.mem_sdiff.mpr ⟨hx, hx1⟩) y (Finset.mem_sdiff.mpr ⟨hy, hy1⟩) hne hmeet hceq
        · -- Case α: avail is NOT constant on C₁!
          -- First prove C₁ is connected (since a is the unique attachment vertex of C₁ to E \ C₁!)
          have hC1_conn : ∀ x ∈ C₁, ∀ y ∈ C₁, Relation.ReflTransGen (adjF C₁) x y := by
            -- Every x ∈ C₁ reaches some edge of C₁ containing a, and any two edges containing a intersect at a!
            have hreach_a : ∀ x ∈ C₁, ∃ z ∈ C₁, a ∈ z ∧ Relation.ReflTransGen (adjF C₁) x z := by
              intro x hx
              have hr := hconn x (hC1_E hx) e₁ he₁E
              induction hr using Relation.ReflTransGen.head_induction_on with
              | refl => exact ((Finset.mem_erase.mp (hC1_sub hx)).1 rfl).elim
              | @head u' v' huv' _ ihw =>
                by_cases hvC1 : v' ∈ C₁
                · obtain ⟨z, hzC1, haz, hrz⟩ := ihw hvC1
                  exact ⟨z, hzC1, haz, Relation.ReflTransGen.head ⟨hx, hvC1, huv'.2.2.1, huv'.2.2.2⟩ hrz⟩
                · have hve1 : v' = e₁ := by
                    by_contra hne
                    have hvC2 : v' ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, huv'.2.1⟩, hvC1⟩
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    exact Finset.disjoint_left.mp (hC12_disj u' hx v' hvC2) (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
                  have hau' : a ∈ u' := by
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
                    rw [hve1, he1_ab] at hw2; simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
                    rcases hw2 with rfl | rfl
                    · exact hw1
                    · exact (hC1_nob u' hx hw1).elim
                  exact ⟨u', hx, hau', Relation.ReflTransGen.refl⟩
            intro x hx y hy
            obtain ⟨zx, hzx, hazx, hrx⟩ := hreach_a x hx
            obtain ⟨zy, hzy, hazy, hry⟩ := hreach_a y hy
            -- Reverse hry (since adjF C₁ is symmetric!)
            have hsym : ∀ u' v', Relation.ReflTransGen (adjF C₁) u' v' → Relation.ReflTransGen (adjF C₁) v' u' := by
              intro u' v' h
              induction h using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head p q hpq _ ihs =>
                exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
            by_cases hzeq : zx = zy
            · exact hrx.trans (hzeq ▸ hsym y zy hry)
            · exact (hrx.tail ⟨hzx, hzy, hzeq, ⟨a, Finset.mem_inter.mpr ⟨hazx, hazy⟩⟩⟩).trans (hsym y zy hry)
          push Not at hC1_const
          obtain ⟨c1', hc1'C1, hdiff_c1⟩ := hC1_const
          obtain ⟨e₁', he₁'C1, e₂', he₂'C1, hne12', hmeet12', hdiff12'⟩ :=
            hex_adj_diff C₁ hC1_conn ⟨c1', hc1'C1, c₀, hc₀C1, hdiff_c1⟩
          -- Prove E.erase e₁' IS connected (by minimality of C₁.card!)
          have he₁'E : e₁' ∈ E := hC1_E he₁'C1
          have he₂'E : e₂' ∈ E := hC1_E he₂'C1
          have hconnEr' : ∀ e ∈ E.erase e₁', Relation.ReflTransGen (adjF (E.erase e₁')) e e₂' := by
            intro e he
            by_contra hnot
            let D₁ := (E.erase e₁').filter (fun x => Relation.ReflTransGen (adjF (E.erase e₁')) x e₂')
            let D₂ := (E.erase e₁') \ D₁
            have hD1_sub : D₁ ⊆ E.erase e₁' := Finset.filter_subset _ _
            have hD1_ne : D₁.Nonempty := ⟨e₂', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne12'.symm, he₂'E⟩, Relation.ReflTransGen.refl⟩⟩
            have hD2_ne : D₂.Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hnot (Finset.mem_filter.mp h).2⟩⟩
            have hD12_disj : ∀ x ∈ D₁, ∀ y ∈ D₂, Disjoint x y := by
              intro x hx y hy
              by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
              obtain ⟨w, hwx, hwy⟩ := hnd
              have hxEr := (Finset.mem_filter.mp hx).1
              have hyEr := (Finset.mem_sdiff.mp hy).1
              have hyNot : ¬ Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' :=
                fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
              have hne_xy : y ≠ x := fun h => hyNot (h ▸ (Finset.mem_filter.mp hx).2)
              exact hyNot (Relation.ReflTransGen.head ⟨hyEr, hxEr, hne_xy, ⟨w, Finset.mem_inter.mpr ⟨hwy, hwx⟩⟩⟩
                (Finset.mem_filter.mp hx).2)
            -- Every y ∈ C₂ reaches e₁ inside C₂ ∪ {e₁} ⊆ E.erase e₁'
            have hC2_to_e1 : ∀ y ∈ C₂, Relation.ReflTransGen (adjF (E.erase e₁')) y e₁ := by
              intro y hy
              have hr := hconn y (hC2_E hy) e₁ he₁E
              induction hr using Relation.ReflTransGen.head_induction_on with
              | refl => exact Relation.ReflTransGen.refl
              | @head u' v' huv' _ ihw =>
                have hu'Er : u' ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ he₁'C1), hC2_E hy⟩
                by_cases hvC2 : v' ∈ C₂
                · have hv'Er : v' ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hvC2).2 (h ▸ he₁'C1), hC2_E hvC2⟩
                  exact Relation.ReflTransGen.head ⟨hu'Er, hv'Er, huv'.2.2.1, huv'.2.2.2⟩ (ihw hvC2)
                · have hve1 : v' = e₁ := by
                    by_contra hne
                    have hvC1 : v' ∈ C₁ := by
                      by_contra hnot1; exact hvC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, huv'.2.1⟩, hnot1⟩)
                    obtain ⟨w, hw⟩ := huv'.2.2.2
                    exact Finset.disjoint_left.mp (hC12_disj v' hvC1 u' hy) (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
                  have he1Er : e₁ ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hC1_sub he₁'C1)).1 h.symm, he₁E⟩
                  exact Relation.ReflTransGen.head ⟨hu'Er, he1Er, hve1 ▸ huv'.2.2.1, hve1 ▸ huv'.2.2.2⟩ Relation.ReflTransGen.refl
            have he1Er : e₁ ∈ E.erase e₁' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hC1_sub he₁'C1)).1 h.symm, he₁E⟩
            -- Whichever of D₁, D₂ does NOT contain e₁ is disjoint from C₂ ∪ {e₁}, hence ⊆ C₁.erase e₁', contradicting hcut_min!
            by_cases he1D1 : e₁ ∈ D₁
            · have hD2_sub_C1 : D₂ ⊆ C₁.erase e₁' := by
                intro y hy
                have hyEr : y ∈ E.erase e₁' := (Finset.mem_sdiff.mp hy).1
                have hyNotD1 : ¬ Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' :=
                  fun hr => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyEr, hr⟩)
                have hy_ne1 : y ≠ e₁ := fun h => hyNotD1 (h ▸ (Finset.mem_filter.mp he1D1).2)
                have hy_notC2 : y ∉ C₂ := fun hyC2 => hyNotD1 ((hC2_to_e1 y hyC2).trans (Finset.mem_filter.mp he1D1).2)
                have hyC1 : y ∈ C₁ := by
                  by_contra hnot1
                  exact hy_notC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne1, Finset.mem_of_mem_erase hyEr⟩, hnot1⟩)
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyEr).1, hyC1⟩
              have hD2_mem : (e₁', D₂) ∈ cutPairs := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁'E, Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset _ _))⟩,
                  Finset.sdiff_subset, hD2_ne, ?_, ?_⟩
                · have : (E.erase e₁') \ D₂ = D₁ := by
                    ext x; simp only [D₂, Finset.mem_sdiff]; constructor
                    · rintro ⟨hx, hnot⟩; by_contra h; exact hnot ⟨hx, h⟩
                    · intro hx; exact ⟨hD1_sub hx, fun h => h.2 hx⟩
                  rw [this]; exact hD1_ne
                · intro x hx y hy
                  have hyD1 : y ∈ D₁ := by
                    have hyEr := (Finset.mem_sdiff.mp hy).1
                    by_contra hnot1; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mpr ⟨hyEr, hnot1⟩)
                  exact (hD12_disj y hyD1 x hx).symm
              have hmin := hcut_min (e₁', D₂) hD2_mem
              have hlt := Finset.card_le_card hD2_sub_C1
              have her := Finset.card_erase_of_mem he₁'C1
              have hpos : 0 < C₁.card := Finset.card_pos.mpr ⟨c₀, hc₀C1⟩
              dsimp only at hmin; omega
            · -- e₁ ∉ D₁, so D₁ ⊆ C₁.erase e₁' (since any y ∈ C₂ reaching e₁ reaches D₂, wait: if y ∈ C₂ were in D₁, e₁ would be in D₁!)
              have hD1_sub_C1 : D₁ ⊆ C₁.erase e₁' := by
                intro y hy
                have hyEr : y ∈ E.erase e₁' := (Finset.mem_filter.mp hy).1
                have hy_reach : Relation.ReflTransGen (adjF (E.erase e₁')) y e₂' := (Finset.mem_filter.mp hy).2
                have hy_ne1 : y ≠ e₁ := fun h => he1D1 (h ▸ hy)
                have hy_notC2 : y ∉ C₂ := by
                  intro hyC2
                  -- Reverse hC2_to_e1 y hyC2 to go from e₁ to y, then to e₂'!
                  have hsym : ∀ u' v', Relation.ReflTransGen (adjF (E.erase e₁')) u' v' →
                      Relation.ReflTransGen (adjF (E.erase e₁')) v' u' := by
                    intro u' v' h
                    induction h using Relation.ReflTransGen.head_induction_on with
                    | refl => exact Relation.ReflTransGen.refl
                    | @head p q hpq _ ihs =>
                      exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
                  exact he1D1 (Finset.mem_filter.mpr ⟨he1Er, (hsym y e₁ (hC2_to_e1 y hyC2)).trans hy_reach⟩)
                have hyC1 : y ∈ C₁ := by
                  by_contra hnot1
                  exact hy_notC2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne1, Finset.mem_of_mem_erase hyEr⟩, hnot1⟩)
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyEr).1, hyC1⟩
              have hD1_mem : (e₁', D₁) ∈ cutPairs :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁'E, Finset.mem_powerset.mpr (hD1_sub.trans (Finset.erase_subset _ _))⟩,
                  hD1_sub, hD1_ne, hD2_ne, hD12_disj⟩
              have hmin := hcut_min (e₁', D₁) hD1_mem
              have hlt := Finset.card_le_card hD1_sub_C1
              have her := Finset.card_erase_of_mem he₁'C1
              have hpos : 0 < C₁.card := Finset.card_pos.mpr ⟨c₀, hc₀C1⟩
              dsimp only at hmin; omega
          exact hnoncut_win e₁' he₁'E e₂' he₂'E hne12' hmeet12' hdiff12' hconnEr'
    · -- Case 2a: E is DISCONNECTED! Split into connected component E₁ and E₂ := E \ E₁!
      push Not at hconn
      obtain ⟨a0, ha0E, b0, hb0E, hnot_reach⟩ := hconn
      let E₁ := E.filter (fun x => Relation.ReflTransGen (adjF E) x a0)
      let E₂ := E \ E₁
      have hE1_ss : E₁ ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hb0_in : b0 ∈ E₁ := heq ▸ hb0E
        have hsym : ∀ u' v', Relation.ReflTransGen (adjF E) u' v' → Relation.ReflTransGen (adjF E) v' u' := by
          intro u' v' h
          induction h using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head p q hpq _ ihs =>
            exact ihs.tail ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, by rw [Finset.inter_comm]; exact hpq.2.2.2⟩
        exact hnot_reach (hsym b0 a0 (Finset.mem_filter.mp hb0_in).2)
      have hE2_ss : E₂ ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
        have ha0_in : a0 ∈ E₂ := heq ▸ ha0E
        exact (Finset.mem_sdiff.mp ha0_in).2 (Finset.mem_filter.mpr ⟨ha0E, Relation.ReflTransGen.refl⟩)
      obtain ⟨c1, hc1_mem, hc1_prop⟩ := hIH_sub E₁ hE1_ss
      obtain ⟨c2, hc2_mem, hc2_prop⟩ := hIH_sub E₂ hE2_ss
      let c : Finset (Fin n) → Fin n := fun e => if e ∈ E₁ then c1 e else c2 e
      refine ⟨c, ?_, ?_⟩
      · intro e he; dsimp only [c]; split_ifs with h
        · exact hc1_mem e h
        · exact hc2_mem e (Finset.mem_sdiff.mpr ⟨he, h⟩)
      · intro x hx y hy hne hmeet hceq
        dsimp only [c] at hceq
        by_cases hx1 : x ∈ E₁ <;> by_cases hy1 : y ∈ E₁
        · rw [if_pos hx1, if_pos hy1] at hceq; exact hc1_prop x hx1 y hy1 hne hmeet hceq
        · have hy_r : Relation.ReflTransGen (adjF E) y a0 :=
            Relation.ReflTransGen.head ⟨hy, hx, hne.symm, by rw [Finset.inter_comm]; exact hmeet⟩ (Finset.mem_filter.mp hx1).2
          exact hy1 (Finset.mem_filter.mpr ⟨hy, hy_r⟩)
        · have hx_r : Relation.ReflTransGen (adjF E) x a0 :=
            Relation.ReflTransGen.head ⟨hx, hy, hne, hmeet⟩ (Finset.mem_filter.mp hy1).2
          exact hx1 (Finset.mem_filter.mpr ⟨hx, hx_r⟩)
        · rw [if_neg hx1, if_neg hy1] at hceq
          exact hc2_prop x (Finset.mem_sdiff.mpr ⟨hx, hx1⟩) y (Finset.mem_sdiff.mpr ⟨hy, hy1⟩) hne hmeet hceq

end E19Agent9Subcubic

end

section

namespace E19Fournier

open Finset
open scoped Classical

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma swapOpt_inj {C : ℕ} (α β : Fin C) :
    Function.Injective (fun o : Option (Fin C) =>
      match o with
      | none => none
      | some γ => some (if γ = α then β else if γ = β then α else γ)) := by
  rintro (a | a) (b | b) h
  · rfl
  · cases h
  · cases h
  · congr 1
    have h1 := Option.some.inj h
    by_cases ha1 : a = α <;> by_cases ha2 : a = β <;>
      by_cases hb1 : b = α <;> by_cases hb2 : b = β <;> simp_all

/-- Shifting a Vizing fan `f : Fin (k + 1) → Fin n` centered at `u` when `β` is free at both `u`
and `f (Fin.last k)` extends a proper coloring of `E'` to `insert {u, v₀} E'`. -/
private lemma vizing_shift_fan {n C : ℕ} (E' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2 : ∀ e ∈ E', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (hnot : ({u, v₀} : Finset (Fin n)) ∉ E')
    (k : ℕ) (f : Fin (k + 1) → Fin n)
    (hf0 : f 0 = v₀)
    (hfinj : Function.Injective f)
    (hfne : ∀ i : Fin (k + 1), f i ≠ u)
    (hfan : ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)
    (β : Fin C)
    (hβu : ∀ z, col u z ≠ some β)
    (hβk : ∀ z, col (f (Fin.last k)) z ≠ some β) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  have hcol_self : ∀ x, col x x = none := by
    intro x
    by_contra hne
    have hs : (col x x).isSome := Option.isSome_iff_ne_none.mpr hne
    have hmem : ({x, x} : Finset (Fin n)) ∈ E' := (hsupp x x).mp hs
    have hc := h2 _ hmem
    simp at hc
  let col' : Fin n → Fin n → Option (Fin C) := fun x y =>
    if h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i then
      let i := h1.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else if h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i then
      let i := h2.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else col x y
  have hcol'_uf : ∀ i : Fin (k + 1),
      col' u (f i) = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_pos h1]
    have hch : h1.2.choose = i := hfinj h1.2.choose_spec.symm
    simp only [hch]
  have hcol'_fu : ∀ i : Fin (k + 1),
      col' (f i) u = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : ¬ (f i = u ∧ ∃ j : Fin (k + 1), u = f j) := fun h => hfne i h.1
    have h2 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_neg h1, dif_pos h2]
    have hch : h2.2.choose = i := hfinj h2.2.choose_spec.symm
    simp only [hch]
  have hcol'_other : ∀ x y, ¬ (x = u ∧ ∃ i : Fin (k + 1), y = f i) →
      ¬ (y = u ∧ ∃ i : Fin (k + 1), x = f i) → col' x y = col x y := by
    intro x y h1 h2
    dsimp only [col']
    rw [dif_neg h1, dif_neg h2]
  have hsymm' : ∀ x y, col' x y = col' y x := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i, hcol'_fu i]
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i, hcol'_uf i]
      · rw [hcol'_other x y h1 h2, hcol'_other y x h2 h1, hsymm]
  have hfan_some : ∀ i : Fin k, (col u (f i.succ)).isSome := by
    intro i; obtain ⟨γ, hγ, _⟩ := hfan i; rw [hγ]; rfl
  have hfan_mem : ∀ i : Fin (k + 1), 0 < i.val → ({u, f i} : Finset (Fin n)) ∈ E' := by
    intro i hi
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rw [← hsupp u (f i), ← hj]
    exact hfan_some j
  have hsupp' : ∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E' := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i]
      constructor
      · intro _
        rw [Finset.mem_insert]
        by_cases hi0 : i.val = 0
        · left; have : i = 0 := Fin.ext hi0; rw [this, hf0]
        · right; exact hfan_mem i (by omega)
      · intro _
        split_ifs with hik
        · exact hfan_some ⟨i.val, hik⟩
        · rfl
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i]
        constructor
        · intro _
          rw [Finset.mem_insert]
          by_cases hi0 : i.val = 0
          · left; rw [Finset.pair_comm]; have : i = 0 := Fin.ext hi0; rw [this, hf0]
          · right; rw [Finset.pair_comm]; exact hfan_mem i (by omega)
        · intro _
          split_ifs with hik
          · exact hfan_some ⟨i.val, hik⟩
          · rfl
      · rw [hcol'_other x y h1 h2, hsupp x y, Finset.mem_insert]
        constructor
        · intro h; exact Or.inr h
        · rintro (heq | hmem)
          · exfalso
            have hx : x ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            have hy : y ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
            · exact h1 ⟨hx, 0, hy.trans hf0.symm⟩
            · exact h2 ⟨hy, 0, hx.trans hf0.symm⟩
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
          · exact hmem
  have hprop' : ∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂ := by
    intro x y₁ y₂ γ hγ1 hγ2
    by_cases hxu : x = u
    · subst hxu
      by_cases hy1 : ∃ i : Fin (k + 1), y₁ = f i <;> by_cases hy2 : ∃ j : Fin (k + 1), y₂ = f j
      · rcases hy1 with ⟨i, rfl⟩; rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf i] at hγ1; rw [hcol'_uf j] at hγ2
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · rw [dif_pos hi] at hγ1; rw [dif_pos hj] at hγ2
          have hfeq := hprop x _ _ γ hγ1 hγ2
          have hidx := congrArg Fin.val (hfinj hfeq)
          exact congrArg f (Fin.ext (by dsimp only at hidx; omega))
        · rw [dif_pos hi] at hγ1; rw [dif_neg hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu _ (hβeq ▸ hγ1)).elim
        · rw [dif_neg hi] at hγ1; rw [dif_pos hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu _ (hβeq ▸ hγ2)).elim
        · exact congrArg f (Fin.ext (by omega))
      · rcases hy1 with ⟨i, rfl⟩
        rw [hcol'_uf i] at hγ1
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        split_ifs at hγ1 with hi
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy2 ⟨⟨i.val + 1, by omega⟩, hfeq.symm⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu y₂ (hβeq ▸ hγ2)).elim
      · rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf j] at hγ2
        have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        split_ifs at hγ2 with hj
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy1 ⟨⟨j.val + 1, by omega⟩, hfeq⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu y₁ (hβeq ▸ hγ1)).elim
      · have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
    · by_cases hxf : ∃ i : Fin (k + 1), x = f i
      · rcases hxf with ⟨i, rfl⟩
        by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u
        · exact hy1.trans hy2.symm
        · subst hy1
          rw [hcol'_fu i] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          split_ifs at hγ1 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ1.symm.trans hγ₀)
            exact (hfree y₂ (hγeq ▸ hγ2)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ1).symm
            exact (hβk y₂ (hik ▸ hβeq ▸ hγ2)).elim
        · subst hy2
          rw [hcol'_fu i] at hγ2
          rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          split_ifs at hγ2 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ2.symm.trans hγ₀)
            exact (hfree y₁ (hγeq ▸ hγ1)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ2).symm
            exact (hβk y₁ (hik ▸ hβeq ▸ hγ1)).elim
        · rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          exact hprop (f i) y₁ y₂ γ hγ1 hγ2
      · rw [hcol'_other x y₁ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ1
        rw [hcol'_other x y₂ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
  exact ⟨col', hsymm', hsupp', hprop'⟩

/-- In the `(α, β)`-Kempe component of `u` (where `α` is free at `u`), there is at most one
vertex `z ≠ u` where `β` is free. -/
private lemma kempe_unique_free_endpoint {n C : ℕ}
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (u : Fin n) (α β : Fin C) (_hαβ : α ≠ β)
    (hαu : ∀ w, col u w ≠ some α)
    (z₁ z₂ : Fin n) (hz₁ne : z₁ ≠ u) (hz₂ne : z₂ ≠ u)
    (hz₁r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₁)
    (hz₂r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₂)
    (hβ1 : ∀ w, col z₁ w ≠ some β)
    (hβ2 : ∀ w, col z₂ w ≠ some β) :
    z₁ = z₂ := by
  let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
  have hmin_walk : ∀ z, z ≠ u → Relation.ReflTransGen Hstep u z → (∀ w, col z w ≠ some β) →
      ∃ L : ℕ, ∃ p : ℕ → Fin n, p 0 = u ∧ p L = z ∧ L % 2 = 0 ∧ 0 < L ∧
        ∀ i < L, (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
                 (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
    intro z hzne hzr hβz
    have hex := exists_walk_of_rtg hzr
    set L := Nat.find hex
    obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
    have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
      intro i hi heq
      apply Nat.find_min hex (show L - 2 < L by omega)
      refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
      · dsimp only
        split_ifs with hji
        · have h1 : L - 2 = i := by omega
          have h2 : i + 2 = L := by omega
          rw [h1, ← heq, h2, hpL]
        · have : L - 2 + 2 = L := by omega
          rw [this, hpL]
      · intro j hj
        by_cases h1 : j < i
        · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
        · by_cases h2 : j = i
          · subst h2
            have hle1 : ¬ j + 1 ≤ j := by omega
            simp only [le_refl, ↓reduceIte, hle1]
            rw [← heq]
            exact hp (j + 2) (by omega)
          · have hle0 : ¬ j ≤ i := by omega
            have hle1 : ¬ j + 1 ≤ i := by omega
            simp only [hle0, hle1, ↓reduceIte]
            have : j + 1 + 2 = (j + 2) + 1 := by omega
            rw [this]
            exact hp (j + 2) (by omega)
    have hstep_col : ∀ i < L,
        (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
        (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
      intro i
      induction i with
      | zero =>
        intro h0
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rcases hp 0 h0 with hα | hβ
        · rw [hp0] at hα; exact (hαu _ hα).elim
        · exact hβ
      | succ i ih =>
        intro hi
        obtain ⟨heven, hodd⟩ := ih (by omega)
        constructor
        · intro hmod
          have hprev := hodd (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some α := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) α hα hsym
            exact hnoback i (by omega) heq
          · exact hβ
        · intro hmod
          have hprev := heven (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exact hα
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some β := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) β hβ hsym
            exact hnoback i (by omega) heq
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : Nat.find hex = 0 := by change L = 0; omega
      rw [hL0] at hpL; exact hzne (hpL.symm.trans hp0)
    have hLeven : L % 2 = 0 := by
      by_contra hodd
      have hlast := (hstep_col (L - 1) (by omega)).1 (by omega)
      have hL1 : L - 1 + 1 = L := by omega
      rw [hL1, hpL, hsymm] at hlast
      exact hβz _ hlast
    exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_col⟩
  obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk z₁ hz₁ne hz₁r hβ1
  obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk z₂ hz₂ne hz₂r hβ2
  have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
    intro t
    induction t with
    | zero => intro _ _; exact hp₁0.trans hp₂0.symm
    | succ t ih =>
      intro ht1 ht2
      have heq := ih (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one t with hm | hm
      · have h1 := (hp₁ t (by omega)).1 hm
        have h2 := (hp₂ t (by omega)).1 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) β h1 h2
      · have h1 := (hp₁ t (by omega)).2 hm
        have h2 := (hp₂ t (by omega)).2 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) α h1 h2
  by_cases hlt1 : L₁ < L₂
  · exfalso
    have h1 := hagree L₁ le_rfl (by omega)
    have hstep := (hp₂ L₁ hlt1).1 hL₁ev
    rw [← h1, hp₁L] at hstep
    exact hβ1 _ hstep
  · by_cases hlt2 : L₂ < L₁
    · exfalso
      have h2 := hagree L₂ (by omega) le_rfl
      have hstep := (hp₁ L₂ hlt2).1 hL₂ev
      rw [h2, hp₂L] at hstep
      exact hβ2 _ hstep
    · have hLeq : L₁ = L₂ := by omega
      have h3 := hagree L₁ le_rfl (by omega)
      rw [hp₁L, hLeq, hp₂L] at h3
      exact h3


private lemma free_color_of_deg_lt {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (x : Fin n) (hdeg : (E''.filter (fun e => x ∈ e)).card < C) :
    ∃ γ : Fin C, ∀ z, col x z ≠ some γ := by
  classical
  let used : Finset (Fin C) :=
    (Finset.univ : Finset (Fin n)).biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})
  have hcard_le : used.card ≤ (E''.filter (fun e => x ∈ e)).card := by
    let nbrs : Finset (Fin n) := Finset.univ.filter (fun z => (col x z).isSome)
    have hsub : used ⊆ nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ}) := by
      intro γ hγ
      rw [Finset.mem_biUnion] at hγ ⊢
      obtain ⟨z, _, hz⟩ := hγ
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
      cases hcz : col x z with
      | none => rw [hcz] at hz; exact (Finset.notMem_empty _ hz).elim
      | some _ => rfl
    have h1 : used.card ≤ nbrs.card := by
      refine (Finset.card_le_card hsub).trans ?_
      calc (nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})).card
          ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin C)) | some γ => {γ}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ nbrs, (1 : ℕ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          cases col x z <;> simp
        _ = nbrs.card := by simp
    have h2n : nbrs.card ≤ (E''.filter (fun e => x ∈ e)).card := by
      refine Finset.card_le_card_of_injOn (fun z => ({x, z} : Finset (Fin n))) ?_ ?_
      · intro z hz
        have hs := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨(hsupp x z).mp hs, by simp⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        have hne1 : x ≠ z₁ := by
          intro h; subst h
          have := h2'' _ ((hsupp x x).mp (Finset.mem_filter.mp hz₁).2); simp at this
        have hz1m : z₁ ∈ ({x, z₂} : Finset (Fin n)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
        exact hz1m.resolve_left hne1.symm
    exact h1.trans h2n
  have hlt : used.card < (Finset.univ : Finset (Fin C)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ, fun z hz => hγ ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩

/-- Single-edge Vizing fan-and-Kempe insertion with `C` colors: requires a free color only at `u`,
`v₀`, and every already-colored neighbor of `u`. -/
lemma vizing_insert_edge {n C : ℕ} (E'' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2'' : ∀ e ∈ E'', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (he₀ : ({u, v₀} : Finset (Fin n)) ∉ E'')
    (hdeg_u : (E''.filter (fun e => u ∈ e)).card < C)
    (hdeg_v0 : (E''.filter (fun e => v₀ ∈ e)).card < C)
    (hdeg_nbr : ∀ w, ({u, w} : Finset (Fin n)) ∈ E'' → (E''.filter (fun e => w ∈ e)).card < C) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E'') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  classical
  let FanP : ℕ → Prop := fun k =>
    ∃ f : Fin (k + 1) → Fin n, f 0 = v₀ ∧ Function.Injective f ∧
      (∀ i : Fin (k + 1), f i ≠ u) ∧
      ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ
  have hFan0 : FanP 0 := ⟨fun _ => v₀, rfl, fun a b _ => Fin.ext (by omega),
    fun _ => huv₀.symm, fun i => Fin.elim0 i⟩
  have hFan_bd : ∀ k, FanP k → k < n := by
    rintro k ⟨f, _, hfinj, _, _⟩
    have hle := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hle; omega
  let validKs : Finset ℕ := (Finset.range n).filter FanP
  have hne_ks : validKs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd 0 hFan0), hFan0⟩⟩
  let k := validKs.max' hne_ks
  have hk_mem : k ∈ validKs := Finset.max'_mem validKs hne_ks
  have hk_fan : FanP k := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ k', FanP k' → k' ≤ k := fun k' hk' =>
    Finset.le_max' validKs k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd k' hk'), hk'⟩)
  obtain ⟨f, hf0, hfinj, hfne, hfan⟩ := hk_fan
  have hdeg_last : (E''.filter (fun e => f (Fin.last k) ∈ e)).card < C := by
    by_cases hk0 : k = 0
    · have hfl : f (Fin.last k) = v₀ := by
        have : Fin.last k = 0 := Fin.ext (by simp [Fin.last, hk0])
        rw [this, hf0]
      rw [hfl]; exact hdeg_v0
    · let ilast : Fin k := ⟨k - 1, by omega⟩
      obtain ⟨γ, hγ, _⟩ := hfan ilast
      have hfl : f ilast.succ = f (Fin.last k) := by
        congr 1; exact Fin.ext (by simp [ilast, Fin.succ, Fin.last]; omega)
      rw [hfl] at hγ
      exact hdeg_nbr (f (Fin.last k)) ((hsupp u (f (Fin.last k))).mp (by rw [hγ]; rfl))
  obtain ⟨β, hβk⟩ := free_color_of_deg_lt E'' col hsupp h2'' (f (Fin.last k)) hdeg_last
  by_cases hβu : ∀ z, col u z ≠ some β
  · exact vizing_shift_fan E'' col hsymm hsupp hprop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan β hβu hβk
  · push Not at hβu
    obtain ⟨w, hwβ⟩ := hβu
    have hw_in_f : ∃ j : Fin (k + 1), f j = w := by
      by_contra hno
      push Not at hno
      have hwu : w ≠ u := by
        intro h; subst h
        have := h2'' _ ((hsupp w w).mp (by rw [hwβ]; rfl)); simp at this
      let f' : Fin (k + 2) → Fin n := fun i =>
        if hi : i.val < k + 1 then f ⟨i.val, hi⟩ else w
      have hFan_succ : FanP (k + 1) := by
        refine ⟨f', by simp [f', hf0], ?_, ?_, ?_⟩
        · intro a b hab
          dsimp only [f'] at hab
          by_cases ha : a.val < k + 1 <;> by_cases hb : b.val < k + 1
          · rw [dif_pos ha, dif_pos hb] at hab
            have hveq : (⟨a.val, ha⟩ : Fin (k + 1)).val = (⟨b.val, hb⟩ : Fin (k + 1)).val := congrArg Fin.val (hfinj hab)
            exact Fin.ext hveq
          · rw [dif_pos ha, dif_neg hb] at hab; exact (hno ⟨a.val, ha⟩ hab).elim
          · rw [dif_neg ha, dif_pos hb] at hab; exact (hno ⟨b.val, hb⟩ hab.symm).elim
          · exact Fin.ext (by omega)
        · intro i; dsimp only [f']; split_ifs with hi
          · exact hfne ⟨i.val, hi⟩
          · exact hwu
        · intro i
          by_cases hik : i.val < k
          · have h1 : f' i.succ = f ⟨i.val + 1, by omega⟩ := by
              dsimp only [f', Fin.succ]; rw [dif_pos (by omega)]
            have h2 : f' i.castSucc = f ⟨i.val, by omega⟩ := by
              dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]; rfl
            rw [h1, h2]; exact hfan ⟨i.val, hik⟩
          · have hik' : i.val = k := by omega
            have h1 : f' i.succ = w := by
              dsimp only [f', Fin.succ]; rw [dif_neg (by omega)]
            have h2 : f' i.castSucc = f (Fin.last k) := by
              dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]
              congr 1; exact Fin.ext (by simp [Fin.castSucc, Fin.last, hik'])
            rw [h1, h2]; exact ⟨β, hwβ, hβk⟩
      have := hk_max (k + 1) hFan_succ; omega
    obtain ⟨j, rfl⟩ := hw_in_f
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = 0 := Fin.ext (show j.val = 0 by omega)
      rw [hj0, hf0] at hwβ
      exact he₀ ((hsupp u v₀).mp (by rw [hwβ]; rfl))
    have hj_lt : j.val < k := by
      by_contra hge
      have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hjk, hsymm] at hwβ
      exact hβk u hwβ
    let j_prev : Fin k := ⟨j.val - 1, by omega⟩
    have hjp_succ : j_prev.succ = j := Fin.ext (by dsimp [j_prev]; omega)
    have hβ_jprev : ∀ z, col (f j_prev.castSucc) z ≠ some β := by
      obtain ⟨γ, hγ, hfree⟩ := hfan j_prev
      rw [hjp_succ] at hγ
      have hγβ : γ = β := Option.some.inj (hγ.symm.trans hwβ)
      exact hγβ ▸ hfree
    obtain ⟨α, hαu⟩ := free_color_of_deg_lt E'' col hsupp h2'' u hdeg_u
    have hαβ : α ≠ β := fun h => hαu (f j) (h ▸ hwβ)
    let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
    let Reach : Fin n → Prop := Relation.ReflTransGen Hstep u
    have hreach_edge : ∀ x y, (col x y = some α ∨ col x y = some β) → (Reach x ↔ Reach y) := by
      intro x y hxy
      refine ⟨fun h => h.tail hxy, fun h => h.tail ?_⟩
      show col y x = some α ∨ col y x = some β
      rwa [hsymm]
    let swapC : Fin C → Fin C := fun γ => if γ = α then β else if γ = β then α else γ
    let col2 : Fin n → Fin n → Option (Fin C) := fun x y =>
      if Reach x ∧ (col x y = some α ∨ col x y = some β) then
        match col x y with | none => none | some γ => some (swapC γ)
      else col x y
    have hcol2_symm : ∀ x y, col2 x y = col2 y x := by
      intro x y
      dsimp only [col2]
      by_cases hxy : col x y = some α ∨ col x y = some β
      · have hyx : col y x = some α ∨ col y x = some β := by rwa [hsymm]
        rw [hsymm x y]
        by_cases hrx : Reach x
        · have hry : Reach y := (hreach_edge x y hxy).mp hrx
          simp only [hrx, hry, hyx, and_self, ↓reduceIte]
        · have hry : ¬ Reach y := fun h => hrx ((hreach_edge x y hxy).mpr h)
          simp only [hrx, hry, false_and, ↓reduceIte]
      · simp only [hxy, and_false, ↓reduceIte, hsymm]
    have hcol2_supp : ∀ x y, (col2 x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'' := by
      intro x y
      rw [← hsupp x y]
      dsimp only [col2]
      split_ifs with h
      · cases hcz : col x y <;> simp
      · rfl
    have hcol2_prop : ∀ x y₁ y₂ γ, col2 x y₁ = some γ → col2 x y₂ = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h1 h2'
      dsimp only [col2] at h1 h2'
      by_cases hrx : Reach x
      · have hsimp : ∀ y, (if Reach x ∧ (col x y = some α ∨ col x y = some β) then
            match col x y with | none => none | some δ => some (swapC δ) else col x y) =
            (match col x y with | none => none | some δ => some (swapC δ)) := by
          intro y
          by_cases hc : col x y = some α ∨ col x y = some β
          · simp [hrx, hc]
          · simp only [hrx, hc, and_false, ↓reduceIte]
            cases hcy : col x y with
            | none => rfl
            | some δ =>
              have hd1 : δ ≠ α := fun h => hc (Or.inl (by rw [hcy, h]))
              have hd2 : δ ≠ β := fun h => hc (Or.inr (by rw [hcy, h]))
              simp [swapC, hd1, hd2]
        rw [hsimp y₁] at h1; rw [hsimp y₂] at h2'
        have heq : col x y₁ = col x y₂ := by
          cases hcy1 : col x y₁ with
          | none => rw [hcy1] at h1; cases h1
          | some δ₁ =>
            cases hcy2 : col x y₂ with
            | none => rw [hcy2] at h2'; cases h2'
            | some δ₂ =>
              rw [hcy1] at h1; rw [hcy2] at h2'
              have hs := Option.some.inj (h1.trans h2'.symm)
              congr 1
              dsimp only [swapC] at hs
              by_cases h1a : δ₁ = α
              · rw [if_pos h1a] at hs
                by_cases h2a : δ₂ = α
                · exact h1a.trans h2a.symm
                · rw [if_neg h2a] at hs
                  by_cases h2b : δ₂ = β
                  · rw [if_pos h2b] at hs; exact (hαβ hs.symm).elim
                  · rw [if_neg h2b] at hs; exact (h2b hs.symm).elim
              · rw [if_neg h1a] at hs
                by_cases h1b : δ₁ = β
                · rw [if_pos h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (hαβ hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · exact h1b.trans h2b.symm
                    · rw [if_neg h2b] at hs; exact (h2a hs.symm).elim
                · rw [if_neg h1b] at hs
                  by_cases h2a : δ₂ = α
                  · rw [if_pos h2a] at hs; exact (h1b hs).elim
                  · rw [if_neg h2a] at hs
                    by_cases h2b : δ₂ = β
                    · rw [if_pos h2b] at hs; exact (h1a hs).elim
                    · rw [if_neg h2b] at hs; exact hs
        cases hcy1 : col x y₁ with
        | none => rw [hcy1] at h1; cases h1
        | some δ => exact hprop x y₁ y₂ δ hcy1 (heq.symm.trans hcy1)
      · simp only [hrx, false_and, ↓reduceIte] at h1 h2'
        exact hprop x y₁ y₂ γ h1 h2'
    have hβu2 : ∀ z, col2 u z ≠ some β := by
      intro z hz
      have hru : Reach u := Relation.ReflTransGen.refl
      dsimp only [col2] at hz
      by_cases hc : col u z = some α ∨ col u z = some β
      · rw [if_pos ⟨hru, hc⟩] at hz
        rcases hc with h1 | h2'
        · exact hαu z h1
        · rw [h2'] at hz
          have hval := Option.some.inj hz
          dsimp only [swapC] at hval
          rw [if_neg hαβ.symm, if_pos rfl] at hval
          exact hαβ hval
      · rw [if_neg (by tauto)] at hz
        exact hc (Or.inr hz)
    have hnot_both : ¬ (Reach (f j_prev.castSucc) ∧ Reach (f (Fin.last k))) := by
      rintro ⟨hr1, hr2⟩
      have hne_idx : j_prev.castSucc ≠ Fin.last k := by
        intro heq; have hv := congrArg Fin.val heq; simp [j_prev, Fin.last] at hv; omega
      have heq := kempe_unique_free_endpoint col hsymm hprop u α β hαβ hαu
        (f j_prev.castSucc) (f (Fin.last k)) (hfne _) (hfne _) hr1 hr2 hβ_jprev hβk
      exact hne_idx (hfinj heq)
    have hcol2_not_ab : ∀ x y γ, γ ≠ α → γ ≠ β → col x y = some γ → col2 x y = some γ := by
      intro x y γ h1 h2' hxy
      dsimp only [col2]
      have hnot : ¬ (col x y = some α ∨ col x y = some β) := by
        rintro (h | h) <;> [exact h1 (Option.some.inj (hxy.symm.trans h)); exact h2' (Option.some.inj (hxy.symm.trans h))]
      rw [if_neg (fun h => hnot h.2), hxy]
    have hfree2_not_ab : ∀ x γ, γ ≠ α → γ ≠ β → (∀ z, col x z ≠ some γ) → ∀ z, col2 x z ≠ some γ := by
      intro x γ h1 h2' hfree z hz
      dsimp only [col2] at hz
      split_ifs at hz with h
      · rcases h.2 with ha | hb
        · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact h2' this.symm
        · rw [hb] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_neg hαβ.symm, if_pos rfl] at this; exact h1 this.symm
      · exact hfree z hz
    by_cases hr_jp : Reach (f j_prev.castSucc)
    · have hnr_k : ¬ Reach (f (Fin.last k)) := fun hrk => hnot_both ⟨hr_jp, hrk⟩
      have hβk2 : ∀ z, col2 (f (Fin.last k)) z ≠ some β := by
        intro z hz; dsimp only [col2] at hz; simp only [hnr_k, false_and, ↓reduceIte] at hz; exact hβk z hz
      have hfan2 : ∀ i : Fin k, ∃ γ : Fin C, col2 u (f i.succ) = some γ ∧ ∀ z, col2 (f i.castSucc) z ≠ some γ := by
        intro i
        by_cases hij : i = j_prev
        · subst hij
          refine ⟨α, ?_, ?_⟩
          · rw [hjp_succ]
            dsimp only [col2]
            rw [if_pos ⟨Relation.ReflTransGen.refl, Or.inr hwβ⟩, hwβ]
            simp [swapC, hαβ.symm]
          · intro z hz
            dsimp only [col2] at hz
            by_cases hcz : col (f j_prev.castSucc) z = some α ∨ col (f j_prev.castSucc) z = some β
            · rw [if_pos ⟨hr_jp, hcz⟩] at hz
              rcases hcz with ha | hb
              · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact hαβ this.symm
              · exact hβ_jprev z hb
            · rw [if_neg (by tauto)] at hz; exact hcz (Or.inl hz)
        · obtain ⟨γ, hγ, hfree⟩ := hfan i
          have hγα : γ ≠ α := fun h => hαu (f i.succ) (h ▸ hγ)
          have hγβ : γ ≠ β := by
            intro h
            have hfeq := hprop u (f i.succ) (f j) β (h ▸ hγ) hwβ
            have hseq : i.succ = j := hfinj hfeq
            have := congrArg Fin.val hseq
            have hjpv := congrArg Fin.val hjp_succ
            exact hij (Fin.ext (by simp [Fin.succ] at this hjpv; omega))
          exact ⟨γ, hcol2_not_ab u (f i.succ) γ hγα hγβ hγ, hfree2_not_ab (f i.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan2 β hβu2 hβk2
    · let k' := j_prev.val
      let f' : Fin (k' + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
      have hf'0 : f' 0 = v₀ := by dsimp [f']; exact hf0
      have hf'inj : Function.Injective f' := fun a b hab => by
        have hveq : (⟨a.val, by omega⟩ : Fin (k + 1)).val = (⟨b.val, by omega⟩ : Fin (k + 1)).val :=
          congrArg Fin.val (hfinj hab)
        exact Fin.ext hveq
      have hf'ne : ∀ i : Fin (k' + 1), f' i ≠ u := fun i => hfne ⟨i.val, by omega⟩
      have hf'last : f' (Fin.last k') = f j_prev.castSucc := rfl
      have hβk'2 : ∀ z, col2 (f' (Fin.last k')) z ≠ some β := by
        rw [hf'last]; intro z hz; dsimp only [col2] at hz
        simp only [hr_jp, false_and, ↓reduceIte] at hz; exact hβ_jprev z hz
      have hfan'2 : ∀ i : Fin k', ∃ γ : Fin C, col2 u (f' i.succ) = some γ ∧ ∀ z, col2 (f' i.castSucc) z ≠ some γ := by
        intro i
        let i' : Fin k := ⟨i.val, by omega⟩
        obtain ⟨γ, hγ, hfree⟩ := hfan i'
        have hsucc_eq : f' i.succ = f i'.succ := rfl
        have hcast_eq : f' i.castSucc = f i'.castSucc := rfl
        have hγα : γ ≠ α := fun h => hαu (f i'.succ) (h ▸ hγ)
        have hγβ : γ ≠ β := by
          intro h
          have hfeq := hprop u (f i'.succ) (f j) β (h ▸ hγ) hwβ
          have hseq := congrArg Fin.val (hfinj hfeq)
          have hi_lt : i.val < j_prev.val := i.isLt
          have hjp_val : j_prev.val = j.val - 1 := rfl
          simp [i', Fin.succ] at hseq
          omega
        rw [hsucc_eq, hcast_eq]
        exact ⟨γ, hcol2_not_ab u (f i'.succ) γ hγα hγβ hγ, hfree2_not_ab (f i'.castSucc) γ hγα hγβ hfree⟩
      exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k' f' hf'0 hf'inj hf'ne hfan'2 β hβu2 hβk'2

/-- **Fournier's Theorem (1973)**: If `E` is a simple graph on `Fin n` with max degree `≤ C`,
and the vertices of degree `C` induce a forest (every nonempty subset `B ⊆ M` has a vertex incident
to at most one edge of `E` inside `B`), then `E` admits a proper `C`-edge-coloring. -/
theorem fournier_edge_coloring {n : ℕ} (E : Finset (Finset (Fin n))) (C : ℕ)
    (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ C)
    (hforest : ∀ B : Finset (Fin n),
      B ⊆ Finset.univ.filter (fun v => (E.filter (fun e => v ∈ e)).card = C) →
      B.Nonempty →
      ∃ x ∈ B, (E.filter (fun e => x ∈ e ∧ e ⊆ B)).card ≤ 1) :
    ∃ c : E → Fin C, ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂ := by
  classical
  let M : Finset (Fin n) := Finset.univ.filter (fun v => (E.filter (fun e => v ∈ e)).card = C)
  have hnotM : ∀ v : Fin n, v ∉ M → (E.filter (fun e => v ∈ e)).card < C := fun v hv => by
    have hne : (E.filter (fun e => v ∈ e)).card ≠ C := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hle := hdeg v; omega
  let E0 : Finset (Finset (Fin n)) := E.filter (fun e => Disjoint e M)
  let E1 : Finset (Finset (Fin n)) := E.filter (fun e => (e ∩ M).card = 1)
  let E2 : Finset (Finset (Fin n)) := E.filter (fun e => e ⊆ M)
  have hE_part : E0 ∪ E1 ∪ E2 = E := by
    ext e; simp only [Finset.mem_union, E0, E1, E2, Finset.mem_filter]
    constructor
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    · intro he
      have hcard : (e ∩ M).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (h2 e he))
      have hcases : (e ∩ M).card = 0 ∨ (e ∩ M).card = 1 ∨ (e ∩ M).card = 2 := by omega
      rcases hcases with h0 | h1 | h2m
      · left; left; exact ⟨he, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩
      · left; right; exact ⟨he, h1⟩
      · right; refine ⟨he, ?_⟩
        have heq : e ∩ M = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2 e he, h2m])
        intro x hx; exact (Finset.mem_inter.mp (heq.symm ▸ hx)).2
  have hdeg_lt_of_missing : ∀ (E'' : Finset (Finset (Fin n))) (e₀ : Finset (Fin n)) (x : Fin n),
      E'' ⊆ E → e₀ ∈ E → e₀ ∉ E'' → x ∈ e₀ → (E''.filter (fun e => x ∈ e)).card < C := by
    intro E'' e₀ x hsub he₀E he₀not hx
    have hss : E''.filter (fun e => x ∈ e) ⊂ E.filter (fun e => x ∈ e) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _ hsub, ?_⟩
      intro heq
      have : e₀ ∈ E''.filter (fun e => x ∈ e) := heq ▸ Finset.mem_filter.mpr ⟨he₀E, hx⟩
      exact he₀not (Finset.mem_filter.mp this).1
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (hdeg x)
  -- Step 1: Color E0
  have hstep1 : ∀ S : Finset (Finset (Fin n)), S ⊆ E0 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ S) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; exact ⟨fun _ _ => none, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ h => by cases h⟩
    | @insert e₀ S' he₀ ih =>
      intro hsub
      have hS'sub : S' ⊆ E0 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih hS'sub
      have he₀0 : e₀ ∈ E0 := hsub (Finset.mem_insert_self _ _)
      have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀0).1
      obtain ⟨u, v₀, huv₀, he₀eq⟩ := Finset.card_eq_two.mp (h2 e₀ he₀E)
      subst he₀eq
      have hS'E : S' ⊆ E := hS'sub.trans (Finset.filter_subset _ _)
      have h2' : ∀ e ∈ S', e.card = 2 := fun e he => h2 e (hS'E he)
      have hdeg_all : ∀ w, ({u, w} : Finset (Fin n)) ∈ S' → (S'.filter (fun e => w ∈ e)).card < C := by
        intro w hw
        have hw0 : ({u, w} : Finset (Fin n)) ∈ E0 := hS'sub hw
        have hdisj := (Finset.mem_filter.mp hw0).2
        have hwNotM : w ∉ M := Finset.disjoint_left.mp hdisj (by simp)
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hS'E)) (hnotM w hwNotM)
      exact vizing_insert_edge S' col hsymm hsupp hprop h2' u v₀ huv₀ he₀
        (hdeg_lt_of_missing S' {u, v₀} u hS'E he₀E he₀ (by simp))
        (hdeg_lt_of_missing S' {u, v₀} v₀ hS'E he₀E he₀ (by simp)) hdeg_all
  -- Step 2: Color E0 ∪ S for S ⊆ E1
  have hstep2 : ∀ S : Finset (Finset (Fin n)), S ⊆ E1 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E0 ∪ S) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simpa using hstep1 E0 (Subset.refl _)
    | @insert e₀ S' he₀ ih =>
      intro hsub
      have hS'sub : S' ⊆ E1 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih hS'sub
      have he₀1 : e₀ ∈ E1 := hsub (Finset.mem_insert_self _ _)
      have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀1).1
      have hcard1 : (e₀ ∩ M).card = 1 := (Finset.mem_filter.mp he₀1).2
      obtain ⟨u, huM_eq⟩ := Finset.card_eq_one.mp hcard1
      have hu_in : u ∈ e₀ ∩ M := huM_eq ▸ Finset.mem_singleton_self u
      have hu_e0 : u ∈ e₀ := (Finset.mem_inter.mp hu_in).1
      have hu_M : u ∈ M := (Finset.mem_inter.mp hu_in).2
      have herase : (e₀.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_e0, h2 e₀ he₀E]
      obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp herase
      have hv₀_mem : v₀ ∈ e₀.erase u := hv₀_eq ▸ Finset.mem_singleton_self v₀
      have huv₀ : u ≠ v₀ := (Finset.mem_erase.mp hv₀_mem).1.symm
      have he₀eq : e₀ = {u, v₀} := by rw [← Finset.insert_erase hu_e0, hv₀_eq]
      have hnotE0 : e₀ ∉ E0 := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hu_e0 hu_M
      have hnotU : e₀ ∉ E0 ∪ S' := by simp [hnotE0, he₀]
      have hUE : E0 ∪ S' ⊆ E := Finset.union_subset (Finset.filter_subset _ _) (hS'sub.trans (Finset.filter_subset _ _))
      have h2' : ∀ e ∈ E0 ∪ S', e.card = 2 := fun e he => h2 e (hUE he)
      have hdeg_nbr : ∀ w, ({u, w} : Finset (Fin n)) ∈ E0 ∪ S' → ((E0 ∪ S').filter (fun e => w ∈ e)).card < C := by
        intro w hw
        have hw1 : ({u, w} : Finset (Fin n)) ∈ E1 := by
          rcases Finset.mem_union.mp hw with h0 | h1
          · exact (Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (by simp) hu_M).elim
          · exact hS'sub h1
        have hw_notM : w ∉ M := by
          intro hwM
          have hwu : w ≠ u := by
            intro h; subst h; have := h2' _ hw; simp at this
          have hsub2 : ({u, w} : Finset (Fin n)) ⊆ ({u, w} : Finset (Fin n)) ∩ M := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
          have hc2 : 2 ≤ (({u, w} : Finset (Fin n)) ∩ M).card :=
            (Finset.card_pair hwu.symm).symm ▸ Finset.card_le_card hsub2
          have := (Finset.mem_filter.mp hw1).2; omega
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hUE)) (hnotM w hw_notM)
      have hres := vizing_insert_edge (E0 ∪ S') col hsymm hsupp hprop h2' u v₀ huv₀ (he₀eq ▸ hnotU)
        (hdeg_lt_of_missing (E0 ∪ S') {u, v₀} u hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp))
        (hdeg_lt_of_missing (E0 ∪ S') {u, v₀} v₀ hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp)) hdeg_nbr
      simpa [← he₀eq, Finset.union_insert] using hres
  -- Step 3: Strong induction on F ⊆ E2
  have hstep3 : ∀ (k : ℕ) (F : Finset (Finset (Fin n))), F.card = k → F ⊆ E2 →
      ∃ col : Fin n → Fin n → Option (Fin C),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E0 ∪ E1 ∪ F) ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro F hFk hFsub
      by_cases hFemp : F = ∅
      · subst hFemp; simpa using hstep2 E1 (Subset.refl _)
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFemp
        let B : Finset (Fin n) := F.biUnion id
        have hBM : B ⊆ M := by
          intro x hx; obtain ⟨e, heF, hxe⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp (hFsub heF)).2 hxe
        have hBne : B.Nonempty := by
          obtain ⟨e, heF⟩ := hFne
          have he2 : e.card = 2 := h2 e (Finset.mem_filter.mp (hFsub heF)).1
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
          exact ⟨x, Finset.mem_biUnion.mpr ⟨e, heF, hx⟩⟩
        obtain ⟨x, hxB, hxdeg⟩ := hforest B hBM hBne
        obtain ⟨e₀, he₀F, hxe₀⟩ := Finset.mem_biUnion.mp hxB
        dsimp only [id] at hxe₀
        have he₀2 : e₀ ∈ E2 := hFsub he₀F
        have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀2).1
        have hxM : x ∈ M := hBM hxB
        have he₀_uniq : ∀ e ∈ F, x ∈ e → e = e₀ := by
          intro e heF hxe
          by_contra hne
          have hsub_pair : ({e, e₀} : Finset (Finset (Fin n))) ⊆ E.filter (fun f => x ∈ f ∧ f ⊆ B) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with hfe | hfe0
            · subst hfe
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hFsub heF)).1, hxe,
                fun z hz => Finset.mem_biUnion.mpr ⟨f, heF, hz⟩⟩
            · subst hfe0
              exact Finset.mem_filter.mpr ⟨he₀E, hxe₀,
                fun z hz => Finset.mem_biUnion.mpr ⟨f, he₀F, hz⟩⟩
          have hc2 : 2 ≤ (E.filter (fun f => x ∈ f ∧ f ⊆ B)).card :=
            (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub_pair
          omega
        let F' := F.erase e₀
        have hF'lt : F'.card < k := by rw [← hFk]; exact Finset.card_erase_lt_of_mem he₀F
        obtain ⟨col, hsymm, hsupp, hprop⟩ := ih F'.card hF'lt F' rfl ((Finset.erase_subset _ _).trans hFsub)
        have herase : (e₀.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe₀, h2 e₀ he₀E]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp herase
        have hy_mem : y ∈ e₀.erase x := hy_eq ▸ Finset.mem_singleton_self y
        have hxy : x ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
        have he₀eq : e₀ = {x, y} := by rw [← Finset.insert_erase hxe₀, hy_eq]
        have hnotE0 : e₀ ∉ E0 := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hxe₀ hxM
        have hnotE1 : e₀ ∉ E1 := fun h => by
          have hsubM : e₀ ⊆ M := (Finset.mem_filter.mp he₀2).2
          have hinter : e₀ ∩ M = e₀ := Finset.inter_eq_left.mpr hsubM
          have hc1 := (Finset.mem_filter.mp h).2
          rw [hinter, h2 e₀ he₀E] at hc1; omega
        have hnotU : e₀ ∉ E0 ∪ E1 ∪ F' := by
          simp [hnotE0, hnotE1, F']
        have hUE : E0 ∪ E1 ∪ F' ⊆ E := Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (((Finset.erase_subset _ _).trans hFsub).trans (Finset.filter_subset _ _))
        have h2' : ∀ e ∈ E0 ∪ E1 ∪ F', e.card = 2 := fun e he => h2 e (hUE he)
        have hdeg_nbr : ∀ w, ({x, w} : Finset (Fin n)) ∈ E0 ∪ E1 ∪ F' →
            ((E0 ∪ E1 ∪ F').filter (fun e => w ∈ e)).card < C := by
          intro w hw
          have hw1 : ({x, w} : Finset (Fin n)) ∈ E1 := by
            rcases Finset.mem_union.mp hw with h01 | hF'
            · rcases Finset.mem_union.mp h01 with h0 | h1
              · exact (Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (by simp) hxM).elim
              · exact h1
            · obtain ⟨hne0, hmemF⟩ := Finset.mem_erase.mp hF'
              exact (hne0 (he₀_uniq _ hmemF (by simp))).elim
          have hw_notM : w ∉ M := by
            intro hwM
            have hwx : w ≠ x := by
              intro h; subst h; have := h2' _ hw; simp at this
            have hsub2 : ({x, w} : Finset (Fin n)) ⊆ ({x, w} : Finset (Fin n)) ∩ M := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, by assumption⟩
            have hc2 : 2 ≤ (({x, w} : Finset (Fin n)) ∩ M).card :=
              (Finset.card_pair hwx.symm).symm ▸ Finset.card_le_card hsub2
            have := (Finset.mem_filter.mp hw1).2; omega
          exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hUE)) (hnotM w hw_notM)
        have hres := vizing_insert_edge (E0 ∪ E1 ∪ F') col hsymm hsupp hprop h2' x y hxy (he₀eq ▸ hnotU)
          (hdeg_lt_of_missing (E0 ∪ E1 ∪ F') {x, y} x hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp))
          (hdeg_lt_of_missing (E0 ∪ E1 ∪ F') {x, y} y hUE (he₀eq ▸ he₀E) (he₀eq ▸ hnotU) (by simp)) hdeg_nbr
        have hins : insert ({x, y} : Finset (Fin n)) (E0 ∪ E1 ∪ F') = E0 ∪ E1 ∪ F := by
          rw [← he₀eq, ← Finset.union_insert, Finset.insert_erase he₀F]
        rw [hins] at hres; exact hres
  obtain ⟨col, hsymm, hsupp, hprop⟩ := hstep3 E2.card E2 rfl (Subset.refl _)
  rw [hE_part] at hsupp
  let c : E → Fin C := fun e =>
    let ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    (col ex.choose ex.choose_spec.choose).get ((hsupp _ _).mpr (by rw [← ex.choose_spec.choose_spec.2]; exact e.2))
  have hc_pair : ∀ (e : E) (x y : Fin n), e.1 = {x, y} → col x y = some (c e) := by
    intro e x y heq
    dsimp only [c]
    set ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    obtain ⟨hne, hex⟩ := ex.choose_spec.choose_spec
    have hpair : ({ex.choose, ex.choose_spec.choose} : Finset (Fin n)) = {x, y} := hex.symm.trans heq
    have hm1 : ex.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    have hm2 : ex.choose_spec.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hget := Option.some_get ((hsupp ex.choose ex.choose_spec.choose).mpr (by rw [← hex]; exact e.2))
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2' | h2'
    · exact (hne (h1.trans h2'.symm)).elim
    · rw [← h1, ← h2']; exact hget.symm
    · rw [hsymm, ← h2', ← h1]; exact hget.symm
    · exact (hne (h1.trans h2'.symm)).elim
  refine ⟨c, fun e₁ e₂ hne hmeet hceq => ?_⟩
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨u1, v1, huv1, he1⟩ := Finset.card_eq_two.mp (h2 e₁.1 e₁.2)
  obtain ⟨u2, v2, huv2, he2⟩ := Finset.card_eq_two.mp (h2 e₂.1 e₂.2)
  have h1 : ∃ y₁, e₁.1 = {x, y₁} := by
    have : x = u1 ∨ x = v1 := by simpa [he1] using hx1
    rcases this with rfl | rfl
    · exact ⟨v1, he1⟩
    · exact ⟨u1, by rw [he1, Finset.pair_comm]⟩
  have h2' : ∃ y₂, e₂.1 = {x, y₂} := by
    have : x = u2 ∨ x = v2 := by simpa [he2] using hx2
    rcases this with rfl | rfl
    · exact ⟨v2, he2⟩
    · exact ⟨u2, by rw [he2, Finset.pair_comm]⟩
  obtain ⟨y₁, hy₁⟩ := h1; obtain ⟨y₂, hy₂⟩ := h2'
  have hc1 := hc_pair e₁ x y₁ hy₁
  have hc2 := hc_pair e₂ x y₂ hy₂
  rw [hceq] at hc1
  have hy := hprop x y₁ y₂ (c e₂) hc1 hc2
  exact hne (Subtype.ext (by rw [hy₁, hy₂, hy]))

/-- Elementary 15-line induction matching lemma: in any simple graph `E` on `U` and subset `T ⊆ U`,
if every vertex `v ∈ T` has at least `T.card` incident edges inside `U`, then `E` contains a
matching (pairwise disjoint subset `M ⊆ E`) whose union covers every vertex of `T`. -/
theorem exists_matching_covering_of_deg_ge_card {n : ℕ}
    (E : Finset (Finset (Fin n))) (h2 : ∀ e ∈ E, e.card = 2) :
    ∀ (k : ℕ) (U T : Finset (Fin n)), T.card = k → T ⊆ U →
      (∀ v ∈ T, T.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card) →
      ∃ M : Finset (Finset (Fin n)), M ⊆ E ∧ (∀ e ∈ M, e ⊆ U) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ v ∈ T, ∃ e ∈ M, v ∈ e := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U T hTk hTU hdeg
    by_cases hTemp : T = ∅
    · subst hTemp
      exact ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    · by_cases hEdgeInT : ∃ e ∈ E, e ⊆ T
      · obtain ⟨e₀, he₀E, he₀T⟩ := hEdgeInT
        have he₀2 : e₀.card = 2 := h2 e₀ he₀E
        let U' := U \ e₀
        let T' := T \ e₀
        have hT'lt : T'.card < k := by
          rw [← hTk, Finset.card_sdiff_of_subset he₀T, he₀2]
          have : 2 ≤ T.card := he₀2 ▸ Finset.card_le_card he₀T
          omega
        have hT'U' : T' ⊆ U' := Finset.sdiff_subset_sdiff hTU (Subset.refl _)
        have hdeg' : ∀ v ∈ T', T'.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card := by
          intro v hv
          have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
          have hvnot : v ∉ e₀ := (Finset.mem_sdiff.mp hv).2
          have hsub : E.filter (fun e => v ∈ e ∧ e ⊆ U) ⊆
              E.filter (fun e => v ∈ e ∧ e ⊆ U') ∪ e₀.image (fun w => ({v, w} : Finset (Fin n))) := by
            intro e he
            obtain ⟨heE, hve, heU⟩ := Finset.mem_filter.mp he
            by_cases hdisj : Disjoint e e₀
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hve, Finset.subset_sdiff.mpr ⟨heU, hdisj⟩⟩)
            · rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨w, hwe, hwe0⟩ := hdisj
              have hvw : v ≠ w := fun h => hvnot (h ▸ hwe0)
              have heeq : e = {v, w} := by
                have hpair_sub : ({v, w} : Finset (Fin n)) ⊆ e := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                exact (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvw, h2 e heE])).symm
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwe0, heeq.symm⟩)
          have h1 : (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤
              (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 2 := by
            calc (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card
                ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U') ∪ e₀.image (fun w => ({v, w} : Finset (Fin n)))).card :=
                  Finset.card_le_card hsub
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + (e₀.image (fun w => ({v, w} : Finset (Fin n)))).card :=
                  Finset.card_union_le _ _
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + e₀.card := Nat.add_le_add_left Finset.card_image_le _
              _ = (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 2 := by rw [he₀2]
          have h2' := hdeg v hvT
          have h3 : T'.card = T.card - 2 := by rw [Finset.card_sdiff_of_subset he₀T, he₀2]
          omega
        obtain ⟨M', hM'E, hM'U', hM'disj, hM'cov⟩ := ih T'.card hT'lt U' T' rfl hT'U' hdeg'
        refine ⟨insert e₀ M', Finset.insert_subset he₀E hM'E, ?_, ?_, ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h
          · exact he₀T.trans hTU
          · exact (hM'U' e h).trans Finset.sdiff_subset
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact (Finset.subset_sdiff.mp (hM'U' e₂ h2')).2.symm
          · exact (Finset.subset_sdiff.mp (hM'U' e₁ h1)).2
          · exact hM'disj e₁ h1 e₂ h2' hne
        · intro v hv
          by_cases hve0 : v ∈ e₀
          · exact ⟨e₀, Finset.mem_insert_self _ _, hve0⟩
          · obtain ⟨e, heM', hve⟩ := hM'cov v (Finset.mem_sdiff.mpr ⟨hv, hve0⟩)
            exact ⟨e, Finset.mem_insert_of_mem heM', hve⟩
      · -- T is an independent set in E
        push Not at hEdgeInT
        obtain ⟨u, huT⟩ := Finset.nonempty_iff_ne_empty.mpr hTemp
        have hpos : 0 < (E.filter (fun e => u ∈ e ∧ e ⊆ U)).card := by
          have := hdeg u huT
          have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
          omega
        obtain ⟨e₀, he₀f⟩ := Finset.card_pos.mp hpos
        obtain ⟨he₀E, hue₀, he₀U⟩ := Finset.mem_filter.mp he₀f
        have herase : (e₀.erase u).card = 1 := by rw [Finset.card_erase_of_mem hue₀, h2 e₀ he₀E]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase
        have hw_mem : w ∈ e₀.erase u := hw_eq ▸ Finset.mem_singleton_self w
        have huw : u ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
        have he₀eq : e₀ = {u, w} := by rw [← Finset.insert_erase hue₀, hw_eq]
        have hwNotT : w ∉ T := by
          intro hwT
          apply hEdgeInT e₀ he₀E
          rw [he₀eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        let U' := U \ e₀
        let T' := T.erase u
        have hT'lt : T'.card < k := by rw [← hTk]; exact Finset.card_erase_lt_of_mem huT
        have hT'U' : T' ⊆ U' := by
          intro z hz
          obtain ⟨hzu, hzT⟩ := Finset.mem_erase.mp hz
          refine Finset.mem_sdiff.mpr ⟨hTU hzT, ?_⟩
          rw [he₀eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hzu, fun h => hwNotT (h ▸ hzT)⟩
        have hdeg' : ∀ v ∈ T', T'.card ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card := by
          intro v hv
          obtain ⟨hvu, hvT⟩ := Finset.mem_erase.mp hv
          have hsub : E.filter (fun e => v ∈ e ∧ e ⊆ U) ⊆
              insert ({v, w} : Finset (Fin n)) (E.filter (fun e => v ∈ e ∧ e ⊆ U')) := by
            intro e he
            obtain ⟨heE, hve, heU⟩ := Finset.mem_filter.mp he
            by_cases hdisj : Disjoint e e₀
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heE, hve, Finset.subset_sdiff.mpr ⟨heU, hdisj⟩⟩)
            · rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨z, hze, hze0⟩ := hdisj
              rw [he₀eq] at hze0; simp only [Finset.mem_insert, Finset.mem_singleton] at hze0
              rcases hze0 with hzu | hzw
              · exfalso; apply hEdgeInT e heE
                have hue : u ∈ e := hzu ▸ hze
                have hpair_sub : ({v, u} : Finset (Fin n)) ⊆ e := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have heeq : e = {v, u} := (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvu, h2 e heE])).symm
                rw [heeq]; intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl <;> assumption
              · have hwe : w ∈ e := hzw ▸ hze
                have hvw : v ≠ w := fun h => hwNotT (h ▸ hvT)
                have hpair_sub : ({v, w} : Finset (Fin n)) ⊆ e := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> assumption
                have heeq : e = {v, w} := (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hvw, h2 e heE])).symm
                exact Finset.mem_insert.mpr (Or.inl heeq)
          have h1 : (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤
              (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 1 := by
            calc (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card
                ≤ (insert ({v, w} : Finset (Fin n)) (E.filter (fun e => v ∈ e ∧ e ⊆ U'))).card :=
                  Finset.card_le_card hsub
              _ ≤ (E.filter (fun e => v ∈ e ∧ e ⊆ U')).card + 1 := Finset.card_insert_le _ _
          have h2' := hdeg v hvT
          have h3 : T'.card = T.card - 1 := Finset.card_erase_of_mem huT
          omega
        obtain ⟨M', hM'E, hM'U', hM'disj, hM'cov⟩ := ih T'.card hT'lt U' T' rfl hT'U' hdeg'
        refine ⟨insert e₀ M', Finset.insert_subset he₀E hM'E, ?_, ?_, ?_⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | h
          · exact he₀U
          · exact (hM'U' e h).trans Finset.sdiff_subset
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact (Finset.subset_sdiff.mp (hM'U' e₂ h2')).2.symm
          · exact (Finset.subset_sdiff.mp (hM'U' e₁ h1)).2
          · exact hM'disj e₁ h1 e₂ h2' hne
        · intro v hv
          by_cases hvu : v = u
          · exact ⟨e₀, Finset.mem_insert_self _ _, hvu ▸ hue₀⟩
          · obtain ⟨e, heM', hve⟩ := hM'cov v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
            exact ⟨e, Finset.mem_insert_of_mem heM', hve⟩

end E19Fournier

end


section

open Finset
open scoped Classical

namespace E19H4Analytic

lemma card_filter_add_not {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x, q x ↔ ¬ p x) :
    (s.filter p).card + (s.filter q).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter q) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (hpq x).mp (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter q = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, hpq]; tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

/-- Global pair-counting identity on any complete linear space `(Fin n, L)`. -/
lemma sum_choose_two_eq {n : ℕ} (L : Finset (Finset (Fin n)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card.choose 2 = n.choose 2 := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hP_card : P.card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpw : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hp2
    have hsub : p ⊆ a ∩ b := Finset.subset_inter hpa hpb
    have h2le : 2 ≤ (a ∩ b).card := hp2c ▸ Finset.card_le_card hsub
    have := hlin a ha b hb hab
    omega
  have hunion : L.biUnion (fun a => a.powersetCard 2) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, P, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hc⟩; exact hc
    · intro hc
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      refine ⟨e, heL, ?_, hc⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, hP_card] at hcard_eq
  simpa only [Finset.card_powersetCard] using hcard_eq

/-- Excess-plus-cardinality identity: `∑_{a ∈ L} (C(|a|,2) - 1) + |L| = C(n, 2)`. -/
lemma sum_excess_add_card {n : ℕ} (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, (a.card.choose 2 - 1) + L.card = n.choose 2 := by
  have hsum := sum_choose_two_eq L hsize hlin hcov
  have hge1 : ∀ a ∈ L, 1 ≤ a.card.choose 2 := fun a ha => by
    have h2 : (2 : ℕ).choose 2 = 1 := rfl
    exact h2 ▸ Nat.choose_le_choose 2 (hsize a ha)
  have hadd := Finset.sum_add_distrib (s := L) (f := fun a => a.card.choose 2 - 1) (g := fun _ => 1)
  have hcongr : ∑ a ∈ L, (a.card.choose 2 - 1 + 1) = ∑ a ∈ L, a.card.choose 2 :=
    Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge1 a ha)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
  omega

/-- Subset pair-counting identity on any subset `U ⊆ Fin n`. -/
lemma sum_choose_two_inter {n : ℕ} (L : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L.filter (fun e => 2 ≤ (e ∩ U).card), (a ∩ U).card.choose 2 = U.card.choose 2 := by
  let LU := L.filter (fun e => 2 ≤ (e ∩ U).card)
  let P := U.powersetCard 2
  have hP_card : P.card = U.card.choose 2 := Finset.card_powersetCard 2 U
  have hpw : (LU : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint ((a ∩ U).powersetCard 2) ((b ∩ U).powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hp2
    have hsub : p ⊆ a ∩ b :=
      Finset.subset_inter (hpa.trans Finset.inter_subset_left) (hpb.trans Finset.inter_subset_left)
    have h2le : 2 ≤ (a ∩ b).card := hp2c ▸ Finset.card_le_card hsub
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    omega
  have hunion : LU.biUnion (fun a => (a ∩ U).powersetCard 2) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, P]
    constructor
    · rintro ⟨_, _, hp, hc⟩; exact ⟨hp.trans Finset.inter_subset_right, hc⟩
    · rintro ⟨hpU, hc⟩
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      have hsub : ({i, j} : Finset (Fin n)) ⊆ e ∩ U := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hie, hpU (Finset.mem_insert_self _ _)⟩
        · exact Finset.mem_inter.mpr ⟨hje, hpU (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      have heLU : e ∈ LU := Finset.mem_filter.mpr ⟨heL, by
        have := Finset.card_le_card hsub; rw [Finset.card_pair hij] at this; exact this⟩
      exact ⟨e, heLU, hsub, hc⟩
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, hP_card] at hcard_eq
  simpa only [Finset.card_powersetCard] using hcard_eq

/-- Exact `n = 12` volume identity for spaces with `∀ b ∈ L, 2 ≤ |b| ≤ 5`:
`2 * ∑_{a ∈ L} |a| + n_4 + 3 * n_5 = 3 * |L| + 66`. -/
lemma volume_identity_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    2 * (∑ a ∈ L, a.card) + (L.filter fun a => a.card = 4).card +
      3 * (L.filter fun a => a.card = 5).card = 3 * L.card + 66 := by
  have hsum := sum_choose_two_eq L hsize hlin hcov
  have hc12 : (12 : ℕ).choose 2 = 66 := rfl
  rw [hc12] at hsum
  have hpt : ∀ a ∈ L,
      2 * a.card + (if a.card = 4 then 1 else 0) + 3 * (if a.card = 5 then 1 else 0) =
      3 + a.card.choose 2 := by
    intro a ha
    have h2 := hsize a ha
    have h5 := hle5 a ha
    interval_cases a.card <;> decide
  have htot := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    smul_eq_mul, Nat.cast_id] at htot
  omega

/-- Exact vertex-degree decomposition on `Fin 12`:
`d_{L_2}(v) + ∑_{a ∈ L_{≥3}, v ∈ a} (|a| - 1) = 11`. -/
lemma deg_L2_add_sum_L3_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 12) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) = 11 := by
  let Sv := L.filter (fun a => v ∈ a)
  have hpw : (Sv : Set (Finset (Fin 12))).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb hab
    change Disjoint (a.erase v) (b.erase v)
    rw [Finset.disjoint_left]; intro w hwa hwb
    obtain ⟨hwv, hwa'⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwb'⟩ := Finset.mem_erase.mp hwb
    have hsub : ({v, w} : Finset (Fin 12)) ⊆ a ∩ b := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      · exact Finset.mem_inter.mpr ⟨hwa', hwb'⟩
    have h2 : 2 ≤ (a ∩ b).card := (Finset.card_pair hwv.symm).symm ▸ Finset.card_le_card hsub
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    omega
  have hun : Sv.biUnion (fun a => a.erase v) = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Sv]
    constructor
    · rintro ⟨_, _, hwv, _⟩; exact hwv
    · intro hwv
      obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwv.symm
      exact ⟨e, ⟨heL, hve⟩, hwv, hwe⟩
  have htot : ∑ a ∈ Sv, (a.card - 1) = 11 := by
    have h1 := congrArg Finset.card hun
    rw [Finset.card_biUnion hpw, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∑ a ∈ Sv, (a.erase v).card = ∑ a ∈ Sv, (a.card - 1) :=
      Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2
    omega
  let S2 := L.filter (fun e => e.card = 2 ∧ v ∈ e)
  let S3 := L.filter (fun b => 3 ≤ b.card ∧ v ∈ b)
  have hd : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hu : S2 ∪ S3 = Sv := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, S2, S3, Sv]
    constructor
    · rintro (⟨ha, _, hv⟩ | ⟨ha, _, hv⟩) <;> exact ⟨ha, hv⟩
    · rintro ⟨ha, hv⟩; have := hsize a ha
      by_cases h2 : a.card = 2
      · exact Or.inl ⟨ha, h2, hv⟩
      · exact Or.inr ⟨ha, by omega, hv⟩
  rw [← hu, Finset.sum_union hd] at htot
  have hS2 : ∑ a ∈ S2, (a.card - 1) = S2.card := by
    calc ∑ a ∈ S2, (a.card - 1) = ∑ _a ∈ S2, 1 :=
          Finset.sum_congr rfl fun a ha => by have := (Finset.mem_filter.mp ha).2.1; omega
      _ = S2.card := by simp
  dsimp only [S2, S3] at htot hS2
  omega

/-- Vertex-degree bound on any sub-family `M ⊆ L`:
`d_{M_2}(v) + 2 * d_{L_{≥3}}(v) ≤ 11`. -/
lemma deg2_add_two_L3_le_11 (L M : Finset (Finset (Fin 12)))
    (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 12) :
    (M.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 11 := by
  have h1 := deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hsub : M.filter (fun e => e.card = 2 ∧ v ∈ e) ⊆ L.filter (fun e => e.card = 2 ∧ v ∈ e) :=
    Finset.filter_subset_filter _ hML
  have hle_m := Finset.card_le_card hsub
  have h2 : 2 * (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤
      ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) := by
    calc 2 * (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card
        = ∑ _a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) :=
          Finset.sum_le_sum fun a ha => by have := (Finset.mem_filter.mp ha).2.1; omega
  omega

/-- **Full Theorem A on the peeled core `M ⊆ L` (`Δ(G_2(M)) ≤ 3`)**:
If `L_{≥3} ⊆ M ⊆ L`, `L_{≥3}` admits a proper `12`-coloring, and `Δ(G_2(M)) ≤ 3`, then `M`
admits a proper `12`-coloring. -/
theorem extend_of_deg2_le_three_on_core (L M : Finset (Finset (Fin 12)))
    (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hdeg3 : ∀ v : Fin 12, (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 3)
    (hcol3 : ∃ c3 : Finset (Fin 12) → Fin 12,
      ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let M2 := M.filter (fun a => a.card = 2)
  have h2M2 : ∀ e ∈ M2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hdeg3' : ∀ v : Fin 12, (M2.filter (fun e => v ∈ e)).card ≤ 3 := by
    intro v
    have heq : M2.filter (fun e => v ∈ e) = M.filter (fun a => a.card = 2 ∧ v ∈ a) := by
      ext a; simp [M2, and_assoc]
    rw [heq]; exact hdeg3 v
  obtain ⟨c3, hc3⟩ := hcol3
  let avail : Finset (Fin 12) → Finset (Fin 12) := fun e =>
    Finset.univ \ ((L3.filter (fun a => (e ∩ a).Nonempty)).image c3)
  have hlist : ∀ e ∈ M2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      2 + (M2.filter (fun e' => u ∈ e')).card + (M2.filter (fun e' => v ∈ e')).card ≤
        2 * (avail e).card := by
    intro e he u hu v hv huv
    have he_eq : e = {u, v} := by
      have hsub : ({u, v} : Finset (Fin 12)) ⊆ e := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, h2M2 e he])).symm
    let forb := (L3.filter (fun a => (e ∩ a).Nonempty)).image c3
    have hsub_forb : L3.filter (fun a => (e ∩ a).Nonempty) ⊆
        (L.filter (fun a => 3 ≤ a.card ∧ u ∈ a)) ∪ (L.filter (fun a => 3 ≤ a.card ∧ v ∈ a)) := by
      intro a ha
      obtain ⟨ha3, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨haL, ha3c⟩ := Finset.mem_filter.mp ha3
      obtain ⟨hxe, hxa⟩ := Finset.mem_inter.mp hx
      rw [he_eq] at hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haL, ha3c, hxa⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haL, ha3c, hxa⟩)
    have hforb_le : forb.card ≤
        (L.filter (fun a => 3 ≤ a.card ∧ u ∈ a)).card +
        (L.filter (fun a => 3 ≤ a.card ∧ v ∈ a)).card :=
      Finset.card_image_le.trans ((Finset.card_le_card hsub_forb).trans (Finset.card_union_le _ _))
    have hforb_le12 : forb.card ≤ 12 := by
      calc forb.card ≤ (Finset.univ : Finset (Fin 12)).card := Finset.card_le_univ _
        _ = 12 := by simp
    have hav_card : (avail e).card = 12 - forb.card := by
      dsimp only [avail, forb]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hm_u : (M2.filter (fun e' => u ∈ e')).card = (M.filter (fun a => a.card = 2 ∧ u ∈ a)).card := by
      congr 1; ext a; simp [M2, and_assoc]
    have hm_v : (M2.filter (fun e' => v ∈ e')).card = (M.filter (fun a => a.card = 2 ∧ v ∈ a)).card := by
      congr 1; ext a; simp [M2, and_assoc]
    have hu1 := deg2_add_two_L3_le_11 L M hML hsize hlin hcov u
    have hv1 := deg2_add_two_L3_le_11 L M hML hsize hlin hcov v
    rw [hm_u, hm_v, hav_card]
    omega
  obtain ⟨c2, hc2_mem, hc2⟩ :=
    E19Agent9Subcubic.list_color_subcubic_edges (by decide : 0 < 12)
      (fun E₀ h2E hdeg => E19Agent9.vizing_edge_coloring E₀ 3 h2E hdeg)
      M2.card M2 avail rfl h2M2 hdeg3' hlist
  have hc23 : ∀ e ∈ M2, ∀ a ∈ L3, (e ∩ a).Nonempty → c2 e ≠ c3 a := by
    intro e he a ha hmeet hceq
    have hnot : c2 e ∉ (L3.filter (fun b => (e ∩ b).Nonempty)).image c3 :=
      (Finset.mem_sdiff.mp (hc2_mem e he)).2
    exact hnot (hceq ▸ Finset.mem_image_of_mem c3 (Finset.mem_filter.mpr ⟨ha, hmeet⟩))
  let c : M → Fin 12 := fun a => if 3 ≤ a.1.card then c3 a.1 else c2 a.1
  refine ⟨c, fun A B hne hmeet hceq => ?_⟩
  dsimp only [c] at hceq
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · rw [if_pos hA, if_pos hB] at hceq
    exact hc3 A.1 (hML A.2) hA B.1 (hML B.2) hB (fun h => hne (Subtype.ext h)) hmeet hceq
  · rw [if_pos hA, if_neg hB] at hceq
    have hB2 : B.1.card = 2 := by have := hsize B.1 (hML B.2); omega
    have hBM2 : B.1 ∈ M2 := Finset.mem_filter.mpr ⟨B.2, hB2⟩
    have hAL3 : A.1 ∈ L3 := Finset.mem_filter.mpr ⟨hML A.2, hA⟩
    exact hc23 B.1 hBM2 A.1 hAL3 (by rwa [Finset.inter_comm]) hceq.symm
  · rw [if_neg hA, if_pos hB] at hceq
    have hA2 : A.1.card = 2 := by have := hsize A.1 (hML A.2); omega
    have hAM2 : A.1 ∈ M2 := Finset.mem_filter.mpr ⟨A.2, hA2⟩
    have hBL3 : B.1 ∈ L3 := Finset.mem_filter.mpr ⟨hML B.2, hB⟩
    exact hc23 A.1 hAM2 B.1 hBL3 hmeet hceq
  · rw [if_neg hA, if_neg hB] at hceq
    have hA2 : A.1.card = 2 := by have := hsize A.1 (hML A.2); omega
    have hB2 : B.1.card = 2 := by have := hsize B.1 (hML B.2); omega
    exact hc2 A.1 (Finset.mem_filter.mpr ⟨A.2, hA2⟩) B.1 (Finset.mem_filter.mpr ⟨B.2, hB2⟩)
      (fun h => hne (Subtype.ext h)) hmeet hceq

/-- **Peeled-Core Fournier coloring on `Fin 12`**:
If `L_{≥3}` admits a proper `k`-coloring, every vertex has `k + d_{M_2}(v) ≤ 12`, and the
vertices achieving `k + d_{M_2}(v) = 12` induce a forest in `G_2(M)`, then `M` is `12`-colorable. -/
theorem color_of_fournier_on_core {k : ℕ} (L M : Finset (Finset (Fin 12)))
    (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hdeg : ∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12)
    (hforest : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
      B.Nonempty →
      ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ c : M → Fin 12, ∀ A B : M, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hk12 : k ≤ 12 := by have := hdeg ⟨0, by decide⟩; omega
  let C : ℕ := 12 - k
  let E2 : Finset (Finset (Fin 12)) := M.filter fun e => e.card = 2
  have hE2_2 : ∀ e ∈ E2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hfilt : ∀ v : Fin 12,
      E2.filter (fun e => v ∈ e) = M.filter (fun e => e.card = 2 ∧ v ∈ e) := by
    intro v; ext e; simp [E2, and_assoc]
  have hE2_deg : ∀ v : Fin 12, (E2.filter fun e => v ∈ e).card ≤ C := by
    intro v; rw [hfilt v]; have := hdeg v; dsimp only [C]; omega
  have hE2_forest : ∀ B : Finset (Fin 12),
      B ⊆ Finset.univ.filter (fun v => (E2.filter fun e => v ∈ e).card = C) →
      B.Nonempty →
      ∃ x ∈ B, (E2.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
    intro B hB hBne
    refine hforest B (fun v hv => ?_) hBne
    have hvc := (Finset.mem_filter.mp (hB hv)).2
    rw [hfilt v] at hvc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by dsimp only [C] at hvc; omega⟩
  obtain ⟨c2, hc2⟩ := E19Fournier.fournier_edge_coloring E2 C hE2_2 hE2_deg hE2_forest
  refine ⟨fun A =>
    if h3 : 3 ≤ A.1.card then
      let col := c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, h3⟩⟩
      ⟨col.val, by have := col.isLt; omega⟩
    else
      let h2 : A.1.card = 2 := by have := hsize A.1 (hML A.2); omega
      let col := c2 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h2⟩⟩
      ⟨k + col.val, by have := col.isLt; dsimp only [C] at *; omega⟩, ?_⟩
  intro A B hne hmeet hceq
  dsimp only at hceq
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · rw [dif_pos hA, dif_pos hB] at hceq
    have hval : (c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA⟩⟩).val =
        (c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB⟩⟩).val := Fin.mk.inj hceq
    exact hc3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA⟩⟩
      ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext hval)
  · rw [dif_pos hA, dif_neg hB] at hceq
    have hval := Fin.mk.inj hceq
    have hlt := (c3 ⟨A.1, Finset.mem_filter.mpr ⟨hML A.2, hA⟩⟩).isLt
    omega
  · rw [dif_neg hA, dif_pos hB] at hceq
    have hval := Fin.mk.inj hceq
    have hlt := (c3 ⟨B.1, Finset.mem_filter.mpr ⟨hML B.2, hB⟩⟩).isLt
    omega
  · rw [dif_neg hA, dif_neg hB] at hceq
    have hA2 : A.1.card = 2 := by have := hsize A.1 (hML A.2); omega
    have hB2 : B.1.card = 2 := by have := hsize B.1 (hML B.2); omega
    have hval := Fin.mk.inj hceq
    have heq2 : (c2 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA2⟩⟩).val =
        (c2 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB2⟩⟩).val := by omega
    exact hc2 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA2⟩⟩
      ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB2⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet (Fin.ext heq2)

/- **Universal Pair-Coloring Cone Lift on `Fin 12`**:
If `v₀` is a cone vertex (`∀ a ∈ L, v₀ ∈ a → a.card = 2`), `∀ b ∈ L, b.card ≤ 5`,
`|L \\ star(v₀)| ≤ 20`, and `L \\ star(v₀)` admits an `11`-coloring whose color classes all have
size `≤ 2`, then Hall's Marriage Theorem extends it to a proper `12`-coloring of `L`. -/
set_option maxHeartbeats 800000 in
theorem cone_lift_of_pair_coloring_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (v₀ : Fin 12)
    (hcone : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hLW_le20 : (L.filter fun a => v₀ ∉ a).card ≤ 20)
    (hcW : ∃ cW : ↑(L.filter fun a => v₀ ∉ a) → Fin 11,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cW A ≠ cW B) ∧
      (∀ γ : Fin 11, ((L.filter fun a => v₀ ∉ a).attach.filter (fun A => cW A = γ)).card ≤ 2)) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let W : Finset (Fin 12) := Finset.univ.erase v₀
  have hW_card : W.card = 11 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  let LW := L.filter (fun a => v₀ ∉ a)
  obtain ⟨cW, hcW_prop, hcW_le2⟩ := hcW
  let avail : {w : Fin 12 // w ∈ W} → Finset (Fin 12) := fun w =>
    Finset.univ.filter (fun col : Fin 12 =>
      ∀ A : LW, w.1 ∈ A.1 → (cW A).castSucc ≠ col)
  have hhall : ∀ s : Finset {w : Fin 12 // w ∈ W}, s.card ≤ (s.biUnion avail).card := by
    intro s
    by_cases hs0 : s = ∅
    · simp [hs0]
    have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let Aset : Finset (Fin 12) := s.image Subtype.val
    have hA_card : Aset.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hA_subW : Aset ⊆ W := fun x hx => by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx; exact w.2
    have hA_le11 : Aset.card ≤ 11 := hW_card ▸ Finset.card_le_card hA_subW
    let B11 : Finset (Fin 11) := Finset.univ.filter (fun γ : Fin 11 => γ.castSucc ∉ s.biUnion avail)
    have hlast_in : Fin.last 11 ∈ s.biUnion avail := by
      obtain ⟨w, hw⟩ := hs_ne
      refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun A _ h => ?_⟩⟩
      have hlt := (cW A).isLt
      have hv := congrArg Fin.val h
      simp [Fin.last] at hv; omega
    have hcompl_le : (Finset.univ \ s.biUnion avail).card ≤ B11.card := by
      refine Finset.card_le_card_of_injOn (fun col => if h : col.val < 11 then ⟨col.val, h⟩ else ⟨0, by omega⟩) ?_ ?_
      · intro col hcol
        have hnot := (Finset.mem_sdiff.mp hcol).2
        have hlt11 : col.val < 11 := by
          have h12 := col.isLt
          by_contra hge
          have heq : col = Fin.last 11 := Fin.ext (by simp [Fin.last]; omega)
          exact hnot (heq ▸ hlast_in)
        simp only [dif_pos hlt11]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : (⟨col.val, hlt11⟩ : Fin 11).castSucc = col := Fin.ext rfl
        rw [heq]; exact hnot
      · intro c1 hc1 c2 hc2 heq
        have h1 : c1.val < 11 := by
          have := c1.isLt; by_contra hge
          exact (Finset.mem_sdiff.mp hc1).2 ((Fin.ext (by simp [Fin.last]; omega) : c1 = Fin.last 11) ▸ hlast_in)
        have h2 : c2.val < 11 := by
          have := c2.isLt; by_contra hge
          exact (Finset.mem_sdiff.mp hc2).2 ((Fin.ext (by simp [Fin.last]; omega) : c2 = Fin.last 11) ▸ hlast_in)
        simp only [dif_pos h1, dif_pos h2] at heq
        exact Fin.ext (Fin.mk.inj heq)
    have hneed : B11.card + Aset.card ≤ 12 → s.card ≤ (s.biUnion avail).card := by
      intro hba
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (s.biUnion avail))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    apply hneed
    have hB_cov : ∀ γ ∈ B11, ∀ x ∈ Aset, ∃ B ∈ LW.attach.filter (fun X => cW X = γ), x ∈ B.1 := by
      intro γ hγ x hx
      have hnot := (Finset.mem_filter.mp hγ).2
      obtain ⟨w, hws, rfl⟩ := Finset.mem_image.mp hx
      have hnav : γ.castSucc ∉ avail w := fun h => hnot (Finset.mem_biUnion.mpr ⟨w, hws, h⟩)
      simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnav
      obtain ⟨B, hwB, hcB⟩ := hnav
      exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Fin.castSucc_injective 11 hcB⟩, hwB⟩
    by_cases ha1 : Aset.card = 1
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp ha1
      have hxA : x ∈ Aset := hx_eq ▸ Finset.mem_singleton_self x
      have hxW : x ∈ W := hA_subW hxA
      have hB_le_dx : B11.card ≤ (LW.filter (fun a => x ∈ a)).card := by
        refine Finset.card_le_card_of_injOn (fun γ => if h : γ ∈ B11 then (hB_cov γ h x hxA).choose.1 else ∅) ?_ ?_
        · intro γ hγ
          have hγ' : γ ∈ B11 := hγ
          change (if h : γ ∈ B11 then (hB_cov γ h x hxA).choose.1 else ∅) ∈ LW.filter (fun a => x ∈ a)
          rw [dif_pos hγ']
          exact Finset.mem_filter.mpr ⟨(hB_cov γ hγ' x hxA).choose.2, (hB_cov γ hγ' x hxA).choose_spec.2⟩
        · intro γ1 h1 γ2 h2 heq
          have h1' : γ1 ∈ B11 := h1
          have h2' : γ2 ∈ B11 := h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          have hsub_eq : (hB_cov γ1 h1' x hxA).choose = (hB_cov γ2 h2' x hxA).choose := Subtype.ext heq
          have c1 := (Finset.mem_filter.mp (hB_cov γ1 h1' x hxA).choose_spec.1).2
          have c2 := (Finset.mem_filter.mp (hB_cov γ2 h2' x hxA).choose_spec.1).2
          rw [← c1, ← c2, hsub_eq]
      have hdx_le10 : (LW.filter (fun a => x ∈ a)).card ≤ 10 := by
        have hpw : ((LW.filter (fun a => x ∈ a)) : Set (Finset (Fin 12))).PairwiseDisjoint (fun a => a.erase x) := by
          intro a ha c hc hac
          change Disjoint (a.erase x) (c.erase x)
          rw [Finset.disjoint_left]; intro y hya hyc
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          obtain ⟨_, hyc'⟩ := Finset.mem_erase.mp hyc
          have hsub : ({x, y} : Finset (Fin 12)) ⊆ a ∩ c := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hc).2⟩
            · exact Finset.mem_inter.mpr ⟨hya', hyc'⟩
          have h2 : 2 ≤ (a ∩ c).card := (Finset.card_pair hyx.symm).symm ▸ Finset.card_le_card hsub
          have := hlin a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
            c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1 hac
          omega
        have hbi : (LW.filter (fun a => x ∈ a)).biUnion (fun a => a.erase x) ⊆ W.erase x := by
          intro y hy
          obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
          have haLW := (Finset.mem_filter.mp ha).1
          have hnv0 := (Finset.mem_filter.mp haLW).2
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr ⟨fun h => hnv0 (h ▸ hya'), Finset.mem_univ _⟩⟩
        calc (LW.filter (fun a => x ∈ a)).card
            = ∑ _a ∈ LW.filter (fun a => x ∈ a), 1 := by simp
          _ ≤ ∑ a ∈ LW.filter (fun a => x ∈ a), (a.erase x).card := Finset.sum_le_sum fun a ha => by
              have h2 := hsize a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]; omega
          _ = ((LW.filter (fun a => x ∈ a)).biUnion (fun a => a.erase x)).card := (Finset.card_biUnion hpw).symm
          _ ≤ (W.erase x).card := Finset.card_le_card hbi
          _ = 10 := by rw [Finset.card_erase_of_mem hxW, hW_card]
      omega
    · by_cases ha2 : Aset.card = 2
      · obtain ⟨x, y, hxy, hA_eq⟩ := Finset.card_eq_two.mp ha2
        have hxA : x ∈ Aset := hA_eq ▸ by simp
        have hyA : y ∈ Aset := hA_eq ▸ by simp
        let C0 := (Finset.univ : Finset (Fin 11)).filter (fun γ => (LW.attach.filter (fun X => cW X = γ)).card = 0)
        let C1 := (Finset.univ : Finset (Fin 11)).filter (fun γ => (LW.attach.filter (fun X => cW X = γ)).card = 1)
        let C2 := (Finset.univ : Finset (Fin 11)).filter (fun γ => (LW.attach.filter (fun X => cW X = γ)).card = 2)
        have hB_disj_C0 : Disjoint B11 C0 := by
          rw [Finset.disjoint_left]; intro γ hγ h0
          obtain ⟨B, hB, _⟩ := hB_cov γ hγ x hxA
          have hpos : 0 < (LW.attach.filter (fun X => cW X = γ)).card := Finset.card_pos.mpr ⟨B, hB⟩
          have := (Finset.mem_filter.mp h0).2; omega
        by_cases hC0_pos : 1 ≤ C0.card
        · have hB_le10 : B11.card ≤ 10 := by
            have hle : B11.card + C0.card ≤ 11 := by
              rw [← Finset.card_union_of_disjoint hB_disj_C0]
              exact (Finset.card_le_univ _).trans (by simp)
            omega
          omega
        · have hpart11 : C1.card + C2.card = 11 := by
            have hun : C1 ∪ C2 = Finset.univ := by
              ext γ; simp only [C1, C2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have hle : (LW.attach.filter (fun X => cW X = γ)).card ≤ 2 := hcW_le2 γ
              have hne0 : (LW.attach.filter (fun X => cW X = γ)).card ≠ 0 := fun h => by
                have hγC0 : γ ∈ C0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                have := Finset.card_pos.mpr ⟨γ, hγC0⟩; omega
              omega
            have hd : Disjoint C1 C2 := by
              rw [Finset.disjoint_left]; intro γ h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
            rw [← Finset.card_union_of_disjoint hd, hun, Finset.card_univ, Fintype.card_fin]
          have hsum_c : C1.card + 2 * C2.card = LW.card := by
            have hfib := Finset.card_eq_sum_card_fiberwise (s := LW.attach) (t := (Finset.univ : Finset (Fin 11)))
              (f := cW) (fun _ _ => Finset.mem_univ _)
            rw [Finset.card_attach] at hfib
            have hun : C1 ∪ C2 = Finset.univ := by
              ext γ; simp only [C1, C2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have hle : (LW.attach.filter (fun X => cW X = γ)).card ≤ 2 := hcW_le2 γ
              have hne0 : (LW.attach.filter (fun X => cW X = γ)).card ≠ 0 := fun h => by
                have hγC0 : γ ∈ C0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                have := Finset.card_pos.mpr ⟨γ, hγC0⟩; omega
              omega
            have hd : Disjoint C1 C2 := by
              rw [Finset.disjoint_left]; intro γ h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
            rw [hfib, ← hun, Finset.sum_union hd]
            have h1 : ∑ γ ∈ C1, (LW.attach.filter (fun X => cW X = γ)).card = C1.card := by
              calc _ = ∑ _γ ∈ C1, 1 := Finset.sum_congr rfl fun γ hγ => (Finset.mem_filter.mp hγ).2
                _ = C1.card := by simp
            have h2 : ∑ γ ∈ C2, (LW.attach.filter (fun X => cW X = γ)).card = 2 * C2.card := by
              calc _ = ∑ _γ ∈ C2, 2 := Finset.sum_congr rfl fun γ hγ => (Finset.mem_filter.mp hγ).2
                _ = 2 * C2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            omega
          have hBC1_le1 : (B11 ∩ C1).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun γ1 h1 γ2 h2 => ?_
            obtain ⟨B1, hB1, hx1⟩ := hB_cov γ1 (Finset.mem_inter.mp h1).1 x hxA
            obtain ⟨B1', hB1', hy1⟩ := hB_cov γ1 (Finset.mem_inter.mp h1).1 y hyA
            have hB1_eq : B1 = B1' := Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2) B1 hB1 B1' hB1'
            obtain ⟨B2, hB2, hx2⟩ := hB_cov γ2 (Finset.mem_inter.mp h2).1 x hxA
            obtain ⟨B2', hB2', hy2⟩ := hB_cov γ2 (Finset.mem_inter.mp h2).1 y hyA
            have hB2_eq : B2 = B2' := Finset.card_le_one.mp (le_of_eq (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2) B2 hB2 B2' hB2'
            have hB12_eq : B1 = B2 := by
              by_contra hne
              have hsub : ({x, y} : Finset (Fin 12)) ⊆ B1.1 ∩ B2.1 := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
                · exact Finset.mem_inter.mpr ⟨hB1_eq ▸ hy1, hB2_eq ▸ hy2⟩
              have h2le : 2 ≤ (B1.1 ∩ B2.1).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
              have := hlin B1.1 (Finset.mem_filter.mp B1.2).1 B2.1 (Finset.mem_filter.mp B2.2).1
                (fun h => hne (Subtype.ext h))
              omega
            rw [← (Finset.mem_filter.mp hB1).2, ← (Finset.mem_filter.mp hB2).2, hB12_eq]
          have hB_sub : B11 ⊆ (B11 ∩ C1) ∪ C2 := by
            intro γ hγ
            have hle : (LW.attach.filter (fun X => cW X = γ)).card ≤ 2 := hcW_le2 γ
            have hne0 : (LW.attach.filter (fun X => cW X = γ)).card ≠ 0 := fun h => by
              have hγC0 : γ ∈ C0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              have := Finset.card_pos.mpr ⟨γ, hγC0⟩; omega
            by_cases hc1 : (LW.attach.filter (fun X => cW X = γ)).card = 1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hγ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hB_le : B11.card ≤ (B11 ∩ C1).card + C2.card :=
            (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
          change LW.card ≤ 20 at hLW_le20
          omega
      · have ha3 : 3 ≤ Aset.card := by
          have hpos : 0 < Aset.card := hA_card ▸ Finset.card_pos.mpr hs_ne
          omega
        by_cases ha11 : Aset.card = 11
        · have hB0 : B11 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro γ hγ
            let Cg := LW.attach.filter (fun X => cW X = γ)
            have hcov_A : Aset ⊆ Cg.biUnion (fun B => B.1) := fun x hx => by
              obtain ⟨B, hB, hxB⟩ := hB_cov γ hγ x hx
              exact Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
            have hsum_ge : 11 ≤ ∑ B ∈ Cg, B.1.card :=
              ha11 ▸ (Finset.card_le_card hcov_A).trans Finset.card_biUnion_le
            have hsum_le : ∑ B ∈ Cg, B.1.card ≤ Cg.card * 5 := by
              calc _ ≤ ∑ _B ∈ Cg, 5 := Finset.sum_le_sum fun B _ => hle5 B.1 (Finset.mem_filter.mp B.2).1
                _ = Cg.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
            have hle2 : Cg.card ≤ 2 := hcW_le2 γ
            omega
          rw [hB0, Finset.card_empty]; omega
        · have hper_γ : ∀ γ ∈ B11,
              Aset.card * (Aset.card - 2) ≤
                2 * ∑ B ∈ LW.attach.filter (fun X => cW X = γ), (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) := by
            intro γ hγ
            let Cg := LW.attach.filter (fun X => cW X = γ)
            have hcov_A : Aset ⊆ Cg.biUnion (fun B => B.1 ∩ Aset) := by
              intro x hx
              obtain ⟨B, hB, hxB⟩ := hB_cov γ hγ x hx
              exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr ⟨hxB, hx⟩⟩
            have hsum_ge : Aset.card ≤ ∑ B ∈ Cg, (B.1 ∩ Aset).card :=
              (Finset.card_le_card hcov_A).trans Finset.card_biUnion_le
            have hle2 : Cg.card ≤ 2 := hcW_le2 γ
            have hcases : Cg.card = 0 ∨ Cg.card = 1 ∨ Cg.card = 2 := by omega
            change Aset.card * (Aset.card - 2) ≤ 2 * ∑ B ∈ Cg, (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1)
            rcases hcases with hc0 | hc1 | hc2
            · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum_ge; exfalso; omega
            · obtain ⟨B1, hB1⟩ := Finset.card_eq_one.mp hc1
              rw [hB1, Finset.sum_singleton] at hsum_ge ⊢
              set x := (B1.1 ∩ Aset).card
              have hx_ge : Aset.card ≤ x := hsum_ge
              have h1 : Aset.card * (Aset.card - 2) ≤ x * (x - 1) :=
                Nat.mul_le_mul hx_ge (by omega)
              omega
            · obtain ⟨B1, B2, hB12, hB_eq⟩ := Finset.card_eq_two.mp hc2
              rw [hB_eq, Finset.sum_pair hB12] at hsum_ge ⊢
              set x := (B1.1 ∩ Aset).card
              set y := (B2.1 ∩ Aset).card
              by_cases hx0 : x = 0
              · rw [hx0] at hsum_ge ⊢
                simp only [zero_mul, zero_add]
                have hy_ge : Aset.card ≤ y := by omega
                have h1 : Aset.card * (Aset.card - 2) ≤ y * (y - 1) :=
                  Nat.mul_le_mul hy_ge (by omega)
                omega
              · by_cases hy0 : y = 0
                · rw [hy0] at hsum_ge ⊢
                  simp only [zero_mul, add_zero]
                  have hx_ge : Aset.card ≤ x := by omega
                  have h1 : Aset.card * (Aset.card - 2) ≤ x * (x - 1) :=
                    Nat.mul_le_mul hx_ge (by omega)
                  omega
                · zify [show 2 ≤ Aset.card by omega, show 1 ≤ x by omega, show 1 ≤ y by omega]
                  nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
          have htot_pairs : ∑ γ ∈ B11, ∑ B ∈ LW.attach.filter (fun X => cW X = γ),
              (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) ≤ Aset.card * (Aset.card - 1) := by
            have hsub_tot : ∑ γ ∈ B11, ∑ B ∈ LW.attach.filter (fun X => cW X = γ),
                (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) ≤
                ∑ B ∈ LW.attach, (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) := by
              rw [← Finset.sum_biUnion]
              · exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
                  (fun _ _ _ => Nat.zero_le _)
              · intro γ1 _ γ2 _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro B h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hpw : (LW.attach : Set LW).PairwiseDisjoint (fun B => (B.1 ∩ Aset).offDiag) := by
              intro B1 _ B2 _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro p hp1 hp2
              obtain ⟨hp1a, hp1b, hne_p⟩ := Finset.mem_offDiag.mp hp1
              obtain ⟨hp2a, hp2b, _⟩ := Finset.mem_offDiag.mp hp2
              have hsub : ({p.1, p.2} : Finset (Fin 12)) ⊆ B1.1 ∩ B2.1 := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp1a).1, (Finset.mem_inter.mp hp2a).1⟩
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp1b).1, (Finset.mem_inter.mp hp2b).1⟩
              have h2 : 2 ≤ (B1.1 ∩ B2.1).card := (Finset.card_pair hne_p).symm ▸ Finset.card_le_card hsub
              have := hlin B1.1 (Finset.mem_filter.mp B1.2).1 B2.1 (Finset.mem_filter.mp B2.2).1
                (fun h => hne (Subtype.ext h))
              omega
            have hbi_sub : LW.attach.biUnion (fun B => (B.1 ∩ Aset).offDiag) ⊆ Aset.offDiag := by
              intro p hp
              obtain ⟨B, _, hpB⟩ := Finset.mem_biUnion.mp hp
              obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hpB
              exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2, hne⟩
            have hoff : ∑ B ∈ LW.attach, (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) ≤ Aset.card * (Aset.card - 1) := by
              have heq_off : ∀ S : Finset (Fin 12), S.offDiag.card = S.card * (S.card - 1) := fun S => by
                rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
              calc ∑ B ∈ LW.attach, (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1)
                  = ∑ B ∈ LW.attach, (B.1 ∩ Aset).offDiag.card := Finset.sum_congr rfl fun B _ => (heq_off _).symm
                _ = (LW.attach.biUnion (fun B => (B.1 ∩ Aset).offDiag)).card := (Finset.card_biUnion hpw).symm
                _ ≤ Aset.offDiag.card := Finset.card_le_card hbi_sub
                _ = Aset.card * (Aset.card - 1) := heq_off Aset
            exact hsub_tot.trans hoff
          have hmul_ineq : B11.card * (Aset.card * (Aset.card - 2)) ≤ 2 * (Aset.card * (Aset.card - 1)) := by
            calc B11.card * (Aset.card * (Aset.card - 2))
                = ∑ _γ ∈ B11, (Aset.card * (Aset.card - 2)) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ γ ∈ B11, (2 * ∑ B ∈ LW.attach.filter (fun X => cW X = γ), (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1)) :=
                  Finset.sum_le_sum hper_γ
              _ = 2 * ∑ γ ∈ B11, ∑ B ∈ LW.attach.filter (fun X => cW X = γ), (B.1 ∩ Aset).card * ((B.1 ∩ Aset).card - 1) :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ 2 * (Aset.card * (Aset.card - 1)) := Nat.mul_le_mul_left 2 htot_pairs
          have hcancel : B11.card * (Aset.card - 2) ≤ 2 * (Aset.card - 1) := by
            have h1 : Aset.card * (B11.card * (Aset.card - 2)) ≤ Aset.card * (2 * (Aset.card - 1)) := by
              linarith
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          have ha_le10 : Aset.card ≤ 10 := by omega
          interval_cases ha_val : Aset.card <;> omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail).mp hhall
  have hcone_w : ∀ A : L, v₀ ∈ A.1 → ∃ w : {w : Fin 12 // w ∈ W}, A.1 = {v₀, w.1} := by
    intro A hv₀A
    have h2 := hcone A.1 A.2 hv₀A
    have hne : (A.1.erase v₀).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₀A, h2]; omega)
    obtain ⟨w, hw⟩ := hne
    obtain ⟨hwne, hwA⟩ := Finset.mem_erase.mp hw
    refine ⟨⟨w, Finset.mem_erase.mpr ⟨hwne, Finset.mem_univ _⟩⟩, ?_⟩
    have hsub : ({v₀, w} : Finset (Fin 12)) ⊆ A.1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwne.symm, h2])).symm
  let col : L → Fin 12 := fun A =>
    if h : v₀ ∈ A.1 then f (hcone_w A h).choose
    else (cW ⟨A.1, Finset.mem_filter.mpr ⟨A.2, h⟩⟩).castSucc
  refine ⟨col, fun A B hne hmeet hceq => ?_⟩
  dsimp only [col] at hceq
  by_cases hA : v₀ ∈ A.1 <;> by_cases hB : v₀ ∈ B.1
  · rw [dif_pos hA, dif_pos hB] at hceq
    have hw_eq := hf_inj hceq
    have hAeq := (hcone_w A hA).choose_spec
    have hBeq := (hcone_w B hB).choose_spec
    exact hne (Subtype.ext (hAeq.trans (by rw [hw_eq, ← hBeq])))
  · rw [dif_pos hA, dif_neg hB] at hceq
    set w := (hcone_w A hA).choose
    have hAeq : A.1 = {v₀, w.1} := (hcone_w A hA).choose_spec
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rcases hzA with rfl | rfl
    · exact hB hzB
    · have hmem := (Finset.mem_filter.mp (hf_mem w)).2 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB⟩⟩ hzB
      exact hmem hceq.symm
  · rw [dif_neg hA, dif_pos hB] at hceq
    set w := (hcone_w B hB).choose
    have hBeq : B.1 = {v₀, w.1} := (hcone_w B hB).choose_spec
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    rcases hzB with rfl | rfl
    · exact hA hzA
    · have hmem := (Finset.mem_filter.mp (hf_mem w)).2 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA⟩⟩ hzA
      exact hmem hceq
  · rw [dif_neg hA, dif_neg hB] at hceq
    have hc_eq := Fin.castSucc_injective 11 hceq
    exact hcW_prop ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA⟩⟩ ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB⟩⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hmeet hc_eq

/-- Cone-vertex closure on `Fin 12`: if `v₀` is a cone vertex, `∀ b ∈ L, b.card ≤ 5`, and
either `L.card ≤ 27` or `∀ a ∈ L, v₀ ∉ a → 3 ≤ a.card`, then `L` is `12`-colorable. -/
theorem color_of_cone_vertex_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (v₀ : Fin 12)
    (hcone : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hcond : L.card ≤ 27 ∨ ∀ a ∈ L, v₀ ∉ a → 3 ≤ a.card) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let W : Finset (Fin 12) := Finset.univ.erase v₀
  have hW_card : W.card = 11 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  let LW := L.filter (fun a => v₀ ∉ a)
  have hstar_card : (L.filter (fun a => v₀ ∈ a)).card = 11 := by
    rw [← hW_card]
    refine Finset.card_bij (fun a ha => ((Finset.card_pos.mp (by
        have h2 := hcone a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2, h2]; omega)).choose)) ?_ ?_ ?_
    · intro a ha
      have hne := (Finset.card_pos.mp (by
        have h2 := hcone a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2, h2]; omega)).choose_spec
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hne).1, Finset.mem_univ _⟩
    · intro a1 h1 a2 h2 heq
      by_contra hne
      set w := (Finset.card_pos.mp (by
        have h2' := hcone a1 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp h1).2, h2']; omega)).choose
      have hw1 := (Finset.card_pos.mp (by
        have h2' := hcone a1 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp h1).2, h2']; omega)).choose_spec
      have hw2 := (Finset.card_pos.mp (by
        have h2' := hcone a2 (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp h2).2, h2']; omega)).choose_spec
      rw [← heq] at hw2
      have hsub : ({v₀, w} : Finset (Fin 12)) ⊆ a1 ∩ a2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw1).2, (Finset.mem_erase.mp hw2).2⟩
      have h2le : 2 ≤ (a1 ∩ a2).card := (Finset.card_pair (Finset.mem_erase.mp hw1).1.symm).symm ▸ Finset.card_le_card hsub
      have := hlin a1 (Finset.mem_filter.mp h1).1 a2 (Finset.mem_filter.mp h2).1 hne
      omega
    · intro w hw
      have hwne := (Finset.mem_erase.mp hw).1
      obtain ⟨a, haL, hv₀a, hwa⟩ := hcov v₀ w hwne.symm
      refine ⟨a, Finset.mem_filter.mpr ⟨haL, hv₀a⟩, ?_⟩
      have h2 := hcone a haL hv₀a
      have her1 : (a.erase v₀).card = 1 := by rw [Finset.card_erase_of_mem hv₀a, h2]
      have hch := (Finset.card_pos.mp (by rw [her1]; omega : 0 < (a.erase v₀).card)).choose_spec
      exact Finset.card_le_one.mp (le_of_eq her1) _ hch w (Finset.mem_erase.mpr ⟨hwne, hwa⟩)
  have hLW_add : LW.card + 11 = L.card := by
    have hsplit := card_filter_add_not L (fun a => v₀ ∈ a) (fun a => v₀ ∉ a) (fun _ => Iff.rfl)
    change (L.filter (fun a => v₀ ∈ a)).card + LW.card = L.card at hsplit
    omega
  let eW : {x : Fin 12 // x ∈ W} ≃ Fin 11 := Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hW_card])
  let map11 : Finset (Fin 12) → Finset (Fin 11) := fun a =>
    (Finset.univ : Finset (Fin 11)).filter (fun i => (eW.symm i).1 ∈ a)
  have hmap11_card : ∀ a ∈ LW, (map11 a).card = a.card := by
    intro a ha
    have hnv0 := (Finset.mem_filter.mp ha).2
    refine Finset.card_bij (fun i _ => (eW.symm i).1) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i1 _ i2 _ heq; exact eW.symm.injective (Subtype.ext heq)
    · intro x hx
      have hxW : x ∈ W := Finset.mem_erase.mpr ⟨fun h => hnv0 (h ▸ hx), Finset.mem_univ _⟩
      exact ⟨eW ⟨x, hxW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩
  have hmap11_inter : ∀ a ∈ LW, ∀ b ∈ LW, (map11 a ∩ map11 b).card = (a ∩ b).card := by
    intro a ha b hb
    have hnv0 := (Finset.mem_filter.mp ha).2
    refine Finset.card_bij (fun i _ => (eW.symm i).1) ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    · intro i1 _ i2 _ heq; exact eW.symm.injective (Subtype.ext heq)
    · intro x hx
      obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
      have hxW : x ∈ W := Finset.mem_erase.mpr ⟨fun h => hnv0 (h ▸ hxa), Finset.mem_univ _⟩
      exact ⟨eW ⟨x, hxW⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxa⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxb⟩⟩, by simp⟩
  have hmap11_inj : Set.InjOn map11 (LW : Set (Finset (Fin 12))) := by
    intro a ha b hb heq
    ext x
    by_cases hxv0 : x = v₀
    · subst hxv0; exact ⟨fun h => ((Finset.mem_filter.mp ha).2 h).elim, fun h => ((Finset.mem_filter.mp hb).2 h).elim⟩
    · have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hxv0, Finset.mem_univ _⟩
      have hiff : eW ⟨x, hxW⟩ ∈ map11 a ↔ eW ⟨x, hxW⟩ ∈ map11 b := by rw [heq]
      simpa [map11] using hiff
  let K11 : Finset (Finset (Fin 11)) := LW.image map11
  have hK11_card : K11.card = LW.card := Finset.card_image_of_injOn hmap11_inj
  have hK11_lin : ∀ A ∈ K11, ∀ B ∈ K11, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    rw [hmap11_inter a ha b hb]
    exact hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 (fun h => hne (by subst h; rfl))
  have hpull : (∃ c : K11 → Fin 11,
      (∀ A B : K11, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      (∀ γ : Fin 11, (K11.attach.filter (fun A => c A = γ)).card ≤ 2)) →
      ∃ cW : LW → Fin 11,
        (∀ A B : LW, A ≠ B → (A.1 ∩ B.1).Nonempty → cW A ≠ cW B) ∧
        (∀ γ : Fin 11, (LW.attach.filter (fun A => cW A = γ)).card ≤ 2) := by
    rintro ⟨c, hc, hle2⟩
    refine ⟨fun A => c ⟨map11 A.1, Finset.mem_image_of_mem map11 A.2⟩, ?_, ?_⟩
    · intro A B hne hmeet
      refine hc ⟨map11 A.1, Finset.mem_image_of_mem map11 A.2⟩ ⟨map11 B.1, Finset.mem_image_of_mem map11 B.2⟩
        (fun h => hne (Subtype.ext (hmap11_inj A.2 B.2 (Subtype.mk.inj h)))) ?_
      rw [← Finset.card_pos, hmap11_inter A.1 A.2 B.1 B.2, Finset.card_pos]
      exact hmeet
    · intro γ
      have hcard_eq : (LW.attach.filter (fun A => c ⟨map11 A.1, Finset.mem_image_of_mem map11 A.2⟩ = γ)).card ≤
          (K11.attach.filter (fun A => c A = γ)).card := by
        refine Finset.card_le_card_of_injOn (fun A => ⟨map11 A.1, Finset.mem_image_of_mem map11 A.2⟩) ?_ ?_
        · intro A hA
          exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hA).2⟩
        · intro A _ B _ h
          exact Subtype.ext (hmap11_inj A.2 B.2 (Subtype.mk.inj h))
      exact hcard_eq.trans (hle2 γ)
  rcases hcond with hle27 | hall3
  · have hLW_le16 : LW.card ≤ 16 := by omega
    have hc11 := E19Wave5.pair_color_le2_of_card_le_linear_frac (r := 2) K11 (by omega)
      (by rw [hK11_card]; omega)
      (fun A hA => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA; rw [hmap11_card a ha]; exact hsize a (Finset.mem_filter.mp ha).1)
      hK11_lin
    exact cone_lift_of_pair_coloring_12 L hsize hlin hcov hle5 v₀ hcone (by change LW.card ≤ 20; omega) (hpull hc11)
  · have hK11_3 : ∀ A ∈ K11, 3 ≤ A.card := by
      intro A hA; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
      rw [hmap11_card a ha]; exact hall3 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    have hLW_le18 : LW.card ≤ 18 := by
      have hsum_U := sum_choose_two_inter L W hlin hcov
      have hW11c : W.card.choose 2 = 55 := by rw [hW_card]; rfl
      rw [hW11c] at hsum_U
      have hsub : LW ⊆ L.filter (fun e => 2 ≤ (e ∩ W).card) := by
        intro a ha
        obtain ⟨haL, hnv0⟩ := Finset.mem_filter.mp ha
        have haW : a ⊆ W := fun x hx => Finset.mem_erase.mpr ⟨fun h => hnv0 (h ▸ hx), Finset.mem_univ _⟩
        refine Finset.mem_filter.mpr ⟨haL, ?_⟩
        rw [Finset.inter_eq_left.mpr haW]; have := hall3 a haL hnv0; omega
      have h3m : 3 * LW.card ≤ ∑ a ∈ LW, (a ∩ W).card.choose 2 := by
        calc 3 * LW.card = ∑ _a ∈ LW, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ LW, (a ∩ W).card.choose 2 := Finset.sum_le_sum fun a ha => by
              obtain ⟨haL, hnv0⟩ := Finset.mem_filter.mp ha
              have haW : a ⊆ W := fun x hx => Finset.mem_erase.mpr ⟨fun h => hnv0 (h ▸ hx), Finset.mem_univ _⟩
              rw [Finset.inter_eq_left.mpr haW]
              have h3c : (3 : ℕ).choose 2 = 3 := rfl
              exact h3c ▸ Nat.choose_le_choose 2 (hall3 a haL hnv0)
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : Finset (Fin 12) => (a ∩ W).card.choose 2)
        hsub (fun _ _ _ => Nat.zero_le _)
      omega
    have hc11 := E19Wave5.pair_color_le2_of_n_le_cutoff (r := 3) K11 (by omega) (by omega) hK11_3 hK11_lin
    exact cone_lift_of_pair_coloring_12 L hsize hlin hcov hle5 v₀ hcone (by change LW.card ≤ 20; omega) (hpull hc11)

/-- In the `36 ≤ L.card` regime on `Fin 12`:
1. `|L_{≥3}| ≤ 15`;
2. if `∃ b ∈ L, 4 ≤ b.card`, then `|L_{≥3}| ≤ 13`. -/
lemma high_card_L3_bounds_12 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h36 : 36 ≤ L.card) :
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 ∧
    ((∃ b ∈ L, 4 ≤ b.card) → (L.filter fun b => 3 ≤ b.card).card ≤ 13) := by
  have hex := sum_excess_add_card L hsize hlin hcov
  have hc12 : (12 : ℕ).choose 2 = 66 := rfl
  rw [hc12] at hex
  let L3 := L.filter (fun b => 3 ≤ b.card)
  change L3.card ≤ 15 ∧ ((∃ b ∈ L, 4 ≤ b.card) → L3.card ≤ 13)
  have hsum3_le : ∑ a ∈ L3, (a.card.choose 2 - 1) ≤ 30 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : Finset (Fin 12) => a.card.choose 2 - 1)
      (Finset.filter_subset (fun b => 3 ≤ b.card) L) (fun _ _ _ => Nat.zero_le _)
    change ∑ a ∈ L3, (a.card.choose 2 - 1) ≤ ∑ a ∈ L, (a.card.choose 2 - 1) at hle
    omega
  have hge2 : ∀ a ∈ L3, 2 ≤ a.card.choose 2 - 1 := fun a ha => by
    have h3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    have h3c : (3 : ℕ).choose 2 = 3 := rfl
    have := h3c ▸ Nat.choose_le_choose 2 h3
    omega
  have h2m : 2 * L3.card ≤ ∑ a ∈ L3, (a.card.choose 2 - 1) := by
    calc 2 * L3.card = ∑ _a ∈ L3, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ L3, (a.card.choose 2 - 1) := Finset.sum_le_sum hge2
  refine ⟨by omega, ?_⟩
  rintro ⟨b, hbL, hb4⟩
  have hb3 : b ∈ L3 := Finset.mem_filter.mpr ⟨hbL, by omega⟩
  have hb5 : 5 ≤ b.card.choose 2 - 1 := by
    have h4c : (4 : ℕ).choose 2 = 6 := rfl
    have := h4c ▸ Nat.choose_le_choose 2 hb4
    omega
  have hsplit : ∑ a ∈ L3, (a.card.choose 2 - 1) =
      (b.card.choose 2 - 1) + ∑ a ∈ L3.erase b, (a.card.choose 2 - 1) :=
    (Finset.add_sum_erase L3 (fun a => a.card.choose 2 - 1) hb3).symm
  have her : 2 * (L3.erase b).card ≤ ∑ a ∈ L3.erase b, (a.card.choose 2 - 1) := by
    calc 2 * (L3.erase b).card = ∑ _a ∈ L3.erase b, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ L3.erase b, (a.card.choose 2 - 1) :=
          Finset.sum_le_sum fun a ha => hge2 a (Finset.mem_of_mem_erase ha)
  have hcard_er : (L3.erase b).card + 1 = L3.card := by
    have := Finset.card_erase_add_one hb3; omega
  omega

/-- If `∀ b ∈ L, b.card ≤ 3`, `|L_{≥3}| = 4`, and `|⋃ L_{≥3}| = 12`, then the four triples are
pairwise disjoint. -/
lemma four_triples_full_support_disjoint (L : Finset (Finset (Fin 12)))
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hm4 : (L.filter fun b => 3 ≤ b.card).card = 4)
    (hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
      a ≠ b → ¬ (a ∩ b).Nonempty := by
  let L3 := L.filter (fun b => 3 ≤ b.card)
  change L3.card = 4 at hm4
  change (L3.biUnion id).card = 12 at hw12
  have hall3 : ∀ a ∈ L3, a.card = 3 := fun a ha => by
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := hle3 a (Finset.mem_filter.mp ha).1
    omega
  intro a ha b hb hab hmeet
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
  have hun : L3.biUnion id = (L3.erase b).biUnion id ∪ b := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase, id_eq]
    constructor
    · rintro ⟨c, hc, hzc⟩
      by_cases hcb : c = b
      · exact Or.inr (hcb ▸ hzc)
      · exact Or.inl ⟨c, ⟨hcb, hc⟩, hzc⟩
    · rintro (⟨c, ⟨_, hc⟩, hzc⟩ | hzb)
      · exact ⟨c, hc, hzc⟩
      · exact ⟨b, hb, hzb⟩
  have hcard_er : (L3.erase b).card = 3 := by
    have hb' : b ∈ L3 := hb
    have := Finset.card_erase_of_mem hb'; omega
  have hle_er : ((L3.erase b).biUnion id).card ≤ 9 := by
    calc ((L3.erase b).biUnion id).card
        ≤ ∑ c ∈ L3.erase b, c.card := Finset.card_biUnion_le
      _ = ∑ _c ∈ L3.erase b, 3 := Finset.sum_congr rfl fun c hc => hall3 c (Finset.mem_of_mem_erase hc)
      _ = 9 := by rw [Finset.sum_const, smul_eq_mul, hcard_er]
  have hx_in_inter : x ∈ (L3.erase b).biUnion id ∩ b := by
    refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, hxa⟩, hxb⟩
  have hinter_pos : 1 ≤ ((L3.erase b).biUnion id ∩ b).card := Finset.card_pos.mpr ⟨x, hx_in_inter⟩
  have hinc := Finset.card_union_add_card_inter ((L3.erase b).biUnion id) b
  have hb_card : b.card = 3 := hall3 b hb
  rw [← hun] at hinc
  omega

end E19H4Analytic

end

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1

open scoped Classical

/-- H1: Low-block-count `n = 12` surviving core (`19 ≤ L.card ≤ 35`, `b_max ≤ 5`, `4 ≤ |L_{≥3}|`,
maximal peeled 12-core `M` outside `|M| ≤ 18`, `E_2(M) = ∅`, `Δ(G_2(M)) ≤ 3`, Peeled-Core Fournier,
and `n = 12` Pair-Coloring Cone Lift). Covers all `16 ≤ |L_{≥3}| ≤ 20` and sits at the exact
`∑ |b| ≤ 85` Kempe Rule 1 threshold eliminating `(7, 7)` 2-edges. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    19 ≤ L.card →
    L.card ≤ 35 →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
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
    (∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) →
      28 ≤ L.card ∧ ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: High-block-count small-support / cone-vertex `n = 12` surviving core (`36 ≤ L.card`,
`4 ≤ |L_{≥3}| ≤ 15`, `b_max ≤ 5`, `|⋃ L_{≥3}| ≤ 11`, outside `Δ(G_2(M)) ≤ 3`, Peeled-Core Fournier,
and all-large-outside cone lift). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 →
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
    (∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) → ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: High-block-count full-support `n = 12` core with a 4-block or 5-block (`36 ≤ L.card`,
`4 ≤ |L_{≥3}| ≤ 13`, `b_max ∈ {4, 5}`, `|⋃ L_{≥3}| = 12`, outside `Δ(G_2(M)) ≤ 3` and
Peeled-Core Fournier). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, 4 ≤ b.card) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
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

/-- H4: High-block-count full-support all-triples `n = 12` core (`36 ≤ L.card`,
`5 ≤ |L_{≥3}| ≤ 15`, `∀ b ∈ L, b.card ≤ 3`, `|⋃ L_{≥3}| = 12`, outside `Δ(G_2(M)) ≤ 3` and
Peeled-Core Fournier). -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 3) →
    36 ≤ L.card →
    5 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 15 →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hcore _hgt hL3_4 hle5 _hThmC
  -- Step 1: Extract maximal peeled 12-core M and close |M| ≤ 18, E_2(M) = ∅, Δ(G_2(M)) ≤ 3, and Fournier
  obtain ⟨S, hSL, hSL3, hSdeg, _hSviz⟩ := hcore
  obtain ⟨M, hML, hSM, hMdeg, hMext⟩ := E19H2Core.exists_maximal_peeled_core L S hSL hSdeg
  have hML3 : ∀ a ∈ L, 3 ≤ a.card → a ∈ M := fun a ha h3 => hSM (hSL3 a ha h3)
  have hMlin : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (hML ha) b (hML hb)
  by_cases hM18 : M.card ≤ 18
  · exact hMext (E19Wave5.pair_color_of_card_le_linear_frac (r := 2) M (by omega) (by omega)
      (fun a ha => hsize a (hML ha)) hMlin)
  have hM19 : 19 ≤ M.card := by omega
  have hL19 : 19 ≤ L.card := hM19.trans (Finset.card_le_card hML)
  by_cases hM_no2 : ∀ e ∈ M, 3 ≤ e.card
  · exact hMext (E19Wave5.pair_color_of_n_le_cutoff (r := 3) M (by omega) (by omega) hM_no2 hMlin)
  have hM_has2 : ∃ e ∈ M, e.card = 2 := by
    push Not at hM_no2
    obtain ⟨e, heM, hlt3⟩ := hM_no2
    have h2 := hsize e (hML heM)
    exact ⟨e, heM, by omega⟩
  by_cases hdeg3 : ∀ v : Fin 12, (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 3
  · have hcol3 : ∃ c3 : Finset (Fin 12) → Fin 12,
        ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b := by
      let L3 := L.filter (fun a => 3 ≤ a.card)
      obtain ⟨c, hc⟩ := E19Wave5.pair_color_of_n_le_cutoff (r := 3) L3 (by omega) (by omega)
        (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
      refine ⟨fun a => if h : a ∈ L3 then c ⟨a, h⟩ else 0, fun a haL ha3 b hbL hb3 hne hmeet => ?_⟩
      have ha : a ∈ L3 := Finset.mem_filter.mpr ⟨haL, ha3⟩
      have hb : b ∈ L3 := Finset.mem_filter.mpr ⟨hbL, hb3⟩
      simp only [dif_pos ha, dif_pos hb]
      exact hc ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (Subtype.mk.inj h)) hmeet
    exact hMext (E19H4Analytic.extend_of_deg2_le_three_on_core L M hML hsize hlin hcov hdeg3 hcol3)
  have hM_deg4 : ∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card := by
    push Not at hdeg3; obtain ⟨v, hv⟩ := hdeg3; exact ⟨v, by omega⟩
  by_cases hfour : ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
      (∀ B : Finset (Fin 12),
        B ⊆ Finset.univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
        B.Nonempty →
        ∃ x ∈ B, ((M.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
  · obtain ⟨k, c3, hc3, hdeg, hfor⟩ := hfour
    exact hMext (E19H4Analytic.color_of_fournier_on_core L M hML hsize c3 hc3 hdeg hfor)
  -- Step 2: Close pair-colorable cone vertices on Fin 12
  by_cases hcone_ok : ∃ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) ∧
      (L.card ≤ 27 ∨ ∀ a ∈ L, v₀ ∉ a → 3 ≤ a.card)
  · obtain ⟨v₀, hv₀, hcond⟩ := hcone_ok
    exact E19H4Analytic.color_of_cone_vertex_12 L hsize hlin hcov hle5 v₀ hv₀ hcond
  have hno_cone : ∀ v₀ : Fin 12, (∀ a ∈ L, v₀ ∈ a → a.card = 2) →
      28 ≤ L.card ∧ ∃ a ∈ L, v₀ ∉ a ∧ a.card = 2 := by
    intro v₀ hv₀
    have hnot : ¬ (L.card ≤ 27 ∨ ∀ a ∈ L, v₀ ∉ a → 3 ≤ a.card) := fun h => hcone_ok ⟨v₀, hv₀, h⟩
    push Not at hnot
    obtain ⟨h28, a, haL, hnv0, hlt3⟩ := hnot
    have h2' := hsize a haL
    exact ⟨by omega, a, haL, hnv0, by omega⟩
  have hMpack : ∃ M' ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M') ∧
      (∀ a ∈ M', 12 ≤ ((M'.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      19 ≤ M'.card ∧
      (∃ e ∈ M', e.card = 2) ∧
      (∃ v : Fin 12, 4 ≤ (M'.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ v : Fin 12, k + (M'.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
        (∀ B : Finset (Fin 12),
          B ⊆ Finset.univ.filter (fun v => k + (M'.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
          B.Nonempty →
          ∃ x ∈ B, ((M'.filter fun e => e.card = 2).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :=
    ⟨M, hML, hML3, hMdeg, hM19, hM_has2, hM_deg4, hfour⟩
  -- Step 3: Split at the exact Kempe Rule 1 threshold L.card ≤ 35 vs 36 ≤ L.card
  by_cases hle35 : L.card ≤ 35
  · exact h1 L hsize hlin hcov hle5 hL19 hle35 hL3_4 hMpack hno_cone
  have h36 : 36 ≤ L.card := by omega
  obtain ⟨hm15, hm13_of_4⟩ := E19H4Analytic.high_card_L3_bounds_12 L hsize hlin hcov h36
  -- Step 4: Split 36 ≤ L.card into small-support (|⋃ L_{≥3}| ≤ 11) vs full-support (|⋃ L_{≥3}| = 12)
  by_cases hw11 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11
  · exact h2 L hsize hlin hcov hle5 h36 hL3_4 hm15 hw11 hMpack
      (fun v₀ hv₀ => (hno_cone v₀ hv₀).2)
  have hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 := by
    have hle12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 12 := by
      calc ((L.filter fun b => 3 ≤ b.card).biUnion id).card
          ≤ (Finset.univ : Finset (Fin 12)).card := Finset.card_le_univ _
        _ = 12 := by simp
    omega
  -- Step 5: Split full-support 36 ≤ L.card into max|b| ∈ {4, 5} (H3) vs all-triples (H4)
  by_cases hex4 : ∃ b ∈ L, 4 ≤ b.card
  · exact h3 L hsize hlin hcov hle5 hex4 h36 hL3_4 (hm13_of_4 hex4) hw12 hMpack
  have hle3 : ∀ b ∈ L, b.card ≤ 3 := by
    intro b hb; by_contra hgt3; exact hex4 ⟨b, hb, by omega⟩
  have hm5 : 5 ≤ (L.filter fun b => 3 ≤ b.card).card := by
    by_contra hlt5
    have hm4 : (L.filter fun b => 3 ≤ b.card).card = 4 := by omega
    have hdisj := E19H4Analytic.four_triples_full_support_disjoint L hle3 hm4 hw12
    apply hfour
    refine ⟨1, fun _ => ⟨0, by decide⟩, ?_, ?_, ?_⟩
    · intro A B hne hmeet
      exact (hdisj A.1 A.2 B.1 B.2 (fun h => hne (Subtype.ext h)) hmeet).elim
    · intro v
      have hv_in : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id := by
        have huniv : (L.filter fun b => 3 ≤ b.card).biUnion id = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hw12)
        rw [huniv]; exact Finset.mem_univ v
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv_in
      have hd := E19H4Analytic.deg2_add_two_L3_le_11 L M hML hsize hlin hcov v
      have hpos : 1 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hva⟩⟩
      omega
    · intro B hB hBne
      obtain ⟨v, hvB⟩ := hBne
      have hv_eq := (Finset.mem_filter.mp (hB hvB)).2
      have hv_in : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id := by
        have huniv : (L.filter fun b => 3 ≤ b.card).biUnion id = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hw12)
        rw [huniv]; exact Finset.mem_univ v
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv_in
      have hd := E19H4Analytic.deg2_add_two_L3_le_11 L M hML hsize hlin hcov v
      have hpos : 1 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hva⟩⟩
      omega
  exact h4 L hsize hlin hcov hle3 h36 hm5 hm15 hw12 hMpack

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1
