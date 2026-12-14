import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Ported spectral/group-packing reduction of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1`

Fuses our def-free unconditional Normalized Spectral Tutte-Berge + Peeling engine (`E19Wave5`) with
Max-Saving Arbitrary-Size Group Packings (`E19GroupPack`), proving unconditionally for ALL linear
hypergraphs `K` on `Fin n` with minimum rank `r >= 3` (zero `noThree`, zero criticality):
1. **Spectral Cutoff (`pair_color_of_n_le_cutoff`)**: `n <= 2*r^2 - r - 1` (closes ALL `r=3, n <= 14`,
   `r=4, n <= 27`, `r=5, n <= 44`, `r=6, n <= 65`, ...).
2. **Quadratic Excess (`pair_color_of_card_le_quad`)**: `|K| <= n + 2*r*(r - 1)` for ALL `n`.
3. **Linear Ratio (`pair_color_of_card_le_linear_frac`)**: `(3*r - 2)*|K| <= (5*r - 4)*n`
   (approaching `5/3 * n`, also valid for `r >= 2`).
4. **Theorem N-CS (`theorem_ncs_pair_color`)**: Completely non-uniform `2n - O(n^{4/5})` closure:
   `|K| <= 2*n` and `6 * r^2 * n^4 <= (r - 1)^2 * (2*n - |K|)^5` (valid for ALL `r >= 2`).
5. **General Non-Uniform `t = 1` Matching Peeling (`theorem_t1_quad_peel`)**: For ANY nonempty
   disjoint matching `M <= K`, `|K| + 3 <= n + 2*r*(r - 1) + |M|` (strictly beats `t = 0` for `|M| >= 4`,
   powered by Theorem P-INT + `caseB_t1_bound` killing Case B for ALL `r >= 3, n`).
6. **Theorem U1 (`theorem_u_2n_plus_1`)**: Zero-exception closure of ALL `r`-uniform `|K| <= 2*n + 1`
   for ALL `r >= 3` and ALL `n`.
7. **Theorem U1-M (`theorem_u_one_matching_past_2n`)**: For ALL `r`-uniform `K` and ANY nonempty
   disjoint matching `M <= K`, `|K| <= 2*n + |M| - 2`.
8. **Theorem U+ (`theorem_u_plus_peeling`)**: `r`-uniform 3-peeling past `2*n` up to
   `(5*r - 7)/(2*r - 2) * n -> 2.5 * n` (`2*n + 3` for `r = 3`, `2.167*n` for `r = 4`, `2.25*n` for `r = 5`).
9. **Clean 3-Leaf Frontier (`H1`, `H2`, `H3`)**:
   - `H1`: Strictly non-uniform Branch 1 (deficiency 1, positive star `>= r + 1`), armed with all non-uniform barriers.
   - `H2`: Strictly non-uniform Branch 2 (zero-mass incidence dependence on `image L`, `2*r <= k`), armed with all non-uniform barriers.
   - `H3`: Pure `r`-uniform Branch 2 (zero-mass incidence dependence on `image L`, `2*r <= k`), armed with Theorems U1, U1-M, and U+.
-/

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

/-- Convert a disjoint matching of size `K.card - numCol` in `K` into a proper `n`-coloring of `K`. -/
lemma coloring_of_disjoint_matching_colors {n numCol : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * numCol)
    (L R : Fin (K.card - numCol) → Finset (Fin n))
    (hLmem : ∀ i, L i ∈ K) (hRmem : ∀ i, R i ∈ K)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLRne : ∀ i j, L i ≠ R j) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hKn : K.card ≤ numCol
  · let e : {A // A ∈ K} ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun A => Fin.castLE hKn (e A), fun A B hne _ hceq => ?_⟩
    exact hne (e.injective (Fin.castLE_injective hKn hceq))
  · let m := K.card - numCol
    have hm_le : m ≤ numCol := by omega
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
    have hRest_card : Rest.card = numCol - m := by
      have hsub : ML ∪ MR ⊆ K := Finset.union_subset hML_sub hMR_sub
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hMLR_disj, hML_card, hMR_card]
      omega
    let eR : {A // A ∈ Rest} ≃ Fin (numCol - m) := Fintype.equivFinOfCardEq (by simp [hRest_card])
    let c : {A // A ∈ K} → Fin numCol := fun A =>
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

lemma coloring_of_disjoint_matching {n : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * n)
    (L R : Fin (K.card - n) → Finset (Fin n))
    (hLmem : ∀ i, L i ∈ K) (hRmem : ∀ i, R i ∈ K)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLRne : ∀ i j, L i ≠ R j) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  coloring_of_disjoint_matching_colors K hK_le L R hLmem hRmem hLinj hRinj hLRne hdisj

/- ## Section 2: Disjointness Graph and Tutte-Berge Apex-Graph Reduction -/

section SpectralCore

variable (disjGraph : ∀ {n : ℕ} (H : Finset (Finset (Fin n))), SimpleGraph {A : Finset (Fin n) // A ∈ H})
  (hDG : ∀ {n : ℕ} (H : Finset (Finset (Fin n))) (A B : {A : Finset (Fin n) // A ∈ H}),
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1)

include disjGraph hDG in
lemma tutte_matching_or_violator_colors {n numCol : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * numCol)
    (hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * numCol) :
    ∃ L R : Fin (K.card - numCol) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧ ∀ i, Disjoint (L i) (R i) := by
  by_cases hKn : K.card ≤ numCol
  · have hzero : K.card - numCol = 0 := by omega
    have hemp : ∀ i : Fin (K.card - numCol), False := fun i => by have := i.isLt; omega
    exact ⟨fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim⟩
  let V := {A : Finset (Fin n) // A ∈ K}
  let d := 2 * numCol - K.card
  let W := V ⊕ Fin d
  have hW_card : Fintype.card W = 2 * numCol := by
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
          exact even_two_mul numCol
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
      have hU_card : U.ncard = 2 * numCol - H.card := by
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
            change (disjGraph K).Adj ⟨(hV_eq x).choose, _⟩ ⟨(hV_eq y).choose, _⟩
            have hadj' : (⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩ : {A // A ∈ H}) ≠
                ⟨(hV_eq y).choose, (hV_eq y).choose_spec.choose⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := (hDG H _ _).mp hadj
            exact (hDG K _ _).mpr ⟨fun hEq => hadj'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ K)) hEq)), hadj'.2⟩
          · intro hadj
            have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj x.1 y.1 := hadj
            have hg : Gaux.Adj x.1 y.1 := hsub_adj.adj_sub
            rw [hx, hy] at hg
            have hg' : (⟨(hV_eq x).choose, _⟩ : V) ≠ ⟨(hV_eq y).choose, _⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := (hDG K _ _).mp hg
            exact (hDG H _ _).mpr ⟨fun hEq => hg'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ H)) hEq)), hg'.2⟩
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
  have hS_ge : 2 * (K.card - numCol) ≤ S.card := by omega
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
      have hne : a ≠ f a := ((hDG K a (f a)).mp (hf_adj a ha)).1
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
  have hLeft_ge : K.card - numCol ≤ Left.card := by
    have hsum : Left.card + Right.card = S.card := by
      rw [← Finset.card_union_of_disjoint hLR_disj, hLR_union]
    omega
  let eL : Fin Left.card ≃ {a : V // a ∈ Left} := (Fintype.equivFinOfCardEq (Fintype.card_coe Left)).symm
  let emb : Fin (K.card - numCol) → {a : V // a ∈ Left} := fun i => eL (Fin.castLE hLeft_ge i)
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
    exact ((hDG K _ _).mp (hf_adj _ hiS)).2
include disjGraph hDG in
lemma tutte_matching_or_violator {n : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * n)
    (hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n) :
    ∃ L R : Fin (K.card - n) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧ ∀ i, Disjoint (L i) (R i) :=
  tutte_matching_or_violator_colors disjGraph hDG K hK_le hno_viol

/- ## Section 3: Gram and Shifted Gram Matrices + Hermitian Identities -/

lemma gramMat_apply {n : ℕ} (H : Finset (Finset (Fin n)))
    (A B : {A : Finset (Fin n) // A ∈ H}) :
    ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) A B = ((A.1 ∩ B.1).card : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have h1 : ∀ v : Fin n, (if v ∈ A.1 then (1 : ℝ) else 0) * (if v ∈ B.1 then 1 else 0) =
      if v ∈ A.1 ∩ B.1 then (1 : ℝ) else 0 := by
    intro v
    by_cases hA : v ∈ A.1 <;> by_cases hB : v ∈ B.1 <;> simp [hA, hB]
  simp_rw [h1]
  rw [Finset.sum_boole]
  congr 2; ext v; simp
include disjGraph hDG in
lemma gramMat_eq_allOnes_add_sMat {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) = (Matrix.of fun (_ _ : {A // A ∈ H}) => (1 : ℝ)) + (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) := by
  ext A B
  rw [gramMat_apply, Matrix.add_apply]
  simp only [Matrix.of_apply]
  by_cases hEq : A = B
  · subst hEq; simp
  · simp only [hEq, ↓reduceIte]
    have hne : A.1 ≠ B.1 := fun h => hEq (Subtype.ext h)
    have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 A.2 B.1 B.2 hne
    by_cases hdisj : Disjoint A.1 B.1
    · have hadj : (disjGraph H).Adj A B := (hDG H A B).mpr ⟨hEq, hdisj⟩
      have hemp : A.1 ∩ B.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      simp [hadj, hemp]
    · have hnadj : ¬ (disjGraph H).Adj A B := fun h => hdisj ((hDG H A B).mp h).2
      have hne_inter : (A.1 ∩ B.1).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
      have hge1 : 1 ≤ (A.1 ∩ B.1).card := Finset.card_pos.mpr hne_inter
      have hcard1 : (A.1 ∩ B.1).card = 1 := by omega
      simp [hnadj, hcard1]
lemma gramMat_quad_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) =
      dotProduct (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) := by
  calc dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x)
      = dotProduct x ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) *ᵥ (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct (x ᵥ* (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)) (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) := Matrix.dotProduct_mulVec x ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)) _
    _ = dotProduct (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
lemma gramMat_psd {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    0 ≤ dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) := by
  rw [gramMat_quad_eq]
  exact Finset.sum_nonneg fun v _ => mul_self_nonneg _
lemma gramMat_rank_le {n : ℕ} (H : Finset (Finset (Fin n))) :
    (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)).rank ≤ n := by
  change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) ≤ n
  have hcomp : Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)) =
      (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))).comp (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ) := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp [Matrix.mulVecLin_mul]
  rw [hcomp, LinearMap.range_comp]
  calc Module.finrank ℝ (Submodule.map (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)))
          (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ)))
      ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0))ᵀ)) :=
        Submodule.finrank_map_le _ _
    _ ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
    _ = n := by simp
include disjGraph in
lemma sMat_isHermitian {n : ℕ} (H : Finset (Finset (Fin n))) : ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
  by_cases hEq : A = B
  · subst hEq; simp
  · have hEq' : B ≠ A := Ne.symm hEq
    simp only [hEq, hEq', ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj B A
    · simp [hadj, (disjGraph H).adj_symm hadj]
    · have hn : ¬ (disjGraph H).Adj A B := fun h => hadj ((disjGraph H).adj_symm h)
      simp [hadj, hn]
include disjGraph in
lemma sMatComp_isHermitian {n : ℕ} (H : Finset (Finset (Fin n)))
    (C : (disjGraph H).ConnectedComponent) : ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).IsHermitian := by
  ext A B
  have h := congrFun (congrFun (sMat_isHermitian disjGraph H) A.1) B.1
  simpa [Matrix.conjTranspose_apply] using h
include disjGraph in
lemma sMat_eq_zero_of_diff_comp {n : ℕ} (H : Finset (Finset (Fin n)))
    {A B : {A : Finset (Fin n) // A ∈ H}}
    (hdiff : (disjGraph H).connectedComponentMk A ≠ (disjGraph H).connectedComponentMk B) :
    (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) A B = 0 := by
  simp only [Matrix.of_apply]
  have hne : A ≠ B := fun h => hdiff (by rw [h])
  have hnadj : ¬ (disjGraph H).Adj A B := fun h =>
    hdiff (SimpleGraph.ConnectedComponent.eq.mpr h.reachable)
  simp [hne, hnadj]
include disjGraph hDG in
lemma dotProduct_gramMat_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) = (∑ A, x A) ^ 2 + dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := by
  rw [gramMat_eq_allOnes_add_sMat disjGraph hDG H hlin, Matrix.add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq]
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
include disjGraph in
lemma sMatComp_quad_abs_le {n : ℕ} (H : Finset (Finset (Fin n)))
    (C : (disjGraph H).ConnectedComponent) (v : C.supp → ℝ) :
    dotProduct (fun e => |v e|) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e => |v e|)) ≤
      dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
  simp only [Matrix.of_apply]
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
include disjGraph in
lemma sMat_quad_split {n : ℕ} (H : Finset (Finset (Fin n)))
    (x : {A : Finset (Fin n) // A ∈ H} → ℝ) :
    dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) =
      ∑ C : (disjGraph H).ConnectedComponent,
        dotProduct (fun e : C.supp => x e.1) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e : C.supp => x e.1)) := by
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
  have hpart : ∀ A : V, ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) A =
      ∑ B ∈ (Finset.univ : Finset V).filter (fun B =>
        (disjGraph H).connectedComponentMk B = (disjGraph H).connectedComponentMk A),
        (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) A B * x B := by
    intro A
    simp only [Matrix.mulVec, dotProduct]
    symm
    refine Finset.sum_subset (Finset.filter_subset
      (fun B : V => (disjGraph H).connectedComponentMk B = (disjGraph H).connectedComponentMk A) Finset.univ) ?_
    intro B _ hB
    have hdiff : (disjGraph H).connectedComponentMk A ≠ (disjGraph H).connectedComponentMk B := by
      intro hEq; exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hEq.symm⟩)
    rw [sMat_eq_zero_of_diff_comp disjGraph H hdiff, zero_mul]
  have hcomp_term : ∀ C : Comp,
      dotProduct (fun e : C.supp => x e.1) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e : C.supp => x e.1)) =
        ∑ A ∈ (Finset.univ : Finset V).filter (fun A => (disjGraph H).connectedComponentMk A = C),
          x A * ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) A := by
    intro C
    have hinner : ∀ e : C.supp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e' : C.supp => x e'.1)) e = ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) e.1 := by
      intro e
      have hAC : (disjGraph H).connectedComponentMk e.1 = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2
      rw [hpart e.1, hAC]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact hsum_comp C (fun B => (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) e.1 B * x B)
    simp only [dotProduct]
    simp_rw [hinner]
    exact hsum_comp C (fun A => x A * ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) A)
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

include disjGraph in
/-- For ANY PSD component `C` of `disjGraph H` with `2 ≤ r`, normalized Cauchy-Schwarz gives
`(r - 1) * |C| ≤ r * rank(S[C])`, hence `|C| + (if Odd |C| then 1 else 0) ≤ 2 * rank(S[C])`. -/
lemma caseB_comp_rank_nat_ineq {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (C : (disjGraph H).ConnectedComponent)
    (hpsd : ∀ v : C.supp → ℝ, 0 ≤ dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v)) :
    Fintype.card C.supp * (r - 1) ≤ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank * r := by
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
  let N : Matrix C.supp C.supp ℝ := Dinv * (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv
  have hN_apply : ∀ A B : C.supp, N A B = dinv A * (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A B * dinv B := by
    intro A B; simp [N, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hN_diag : ∀ A : C.supp, N A A = 1 := by
    intro A
    rw [hN_apply]
    have hdiagS : (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A A = dvec A := by simp [dvec]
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
    simp only [Matrix.of_apply, hne1, ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]; ring
    · simp [hadj]
  have hN_herm : N.IsHermitian := by
    ext A B
    simp only [Matrix.conjTranspose_apply, star_trivial, hN_apply]
    have hS : (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) B A = (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A B := by
      have h := congrFun (congrFun (sMatComp_isHermitian disjGraph H C) A) B
      simpa [Matrix.conjTranspose_apply] using h
    rw [hS]; ring
  have hN_rank : N.rank = ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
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
    have hle1 : N.rank ≤ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
      have hNdef : N = Dinv * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) := Matrix.mul_assoc _ _ _
      rw [hNdef]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    have hle2 : ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ N.rank := by
      have hrec : Dpos * (N * Dpos) = (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) := by
        calc Dpos * (N * Dpos)
            = (Dpos * Dinv) * (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * (Dinv * Dpos) := by
                dsimp only [N]; simp only [Matrix.mul_assoc]
          _ = (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) := by rw [hDmul', hDmul, Matrix.one_mul, Matrix.mul_one]
      rw [← hrec]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    exact le_antisymm hle1 hle2
  have hN_psd : ∀ x : C.supp → ℝ, 0 ≤ dotProduct x (N *ᵥ x) := by
    intro x
    have hxv : x ᵥ* Dinv = Dinv *ᵥ x := by
      rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
    have hNmul : N *ᵥ x = Dinv *ᵥ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by
      calc N *ᵥ x = (Dinv * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv)) *ᵥ x := by dsimp only [N]; rw [Matrix.mul_assoc]
        _ = Dinv *ᵥ (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Dinv *ᵥ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
    calc (0 : ℝ) ≤ dotProduct (Dinv *ᵥ x) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := hpsd (Dinv *ᵥ x)
      _ = dotProduct (x ᵥ* Dinv) ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [hxv]
      _ = dotProduct x (Dinv *ᵥ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x))) := (Matrix.dotProduct_mulVec x Dinv _).symm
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
  have hrank_eq : ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank = PosSet.card := by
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
  have hcs2 : (k : ℝ) ^ 2 ≤ (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank : ℝ) * ((k : ℝ) * (r : ℝ) / ((r : ℝ) - 1)) :=
    hcs.trans (mul_le_mul_of_nonneg_left htrN2_k (Nat.cast_nonneg _))
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hrat : (k : ℝ) * ((r : ℝ) - 1) ≤ (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank : ℝ) * (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcs2 (le_of_lt hrm1_pos)
    have hrhs : (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank : ℝ) * ((k : ℝ) * (r : ℝ) / ((r : ℝ) - 1)) * ((r : ℝ) - 1) =
        (k : ℝ) * ((((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank : ℝ) * (r : ℝ)) := by
      field_simp [ne_of_gt hrm1_pos]
    rw [hrhs] at hmul
    have hlhs : (k : ℝ) ^ 2 * ((r : ℝ) - 1) = (k : ℝ) * ((k : ℝ) * ((r : ℝ) - 1)) := by ring
    rw [hlhs] at hmul
    exact le_of_mul_le_mul_left hmul hkR_pos
  have h1 : (((k * (r - 1) : ℕ) : ℝ)) ≤ ((((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank * r : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, Nat.cast_mul]
    exact hrat
  exact_mod_cast h1
include disjGraph in
lemma caseB_comp_rank_bound {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (C : (disjGraph H).ConnectedComponent)
    (hpsd : ∀ v : C.supp → ℝ, 0 ≤ dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v)) :
    Fintype.card C.supp + (if Odd (Fintype.card C.supp) then 1 else 0) ≤ 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
  let k : ℕ := Fintype.card C.supp
  have hnat_ineq : k * (r - 1) ≤ ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank * r :=
    caseB_comp_rank_nat_ineq disjGraph H hr hsize C hpsd
  have h12 : k ≤ 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
    have h1 : r ≤ 2 * (r - 1) := by omega
    have h2 : k * r ≤ (2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank) * r := by
      calc k * r ≤ k * (2 * (r - 1)) := Nat.mul_le_mul_left k h1
        _ = 2 * (k * (r - 1)) := by ring
        _ ≤ 2 * (((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank * r) := Nat.mul_le_mul_left 2 hnat_ineq
        _ = (2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank) * r := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  change k + (if Odd k then 1 else 0) ≤ 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]
    rcases hodd with ⟨t, ht⟩
    omega
  · simp only [hodd, ↓reduceIte, add_zero]
    omega

include disjGraph in
/-- Block-diagonal rank inequality: `∑ C, rank(S[C]) ≤ rank(S_H)`. -/
lemma sum_comp_rank_le_sMat_rank {n : ℕ} (H : Finset (Finset (Fin n))) :
    ∑ C : (disjGraph H).ConnectedComponent, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  let res : LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) →ₗ[ℝ]
      (∀ C : Comp, LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) := {
    toFun := fun x C =>
      ⟨fun e => x.1 e.1, by
        ext e
        have hrow := congrFun x.2 e.1
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
          Matrix.of_apply] at hrow ⊢
        refine Eq.trans ?_ hrow; symm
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
          have hz := sMat_eq_zero_of_diff_comp disjGraph H hdiff; simp only [Matrix.of_apply] at hz; rw [hz, zero_mul]⟩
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
  have hker_le : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤
      ∑ C : Comp, Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) := by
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
  have hfn_H : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) = H.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
    have hdimV : Module.finrank ℝ ({A : Finset (Fin n) // A ∈ H} → ℝ) = H.card := by simp
    omega
  have hfn_sum : ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank +
      ∑ C : Comp, Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) = H.card := by
    rw [← Finset.sum_add_distrib, ← hcard_split]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hfn_C := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))
    simpa [Matrix.rank] using hfn_C
  change ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))))
  omega

include disjGraph hDG in
/-- Unconditional (`htri`-free) Case B Refutation: if every component `C` of `disjGraph H` has
`(Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)` PSD, then `H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n`. -/
theorem caseB_bound {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hall_psd : ∀ (C : (disjGraph H).ConnectedComponent) (v : C.supp → ℝ),
      0 ≤ dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v)) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  have hsMat_psd : ∀ x : V → ℝ, 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := by
    intro x
    rw [sMat_quad_split disjGraph H x]
    exact Finset.sum_nonneg fun C _ => hall_psd C _
  have hker_sub : LinearMap.ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))) ≤
      LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) := by
    intro x hx
    change (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x = 0
    have hgx : ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x = 0 := hx
    have hq0 : dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) = 0 := by rw [hgx, dotProduct_zero]
    rw [dotProduct_gramMat_eq disjGraph hDG H hlin x] at hq0
    have hs0 : dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) = 0 := by
      have h1 : 0 ≤ (∑ A : V, x A) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := hsMat_psd x
      linarith
    exact psd_mulVec_eq_zero_of_quad_eq_zero (sMat_isHermitian disjGraph H) hsMat_psd hs0
  have hsMat_rank_le : ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank ≤ n := by
    have hker_le := Submodule.finrank_mono hker_sub
    have hfn_S := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
    have hfn_G := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))
    have hG_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) ≤ n :=
      gramMat_rank_le H
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤ n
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
    _ ≤ ∑ C : Comp, 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank :=
          Finset.sum_le_sum fun C _ => caseB_comp_rank_bound disjGraph H hr hsize C (hall_psd C)
    _ = 2 * ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank := Nat.mul_le_mul_left 2 (sum_comp_rank_le_sMat_rank disjGraph H)
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 hsMat_rank_le

/- ## Section 5: Upgraded Arbitrary-`rho` Case A Spectral Analysis -/
include disjGraph hDG in
lemma caseA_other_comp_posDef {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0) :
    ∀ C : (disjGraph H).ConnectedComponent, C ≠ Cstar →
      ∀ w : C.supp → ℝ, w ≠ 0 → 0 < dotProduct w ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ w) := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  obtain ⟨v0, hv0⟩ := hneg
  let u0 : Cstar.supp → ℝ := fun e => |v0 e|
  have hu0_neg : dotProduct u0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u0) < 0 :=
    lt_of_le_of_lt (sMatComp_quad_abs_le disjGraph H Cstar v0) hv0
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
  have hy_le : dotProduct y ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ y) ≤ 0 := (sMatComp_quad_abs_le disjGraph H C w).trans hle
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
  have hz_quad : dotProduct z ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ z) < 0 := by
    rw [sMat_quad_split disjGraph H z]
    rw [← Finset.sum_subset (Finset.subset_univ ({Cstar, C} : Finset Comp))]
    · rw [Finset.sum_pair hCne.symm]
      have hz1 : (fun e : Cstar.supp => z e.1) = sy • u0 := funext fun e => dif_pos e.2
      have hz2 : (fun e : C.supp => z e.1) = (-su) • y := funext fun e => by
        have hnot : e.1 ∉ Cstar.supp := fun h => hdisj_CC e.1 h e.2
        dsimp only [z]; rw [dif_neg hnot, dif_pos e.2]; simp
      rw [hz1, hz2, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hterm1 : sy * (sy * dotProduct u0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u0)) < 0 :=
        mul_neg_of_pos_of_neg hy_sum_pos (mul_neg_of_pos_of_neg hy_sum_pos hu0_neg)
      have hterm2 : (-su) * ((-su) * dotProduct y ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ y)) ≤ 0 := by
        have : (-su) * ((-su) * dotProduct y ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ y)) =
            su ^ 2 * dotProduct y ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ y) := by ring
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
  rw [dotProduct_gramMat_eq disjGraph hDG H hlin z, hz_sum] at hge0
  linarith
include disjGraph hDG in
lemma caseA_rank_bound {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hother_pos : ∀ C : (disjGraph H).ConnectedComponent, C ≠ Cstar →
      ∀ w : C.supp → ℝ, w ≠ 0 → 0 < dotProduct w ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ w)) :
    ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank + (H.card - Fintype.card Cstar.supp) ≤ n + 1 := by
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
  have hker_zero_out : ∀ x : V → ℝ, (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x = 0 → ∀ A : V, A ∉ Cstar.supp → x A = 0 := by
    intro x hx A hA
    let C := (disjGraph H).connectedComponentMk A
    have hCne : C ≠ Cstar := fun hEq => hA ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar A).mpr hEq)
    have hCx : (Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e : C.supp => x e.1) = 0 := by
      ext e
      have hrow := congrFun hx e.1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply] at hrow ⊢
      refine Eq.trans ?_ hrow; symm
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
        have hz := sMat_eq_zero_of_diff_comp disjGraph H hdiff; simp only [Matrix.of_apply] at hz; rw [hz, zero_mul]
    have hzero : (fun e : C.supp => x e.1) = 0 := by
      by_contra hne
      have hpos := hother_pos C hCne (fun e : C.supp => x e.1) hne
      rw [hCx, dotProduct_zero] at hpos
      linarith
    exact congrFun hzero ⟨A, (SimpleGraph.ConnectedComponent.mem_supp_iff C A).mpr rfl⟩
  let res : LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) →ₗ[ℝ]
      LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0))) := {
    toFun := fun x => ⟨fun e => x.1 e.1, by
      ext e
      have hrow := congrFun x.2 e.1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply] at hrow ⊢
      refine Eq.trans ?_ hrow; symm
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
        have hz := sMat_eq_zero_of_diff_comp disjGraph H hdiff; simp only [Matrix.of_apply] at hz; rw [hz, zero_mul]⟩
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
  have hker_le : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) :=
    LinearMap.finrank_le_finrank_of_injective hres_inj
  have hfn_H := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
  have hfn_C := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))
  have hdimV : Module.finrank ℝ (V → ℝ) = H.card := by simp [V]
  have hdimC : Module.finrank ℝ (Cstar.supp → ℝ) = k := by simp [k]
  rw [hdimV] at hfn_H
  rw [hdimC] at hfn_C
  have hrank_S_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤ n + 1 := by
    let S_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
    let G_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))
    let J_rg : Submodule ℝ ({A // A ∈ H} → ℝ) := LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (_ _ : {A // A ∈ H}) => (1 : ℝ))))
    have hsEq : Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)) =
        Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)) - Matrix.mulVecLin ((Matrix.of fun (_ _ : {A // A ∈ H}) => (1 : ℝ))) := by
      refine LinearMap.ext fun x => funext fun A => ?_
      have h := congrFun (congrArg (fun M => M *ᵥ x) (gramMat_eq_allOnes_add_sMat disjGraph hDG H hlin)) A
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
        ext A; simp [f1, Matrix.mulVec, dotProduct]
      calc Module.finrank ℝ J_rg
          ≤ Module.finrank ℝ (LinearMap.range f1) := Submodule.finrank_mono hle1
        _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le f1
        _ = 1 := Module.finrank_self ℝ
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq G_rg J_rg
    have hmono : Module.finrank ℝ S_rg ≤ Module.finrank ℝ (G_rg ⊔ J_rg : Submodule ℝ ({A // A ∈ H} → ℝ)) :=
      Submodule.finrank_mono hsub
    change Module.finrank ℝ S_rg ≤ n + 1
    omega
  change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) + (H.card - k) ≤ n + 1
  omega

include disjGraph hDG in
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
      exact hnadj ((hDG H _ _).mpr ⟨hne, hdisj⟩)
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
          exact Finset.disjoint_left.mp ((hDG H _ _).mp hadj).2 ha hb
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

include disjGraph hDG in
/-- Upgraded Case A spectral inequality for ANY `rho > 0` satisfying
`rho ^ 2 ≤ (|A| - 1) * (|B| - 1)` on every edge `A ~ B` of `Cstar`. -/
lemma caseA_spectral_ineq_rho {n r : ℕ} (H : Finset (Finset (Fin n))) (hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0)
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
  have hother_pos := caseA_other_comp_posDef disjGraph hDG H hlin Cstar hneg
  have hrank_Scomp_le : ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank + Rcard ≤ n + 1 :=
    caseA_rank_bound disjGraph hDG H hlin Cstar hother_pos
  let dvec : Cstar.supp → ℝ := fun e => (e.1.1.card : ℝ) - 1
  have hd_pos : ∀ e : Cstar.supp, 0 < dvec e := by
    intro e
    have hr3 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hge : (r : ℝ) ≤ (e.1.1.card : ℝ) := by exact_mod_cast hsize e.1.1 e.1.2
    dsimp only [dvec]; linarith
  let dinv : Cstar.supp → ℝ := fun e => (Real.sqrt (dvec e))⁻¹
  have hdinv_pos : ∀ e : Cstar.supp, 0 < dinv e := fun e => inv_pos.mpr (Real.sqrt_pos.mpr (hd_pos e))
  let Dinv : Matrix Cstar.supp Cstar.supp ℝ := Matrix.diagonal dinv
  let N : Matrix Cstar.supp Cstar.supp ℝ := Dinv * (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv
  have hN_apply : ∀ A B : Cstar.supp, N A B = dinv A * (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A B * dinv B := by
    intro A B; simp [N, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hN_diag : ∀ A : Cstar.supp, N A A = 1 := by
    intro A
    rw [hN_apply]
    have hdiagS : (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A A = dvec A := by simp [dvec]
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
    simp only [Matrix.of_apply, hne1, ↓reduceIte]
    by_cases hadj : (disjGraph H).Adj A.1 B.1
    · simp only [hadj, ↓reduceIte]; ring
    · simp [hadj]
  have hN_herm : N.IsHermitian := by
    ext A B
    simp only [Matrix.conjTranspose_apply, star_trivial, hN_apply]
    have hS : (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) B A = (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) A B := by
      have h := congrFun (congrFun (sMatComp_isHermitian disjGraph H Cstar) A) B
      simpa [Matrix.conjTranspose_apply] using h
    rw [hS]; ring
  have hN_rank : N.rank = ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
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
    have hle1 : N.rank ≤ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := by
      have hNdef : N = Dinv * ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) := Matrix.mul_assoc _ _ _
      rw [hNdef]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    have hle2 : ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ N.rank := by
      have hrec : Dpos * (N * Dpos) = (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) := by
        calc Dpos * (N * Dpos)
            = (Dpos * Dinv) * (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * (Dinv * Dpos) := by
                dsimp only [N]; simp only [Matrix.mul_assoc]
          _ = (Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) := by rw [hDmul', hDmul, Matrix.one_mul, Matrix.mul_one]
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
      have hNmul : N *ᵥ x0 = Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by
        calc N *ᵥ x0 = (Dinv * ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv)) *ᵥ x0 := by dsimp only [N]; rw [Matrix.mul_assoc]
          _ = Dinv *ᵥ (((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) *ᵥ x0) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by rw [← Matrix.mulVec_mulVec, hDinv_x0]
      have hxv : x0 ᵥ* Dinv = v0 := by
        rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]; exact hDinv_x0
      calc dotProduct x0 (N *ᵥ x0)
          = dotProduct x0 (Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0)) := by rw [hNmul]
        _ = dotProduct (x0 ᵥ* Dinv) ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := Matrix.dotProduct_mulVec x0 Dinv _
        _ = dotProduct v0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by rw [hxv]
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
    have hw_quad : dotProduct w ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ w) = dotProduct x (N *ᵥ x) := by
      rw [sMat_quad_split disjGraph H w, Finset.sum_eq_single Cstar]
      · have hwC : (fun e : Cstar.supp => w e.1) = Dinv *ᵥ x := funext fun e => by
          dsimp only [w]; rw [dif_pos e.2]; simp [Dinv, Matrix.mulVec_diagonal]
        have hxv : x ᵥ* Dinv = Dinv *ᵥ x := by
          rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
        have hNmul : N *ᵥ x = Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by
          calc N *ᵥ x = (Dinv * ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv)) *ᵥ x := by dsimp only [N]; rw [Matrix.mul_assoc]
            _ = Dinv *ᵥ (((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * Dinv) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
        calc dotProduct (fun e : Cstar.supp => w e.1) ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (fun e : Cstar.supp => w e.1))
            = dotProduct (Dinv *ᵥ x) ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [hwC]
          _ = dotProduct (x ᵥ* Dinv) ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x)) := by rw [hxv]
          _ = dotProduct x (Dinv *ᵥ ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ (Dinv *ᵥ x))) := (Matrix.dotProduct_mulVec x Dinv _).symm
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
    rw [dotProduct_gramMat_eq disjGraph hDG H hlin w, hw_sum, hw_quad] at hge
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

include disjGraph hDG in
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
      ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0 := by
    by_contra hall; push Not at hall
    have hle := caseB_bound disjGraph hDG H hr hsize hlin hall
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
      have hnat := adj_card_mul_ge_outside disjGraph hDG H hlin Cstar hadj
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
  obtain ⟨hRlt, hdisc, hEord_gt⟩ := caseA_spectral_ineq_rho disjGraph hDG H hr hsize hlin Cstar hneg rho hrho_pos hrho_edge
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
    have hdiag_quad : dotProduct v0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) =
        ∑ A : Cstar.supp, ((A.1.1.card : ℝ) - 1) * (v0 A) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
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
    have hnn : 0 ≤ dotProduct v0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by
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

include disjGraph hDG in
/-- **Theorem H1-1 (Sharp Zero-Peeling Closure of `n ≤ 2*r^2 - r - 1`)**:
Every linear hypergraph `K` on `Fin n` with `3 ≤ r`, `∀ A ∈ K, r ≤ A.card`, and
`n ≤ 2 * r * r - r - 1` is `n`-colorable by disjoint pairs alone! -/
theorem pair_color_of_n_le_cutoff_aux {n r : ℕ} (K : Finset (Finset (Fin n)))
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
      violator_lower_bounds disjGraph hDG H (by omega) hH_size hH_lin hviol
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
      exact hnadj ((hDG H _ _).mpr ⟨hne, hdisj⟩)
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
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator disjGraph hDG K hK_le_2n hno_viol
  exact coloring_of_disjoint_matching K hK_le_2n L R hL hR hLi hRi hLR hd

include disjGraph hDG in
/-- **Theorem H1-2 (Universal Quadratic Cardinality Band `|K| ≤ n + 2*r*(r - 1)`)**:
Every linear hypergraph `K` on `Fin n` with `3 ≤ r`, `∀ A ∈ K, r ≤ A.card`, and
`K.card ≤ n + 2 * r * (r - 1)` is `n`-colorable by disjoint pairs alone! -/
theorem pair_color_of_card_le_quad_aux {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hcard : K.card ≤ n + 2 * r * (r - 1))
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hn : n ≤ 2 * r * r - r - 1
  · exact pair_color_of_n_le_cutoff_aux disjGraph hDG K hr hn hsize hlin
  · have hK_le_2n : K.card ≤ 2 * n := by
      have h1 := cutoff_arith_quad_le r hr
      omega
    have hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
        H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
      intro H hHK
      by_contra hgt
      have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
      obtain ⟨_, _, _, _, _, hH_quad, _, _, _, _⟩ := violator_lower_bounds disjGraph hDG H (by omega)
        (fun A hA => hsize A (hHK hA)) (fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne) hviol
      have hle : H.card ≤ K.card := Finset.card_le_card hHK
      omega
    obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator disjGraph hDG K hK_le_2n hno_viol
    exact coloring_of_disjoint_matching K hK_le_2n L R hL hR hLi hRi hLR hd

include disjGraph hDG in
/-- **Theorem H1-3 (Universal Linear-Fraction Pair-Coloring `(3*r - 2) * |K| ≤ (5*r - 4) * n`)**:
For EVERY `r ≥ 3` and EVERY `n`, every linear hypergraph `K` on `Fin n` with `∀ A ∈ K, r ≤ A.card`
and `(3 * r - 2) * K.card ≤ (5 * r - 4) * n` is `n`-colorable by disjoint pairs alone! -/
theorem pair_color_of_card_le_linear_frac_aux {n r : ℕ} (K : Finset (Finset (Fin n)))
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
    obtain ⟨_, _, _, _, _, _, hH_frac, _, _, _⟩ := violator_lower_bounds disjGraph hDG H hr
      (fun A hA => hsize A (hHK hA)) (fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne) hviol
    have hle : (3 * r - 2) * H.card ≤ (3 * r - 2) * K.card :=
      Nat.mul_le_mul_left (3 * r - 2) (Finset.card_le_card hHK)
    omega
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator disjGraph hDG K hK_le_2n hno_viol
  exact coloring_of_disjoint_matching K hK_le_2n L R hL hR hLi hRi hLR hd


/- ## Section 7: Ordered-Pair Counting, Parity, and Theorem U (r-Uniform |K| ≤ 2n) -/

/-- Ordered-pair counting on any linear hypergraph `H` on `Fin n`. -/
lemma pair_count_le {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ H, A.card * (A.card - 1) ≤ n * (n - 1) := by
  let pairs : Finset (Fin n) → Finset (Fin n × Fin n) := fun A => A.offDiag
  have hcard : ∀ A : Finset (Fin n), (pairs A).card = A.card * (A.card - 1) := by
    intro A
    simp only [pairs, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hpw : (H : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
    intro A hA B hB hAB
    change Disjoint A.offDiag B.offDiag
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_offDiag] at hxA hxB
    have hsub : ({x.1, x.2} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxA.1, hxB.1⟩
      · exact Finset.mem_inter.mpr ⟨hxA.2.1, hxB.2.1⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hp : ({x.1, x.2} : Finset (Fin n)).card = 2 := Finset.card_pair hxA.2.2
      exact hp ▸ Finset.card_le_card hsub
    have := hlin A hA B hB hAB
    omega
  have hsub : H.biUnion pairs ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro x hx
    obtain ⟨A, _, hxA⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_offDiag] at hxA ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, hxA.2.2⟩
  calc ∑ A ∈ H, A.card * (A.card - 1)
      = ∑ A ∈ H, (pairs A).card := Finset.sum_congr rfl fun A _ => (hcard A).symm
    _ = (H.biUnion pairs).card := (Finset.card_biUnion hpw).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).offDiag).card := Finset.card_le_card hsub
    _ = n * (n - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]

include disjGraph in
/-- `H.card + (disjGraph H).oddComponents.ncard` is always even! -/
lemma card_add_oddComponents_even {n : ℕ} (H : Finset (Finset (Fin n))) :
    Even (H.card + (disjGraph H).oddComponents.ncard) := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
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
  refine ⟨∑ C : Comp, (Fintype.card C.supp + 1) / 2, ?_⟩
  rw [hcard_split, hodd_split, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hodd : Odd (Fintype.card C.supp)
  · simp only [hodd, ↓reduceIte]
    rcases hodd with ⟨t, ht⟩
    omega
  · simp only [hodd, ↓reduceIte, add_zero]
    rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩
    omega
private lemma thm_u_arith_contra (n r R : ℕ) (hr : 3 ≤ r) (hrn : r ≤ n) (hRn : R < n)
    (hp : 2 * r * (r - 1) ≤ n - R) (hR : R ≤ r * r)
    (hhit : (2 * n - R) * (r - 1) ≤ r * (n - r)) : False := by
  have h1 : 1 ≤ r := by omega
  have h2 : R ≤ 2 * n := by omega
  zify [h1, hrn, h2, le_of_lt hRn] at hr hp hR hhit
  have hn_le : ((r : ℤ) - 2) * (n : ℤ) ≤ ((r : ℤ) - 2) * ((r : ℤ) * (r : ℤ)) := by nlinarith
  have hr2_pos : (0 : ℤ) < (r : ℤ) - 2 := by linarith
  have hn_le_r2 : (n : ℤ) ≤ (r : ℤ) * (r : ℤ) := le_of_mul_le_mul_left hn_le hr2_pos
  nlinarith

include disjGraph hDG in
/-- **THEOREM U (Complete Closure of `r`-Uniform `|K| ≤ 2n` for ALL `r ≥ 3`, ALL `n`)**:
Every `r`-uniform linear hypergraph `K` on `Fin n` with `3 ≤ r` and `K.card ≤ 2 * n` is
properly `n`-colorable by disjoint pairs alone! -/
theorem theorem_u_uniform_pair_color_aux {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hsize : ∀ A ∈ K, r ≤ A.card := fun A hA => (hunif A hA).ge
  have hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
    intro H hHK
    by_contra hgt
    have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
    have hH_unif : ∀ A ∈ H, A.card = r := fun A hA => hunif A (hHK hA)
    have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
    obtain ⟨Cstar, hadd, hRlt, hp_ge, hk_ge, _, _, ⟨A1, B1, hadj1⟩, _, _⟩ :=
      violator_lower_bounds disjGraph hDG H (by omega) hH_size hH_lin hviol
    let V := {A : Finset (Fin n) // A ∈ H}
    let Comp := (disjGraph H).ConnectedComponent
    let k : ℕ := Fintype.card Cstar.supp
    let R : ℕ := H.card - k
    change k + R = H.card at hadd
    change R < n at hRlt
    change 2 * r * (r - 1) ≤ n - R at hp_ge
    change 2 * (n - R) + 1 ≤ k at hk_ge
    -- Step 1: R ≤ r^2 from edge A1 ~ B1 in Cstar
    have hR_le_r2 : R ≤ r * r := by
      have h := adj_card_mul_ge_outside disjGraph hDG H hH_lin Cstar hadj1
      rw [hH_unif A1.1.1 A1.1.2, hH_unif B1.1.1 B1.1.2] at h
      exact h
    -- Step 2: 2*n + 1 ≤ k + R + odd_other (from parity of H.card + oddComponents.ncard)
    let oddOther : Set Comp := (disjGraph H).oddComponents \ {Cstar}
    have heven := card_add_oddComponents_even disjGraph H
    have hviol2 : 2 * n + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
      rcases heven with ⟨t, ht⟩; omega
    have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + oddOther.ncard := by
      have hsub : (disjGraph H).oddComponents ⊆ insert Cstar oddOther := by
        intro C hC
        by_cases hEq : C = Cstar
        · exact Or.inl hEq
        · exact Or.inr ⟨hC, hEq⟩
      calc (disjGraph H).oddComponents.ncard
          ≤ (insert Cstar oddOther).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ oddOther.ncard + 1 := Set.ncard_insert_le _ _
        _ = 1 + oddOther.ncard := by omega
    have hTB_odd : 2 * n + 1 ≤ k + R + oddOther.ncard := by omega
    -- Step 3: R ≥ 1 (since H.card ≤ K.card ≤ 2*n and 2*(n - R) + 1 ≤ k)
    have hH_le_2n : H.card ≤ 2 * n := (Finset.card_le_card hHK).trans hcard
    have hR_pos : 1 ≤ R := by omega
    let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
    have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
    have hCfin_card : Cfin.card = k := by
      refine Finset.card_bij (fun A hA =>
        (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
        (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
    have hRset_ne : (H \ Cfin).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]
      omega
    obtain ⟨A0, hA0_sdiff⟩ := hRset_ne
    have hA0H : A0 ∈ H := (Finset.mem_sdiff.mp hA0_sdiff).1
    have hA0_notCfin : A0 ∉ Cfin := (Finset.mem_sdiff.mp hA0_sdiff).2
    let vA0 : V := ⟨A0, hA0H⟩
    let C0 : Comp := (disjGraph H).connectedComponentMk vA0
    have hC0_ne : C0 ≠ Cstar := fun hEq =>
      hA0_notCfin (Finset.mem_filter.mpr ⟨hA0H, ⟨hA0H, (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar vA0).mpr hEq⟩⟩)
    -- Collect one representative from every odd component outside {Cstar, C0}
    let OtherOddFin : Finset Comp := Finset.univ.filter (fun C : Comp => C ∈ oddOther ∧ C ≠ C0)
    have hOtherOdd_card : oddOther.ncard - 1 ≤ OtherOddFin.card := by
      have hset : (OtherOddFin : Set Comp) = oddOther \ {C0} := by
        ext C
        simp only [OtherOddFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_sdiff, Set.mem_singleton_iff]
      have hsub : oddOther ⊆ insert C0 (oddOther \ {C0}) := by
        intro C hC
        by_cases hEq : C = C0
        · exact Or.inl hEq
        · exact Or.inr ⟨hC, hEq⟩
      have h1 : oddOther.ncard ≤ (oddOther \ {C0}).ncard + 1 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
      rw [← hset, Set.ncard_coe_finset] at h1
      omega
    let rep : Comp → Finset (Fin n) := fun C => (C.nonempty_supp.choose : V).1
    let RepSet : Finset (Finset (Fin n)) := OtherOddFin.image rep
    have hrep_inj : Set.InjOn rep (OtherOddFin : Set Comp) := by
      intro C₁ _ C₂ _ hEq
      have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ C₁.nonempty_supp.choose).mp
        C₁.nonempty_supp.choose_spec
      have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ C₂.nonempty_supp.choose).mp
        C₂.nonempty_supp.choose_spec
      have hv : C₁.nonempty_supp.choose = C₂.nonempty_supp.choose := Subtype.ext hEq
      rw [← hm1, ← hm2, hv]
    have hRep_card : RepSet.card = OtherOddFin.card := Finset.card_image_of_injOn hrep_inj
    have hDisj_CR : Disjoint Cfin RepSet := by
      rw [Finset.disjoint_left]
      intro B hBC hBR
      obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
      have hCne : C ≠ Cstar := (Finset.mem_filter.mp hCmem).2.1.2
      have hBH : B ∈ H := hCfin_sub hBC
      have hB_in_Cstar : (⟨B, hBH⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hBC).2.choose_spec
      have hrep_eq : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp hB_in_Cstar
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp
        C.nonempty_supp.choose_spec
      rw [hrep_eq] at h2
      exact hCne (h2.symm.trans h1)
    let HitSet : Finset (Finset (Fin n)) := Cfin ∪ RepSet
    have hHit_sub : HitSet ⊆ H.erase A0 := by
      intro B hB
      rcases Finset.mem_union.mp hB with hBC | hBR
      · exact Finset.mem_erase.mpr ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
      · obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
        have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
        have hmemH : (C.nonempty_supp.choose : V).1 ∈ H := C.nonempty_supp.choose.2
        refine Finset.mem_erase.mpr ⟨fun hEq => ?_, hmemH⟩
        have hv : C.nonempty_supp.choose = vA0 := Subtype.ext hEq
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp
          C.nonempty_supp.choose_spec
        rw [hv] at h2
        exact hCne0 h2.symm
    have hHit_meet : ∀ B ∈ HitSet, (A0 ∩ B).Nonempty := by
      intro B hB
      have hBH : B ∈ H := Finset.mem_of_mem_erase (hHit_sub hB)
      have hBne : B ≠ A0 := (Finset.mem_erase.mp (hHit_sub hB)).1
      have hdiff : C0 ≠ (disjGraph H).connectedComponentMk (⟨B, hBH⟩ : V) := by
        rcases Finset.mem_union.mp hB with hBC | hBR
        · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp
            (Finset.mem_filter.mp hBC).2.choose_spec
          rw [h1]; exact hC0_ne
        · obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
          have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
          have hv : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp
            C.nonempty_supp.choose_spec
          rw [hv] at h2
          rw [h2]; exact hCne0.symm
      have hnadj : ¬ (disjGraph H).Adj vA0 ⟨B, hBH⟩ := fun hadj =>
        hdiff (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
      by_contra hnot
      have hdisj : Disjoint A0 B :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      exact hnadj ((hDG H _ _).mpr ⟨fun h => hBne (congrArg Subtype.val h).symm, hdisj⟩)
    -- Step 4: Hit bound on A0 (card r)
    have hhit := hit_card_le_sum_deg_outside H HitSet A0 hHit_sub hHit_meet
    have hHit_card : k + (oddOther.ncard - 1) ≤ HitSet.card := by
      rw [Finset.card_union_of_disjoint hDisj_CR, hCfin_card, hRep_card]
      omega
    have hHit_mul : HitSet.card * (r - 1) ≤ r * (n - r) := by
      calc HitSet.card * (r - 1)
          ≤ (∑ v ∈ A0, ((H.erase A0).filter (fun B => v ∈ B)).card) * (r - 1) :=
            Nat.mul_le_mul_right _ hhit
        _ = ∑ v ∈ A0, ((H.erase A0).filter (fun B => v ∈ B)).card * (r - 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ _v ∈ A0, (n - A0.card) := Finset.sum_le_sum fun v hv =>
            vertex_deg_outside_block_le H hH_size hH_lin hA0H hv
        _ = A0.card * (n - A0.card) := by simp
        _ = r * (n - r) := by rw [hH_unif A0 hA0H]
    have h2nR_le : 2 * n - R ≤ HitSet.card := by omega
    have hhit_final : (2 * n - R) * (r - 1) ≤ r * (n - r) :=
      (Nat.mul_le_mul_right _ h2nR_le).trans hHit_mul
    have hrn : r ≤ n := by
      have : A0.card ≤ Fintype.card (Fin n) := Finset.card_le_univ A0
      simpa [hH_unif A0 hA0H] using this
    exact thm_u_arith_contra n r R hr hrn hRlt hp_ge hR_le_r2 hhit_final
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator disjGraph hDG K hcard hno_viol
  exact coloring_of_disjoint_matching K hcard L R hL hR hLi hRi hLR hd

/- ## Section 8: Cauchy-Schwarz Incidence Miracle and Theorem N-CS (ALL `r ≥ 2`, Non-Uniform) -/

include disjGraph hDG in
/-- Exact Cauchy-Schwarz incidence upper bound on ordered disjoint edges inside `Cstar`:
`R^2 * E_ord ≤ R^2 * u + v * k^2` with `u^2 ≤ k * n^2` and `v^2 ≤ R * n^2`. -/
lemma cs_incidence_edge_ub {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (Cstar : (disjGraph H).ConnectedComponent) :
    let k : ℕ := Fintype.card Cstar.supp
    let R : ℕ := H.card - k
    let E_ord : ℝ := ∑ A : Cstar.supp, ∑ B : Cstar.supp,
      if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      u ^ 2 ≤ (k : ℝ) * (n : ℝ) ^ 2 ∧
      v ^ 2 ≤ (R : ℝ) * (n : ℝ) ^ 2 ∧
      (R : ℝ) ^ 2 * E_ord ≤ (R : ℝ) ^ 2 * u + v * (k : ℝ) ^ 2 := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let k : ℕ := Fintype.card Cstar.supp
  let R : ℕ := H.card - k
  let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
  let Rset : Finset (Finset (Fin n)) := H \ Cfin
  have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
  have hRset_sub : Rset ⊆ H := Finset.sdiff_subset
  have hCfin_card : Cfin.card = k := by
    refine Finset.card_bij (fun A hA =>
      (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
      (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
  have hRset_card : Rset.card = R := by
    rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]
  let dC : Fin n → ℝ := fun x => ((Cfin.filter (fun A => x ∈ A)).card : ℝ)
  let dR : Fin n → ℝ := fun x => ((Rset.filter (fun E => x ∈ E)).card : ℝ)
  -- Helper: double counting sum_{x} d_F(x) * d_G(x) = sum_{A in F} sum_{B in G} |A cap B|
  have hdouble : ∀ F G : Finset (Finset (Fin n)),
      ∑ x : Fin n, ((F.filter (fun A => x ∈ A)).card : ℝ) * ((G.filter (fun B => x ∈ B)).card : ℝ) =
        ∑ A ∈ F, ∑ B ∈ G, ((A ∩ B).card : ℝ) := by
    intro F G
    have h1 : ∀ x : Fin n,
        ((F.filter (fun A => x ∈ A)).card : ℝ) * ((G.filter (fun B => x ∈ B)).card : ℝ) =
          ∑ A ∈ F, ∑ B ∈ G, (if x ∈ A ∩ B then (1 : ℝ) else 0) := by
      intro x
      have hF : ((F.filter (fun A => x ∈ A)).card : ℝ) = ∑ A ∈ F, if x ∈ A then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      have hG : ((G.filter (fun B => x ∈ B)).card : ℝ) = ∑ B ∈ G, if x ∈ B then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [hF, hG, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_boole]
    congr 2; ext x; simp
  -- 1. Cross sum: sum_x dR(x) * dC(x) = R * k
  have hcross : ∑ x : Fin n, dR x * dC x = (R : ℝ) * (k : ℝ) := by
    rw [hdouble Rset Cfin]
    have hterm : ∀ E ∈ Rset, ∀ A ∈ Cfin, ((E ∩ A).card : ℝ) = 1 := by
      intro E hE A hA
      have hEH : E ∈ H := hRset_sub hE
      have hAH : A ∈ H := hCfin_sub hA
      have hEnot : E ∉ Cfin := (Finset.mem_sdiff.mp hE).2
      have hAC : (⟨A, hAH⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hA).2.choose_spec
      have hEnot' : (⟨E, hEH⟩ : V) ∉ Cstar.supp := fun h =>
        hEnot (Finset.mem_filter.mpr ⟨hEH, ⟨hEH, h⟩⟩)
      have hneV : (⟨E, hEH⟩ : V) ≠ ⟨A, hAH⟩ := fun h => hEnot' (h ▸ hAC)
      have hne : E ≠ A := fun h => hneV (Subtype.ext h)
      have hnadj : ¬ (disjGraph H).Adj ⟨E, hEH⟩ ⟨A, hAH⟩ := by
        intro hadj
        have hr1 := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        have hr2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨A, hAH⟩).mp hAC
        exact hEnot' ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨E, hEH⟩).mpr (hr1.trans hr2))
      have hnonemp : (E ∩ A).Nonempty := by
        by_contra hnot
        have hdisj : Disjoint E A :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
        exact hnadj ((hDG H _ _).mpr ⟨hneV, hdisj⟩)
      have hge1 : 1 ≤ (E ∩ A).card := Finset.card_pos.mpr hnonemp
      have hle1 : (E ∩ A).card ≤ 1 := hlin E hEH A hAH hne
      have heq1 : (E ∩ A).card = 1 := by omega
      exact_mod_cast heq1
    calc ∑ E ∈ Rset, ∑ A ∈ Cfin, ((E ∩ A).card : ℝ)
        = ∑ E ∈ Rset, ∑ _A ∈ Cfin, (1 : ℝ) :=
          Finset.sum_congr rfl fun E hE => Finset.sum_congr rfl fun A hA => hterm E hE A hA
      _ = (R : ℝ) * (k : ℝ) := by simp [hRset_card, hCfin_card]
  -- Define u = sum_{A in Cfin} (|A| - 1), v = sum_{E in Rset} (|E| - 1)
  let u : ℝ := ∑ A ∈ Cfin, ((A.card : ℝ) - 1)
  let v : ℝ := ∑ E ∈ Rset, ((E.card : ℝ) - 1)
  -- Check nonnegativity of u and v: Wait! Could A ∈ Cfin have A.card = 0?
  -- Wait: if H has an empty block, |A| - 1 = -1! Let's check! If Cfin has an empty block, wait:
  -- We can define u := ∑ A ∈ Cfin, ((A.card - 1 : ℕ) : ℝ) — wait: for |A| = 0, (0 - 1 : ℕ) = 0 ≥ (0 : ℝ) - 1!
  -- Even better: notice we only need `S_C - k ≤ u` and `S_R - R ≤ v`!
  -- Since `(A.card : ℝ) - 1 ≤ ((A.card - 1 : ℕ) : ℝ)` ALWAYS (even if A.card = 0!),
  -- defining u := ∑ A ∈ Cfin, ((A.card - 1 : ℕ) : ℝ) makes 0 ≤ u AND u^2 ≤ k * n^2 UNCONDITIONAL (no size hyp needed)!
  let u' : ℝ := ∑ A ∈ Cfin, ((A.card - 1 : ℕ) : ℝ)
  let v' : ℝ := ∑ E ∈ Rset, ((E.card - 1 : ℕ) : ℝ)
  have hu'_nn : 0 ≤ u' := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hv'_nn : 0 ≤ v' := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hu_le_u' : u ≤ u' := by
    refine Finset.sum_le_sum fun A _ => ?_
    by_cases h0 : A.card = 0
    · simp [h0]
    · rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
  have hv_le_v' : v ≤ v' := by
    refine Finset.sum_le_sum fun E _ => ?_
    by_cases h0 : E.card = 0
    · simp [h0]
    · rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
  -- 2. Second moment of dR: sum_x dR(x)^2 ≤ R^2 + v'
  have hdR_sq : ∑ x : Fin n, (dR x) ^ 2 ≤ (R : ℝ) ^ 2 + v' := by
    have hsq : ∑ x : Fin n, (dR x) ^ 2 = ∑ E₁ ∈ Rset, ∑ E₂ ∈ Rset, ((E₁ ∩ E₂).card : ℝ) := by
      have h1 : ∀ x : Fin n, (dR x) ^ 2 = dR x * dR x := fun x => sq _
      simp_rw [h1]; exact hdouble Rset Rset
    rw [hsq]
    have hle : ∑ E₁ ∈ Rset, ∑ E₂ ∈ Rset, ((E₁ ∩ E₂).card : ℝ) ≤
        ∑ E₁ ∈ Rset, (((E₁.card : ℝ) - 1) + (R : ℝ)) := by
      refine Finset.sum_le_sum fun E₁ hE₁ => ?_
      have hterm : ∀ E₂ ∈ Rset, ((E₁ ∩ E₂).card : ℝ) ≤
          (if E₂ = E₁ then (E₁.card : ℝ) - 1 else 0) + 1 := by
        intro E₂ hE₂
        by_cases hEq : E₂ = E₁
        · subst hEq; simp
        · simp only [hEq, ↓reduceIte, zero_add]
          exact_mod_cast hlin E₁ (hRset_sub hE₁) E₂ (hRset_sub hE₂) (Ne.symm hEq)
      calc ∑ E₂ ∈ Rset, ((E₁ ∩ E₂).card : ℝ)
          ≤ ∑ E₂ ∈ Rset, ((if E₂ = E₁ then (E₁.card : ℝ) - 1 else 0) + 1) :=
            Finset.sum_le_sum hterm
        _ = ((E₁.card : ℝ) - 1) + (R : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Rset E₁]
            simp [hE₁, hRset_card]
    have hsum : ∑ E₁ ∈ Rset, (((E₁.card : ℝ) - 1) + (R : ℝ)) = v + (R : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib]; simp [v, hRset_card, sq]
    linarith
  -- 3. Second moment of dC: sum_x dC(x)^2 = k^2 + u - E_ord
  let E_ord : ℝ := ∑ A : Cstar.supp, ∑ B : Cstar.supp,
    if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0
  have hdC_sq : ∑ x : Fin n, (dC x) ^ 2 = (k : ℝ) ^ 2 + u - E_ord := by
    have hsq : ∑ x : Fin n, (dC x) ^ 2 = ∑ A ∈ Cfin, ∑ B ∈ Cfin, ((A ∩ B).card : ℝ) := by
      have h1 : ∀ x : Fin n, (dC x) ^ 2 = dC x * dC x := fun x => sq _
      simp_rw [h1]; exact hdouble Cfin Cfin
    rw [hsq]
    have hE_eq : E_ord = ∑ A ∈ Cfin, ∑ B ∈ Cfin,
        if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0 := by
      dsimp only [E_ord]
      refine Finset.sum_bij (fun (e : Cstar.supp) _ => e.1.1)
        (fun e _ => Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
        (fun A hA => ⟨⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩,
          Finset.mem_univ _, rfl⟩)
        (fun e₁ _ => ?_)
      refine Finset.sum_bij (fun (e : Cstar.supp) _ => e.1.1)
        (fun e _ => Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
        (fun B hB => ⟨⟨⟨B, (Finset.mem_filter.mp hB).1⟩, (Finset.mem_filter.mp hB).2.choose_spec⟩,
          Finset.mem_univ _, rfl⟩)
        (fun e₂ _ => ?_)
      have hiff : (disjGraph H).Adj e₁.1 e₂.1 ↔ e₁.1.1 ≠ e₂.1.1 ∧ Disjoint e₁.1.1 e₂.1.1 := by
        rw [hDG H e₁.1 e₂.1]
        exact ⟨fun h => ⟨fun hEq => h.1 (Subtype.ext hEq), h.2⟩,
          fun h => ⟨fun hEq => h.1 (congrArg Subtype.val hEq), h.2⟩⟩
      simp [hiff]
    rw [hE_eq]
    have hterm : ∀ A ∈ Cfin, ∀ B ∈ Cfin,
        ((A ∩ B).card : ℝ) = (if B = A then (A.card : ℝ) - 1 else 0) + 1 -
          (if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0) := by
      intro A hA B hB
      by_cases hBA : B = A
      · subst hBA; simp
      · have hAB : A ≠ B := Ne.symm hBA
        simp only [hBA, hAB, ↓reduceIte, zero_add, ne_eq, not_false_eq_true, true_and]
        by_cases hdisj : Disjoint A B
        · have hemp : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
          simp [hdisj, hemp]
        · have hne : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
          have hge1 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr hne
          have hle1 : (A ∩ B).card ≤ 1 := hlin A (hCfin_sub hA) B (hCfin_sub hB) hAB
          have heq1 : (A ∩ B).card = 1 := by omega
          simp [hdisj, heq1]
    have h1 : ∑ A ∈ Cfin, ∑ B ∈ Cfin, ((A ∩ B).card : ℝ) =
        ∑ A ∈ Cfin, (((A.card : ℝ) - 1) + (k : ℝ) -
          ∑ B ∈ Cfin, if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      calc ∑ B ∈ Cfin, ((A ∩ B).card : ℝ)
          = ∑ B ∈ Cfin, (((if B = A then (A.card : ℝ) - 1 else 0) + 1) -
              (if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun B hB => hterm A hA B hB
        _ = (∑ B ∈ Cfin, ((if B = A then (A.card : ℝ) - 1 else 0) + 1)) -
              ∑ B ∈ Cfin, (if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0) :=
            Finset.sum_sub_distrib _ _
        _ = ((A.card : ℝ) - 1) + (k : ℝ) -
              ∑ B ∈ Cfin, (if A ≠ B ∧ Disjoint A B then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Cfin A]
            simp [hA, hCfin_card]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [u, hCfin_card, sq]; ring
  -- 4. Cauchy-Schwarz on Fin n
  have hcs : ((R : ℝ) * (k : ℝ)) ^ 2 ≤
      ((R : ℝ) ^ 2 + v') * ((k : ℝ) ^ 2 + u' - E_ord) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) dR dC
    rw [hcross] at h1
    have hdC_nn : 0 ≤ ∑ x : Fin n, (dC x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR_nn : 0 ≤ (R : ℝ) ^ 2 + v' := by positivity
    have hdC_le : ∑ x : Fin n, (dC x) ^ 2 ≤ (k : ℝ) ^ 2 + u' - E_ord := by linarith [hdC_sq, hu_le_u']
    calc ((R : ℝ) * (k : ℝ)) ^ 2
        ≤ (∑ x : Fin n, (dR x) ^ 2) * (∑ x : Fin n, (dC x) ^ 2) := h1
      _ ≤ ((R : ℝ) ^ 2 + v') * (∑ x : Fin n, (dC x) ^ 2) :=
          mul_le_mul_of_nonneg_right hdR_sq hdC_nn
      _ ≤ ((R : ℝ) ^ 2 + v') * ((k : ℝ) ^ 2 + u' - E_ord) :=
          mul_le_mul_of_nonneg_left hdC_le hR_nn
  have hEdge_ub : (R : ℝ) ^ 2 * E_ord ≤ (R : ℝ) ^ 2 * u' + v' * (k : ℝ) ^ 2 := by
    have hexp : ((R : ℝ) ^ 2 + v') * (E_ord - u') ≤ v' * (k : ℝ) ^ 2 := by nlinarith
    by_cases hEu : E_ord ≤ u'
    · have : (R : ℝ) ^ 2 * E_ord ≤ (R : ℝ) ^ 2 * u' :=
        mul_le_mul_of_nonneg_left hEu (sq_nonneg _)
      have : 0 ≤ v' * (k : ℝ) ^ 2 := by positivity
      linarith
    · push Not at hEu
      have h1 : (R : ℝ) ^ 2 * (E_ord - u') ≤ ((R : ℝ) ^ 2 + v') * (E_ord - u') :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (sub_pos.mpr hEu))
      linarith
  -- 5. Cauchy-Schwarz on block sizes via pair_count_le: u'^2 ≤ k * n^2 and v'^2 ≤ R * n^2
  have hsq_bound : ∀ F : Finset (Finset (Fin n)), F ⊆ H →
      (∑ A ∈ F, ((A.card - 1 : ℕ) : ℝ)) ^ 2 ≤ (F.card : ℝ) * (n : ℝ) ^ 2 := by
    intro F hFH
    have hcsF := sq_sum_le_card_mul_sum_sq (s := F) (f := fun A => ((A.card - 1 : ℕ) : ℝ))
    have hpc : ∑ A ∈ F, ((A.card - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hnat : ∑ A ∈ F, (A.card - 1) ^ 2 ≤ n * n := by
        calc ∑ A ∈ F, (A.card - 1) ^ 2
            ≤ ∑ A ∈ F, A.card * (A.card - 1) := by
              refine Finset.sum_le_sum fun A _ => ?_
              rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le A.card 1)
          _ ≤ ∑ A ∈ H, A.card * (A.card - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hFH (fun _ _ _ => Nat.zero_le _)
          _ ≤ n * (n - 1) := pair_count_le H hlin
          _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hcast : ((∑ A ∈ F, (A.card - 1) ^ 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [sq] using hcast
    exact hcsF.trans (mul_le_mul_of_nonneg_left hpc (Nat.cast_nonneg _))
  have hu'_sq : u' ^ 2 ≤ (k : ℝ) * (n : ℝ) ^ 2 := by
    simpa [u', hCfin_card] using hsq_bound Cfin hCfin_sub
  have hv'_sq : v' ^ 2 ≤ (R : ℝ) * (n : ℝ) ^ 2 := by
    simpa [v', hRset_card] using hsq_bound Rset hRset_sub
  exact ⟨u', v', hu'_nn, hv'_nn, hu'_sq, hv'_sq, hEdge_ub⟩
private lemma two_mul_R_le_n (n r R : ℕ) (hr : 2 ≤ r) (_hR : 1 ≤ R) (hRn : R < n)
    (h : 4 * (r - 1) * R ≤ r * (2 * (n - R) + 1)) : 2 * R ≤ n := by
  by_cases hr2 : r = 2
  · subst hr2; omega
  · by_cases hr3 : r = 3
    · subst hr3; omega
    · have hr4 : 4 ≤ r := by omega
      have h1 : 1 ≤ r := by omega
      zify [h1, le_of_lt hRn] at hr4 _hR h ⊢
      nlinarith
private lemma ncs_nine_mul_r_le_R (n r R : ℕ) (hr : 2 ≤ r) (hR : 1 ≤ R)
    (h2Rn : 2 * R ≤ n) (hp : 2 * r * (r - 1) ≤ n - R)
    (hpoly : 6 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * R ^ 5) : 9 * r ≤ R := by
  have hR_ge97 : 97 ≤ R := by
    have h16 : 16 * R ^ 4 ≤ n ^ 4 := by
      have : (2 * R) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left h2Rn 4
      linarith
    have h96 : 96 * r ^ 2 * R ^ 4 ≤ (r - 1) ^ 2 * R ^ 5 := by
      calc 96 * r ^ 2 * R ^ 4 = 6 * r ^ 2 * (16 * R ^ 4) := by ring
        _ ≤ 6 * r ^ 2 * n ^ 4 := Nat.mul_le_mul_left _ h16
        _ ≤ (r - 1) ^ 2 * R ^ 5 := hpoly
    have hlt_sq : (r - 1) ^ 2 < r ^ 2 := Nat.pow_lt_pow_left (by omega) (by omega)
    have hR4_pos : 0 < R ^ 4 := Nat.pow_pos hR
    have h96_lt : 96 * r ^ 2 * R ^ 4 < r ^ 2 * R ^ 5 := by
      calc 96 * r ^ 2 * R ^ 4 ≤ (r - 1) ^ 2 * R ^ 5 := h96
        _ < r ^ 2 * R ^ 5 := Nat.mul_lt_mul_of_pos_right hlt_sq (Nat.pow_pos hR)
    have hstep : 96 * (r ^ 2 * R ^ 4) < R * (r ^ 2 * R ^ 4) := by
      have hl : 96 * r ^ 2 * R ^ 4 = 96 * (r ^ 2 * R ^ 4) := by ring
      have hr' : r ^ 2 * R ^ 5 = R * (r ^ 2 * R ^ 4) := by ring
      linarith
    have hpos : 0 < r ^ 2 * R ^ 4 := Nat.mul_pos (Nat.pow_pos (by omega)) hR4_pos
    have h96lt : 96 < R := Nat.lt_of_mul_lt_mul_right hstep
    omega
  by_cases hr10 : r ≤ 10
  · omega
  · have hr11 : 11 ≤ r := by omega
    by_contra hlt; push Not at hlt
    have hn_ge : 2 * r * (r - 1) ≤ n := by omega
    have hlhs : 96 * r ^ 6 * (r - 1) ^ 4 ≤ 6 * r ^ 2 * n ^ 4 := by
      have hpow : (2 * r * (r - 1)) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn_ge 4
      calc 96 * r ^ 6 * (r - 1) ^ 4 = 6 * r ^ 2 * (2 * r * (r - 1)) ^ 4 := by ring
        _ ≤ 6 * r ^ 2 * n ^ 4 := Nat.mul_le_mul_left _ hpow
    have hrhs : (r - 1) ^ 2 * R ^ 5 < 59049 * r ^ 7 := by
      have hRpow : R ^ 5 < (9 * r) ^ 5 := Nat.pow_lt_pow_left hlt (by omega)
      have hsq : (r - 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc (r - 1) ^ 2 * R ^ 5 ≤ r ^ 2 * R ^ 5 := Nat.mul_le_mul_right _ hsq
        _ < r ^ 2 * (9 * r) ^ 5 := Nat.mul_lt_mul_of_pos_left hRpow (Nat.pow_pos (by omega))
        _ = 59049 * r ^ 7 := by ring
    have hbig : 59049 * r ≤ 96 * (r - 1) ^ 4 := by
      have h10 : 10 ≤ r - 1 := by omega
      have hcube : 1000 ≤ (r - 1) ^ 3 := by
        have : 10 ^ 3 ≤ (r - 1) ^ 3 := Nat.pow_le_pow_left h10 3
        linarith
      have hpow4 : 1000 * (r - 1) ≤ (r - 1) ^ 4 := by
        calc 1000 * (r - 1) ≤ (r - 1) ^ 3 * (r - 1) := Nat.mul_le_mul_right _ hcube
          _ = (r - 1) ^ 4 := by ring
      omega
    have hmul : 59049 * r ^ 7 ≤ 96 * r ^ 6 * (r - 1) ^ 4 := by
      calc 59049 * r ^ 7 = (59049 * r) * r ^ 6 := by ring
        _ ≤ (96 * (r - 1) ^ 4) * r ^ 6 := Nat.mul_le_mul_right _ hbig
        _ = 96 * r ^ 6 * (r - 1) ^ 4 := by ring
    omega
private lemma ncs_real_contra (n r R k u v E_ord : ℝ)
    (hr : 2 ≤ r) (hR : 1 ≤ R) (h9r : 9 * r ≤ R) (hRk : R ≤ k) (hk_hi : k ≤ 2 * n - R)
    (hn : 1 ≤ n) (_hu_nn : 0 ≤ u) (_hv_nn : 0 ≤ v)
    (hu_sq : u ^ 2 ≤ k * n ^ 2) (hv_sq : v ^ 2 ≤ R * n ^ 2)
    (hside1 : (((r - 1) / r) * R - (r - 1)) * k < E_ord)
    (hside2 : R ^ 2 * E_ord ≤ R ^ 2 * u + v * k ^ 2)
    (hpoly : 6 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * R ^ 5) : False := by
  have hr_pos : 0 < r := by linarith
  have hk_pos : 0 < k := by linarith
  have hR_pos : 0 < R := by linarith
  have hrho_lo : 8 * (r - 1) * R / (9 * r) ≤ ((r - 1) / r) * R - (r - 1) := by
    have h1 : (r - 1) * (9 * r) ≤ (r - 1) * R := mul_le_mul_of_nonneg_left h9r (by linarith)
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 9 * r)]
    have hsimp : (((r - 1) / r) * R - (r - 1)) * (9 * r) = 9 * (r - 1) * R - 9 * r * (r - 1) := by
      field_simp [ne_of_gt hr_pos]
    rw [hsimp]; linarith
  have hE_lo : (8 * (r - 1) * R / (9 * r)) * k < E_ord :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrho_lo (le_of_lt hk_pos)) hside1
  have hchain : (8 * (r - 1) * R / (9 * r)) * R ^ 2 * k < R ^ 2 * u + v * k ^ 2 := by
    have h1 : R ^ 2 * ((8 * (r - 1) * R / (9 * r)) * k) < R ^ 2 * E_ord :=
      mul_lt_mul_of_pos_left hE_lo (sq_pos_of_pos hR_pos)
    linarith
  have hdiv_k : 8 * (r - 1) * R ^ 3 / (9 * r) < u / k * R ^ 2 + k * v := by
    have h1 : (8 * (r - 1) * R ^ 3 / (9 * r)) * k < (u / k * R ^ 2 + k * v) * k := by
      have hl : (8 * (r - 1) * R ^ 3 / (9 * r)) * k = (8 * (r - 1) * R / (9 * r)) * R ^ 2 * k := by ring
      have hr' : (u / k * R ^ 2 + k * v) * k = R ^ 2 * u + v * k ^ 2 := by
        field_simp [ne_of_gt hk_pos]
      linarith
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hk_pos)
  have hterm1 : u / k * R ^ 2 ≤ R * n * Real.sqrt R := by
    have hsq_le : (u / k * R ^ 2) ^ 2 ≤ (R * n * Real.sqrt R) ^ 2 := by
      have hrhs : (R * n * Real.sqrt R) ^ 2 = R ^ 3 * n ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hR_pos)]; ring
      rw [hrhs]
      have h1 : (u / k * R ^ 2) ^ 2 = u ^ 2 * R ^ 4 / k ^ 2 := by ring
      rw [h1, div_le_iff₀ (sq_pos_of_pos hk_pos)]
      have h2 : u ^ 2 * R ^ 4 ≤ (k * n ^ 2) * R ^ 4 :=
        mul_le_mul_of_nonneg_right hu_sq (by positivity)
      have h3 : (k * n ^ 2) * R ^ 4 ≤ R ^ 3 * n ^ 2 * k ^ 2 := by
        have : R * (k * R ^ 3 * n ^ 2) ≤ k * (k * R ^ 3 * n ^ 2) :=
          mul_le_mul_of_nonneg_right hRk (by positivity)
        linarith
      exact h2.trans h3
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hterm2 : k * v ≤ (2 * n - R) * n * Real.sqrt R := by
    have h2nR_nn : 0 ≤ 2 * n - R := by linarith
    have hsq_le : (k * v) ^ 2 ≤ ((2 * n - R) * n * Real.sqrt R) ^ 2 := by
      have hrhs : ((2 * n - R) * n * Real.sqrt R) ^ 2 = (2 * n - R) ^ 2 * (R * n ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hR_pos)]; ring
      rw [hrhs, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (le_of_lt hk_pos) hk_hi 2) hv_sq (sq_nonneg _) (by positivity)
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hlt_sqrt : 8 * (r - 1) * R ^ 3 / (9 * r) < 2 * n ^ 2 * Real.sqrt R := by linarith
  have hrm1_pos : 0 < r - 1 := by linarith
  have hlhs_pos : 0 < 8 * (r - 1) * R ^ 3 / (9 * r) := by positivity
  have hsq_lt : (8 * (r - 1) * R ^ 3 / (9 * r)) ^ 2 < (2 * n ^ 2 * Real.sqrt R) ^ 2 :=
    pow_lt_pow_left₀ hlt_sqrt (le_of_lt hlhs_pos) (by omega)
  have hrhs_sq : (2 * n ^ 2 * Real.sqrt R) ^ 2 = 4 * n ^ 4 * R := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hR_pos)]; ring
  rw [hrhs_sq] at hsq_lt
  have hclear : 64 * (r - 1) ^ 2 * R ^ 6 < 324 * r ^ 2 * n ^ 4 * R := by
    have h1 := mul_lt_mul_of_pos_left hsq_lt (by positivity : (0 : ℝ) < (9 * r) ^ 2)
    have hl : (9 * r) ^ 2 * (8 * (r - 1) * R ^ 3 / (9 * r)) ^ 2 = 64 * (r - 1) ^ 2 * R ^ 6 := by
      field_simp [ne_of_gt hr_pos]; ring
    have hr' : (9 * r) ^ 2 * (4 * n ^ 4 * R) = 324 * r ^ 2 * n ^ 4 * R := by ring
    linarith
  have hcancelR : 64 * (r - 1) ^ 2 * R ^ 5 < 324 * r ^ 2 * n ^ 4 := by
    have h1 : (64 * (r - 1) ^ 2 * R ^ 5) * R < (324 * r ^ 2 * n ^ 4) * R := by linarith
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hR_pos)
  nlinarith

include disjGraph hDG in
/-- **THEOREM N-CS (Pure-Polynomial `2n - O(n^{4/5})` Pair-Coloring for ALL `r ≥ 2`, Non-Uniform!)**:
Every linear hypergraph `K` on `Fin n` with `2 ≤ r`, `∀ A ∈ K, r ≤ A.card`, `K.card ≤ 2 * n`, and
`6 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * (2 * n - K.card) ^ 5` is properly `n`-colorable by pairs alone! -/
theorem theorem_ncs_pair_color_aux {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n)
    (hpoly : 6 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * (2 * n - K.card) ^ 5) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * n := by
    intro H hHK
    by_contra hgt
    have hviol : 2 * n + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
    have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
    have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
    obtain ⟨Cstar, hadd, hRlt, hp_ge, hk_ge, _, _, _, hR_bnd, hEord_gt⟩ :=
      violator_lower_bounds disjGraph hDG H hr hH_size hH_lin hviol
    let k : ℕ := Fintype.card Cstar.supp
    let R : ℕ := H.card - k
    let p : ℕ := n - R
    change k + R = H.card at hadd
    change R < n at hRlt
    change 2 * r * (r - 1) ≤ p at hp_ge
    change 2 * p + 1 ≤ k at hk_ge
    change 4 * (r - 1) * R ≤ r * (2 * p + 1) at hR_bnd
    have hH_le_K : H.card ≤ K.card := Finset.card_le_card hHK
    have hD_lt_R : 2 * n - K.card < R := by omega
    have hR_pos : 1 ≤ R := by omega
    have hpoly_R : 6 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * R ^ 5 :=
      hpoly.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hD_lt_R) 5))
    have h2Rn : 2 * R ≤ n := two_mul_R_le_n n r R hr hR_pos hRlt hR_bnd
    have h9r : 9 * r ≤ R := ncs_nine_mul_r_le_R n r R hr hR_pos h2Rn hp_ge hpoly_R
    obtain ⟨u, v, hu_nn, hv_nn, hu_sq, hv_sq, hEdge_ub⟩ := cs_incidence_edge_ub disjGraph hDG H hH_lin Cstar
    let E_ord : ℝ := ∑ A : Cstar.supp, ∑ B : Cstar.supp,
      if (disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0
    have hside1 : ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) < E_ord := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have : 1 ≤ p := by omega
        exact_mod_cast this
      have hk_sub_gt : (p : ℝ) < (k : ℝ) - (p : ℝ) := by
        have : 2 * p < k := by omega
        have hcast : 2 * (p : ℝ) < (k : ℝ) := by exact_mod_cast this
        linarith
      have hrho_pos' : 0 < (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1) := by
        have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have h9rR : 9 * (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast h9r
        have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
        have h1 : (r : ℝ) < (R : ℝ) := by linarith
        have h2 : (r : ℝ) * ((r : ℝ) - 1) < ((r : ℝ) - 1) * (R : ℝ) := by nlinarith
        have h3 := div_lt_div_of_pos_right h2 hr_pos
        have hl : (r : ℝ) * ((r : ℝ) - 1) / (r : ℝ) = (r : ℝ) - 1 := by field_simp [ne_of_gt hr_pos]
        have hr' : ((r : ℝ) - 1) * (R : ℝ) / (r : ℝ) = (((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) := by ring
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hmul_lt : ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * (p : ℝ) <
          E_ord * (p : ℝ) := by
        have h1 : ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * (p : ℝ) <
            ((((r : ℝ) - 1) / (r : ℝ)) * (R : ℝ) - ((r : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - (p : ℝ)) :=
          mul_lt_mul_of_pos_left hk_sub_gt (mul_pos hrho_pos' hk_pos)
        exact h1.trans hEord_gt
      exact lt_of_mul_lt_mul_right hmul_lt (le_of_lt hp_pos)
    have hRk : (R : ℝ) ≤ (k : ℝ) := by
      have : R ≤ k := by omega
      exact_mod_cast this
    have hk_hi : (k : ℝ) ≤ 2 * (n : ℝ) - (R : ℝ) := by
      have : k + R ≤ 2 * n := by omega
      have hcast : (k : ℝ) + (R : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hpoly_real : 6 * (r : ℝ) ^ 2 * (n : ℝ) ^ 4 ≤ ((r : ℝ) - 1) ^ 2 * (R : ℝ) ^ 5 := by
      have hcast : ((6 * r ^ 2 * n ^ 4 : ℕ) : ℝ) ≤ (((r - 1) ^ 2 * R ^ 5 : ℕ) : ℝ) := by
        exact_mod_cast hpoly_R
      simpa [Nat.cast_sub (show 1 ≤ r by omega)] using hcast
    exact ncs_real_contra (n : ℝ) (r : ℝ) (R : ℝ) (k : ℝ) u v E_ord
      (by exact_mod_cast hr) (by exact_mod_cast hR_pos) (by exact_mod_cast h9r) hRk hk_hi
      (by exact_mod_cast (show 1 ≤ n by omega)) hu_nn hv_nn hu_sq hv_sq hside1 hEdge_ub hpoly_real
  obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator disjGraph hDG K hcard hno_viol
  exact coloring_of_disjoint_matching K hcard L R hL hR hLi hRi hLR hd

/- ## Section 9: Theorem P-INT (Pairwise-Intersecting Ordered Pairs) & `t = 1` Case B Dead -/
private lemma pint_case2_real (m d x : ℝ) (hd4 : 4 ≤ d) (hx3 : 3 ≤ x) (hxd : x < d)
    (hm : m - 1 = x * (d - 1)) :
    m * (m - 1) ≤ d * (x * (x - 1)) + (m - d) * (d * (d - 1)) := by
  have hm_eq : m = x * (d - 1) + 1 := by linarith
  have hfac : d * (x * (x - 1)) + (m - d) * (d * (d - 1)) - m * (m - 1) =
      (d - x) * ((d ^ 2 - 3 * d + 1) * x - (d - 1) ^ 2) := by
    rw [hm_eq]; ring
  have hpoly_pos : 0 ≤ (d ^ 2 - 3 * d + 1) * x - (d - 1) ^ 2 := by
    have hcoeff : 0 ≤ d ^ 2 - 3 * d + 1 := by nlinarith
    have h1 : (d ^ 2 - 3 * d + 1) * 3 ≤ (d ^ 2 - 3 * d + 1) * x :=
      mul_le_mul_of_nonneg_left hx3 hcoeff
    nlinarith
  have hprod : 0 ≤ (d - x) * ((d ^ 2 - 3 * d + 1) * x - (d - 1) ^ 2) :=
    mul_nonneg (by linarith) hpoly_pos
  linarith
private lemma pint_case3_int (m d : ℤ) (hd : 3 ≤ d) (hlo : d + 1 ≤ m) (hhi : m ≤ 3 * d - 3) :
    m * (m - 1) ≤ 6 * d + (m - d) * (d * (d - 1)) := by
  have hQ : (2 * d - 4) * (6 * d + (m - d) * (d * (d - 1)) - m * (m - 1)) =
      (2 * d - 4) * (m - d - 1) * (3 * d - 3 - m) +
      (3 * d - 3 - m) * (4 * d) +
      (m - d - 1) * (2 * (d - 3) ^ 3 + 4 * (d - 3) ^ 2 + 6) := by ring
  have h2d4 : 0 < 2 * d - 4 := by linarith
  have ha : 0 ≤ m - d - 1 := by linarith
  have hb : 0 ≤ 3 * d - 3 - m := by linarith
  have ht1 : 0 ≤ (2 * d - 4) * (m - d - 1) * (3 * d - 3 - m) := by positivity
  have ht2 : 0 ≤ (3 * d - 3 - m) * (4 * d) := by positivity
  have ht3 : 0 ≤ (m - d - 1) * (2 * (d - 3) ^ 3 + 4 * (d - 3) ^ 2 + 6) := by
    have hcube : 0 ≤ (d - 3) ^ 3 := pow_nonneg (by linarith) 3
    have hsq : 0 ≤ (d - 3) ^ 2 := sq_nonneg _
    nlinarith
  have hprod : 0 ≤ (2 * d - 4) * (6 * d + (m - d) * (d * (d - 1)) - m * (m - 1)) := by linarith
  have hnn : 0 ≤ 6 * d + (m - d) * (d * (d - 1)) - m * (m - 1) :=
    nonneg_of_mul_nonneg_right hprod h2d4
  linarith

/-- **THEOREM P-INT (Non-Star Pairwise-Intersecting Ordered-Pair Theorem)**:
For every pairwise-intersecting linear hypergraph `I` on `Fin n` with `∀ A ∈ I, 3 ≤ A.card`
and `∀ v : Fin n, deg_I(v) < I.card` (i.e., `I` is not a star),
`I.card * (I.card - 1) ≤ ∑ E ∈ I, E.card * (E.card - 1)`. -/
theorem theorem_pint_ordered_pairs {n : ℕ} (I : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ I, 3 ≤ A.card)
    (hlin : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).Nonempty)
    (hnostar : ∀ v : Fin n, (I.filter (fun A => v ∈ A)).card < I.card) :
    I.card * (I.card - 1) ≤ ∑ E ∈ I, E.card * (E.card - 1) := by
  let m : ℕ := I.card
  by_cases hm7 : m ≤ 7
  · have h6 : ∀ E ∈ I, 6 ≤ E.card * (E.card - 1) := fun E hE => by
      have hE3 := hsize E hE
      exact Nat.mul_le_mul hE3 (show 2 ≤ E.card - 1 by omega)
    calc m * (m - 1) ≤ m * 6 := Nat.mul_le_mul_left m (by omega)
      _ = ∑ _E ∈ I, 6 := by simp [m]
      _ ≤ ∑ E ∈ I, E.card * (E.card - 1) := Finset.sum_le_sum h6
  · have hm8 : 8 ≤ m := by omega
    -- Pick a vertex v0 of maximum degree d in I (since m >= 2 and intersecting, Fin n is nonempty and d >= 2)
    have hI_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
      obtain ⟨A, hA⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < A.card by have := hsize A hA; omega)
      exact ⟨v, Finset.mem_univ v⟩
    obtain ⟨v0, _, hv0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun v => (I.filter (fun A => v ∈ A)).card) hI_ne
    let d : ℕ := (I.filter (fun A => v0 ∈ A)).card
    have hd_lt : d < m := hnostar v0
    have hd_ge2 : 2 ≤ d := by
      obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (show 1 < I.card by omega)
      obtain ⟨u, hu⟩ := hinter A hA B hB hAB
      obtain ⟨huA, huB⟩ := Finset.mem_inter.mp hu
      have hpair : ({A, B} : Finset (Finset (Fin n))) ⊆ I.filter (fun E => u ∈ E) := by
        intro E hE
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE
        rcases hE with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hA, huA⟩
        · exact Finset.mem_filter.mpr ⟨hB, huB⟩
      have h2 : 2 ≤ (I.filter (fun E => u ∈ E)).card := by
        have hp : ({A, B} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hAB
        exact hp ▸ Finset.card_le_card hpair
      exact h2.trans (hv0_max u (Finset.mem_univ u))
    let I1 : Finset (Finset (Fin n)) := I.filter (fun A => v0 ∈ A)
    let I2 : Finset (Finset (Fin n)) := I.filter (fun A => v0 ∉ A)
    have hI1_card : I1.card = d := rfl
    have hI2_card : I2.card = m - d := by
      have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun A => v0 ∈ A)
      change I1.card + I2.card = m at h; omega
    have hI_split : ∑ E ∈ I, E.card * (E.card - 1) =
        ∑ A ∈ I1, A.card * (A.card - 1) + ∑ B ∈ I2, B.card * (B.card - 1) := by
      have hdisj : Disjoint I1 I2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : I1 ∪ I2 = I := by
        ext A; simp only [Finset.mem_union, I1, I2, Finset.mem_filter]; tauto
      rw [← hunion, Finset.sum_union hdisj]
    -- Bound 1: Every B ∈ I2 has d ≤ B.card
    have hI2_ge_d : ∀ B ∈ I2, d ≤ B.card := by
      intro B hB
      have hBI : B ∈ I := (Finset.mem_filter.mp hB).1
      have hv0B : v0 ∉ B := (Finset.mem_filter.mp hB).2
      have hmeet : ∀ A ∈ I1, ∃ u : Fin n, u ∈ B ∧ u ∈ A := by
        intro A hA
        have hAI : A ∈ I := (Finset.mem_filter.mp hA).1
        have hv0A : v0 ∈ A := (Finset.mem_filter.mp hA).2
        have hne : B ≠ A := fun hEq => hv0B (hEq ▸ hv0A)
        obtain ⟨u, hu⟩ := hinter B hBI A hAI hne
        exact ⟨u, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩
      have hinj : I1.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn (fun A => if h : A ∈ I1 then (hmeet A h).choose else v0) ?_ ?_
        · intro A hA
          simp only [Finset.mem_coe] at hA ⊢
          simp only [dif_pos hA]
          exact (hmeet A hA).choose_spec.1
        · intro A₁ hA₁ A₂ hA₂ hEq
          simp only [Finset.mem_coe] at hA₁ hA₂
          simp only [dif_pos hA₁, dif_pos hA₂] at hEq
          set u := (hmeet A₁ hA₁).choose
          have huB : u ∈ B := (hmeet A₁ hA₁).choose_spec.1
          have huA₁ : u ∈ A₁ := (hmeet A₁ hA₁).choose_spec.2
          have huA₂ : u ∈ A₂ := hEq ▸ (hmeet A₂ hA₂).choose_spec.2
          have hv0A₁ : v0 ∈ A₁ := (Finset.mem_filter.mp hA₁).2
          have hv0A₂ : v0 ∈ A₂ := (Finset.mem_filter.mp hA₂).2
          have huv0 : u ≠ v0 := fun h => hv0B (h ▸ huB)
          by_contra hAne
          have hsub : ({v0, u} : Finset (Fin n)) ⊆ A₁ ∩ A₂ := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hv0A₁, hv0A₂⟩
            · exact Finset.mem_inter.mpr ⟨huA₁, huA₂⟩
          have h2 : 2 ≤ (A₁ ∩ A₂).card := by
            have hp : ({v0, u} : Finset (Fin n)).card = 2 := Finset.card_pair huv0.symm
            exact hp ▸ Finset.card_le_card hsub
          have := hlin A₁ (Finset.mem_filter.mp hA₁).1 A₂ (Finset.mem_filter.mp hA₂).1 hAne
          omega
      simpa [hI1_card] using hinj
    -- Bound 2: Every E ∈ I has m - 1 ≤ E.card * (d - 1)
    have hE_ge_x : ∀ E ∈ I, m - 1 ≤ E.card * (d - 1) := by
      intro E hE
      have hhit := hit_card_le_sum_deg_outside I (I.erase E) E (Finset.Subset.refl _)
        (fun B hB => hinter E hE B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.mp hB).1.symm)
      rw [Finset.card_erase_of_mem hE] at hhit
      have hdeg_out : ∀ v ∈ E, ((I.erase E).filter (fun B => v ∈ B)).card ≤ d - 1 := by
        intro v hv
        have hmem : E ∈ I.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hE, hv⟩
        have heq : (I.erase E).filter (fun B => v ∈ B) = (I.filter (fun B => v ∈ B)).erase E := by
          ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem hmem]
        have hle := hv0_max v (Finset.mem_univ v)
        omega
      calc m - 1 = I.card - 1 := rfl
        _ ≤ ∑ v ∈ E, ((I.erase E).filter (fun B => v ∈ B)).card := hhit
        _ ≤ ∑ _v ∈ E, (d - 1) := Finset.sum_le_sum hdeg_out
        _ = E.card * (d - 1) := by simp
    -- Case split on x = (m - 1) / (d - 1)
    by_cases hcase1 : d * (d - 1) ≤ m - 1
    · -- Case 1: d ≤ x, so every block has |E|(|E| - 1) ≥ m - 1!
      have hterm : ∀ E ∈ I, m - 1 ≤ E.card * (E.card - 1) := by
        intro E hE
        have hxE := hE_ge_x E hE
        have hEd : d ≤ E.card := by
          have : d * (d - 1) ≤ E.card * (d - 1) := hcase1.trans hxE
          exact Nat.le_of_mul_le_mul_right this (by omega)
        calc m - 1 ≤ E.card * (d - 1) := hxE
          _ ≤ E.card * (E.card - 1) := Nat.mul_le_mul_left E.card (by omega)
      calc m * (m - 1) = ∑ _E ∈ I, (m - 1) := by simp [m]
        _ ≤ ∑ E ∈ I, E.card * (E.card - 1) := Finset.sum_le_sum hterm
    · push Not at hcase1
      by_cases hcase2 : 3 * (d - 1) ≤ m - 1
      · -- Case 2: 3 ≤ x < d (apply exact real factorization pint_case2_real!)
        have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
          linarith
        let x : ℝ := ((m : ℝ) - 1) / ((d : ℝ) - 1)
        have hxm : (m : ℝ) - 1 = x * ((d : ℝ) - 1) := by
          dsimp only [x]; field_simp [ne_of_gt hdm1_pos]
        have hx3 : 3 ≤ x := by
          dsimp only [x]
          rw [le_div_iff₀ hdm1_pos]
          have : ((3 * (d - 1) : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hcase2
          rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 1 ≤ m by omega)] at this
          push_cast at this; linarith
        have hxd : x < (d : ℝ) := by
          dsimp only [x]
          rw [div_lt_iff₀ hdm1_pos]
          have : ((m - 1 : ℕ) : ℝ) < ((d * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hcase1
          rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 1 ≤ m by omega)] at this
          push_cast at this; linarith
        have hA_lo : ∀ A ∈ I1, x * (x - 1) ≤ (A.card : ℝ) * ((A.card : ℝ) - 1) := by
          intro A hA
          have hxA : x ≤ (A.card : ℝ) := by
            dsimp only [x]
            rw [div_le_iff₀ hdm1_pos]
            have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((A.card * (d - 1) : ℕ) : ℝ) := by
              exact_mod_cast hE_ge_x A (Finset.mem_filter.mp hA).1
            rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 1 ≤ m by omega)] at h1
            push_cast at h1; linarith
          nlinarith
        have hB_lo : ∀ B ∈ I2, (d : ℝ) * ((d : ℝ) - 1) ≤ (B.card : ℝ) * ((B.card : ℝ) - 1) := by
          intro B hB
          have hBd : (d : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hI2_ge_d B hB
          have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
          nlinarith
        have hreal_sum : (m : ℝ) * ((m : ℝ) - 1) ≤
            ∑ E ∈ I, (E.card : ℝ) * ((E.card : ℝ) - 1) := by
          have hsplitR : ∑ E ∈ I, (E.card : ℝ) * ((E.card : ℝ) - 1) =
              ∑ A ∈ I1, (A.card : ℝ) * ((A.card : ℝ) - 1) +
              ∑ B ∈ I2, (B.card : ℝ) * ((B.card : ℝ) - 1) := by
            have hdisj : Disjoint I1 I2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
            have hunion : I1 ∪ I2 = I := by
              ext A; simp only [Finset.mem_union, I1, I2, Finset.mem_filter]; tauto
            rw [← hunion, Finset.sum_union hdisj]
          rw [hsplitR]
          have h1 : (d : ℝ) * (x * (x - 1)) ≤ ∑ A ∈ I1, (A.card : ℝ) * ((A.card : ℝ) - 1) := by
            calc (d : ℝ) * (x * (x - 1)) = ∑ _A ∈ I1, (x * (x - 1)) := by simp [hI1_card]
              _ ≤ ∑ A ∈ I1, (A.card : ℝ) * ((A.card : ℝ) - 1) := Finset.sum_le_sum hA_lo
          have h2 : ((m : ℝ) - (d : ℝ)) * ((d : ℝ) * ((d : ℝ) - 1)) ≤
              ∑ B ∈ I2, (B.card : ℝ) * ((B.card : ℝ) - 1) := by
            have hcast : ((m - d : ℕ) : ℝ) = (m : ℝ) - (d : ℝ) := Nat.cast_sub (le_of_lt hd_lt)
            calc ((m : ℝ) - (d : ℝ)) * ((d : ℝ) * ((d : ℝ) - 1))
                = ∑ _B ∈ I2, ((d : ℝ) * ((d : ℝ) - 1)) := by simp [hI2_card, hcast]
              _ ≤ ∑ B ∈ I2, (B.card : ℝ) * ((B.card : ℝ) - 1) := Finset.sum_le_sum hB_lo
          have hd4 : 4 ≤ d := by
            have hlt : 3 * (d - 1) < d * (d - 1) := lt_of_le_of_lt hcase2 hcase1
            have : 3 < d := Nat.lt_of_mul_lt_mul_right hlt
            omega
          have hmain := pint_case2_real (m : ℝ) (d : ℝ) x (by exact_mod_cast hd4) hx3 hxd hxm
          linarith
        have hcast_back : ((m * (m - 1) : ℕ) : ℝ) ≤ ((∑ E ∈ I, E.card * (E.card - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one, Nat.cast_sum]
          refine hreal_sum.trans (le_of_eq (Finset.sum_congr rfl fun E hE => ?_))
          rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ E.card by have := hsize E hE; omega), Nat.cast_one]
        exact_mod_cast hcast_back
      · -- Case 3: m - 1 < 3 * (d - 1) and m ≥ 8, so d ≥ 4 and d + 1 ≤ m ≤ 3*d - 3!
        have hd3 : 3 ≤ d := by omega
        have hm_hi : m ≤ 3 * d - 3 := by omega
        have h1 : d * 6 ≤ ∑ A ∈ I1, A.card * (A.card - 1) := by
          calc d * 6 = ∑ _A ∈ I1, 6 := by simp [hI1_card]
            _ ≤ ∑ A ∈ I1, A.card * (A.card - 1) := Finset.sum_le_sum fun A hA => by
                have hA3 := hsize A (Finset.mem_filter.mp hA).1
                exact Nat.mul_le_mul hA3 (show 2 ≤ A.card - 1 by omega)
        have h2 : (m - d) * (d * (d - 1)) ≤ ∑ B ∈ I2, B.card * (B.card - 1) := by
          calc (m - d) * (d * (d - 1)) = ∑ _B ∈ I2, (d * (d - 1)) := by simp [hI2_card]
            _ ≤ ∑ B ∈ I2, B.card * (B.card - 1) := Finset.sum_le_sum fun B hB => by
                have := hI2_ge_d B hB
                exact Nat.mul_le_mul this (by omega)
        have h3 : m * (m - 1) ≤ 6 * d + (m - d) * (d * (d - 1)) := by
          have hint := pint_case3_int (m : ℤ) (d : ℤ) (by exact_mod_cast hd3)
            (by exact_mod_cast (show d + 1 ≤ m by omega))
            (by
              have : (m : ℤ) ≤ ((3 * d - 3 : ℕ) : ℤ) := by exact_mod_cast hm_hi
              rw [Nat.cast_sub (show 3 ≤ 3 * d by omega)] at this
              push_cast at this; exact this)
          have hcast : ((m * (m - 1) : ℕ) : ℤ) ≤ ((6 * d + (m - d) * (d * (d - 1)) : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (le_of_lt hd_lt),
              Nat.cast_sub (show 1 ≤ d by omega)]
            exact hint
          exact_mod_cast hcast
        rw [hI_split]
        linarith

/-- Immediate corollary of Theorem P-INT: NO strict subset `I ⊂ K` of a linear hypergraph `K`
with `∀ A ∈ K, 3 ≤ A.card` can be a pairwise-intersecting family of size `≥ n`! -/
theorem no_full_pairwise_inter_proper_subset {n : ℕ} (K I : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hIK : I ⊆ K) (hstrict : ∃ T ∈ K, T ∉ I)
    (hinter : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).Nonempty) :
    I.card < n := by
  by_contra hge; push Not at hge
  obtain ⟨T, hTK, hTnotI⟩ := hstrict
  have hT_size : 3 ≤ T.card := hsize T hTK
  have hI_size : ∀ A ∈ I, 3 ≤ A.card := fun A hA => hsize A (hIK hA)
  have hI_lin : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB hne => hlin A (hIK hA) B (hIK hB) hne
  by_cases hstar : ∃ v : Fin n, I.card ≤ (I.filter (fun A => v ∈ A)).card
  · obtain ⟨v, hv⟩ := hstar
    have hdeg := vertex_deg_le I hI_size hI_lin v
    have h1 : n * 2 ≤ (I.filter (fun A => v ∈ A)).card * (3 - 1) :=
      Nat.mul_le_mul (hge.trans hv) (by omega)
    have h2 : n * 2 ≤ n - 1 := h1.trans hdeg
    have hn_pos : 1 ≤ n := by
      have : T.card ≤ Fintype.card (Fin n) := Finset.card_le_univ T
      simp only [Fintype.card_fin] at this; omega
    omega
  · push Not at hstar
    have hpint := theorem_pint_ordered_pairs I hI_size hI_lin hinter hstar
    have hpc := pair_count_le K hlin
    have hsub : insert T I ⊆ K := Finset.insert_subset hTK hIK
    have hsum_le : ∑ A ∈ insert T I, A.card * (A.card - 1) ≤ ∑ A ∈ K, A.card * (A.card - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hTnotI] at hsum_le
    have hT6 : 6 ≤ T.card * (T.card - 1) := Nat.mul_le_mul hT_size (show 2 ≤ T.card - 1 by omega)
    have hn_le : n * (n - 1) ≤ I.card * (I.card - 1) :=
      Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega

include disjGraph hDG in
/-- **THEOREM P-INT (`t = 1` Case B Dead for ALL `r ≥ 3` and ALL `n`)**:
If `H ⊂ K` is ANY proper subset of a linear hypergraph `K` on `Fin n` with `3 ≤ r` and
`∀ A ∈ K, r ≤ A.card`, and every component `C` of `disjGraph H` has `(Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)` PSD,
then `H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - 1)`. -/
theorem caseB_t1_bound_aux {n r : ℕ} (K H : Finset (Finset (Fin n))) (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hHK : H ⊆ K) (hstrict : ∃ T ∈ K, T ∉ H)
    (hall_psd : ∀ (C : (disjGraph H).ConnectedComponent) (v : C.supp → ℝ),
      0 ≤ dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v)) :
    H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - 1) := by
  have hn_pos : 1 ≤ n := by
    obtain ⟨T, hTK, _⟩ := hstrict
    have hTle : T.card ≤ Fintype.card (Fin n) := Finset.card_le_univ T
    have hTge := hsize T hTK
    simp only [Fintype.card_fin] at hTle; omega
  have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
  have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  have hsMat_psd : ∀ x : V → ℝ, 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := by
    intro x
    rw [sMat_quad_split disjGraph H x]
    exact Finset.sum_nonneg fun C _ => hall_psd C _
  have hker_sub : LinearMap.ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))) ≤
      LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) := by
    intro x hx
    change (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x = 0
    have hgx : ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x = 0 := hx
    have hq0 : dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) = 0 := by rw [hgx, dotProduct_zero]
    rw [dotProduct_gramMat_eq disjGraph hDG H hH_lin x] at hq0
    have hs0 : dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) = 0 := by
      have h1 : 0 ≤ (∑ A : V, x A) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := hsMat_psd x
      linarith
    exact psd_mulVec_eq_zero_of_quad_eq_zero (sMat_isHermitian disjGraph H) hsMat_psd hs0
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
  have hsum_eq : H.card + (disjGraph H).oddComponents.ncard =
      ∑ C : Comp, (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0) := by
    rw [hcard_split, hodd_split, ← Finset.sum_add_distrib]
  have hsMat_rank_le : ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank ≤ n := by
    have hker_le := Submodule.finrank_mono hker_sub
    have hfn_S := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
    have hfn_G := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))
    have hG_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) ≤ n :=
      gramMat_rank_le H
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤ n
    omega
  -- Split: does there exist a component C with |C| >= 2?
  by_cases hbig : ∃ C : Comp, 2 ≤ Fintype.card C.supp
  · obtain ⟨C0, hC0_ge2⟩ := hbig
    -- Either C0 has strict inequality |C0| + odd(|C0|) < 2 * rank(S[C0]),
    -- or rank(S[C0]) < |C0|, giving a positive-sum null vector of S_H (so rank(S_H) ≤ n - 1)!
    by_cases hstrict_C0 :
        Fintype.card C0.supp + (if Odd (Fintype.card C0.supp) then 1 else 0) < 2 * ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank
    · have hlt : H.card + (disjGraph H).oddComponents.ncard < 2 * n := by
        calc H.card + (disjGraph H).oddComponents.ncard
            = ∑ C : Comp, (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0) := hsum_eq
          _ < ∑ C : Comp, 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank :=
              Finset.sum_lt_sum (fun C _ => caseB_comp_rank_bound disjGraph H (by omega) hH_size C (hall_psd C))
                ⟨C0, Finset.mem_univ C0, hstrict_C0⟩
          _ = 2 * ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank := Nat.mul_le_mul_left 2 (sum_comp_rank_le_sMat_rank disjGraph H)
          _ ≤ 2 * n := Nat.mul_le_mul_left 2 hsMat_rank_le
      have hev := card_add_oddComponents_even disjGraph H
      rcases hev with ⟨t, ht⟩
      omega
    · have hrank_lt : ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank < Fintype.card C0.supp := by
        have h1 := caseB_comp_rank_bound disjGraph H (by omega) hH_size C0 (hall_psd C0)
        by_cases hodd : Odd (Fintype.card C0.supp)
        · simp only [hodd, ↓reduceIte] at hstrict_C0 h1; omega
        · simp only [hodd, ↓reduceIte, add_zero] at hstrict_C0 h1; omega
      -- ker((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)) is nontrivial!
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) := by
        have hfn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))
        have hdim : Module.finrank ℝ (C0.supp → ℝ) = Fintype.card C0.supp := by simp
        change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)))) < Fintype.card C0.supp at hrank_lt
        omega
      have hker_ne : LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0))) ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_pos
        omega
      obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let u : C0.supp → ℝ := fun e => |w e|
      have hu_quad0 : dotProduct u ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u) = 0 := by
        have hle : dotProduct u ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u) ≤ dotProduct w ((Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ w) :=
          sMatComp_quad_abs_le disjGraph H C0 w
        have hw0 : (Matrix.of fun (A B : C0.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ w = 0 := hw_ker
        rw [hw0, dotProduct_zero] at hle
        exact le_antisymm hle (hall_psd C0 u)
      have hu_sum_pos : 0 < ∑ e : C0.supp, u e := by
        obtain ⟨e, he⟩ : ∃ e : C0.supp, w e ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨e, Finset.mem_univ e, abs_pos.mpr he⟩
      let z : V → ℝ := fun A => if h : A ∈ C0.supp then u ⟨A, h⟩ else 0
      have hz_sum : ∑ A : V, z A = ∑ e : C0.supp, u e := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun A : V => A ∈ C0.supp) Finset.univ)]
        · refine Finset.sum_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : C0.supp))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
            (fun A hA => dif_pos (Finset.mem_filter.mp hA).2)
        · intro A _ hA
          exact dif_neg (fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩))
      have hz_quad0 : dotProduct z ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ z) = 0 := by
        rw [sMat_quad_split disjGraph H z, Finset.sum_eq_single C0]
        · have hzC : (fun e : C0.supp => z e.1) = u := funext fun e => dif_pos e.2
          rw [hzC]; exact hu_quad0
        · intro C _ hCne
          have hz0 : (fun e : C.supp => z e.1) = 0 := funext fun e => by
            have hnot : e.1 ∉ C0.supp := fun h1 =>
              hCne (((SimpleGraph.ConnectedComponent.mem_supp_iff C e.1).mp e.2).symm.trans
                ((SimpleGraph.ConnectedComponent.mem_supp_iff C0 e.1).mp h1))
            exact dif_neg hnot
          rw [hz0, Matrix.mulVec_zero, dotProduct_zero]
        · intro h; exact absurd (Finset.mem_univ C0) h
      have hz_in_S : z ∈ LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) :=
        psd_mulVec_eq_zero_of_quad_eq_zero (sMat_isHermitian disjGraph H) hsMat_psd hz_quad0
      have hz_not_G : z ∉ LinearMap.ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))) := by
        intro hzG
        have hq0 : dotProduct z (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ z) = 0 := by
          have : ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ z = 0 := hzG
          rw [this, dotProduct_zero]
        rw [dotProduct_gramMat_eq disjGraph hDG H hH_lin z, hz_quad0, hz_sum] at hq0
        nlinarith
      have hker_strict : LinearMap.ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))) <
          LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) :=
        lt_of_le_of_ne hker_sub (fun hEq => hz_not_G (hEq ▸ hz_in_S))
      have hker_lt : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) <
          Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) :=
        Submodule.finrank_lt_finrank_of_lt hker_strict
      have hsMat_rank_le_nm1 : ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank ≤ n - 1 := by
        have hfn_S := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
        have hfn_G := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))
        have hG_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) ≤ n :=
          gramMat_rank_le H
        change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤ n - 1
        omega
      calc H.card + (disjGraph H).oddComponents.ncard
          = ∑ C : Comp, (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0) := hsum_eq
        _ ≤ ∑ C : Comp, 2 * ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank :=
            Finset.sum_le_sum fun C _ => caseB_comp_rank_bound disjGraph H (by omega) hH_size C (hall_psd C)
        _ = 2 * ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank := Nat.mul_le_mul_left 2 (sum_comp_rank_le_sMat_rank disjGraph H)
        _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left 2 hsMat_rank_le_nm1
  · -- Every component has size 1, so H is pairwise intersecting! Apply Theorem P-INT!
    push Not at hbig
    have hinter : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty := by
      intro A hA B hB hAB
      by_contra hnot
      have hdisj : Disjoint A B :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      let vA : V := ⟨A, hA⟩
      let vB : V := ⟨B, hB⟩
      have hneV : vA ≠ vB := fun h => hAB (congrArg Subtype.val h)
      have hadj : (disjGraph H).Adj vA vB := (hDG H vA vB).mpr ⟨hneV, hdisj⟩
      let C := (disjGraph H).connectedComponentMk vA
      have hvA_mem : vA ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C vA).mpr rfl
      have hvB_mem : vB ∈ C.supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C vB).mpr
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
      have hpair : ({⟨vA, hvA_mem⟩, ⟨vB, hvB_mem⟩} : Finset C.supp).card = 2 :=
        Finset.card_pair (fun h => hneV (congrArg Subtype.val h))
      have hle2 : 2 ≤ Fintype.card C.supp := by
        rw [← hpair]; exact Finset.card_le_univ _
      have := hbig C
      omega
    have hH_lt : H.card < n := no_full_pairwise_inter_proper_subset K H
      (fun A hA => (by omega : 3 ≤ r).trans (hsize A hA)) hlin hHK hstrict hinter
    have hodd_le : (disjGraph H).oddComponents.ncard ≤ H.card := by
      rw [hodd_split, hcard_split]
      refine Finset.sum_le_sum fun C _ => ?_
      have hc_pos : 1 ≤ Fintype.card C.supp := by
        obtain ⟨x, hx⟩ := C.nonempty_supp
        exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
      by_cases hodd : Odd (Fintype.card C.supp) <;> simp only [hodd, ↓reduceIte] <;> omega
    omega


/- ## Section 10: Theorem U1, Theorem U+ (r-Uniform 3-Peeling up to ~2.5n), and General `t = 1` Peeling -/

/-- Any `r`-uniform pairwise-intersecting linear hypergraph on `Fin n` (`2 ≤ r`) has size at most
`max ((n - 1) / (r - 1)) (r * r - r + 1)`. -/
lemma unif_pairwise_inter_card_le {n r : ℕ} (I : Finset (Finset (Fin n)))
    (hr : 2 ≤ r)
    (hunif : ∀ A ∈ I, A.card = r)
    (hlin : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).Nonempty) :
    I.card ≤ max ((n - 1) / (r - 1)) (r * r - r + 1) := by
  by_cases hIemp : I = ∅
  · subst hIemp; simp
  have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIemp
  by_cases hstar : ∃ v : Fin n, ∀ A ∈ I, v ∈ A
  · obtain ⟨v, hv⟩ := hstar
    have hfilt : I.filter (fun A => v ∈ A) = I := Finset.filter_true_of_mem hv
    have hdeg := vertex_deg_le I (fun A hA => (hunif A hA).ge) hlin v
    rw [hfilt] at hdeg
    have hdiv : I.card ≤ (n - 1) / (r - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hdeg
    exact hdiv.trans (le_max_left _ _)
  · push Not at hstar
    have hdeg_le_r : ∀ v : Fin n, (I.filter (fun A => v ∈ A)).card ≤ r := by
      intro v
      obtain ⟨B, hBI, hvB⟩ := hstar v
      let S := I.filter (fun A => v ∈ A)
      have hmeet : ∀ A ∈ S, ∃ u : Fin n, u ∈ B ∧ u ∈ A := by
        intro A hA
        have hAI : A ∈ I := (Finset.mem_filter.mp hA).1
        have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
        have hne : A ≠ B := fun hEq => hvB (hEq ▸ hvA)
        obtain ⟨u, hu⟩ := hinter A hAI B hBI hne
        exact ⟨u, (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hu).1⟩
      have hinj : S.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn (fun A => if h : A ∈ S then (hmeet A h).choose else v) ?_ ?_
        · intro A hA
          simp only [Finset.mem_coe] at hA ⊢
          simp only [dif_pos hA]
          exact (hmeet A hA).choose_spec.1
        · intro A₁ hA₁ A₂ hA₂ hEq
          simp only [Finset.mem_coe] at hA₁ hA₂
          simp only [dif_pos hA₁, dif_pos hA₂] at hEq
          set u := (hmeet A₁ hA₁).choose
          have huB : u ∈ B := (hmeet A₁ hA₁).choose_spec.1
          have huA₁ : u ∈ A₁ := (hmeet A₁ hA₁).choose_spec.2
          have huA₂ : u ∈ A₂ := hEq ▸ (hmeet A₂ hA₂).choose_spec.2
          have hvA₁ : v ∈ A₁ := (Finset.mem_filter.mp hA₁).2
          have hvA₂ : v ∈ A₂ := (Finset.mem_filter.mp hA₂).2
          have huv : u ≠ v := fun h => hvB (h ▸ huB)
          by_contra hAne
          have hsub : ({v, u} : Finset (Fin n)) ⊆ A₁ ∩ A₂ := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hvA₁, hvA₂⟩
            · exact Finset.mem_inter.mpr ⟨huA₁, huA₂⟩
          have h2 : 2 ≤ (A₁ ∩ A₂).card := by
            have hp : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair huv.symm
            exact hp ▸ Finset.card_le_card hsub
          have := hlin A₁ (Finset.mem_filter.mp hA₁).1 A₂ (Finset.mem_filter.mp hA₂).1 hAne
          omega
      rw [hunif B hBI] at hinj
      exact hinj
    obtain ⟨A0, hA0⟩ := hIne
    have hhit := hit_card_le_sum_deg_outside I (I.erase A0) A0 (Finset.Subset.refl _)
      (fun B hB => hinter A0 hA0 B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.mp hB).1.symm)
    rw [Finset.card_erase_of_mem hA0] at hhit
    have hdeg_out : ∀ v ∈ A0, ((I.erase A0).filter (fun B => v ∈ B)).card ≤ r - 1 := by
      intro v hv
      have hmem : A0 ∈ I.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hA0, hv⟩
      have heq : (I.erase A0).filter (fun B => v ∈ B) = (I.filter (fun B => v ∈ B)).erase A0 := by
        ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hmem]
      have := hdeg_le_r v
      omega
    have hle : I.card - 1 ≤ r * (r - 1) := by
      calc I.card - 1 ≤ ∑ v ∈ A0, ((I.erase A0).filter (fun B => v ∈ B)).card := hhit
        _ ≤ ∑ _v ∈ A0, (r - 1) := Finset.sum_le_sum hdeg_out
        _ = A0.card * (r - 1) := by simp
        _ = r * (r - 1) := by rw [hunif A0 hA0]
    have hcard_pos : 1 ≤ I.card := Finset.card_pos.mpr ⟨A0, hA0⟩
    have hrr : r * (r - 1) = r * r - r := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hle2 : I.card ≤ r * r - r + 1 := by omega
    exact hle2.trans (le_max_right _ _)

/-- Any `r`-uniform linear hypergraph `K` on `Fin n` (`2 ≤ r`) with NO disjoint triple satisfies
`K.card ≤ 1 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1)`. -/
lemma unif_no_triple_card_le {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hnotri : ¬ ∃ M ⊆ K, M.card = 3 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) :
    K.card ≤ 1 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) := by
  by_cases hKemp : K = ∅
  · subst hKemp; simp
  have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKemp
  obtain ⟨A_ex, hA_ex⟩ := hKne
  have hrn : r ≤ n := by
    have : A_ex.card ≤ Fintype.card (Fin n) := Finset.card_le_univ A_ex
    simpa [hunif A_ex hA_ex] using this
  by_cases hpair : ∃ A ∈ K, ∃ B ∈ K, A ≠ B ∧ Disjoint A B
  · obtain ⟨A, hAK, _B, _hBK, _hAB, _hdisjAB⟩ := hpair
    let Hit : Finset (Finset (Fin n)) := (K.erase A).filter (fun X => (A ∩ X).Nonempty)
    let Disj : Finset (Finset (Fin n)) := (K.erase A).filter (fun X => ¬ (A ∩ X).Nonempty)
    have hK_eq : K.card = 1 + Hit.card + Disj.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := K.erase A) (p := fun X => (A ∩ X).Nonempty)
      rw [Finset.card_erase_of_mem hAK] at h1
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨A, hAK⟩
      change Hit.card + Disj.card = K.card - 1 at h1
      omega
    -- Hit bound: Hit.card ≤ r * ((n - r) / (r - 1))
    have hHit_le : Hit.card ≤ r * ((n - r) / (r - 1)) := by
      have hhit := hit_card_le_sum_deg_outside K Hit A (Finset.filter_subset _ _)
        (fun X hX => (Finset.mem_filter.mp hX).2)
      have hdeg_each : ∀ v ∈ A, ((K.erase A).filter (fun X => v ∈ X)).card ≤ (n - r) / (r - 1) := by
        intro v hv
        have h1 := vertex_deg_outside_block_le K (fun X hX => (hunif X hX).ge) hlin hAK hv
        rw [hunif A hAK] at h1
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
      calc Hit.card ≤ ∑ v ∈ A, ((K.erase A).filter (fun X => v ∈ X)).card := hhit
        _ ≤ ∑ _v ∈ A, ((n - r) / (r - 1)) := Finset.sum_le_sum hdeg_each
        _ = A.card * ((n - r) / (r - 1)) := by simp
        _ = r * ((n - r) / (r - 1)) := by rw [hunif A hAK]
    -- Disj is pairwise intersecting and lies inside Fin n \ A!
    have hDisj_sub : Disj ⊆ K := (Finset.filter_subset _ _).trans (Finset.erase_subset A K)
    have hDisj_disjA : ∀ X ∈ Disj, Disjoint A X := fun X hX =>
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hX).2)
    have hDisj_inter : ∀ X ∈ Disj, ∀ Y ∈ Disj, X ≠ Y → (X ∩ Y).Nonempty := by
      intro X hX Y hY hXY
      by_contra hnot
      have hdXY : Disjoint X Y :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      have hXA : X ≠ A := (Finset.mem_erase.mp (Finset.mem_filter.mp hX).1).1
      have hYA : Y ≠ A := (Finset.mem_erase.mp (Finset.mem_filter.mp hY).1).1
      apply hnotri
      refine ⟨{A, X, Y}, ?_, ?_, ?_⟩
      · intro Z hZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl | rfl
        · exact hAK
        · exact hDisj_sub hX
        · exact hDisj_sub hY
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hXY]
        simp [hXA.symm, hYA.symm]
      · intro Z₁ hZ₁ Z₂ hZ₂ hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ₁ hZ₂
        rcases hZ₁ with h1 | h1 | h1 <;> rcases hZ₂ with h2 | h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1, h2]; exact hDisj_disjA X hX
        · rw [h1, h2]; exact hDisj_disjA Y hY
        · rw [h1, h2]; exact (hDisj_disjA X hX).symm
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1, h2]; exact hdXY
        · rw [h1, h2]; exact (hDisj_disjA Y hY).symm
        · rw [h1, h2]; exact hdXY.symm
        · exact absurd (h1.trans h2.symm) hne
    have hDisj_le : Disj.card ≤ max ((n - r - 1) / (r - 1)) (r * r - r + 1) := by
      by_cases hDemp : Disj = ∅
      · rw [hDemp]; simp
      by_cases hstar : ∃ v : Fin n, ∀ X ∈ Disj, v ∈ X
      · obtain ⟨v, hv⟩ := hstar
        obtain ⟨X0, hX0⟩ := Finset.nonempty_iff_ne_empty.mpr hDemp
        have hvnotA : v ∉ A := Finset.disjoint_right.mp (hDisj_disjA X0 hX0) (hv X0 hX0)
        have hpw : (Disj : Set (Finset (Fin n))).PairwiseDisjoint (fun X => X.erase v) := by
          intro X hX Y hY hXY
          change Disjoint (X.erase v) (Y.erase v)
          rw [Finset.disjoint_left]
          intro u huX huY
          obtain ⟨huv, huX'⟩ := Finset.mem_erase.mp huX
          obtain ⟨_, huY'⟩ := Finset.mem_erase.mp huY
          have hsub : ({v, u} : Finset (Fin n)) ⊆ X ∩ Y := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hv X hX, hv Y hY⟩
            · exact Finset.mem_inter.mpr ⟨huX', huY'⟩
          have h2 : 2 ≤ (X ∩ Y).card := by
            have hp : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm huv)
            exact hp ▸ Finset.card_le_card hsub
          have := hlin X (hDisj_sub hX) Y (hDisj_sub hY) hXY
          omega
        have hsub : Disj.biUnion (fun X => X.erase v) ⊆ ((Finset.univ : Finset (Fin n)) \ A).erase v := by
          intro u hu
          obtain ⟨X, hXD, huX⟩ := Finset.mem_biUnion.mp hu
          obtain ⟨huv, huX'⟩ := Finset.mem_erase.mp huX
          refine Finset.mem_erase.mpr ⟨huv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩⟩
          exact Finset.disjoint_right.mp (hDisj_disjA X hXD) huX'
        have hmul : Disj.card * (r - 1) ≤ n - r - 1 := by
          calc Disj.card * (r - 1)
              = ∑ _X ∈ Disj, (r - 1) := by simp
            _ = ∑ X ∈ Disj, (X.erase v).card := Finset.sum_congr rfl fun X hX => by
                  rw [Finset.card_erase_of_mem (hv X hX), hunif X (hDisj_sub hX)]
            _ = (Disj.biUnion (fun X => X.erase v)).card := (Finset.card_biUnion hpw).symm
            _ ≤ (((Finset.univ : Finset (Fin n)) \ A).erase v).card := Finset.card_le_card hsub
            _ = n - r - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnotA⟩),
                  Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
                  hunif A hAK]
        exact ((Nat.le_div_iff_mul_le (by omega)).mpr hmul).trans (le_max_left _ _)
      · -- Not a star: use exact same bound `≤ r * r - r + 1` as in unif_pairwise_inter_card_le!
        push Not at hstar
        have hdeg_le_r : ∀ v : Fin n, (Disj.filter (fun X => v ∈ X)).card ≤ r := by
          intro v
          obtain ⟨B, hBD, hvB⟩ := hstar v
          let S := Disj.filter (fun X => v ∈ X)
          have hmeet : ∀ X ∈ S, ∃ u : Fin n, u ∈ B ∧ u ∈ X := by
            intro X hX
            have hXD : X ∈ Disj := (Finset.mem_filter.mp hX).1
            have hvX : v ∈ X := (Finset.mem_filter.mp hX).2
            have hne : X ≠ B := fun hEq => hvB (hEq ▸ hvX)
            obtain ⟨u, hu⟩ := hDisj_inter X hXD B hBD hne
            exact ⟨u, (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hu).1⟩
          have hinj : S.card ≤ B.card := by
            refine Finset.card_le_card_of_injOn (fun X => if h : X ∈ S then (hmeet X h).choose else v) ?_ ?_
            · intro X hX
              simp only [Finset.mem_coe] at hX ⊢
              simp only [dif_pos hX]
              exact (hmeet X hX).choose_spec.1
            · intro X₁ hX₁ X₂ hX₂ hEq
              simp only [Finset.mem_coe] at hX₁ hX₂
              simp only [dif_pos hX₁, dif_pos hX₂] at hEq
              set u := (hmeet X₁ hX₁).choose
              have huB : u ∈ B := (hmeet X₁ hX₁).choose_spec.1
              have huX₁ : u ∈ X₁ := (hmeet X₁ hX₁).choose_spec.2
              have huX₂ : u ∈ X₂ := hEq ▸ (hmeet X₂ hX₂).choose_spec.2
              have hvX₁ : v ∈ X₁ := (Finset.mem_filter.mp hX₁).2
              have hvX₂ : v ∈ X₂ := (Finset.mem_filter.mp hX₂).2
              have huv : u ≠ v := fun h => hvB (h ▸ huB)
              by_contra hXne
              have hsub : ({v, u} : Finset (Fin n)) ⊆ X₁ ∩ X₂ := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hvX₁, hvX₂⟩
                · exact Finset.mem_inter.mpr ⟨huX₁, huX₂⟩
              have h2 : 2 ≤ (X₁ ∩ X₂).card := by
                have hp : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair huv.symm
                exact hp ▸ Finset.card_le_card hsub
              have := hlin X₁ (hDisj_sub (Finset.mem_filter.mp hX₁).1)
                X₂ (hDisj_sub (Finset.mem_filter.mp hX₂).1) hXne
              omega
          rw [hunif B (hDisj_sub hBD)] at hinj
          exact hinj
        obtain ⟨X0, hX0⟩ := Finset.nonempty_iff_ne_empty.mpr hDemp
        have hhit := hit_card_le_sum_deg_outside Disj (Disj.erase X0) X0 (Finset.Subset.refl _)
          (fun Y hY => hDisj_inter X0 hX0 Y (Finset.mem_of_mem_erase hY) (Finset.mem_erase.mp hY).1.symm)
        rw [Finset.card_erase_of_mem hX0] at hhit
        have hdeg_out : ∀ v ∈ X0, ((Disj.erase X0).filter (fun Y => v ∈ Y)).card ≤ r - 1 := by
          intro v hv
          have hmem : X0 ∈ Disj.filter (fun Y => v ∈ Y) := Finset.mem_filter.mpr ⟨hX0, hv⟩
          have heq : (Disj.erase X0).filter (fun Y => v ∈ Y) = (Disj.filter (fun Y => v ∈ Y)).erase X0 := by
            ext Y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          have := hdeg_le_r v
          omega
        have hle : Disj.card - 1 ≤ r * (r - 1) := by
          calc Disj.card - 1 ≤ ∑ v ∈ X0, ((Disj.erase X0).filter (fun Y => v ∈ Y)).card := hhit
            _ ≤ ∑ _v ∈ X0, (r - 1) := Finset.sum_le_sum hdeg_out
            _ = X0.card * (r - 1) := by simp
            _ = r * (r - 1) := by rw [hunif X0 (hDisj_sub hX0)]
        have hcard_pos : 1 ≤ Disj.card := Finset.card_pos.mpr ⟨X0, hX0⟩
        have hrr : r * (r - 1) = r * r - r := by rw [Nat.mul_sub_left_distrib, mul_one]
        have hle2 : Disj.card ≤ r * r - r + 1 := by omega
        exact hle2.trans (le_max_right _ _)
    omega
  · -- Pairwise intersecting!
    push Not at hpair
    have hinter : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty := by
      intro A hA B hB hne
      by_contra hnot
      exact hpair A hA B hB hne
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
    have hle := unif_pairwise_inter_card_le K hr hunif hlin hinter
    have hdiv_step : (n - 1) / (r - 1) ≤ 1 + r * ((n - r) / (r - 1)) := by
      have h1 : n - 1 = (n - r) + (r - 1) := by omega
      rw [h1, Nat.add_div_right _ (show 0 < r - 1 by omega)]
      have h2 : (n - r) / (r - 1) ≤ r * ((n - r) / (r - 1)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    rcases le_max_iff.mp hle with h1 | h2
    · omega
    · have : r * r - r + 1 ≤ max ((n - r - 1) / (r - 1)) (r * r - r + 1) := le_max_right _ _
      omega

/-- Extend a proper `(numCol - 1)`-coloring of `K \ M` (where `M ⊆ K` is a pairwise-disjoint matching)
to a proper `numCol`-coloring of `K`. -/
lemma extend_coloring_by_matching {n numCol : ℕ} (hpos : 1 ≤ numCol)
    (K M : Finset (Finset (Fin n))) (_hMK : M ⊆ K)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcol : ∃ c : {A // A ∈ K \ M} → Fin (numCol - 1),
      ∀ A B : {A // A ∈ K \ M}, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin numCol, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨c', hc'⟩ := hcol
  let c : {A // A ∈ K} → Fin numCol := fun A =>
    if hM : A.1 ∈ M then ⟨numCol - 1, by omega⟩
    else ⟨(c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hM⟩⟩).1,
      by have := (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hM⟩⟩).isLt; omega⟩
  refine ⟨c, fun A B hAB hne_inter hcEq => ?_⟩
  have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  have hnot_disj : ¬ Disjoint A.1 B.1 := Finset.not_disjoint_iff_nonempty_inter.mpr hne_inter
  by_cases hAM : A.1 ∈ M
  · by_cases hBM : B.1 ∈ M
    · exact hnot_disj (hMdisj A.1 hAM B.1 hBM hAB_val)
    · have hA : (c A).1 = numCol - 1 := by simp only [c, dif_pos hAM]
      have hB : (c B).1 = (c' ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by simp only [c, dif_neg hBM]
      have hlt := (c' ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩).isLt
      have := congrArg Fin.val hcEq
      omega
  · by_cases hBM : B.1 ∈ M
    · have hA : (c A).1 = (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 := by simp only [c, dif_neg hAM]
      have hB : (c B).1 = numCol - 1 := by simp only [c, dif_pos hBM]
      have hlt := (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩).isLt
      have := congrArg Fin.val hcEq
      omega
    · have hA : (c A).1 = (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 := by simp only [c, dif_neg hAM]
      have hB : (c B).1 = (c' ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by simp only [c, dif_neg hBM]
      have hval : (c' ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩).1 =
          (c' ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩).1 := by
        have := congrArg Fin.val hcEq; omega
      have hne' : (⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAM⟩⟩ : {X // X ∈ K \ M}) ≠
          ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBM⟩⟩ :=
        fun h => hAB_val (congrArg (fun x : {X // X ∈ K \ M} => x.1) h)
      exact hc' _ _ hne' hne_inter (Fin.ext hval)

include disjGraph hDG in
/-- Shared Case A refutation for `r`-uniform `H` violating `2 * (n - t) + 1 ≤ H.card + odd(D(H))`
with `H.card ≤ 2 * (n - t)` and `2 * (r - 1) * t + r * r * (r - 2) < (r - 2) * n`. -/
lemma unif_caseA_budget_contra {n r t : ℕ} (H : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (htn : t ≤ n)
    (hunif : ∀ A ∈ H, A.card = r)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hH_le : H.card ≤ 2 * (n - t))
    (hviol : 2 * (n - t) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard)
    (hcond : 2 * (r - 1) * t + r * r * (r - 2) < (r - 2) * n)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0) : False := by
  let V := {A : Finset (Fin n) // A ∈ H}
  let Comp := (disjGraph H).ConnectedComponent
  let k : ℕ := Fintype.card Cstar.supp
  let R : ℕ := H.card - k
  have hk_le_H : k ≤ H.card := by
    have h1 : k = (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card := by
      refine Finset.card_bij (fun (e : Cstar.supp) _ => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
    rw [h1]
    calc (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card
        ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
      _ = H.card := by simp [V]
  -- Cstar must have an edge A1 ~ B1
  have hex_edge : ∃ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 := by
    by_contra hno_edge; push Not at hno_edge
    obtain ⟨v0, hv0⟩ := hneg
    have hdiag : dotProduct v0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) =
        ∑ A : Cstar.supp, ((A.1.1.card : ℝ) - 1) * (v0 A) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hrow : ∑ B : Cstar.supp,
          (if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * v0 B =
          ((A.1.1.card : ℝ) - 1) * v0 A := by
        rw [Finset.sum_eq_single A]
        · simp
        · intro B _ hBA
          simp [show A.1 ≠ B.1 from fun h => hBA (Subtype.ext h.symm), hno_edge A B]
        · intro h; exact absurd (Finset.mem_univ A) h
      rw [hrow]; ring
    have hnn : 0 ≤ dotProduct v0 ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v0) := by
      rw [hdiag]
      refine Finset.sum_nonneg fun A _ => mul_nonneg ?_ (sq_nonneg _)
      have : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast (hunif A.1.1 A.1.2).ge
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    linarith
  obtain ⟨A1, B1, hadj1⟩ := hex_edge
  have hR_le_r2 : R ≤ r * r := by
    have h := adj_card_mul_ge_outside disjGraph hDG H hlin Cstar hadj1
    rw [hunif A1.1.1 A1.1.2, hunif B1.1.1 B1.1.2] at h
    exact h
  let oddOther : Set Comp := (disjGraph H).oddComponents \ {Cstar}
  have heven := card_add_oddComponents_even disjGraph H
  have hviol2 : 2 * (n - t) + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
    rcases heven with ⟨q, hq⟩; omega
  have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + oddOther.ncard := by
    have hsub : (disjGraph H).oddComponents ⊆ insert Cstar oddOther := by
      intro C hC; exact if hEq : C = Cstar then Or.inl hEq else Or.inr ⟨hC, hEq⟩
    calc (disjGraph H).oddComponents.ncard
        ≤ (insert Cstar oddOther).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ oddOther.ncard + 1 := Set.ncard_insert_le _ _
      _ = 1 + oddOther.ncard := by omega
  have hTB_odd : 2 * (n - t) + 1 ≤ k + R + oddOther.ncard := by omega
  -- If R = 0 then oddOther = ∅, contradicting hTB_odd and H.card ≤ 2*(n - t)
  have hR_pos : 1 ≤ R := by
    by_contra hR0
    have hReq0 : R = 0 := by omega
    have hkeqH : k = H.card := by omega
    have hodd0 : oddOther = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨x, hx⟩ := C.nonempty_supp
      have hCx : C = (disjGraph H).connectedComponentMk x :=
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx).symm
      have hx_in : x ∈ Cstar.supp := by
        have hfilt : (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card = (Finset.univ : Finset V).card := by
          have h1 : k = (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card := by
            refine Finset.card_bij (fun (e : Cstar.supp) _ => e.1)
              (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
          omega
        have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hfilt.ge
        have : x ∈ Finset.univ.filter (fun A : V => A ∈ Cstar.supp) := by rw [heq]; exact Finset.mem_univ x
        exact (Finset.mem_filter.mp this).2
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar x).mp hx_in
      exact hC.2 (hCx.trans h1)
    rw [hodd0, Set.ncard_empty] at hTB_odd
    omega
  -- Pick A0 ∈ H \ Cstar and count hits on Cfin ∪ RepSet
  let Cfin : Finset (Finset (Fin n)) := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
  have hCfin_sub : Cfin ⊆ H := Finset.filter_subset _ _
  have hCfin_card : Cfin.card = k := by
    refine Finset.card_bij (fun A hA =>
      (⟨⟨A, (Finset.mem_filter.mp hA).1⟩, (Finset.mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
      (fun e _ => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
  have hRset_ne : (H \ Cfin).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset hCfin_sub, hCfin_card]; omega
  obtain ⟨A0, hA0_sdiff⟩ := hRset_ne
  have hA0H : A0 ∈ H := (Finset.mem_sdiff.mp hA0_sdiff).1
  have hA0_notCfin : A0 ∉ Cfin := (Finset.mem_sdiff.mp hA0_sdiff).2
  let vA0 : V := ⟨A0, hA0H⟩
  let C0 : Comp := (disjGraph H).connectedComponentMk vA0
  have hC0_ne : C0 ≠ Cstar := fun hEq =>
    hA0_notCfin (Finset.mem_filter.mpr ⟨hA0H, ⟨hA0H, (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar vA0).mpr hEq⟩⟩)
  let OtherOddFin : Finset Comp := Finset.univ.filter (fun C : Comp => C ∈ oddOther ∧ C ≠ C0)
  have hOtherOdd_card : oddOther.ncard - 1 ≤ OtherOddFin.card := by
    have hset : (OtherOddFin : Set Comp) = oddOther \ {C0} := by
      ext C
      simp only [OtherOddFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_sdiff, Set.mem_singleton_iff]
    have hsub : oddOther ⊆ insert C0 (oddOther \ {C0}) := by
      intro C hC; exact if hEq : C = C0 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
    have h1 : oddOther.ncard ≤ (oddOther \ {C0}).ncard + 1 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    rw [← hset, Set.ncard_coe_finset] at h1
    omega
  let rep : Comp → Finset (Fin n) := fun C => (C.nonempty_supp.choose : V).1
  let RepSet : Finset (Finset (Fin n)) := OtherOddFin.image rep
  have hrep_inj : Set.InjOn rep (OtherOddFin : Set Comp) := by
    intro C₁ _ C₂ _ hEq
    have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ C₁.nonempty_supp.choose).mp
      C₁.nonempty_supp.choose_spec
    have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ C₂.nonempty_supp.choose).mp
      C₂.nonempty_supp.choose_spec
    have hv : C₁.nonempty_supp.choose = C₂.nonempty_supp.choose := Subtype.ext hEq
    rw [← hm1, ← hm2, hv]
  have hRep_card : RepSet.card = OtherOddFin.card := Finset.card_image_of_injOn hrep_inj
  have hDisj_CR : Disjoint Cfin RepSet := by
    rw [Finset.disjoint_left]
    intro B hBC hBR
    obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
    have hCne : C ≠ Cstar := (Finset.mem_filter.mp hCmem).2.1.2
    have hBH : B ∈ H := hCfin_sub hBC
    have hB_in_Cstar : (⟨B, hBH⟩ : V) ∈ Cstar.supp := (Finset.mem_filter.mp hBC).2.choose_spec
    have hrep_eq : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
    have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp hB_in_Cstar
    have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp
      C.nonempty_supp.choose_spec
    rw [hrep_eq] at h2
    exact hCne (h2.symm.trans h1)
  let HitSet : Finset (Finset (Fin n)) := Cfin ∪ RepSet
  have hHit_sub : HitSet ⊆ H.erase A0 := by
    intro B hB
    rcases Finset.mem_union.mp hB with hBC | hBR
    · exact Finset.mem_erase.mpr ⟨fun hEq => hA0_notCfin (hEq ▸ hBC), hCfin_sub hBC⟩
    · obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hBR
      have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
      have hmemH : (C.nonempty_supp.choose : V).1 ∈ H := C.nonempty_supp.choose.2
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, hmemH⟩
      have hv : C.nonempty_supp.choose = vA0 := Subtype.ext hEq
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp
        C.nonempty_supp.choose_spec
      rw [hv] at h2
      exact hCne0 h2.symm
  have hHit_meet : ∀ B ∈ HitSet, (A0 ∩ B).Nonempty := by
    intro B hB
    have hBH : B ∈ H := Finset.mem_of_mem_erase (hHit_sub hB)
    have hBne : B ≠ A0 := (Finset.mem_erase.mp (hHit_sub hB)).1
    have hdiff : C0 ≠ (disjGraph H).connectedComponentMk (⟨B, hBH⟩ : V) := by
      rcases Finset.mem_union.mp hB with hBC | hBR
      · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨B, hBH⟩).mp
          (Finset.mem_filter.mp hBC).2.choose_spec
        rw [h1]; exact hC0_ne
      · obtain ⟨C, hCmem, hBeq⟩ := Finset.mem_image.mp hBR
        have hCne0 : C ≠ C0 := (Finset.mem_filter.mp hCmem).2.2
        have hv : C.nonempty_supp.choose = (⟨B, hBH⟩ : V) := Subtype.ext hBeq
        have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C C.nonempty_supp.choose).mp
          C.nonempty_supp.choose_spec
        rw [hv] at h2
        rw [h2]; exact hCne0.symm
    have hnadj : ¬ (disjGraph H).Adj vA0 ⟨B, hBH⟩ := fun hadj =>
      hdiff (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
    by_contra hnot
    have hdisj : Disjoint A0 B :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    exact hnadj ((hDG H _ _).mpr ⟨fun h => hBne (congrArg Subtype.val h).symm, hdisj⟩)
  have hhit := hit_card_le_sum_deg_outside H HitSet A0 hHit_sub hHit_meet
  have hHit_card : k + (oddOther.ncard - 1) ≤ HitSet.card := by
    rw [Finset.card_union_of_disjoint hDisj_CR, hCfin_card, hRep_card]; omega
  have hHit_mul : HitSet.card * (r - 1) ≤ r * (n - r) := by
    calc HitSet.card * (r - 1)
        ≤ (∑ v ∈ A0, ((H.erase A0).filter (fun B => v ∈ B)).card) * (r - 1) :=
          Nat.mul_le_mul_right _ hhit
      _ = ∑ v ∈ A0, ((H.erase A0).filter (fun B => v ∈ B)).card * (r - 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ _v ∈ A0, (n - A0.card) := Finset.sum_le_sum fun v hv =>
          vertex_deg_outside_block_le H (fun A hA => (hunif A hA).ge) hlin hA0H hv
      _ = A0.card * (n - A0.card) := by simp
      _ = r * (n - r) := by rw [hunif A0 hA0H]
  have h2ntR_le : 2 * (n - t) - R ≤ HitSet.card := by omega
  have hfinal : (2 * (n - t) - R) * (r - 1) ≤ r * (n - r) :=
    (Nat.mul_le_mul_right _ h2ntR_le).trans hHit_mul
  have hrn : r ≤ n := by
    have : A0.card ≤ Fintype.card (Fin n) := Finset.card_le_univ A0
    simpa [hunif A0 hA0H] using this
  have hR_le_2nt : R ≤ 2 * (n - t) := by omega
  zify [show 1 ≤ r by omega, show 2 ≤ r by omega, htn, hrn, hR_le_2nt] at hr hR_le_r2 hcond hfinal
  nlinarith

include disjGraph hDG in
/-- **THEOREM U1-M (`r`-Uniform `t = 1` Peeling Past `2n` Using ANY Matching `M`)**:
For EVERY `r ≥ 3`, EVERY `n`, EVERY `r`-uniform linear hypergraph `K` on `Fin n`, and EVERY
nonempty pairwise-disjoint matching `M ⊆ K`, if `K.card ≤ 2 * n + M.card - 2`, then `K` is `n`-colorable! -/
theorem theorem_u_one_matching_past_2n_aux {n r : ℕ} (K M : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * n + M.card - 2) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hn_cut : n ≤ 2 * r * r - r - 1
  · exact pair_color_of_n_le_cutoff_aux disjGraph hDG K hr hn_cut (fun A hA => (hunif A hA).ge) hlin
  · have hn_ge : 2 * r * r - r ≤ n := by omega
    have hn_pos : 1 ≤ n := by
      have : r ≤ 2 * r * r := by nlinarith
      omega
    let K' := K \ M
    have hK'_card : K'.card ≤ 2 * (n - 1) := by
      rw [Finset.card_sdiff_of_subset hMK]
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr hMne
      omega
    have hcond : 2 * (r - 1) * 1 + r * r * (r - 2) < (r - 2) * n := by
      have h1 : 1 ≤ r := by omega
      have h2 : 2 ≤ r := by omega
      have h3 : r ≤ 2 * r * r := by nlinarith
      zify [h1, h2, h3] at hr hn_ge ⊢
      nlinarith
    have hno_viol : ∀ H ⊆ K', H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - 1) := by
      intro H hHK'
      by_contra hgt
      have hviol : 2 * (n - 1) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
      have hHK : H ⊆ K := hHK'.trans Finset.sdiff_subset
      obtain ⟨T, hTM⟩ := hMne
      have hstrict : ∃ T ∈ K, T ∉ H := ⟨T, hMK hTM, fun hTH => (Finset.mem_sdiff.mp (hHK' hTH)).2 hTM⟩
      by_cases hneg : ∃ C : (disjGraph H).ConnectedComponent,
          ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0
      · obtain ⟨Cstar, hv⟩ := hneg
        exact unif_caseA_budget_contra disjGraph hDG H hr hn_pos
          (fun A hA => hunif A (hHK hA)) (fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne)
          ((Finset.card_le_card hHK').trans hK'_card) hviol hcond Cstar hv
      · push Not at hneg
        have hle := caseB_t1_bound_aux disjGraph hDG K H hr (fun A hA => (hunif A hA).ge) hlin hHK hstrict hneg
        omega
    obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator_colors disjGraph hDG K' hK'_card hno_viol
    have hcol' := coloring_of_disjoint_matching_colors K' hK'_card L R hL hR hLi hRi hLR hd
    exact extend_coloring_by_matching hn_pos K M hMK hMdisj hcol'
private lemma thm_u1_nu2_contra (n r c : ℕ) (hr : 3 ≤ r) (hn_ge : 2 * r * r - r ≤ n)
    (hgt : 2 * n < c)
    (hnu2 : c ≤ 1 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1)) : False := by
  have h1 : r * ((n - r) / (r - 1)) * (r - 1) ≤ r * (n - r) := by
    calc r * ((n - r) / (r - 1)) * (r - 1)
        = r * (((n - r) / (r - 1)) * (r - 1)) := by ring
      _ ≤ r * (n - r) := Nat.mul_le_mul_left r (Nat.div_mul_le_self _ _)
  have h2 : ((n - r - 1) / (r - 1)) * (r - 1) ≤ n - r - 1 := Nat.div_mul_le_self _ _
  have h2r_le : 2 * r ≤ 2 * r * r := by nlinarith
  have hrn : r ≤ n := by omega
  have h1nr : 1 ≤ n - r := by
    have : 2 * r + 1 ≤ 2 * r * r := by nlinarith
    omega
  by_cases hmax : (n - r - 1) / (r - 1) ≤ r * r - r + 1
  · rw [max_eq_right hmax] at hnu2
    have hmul : c * (r - 1) ≤ r * (n - r) + (r * r - r + 2) * (r - 1) := by
      calc c * (r - 1)
          ≤ (r * ((n - r) / (r - 1)) + (r * r - r + 2)) * (r - 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = r * ((n - r) / (r - 1)) * (r - 1) + (r * r - r + 2) * (r - 1) := by ring
        _ ≤ r * (n - r) + (r * r - r + 2) * (r - 1) := Nat.add_le_add_right h1 _
    have hrr : r ≤ r * r := by nlinarith
    have h2rr : r ≤ 2 * r * r := by nlinarith
    zify [show 1 ≤ r by omega, hrn, hrr, h2rr] at hr hn_ge hgt hmul
    nlinarith
  · push Not at hmax
    rw [max_eq_left (le_of_lt hmax)] at hnu2
    have hmul : c * (r - 1) ≤ (r - 1) + r * (n - r) + (n - r - 1) := by
      calc c * (r - 1)
          ≤ (1 + r * ((n - r) / (r - 1)) + (n - r - 1) / (r - 1)) * (r - 1) :=
            Nat.mul_le_mul_right _ hnu2
        _ = (r - 1) + r * ((n - r) / (r - 1)) * (r - 1) + ((n - r - 1) / (r - 1)) * (r - 1) := by ring
        _ ≤ (r - 1) + r * (n - r) + (n - r - 1) := by omega
    zify [show 1 ≤ r by omega, hrn, h1nr] at hr hgt hmul
    nlinarith

include disjGraph hDG in
/-- **THEOREM U1 (Complete Zero-Exception Closure of ALL `r`-Uniform `|K| ≤ 2n + 1`)**:
For EVERY `r ≥ 3` and EVERY `n`, every `r`-uniform linear hypergraph `K` on `Fin n` with
`K.card ≤ 2 * n + 1` is properly `n`-colorable! -/
theorem theorem_u_2n_plus_1_aux {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n + 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hle2n : K.card ≤ 2 * n
  · exact theorem_u_uniform_pair_color_aux disjGraph hDG K hr hunif hlin hle2n
  · by_cases hn_cut : n ≤ 2 * r * r - r - 1
    · exact pair_color_of_n_le_cutoff_aux disjGraph hDG K hr hn_cut (fun A hA => (hunif A hA).ge) hlin
    · have hn_ge : 2 * r * r - r ≤ n := by omega
      by_cases htri : ∃ M ⊆ K, M.card = 3 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B
      · obtain ⟨M, hMK, hM3, hMdisj⟩ := htri
        exact theorem_u_one_matching_past_2n_aux disjGraph hDG K M hr hunif hlin hMK
          (Finset.card_pos.mp (by omega)) hMdisj (by omega)
      · exact False.elim (thm_u1_nu2_contra n r K.card hr hn_ge (by omega)
          (unif_no_triple_card_le K (by omega) hunif hlin htri))

/-- Generic triple-peeling induction helper: peels at most `T` disjoint triples until
`|K'| ≤ 2 * (n - t)` and applies the pair-coloring oracle `hpair`. -/
lemma peel_triples_and_pair_color {n : ℕ} (K : Finset (Finset (Fin n))) (T : ℕ)
    (hT_le : T ≤ n)
    (hK_le : K.card ≤ 2 * n + T)
    (hnu2 : ∀ K' ⊆ K, 2 * (n - T) < K'.card →
      ∃ M ⊆ K', M.card = 3 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hpair : ∀ (t : ℕ) (K' : Finset (Finset (Fin n))), t ≤ T → K' ⊆ K → K'.card ≤ 2 * (n - t) →
      ∃ c : K' → Fin (n - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hrec : ∀ (m t : ℕ) (K' : Finset (Finset (Fin n))),
      t + m ≤ T → K' ⊆ K → K'.card ≤ 2 * (n - t) + m →
      ∃ c : K' → Fin (n - t), ∀ A B : K', A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro m
    induction m with
    | zero =>
      intro t K' htm hK'K hle
      exact hpair t K' (by omega) hK'K (by omega)
    | succ m ih =>
      intro t K' htm hK'K hle
      by_cases hbase : K'.card ≤ 2 * (n - t)
      · exact hpair t K' (by omega) hK'K hbase
      · have hgt : 2 * (n - T) < K'.card := by omega
        obtain ⟨M, hMK', hM3, hMdisj⟩ := hnu2 K' hK'K hgt
        have hK''_card : (K' \ M).card ≤ 2 * (n - (t + 1)) + m := by
          rw [Finset.card_sdiff_of_subset hMK', hM3]
          omega
        have hcol'' := ih (t + 1) (K' \ M) (by omega) (Finset.sdiff_subset.trans hK'K) hK''_card
        have hnt_pos : 1 ≤ n - t := by omega
        have hsub_eq : n - t - 1 = n - (t + 1) := by omega
        rw [← hsub_eq] at hcol''
        exact extend_coloring_by_matching hnt_pos K' M hMK' hMdisj hcol''
  simpa using hrec T 0 K (by omega) (Finset.Subset.refl K) (by simpa using hK_le)
private lemma adj_of_reachable_ne {α : Type*} {G : SimpleGraph α} {u v : α}
    (h : G.Reachable u v) (hne : u ≠ v) : ∃ w, G.Adj u w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

include disjGraph hDG in
/-- **THEOREM U+ (`r`-Uniform 3-Peeling Past `2n`, Reaching `(5r - 7)/(2r - 2) * n → 2.5 n`!)**:
For EVERY `r ≥ 3`, EVERY `n`, EVERY `T : ℕ`, and EVERY `r`-uniform linear hypergraph `K` on `Fin n`
with `K.card ≤ 2 * n + T`, if:
- (C1) `1 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) + 2 * T ≤ 2 * n`,
- (C2) `max ((n - 1) / (r - 1)) (r * r - r + 1) + T ≤ n`,
- (C3) `2 * (r - 1) * T + (r - 1) * (2 * r * r - 1) < (r - 2) * n`,
then `K` is properly `n`-colorable! -/
theorem theorem_u_plus_peeling_aux {n r T : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hC1 : 1 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) + 2 * T ≤ 2 * n)
    (hC2 : max ((n - 1) / (r - 1)) (r * r - r + 1) + T ≤ n)
    (hC3 : 2 * (r - 1) * T + (r - 1) * (2 * r * r - 1) < (r - 2) * n)
    (hcard : K.card ≤ 2 * n + T) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hT_le : T ≤ n := by omega
  refine peel_triples_and_pair_color K T hT_le hcard ?_ ?_
  · -- Stop B: any K' ⊆ K with |K'| > 2*(n - T) must contain a disjoint triple
    intro K' hK'K hgt
    by_contra hnotri
    have hle := unif_no_triple_card_le K' (by omega)
      (fun A hA => hunif A (hK'K hA)) (fun A hA B hB hne => hlin A (hK'K hA) B (hK'K hB) hne) hnotri
    omega
  · -- Stop A: any K' ⊆ K with |K'| ≤ 2*(n - t) (t ≤ T) is (n - t)-colorable by pairs alone!
    intro t K' htT hK'K hK'_le
    have htn : t ≤ n := htT.trans hT_le
    have hno_viol : ∀ H ⊆ K', H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - t) := by
      intro H hHK'
      by_contra hgt
      have hviol : 2 * (n - t) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
      have hHK : H ⊆ K := hHK'.trans hK'K
      have hH_unif : ∀ A ∈ H, A.card = r := fun A hA => hunif A (hHK hA)
      have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => (hH_unif A hA).ge
      have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
        fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
      by_cases hneg : ∃ C : (disjGraph H).ConnectedComponent,
          ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0
      · obtain ⟨Cstar, hv⟩ := hneg
        have hcondA : 2 * (r - 1) * t + r * r * (r - 2) < (r - 2) * n := by
          have h1 : 2 * (r - 1) * t ≤ 2 * (r - 1) * T := Nat.mul_le_mul_left _ htT
          have h2 : r * r * (r - 2) ≤ (r - 1) * (2 * r * r - 1) := by
            have hr1 : 1 ≤ r := by omega
            have hr2 : 2 ≤ r := by omega
            have hrr : 1 ≤ 2 * r * r := by nlinarith
            zify [hr1, hr2, hrr] at hr ⊢; nlinarith
          omega
        exact unif_caseA_budget_contra disjGraph hDG H hr htn hH_unif hH_lin
          ((Finset.card_le_card hHK').trans hK'_le) hviol hcondA Cstar hv
      · -- Case B: every component of disjGraph H is PSD!
        push Not at hneg
        let V := {A : Finset (Fin n) // A ∈ H}
        let Comp := (disjGraph H).ConnectedComponent
        by_cases hbig : ∃ C : Comp, 2 ≤ Fintype.card C.supp
        · -- Subcase B2: some component C1 has size >= 2, hence an edge A1 ~ B1, so R1 ≤ r^2!
          obtain ⟨C1, hC1_ge2⟩ := hbig
          have hex_edge : ∃ A B : C1.supp, (disjGraph H).Adj A.1 B.1 := by
            have hcard_gt1 : 1 < (Finset.univ : Finset C1.supp).card := by
              rw [Finset.card_univ]; omega
            obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp hcard_gt1
            have hreach : (disjGraph H).Reachable x.1 y.1 := by
              rw [← SimpleGraph.ConnectedComponent.eq]
              have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 x.1).mp x.2
              have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 y.1).mp y.2
              exact h1.trans h2.symm
            obtain ⟨v, hadj⟩ := adj_of_reachable_ne hreach (fun h => hxy (Subtype.ext h))
            have hv_in : v ∈ C1.supp :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff C1 v).mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
                  ((SimpleGraph.ConnectedComponent.mem_supp_iff C1 x.1).mp x.2))
            exact ⟨x, ⟨v, hv_in⟩, hadj⟩
          obtain ⟨A1, B1, hadj1⟩ := hex_edge
          have hR1_le : H.card - Fintype.card C1.supp ≤ r * r := by
            have h := adj_card_mul_ge_outside disjGraph hDG H hH_lin C1 hadj1
            rw [hH_unif A1.1.1 A1.1.2, hH_unif B1.1.1 B1.1.2] at h
            exact h
          -- Rank bound on C1: |C1| * (r - 1) ≤ r * n!
          have hsMat_psd : ∀ x : V → ℝ, 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := by
            intro x; rw [sMat_quad_split disjGraph H x]; exact Finset.sum_nonneg fun C _ => hneg C _
          have hker_sub : LinearMap.ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ))) ≤
              LinearMap.ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0))) := by
            intro x hx
            change (Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x = 0
            have hgx : ((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x = 0 := hx
            have hq0 : dotProduct x (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ) *ᵥ x) = 0 := by rw [hgx, dotProduct_zero]
            rw [dotProduct_gramMat_eq disjGraph hDG H hH_lin x] at hq0
            have hs0 : dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) = 0 := by
              have h1 : 0 ≤ (∑ A : V, x A) ^ 2 := sq_nonneg _
              have h2 : 0 ≤ dotProduct x ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0) *ᵥ x) := hsMat_psd x
              linarith
            exact psd_mulVec_eq_zero_of_quad_eq_zero (sMat_isHermitian disjGraph H) hsMat_psd hs0
          have hsMat_rank_le : ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)).rank ≤ n := by
            have hker_le := Submodule.finrank_mono hker_sub
            have hfn_S := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))
            have hfn_G := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))
            have hG_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (((Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0) * (Matrix.of fun (A : {A // A ∈ H}) (v : Fin n) => if v ∈ A.1 then (1 : ℝ) else 0)ᵀ)))) ≤ n :=
              gramMat_rank_le H
            change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin ((Matrix.of fun (A B : {A // A ∈ H}) => if A = B then (A.1.card : ℝ) - 1 else if (disjGraph H).Adj A B then -1 else 0)))) ≤ n
            omega
          have hC1_rank_le : ((Matrix.of fun (A B : C1.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ n := by
            have h1 : ((Matrix.of fun (A B : C1.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank ≤ ∑ C : Comp, ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank :=
              Finset.single_le_sum (f := fun C : Comp => ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0)).rank) (fun _ _ => Nat.zero_le _) (Finset.mem_univ C1)
            exact (h1.trans (sum_comp_rank_le_sMat_rank disjGraph H)).trans hsMat_rank_le
          have hC1_mul : Fintype.card C1.supp * (r - 1) ≤ n * r :=
            (caseB_comp_rank_nat_ineq disjGraph H (by omega) hH_size C1 (hneg C1)).trans
              (Nat.mul_le_mul_right r hC1_rank_le)
          -- Bound oddComponents.ncard ≤ 1 + R1!
          have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + (H.card - Fintype.card C1.supp) := by
            let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ C1.supp)
            have hRfin_card : Rfin.card = H.card - Fintype.card C1.supp := by
              have hCfin : (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card = Fintype.card C1.supp := by
                refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : C1.supp))
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
              have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
                (p := fun A : V => A ∈ C1.supp)
              have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
              rw [hCfin, hV] at hpart
              have hReq : (Finset.univ.filter (fun A : V => ¬ A ∈ C1.supp)).card = Rfin.card := rfl
              rw [hReq] at hpart; omega
            have hother_le : ((disjGraph H).oddComponents \ {C1}).ncard ≤ Rfin.card := by
              let pick : Comp → V := fun C => C.nonempty_supp.choose
              have hpick_mem : ∀ C : Comp, pick C ∈ C.supp := fun C => C.nonempty_supp.choose_spec
              have hpick_inj : Function.Injective pick := by
                intro D₁ D₂ hEq
                have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₁ (pick D₁)).mp (hpick_mem D₁)
                have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₂ (pick D₂)).mp (hpick_mem D₂)
                rw [← h1, ← h2, hEq]
              have himg : pick '' ((disjGraph H).oddComponents \ {C1}) ⊆ (Rfin : Set V) := by
                rintro _ ⟨C, hC, rfl⟩
                rw [Finset.mem_coe]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
                have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp (hpick_mem C)
                have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 (pick C)).mp hmem
                exact hC.2 (h1.symm.trans h2)
              calc ((disjGraph H).oddComponents \ {C1}).ncard
                  = (pick '' ((disjGraph H).oddComponents \ {C1})).ncard :=
                    (Set.ncard_image_of_injective _ hpick_inj).symm
                _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
                _ = Rfin.card := Set.ncard_coe_finset Rfin
            have hsub : (disjGraph H).oddComponents ⊆ insert C1 ((disjGraph H).oddComponents \ {C1}) := by
              intro C hC; exact if hEq : C = C1 then Or.inl hEq else Or.inr ⟨hC, hEq⟩
            have h1 : (disjGraph H).oddComponents.ncard ≤ ((disjGraph H).oddComponents \ {C1}).ncard + 1 :=
              (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
            omega
          have hev := card_add_oddComponents_even disjGraph H
          have hviol2 : 2 * (n - t) + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
            rcases hev with ⟨q, hq⟩; omega
          have hC1_le_H : Fintype.card C1.supp ≤ H.card := by
            have h1 : Fintype.card C1.supp = (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card := by
              refine Finset.card_bij (fun (e : C1.supp) _ => e.1)
                (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
            rw [h1]
            calc (Finset.univ.filter (fun A : V => A ∈ C1.supp)).card
                ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
              _ = H.card := by simp [V]
          have hC1_lo : 2 * (n - t) + 1 ≤ Fintype.card C1.supp + 2 * (r * r) := by omega
          have h1' : 1 ≤ r := by omega
          have h2' : 2 ≤ r := by omega
          have h3' : 1 ≤ 2 * r * r := by nlinarith
          have htT' : 2 * (r - 1) * t ≤ 2 * (r - 1) * T := Nat.mul_le_mul_left _ htT
          zify [h1', h2', h3', htn] at hr hC3 htT' hC1_lo hC1_mul
          nlinarith
        · -- Subcase B1: all components have size 1, so H is pairwise intersecting!
          push Not at hbig
          have hinter : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty := by
            intro A hA B hB hAB
            by_contra hnot
            have hdisj : Disjoint A B :=
              Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
            let vA : V := ⟨A, hA⟩
            let vB : V := ⟨B, hB⟩
            have hneV : vA ≠ vB := fun h => hAB (congrArg Subtype.val h)
            have hadj : (disjGraph H).Adj vA vB := (hDG H vA vB).mpr ⟨hneV, hdisj⟩
            let C := (disjGraph H).connectedComponentMk vA
            have hvA_mem : vA ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C vA).mpr rfl
            have hvB_mem : vB ∈ C.supp :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff C vB).mpr
                (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
            have hpair : ({⟨vA, hvA_mem⟩, ⟨vB, hvB_mem⟩} : Finset C.supp).card = 2 :=
              Finset.card_pair (fun h => hneV (congrArg Subtype.val h))
            have hle2 : 2 ≤ Fintype.card C.supp := by rw [← hpair]; exact Finset.card_le_univ _
            have := hbig C; omega
          have hH_le_max := unif_pairwise_inter_card_le H (by omega) hH_unif hH_lin hinter
          have hodd_le_H : (disjGraph H).oddComponents.ncard ≤ H.card := by
            let pick : Comp → V := fun C => C.nonempty_supp.choose
            have hpick_inj : Function.Injective pick := by
              intro D₁ D₂ hEq
              have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₁ (pick D₁)).mp D₁.nonempty_supp.choose_spec
              have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₂ (pick D₂)).mp D₂.nonempty_supp.choose_spec
              rw [← h1, ← h2, hEq]
            calc (disjGraph H).oddComponents.ncard
                = (pick '' (disjGraph H).oddComponents).ncard := (Set.ncard_image_of_injective _ hpick_inj).symm
              _ ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
              _ = H.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
          omega
    obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator_colors disjGraph hDG K' hK'_le hno_viol
    exact coloring_of_disjoint_matching_colors K' hK'_le L R hL hR hLi hRi hLR hd

include disjGraph hDG in
/-- Gershgorin lower bound: any component `Cstar` of `disjGraph H` (`∀ A ∈ H, r ≤ A.card`) with
a negative quadratic vector has `r + 1 ≤ Fintype.card Cstar.supp`. -/
lemma neg_comp_card_ge_r_add_one {n r : ℕ} (H : Finset (Finset (Fin n))) (_hr : 2 ≤ r)
    (hsize : ∀ A ∈ H, r ≤ A.card)
    (Cstar : (disjGraph H).ConnectedComponent)
    (hneg : ∃ v : Cstar.supp → ℝ, dotProduct v ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0) :
    r + 1 ≤ Fintype.card Cstar.supp := by
  let k : ℕ := Fintype.card Cstar.supp
  by_contra hlt; push Not at hlt
  have hk_le_r : k ≤ r := by omega
  obtain ⟨v0, hv0⟩ := hneg
  let u : Cstar.supp → ℝ := fun e => |v0 e|
  have hu_neg : dotProduct u ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u) < 0 :=
    lt_of_le_of_lt (sMatComp_quad_abs_le disjGraph H Cstar v0) hv0
  have hsum_ge : 0 ≤ dotProduct u ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u) := by
    have hdiag_split : dotProduct u ((Matrix.of fun (A B : Cstar.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ u) =
        ∑ A : Cstar.supp, ((A.1.1.card : ℝ) - 1) * (u A) ^ 2 -
        ∑ A : Cstar.supp, ∑ B : Cstar.supp, if (disjGraph H).Adj A.1 B.1 then u A * u B else 0 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hterm : ∀ B : Cstar.supp,
          u A * ((if A.1 = B.1 then (A.1.1.card : ℝ) - 1
            else if (disjGraph H).Adj A.1 B.1 then -1 else 0) * u B) =
          (if B = A then ((A.1.1.card : ℝ) - 1) * (u A) ^ 2 else 0) -
          (if (disjGraph H).Adj A.1 B.1 then u A * u B else 0) := by
        intro B
        by_cases hBA : B = A
        · subst hBA
          simp; ring
        · have hAB1 : A.1 ≠ B.1 := fun h => hBA (Subtype.ext h.symm)
          by_cases hadj : (disjGraph H).Adj A.1 B.1 <;> simp [hBA, hAB1, hadj]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib]
      simp
    rw [hdiag_split]
    have hoff_le : ∑ A : Cstar.supp, ∑ B : Cstar.supp,
          (if (disjGraph H).Adj A.1 B.1 then u A * u B else 0) ≤
        ((k : ℝ) - 1) * ∑ A : Cstar.supp, (u A) ^ 2 := by
      have hpair_le : ∑ A : Cstar.supp, ∑ B : Cstar.supp,
            (if (disjGraph H).Adj A.1 B.1 then u A * u B else 0) ≤
          ∑ A : Cstar.supp, ∑ B : Cstar.supp,
            if B ≠ A then ((u A) ^ 2 + (u B) ^ 2) / 2 else 0 := by
        refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
        by_cases hadj : (disjGraph H).Adj A.1 B.1
        · have hne : B ≠ A := fun h => ((hDG H A.1 B.1).mp hadj).1 (by rw [h])
          simp only [hadj, hne, ↓reduceIte, ne_eq, not_false_eq_true]
          nlinarith [sq_nonneg (u A - u B)]
        · simp only [hadj, ↓reduceIte]
          by_cases hne : B ≠ A
          · simp only [hne, ↓reduceIte, ne_eq, not_false_eq_true]; positivity
          · simp [hne]
      have heval : ∑ A : Cstar.supp, ∑ B : Cstar.supp,
            (if B ≠ A then ((u A) ^ 2 + (u B) ^ 2) / 2 else 0) =
          ((k : ℝ) - 1) * ∑ A : Cstar.supp, (u A) ^ 2 := by
        have h1 : ∀ A : Cstar.supp, ∑ B : Cstar.supp,
            (if B ≠ A then ((u A) ^ 2 + (u B) ^ 2) / 2 else 0) =
            ((k : ℝ) - 1) / 2 * (u A) ^ 2 + (∑ B : Cstar.supp, (u B) ^ 2 - (u A) ^ 2) / 2 := by
          intro A
          have hsub : ∑ B : Cstar.supp, (if B ≠ A then ((u A) ^ 2 + (u B) ^ 2) / 2 else 0) =
              ∑ B ∈ Finset.univ.erase A, ((u A) ^ 2 + (u B) ^ 2) / 2 := by
            rw [← Finset.sum_filter]; congr 1; ext B; simp [ne_comm]
          rw [hsub, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_univ, nsmul_eq_mul,
            Finset.sum_erase_eq_sub (Finset.mem_univ A)]
          have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨A⟩
          change (((k - 1 : ℕ) : ℝ) * (u A) ^ 2 + (∑ B : Cstar.supp, (u B) ^ 2 - (u A) ^ 2)) / 2 = _
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change ((k : ℝ) - 1) / 2 * ∑ A : Cstar.supp, (u A) ^ 2 +
          ((k : ℝ) * ∑ B : Cstar.supp, (u B) ^ 2 - ∑ A : Cstar.supp, (u A) ^ 2) / 2 = _
        ring
      linarith
    have hdiag_ge : ((k : ℝ) - 1) * ∑ A : Cstar.supp, (u A) ^ 2 ≤
        ∑ A : Cstar.supp, ((A.1.1.card : ℝ) - 1) * (u A) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A _ => ?_
      have hkA : (k : ℝ) ≤ (A.1.1.card : ℝ) := by
        have : k ≤ A.1.1.card := hk_le_r.trans (hsize A.1.1 A.1.2)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  linarith
private lemma t1_caseA_p_lower (r p k : ℕ) (hr : 3 ≤ r) (hp_pos : 1 ≤ p)
    (hk_r : r + 1 ≤ k) (hk_p : 2 * p - 1 ≤ k)
    (hdisc : 4 * (r : ℝ) * ((r : ℝ) - 1) * ((k : ℝ) - (p : ℝ) - 1) ≤ (k : ℝ) * (p : ℝ)) :
    2 * r * (r - 1) - 1 ≤ p := by
  by_contra hlt; push Not at hlt
  have hM : 2 * r * (r - 1) ≥ 12 := by
    have : 2 ≤ r - 1 := by omega
    nlinarith
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
  have hkR_r : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_r
  have hp_hi : (p : ℝ) ≤ 2 * (r : ℝ) * ((r : ℝ) - 1) - 2 := by
    have h1 : p ≤ 2 * r * (r - 1) - 2 := by omega
    have h2 : ((p : ℕ) : ℝ) ≤ ((2 * r * (r - 1) - 2 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ r by omega)] at h2
    push_cast at h2; linarith
  by_cases hp_small : p ≤ r - 1
  · have hp_le_rm1 : (p : ℝ) ≤ (r : ℝ) - 1 := by
      have h1 : ((p : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hp_small
      rw [Nat.cast_sub (show 1 ≤ r by omega)] at h1; push_cast at h1; exact h1
    have hfac : 4 * (r : ℝ) * ((r : ℝ) - 1) * ((k : ℝ) - (p : ℝ) - 1) - (k : ℝ) * (p : ℝ) =
        ((k : ℝ) - (p : ℝ) - 2) * (4 * (r : ℝ) * ((r : ℝ) - 1) - (p : ℝ)) +
        (4 * (r : ℝ) * ((r : ℝ) - 1) - ((p : ℝ) + 2) * (p : ℝ)) := by ring
    have ht1 : 0 ≤ ((k : ℝ) - (p : ℝ) - 2) * (4 * (r : ℝ) * ((r : ℝ) - 1) - (p : ℝ)) :=
      mul_nonneg (by linarith) (by nlinarith)
    have ht2 : 0 < 4 * (r : ℝ) * ((r : ℝ) - 1) - ((p : ℝ) + 2) * (p : ℝ) := by nlinarith
    linarith
  · have hp_ge_r : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show r ≤ p by omega)
    have hk_ge_2pm1 : 2 * (p : ℝ) - 1 ≤ (k : ℝ) := by
      have h1 : ((2 * p - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_p
      rw [Nat.cast_sub (show 1 ≤ 2 * p by omega)] at h1; push_cast at h1; exact h1
    have hfac : 4 * (r : ℝ) * ((r : ℝ) - 1) * ((k : ℝ) - (p : ℝ) - 1) - (k : ℝ) * (p : ℝ) =
        ((k : ℝ) - (2 * (p : ℝ) - 1)) * (4 * (r : ℝ) * ((r : ℝ) - 1) - (p : ℝ)) +
        (4 * (r : ℝ) * ((r : ℝ) - 1) * ((p : ℝ) - 2) - (2 * (p : ℝ) - 1) * (p : ℝ)) := by ring
    have ht1 : 0 ≤ ((k : ℝ) - (2 * (p : ℝ) - 1)) * (4 * (r : ℝ) * ((r : ℝ) - 1) - (p : ℝ)) :=
      mul_nonneg (by linarith) (by nlinarith)
    -- Concave quadratic on [r, 2*r*(r-1) - 2]: positive at BOTH endpoints!
    let M : ℝ := 2 * (r : ℝ) * ((r : ℝ) - 1)
    have hM_ge : 12 ≤ M := by dsimp only [M]; nlinarith
    -- Direct SOS identity in (p - r) and (M - 2 - p):
    have hq_sos : (M - 2 - (r : ℝ)) * (2 * M * ((p : ℝ) - 2) - (2 * (p : ℝ) - 1) * (p : ℝ)) =
        2 * (M - 2 - (r : ℝ)) * ((p : ℝ) - (r : ℝ)) * (M - 2 - (p : ℝ)) +
        (M - 2 - (p : ℝ)) * (2 * M * ((r : ℝ) - 2) - (2 * (r : ℝ) - 1) * (r : ℝ)) +
        ((p : ℝ) - (r : ℝ)) * (M - 10) := by ring
    have hspan_pos : 0 < M - 2 - (r : ℝ) := by dsimp only [M]; nlinarith
    have ha : 0 ≤ (p : ℝ) - (r : ℝ) := by linarith
    have hb : 0 ≤ M - 2 - (p : ℝ) := by dsimp only [M]; linarith
    have hend1 : 0 < 2 * M * ((r : ℝ) - 2) - (2 * (r : ℝ) - 1) * (r : ℝ) := by
      dsimp only [M]
      have : 2 * (2 * (r : ℝ) * ((r : ℝ) - 1)) * ((r : ℝ) - 2) - (2 * (r : ℝ) - 1) * (r : ℝ) =
          (r : ℝ) * (4 * ((r : ℝ) - 3) ^ 2 + 10 * ((r : ℝ) - 3) + 3) := by ring
      rw [this]; positivity
    have hend2 : 0 < M - 10 := by linarith
    have hprod_pos : 0 < (M - 2 - (r : ℝ)) * (2 * M * ((p : ℝ) - 2) - (2 * (p : ℝ) - 1) * (p : ℝ)) := by
      have ht_mid : 0 ≤ 2 * (M - 2 - (r : ℝ)) * ((p : ℝ) - (r : ℝ)) * (M - 2 - (p : ℝ)) := by positivity
      have ht_e : 0 < (M - 2 - (p : ℝ)) * (2 * M * ((r : ℝ) - 2) - (2 * (r : ℝ) - 1) * (r : ℝ)) +
          ((p : ℝ) - (r : ℝ)) * (M - 10) := by
        by_cases hpr : (p : ℝ) = (r : ℝ)
        · rw [hpr, sub_self, zero_mul, add_zero]
          exact mul_pos hspan_pos hend1
        · have ha_pos : 0 < (p : ℝ) - (r : ℝ) := lt_of_le_of_ne ha (Ne.symm (sub_ne_zero.mpr hpr))
          have h1 : 0 ≤ (M - 2 - (p : ℝ)) * (2 * M * ((r : ℝ) - 2) - (2 * (r : ℝ) - 1) * (r : ℝ)) :=
            mul_nonneg hb (le_of_lt hend1)
          have h2 : 0 < ((p : ℝ) - (r : ℝ)) * (M - 10) := mul_pos ha_pos hend2
          linarith
      linarith
    have hq_pos : 0 < 2 * M * ((p : ℝ) - 2) - (2 * (p : ℝ) - 1) * (p : ℝ) :=
      pos_of_mul_pos_right hprod_pos (le_of_lt hspan_pos)
    have h2M : 2 * M = 4 * (r : ℝ) * ((r : ℝ) - 1) := by dsimp only [M]; ring
    linarith

include disjGraph hDG in
/-- **General Non-Uniform `t = 1` Peeling Quadratic Band**:
For EVERY `r ≥ 3`, EVERY `n`, EVERY linear hypergraph `K` on `Fin n` with `∀ A ∈ K, r ≤ A.card`,
and EVERY nonempty pairwise-disjoint matching `M ⊆ K`, if
`K.card + 3 ≤ n + 2 * r * (r - 1) + M.card` (i.e., `|K| ≤ n + 2*r*(r - 1) + |M| - 3`),
then `K` is properly `n`-colorable! (Strictly beats `t = 0` for every matching of size `≥ 4`!) -/
theorem theorem_t1_quad_peel_aux {n r : ℕ} (K M : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card + 3 ≤ n + 2 * r * (r - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hn_cut : n ≤ 2 * r * r - r - 1
  · exact pair_color_of_n_le_cutoff_aux disjGraph hDG K hr hn_cut hsize hlin
  · have hn_ge : 2 * r * r - r ≤ n := by omega
    have hn_pos : 1 ≤ n := by
      have : r ≤ 2 * r * r := by nlinarith
      omega
    let K' := K \ M
    have hK'_card : K'.card ≤ n + 2 * r * (r - 1) - 3 := by
      rw [Finset.card_sdiff_of_subset hMK]; omega
    have hK'_le_2nm1 : K'.card ≤ 2 * (n - 1) := by
      have h1 : 2 * r * (r - 1) ≤ 2 * r * r - r - 1 := cutoff_arith_quad_le r hr
      omega
    have hno_viol : ∀ H ⊆ K', H.card + (disjGraph H).oddComponents.ncard ≤ 2 * (n - 1) := by
      intro H hHK'
      by_contra hgt
      have hviol : 2 * (n - 1) + 1 ≤ H.card + (disjGraph H).oddComponents.ncard := by omega
      have hHK : H ⊆ K := hHK'.trans Finset.sdiff_subset
      have hH_size : ∀ A ∈ H, r ≤ A.card := fun A hA => hsize A (hHK hA)
      have hH_lin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 :=
        fun A hA B hB hne => hlin A (hHK hA) B (hHK hB) hne
      obtain ⟨T, hTM⟩ := hMne
      have hstrict : ∃ T ∈ K, T ∉ H := ⟨T, hMK hTM, fun hTH => (Finset.mem_sdiff.mp (hHK' hTH)).2 hTM⟩
      by_cases hneg : ∃ C : (disjGraph H).ConnectedComponent,
          ∃ v : C.supp → ℝ, dotProduct v ((Matrix.of fun (A B : C.supp) => if A.1 = B.1 then (A.1.1.card : ℝ) - 1 else if (disjGraph H).Adj A.1 B.1 then -1 else 0) *ᵥ v) < 0
      · obtain ⟨Cstar, hv⟩ := hneg
        let V := {A : Finset (Fin n) // A ∈ H}
        let Comp := (disjGraph H).ConnectedComponent
        let k : ℕ := Fintype.card Cstar.supp
        let R : ℕ := H.card - k
        have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
        have hedge : ∀ A B : Cstar.supp, (disjGraph H).Adj A.1 B.1 →
            ((r : ℝ) - 1) ^ 2 ≤ ((A.1.1.card : ℝ) - 1) * ((B.1.1.card : ℝ) - 1) := by
          intro A B _
          have ha : (r : ℝ) ≤ (A.1.1.card : ℝ) := by exact_mod_cast hH_size A.1.1 A.1.2
          have hb : (r : ℝ) ≤ (B.1.1.card : ℝ) := by exact_mod_cast hH_size B.1.1 B.1.2
          nlinarith
        obtain ⟨hRlt, hdisc, _⟩ := caseA_spectral_ineq_rho disjGraph hDG H (by omega) hH_size hH_lin Cstar hv
          ((r : ℝ) - 1) hrm1_pos hedge
        change R < n at hRlt
        let p : ℕ := n - R
        have hp_pos : 1 ≤ p := by omega
        have hp_cast : (p : ℝ) = (n : ℝ) - (R : ℝ) := by
          dsimp only [p]; rw [Nat.cast_sub (le_of_lt hRlt)]
        change 4 * ((r : ℝ) - 1) * (((r : ℝ) - 1) + 1) * ((k : ℝ) - ((n : ℝ) - (R : ℝ)) - 1) ≤
          (k : ℝ) * ((n : ℝ) - (R : ℝ)) at hdisc
        have hdisc' : 4 * (r : ℝ) * ((r : ℝ) - 1) * ((k : ℝ) - (p : ℝ) - 1) ≤ (k : ℝ) * (p : ℝ) := by
          rw [← hp_cast] at hdisc; linarith
        have hk_ge_r1 : r + 1 ≤ k := neg_comp_card_ge_r_add_one disjGraph hDG H (by omega) hH_size Cstar hv
        -- k ≥ 2*p - 1 from parity + oddOther ≤ R
        have hk_le_H : k ≤ H.card := by
          have h1 : k = (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card := by
            refine Finset.card_bij (fun (e : Cstar.supp) _ => e.1)
              (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          rw [h1]
          calc (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card
              ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
            _ = H.card := by simp [V]
        have hodd_le : (disjGraph H).oddComponents.ncard ≤ 1 + R := by
          let Rfin : Finset V := Finset.univ.filter (fun A : V => A ∉ Cstar.supp)
          have hRfin_card : Rfin.card = R := by
            have hCfin : (Finset.univ.filter (fun A : V => A ∈ Cstar.supp)).card = k := by
              refine Finset.card_bij (fun A hA => (⟨A, (Finset.mem_filter.mp hA).2⟩ : Cstar.supp))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, e.2⟩, rfl⟩)
            have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
              (p := fun A : V => A ∈ Cstar.supp)
            have hV : (Finset.univ : Finset V).card = H.card := by simp [V]
            rw [hCfin, hV] at hpart
            have hReq : (Finset.univ.filter (fun A : V => ¬ A ∈ Cstar.supp)).card = Rfin.card := rfl
            rw [hReq] at hpart; omega
          let pick : Comp → V := fun C => C.nonempty_supp.choose
          have hpick_inj : Function.Injective pick := by
            intro D₁ D₂ hEq
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₁ (pick D₁)).mp D₁.nonempty_supp.choose_spec
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff D₂ (pick D₂)).mp D₂.nonempty_supp.choose_spec
            rw [← h1, ← h2, hEq]
          have himg : pick '' ((disjGraph H).oddComponents \ {Cstar}) ⊆ (Rfin : Set V) := by
            rintro _ ⟨C, hC, rfl⟩
            rw [Finset.mem_coe]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C (pick C)).mp C.nonempty_supp.choose_spec
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar (pick C)).mp hmem
            exact hC.2 (h1.symm.trans h2)
          have hother : ((disjGraph H).oddComponents \ {Cstar}).ncard ≤ Rfin.card := by
            calc ((disjGraph H).oddComponents \ {Cstar}).ncard
                = (pick '' ((disjGraph H).oddComponents \ {Cstar})).ncard :=
                  (Set.ncard_image_of_injective _ hpick_inj).symm
              _ ≤ (Rfin : Set V).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
              _ = Rfin.card := Set.ncard_coe_finset Rfin
          have hsub : (disjGraph H).oddComponents ⊆ insert Cstar ((disjGraph H).oddComponents \ {Cstar}) := by
            intro C hC; exact if hEq : C = Cstar then Or.inl hEq else Or.inr ⟨hC, hEq⟩
          have h1 : (disjGraph H).oddComponents.ncard ≤ ((disjGraph H).oddComponents \ {Cstar}).ncard + 1 :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
          omega
        have hev := card_add_oddComponents_even disjGraph H
        have hviol2 : 2 * (n - 1) + 2 ≤ H.card + (disjGraph H).oddComponents.ncard := by
          rcases hev with ⟨q, hq⟩; omega
        have hk_ge_2pm1 : 2 * p - 1 ≤ k := by omega
        have hp_ge := t1_caseA_p_lower r p k hr hp_pos hk_ge_r1 hk_ge_2pm1 hdisc'
        have hH_le_K' : H.card ≤ K'.card := Finset.card_le_card hHK'
        omega
      · push Not at hneg
        have hle := caseB_t1_bound_aux disjGraph hDG K H hr hsize hlin hHK hstrict hneg
        omega
    obtain ⟨L, R, hL, hR, hLi, hRi, hLR, hd⟩ := tutte_matching_or_violator_colors disjGraph hDG K' hK'_le_2nm1 hno_viol
    have hcol' := coloring_of_disjoint_matching_colors K' hK'_le_2nm1 L R hL hR hLi hRi hLR hd
    exact extend_coloring_by_matching hn_pos K M hMK hMdisj hcol'

end SpectralCore

theorem pair_color_of_n_le_cutoff {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : n ≤ 2 * r * r - r - 1)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  pair_color_of_n_le_cutoff_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hr hn hsize hlin

theorem pair_color_of_card_le_quad {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ n + 2 * r * (r - 1)) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  pair_color_of_card_le_quad_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hr hcard hsize hlin

theorem pair_color_of_card_le_linear_frac {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hratio : (3 * r - 2) * K.card ≤ (5 * r - 4) * n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  pair_color_of_card_le_linear_frac_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hr hratio hsize hlin

theorem theorem_u_uniform_pair_color {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_u_uniform_pair_color_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hr hunif hlin hcard

theorem theorem_ncs_pair_color {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK2n : K.card ≤ 2 * n)
    (hgap : 6 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * (2 * n - K.card) ^ 5) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_ncs_pair_color_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hr hsize hlin hK2n hgap

theorem theorem_u_one_matching_past_2n {n r : ℕ} (K M : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card ≤ 2 * n + M.card - 2) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_u_one_matching_past_2n_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K M hr hunif hlin hMK hMne hMdisj hcard

theorem theorem_u_2n_plus_1 {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcard : K.card ≤ 2 * n + 1) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_u_2n_plus_1_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hr hunif hlin hcard

theorem theorem_u_plus_peeling {n r T : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hunif : ∀ A ∈ K, A.card = r)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hC1 : 1 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) + 2 * T ≤ 2 * n)
    (hC2 : max ((n - 1) / (r - 1)) (r * r - r + 1) + T ≤ n)
    (hC3 : 2 * (r - 1) * T + (r - 1) * (2 * r * r - 1) < (r - 2) * n)
    (hcard : K.card ≤ 2 * n + T) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_u_plus_peeling_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K hr hunif hlin hC1 hC2 hC3 hcard

theorem theorem_t1_quad_peel {n r : ℕ} (K M : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hMK : M ⊆ K) (hMne : M.Nonempty)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hcard : K.card + 3 ≤ n + 2 * r * (r - 1) + M.card) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  theorem_t1_quad_peel_aux
    (fun _H => { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
                 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
                 loopless := ⟨fun _ h => h.1 rfl⟩ })
    (fun _ _ _ => Iff.rfl) K M hr hsize hlin hMK hMne hMdisj hcard

end E19Wave5

section

open Finset
open scoped Classical

namespace E19GroupPack

lemma biUnion_subset_K {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) :
    G.biUnion id ⊆ K := by
  intro A hA
  obtain ⟨g, hg, hAg⟩ := mem_biUnion.mp hA
  exact (hG1 g hg).1 hAg

lemma biUnion_card_eq_sum {n : ℕ} {G : Finset (Finset (Finset (Fin n)))}
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) :
    (G.biUnion id).card = ∑ g ∈ G, g.card :=
  card_biUnion fun g₁ hg₁ g₂ hg₂ hne => hG2 g₁ hg₁ g₂ hg₂ hne

lemma two_mul_card_le_biUnion {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) :
    2 * G.card ≤ (G.biUnion id).card := by
  rw [biUnion_card_eq_sum hG2]
  calc 2 * G.card = ∑ _g ∈ G, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ g ∈ G, g.card := sum_le_sum fun g hg => (hG1 g hg).2.1

lemma card_le_K_card {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) :
    G.card ≤ K.card := by
  have h1 := two_mul_card_le_biUnion hG1 hG2
  have h2 := card_le_card (biUnion_subset_K hG1)
  omega

lemma card_K_eq_U_add_G_add_saving {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) :
    K.card = (K \ G.biUnion id).card + G.card + ((G.biUnion id).card - G.card) := by
  have hsub := biUnion_subset_K hG1
  have h2 := two_mul_card_le_biUnion hG1 hG2
  have hsdiff := card_sdiff_of_subset hsub
  have hle := card_le_card hsub
  omega

lemma score_lt_of_saving_lt {n : ℕ} {K : Finset (Finset (Fin n))}
    {G G' : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hlt : (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card) :
    (K.card + 1) * ((G.biUnion id).card - G.card) + G.card <
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card := by
  have hle := card_le_K_card hG1 hG2
  have h1 : (K.card + 1) * (((G.biUnion id).card - G.card) + 1) ≤
      (K.card + 1) * ((G'.biUnion id).card - G'.card) :=
    Nat.mul_le_mul_left _ hlt
  rw [Nat.mul_succ] at h1
  omega

lemma color_of_packing {n : ℕ} (K : Finset (Finset (Fin n)))
    (G : Finset (Finset (Finset (Fin n))))
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hbound : (K \ G.biUnion id).card + G.card ≤ n) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  apply E19PairColor.color_of_groups K (fun g : G => g.val)
  · intro g A hA B hB hne
    exact (hG1 g.val g.property).2.2 A hA B hB hne
  · have hbi : (univ : Finset G).biUnion (fun g : G => g.val) = G.biUnion id := by
      ext A
      simp [mem_biUnion, Subtype.exists]
    rw [hbi, Fintype.card_coe]
    exact hbound

lemma exists_max_packing {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∃ G : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      ∀ G' : Finset (Finset (Finset (Fin n))),
        (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
        (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
        (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
          (K.card + 1) * ((G.biUnion id).card - G.card) + G.card := by
  let ok (H : Finset (Finset (Finset (Fin n)))) : Prop :=
    (∀ g ∈ H, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ H, ∀ g₂ ∈ H, g₁ ≠ g₂ → Disjoint g₁ g₂)
  let C := K.powerset.powerset.filter ok
  have hempty : (∅ : Finset (Finset (Finset (Fin n)))) ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    exact ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨G, hG, hmax⟩ := exists_max_image C (fun H => (K.card + 1) * ((H.biUnion id).card - H.card) + H.card) ⟨∅, hempty⟩
  obtain ⟨hG1, hG2⟩ := (mem_filter.mp hG).2
  refine ⟨G, hG1, hG2, fun G' hG'1 hG'2 => ?_⟩
  apply hmax G'
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hG'1, hG'2⟩
  intro g hg
  exact mem_powerset.mpr (hG'1 g hg).1

lemma add_group_saving_lt {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (M : Finset (Finset (Fin n))) (hMK : M ⊆ K) (hMcard : 2 ≤ M.card)
    (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hMfresh : Disjoint M (G.biUnion id)) :
    (∀ g ∈ insert M G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ insert M G, ∀ g₂ ∈ insert M G, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (G.biUnion id).card - G.card < ((insert M G).biUnion id).card - (insert M G).card := by
  have hMnot : M ∉ G := by
    intro hM
    obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < M.card)
    exact disjoint_left.mp hMfresh hA (mem_biUnion.mpr ⟨M, hM, hA⟩)
  have hdisjG : ∀ g ∈ G, Disjoint M g := fun g hg =>
    disjoint_left.mpr fun A hAM hAg =>
      disjoint_left.mp hMfresh hAM (mem_biUnion.mpr ⟨g, hg, hAg⟩)
  have hP1 : ∀ g ∈ insert M G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact ⟨hMK, hMcard, hMdisj⟩
    · exact hG1 g hg
  have hP2 : ∀ g₁ ∈ insert M G, ∀ g₂ ∈ insert M G, g₁ ≠ g₂ → Disjoint g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂ hne
    rcases mem_insert.mp hg₁ with h1 | hg₁' <;> rcases mem_insert.mp hg₂ with h2 | hg₂'
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1]; exact hdisjG g₂ hg₂'
    · rw [h2]; exact (hdisjG g₁ hg₁').symm
    · exact hG2 g₁ hg₁' g₂ hg₂' hne
  refine ⟨hP1, hP2, ?_⟩
  have h1 := biUnion_card_eq_sum hG2
  have h2 := biUnion_card_eq_sum hP2
  rw [sum_insert hMnot] at h2
  have h3 := card_insert_of_notMem hMnot
  have h4 := two_mul_card_le_biUnion hG1 hG2
  omega

lemma absorb_saving_lt {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    {g : Finset (Finset (Fin n))} (hg : g ∈ G)
    {x : Finset (Fin n)} (hxU : x ∈ K \ G.biUnion id)
    (hdis : ∀ A ∈ g, Disjoint A x) :
    let G' := insert (insert x g) (G.erase g)
    (∀ h ∈ G', h ⊆ K ∧ 2 ≤ h.card ∧ ∀ A ∈ h, ∀ B ∈ h, A ≠ B → Disjoint A B) ∧
    (∀ h₁ ∈ G', ∀ h₂ ∈ G', h₁ ≠ h₂ → Disjoint h₁ h₂) ∧
    (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card := by
  intro G'
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hxU
  have hxnotg : x ∉ g := fun hx => hxnot (mem_biUnion.mpr ⟨g, hg, hx⟩)
  have hxg_not : insert x g ∉ G.erase g := by
    intro hm
    exact hxnot (mem_biUnion.mpr ⟨insert x g, mem_of_mem_erase hm, mem_insert_self x g⟩)
  have hdisj_other : ∀ h ∈ G.erase g, Disjoint (insert x g) h := by
    intro h hh
    obtain ⟨hne, hhG⟩ := mem_erase.mp hh
    refine disjoint_left.mpr fun A hA1 hA2 => ?_
    rcases mem_insert.mp hA1 with rfl | hAg
    · exact hxnot (mem_biUnion.mpr ⟨h, hhG, hA2⟩)
    · exact disjoint_left.mp (hG2 g hg h hhG hne.symm) hAg hA2
  have hP1 : ∀ h ∈ G', h ⊆ K ∧ 2 ≤ h.card ∧ ∀ A ∈ h, ∀ B ∈ h, A ≠ B → Disjoint A B := by
    intro h hh
    rcases mem_insert.mp hh with rfl | hh
    · refine ⟨insert_subset hxK (hG1 g hg).1, ?_, ?_⟩
      · rw [card_insert_of_notMem hxnotg]; have := (hG1 g hg).2.1; omega
      · intro A hA B hB hne
        rcases mem_insert.mp hA with h1 | hA' <;> rcases mem_insert.mp hB with h2 | hB'
        · exact (hne (h1.trans h2.symm)).elim
        · rw [h1]; exact (hdis B hB').symm
        · rw [h2]; exact hdis A hA'
        · exact (hG1 g hg).2.2 A hA' B hB' hne
    · exact hG1 h (mem_of_mem_erase hh)
  have hP2 : ∀ h₁ ∈ G', ∀ h₂ ∈ G', h₁ ≠ h₂ → Disjoint h₁ h₂ := by
    intro h₁ hh₁ h₂ hh₂ hne
    rcases mem_insert.mp hh₁ with h1 | hh₁' <;> rcases mem_insert.mp hh₂ with h2 | hh₂'
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1]; exact hdisj_other h₂ hh₂'
    · rw [h2]; exact (hdisj_other h₁ hh₁').symm
    · exact hG2 h₁ (mem_of_mem_erase hh₁') h₂ (mem_of_mem_erase hh₂') hne
  refine ⟨hP1, hP2, ?_⟩
  have h1 := biUnion_card_eq_sum hG2
  have h2 := biUnion_card_eq_sum hP2
  have hcardG' : G'.card = G.card := by
    dsimp [G']; rw [card_insert_of_notMem hxg_not, card_erase_add_one hg]
  have hsum : (∑ h ∈ G', h.card) = (∑ h ∈ G, h.card) + 1 := by
    dsimp [G']
    rw [sum_insert hxg_not, card_insert_of_notMem hxnotg]
    have hadd := add_sum_erase G (fun h => h.card) hg
    omega
  have h4 := two_mul_card_le_biUnion hG1 hG2
  omega

lemma replace_groups {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (old new : Finset (Finset (Finset (Fin n))))
    (hold : old ⊆ G)
    (hnew1 : ∀ g ∈ new, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hnew2 : ∀ g₁ ∈ new, ∀ g₂ ∈ new, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hsep : ∀ g ∈ new, ∀ h ∈ G \ old, Disjoint g h) :
    let G' := new ∪ (G \ old)
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (G'.biUnion id).card + (old.biUnion id).card = (G.biUnion id).card + (new.biUnion id).card ∧
    G'.card + old.card = G.card + new.card := by
  intro G'
  have hdisj : Disjoint new (G \ old) := by
    refine disjoint_left.mpr fun g hg1 hg2 => ?_
    have hge : g = ∅ := disjoint_self.mp (hsep g hg1 g hg2)
    have hc := (hnew1 g hg1).2.1
    rw [hge, card_empty] at hc
    omega
  have hP1 : ∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B := by
    intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact hnew1 g hg
    · exact hG1 g (mem_sdiff.mp hg).1
  have hP2 : ∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂ hne
    rcases mem_union.mp hg₁ with hg₁ | hg₁ <;> rcases mem_union.mp hg₂ with hg₂ | hg₂
    · exact hnew2 g₁ hg₁ g₂ hg₂ hne
    · exact hsep g₁ hg₁ g₂ hg₂
    · exact (hsep g₂ hg₂ g₁ hg₁).symm
    · exact hG2 g₁ (mem_sdiff.mp hg₁).1 g₂ (mem_sdiff.mp hg₂).1 hne
  have hold2 : ∀ g₁ ∈ old, ∀ g₂ ∈ old, g₁ ≠ g₂ → Disjoint g₁ g₂ :=
    fun a ha b hb => hG2 a (hold ha) b (hold hb)
  have hrem2 : ∀ g₁ ∈ G \ old, ∀ g₂ ∈ G \ old, g₁ ≠ g₂ → Disjoint g₁ g₂ :=
    fun a ha b hb => hG2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  have hGsplit : (G.biUnion id).card = (old.biUnion id).card + ((G \ old).biUnion id).card := by
    rw [biUnion_card_eq_sum hG2, biUnion_card_eq_sum hold2, biUnion_card_eq_sum hrem2]
    have hs := sum_sdiff (f := fun g : Finset (Finset (Fin n)) => g.card) hold
    omega
  have hG'split : (G'.biUnion id).card = (new.biUnion id).card + ((G \ old).biUnion id).card := by
    have h1 := biUnion_card_eq_sum hP2
    dsimp [G'] at h1 ⊢
    rw [h1, sum_union hdisj, biUnion_card_eq_sum hnew2, biUnion_card_eq_sum hrem2]
  have hcard : G'.card + old.card = G.card + new.card := by
    dsimp [G']
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hold]
    have := card_le_card hold
    omega
  exact ⟨hP1, hP2, by omega, hcard⟩

set_option maxHeartbeats 400000 in
lemma no_double_split {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {g : Finset (Finset (Fin n))} (hg : g ∈ G)
    {A B x y : Finset (Fin n)} (hA : A ∈ g) (hB : B ∈ g) (hAB : A ≠ B)
    (hxU : x ∈ K \ G.biUnion id) (hyU : y ∈ K \ G.biUnion id) (hxy : x ≠ y)
    (hAx : Disjoint A x) (hBy : Disjoint B y) : False := by
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hxU
  obtain ⟨hyK, hynot⟩ := mem_sdiff.mp hyU
  have hAK : A ∈ K := (hG1 g hg).1 hA
  have hBK : B ∈ K := (hG1 g hg).1 hB
  have hAxne : A ≠ x := fun h => hxnot (mem_biUnion.mpr ⟨g, hg, h ▸ hA⟩)
  have hByne : B ≠ y := fun h => hynot (mem_biUnion.mpr ⟨g, hg, h ▸ hB⟩)
  have hAyne : A ≠ y := fun h => hynot (mem_biUnion.mpr ⟨g, hg, h ▸ hA⟩)
  have hBxne : B ≠ x := fun h => hxnot (mem_biUnion.mpr ⟨g, hg, h ▸ hB⟩)
  let p₁ : Finset (Finset (Fin n)) := {A, x}
  let p₂ : Finset (Finset (Fin n)) := {B, y}
  have hp1_card : p₁.card = 2 := card_pair hAxne
  have hp2_card : p₂.card = 2 := card_pair hByne
  have hp12 : Disjoint p₁ p₂ := by
    simp only [p₁, p₂, disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    exact ⟨⟨hAB, hAyne⟩, ⟨Ne.symm hBxne, hxy⟩⟩
  have hp12_ne : p₁ ≠ p₂ := fun h => by
    have he : p₂ = ∅ := disjoint_self.mp (h ▸ hp12); rw [he, card_empty] at hp2_card; omega
  have hp1_val : p₁ ⊆ K ∧ 2 ≤ p₁.card ∧ ∀ X ∈ p₁, ∀ Y ∈ p₁, X ≠ Y → Disjoint X Y := by
    refine ⟨insert_subset hAK (singleton_subset_iff.mpr hxK), by omega, fun X hX Y hY hne => ?_⟩
    simp only [p₁, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hne rfl).elim
    · exact hAx
    · exact hAx.symm
    · exact (hne rfl).elim
  have hp2_val : p₂ ⊆ K ∧ 2 ≤ p₂.card ∧ ∀ X ∈ p₂, ∀ Y ∈ p₂, X ≠ Y → Disjoint X Y := by
    refine ⟨insert_subset hBK (singleton_subset_iff.mpr hyK), by omega, fun X hX Y hY hne => ?_⟩
    simp only [p₂, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hne rfl).elim
    · exact hBy
    · exact hBy.symm
    · exact (hne rfl).elim
  have hp_sep : ∀ p, (p = p₁ ∨ p = p₂) → ∀ h ∈ G \ {g}, Disjoint p h := by
    intro p hp h hh
    obtain ⟨hhG, hhg⟩ := mem_sdiff.mp hh
    have hne : g ≠ h := fun eq => hhg (mem_singleton.mpr eq.symm)
    refine disjoint_left.mpr fun Z hZp hZh => ?_
    rcases hp with rfl | rfl
    · rcases mem_insert.mp hZp with rfl | hZx
      · exact disjoint_left.mp (hG2 g hg h hhG hne) hA hZh
      · rw [mem_singleton.mp hZx] at hZh; exact hxnot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
    · rcases mem_insert.mp hZp with rfl | hZy
      · exact disjoint_left.mp (hG2 g hg h hhG hne) hB hZh
      · rw [mem_singleton.mp hZy] at hZh; exact hynot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
  let rem := (g.erase A).erase B
  have hrem_card : rem.card = g.card - 2 := by
    have hB' : B ∈ g.erase A := mem_erase.mpr ⟨hAB.symm, hB⟩
    rw [card_erase_of_mem hB', card_erase_of_mem hA]; omega
  have hrem_sub : rem ⊆ g := (erase_subset B _).trans (erase_subset A g)
  have hrem_p1 : Disjoint rem p₁ := by
    refine disjoint_left.mpr fun Z hZr hZp => ?_
    simp only [p₁, mem_insert, mem_singleton] at hZp
    rcases hZp with rfl | rfl
    · exact (mem_erase.mp (mem_of_mem_erase hZr)).1 rfl
    · exact hxnot (mem_biUnion.mpr ⟨g, hg, hrem_sub hZr⟩)
  have hrem_p2 : Disjoint rem p₂ := by
    refine disjoint_left.mpr fun Z hZr hZp => ?_
    simp only [p₂, mem_insert, mem_singleton] at hZp
    rcases hZp with rfl | rfl
    · exact (mem_erase.mp hZr).1 rfl
    · exact hynot (mem_biUnion.mpr ⟨g, hg, hrem_sub hZr⟩)
  by_cases hsmall : g.card ≤ 3
  · let new : Finset (Finset (Finset (Fin n))) := {p₁, p₂}
    have hnew1 : ∀ p ∈ new, p ⊆ K ∧ 2 ≤ p.card ∧ ∀ X ∈ p, ∀ Y ∈ p, X ≠ Y → Disjoint X Y := by
      intro p hp; rcases mem_insert.mp hp with rfl | hp
      · exact hp1_val
      · rw [mem_singleton.mp hp]; exact hp2_val
    have hnew2 : ∀ q₁ ∈ new, ∀ q₂ ∈ new, q₁ ≠ q₂ → Disjoint q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂ hne
      simp only [new, mem_insert, mem_singleton] at hq₁ hq₂
      rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact hp12
      · exact hp12.symm
      · exact (hne rfl).elim
    have hrep := replace_groups hG1 hG2 {g} new (singleton_subset_iff.mpr hg) hnew1 hnew2
      (fun p hp => hp_sep p (by simpa [new] using hp))
    have hnew_card : new.card = 2 := card_pair hp12_ne
    have hnew_bi : (new.biUnion id).card = 4 := by
      rw [biUnion_card_eq_sum hnew2]; dsimp [new]; rw [sum_pair hp12_ne, hp1_card, hp2_card]
    have hold_bi : (({g} : Finset (Finset (Finset (Fin n)))).biUnion id).card = g.card := by simp
    have hG2b := two_mul_card_le_biUnion hG1 hG2
    have hG'2b := two_mul_card_le_biUnion hrep.1 hrep.2.1
    have hle := hmax _ hrep.1 hrep.2.1
    have hg2 := (hG1 g hg).2.1
    have hbiEq := hrep.2.2.1
    have hcEq := hrep.2.2.2
    rw [hnew_bi, hold_bi] at hbiEq
    rw [hnew_card, card_singleton] at hcEq
    by_cases h2 : g.card = 2
    · have hsav : (G.biUnion id).card - G.card < ((new ∪ G \ {g}).biUnion id).card - (new ∪ G \ {g}).card := by omega
      have hsc := score_lt_of_saving_lt hG1 hG2 hsav
      omega
    · have h3 : g.card = 3 := by omega
      have hsav : (G.biUnion id).card - G.card = ((new ∪ G \ {g}).biUnion id).card - (new ∪ G \ {g}).card := by omega
      rw [hsav] at hle
      omega
  · have hrem2 : 2 ≤ rem.card := by omega
    have hrem_ne1 : rem ≠ p₁ := fun h => by
      have he : p₁ = ∅ := disjoint_self.mp (h ▸ hrem_p1); rw [he, card_empty] at hp1_card; omega
    have hrem_ne2 : rem ≠ p₂ := fun h => by
      have he : p₂ = ∅ := disjoint_self.mp (h ▸ hrem_p2); rw [he, card_empty] at hp2_card; omega
    let new : Finset (Finset (Finset (Fin n))) := {rem, p₁, p₂}
    have hrem_val : rem ⊆ K ∧ 2 ≤ rem.card ∧ ∀ X ∈ rem, ∀ Y ∈ rem, X ≠ Y → Disjoint X Y :=
      ⟨hrem_sub.trans (hG1 g hg).1, hrem2, fun X hX Y hY hne =>
        (hG1 g hg).2.2 X (hrem_sub hX) Y (hrem_sub hY) hne⟩
    have hnew1 : ∀ p ∈ new, p ⊆ K ∧ 2 ≤ p.card ∧ ∀ X ∈ p, ∀ Y ∈ p, X ≠ Y → Disjoint X Y := by
      intro p hp; simp only [new, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hrem_val
      · exact hp1_val
      · exact hp2_val
    have hnew2 : ∀ q₁ ∈ new, ∀ q₂ ∈ new, q₁ ≠ q₂ → Disjoint q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂ hne; simp only [new, mem_insert, mem_singleton] at hq₁ hq₂
      rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hrem_p1
      · exact hrem_p2
      · exact hrem_p1.symm
      · exact (hne rfl).elim
      · exact hp12
      · exact hrem_p2.symm
      · exact hp12.symm
      · exact (hne rfl).elim
    have hsep_new : ∀ p ∈ new, ∀ h ∈ G \ {g}, Disjoint p h := by
      intro p hp h hh; simp only [new, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · obtain ⟨hhG, hhg⟩ := mem_sdiff.mp hh
        have hne : g ≠ h := fun eq => hhg (mem_singleton.mpr eq.symm)
        exact disjoint_left.mpr fun Z hZr hZh => disjoint_left.mp (hG2 g hg h hhG hne) (hrem_sub hZr) hZh
      · exact hp_sep p₁ (Or.inl rfl) h hh
      · exact hp_sep p₂ (Or.inr rfl) h hh
    have hrep := replace_groups hG1 hG2 {g} new (singleton_subset_iff.mpr hg) hnew1 hnew2 hsep_new
    have hnew_card : new.card = 3 := by
      dsimp [new]; rw [card_insert_of_notMem (by simp [hrem_ne1, hrem_ne2]), card_pair hp12_ne]
    have hnew_bi : (new.biUnion id).card = g.card + 2 := by
      rw [biUnion_card_eq_sum hnew2]; dsimp [new]
      rw [sum_insert (by simp [hrem_ne1, hrem_ne2]), sum_pair hp12_ne, hp1_card, hp2_card, hrem_card]
      omega
    have hold_bi : (({g} : Finset (Finset (Finset (Fin n)))).biUnion id).card = g.card := by simp
    have hG2b := two_mul_card_le_biUnion hG1 hG2
    have hG'2b := two_mul_card_le_biUnion hrep.1 hrep.2.1
    have hle := hmax _ hrep.1 hrep.2.1
    have hbiEq := hrep.2.2.1
    have hcEq := hrep.2.2.2
    rw [hnew_bi, hold_bi] at hbiEq
    rw [hnew_card, card_singleton] at hcEq
    have hsav : (G.biUnion id).card - G.card = ((new ∪ G \ {g}).biUnion id).card - (new ∪ G \ {g}).card := by omega
    rw [hsav] at hle
    omega

theorem safe_end_exists {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {g : Finset (Finset (Fin n))} (hg : g ∈ G) :
    ∃ L ∈ g, ∀ x ∈ K \ G.biUnion id, ¬ Disjoint L x := by
  by_contra! hall
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by have := (hG1 g hg).2.1; omega : 0 < g.card)
  obtain ⟨x₀, hx₀U, hA₀x₀⟩ := hall A₀ hA₀
  have hsame : ∀ B ∈ g, Disjoint B x₀ := by
    intro B hB
    by_cases hBA : B = A₀
    · exact hBA ▸ hA₀x₀
    · obtain ⟨y, hyU, hBy⟩ := hall B hB
      by_cases hyx : y = x₀
      · exact hyx ▸ hBy
      · exact (no_double_split hG1 hG2 hmax hg hA₀ hB (Ne.symm hBA) hx₀U hyU (Ne.symm hyx) hA₀x₀ hBy).elim
  obtain ⟨hP1, hP2, hsav'⟩ := absorb_saving_lt hG1 hG2 hg hx₀U hsame
  exact (hmax _ hP1 hP2).not_gt (score_lt_of_saving_lt hG1 hG2 hsav')

theorem U_intersecting {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {x y : Finset (Fin n)} (hx : x ∈ K \ G.biUnion id) (hy : y ∈ K \ G.biUnion id) (hxy : x ≠ y) :
    ¬ Disjoint x y := by
  intro hdis
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hx
  obtain ⟨hyK, hynot⟩ := mem_sdiff.mp hy
  have hfresh : Disjoint ({x, y} : Finset (Finset (Fin n))) (G.biUnion id) := by
    simp only [disjoint_insert_left, disjoint_singleton_left]
    exact ⟨hxnot, hynot⟩
  obtain ⟨hP1, hP2, hsav'⟩ := add_group_saving_lt hG1 hG2 {x, y}
    (insert_subset hxK (singleton_subset_iff.mpr hyK)) (by rw [card_pair hxy])
    (fun A hA B hB hne => by
      simp only [mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hne rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hne rfl).elim)
    hfresh
  exact (hmax _ hP1 hP2).not_gt (score_lt_of_saving_lt hG1 hG2 hsav')

set_option maxHeartbeats 400000 in
theorem no_augment5 {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {g₁ g₂ : Finset (Finset (Fin n))} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (hgne : g₁ ≠ g₂)
    {L₁ L₂ x y : Finset (Fin n)} (hL₁ : L₁ ∈ g₁) (hL₂ : L₂ ∈ g₂)
    (hxU : x ∈ K \ G.biUnion id) (hyU : y ∈ K \ G.biUnion id) (hxy : x ≠ y)
    (hLdis : Disjoint L₁ L₂)
    (hxR₁ : ∀ A ∈ g₁.erase L₁, Disjoint x A)
    (hyR₂ : ∀ B ∈ g₂.erase L₂, Disjoint y B) : False := by
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hxU
  obtain ⟨hyK, hynot⟩ := mem_sdiff.mp hyU
  have hL₁K : L₁ ∈ K := (hG1 g₁ hg₁).1 hL₁
  have hL₂K : L₂ ∈ K := (hG1 g₂ hg₂).1 hL₂
  have hLne : L₁ ≠ L₂ := fun h => disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) hL₁ (h ▸ hL₂)
  let R₁ := g₁.erase L₁
  let R₂ := g₂.erase L₂
  let q₀ : Finset (Finset (Fin n)) := {L₁, L₂}
  let q₁ : Finset (Finset (Fin n)) := insert x R₁
  let q₂ : Finset (Finset (Fin n)) := insert y R₂
  have hxR1not : x ∉ R₁ := fun h => hxnot (mem_biUnion.mpr ⟨g₁, hg₁, mem_of_mem_erase h⟩)
  have hyR2not : y ∉ R₂ := fun h => hynot (mem_biUnion.mpr ⟨g₂, hg₂, mem_of_mem_erase h⟩)
  have hq0_card : q₀.card = 2 := card_pair hLne
  have hq1_card : q₁.card = g₁.card := by
    dsimp [q₁, R₁]; rw [card_insert_of_notMem hxR1not, card_erase_add_one hL₁]
  have hq2_card : q₂.card = g₂.card := by
    dsimp [q₂, R₂]; rw [card_insert_of_notMem hyR2not, card_erase_add_one hL₂]
  have hq01 : Disjoint q₀ q₁ := by
    refine disjoint_left.mpr fun Z hZ0 hZ1 => ?_
    simp only [q₀, mem_insert, mem_singleton] at hZ0
    rcases mem_insert.mp hZ1 with rfl | hZR1
    · rcases hZ0 with rfl | rfl
      · exact hxnot (mem_biUnion.mpr ⟨g₁, hg₁, hL₁⟩)
      · exact hxnot (mem_biUnion.mpr ⟨g₂, hg₂, hL₂⟩)
    · rcases hZ0 with rfl | rfl
      · exact (mem_erase.mp hZR1).1 rfl
      · exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) (mem_of_mem_erase hZR1) hL₂
  have hq02 : Disjoint q₀ q₂ := by
    refine disjoint_left.mpr fun Z hZ0 hZ2 => ?_
    simp only [q₀, mem_insert, mem_singleton] at hZ0
    rcases mem_insert.mp hZ2 with rfl | hZR2
    · rcases hZ0 with rfl | rfl
      · exact hynot (mem_biUnion.mpr ⟨g₁, hg₁, hL₁⟩)
      · exact hynot (mem_biUnion.mpr ⟨g₂, hg₂, hL₂⟩)
    · rcases hZ0 with rfl | rfl
      · exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) hL₁ (mem_of_mem_erase hZR2)
      · exact (mem_erase.mp hZR2).1 rfl
  have hq12 : Disjoint q₁ q₂ := by
    refine disjoint_left.mpr fun Z hZ1 hZ2 => ?_
    rcases mem_insert.mp hZ1 with rfl | hZ1 <;> rcases mem_insert.mp hZ2 with rfl | hZ2
    · exact hxy rfl
    · exact hxnot (mem_biUnion.mpr ⟨g₂, hg₂, mem_of_mem_erase hZ2⟩)
    · exact hynot (mem_biUnion.mpr ⟨g₁, hg₁, mem_of_mem_erase hZ1⟩)
    · exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) (mem_of_mem_erase hZ1) (mem_of_mem_erase hZ2)
  have hne01 : q₀ ≠ q₁ := fun h => by
    have he : q₀ = ∅ := disjoint_self.mp (h.symm ▸ hq01); rw [he, card_empty] at hq0_card; omega
  have hne02 : q₀ ≠ q₂ := fun h => by
    have he : q₀ = ∅ := disjoint_self.mp (h.symm ▸ hq02); rw [he, card_empty] at hq0_card; omega
  have hne12 : q₁ ≠ q₂ := fun h => by
    have he : q₁ = ∅ := disjoint_self.mp (h.symm ▸ hq12); have := (hG1 g₁ hg₁).2.1; rw [he, card_empty] at hq1_card; omega
  have hq0_val : q₀ ⊆ K ∧ 2 ≤ q₀.card ∧ ∀ A ∈ q₀, ∀ B ∈ q₀, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hL₁K (singleton_subset_iff.mpr hL₂K), by omega, fun A hA B hB hne => ?_⟩
    simp only [q₀, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hne rfl).elim
    · exact hLdis
    · exact hLdis.symm
    · exact (hne rfl).elim
  have hq1_val : q₁ ⊆ K ∧ 2 ≤ q₁.card ∧ ∀ A ∈ q₁, ∀ B ∈ q₁, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hxK ((erase_subset L₁ g₁).trans (hG1 g₁ hg₁).1),
      by rw [hq1_card]; exact (hG1 g₁ hg₁).2.1, fun A hA B hB hne => ?_⟩
    rcases mem_insert.mp hA with h1 | hA' <;> rcases mem_insert.mp hB with h2 | hB'
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1]; exact hxR₁ B hB'
    · rw [h2]; exact (hxR₁ A hA').symm
    · exact (hG1 g₁ hg₁).2.2 A (mem_of_mem_erase hA') B (mem_of_mem_erase hB') hne
  have hq2_val : q₂ ⊆ K ∧ 2 ≤ q₂.card ∧ ∀ A ∈ q₂, ∀ B ∈ q₂, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hyK ((erase_subset L₂ g₂).trans (hG1 g₂ hg₂).1),
      by rw [hq2_card]; exact (hG1 g₂ hg₂).2.1, fun A hA B hB hne => ?_⟩
    rcases mem_insert.mp hA with h1 | hA' <;> rcases mem_insert.mp hB with h2 | hB'
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1]; exact hyR₂ B hB'
    · rw [h2]; exact (hyR₂ A hA').symm
    · exact (hG1 g₂ hg₂).2.2 A (mem_of_mem_erase hA') B (mem_of_mem_erase hB') hne
  let old : Finset (Finset (Finset (Fin n))) := {g₁, g₂}
  let new : Finset (Finset (Finset (Fin n))) := {q₀, q₁, q₂}
  have hnew1 : ∀ q ∈ new, q ⊆ K ∧ 2 ≤ q.card ∧ ∀ A ∈ q, ∀ B ∈ q, A ≠ B → Disjoint A B := by
    intro q hq; simp only [new, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hq0_val
    · exact hq1_val
    · exact hq2_val
  have hnew2 : ∀ a ∈ new, ∀ b ∈ new, a ≠ b → Disjoint a b := by
    intro a ha b hb hne; simp only [new, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hq01
    · exact hq02
    · exact hq01.symm
    · exact (hne rfl).elim
    · exact hq12
    · exact hq02.symm
    · exact hq12.symm
    · exact (hne rfl).elim
  have hold_sub : old ⊆ G := insert_subset hg₁ (singleton_subset_iff.mpr hg₂)
  have hsep : ∀ q ∈ new, ∀ h ∈ G \ old, Disjoint q h := by
    intro q hq h hh
    obtain ⟨hhG, hhold⟩ := mem_sdiff.mp hh
    have hne1 : g₁ ≠ h := fun eq => hhold (by simp [old, eq])
    have hne2 : g₂ ≠ h := fun eq => hhold (by simp [old, eq])
    simp only [new, mem_insert, mem_singleton] at hq
    refine disjoint_left.mpr fun Z hZq hZh => ?_
    rcases hq with rfl | rfl | rfl
    · simp only [q₀, mem_insert, mem_singleton] at hZq
      rcases hZq with rfl | rfl
      · exact disjoint_left.mp (hG2 g₁ hg₁ h hhG hne1) hL₁ hZh
      · exact disjoint_left.mp (hG2 g₂ hg₂ h hhG hne2) hL₂ hZh
    · rcases mem_insert.mp hZq with rfl | hZq
      · exact hxnot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
      · exact disjoint_left.mp (hG2 g₁ hg₁ h hhG hne1) (mem_of_mem_erase hZq) hZh
    · rcases mem_insert.mp hZq with rfl | hZq
      · exact hynot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
      · exact disjoint_left.mp (hG2 g₂ hg₂ h hhG hne2) (mem_of_mem_erase hZq) hZh
  have hrep := replace_groups hG1 hG2 old new hold_sub hnew1 hnew2 hsep
  have hold2 : ∀ a ∈ old, ∀ b ∈ old, a ≠ b → Disjoint a b :=
    fun a ha b hb => hG2 a (hold_sub ha) b (hold_sub hb)
  have hold_bi : (old.biUnion id).card = g₁.card + g₂.card := by
    rw [biUnion_card_eq_sum hold2]; dsimp [old]; rw [sum_pair hgne]
  have hnew_bi : (new.biUnion id).card = 2 + g₁.card + g₂.card := by
    rw [biUnion_card_eq_sum hnew2]; dsimp [new]
    rw [sum_insert (by simp [hne01, hne02]), sum_pair hne12, hq0_card, hq1_card, hq2_card]
    omega
  have hold_card : old.card = 2 := card_pair hgne
  have hnew_card : new.card = 3 := by
    dsimp [new]; rw [card_insert_of_notMem (by simp [hne01, hne02]), card_pair hne12]
  have hG2b := two_mul_card_le_biUnion hG1 hG2
  have hG'2b := two_mul_card_le_biUnion hrep.1 hrep.2.1
  have hbiEq := hrep.2.2.1
  have hcEq := hrep.2.2.2
  rw [hold_bi, hnew_bi] at hbiEq
  rw [hold_card, hnew_card] at hcEq
  have hsav : (G.biUnion id).card - G.card < ((new ∪ G \ old).biUnion id).card - (new ∪ G \ old).card := by omega
  exact (hmax _ hrep.1 hrep.2.1).not_gt (score_lt_of_saving_lt hG1 hG2 hsav)

set_option maxHeartbeats 400000 in
theorem no_merge_remainders {n : ℕ} {K : Finset (Finset (Fin n))}
    {G : Finset (Finset (Finset (Fin n)))}
    (hG1 : ∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B)
    (hG2 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂)
    (hmax : ∀ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
      (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
        (K.card + 1) * ((G.biUnion id).card - G.card) + G.card)
    {g₁ g₂ : Finset (Finset (Fin n))} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (hgne : g₁ ≠ g₂)
    {L₁ L₂ x : Finset (Fin n)} (hL₁ : L₁ ∈ g₁) (hL₂ : L₂ ∈ g₂)
    (hxU : x ∈ K \ G.biUnion id) (hLdis : Disjoint L₁ L₂)
    (hxR₁ : ∀ A ∈ g₁.erase L₁, Disjoint x A)
    (hxR₂ : ∀ B ∈ g₂.erase L₂, Disjoint x B) :
    ∃ A ∈ g₁.erase L₁, ∃ B ∈ g₂.erase L₂, ¬ Disjoint A B := by
  by_contra! hdisR
  obtain ⟨hxK, hxnot⟩ := mem_sdiff.mp hxU
  have hL₁K : L₁ ∈ K := (hG1 g₁ hg₁).1 hL₁
  have hL₂K : L₂ ∈ K := (hG1 g₂ hg₂).1 hL₂
  have hLne : L₁ ≠ L₂ := fun h => disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) hL₁ (h ▸ hL₂)
  let R₁ := g₁.erase L₁
  let R₂ := g₂.erase L₂
  let q₀ : Finset (Finset (Fin n)) := {L₁, L₂}
  let q₁ : Finset (Finset (Fin n)) := insert x (R₁ ∪ R₂)
  have hR12 : Disjoint R₁ R₂ :=
    disjoint_left.mpr fun Z h1 h2 =>
      disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) (mem_of_mem_erase h1) (mem_of_mem_erase h2)
  have hxnotR : x ∉ R₁ ∪ R₂ := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hxnot (mem_biUnion.mpr ⟨g₁, hg₁, mem_of_mem_erase h⟩)
    · exact hxnot (mem_biUnion.mpr ⟨g₂, hg₂, mem_of_mem_erase h⟩)
  have hq0_card : q₀.card = 2 := card_pair hLne
  have hq1_card : q₁.card = g₁.card + g₂.card - 1 := by
    dsimp [q₁, R₁, R₂]
    rw [card_insert_of_notMem hxnotR, card_union_of_disjoint hR12,
      card_erase_of_mem hL₁, card_erase_of_mem hL₂]
    have := (hG1 g₁ hg₁).2.1; have := (hG1 g₂ hg₂).2.1; omega
  have hq01 : Disjoint q₀ q₁ := by
    refine disjoint_left.mpr fun Z hZ0 hZ1 => ?_
    simp only [q₀, mem_insert, mem_singleton] at hZ0
    rcases mem_insert.mp hZ1 with rfl | hZ1
    · rcases hZ0 with rfl | rfl
      · exact hxnot (mem_biUnion.mpr ⟨g₁, hg₁, hL₁⟩)
      · exact hxnot (mem_biUnion.mpr ⟨g₂, hg₂, hL₂⟩)
    · rcases mem_union.mp hZ1 with hZ1' | hZ1' <;> rcases hZ0 with h0 | h0
      · rw [h0] at hZ1'; exact (mem_erase.mp hZ1').1 rfl
      · rw [h0] at hZ1'; exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) (mem_of_mem_erase hZ1') hL₂
      · rw [h0] at hZ1'; exact disjoint_left.mp (hG2 g₁ hg₁ g₂ hg₂ hgne) hL₁ (mem_of_mem_erase hZ1')
      · rw [h0] at hZ1'; exact (mem_erase.mp hZ1').1 rfl
  have hne01 : q₀ ≠ q₁ := fun h => by
    have he : q₀ = ∅ := disjoint_self.mp (h.symm ▸ hq01); rw [he, card_empty] at hq0_card; omega
  have hq0_val : q₀ ⊆ K ∧ 2 ≤ q₀.card ∧ ∀ A ∈ q₀, ∀ B ∈ q₀, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hL₁K (singleton_subset_iff.mpr hL₂K), by omega, fun A hA B hB hne => ?_⟩
    simp only [q₀, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hne rfl).elim
    · exact hLdis
    · exact hLdis.symm
    · exact (hne rfl).elim
  have hq1_val : q₁ ⊆ K ∧ 2 ≤ q₁.card ∧ ∀ A ∈ q₁, ∀ B ∈ q₁, A ≠ B → Disjoint A B := by
    refine ⟨insert_subset hxK (union_subset ((erase_subset _ _).trans (hG1 g₁ hg₁).1)
        ((erase_subset _ _).trans (hG1 g₂ hg₂).1)), ?_, fun A hA B hB hne => ?_⟩
    · have := (hG1 g₁ hg₁).2.1; have := (hG1 g₂ hg₂).2.1; omega
    · rcases mem_insert.mp hA with h1 | hA' <;> rcases mem_insert.mp hB with h2 | hB'
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1]; rcases mem_union.mp hB' with hB'' | hB''
        · exact hxR₁ B hB''
        · exact hxR₂ B hB''
      · rw [h2]; rcases mem_union.mp hA' with hA'' | hA''
        · exact (hxR₁ A hA'').symm
        · exact (hxR₂ A hA'').symm
      · rcases mem_union.mp hA' with hA'' | hA'' <;> rcases mem_union.mp hB' with hB'' | hB''
        · exact (hG1 g₁ hg₁).2.2 A (mem_of_mem_erase hA'') B (mem_of_mem_erase hB'') hne
        · exact hdisR A hA'' B hB''
        · exact (hdisR B hB'' A hA'').symm
        · exact (hG1 g₂ hg₂).2.2 A (mem_of_mem_erase hA'') B (mem_of_mem_erase hB'') hne
  let old : Finset (Finset (Finset (Fin n))) := {g₁, g₂}
  let new : Finset (Finset (Finset (Fin n))) := {q₀, q₁}
  have hnew1 : ∀ q ∈ new, q ⊆ K ∧ 2 ≤ q.card ∧ ∀ A ∈ q, ∀ B ∈ q, A ≠ B → Disjoint A B := by
    intro q hq; simp only [new, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hq0_val
    · exact hq1_val
  have hnew2 : ∀ a ∈ new, ∀ b ∈ new, a ≠ b → Disjoint a b := by
    intro a ha b hb hne; simp only [new, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact hq01
    · exact hq01.symm
    · exact (hne rfl).elim
  have hold_sub : old ⊆ G := insert_subset hg₁ (singleton_subset_iff.mpr hg₂)
  have hsep : ∀ q ∈ new, ∀ h ∈ G \ old, Disjoint q h := by
    intro q hq h hh
    obtain ⟨hhG, hhold⟩ := mem_sdiff.mp hh
    have hne1 : g₁ ≠ h := fun eq => hhold (by simp [old, eq])
    have hne2 : g₂ ≠ h := fun eq => hhold (by simp [old, eq])
    simp only [new, mem_insert, mem_singleton] at hq
    refine disjoint_left.mpr fun Z hZq hZh => ?_
    rcases hq with rfl | rfl
    · simp only [q₀, mem_insert, mem_singleton] at hZq
      rcases hZq with rfl | rfl
      · exact disjoint_left.mp (hG2 g₁ hg₁ h hhG hne1) hL₁ hZh
      · exact disjoint_left.mp (hG2 g₂ hg₂ h hhG hne2) hL₂ hZh
    · rcases mem_insert.mp hZq with rfl | hZq
      · exact hxnot (mem_biUnion.mpr ⟨h, hhG, hZh⟩)
      · rcases mem_union.mp hZq with hZq | hZq
        · exact disjoint_left.mp (hG2 g₁ hg₁ h hhG hne1) (mem_of_mem_erase hZq) hZh
        · exact disjoint_left.mp (hG2 g₂ hg₂ h hhG hne2) (mem_of_mem_erase hZq) hZh
  have hrep := replace_groups hG1 hG2 old new hold_sub hnew1 hnew2 hsep
  have hold2 : ∀ a ∈ old, ∀ b ∈ old, a ≠ b → Disjoint a b :=
    fun a ha b hb => hG2 a (hold_sub ha) b (hold_sub hb)
  have hold_bi : (old.biUnion id).card = g₁.card + g₂.card := by
    rw [biUnion_card_eq_sum hold2]; dsimp [old]; rw [sum_pair hgne]
  have hnew_bi : (new.biUnion id).card = g₁.card + g₂.card + 1 := by
    rw [biUnion_card_eq_sum hnew2]; dsimp [new]
    rw [sum_pair hne01, hq0_card, hq1_card]
    have := (hG1 g₁ hg₁).2.1; have := (hG1 g₂ hg₂).2.1; omega
  have hold_card : old.card = 2 := card_pair hgne
  have hnew_card : new.card = 2 := card_pair hne01
  have hG2b := two_mul_card_le_biUnion hG1 hG2
  have hG'2b := two_mul_card_le_biUnion hrep.1 hrep.2.1
  have hbiEq := hrep.2.2.1
  have hcEq := hrep.2.2.2
  rw [hold_bi, hnew_bi] at hbiEq
  rw [hold_card, hnew_card] at hcEq
  have hsav : (G.biUnion id).card - G.card < ((new ∪ G \ old).biUnion id).card - (new ∪ G \ old).card := by omega
  exact (hmax _ hrep.1 hrep.2.1).not_gt (score_lt_of_saving_lt hG1 hG2 hsav)

theorem incidence_dependence {n k : ℕ} (U : Finset (Finset (Fin n)))
    (L : Fin k → Finset (Fin n)) (injL : Function.Injective L)
    (disjUL : ∀ i, L i ∉ U) (hbig : n < U.card + k) :
    (∃ g : (U ∪ univ.image L : Finset _) → ℝ, (∃ A, g A ≠ 0) ∧ (∑ A, g A) = 0 ∧
      ∀ x : Fin n, ∑ B, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0) ∨
    (U.card + k = n + 1 ∧
      (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) ∧
      ∃ g : (U ∪ univ.image L : Finset _) → ℝ, (∃ A, g A ≠ 0) ∧ 0 < (∑ A, g A) ∧
        ∀ x : Fin n, ∑ B, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0) := by
  let W := U ∪ univ.image L
  have hdisj : Disjoint U (univ.image L) := by
    refine disjoint_left.mpr fun A hAU hAV => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hAV
    exact disjUL i hAU
  have hWcard : W.card = U.card + k := by
    dsimp [W]
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ injL, card_univ, Fintype.card_fin]
  let Φ : (W → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun g x => ∑ B : W, g B * (if x ∈ B.val then (1 : ℝ) else 0)
      map_add' := fun g₁ g₂ => by ext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g => by ext x; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  let Ψ : (W → ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) :=
    { toFun := fun g => (Φ g, ∑ B : W, g B)
      map_add' := fun g₁ g₂ => by ext <;> simp [Φ.map_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by ext <;> simp [Φ.map_smul, Finset.mul_sum] }
  by_cases hgt : n + 1 < U.card + k
  · left
    have hrank : Module.finrank ℝ ((Fin n → ℝ) × ℝ) < Module.finrank ℝ (W → ℝ) := by
      simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
        Fintype.card_coe, Fintype.card_fin]
      omega
    have hnotinj : ¬ Function.Injective Ψ := fun hinj =>
      hrank.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    obtain ⟨g, hΨ0, hgnz⟩ := hnotinj
    have hΦ0 : Φ g = 0 := congrArg Prod.fst hΨ0
    have hsum0 : ∑ B : W, g B = 0 := congrArg Prod.snd hΨ0
    have hex : ∃ A : W, g A ≠ 0 := by
      by_contra! hall
      exact hgnz (funext hall)
    exact ⟨g, hex, hsum0, fun x => congrFun hΦ0 x⟩
  · have heq : U.card + k = n + 1 := by omega
    have hrank : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (W → ℝ) := by
      simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
      omega
    have hnotinj : ¬ Function.Injective Φ := fun hinj =>
      hrank.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    obtain ⟨g, hΦ0, hgnz⟩ := hnotinj
    have hex : ∃ A : W, g A ≠ 0 := by
      by_contra! hall
      exact hgnz (funext hall)
    have hcol : ∀ x : Fin n, ∑ B : W, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0 :=
      fun x => congrFun hΦ0 x
    by_cases hsum : (∑ B : W, g B) = 0
    · exact Or.inl ⟨g, hex, hsum, hcol⟩
    · have hnoW : ¬ ∃ w : Fin n → ℝ, ∀ A ∈ W, ∑ x ∈ A, w x = 1 := by
        rintro ⟨w, hw⟩
        apply hsum
        calc ∑ B : W, g B = ∑ B : W, g B * (∑ x ∈ B.val, w x) := by
              refine sum_congr rfl fun B _ => ?_
              rw [hw B.val B.property, mul_one]
          _ = ∑ B : W, ∑ x : Fin n, g B * (if x ∈ B.val then (1 : ℝ) else 0) * w x := by
              refine sum_congr rfl fun B _ => ?_
              rw [Finset.mul_sum]
              have : ∑ x : Fin n, g B * (if x ∈ B.val then (1 : ℝ) else 0) * w x =
                  ∑ x : Fin n, if x ∈ B.val then g B * w x else 0 := by
                refine sum_congr rfl fun x _ => ?_; split_ifs <;> ring
              rw [this, Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ x : Fin n, (∑ B : W, g B * (if x ∈ B.val then (1 : ℝ) else 0)) * w x := by
              rw [Finset.sum_comm]
              refine sum_congr rfl fun x _ => by rw [Finset.sum_mul]
          _ = 0 := by simp only [hcol, zero_mul, sum_const_zero]
      rcases lt_or_gt_of_ne hsum with hneg | hpos
      · refine Or.inr ⟨heq, hnoW, fun B => -g B, ?_, ?_, ?_⟩
        · obtain ⟨A, hA⟩ := hex; exact ⟨A, neg_ne_zero.mpr hA⟩
        · rw [sum_neg_distrib]; linarith
        · intro x; simp only [neg_mul, sum_neg_distrib]; rw [hcol x, neg_zero]
      · exact Or.inr ⟨heq, hnoW, g, hex, hpos, hcol⟩

lemma row_equations {n k : ℕ} (U : Finset (Finset (Fin n)))
    (L : Fin k → Finset (Fin n)) (injL : Function.Injective L)
    (_disjUL : ∀ i, L i ∉ U)
    (hsize : ∀ A ∈ U ∪ univ.image L, 2 ≤ A.card)
    (linear : ∀ A ∈ U ∪ univ.image L, ∀ B ∈ U ∪ univ.image L, A ≠ B → (A ∩ B).card ≤ 1)
    (umeet : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty)
    (lmeet : ∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty)
    (g : (U ∪ univ.image L : Finset _) → ℝ)
    (hcol : ∀ x : Fin n, ∑ B, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0) :
    let W := U ∪ univ.image L
    let T := ∑ B : W, g B
    (∀ A : W, A.val ∈ U → T + ((A.val.card : ℝ) - 1) * g A = 0) ∧
    (∀ i : Fin k, let Li : W := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
      T + (((L i).card : ℝ) - 1) * g Li =
        ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)),
          g ⟨L j, mem_union_right U (mem_image_of_mem L (mem_univ j))⟩) := by
  intro W T
  have hinner (A : W) : ∑ B : W, g B * ((A.val ∩ B.val).card : ℝ) = 0 := by
    have h1 : ∀ B : W, ((A.val ∩ B.val).card : ℝ) = ∑ x ∈ A.val, (if x ∈ B.val then (1 : ℝ) else 0) := by
      intro B
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => hcol x
  have hcard1 {A B : W} (hne : A ≠ B) (hmeet : (A.val ∩ B.val).Nonempty) :
      ((A.val ∩ B.val).card : ℝ) = 1 := by
    have hpos := Finset.card_pos.mpr hmeet
    have hle := linear A.val A.property B.val B.property (fun h => hne (Subtype.ext h))
    have : (A.val ∩ B.val).card = 1 := by omega
    exact_mod_cast this
  constructor
  · intro A hAU
    have hsum := hinner A
    have hterm (B : W) : g B * ((A.val ∩ B.val).card : ℝ) =
        g B + (if B = A then ((A.val.card : ℝ) - 1) * g A else 0) := by
      by_cases hBA : B = A
      · subst hBA; rw [inter_self]; simp; ring
      · have hne : A ≠ B := fun h => hBA h.symm
        have hmeet : (A.val ∩ B.val).Nonempty := by
          rcases mem_union.mp B.property with hBU | hBV
          · exact umeet A.val hAU B.val hBU (fun h => hne (Subtype.ext h))
          · obtain ⟨j, _, hj⟩ := mem_image.mp hBV
            rw [← hj, inter_comm]
            exact lmeet j A.val hAU
        rw [hcard1 hne hmeet, mul_one, if_neg hBA, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib] at hsum
    simpa [T] using hsum
  · intro i
    let Li : W := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
    have hsum := hinner Li
    have hnotd_self : ¬ Disjoint (L i) (L i) := by
      intro hd
      have he : L i = ∅ := disjoint_self.mp hd
      have h2 := hsize (L i) Li.property
      rw [he, card_empty] at h2
      omega
    have hterm (B : W) : g B * ((L i ∩ B.val).card : ℝ) =
        g B + (if B = Li then (((L i).card : ℝ) - 1) * g Li else 0) -
          (if Disjoint (L i) B.val then g B else 0) := by
      by_cases hBL : B = Li
      · subst hBL; rw [if_pos rfl, if_neg hnotd_self, inter_self]; ring
      · by_cases hd : Disjoint (L i) B.val
        · rw [Finset.disjoint_iff_inter_eq_empty.mp hd, card_empty]
          simp [hBL, hd]
        · have hmeet : (L i ∩ B.val).Nonempty := not_disjoint_iff_nonempty_inter.mp hd
          rw [hcard1 (fun h => hBL h.symm) hmeet]
          simp [hBL, hd]
    dsimp only [Li] at hsum
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    have hite : (∑ B : W, if B = Li then (((L i).card : ℝ) - 1) * g Li else 0) =
        (((L i).card : ℝ) - 1) * g Li := by simp
    have hdisj_sum : (∑ B : W, if Disjoint (L i) B.val then g B else 0) =
        ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)),
          g ⟨L j, mem_union_right U (mem_image_of_mem L (mem_univ j))⟩ := by
      rw [← Finset.sum_filter]
      let f : Fin k → W := fun j => ⟨L j, mem_union_right U (mem_image_of_mem L (mem_univ j))⟩
      symm
      refine Finset.sum_nbij f ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      · intro a _ b _ hab
        exact injL (congrArg Subtype.val hab)
      · intro B hB
        have hdisB : Disjoint (L i) B.val := (mem_filter.mp hB).2
        have hBV : B.val ∈ univ.image L := by
          rcases mem_union.mp B.property with hBU | hBV
          · exact ((lmeet i B.val hBU).not_disjoint hdisB).elim
          · exact hBV
        obtain ⟨j, _, hj⟩ := mem_image.mp hBV
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj ▸ hdisB⟩, Subtype.ext hj⟩
    rw [hite, hdisj_sum] at hsum
    change T + (((L i).card : ℝ) - 1) * g Li - _ = 0 at hsum
    linarith

lemma positive_star_of_row_eq {n r k : ℕ} (hr : 3 ≤ r)
    (L : Fin k → Finset (Fin n)) (hsizeL : ∀ i, r ≤ (L i).card)
    (f : Fin k → ℝ) (T : ℝ) (hT : 0 ≤ T) (hposEx : ∃ i, 0 < f i)
    (hrow : ∀ i : Fin k, T + (((L i).card : ℝ) - 1) * f i =
      ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), f j) :
    let P := univ.filter (fun i : Fin k => 0 < f i)
    ∃ (S : Finset (Fin k)) (i₀ : Fin k),
      i₀ ∈ S ∧ S ⊆ P ∧ (∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) ∧
      r ≤ S.card ∧ (0 < T → r + 1 ≤ S.card) := by
  intro P
  have hPne : P.Nonempty := by
    obtain ⟨i, hi⟩ := hposEx
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i₀, hi₀P, hmax⟩ := exists_max_image P f hPne
  have hf0 : 0 < f i₀ := (mem_filter.mp hi₀P).2
  let N := P.filter (fun j : Fin k => Disjoint (L i₀) (L j))
  let S := insert i₀ N
  have hi0notN : i₀ ∉ N := by
    intro h
    have hd : Disjoint (L i₀) (L i₀) := (mem_filter.mp h).2
    have he : L i₀ = ∅ := disjoint_self.mp hd
    have := hsizeL i₀
    rw [he, card_empty] at this
    omega
  have hSsub : S ⊆ P := insert_subset hi₀P (filter_subset _ P)
  have hScard : S.card = N.card + 1 := card_insert_of_notMem hi0notN
  have hsum_le : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)), f j ≤
      (N.card : ℝ) * f i₀ := by
    have hsplit : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)), f j ≤
        ∑ j ∈ N, f j := by
      have hNsub : N ⊆ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      rw [← sum_sdiff hNsub]
      have hnonpos : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)) \ N, f j ≤ 0 := by
        refine sum_nonpos fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := mem_sdiff.mp hj
        have hd := (mem_filter.mp hj1).2
        by_contra! hpos
        exact hj2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpos⟩, hd⟩)
      linarith
    calc ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i₀) (L j)), f j
        ≤ ∑ j ∈ N, f j := hsplit
      _ ≤ ∑ _j ∈ N, f i₀ := sum_le_sum fun j hj => hmax j (mem_filter.mp hj).1
      _ = (N.card : ℝ) * f i₀ := by simp
  have hrow0 := hrow i₀
  have hrle : (r : ℝ) - 1 ≤ ((L i₀).card : ℝ) - 1 := by
    have : (r : ℝ) ≤ (L i₀).card := by exact_mod_cast hsizeL i₀
    linarith
  have hmul_le : ((r : ℝ) - 1) * f i₀ ≤ (((L i₀).card : ℝ) - 1) * f i₀ :=
    mul_le_mul_of_nonneg_right hrle hf0.le
  have hNge : r - 1 ≤ N.card := by
    have hreal : ((r : ℝ) - 1) * f i₀ ≤ (N.card : ℝ) * f i₀ := by linarith
    have hcancel : (r : ℝ) - 1 ≤ (N.card : ℝ) := le_of_mul_le_mul_right hreal hf0
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    exact_mod_cast (hcast.symm ▸ hcancel)
  refine ⟨S, i₀, mem_insert_self _ _, hSsub, ?_, by omega, ?_⟩
  · intro j hj hne
    rcases mem_insert.mp hj with rfl | hjN
    · exact (hne rfl).elim
    · exact (mem_filter.mp hjN).2
  · intro hTpos
    have hstrict : ((r : ℝ) - 1) * f i₀ < (N.card : ℝ) * f i₀ := by linarith
    have hcancel : (r : ℝ) - 1 < (N.card : ℝ) := lt_of_mul_lt_mul_right hstrict hf0.le
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hnat : r - 1 < N.card := by exact_mod_cast (hcast.symm ▸ hcancel)
    omega

/-- Star synchronization / dead-remainder dichotomy derived directly from `no_augment5` and `no_merge_remainders`. -/
theorem star_sync {n k : ℕ} (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
    (U : Finset (Finset (Fin n)))
    (hno5 : ∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B)
    (hnomerge : ∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
      (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
      ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B)
    (S : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ S) (hScard : 2 ≤ S.card)
    (hstar : ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) :
    (∃ a ∈ S, ∀ x ∈ U, ∃ B ∈ R a, ¬ Disjoint x B) ∨
    (∃ x ∈ U,
      (∀ a ∈ S, (∀ B ∈ R a, Disjoint x B) ∧ (∀ y ∈ U, y ≠ x → ∃ B ∈ R a, ¬ Disjoint y B)) ∧
      (∀ j ∈ S, j ≠ i₀ → ∃ A ∈ R i₀, ∃ B ∈ R j, ¬ Disjoint A B)) := by
  by_cases hdead : ∃ a ∈ S, ∀ x ∈ U, ∃ B ∈ R a, ¬ Disjoint x B
  · exact Or.inl hdead
  · right
    push Not at hdead
    obtain ⟨x, hxU, hxfree0⟩ := hdead i₀ hi₀
    have hother_ex : ∃ j₁ ∈ S, j₁ ≠ i₀ := by
      have hne : (S.erase i₀).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi₀]; omega)
      obtain ⟨j₁, hj₁⟩ := hne
      exact ⟨j₁, mem_of_mem_erase hj₁, (mem_erase.mp hj₁).1⟩
    obtain ⟨j₁, hj₁S, hj₁ne⟩ := hother_ex
    have huniq_other : ∀ j ∈ S, j ≠ i₀ → ∀ y ∈ U, (∀ B ∈ R j, Disjoint y B) → y = x := by
      intro j hjS hjne y hyU hyfree
      by_contra hyx
      obtain ⟨B, hBR, hnotd⟩ := hno5 i₀ j hjne.symm (hstar j hjS hjne) x hxU y hyU (Ne.symm hyx) hxfree0
      exact hnotd (hyfree B hBR)
    obtain ⟨x₁, hx₁U, hx₁free⟩ := hdead j₁ hj₁S
    have hx₁eq : x₁ = x := huniq_other j₁ hj₁S hj₁ne x₁ hx₁U hx₁free
    have huniq0 : ∀ y ∈ U, (∀ A ∈ R i₀, Disjoint y A) → y = x := by
      intro y hyU hyfree
      by_contra hyx
      obtain ⟨B, hBR, hnotd⟩ := hno5 i₀ j₁ hj₁ne.symm (hstar j₁ hj₁S hj₁ne) y hyU x₁ hx₁U (by rw [hx₁eq]; exact hyx) hyfree
      exact hnotd (hx₁free B hBR)
    refine ⟨x, hxU, ?_, ?_⟩
    · intro a haS
      by_cases ha0 : a = i₀
      · subst ha0
        refine ⟨hxfree0, fun y hyU hyx => ?_⟩
        by_contra! hall
        exact hyx (huniq0 y hyU hall)
      · obtain ⟨xa, hxaU, hxafree⟩ := hdead a haS
        have hxaeq : xa = x := huniq_other a haS ha0 xa hxaU hxafree
        refine ⟨hxaeq ▸ hxafree, fun y hyU hyx => ?_⟩
        by_contra! hall
        exact hyx (huniq_other a haS ha0 y hyU hall)
    · intro j hjS hjne
      obtain ⟨xj, hxjU, hxjfree⟩ := hdead j hjS
      have hxjeq : xj = x := huniq_other j hjS hjne xj hxjU hxjfree
      exact hnomerge i₀ j hjne.symm (hstar j hjS hjne) x hxU hxfree0 (hxjeq ▸ hxjfree)

lemma sum_deg_eq_sum_card {n : ℕ} (K : Finset (Finset (Fin n))) :
    ∑ v : Fin n, (K.filter (fun A => v ∈ A)).card = ∑ A ∈ K, A.card := by
  have h1 : ∀ v : Fin n, (K.filter (fun A => v ∈ A)).card = ∑ A ∈ K, if v ∈ A then 1 else 0 :=
    fun v => by simp [Finset.sum_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp

lemma local_packing_sum {n : ℕ} (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) (v : Fin n) :
    ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) ≤ n - 1 := by
  let F := K.filter (fun A => v ∈ A)
  have hdis : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hAB
    obtain ⟨hAK, hvA⟩ := mem_filter.mp hA
    obtain ⟨hBK, hvB⟩ := mem_filter.mp hB
    refine disjoint_left.mpr fun y hyA hyB => ?_
    have hyv : y ≠ v := (mem_erase.mp hyA).1
    have hboth : ({v, y} : Finset (Fin n)) ⊆ A ∩ B :=
      insert_subset (mem_inter.mpr ⟨hvA, hvB⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_mem_erase hyA, mem_of_mem_erase hyB⟩))
    have hle := (card_le_card hboth).trans (hlin A hAK B hBK hAB)
    rw [card_pair hyv.symm] at hle
    omega
  have hsub : F.biUnion (fun A => A.erase v) ⊆ (univ : Finset (Fin n)).erase v := by
    intro y hy
    obtain ⟨A, _, hyA⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hyA).1, mem_univ _⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdis, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcard
  have heq : ∑ A ∈ F, (A.erase v).card = ∑ A ∈ F, (A.card - 1) :=
    sum_congr rfl fun A hA => card_erase_of_mem (mem_filter.mp hA).2
  dsimp only [F] at hcard heq
  omega

set_option maxHeartbeats 600000 in
/-- Universal Branch-1 incidence-sum lower bound (`r * (n + 2 * r + 2) ≤ ∑ A ∈ K, A.card`) and
elimination of both the bottom band (`n = r^2 + r - 1`) and second band (`n = r^2 + r`). -/
theorem branch1_incidence_and_n_bounds {n r k : ℕ} (hr : 3 ≤ r)
    (K : Finset (Finset (Fin n))) (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (L : Fin k → Finset (Fin n)) (U : Finset (Finset (Fin n)))
    (hLK : ∀ i, L i ∈ K) (hinjL : Function.Injective L)
    (hUK : U ⊆ K) (hLnotU : ∀ i, L i ∉ U)
    (hUmeet : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty)
    (hLmeet' : ∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty)
    (hKge : n + 1 + k ≤ K.card)
    (hnoW : ¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1)
    (g : (U ∪ univ.image L : Finset _) → ℝ)
    (hsumPos : 0 < ∑ B, g B)
    (hcol0 : ∀ x : Fin n, ∑ B, g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0) :
    r * (n + 2 * r + 2) ≤ (∑ A ∈ K, A.card) ∧ n ≠ r * r + r - 1 ∧ n ≠ r * r + r := by
  let W : Finset (Finset (Fin n)) := U ∪ univ.image L
  have hWsub : W ⊆ K := union_subset hUK (by
    intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hLK i)
  have hWsize : ∀ A ∈ W, 2 ≤ A.card := fun A hA => by have := size A (hWsub hA); omega
  have hWlin : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB => linear A (hWsub hA) B (hWsub hB)
  let T : ℝ := ∑ B : W, g B
  let h : W → ℝ := fun B => g B / T
  have hTne : T ≠ 0 := hsumPos.ne'
  have hh_sum : ∑ B : W, h B = 1 := by
    change (∑ B : W, g B / T) = 1
    rw [← Finset.sum_div]
    exact div_self hTne
  have hh_col : ∀ x : Fin n, ∑ B : W, h B * (if x ∈ B.val then (1 : ℝ) else 0) = 0 := by
    intro x
    change (∑ B : W, g B / T * (if x ∈ B.val then (1 : ℝ) else 0)) = 0
    have : (∑ B : W, g B / T * (if x ∈ B.val then (1 : ℝ) else 0)) =
        (∑ B : W, g B * (if x ∈ B.val then (1 : ℝ) else 0)) / T := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun B _ => by ring
    rw [this, hcol0 x, zero_div]
  obtain ⟨hrowU, hrowV⟩ := row_equations U L hinjL hLnotU hWsize hWlin hUmeet hLmeet' h hh_col
  let Li (i : Fin k) : W := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
  let f : Fin k → ℝ := fun i => h (Li i)
  have hhU_eq : ∀ A : W, A.val ∈ U → h A = -((1 : ℝ) / ((A.val.card : ℝ) - 1)) := by
    intro A hAU
    have hrA := hrowU A hAU
    rw [hh_sum] at hrA
    have hw : (0 : ℝ) < (A.val.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ A.val.card := by exact_mod_cast hWsize A.val A.property
      linarith
    field_simp [hw.ne']
    linarith
  have hsum_card : ∑ B : W, (B.val.card : ℝ) * h B = 0 := by
    have h1 : ∀ B : W, (B.val.card : ℝ) * h B = ∑ x : Fin n, h B * (if x ∈ B.val then (1 : ℝ) else 0) := by
      intro B
      rw [← Finset.mul_sum, Finset.sum_boole]
      simp [mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x _ => hh_col x
  have hdefect_eq : ∑ B : W, ((B.val.card : ℝ) - r) * (-h B) = (r : ℝ) := by
    have hsub : ∑ B : W, ((B.val.card : ℝ) - r) * h B = -(r : ℝ) := by
      calc ∑ B : W, ((B.val.card : ℝ) - r) * h B
          = (∑ B : W, (B.val.card : ℝ) * h B) - (r : ℝ) * (∑ B : W, h B) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = -(r : ℝ) := by rw [hsum_card, hh_sum]; ring
    have hneg : ∑ B : W, ((B.val.card : ℝ) - r) * (-h B) = -(∑ B : W, ((B.val.card : ℝ) - r) * h B) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hsplit_defect :
      (∑ A ∈ U, ((A.card : ℝ) - r) / ((A.card : ℝ) - 1)) +
      (∑ i : Fin k, (((L i).card : ℝ) - r) * (-f i)) = (r : ℝ) := by
    have hsplit : ∑ B : W, ((B.val.card : ℝ) - r) * (-h B) =
        (∑ B ∈ (univ : Finset W).filter (fun B => B.val ∈ U), ((B.val.card : ℝ) - r) * (-h B)) +
        (∑ B ∈ (univ : Finset W).filter (fun B => B.val ∉ U), ((B.val.card : ℝ) - r) * (-h B)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpartU : ∑ B ∈ (univ : Finset W).filter (fun B => B.val ∈ U), ((B.val.card : ℝ) - r) * (-h B) =
        ∑ A ∈ U, ((A.card : ℝ) - r) / ((A.card : ℝ) - 1) := by
      refine Finset.sum_nbij (fun B => B.val) ?_ ?_ ?_ ?_
      · intro B hB; exact (mem_filter.mp hB).2
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro A hA
        exact ⟨⟨A, mem_union_left _ hA⟩, mem_filter.mpr ⟨mem_univ _, hA⟩, rfl⟩
      · intro B hB
        rw [hhU_eq B (mem_filter.mp hB).2]; ring
    have hpartL : ∑ B ∈ (univ : Finset W).filter (fun B => B.val ∉ U), ((B.val.card : ℝ) - r) * (-h B) =
        ∑ i : Fin k, (((L i).card : ℝ) - r) * (-f i) := by
      symm
      refine Finset.sum_nbij Li ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; exact mem_filter.mpr ⟨mem_univ _, hLnotU i⟩
      · intro a _ b _ hab; exact hinjL (congrArg Subtype.val hab)
      · intro B hB
        have hnotU : B.val ∉ U := (mem_filter.mp hB).2
        have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hnotU
        obtain ⟨i, _, hi⟩ := mem_image.mp hBV
        exact ⟨i, mem_univ _, Subtype.ext hi⟩
    linarith
  have hfpos : ∃ i : Fin k, 0 < f i := by
    by_contra! hall
    have hle0 : (1 : ℝ) ≤ 0 := by
      rw [← hh_sum]
      refine sum_nonpos fun B _ => ?_
      by_cases hBU : B.val ∈ U
      · rw [hhU_eq B hBU]
        have hw : (0 : ℝ) < (B.val.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ B.val.card := by exact_mod_cast hWsize B.val B.property
          linarith
        have : 0 < (1 : ℝ) / ((B.val.card : ℝ) - 1) := div_pos one_pos hw
        linarith
      · have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hBU
        obtain ⟨i, _, hi⟩ := mem_image.mp hBV
        have hBeq : B = Li i := Subtype.ext hi.symm
        rw [hBeq]
        exact hall i
    linarith
  have hfrow (i : Fin k) : (1 : ℝ) + (((L i).card : ℝ) - 1) * f i =
      ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), f j := by
    have hrV := hrowV i; rw [hh_sum] at hrV; exact hrV
  let P := univ.filter (fun i : Fin k => 0 < f i)
  let Q := univ.filter (fun i : Fin k => f i < 0)
  obtain ⟨SP, _, _, hSPsub, _, _, hSPcard1⟩ :=
    positive_star_of_row_eq hr L (fun i => size (L i) (hLK i)) f 1 zero_le_one hfpos hfrow
  have hPge : r + 1 ≤ P.card := (hSPcard1 zero_lt_one).trans (card_le_card hSPsub)
  have hPQdisj : Disjoint P Q := by
    refine disjoint_left.mpr fun i hiP hiQ => ?_
    have h1 : 0 < f i := (mem_filter.mp hiP).2
    have h2 : f i < 0 := (mem_filter.mp hiQ).2
    linarith
  have hk_ge_pq : r + 1 + Q.card ≤ k := by
    have h1 : P.card + Q.card = (P ∪ Q).card := (card_union_of_disjoint hPQdisj).symm
    have h2 : (P ∪ Q).card ≤ k := by simpa using card_le_univ (P ∪ Q)
    omega
  have hK_ge_q : n + r + 2 + Q.card ≤ K.card := by omega
  have hsum_K_decomp : ∑ A ∈ K, A.card = r * K.card + ∑ A ∈ K, (A.card - r) := by
    have h1 : ∑ A ∈ K, A.card = ∑ A ∈ K, (r + (A.card - r)) :=
      sum_congr rfl fun A hA => (Nat.add_sub_of_le (size A hA)).symm
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hnonunif : ∃ A ∈ K, r + 1 ≤ A.card := by
    by_contra! hall
    apply hnoW
    refine ⟨fun _ => ((r : ℝ))⁻¹, fun A hA => ?_⟩
    have hAcard : A.card = r := by
      have h1 := size A (hWsub hA); have h2 := hall A (hWsub hA); omega
    rw [sum_const, nsmul_eq_mul, hAcard]
    exact mul_inv_cancel₀ (by positivity : (r : ℝ) ≠ 0)
  let M_U : ℕ := ∑ A ∈ U, (A.card - r)
  let M_Q : ℕ := ∑ i ∈ Q, ((L i).card - r)
  have hM_le_K : M_U + M_Q ≤ ∑ A ∈ K, (A.card - r) := by
    have hLQsub : Q.image L ⊆ K := fun A hA => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hLK i
    have hULQdisj : Disjoint U (Q.image L) := by
      refine disjoint_left.mpr fun A hAU hAL => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hAL
      exact hLnotU i hAU
    have hMQeq : M_Q = ∑ A ∈ Q.image L, (A.card - r) := by
      dsimp [M_Q]
      rw [sum_image (fun a _ b _ hab => hinjL hab)]
    rw [hMQeq, ← sum_union hULQdisj]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hUK hLQsub) (fun _ _ _ => Nat.zero_le _)
  have hq_le_branch : Q.card < r →
      (r : ℝ) ≤ (M_U : ℝ) / (r : ℝ) + (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) ∧
      r * (r - Q.card) ≤ M_U + M_Q := by
    intro hqlt
    have hrq_pos : (0 : ℝ) < (r : ℝ) - (Q.card : ℝ) := by
      have : (Q.card : ℝ) < (r : ℝ) := by exact_mod_cast hqlt
      linarith
    have hneg_ub : ∀ i ∈ Q, -f i ≤ 1 / ((r : ℝ) - (Q.card : ℝ)) := by
      intro i hiQ
      obtain ⟨j₀, hj₀Q, hmaxQ⟩ := exists_max_image Q (fun j => -f j) ⟨i, hiQ⟩
      let m := -f j₀
      have hmpos : 0 < m := by
        have : f j₀ < 0 := (mem_filter.mp hj₀Q).2
        linarith
      have hrowj := hfrow j₀
      have hrhs_le : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L j₀) (L j)), (-f j) ≤
          ((Q.card : ℝ) - 1) * m := by
        let D := univ.filter (fun j : Fin k => Disjoint (L j₀) (L j))
        have hDQsub : D ∩ Q ⊆ Q.erase j₀ := by
          intro j hj
          obtain ⟨hjD, hjQ⟩ := mem_inter.mp hj
          have hd : Disjoint (L j₀) (L j) := (mem_filter.mp hjD).2
          have hne : j ≠ j₀ := by
            rintro rfl
            have he : L j = ∅ := disjoint_self.mp hd
            have := size (L j) (hLK j)
            rw [he, card_empty] at this
            omega
          exact mem_erase.mpr ⟨hne, hjQ⟩
        have hsplitD : ∑ j ∈ D, (-f j) ≤ ∑ j ∈ D ∩ Q, (-f j) := by
          have hsub : D ∩ Q ⊆ D := inter_subset_left
          rw [← sum_sdiff hsub]
          have hnp : ∑ j ∈ D \ (D ∩ Q), (-f j) ≤ 0 := by
            refine sum_nonpos fun j hj => ?_
            obtain ⟨hjD, hjnot⟩ := mem_sdiff.mp hj
            have : j ∉ Q := fun hQ => hjnot (mem_inter.mpr ⟨hjD, hQ⟩)
            have hge0 : 0 ≤ f j := by
              by_contra! hlt0
              exact this (mem_filter.mpr ⟨mem_univ _, hlt0⟩)
            linarith
          linarith
        calc ∑ j ∈ D, (-f j) ≤ ∑ j ∈ D ∩ Q, (-f j) := hsplitD
          _ ≤ ∑ _j ∈ D ∩ Q, m := sum_le_sum fun j hj => hmaxQ j (mem_inter.mp hj).2
          _ = ((D ∩ Q).card : ℝ) * m := by simp
          _ ≤ ((Q.erase j₀).card : ℝ) * m := by
              have hcl : ((D ∩ Q).card : ℝ) ≤ ((Q.erase j₀).card : ℝ) := by
                exact_mod_cast card_le_card hDQsub
              exact mul_le_mul_of_nonneg_right hcl hmpos.le
          _ = ((Q.card : ℝ) - 1) * m := by
              rw [card_erase_of_mem hj₀Q]
              have hq1 : 1 ≤ Q.card := card_pos.mpr ⟨j₀, hj₀Q⟩
              rw [Nat.cast_sub hq1, Nat.cast_one]
      have hsum_neg : ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L j₀) (L j)), (-f j) =
          -(∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L j₀) (L j)), f j) := by
        rw [Finset.sum_neg_distrib]
      have hrle : (r : ℝ) - 1 ≤ ((L j₀).card : ℝ) - 1 := by
        have : (r : ℝ) ≤ (L j₀).card := by exact_mod_cast size (L j₀) (hLK j₀)
        linarith
      have hmul_le : ((r : ℝ) - 1) * m ≤ (((L j₀).card : ℝ) - 1) * m :=
        mul_le_mul_of_nonneg_right hrle hmpos.le
      have h1 : ((r : ℝ) - (Q.card : ℝ)) * m ≤ 1 := by linarith
      have hm_le : m ≤ 1 / ((r : ℝ) - (Q.card : ℝ)) := (le_div_iff₀ hrq_pos).mpr (by linarith)
      exact (hmaxQ i hiQ).trans hm_le
    have hU_bound : ∑ A ∈ U, ((A.card : ℝ) - r) / ((A.card : ℝ) - 1) ≤ (M_U : ℝ) / (r : ℝ) := by
      have hcast : (M_U : ℝ) / (r : ℝ) = ∑ A ∈ U, (((A.card - r : ℕ) : ℝ) / (r : ℝ)) := by
        dsimp [M_U]; rw [Nat.cast_sum, Finset.sum_div]
      rw [hcast]
      refine sum_le_sum fun A hA => ?_
      have hAr : r ≤ A.card := size A (hUK hA)
      rw [Nat.cast_sub hAr]
      by_cases heq : A.card = r
      · rw [heq]; simp
      · have hge1 : (r : ℝ) ≤ (A.card : ℝ) - 1 := by
          have : r + 1 ≤ A.card := by omega
          have : (r : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast this
          linarith
        have hnum : (0 : ℝ) ≤ (A.card : ℝ) - (r : ℝ) := by linarith
        have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
        exact div_le_div_of_nonneg_left hnum hrpos hge1
    have hL_bound : ∑ i : Fin k, (((L i).card : ℝ) - r) * (-f i) ≤
        (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) := by
      have hsplitL : ∑ i : Fin k, (((L i).card : ℝ) - r) * (-f i) ≤
          ∑ i ∈ Q, (((L i).card : ℝ) - r) * (-f i) := by
        have hsub : Q ⊆ univ := subset_univ Q
        rw [← sum_sdiff hsub]
        have hnp : ∑ i ∈ univ \ Q, (((L i).card : ℝ) - r) * (-f i) ≤ 0 := by
          refine sum_nonpos fun i hi => ?_
          have hnotQ : i ∉ Q := (mem_sdiff.mp hi).2
          have hge0 : 0 ≤ f i := by
            by_contra! hlt0; exact hnotQ (mem_filter.mpr ⟨mem_univ _, hlt0⟩)
          have hnum : (0 : ℝ) ≤ ((L i).card : ℝ) - r := by
            have : (r : ℝ) ≤ (L i).card := by exact_mod_cast size (L i) (hLK i)
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hnum (by linarith)
        linarith
      have hcast : (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) =
          ∑ i ∈ Q, ((((L i).card - r : ℕ) : ℝ) / ((r : ℝ) - (Q.card : ℝ))) := by
        dsimp [M_Q]; rw [Nat.cast_sum, Finset.sum_div]
      rw [hcast]
      refine hsplitL.trans (sum_le_sum fun i hi => ?_)
      have hLr : r ≤ (L i).card := size (L i) (hLK i)
      rw [Nat.cast_sub hLr]
      have hnum : (0 : ℝ) ≤ ((L i).card : ℝ) - r := by
        have : (r : ℝ) ≤ (L i).card := by exact_mod_cast hLr
        linarith
      calc (((L i).card : ℝ) - r) * (-f i)
          ≤ (((L i).card : ℝ) - r) * (1 / ((r : ℝ) - (Q.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (hneg_ub i hi) hnum
        _ = (((L i).card : ℝ) - r) / ((r : ℝ) - (Q.card : ℝ)) := by ring
    have hmain_real : (r : ℝ) ≤ (M_U : ℝ) / (r : ℝ) + (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) := by
      linarith
    have hMU_le : (M_U : ℝ) / (r : ℝ) ≤ (M_U : ℝ) / ((r : ℝ) - (Q.card : ℝ)) := by
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg M_U) hrq_pos (by linarith [Nat.cast_nonneg (α := ℝ) Q.card])
    have hcomb : (r : ℝ) ≤ ((M_U : ℝ) + (M_Q : ℝ)) / ((r : ℝ) - (Q.card : ℝ)) := by
      rw [add_div]; linarith
    have hmul : (r : ℝ) * ((r : ℝ) - (Q.card : ℝ)) ≤ (M_U : ℝ) + (M_Q : ℝ) :=
      (le_div_iff₀ hrq_pos).mp hcomb
    have hnat : r * (r - Q.card) ≤ M_U + M_Q := by
      have hcast : ((r * (r - Q.card) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - (Q.card : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hqlt.le]
      exact_mod_cast (by rw [hcast]; exact_mod_cast hmul : ((r * (r - Q.card) : ℕ) : ℝ) ≤ ((M_U + M_Q : ℕ) : ℝ))
    exact ⟨hmain_real, hnat⟩
  have hinc_lb : r * (n + 2 * r + 2) ≤ ∑ A ∈ K, A.card := by
    by_cases hqlt : Q.card < r
    · have hM := (hq_le_branch hqlt).2
      have h1 : r * (n + r + 2 + Q.card) ≤ r * K.card := Nat.mul_le_mul_left r hK_ge_q
      have halg : r * (n + 2 * r + 2) = r * (n + r + 2 + Q.card) + r * (r - Q.card) := by
        zify [hqlt.le]; ring
      omega
    · have hKbig : n + 2 * r + 2 ≤ K.card := by omega
      have h1 : r * (n + 2 * r + 2) ≤ r * K.card := Nat.mul_le_mul_left r hKbig
      omega
  refine ⟨hinc_lb, ?_, ?_⟩
  · -- Eliminate bottom band n = r^2 + r - 1
    intro hn
    let deg (v : Fin n) := (K.filter (fun A => v ∈ A)).card
    have hsum_deg : ∑ v : Fin n, deg v = ∑ A ∈ K, A.card := sum_deg_eq_sum_card K
    have hn_id : n - 1 = (r + 2) * (r - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      zify [show 1 ≤ (3 + m) * (3 + m) + (3 + m) by nlinarith,
            show 1 ≤ n by omega, show 1 ≤ 3 + m by omega] at hn ⊢
      rw [hn]; ring
    have hdeg_ub (v : Fin n) : deg v ≤ r + 2 := by
      have h1 := local_packing_sum K linear v
      have h2 : deg v * (r - 1) ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) := by
        calc deg v * (r - 1) = ∑ _A ∈ K.filter (fun A => v ∈ A), (r - 1) := by simp [deg]
          _ ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) :=
            sum_le_sum fun A hA => by have := size A (mem_filter.mp hA).1; omega
      have h3 : deg v * (r - 1) ≤ (r + 2) * (r - 1) := by omega
      exact Nat.le_of_mul_le_mul_right h3 (by omega : 0 < r - 1)
    have htot_ub : ∑ A ∈ K, A.card ≤ n * (r + 2) := by
      rw [← hsum_deg]
      calc ∑ v : Fin n, deg v ≤ ∑ _v : Fin n, (r + 2) := sum_le_sum fun v _ => hdeg_ub v
        _ = n * (r + 2) := by simp
    have hgap : n * (r + 2) < r * (n + 2 * r + 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      zify [show 1 ≤ (3 + m) * (3 + m) + (3 + m) by nlinarith] at hn ⊢
      rw [hn]; nlinarith
    omega
  · -- Eliminate second band n = r^2 + r
    intro hn
    let deg (v : Fin n) := (K.filter (fun A => v ∈ A)).card
    have hsum_deg : ∑ v : Fin n, deg v = ∑ A ∈ K, A.card := sum_deg_eq_sum_card K
    have hn_id : n - 1 = (r + 2) * (r - 1) + 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      zify [show 1 ≤ n by omega, show 1 ≤ 3 + m by omega] at hn ⊢
      rw [hn]; ring
    have hdeg_ub (v : Fin n) : deg v ≤ r + 2 := by
      have h1 := local_packing_sum K linear v
      have h2 : deg v * (r - 1) ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) := by
        calc deg v * (r - 1) = ∑ _A ∈ K.filter (fun A => v ∈ A), (r - 1) := by simp [deg]
          _ ≤ ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) :=
            sum_le_sum fun A hA => by have := size A (mem_filter.mp hA).1; omega
      have h3 : deg v * (r - 1) < (r + 3) * (r - 1) := by
        have hstep : (r + 3) * (r - 1) = (r + 2) * (r - 1) + (r - 1) := by ring
        omega
      have h4 : deg v < r + 3 := Nat.lt_of_mul_lt_mul_right h3
      omega
    have htot_ub : ∑ A ∈ K, A.card ≤ n * (r + 2) := by
      rw [← hsum_deg]
      calc ∑ v : Fin n, deg v ≤ ∑ _v : Fin n, (r + 2) := sum_le_sum fun v _ => hdeg_ub v
        _ = n * (r + 2) := by simp
    have hprod_eq : n * (r + 2) = r * (n + 2 * r + 2) := by
      rw [hn]; ring
    by_cases hqlt : Q.card < r
    · have hsum_eq : ∑ v : Fin n, deg v = n * (r + 2) := by omega
      have hall_deg : ∀ v : Fin n, deg v = r + 2 := by
        intro v
        by_contra hne
        have hlt : deg v < r + 2 := lt_of_le_of_ne (hdeg_ub v) hne
        have hrest : ∑ u ∈ univ.erase v, deg u ≤ (n - 1) * (r + 2) := by
          calc ∑ u ∈ univ.erase v, deg u ≤ ∑ _u ∈ univ.erase v, (r + 2) := sum_le_sum fun u _ => hdeg_ub u
            _ = (univ.erase v).card * (r + 2) := by simp
            _ = (n - 1) * (r + 2) := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
        have htot := add_sum_erase (univ : Finset (Fin n)) deg (mem_univ v)
        have h1 : 1 ≤ n := by omega
        have halg : (r + 2) + (n - 1) * (r + 2) = n * (r + 2) := by zify [h1]; ring
        omega
      have hv_excess (v : Fin n) : ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - r) ≤ 1 := by
        have h1 := local_packing_sum K linear v
        have h2 : ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) =
            (∑ A ∈ K.filter (fun A => v ∈ A), (A.card - r)) + deg v * (r - 1) := by
          have hcongr : ∑ A ∈ K.filter (fun A => v ∈ A), (A.card - 1) =
              ∑ A ∈ K.filter (fun A => v ∈ A), ((A.card - r) + (r - 1)) :=
            sum_congr rfl fun A hA => by have := size A (mem_filter.mp hA).1; omega
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        rw [hall_deg v] at h2
        omega
      have hcard_le_r1 : ∀ A ∈ K, A.card - r ≤ 1 := by
        intro A hAK
        obtain ⟨v, hvA⟩ := card_pos.mp (by have := size A hAK; omega : 0 < A.card)
        have hmem : A ∈ K.filter (fun B => v ∈ B) := mem_filter.mpr ⟨hAK, hvA⟩
        exact (single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans (hv_excess v)
      have hbig_disj : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → r + 1 ≤ A.card → r + 1 ≤ B.card → Disjoint A B := by
        intro A hAK B hBK hne hA1 hB1
        refine disjoint_left.mpr fun v hvA hvB => ?_
        have hAm : A ∈ K.filter (fun C => v ∈ C) := mem_filter.mpr ⟨hAK, hvA⟩
        have hBm : B ∈ K.filter (fun C => v ∈ C) := mem_filter.mpr ⟨hBK, hvB⟩
        have hpair : ({A, B} : Finset (Finset (Fin n))) ⊆ K.filter (fun C => v ∈ C) :=
          insert_subset hAm (singleton_subset_iff.mpr hBm)
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun C : Finset (Fin n) => C.card - r)
          hpair (fun _ _ _ => Nat.zero_le _)
        rw [sum_pair hne] at hle
        have := hv_excess v
        omega
      let Ubig := U.filter (fun A => r + 1 ≤ A.card)
      have hUbig_card : Ubig.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun A hA B hB => ?_
        by_contra hne
        obtain ⟨hAU, hA1⟩ := mem_filter.mp hA
        obtain ⟨hBU, hB1⟩ := mem_filter.mp hB
        exact (hUmeet A hAU B hBU hne).not_disjoint (hbig_disj A (hUK hAU) B (hUK hBU) hne hA1 hB1)
      have hMU_le1 : M_U ≤ 1 := by
        dsimp [M_U]
        have hsplitU : ∑ A ∈ U, (A.card - r) = ∑ A ∈ Ubig, (A.card - r) := by
          rw [← sum_sdiff (filter_subset (fun A => r + 1 ≤ A.card) U)]
          have h0 : ∑ A ∈ U \ Ubig, (A.card - r) = 0 := by
            refine sum_eq_zero fun A hA => ?_
            obtain ⟨hAU, hnot⟩ := mem_sdiff.mp hA
            have hlt : ¬ r + 1 ≤ A.card := fun h => hnot (mem_filter.mpr ⟨hAU, h⟩)
            have := size A (hUK hAU)
            omega
          dsimp only [Ubig] at h0 ⊢
          omega
        rw [hsplitU]
        calc ∑ A ∈ Ubig, (A.card - r) ≤ ∑ _A ∈ Ubig, 1 := sum_le_sum fun A hA => hcard_le_r1 A (hUK (mem_filter.mp hA).1)
          _ = Ubig.card := by simp
          _ ≤ 1 := hUbig_card
      have hMQ_leq : M_Q ≤ Q.card := by
        dsimp [M_Q]
        calc ∑ i ∈ Q, ((L i).card - r) ≤ ∑ _i ∈ Q, 1 := sum_le_sum fun i _ => hcard_le_r1 (L i) (hLK i)
          _ = Q.card := by simp
      have hreal := (hq_le_branch hqlt).1
      have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
      have hrq_ge1 : (1 : ℝ) ≤ (r : ℝ) - (Q.card : ℝ) := by
        have : Q.card + 1 ≤ r := hqlt
        have : (Q.card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      have hterm1 : (M_U : ℝ) / (r : ℝ) ≤ 1 / (r : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hMU_le1) hrpos.le
      have hterm2 : (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ)) ≤ (Q.card : ℝ) := by
        calc (M_Q : ℝ) / ((r : ℝ) - (Q.card : ℝ))
            ≤ (Q.card : ℝ) / ((r : ℝ) - (Q.card : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hMQ_leq) (by linarith)
          _ ≤ (Q.card : ℝ) / 1 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg Q.card) zero_lt_one hrq_ge1
          _ = (Q.card : ℝ) := div_one _
      have h1r_lt1 : (1 : ℝ) / (r : ℝ) < 1 := by
        rw [div_lt_one hrpos]
        have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hq_le_r1 : (Q.card : ℝ) ≤ (r : ℝ) - 1 := by
        have : Q.card + 1 ≤ r := hqlt
        have : (Q.card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      linarith
    · -- r ≤ Q.card: K.card ≥ n + 2*r + 2 and non-uniform forces strictly > r*(n+2*r+2)
      obtain ⟨B, hBK, hBcard⟩ := hnonunif
      have h1 : 1 ≤ ∑ A ∈ K, (A.card - r) :=
        (show 1 ≤ B.card - r by omega).trans
          (single_le_sum (f := fun A : Finset (Fin n) => A.card - r) (fun _ _ => Nat.zero_le _) hBK)
      have hKbig : n + 2 * r + 2 ≤ K.card := by omega
      have h2 : r * (n + 2 * r + 2) ≤ r * K.card := Nat.mul_le_mul_left r hKbig
      omega

set_option maxHeartbeats 500000 in
/-- Master packing-obstruction dichotomy for linear hypergraphs with minimum rank `r ≥ 3`
(no criticality or disjoint-triple assumption required). -/
theorem colorable_or_packing_obstruction {n r : ℕ} (hr : 3 ≤ r) (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∨
    (∃ (G : Finset (Finset (Finset (Fin n)))),
      (∀ g ∈ G, g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∀ G' : Finset (Finset (Finset (Fin n))),
        (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) →
        (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) →
        (K.card + 1) * ((G'.biUnion id).card - G'.card) + G'.card ≤
          (K.card + 1) * ((G.biUnion id).card - G.card) + G.card) ∧
      ∃ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
        (U : Finset (Finset (Fin n))),
        (∀ i, L i ∈ K) ∧ (∀ i, R i ⊆ K) ∧ (∀ i, 1 ≤ (R i).card) ∧ (∀ i, L i ∉ R i) ∧
        (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) ∧
        (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) ∧
        Function.Injective L ∧ U ⊆ K ∧ (∀ i, Disjoint (insert (L i) (R i)) U) ∧
        (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) ∧ (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) ∧
        (G.biUnion id).card - G.card = (∑ i : Fin k, (R i).card) ∧
        K.card = U.card + k + (∑ i : Fin k, (R i).card) ∧
        (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
          (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) ∧
        (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
          (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
          ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) ∧
        ((n + r + 2 ≤ K.card ∧ r * (n + 2 * r + 2) ≤ (∑ A ∈ K, A.card) ∧
          n ≠ r * r + r - 1 ∧ n ≠ r * r + r ∧ U.card + k = n + 1 ∧ r + 1 ≤ k ∧
          (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) ∧
          (∃ (S : Finset (Fin k)) (i₀ : Fin k), i₀ ∈ S ∧ r + 1 ≤ S.card ∧
            ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j))) ∨
         (n + 2 * r + 1 ≤ K.card ∧ n < U.card + k ∧ 2 * r ≤ k ∧
          (∃ g : Fin k → ℝ, (∃ i, g i ≠ 0) ∧ (∑ i, g i) = 0 ∧
            ∀ x : Fin n, ∑ i, g i * (if x ∈ L i then (1 : ℝ) else 0) = 0)))) := by
  obtain ⟨G, hG1, hG2, hmax⟩ := exists_max_packing K
  let U := K \ G.biUnion id
  by_cases hcol : U.card + G.card ≤ n
  · exact Or.inl (color_of_packing K G hG1 hcol)
  · right
    have hbig : n < U.card + G.card := by omega
    let k := G.card
    let enumG : Fin k ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    have safe (i : Fin k) : ∃ A ∈ (enumG i).val, ∀ x ∈ U, ¬ Disjoint A x :=
      safe_end_exists hG1 hG2 hmax (enumG i).property
    choose L hL hLmeet using safe
    let R (i : Fin k) : Finset (Finset (Fin n)) := (enumG i).val.erase (L i)
    have hGeq (i : Fin k) : insert (L i) (R i) = (enumG i).val := insert_erase (hL i)
    have hLK (i : Fin k) : L i ∈ K := (hG1 _ (enumG i).property).1 (hL i)
    have hRK (i : Fin k) : R i ⊆ K := (erase_subset _ _).trans (hG1 _ (enumG i).property).1
    have hRcard (i : Fin k) : 1 ≤ (R i).card := by
      dsimp [R]; rw [card_erase_of_mem (hL i)]; have := (hG1 _ (enumG i).property).2.1; omega
    have hLnotR (i : Fin k) : L i ∉ R i := notMem_erase (L i) _
    have hdisj_in (i : Fin k) : ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B := by
      rw [hGeq i]; exact (hG1 _ (enumG i).property).2.2
    have hgne {i j : Fin k} (hij : i ≠ j) : (enumG i).val ≠ (enumG j).val :=
      fun eq => hij (enumG.injective (Subtype.ext eq))
    have hdisj_out (i j : Fin k) (hij : i ≠ j) : Disjoint (insert (L i) (R i)) (insert (L j) (R j)) := by
      rw [hGeq i, hGeq j]
      exact hG2 _ (enumG i).property _ (enumG j).property (hgne hij)
    have hinjL : Function.Injective L := by
      intro i j hij
      by_contra hne
      exact disjoint_left.mp (hdisj_out i j hne) (mem_insert_self _ _) (hij ▸ mem_insert_self _ _)
    have hUK : U ⊆ K := sdiff_subset
    have hdisjU (i : Fin k) : Disjoint (insert (L i) (R i)) U := by
      rw [hGeq i]
      refine disjoint_left.mpr fun A hAg hAU => (mem_sdiff.mp hAU).2 (mem_biUnion.mpr ⟨_, (enumG i).property, hAg⟩)
    have hLnotU (i : Fin k) : L i ∉ U := fun h => disjoint_left.mp (hdisjU i) (mem_insert_self _ _) h
    have hUmeet : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty := fun A hA B hB hne =>
      not_disjoint_iff_nonempty_inter.mp (U_intersecting hG1 hG2 hmax hA hB hne)
    have hLmeet' : ∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty := fun i A hA =>
      not_disjoint_iff_nonempty_inter.mp (hLmeet i A hA)
    have hsav_eq : (G.biUnion id).card - G.card = ∑ i : Fin k, (R i).card := by
      have hbi := biUnion_card_eq_sum hG2
      have hsumG : ∑ g ∈ G, g.card = ∑ i : Fin k, ((R i).card + 1) := by
        rw [← Finset.sum_coe_sort G (fun g => g.card)]
        rw [← Equiv.sum_comp enumG (fun g : G => g.val.card)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hGeq i, card_insert_of_notMem (hLnotR i)]
      rw [Finset.sum_add_distrib] at hsumG
      have hconst : ∑ _i : Fin k, (1 : ℕ) = k := by simp
      rw [hconst] at hsumG
      dsimp [k] at *
      omega
    have hKeq : K.card = U.card + k + ∑ i : Fin k, (R i).card := by
      rw [← hsav_eq]
      exact card_K_eq_U_add_G_add_saving hG1 hG2
    have hksav : k ≤ ∑ i : Fin k, (R i).card := by
      have h2 := two_mul_card_le_biUnion hG1 hG2
      dsimp [k] at *
      omega
    have hno5 : ∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
        (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B := by
      intro i j hij hLdis x hxU y hyU hxy hxR
      by_contra! hyR
      exact no_augment5 hG1 hG2 hmax (enumG i).property (enumG j).property (hgne hij)
        (hL i) (hL j) hxU hyU hxy hLdis hxR hyR
    have hnomerge : ∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
        (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
        ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B := fun i j hij hLdis x hxU hxR1 hxR2 =>
      no_merge_remainders hG1 hG2 hmax (enumG i).property (enumG j).property (hgne hij)
        (hL i) (hL j) hxU hLdis hxR1 hxR2
    have hWsub : U ∪ univ.image L ⊆ K := union_subset hUK (by intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hLK i)
    have hWsize : ∀ A ∈ U ∪ univ.image L, 2 ≤ A.card := fun A hA => by have := size A (hWsub hA); omega
    have hWlin : ∀ A ∈ U ∪ univ.image L, ∀ B ∈ U ∪ univ.image L, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB => linear A (hWsub hA) B (hWsub hB)
    refine ⟨G, hG1, hG2, hmax, k, L, R, U, hLK, hRK, hRcard, hLnotR, hdisj_in, hdisj_out,
      hinjL, hUK, hdisjU, hUmeet, hLmeet', hsav_eq, hKeq, hno5, hnomerge, ?_⟩
    have hdep := incidence_dependence U L hinjL hLnotU hbig
    rcases hdep with ⟨g, hgnz, hsum0, hcol0⟩ | ⟨hdef1, hnoW, g, hgnz, hsumPos, hcol0⟩
    · right
      obtain ⟨hrowU, hrowV⟩ := row_equations U L hinjL hLnotU hWsize hWlin hUmeet hLmeet' g hcol0
      let Li (i : Fin k) : (U ∪ univ.image L : Finset _) := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
      have hgU0 : ∀ A : (U ∪ univ.image L : Finset _), A.val ∈ U → g A = 0 := by
        intro A hAU
        have hrA := hrowU A hAU
        rw [hsum0, zero_add] at hrA
        have hw : (0 : ℝ) < (A.val.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ A.val.card := by exact_mod_cast hWsize A.val A.property
          linarith
        exact (mul_eq_zero.mp hrA).resolve_left hw.ne'
      let f : Fin k → ℝ := fun i => g (Li i)
      have hfsum0 : ∑ i : Fin k, f i = 0 := by
        have hsplit : ∑ B : (U ∪ univ.image L : Finset _), g B =
            (∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∈ U), g B) +
            (∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∉ U), g B) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have h1 : ∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∈ U), g B = 0 :=
          sum_eq_zero fun B hB => hgU0 B (mem_filter.mp hB).2
        have h2 : ∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∉ U), g B = ∑ i : Fin k, f i := by
          symm
          refine Finset.sum_nbij Li ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i _; exact mem_filter.mpr ⟨mem_univ _, hLnotU i⟩
          · intro a _ b _ hab; exact hinjL (congrArg Subtype.val hab)
          · intro B hB
            have hnotU : B.val ∉ U := (mem_filter.mp hB).2
            have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hnotU
            obtain ⟨i, _, hi⟩ := mem_image.mp hBV
            exact ⟨i, mem_univ _, Subtype.ext hi⟩
        linarith
      have hfcol0 : ∀ x : Fin n, ∑ i : Fin k, f i * (if x ∈ L i then (1 : ℝ) else 0) = 0 := by
        intro x
        have hcx := hcol0 x
        have hsplit : ∑ B : (U ∪ univ.image L : Finset _), g B * (if x ∈ B.val then (1 : ℝ) else 0) =
            (∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∈ U),
              g B * (if x ∈ B.val then (1 : ℝ) else 0)) +
            (∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∉ U),
              g B * (if x ∈ B.val then (1 : ℝ) else 0)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have h1 : ∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∈ U),
            g B * (if x ∈ B.val then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun B hB => by rw [hgU0 B (mem_filter.mp hB).2, zero_mul]
        have h2 : ∑ B ∈ (univ : Finset (U ∪ univ.image L : Finset _)).filter (fun B => B.val ∉ U),
            g B * (if x ∈ B.val then (1 : ℝ) else 0) = ∑ i : Fin k, f i * (if x ∈ L i then (1 : ℝ) else 0) := by
          symm
          refine Finset.sum_nbij Li ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i _; exact mem_filter.mpr ⟨mem_univ _, hLnotU i⟩
          · intro a _ b _ hab; exact hinjL (congrArg Subtype.val hab)
          · intro B hB
            have hnotU : B.val ∉ U := (mem_filter.mp hB).2
            have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hnotU
            obtain ⟨i, _, hi⟩ := mem_image.mp hBV
            exact ⟨i, mem_univ _, Subtype.ext hi⟩
        linarith
      have hfnz : ∃ i : Fin k, f i ≠ 0 := by
        obtain ⟨A, hA⟩ := hgnz
        have hnotU : A.val ∉ U := fun hAU => hA (hgU0 A hAU)
        have hAV : A.val ∈ univ.image L := (mem_union.mp A.property).resolve_left hnotU
        obtain ⟨i, _, hi⟩ := mem_image.mp hAV
        have hAeq : A = Li i := Subtype.ext hi.symm
        exact ⟨i, by change g (Li i) ≠ 0; rwa [← hAeq]⟩
      have hfpos : ∃ i : Fin k, 0 < f i := by
        by_contra! hall
        obtain ⟨i, hi⟩ := hfnz
        have hlt : f i < 0 := lt_of_le_of_ne (hall i) hi
        have hle : ∑ j ∈ univ.erase i, f j ≤ 0 := sum_nonpos fun j _ => hall j
        rw [← add_sum_erase _ _ (mem_univ i)] at hfsum0
        linarith
      have hfneg : ∃ i : Fin k, 0 < -f i := by
        by_contra! hall
        obtain ⟨i, hi⟩ := hfnz
        have hgt : 0 < f i := lt_of_le_of_ne (by linarith [hall i]) hi.symm
        have hge : 0 ≤ ∑ j ∈ univ.erase i, f j := sum_nonneg fun j _ => by linarith [hall j]
        rw [← add_sum_erase _ _ (mem_univ i)] at hfsum0
        linarith
      have hfrow (i : Fin k) : (0 : ℝ) + (((L i).card : ℝ) - 1) * f i =
          ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), f j := by
        have hrV := hrowV i; rw [hsum0] at hrV; exact hrV
      have hnfrow (i : Fin k) : (0 : ℝ) + (((L i).card : ℝ) - 1) * (-f i) =
          ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), (-f j) := by
        have := hfrow i; rw [Finset.sum_neg_distrib]; linarith
      obtain ⟨SP, _, _, hSPsub, _, hSPcard, _⟩ :=
        positive_star_of_row_eq hr L (fun i => size (L i) (hLK i)) f 0 le_rfl hfpos hfrow
      obtain ⟨SQ, _, _, hSQsub, _, hSQcard, _⟩ :=
        positive_star_of_row_eq hr L (fun i => size (L i) (hLK i)) (fun i => -f i) 0 le_rfl hfneg hnfrow
      have hPQdisj : Disjoint SP SQ := by
        refine disjoint_left.mpr fun a haP haQ => ?_
        have h1 : 0 < f a := (mem_filter.mp (hSPsub haP)).2
        have h2 : 0 < -f a := (mem_filter.mp (hSQsub haQ)).2
        linarith
      have h2rk : 2 * r ≤ k := by
        have h1 : SP.card + SQ.card = (SP ∪ SQ).card := (card_union_of_disjoint hPQdisj).symm
        have h2 : (SP ∪ SQ).card ≤ k := by simpa using card_le_univ (SP ∪ SQ)
        omega
      exact ⟨by omega, hbig, h2rk, f, hfnz, hfsum0, hfcol0⟩
    · left
      obtain ⟨hrowU, hrowV⟩ := row_equations U L hinjL hLnotU hWsize hWlin hUmeet hLmeet' g hcol0
      let Li (i : Fin k) : (U ∪ univ.image L : Finset _) := ⟨L i, mem_union_right U (mem_image_of_mem L (mem_univ i))⟩
      let T : ℝ := ∑ B : (U ∪ univ.image L : Finset _), g B
      let f : Fin k → ℝ := fun i => g (Li i)
      have hgUneg : ∀ A : (U ∪ univ.image L : Finset _), A.val ∈ U → g A < 0 := by
        intro A hAU
        have hrA := hrowU A hAU
        have hw : (0 : ℝ) < (A.val.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ A.val.card := by exact_mod_cast hWsize A.val A.property
          linarith
        by_contra! hge
        have : 0 ≤ ((A.val.card : ℝ) - 1) * g A := mul_nonneg hw.le hge
        linarith
      have hfpos : ∃ i : Fin k, 0 < f i := by
        by_contra! hall
        have hle0 : T ≤ 0 := by
          dsimp [T]
          refine sum_nonpos fun B _ => ?_
          by_cases hBU : B.val ∈ U
          · exact (hgUneg B hBU).le
          · have hBV : B.val ∈ univ.image L := (mem_union.mp B.property).resolve_left hBU
            obtain ⟨i, _, hi⟩ := mem_image.mp hBV
            have hBeq : B = Li i := Subtype.ext hi.symm
            rw [hBeq]
            exact hall i
        linarith
      have hfrow (i : Fin k) : T + (((L i).card : ℝ) - 1) * f i =
          ∑ j ∈ univ.filter (fun j : Fin k => Disjoint (L i) (L j)), f j := hrowV i
      obtain ⟨SP, i₀, hi₀SP, _, hSPstar, _, hSPcard1⟩ :=
        positive_star_of_row_eq hr L (fun i => size (L i) (hLK i)) f T hsumPos.le hfpos hfrow
      have hSPcard : r + 1 ≤ SP.card := hSPcard1 hsumPos
      have hkge : r + 1 ≤ k := hSPcard.trans (by simpa using card_le_univ SP)
      obtain ⟨hinc, hne1, hne2⟩ := branch1_incidence_and_n_bounds hr K size linear L U hLK hinjL hUK
        hLnotU hUmeet hLmeet' (by omega) hnoW g hsumPos hcol0
      exact ⟨by omega, hinc, hne1, hne2, hdef1, hkge, hnoW, SP, i₀, hi₀SP, hSPcard, hSPstar⟩

end E19GroupPack

end

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-- Branch 1 (Strictly non-uniform, deficiency 1, non-unit-weightable, positive star of size `≥ r + 1`):
Armed with `2*r^2 - r ≤ n`, quadratic excess, linear ratio, Theorem N-CS (`2n - O(n^{4/5})`),
general `t = 1` matching peeling, and `∃ A ∈ K, r < A.card`. -/
def H1 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
  n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  n + 2*r*r - 2*r + 1 ≤ K.card → (5*r - 4)*n < (3*r - 2)*K.card →
  (K.card ≤ 2*n → (r - 1)^2*(2*n - K.card)^5 < 6*r^2*n^4) →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
    n + 2*r*(r - 1) + M.card < K.card + 3) →
  (∃ A ∈ K, r < A.card) →
  ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
    (U : Finset (Finset (Fin n))),
  (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
  (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
  (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
  Function.Injective L → U ⊆ K → (∀ i, Disjoint (insert (L i) (R i)) U) →
  (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) →
  K.card = U.card + k + (∑ i : Fin k, (R i).card) →
  U.card + k = n + 1 → r + 1 ≤ k →
  (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) →
  (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) →
  (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
    (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
    ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) →
  (∃ (S : Finset (Fin k)) (i₀ : Fin k), i₀ ∈ S ∧ r + 1 ≤ S.card ∧
    ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) →
  ∃ G' : Finset (Finset (Finset (Fin n))),
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

/-- Branch 2 (Strictly non-uniform, zero-mass incidence dependence on `image L`, `2*r ≤ k`):
Armed with `2*r^2 - r ≤ n`, quadratic excess, linear ratio, Theorem N-CS (`2n - O(n^{4/5})`),
general `t = 1` matching peeling, and `∃ A ∈ K, r < A.card`. -/
def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
  n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  n + 2*r*r - 2*r + 1 ≤ K.card → (5*r - 4)*n < (3*r - 2)*K.card →
  (K.card ≤ 2*n → (r - 1)^2*(2*n - K.card)^5 < 6*r^2*n^4) →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
    n + 2*r*(r - 1) + M.card < K.card + 3) →
  (∃ A ∈ K, r < A.card) →
  ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
    (U : Finset (Finset (Fin n))),
  (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
  (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
  (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
  Function.Injective L → U ⊆ K → (∀ i, Disjoint (insert (L i) (R i)) U) →
  (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) →
  K.card = U.card + k + (∑ i : Fin k, (R i).card) →
  n < U.card + k → 2 * r ≤ k →
  (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) →
  (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
    (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
    ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) →
  (∃ g : Fin k → ℝ, (∃ i, g i ≠ 0) ∧ (∑ i, g i) = 0 ∧
    ∀ x : Fin n, ∑ i, g i * (if x ∈ L i then (1 : ℝ) else 0) = 0) →
  ∃ G' : Finset (Finset (Finset (Fin n))),
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

/-- Branch 3 (Pure `r`-uniform, zero-mass incidence dependence on `image L`, `2*r ≤ k`):
Armed with `2*r^2 - r ≤ n`, Theorem U1 (`2*n + 2 ≤ |K|`), Theorem U1-M (`2*n + |M| ≤ |K| + 1`),
and Theorem U+ 3-peeling (`2*n + T + 1 ≤ |K|` up to `~2.5*n`). -/
def H3 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
  n ≤ r*((n-r)/(r-1)) → (∀ A ∈ K, A.card = r) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  2*n + 2 ≤ K.card →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → 2*n + M.card ≤ K.card + 1) →
  (∀ T : ℕ, 1 + r*((n - r)/(r - 1)) + max ((n - r - 1)/(r - 1)) (r*r - r + 1) + 2*T ≤ 2*n →
    max ((n - 1)/(r - 1)) (r*r - r + 1) + T ≤ n →
    2*(r - 1)*T + (r - 1)*(2*r*r - 1) < (r - 2)*n → 2*n + T + 1 ≤ K.card) →
  ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
    (U : Finset (Finset (Fin n))),
  (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
  (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
  (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
  Function.Injective L → U ⊆ K → (∀ i, Disjoint (insert (L i) (R i)) U) →
  (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) →
  K.card = U.card + k + (∑ i : Fin k, (R i).card) →
  n < U.card + k → 2 * r ≤ k →
  (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) →
  (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
    (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
    ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) →
  (∃ g : Fin k → ℝ, (∃ i, g i ≠ 0) ∧ (∑ i, g i) = 0 ∧
    ∀ x : Fin n, ∑ i, g i * (if x ∈ L i then (1 : ℝ) else 0) = 0) →
  ∃ G' : Finset (Finset (Finset (Fin n))),
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

section

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro branch1 branch2 branch3 n r K hr _gap pack witness size linear degree _ _ _ three _
  by_cases hn_band : n ≤ 2 * r * r - r - 1
  · exact E19Wave5.pair_color_of_n_le_cutoff K hr hn_band size linear
  have hn_ge : 2 * r * r - r ≤ n := by omega
  by_cases hK_quad : K.card ≤ n + 2 * r * (r - 1)
  · exact E19Wave5.pair_color_of_card_le_quad K hr size linear hK_quad
  have hK_big : n + 2 * r * r - 2 * r + 1 ≤ K.card := by
    have hmul : 2 * r * (r - 1) = 2 * r * r - 2 * r := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have h2r : 2 * r ≤ 2 * r * r := by nlinarith
    omega
  by_cases hK_ratio : (3 * r - 2) * K.card ≤ (5 * r - 4) * n
  · exact E19Wave5.pair_color_of_card_le_linear_frac K (by omega) size linear hK_ratio
  have hK_ratio_gt : (5 * r - 4) * n < (3 * r - 2) * K.card := by omega
  by_cases hncs : K.card ≤ 2 * n ∧ 6 * r ^ 2 * n ^ 4 ≤ (r - 1) ^ 2 * (2 * n - K.card) ^ 5
  · exact E19Wave5.theorem_ncs_pair_color K (by omega) size linear hncs.1 hncs.2
  have hncs_gt : K.card ≤ 2 * n → (r - 1) ^ 2 * (2 * n - K.card) ^ 5 < 6 * r ^ 2 * n ^ 4 := by
    intro hle; by_contra hge; exact hncs ⟨hle, by omega⟩
  by_cases ht1m : ∃ M ⊆ K, M.Nonempty ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      K.card + 3 ≤ n + 2 * r * (r - 1) + M.card
  · obtain ⟨M, hMK, hMne, hMdisj, hcard⟩ := ht1m
    exact E19Wave5.theorem_t1_quad_peel K M hr size linear hMK hMne hMdisj hcard
  have ht1m_gt : ∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
      n + 2 * r * (r - 1) + M.card < K.card + 3 := by
    intro M hMK hMne hMdisj; by_contra hle; exact ht1m ⟨M, hMK, hMne, hMdisj, by omega⟩
  rcases E19GroupPack.colorable_or_packing_obstruction hr K size linear with hcol | hobs
  · exact hcol
  · obtain ⟨G, hG1, hG2, hmax, k, L, R, U, hLK, hRK, hRcard, hLnotR, hdisj_in, hdisj_out,
      hinjL, hUK, hdisjU, hUmeet, hLmeet', hsav_eq, hKeq, hno5, hnomerge, hbr⟩ := hobs
    rcases hbr with ⟨_, _, _, _, hdef1, hkge, hnoW, hstar⟩ | ⟨_, hbig, h2rk, hzero⟩
    · have hnonunif : ∃ A ∈ K, r < A.card := by
        by_contra hall; push Not at hall
        apply hnoW
        refine ⟨fun _ => ((r : ℝ))⁻¹, fun A hA => ?_⟩
        have hAK : A ∈ K := by
          rcases mem_union.mp hA with hAU | hAL
          · exact hUK hAU
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hAL; exact hLK i
        have hEq : A.card = r := le_antisymm (hall A hAK) (size A hAK)
        rw [sum_const, nsmul_eq_mul, hEq]
        exact mul_inv_cancel₀ (by positivity : (r : ℝ) ≠ 0)
      obtain ⟨G', hG'1, hG'2, hsav'⟩ := branch1 n r K hr hn_ge pack witness size linear degree three
        hK_big hK_ratio_gt hncs_gt ht1m_gt hnonunif k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out
        hinjL hUK hdisjU hUmeet hLmeet' hKeq hdef1 hkge hnoW hno5 hnomerge hstar
      have hsav_lt : (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card := by omega
      exact ((hmax G' hG'1 hG'2).not_gt (E19GroupPack.score_lt_of_saving_lt hG1 hG2 hsav_lt)).elim
    · by_cases hunif : ∀ A ∈ K, A.card = r
      · by_cases hu1 : K.card ≤ 2 * n + 1
        · exact E19Wave5.theorem_u_2n_plus_1 K hr hunif linear hu1
        have hu1_gt : 2 * n + 2 ≤ K.card := by omega
        by_cases hu1m : ∃ M ⊆ K, M.Nonempty ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
            K.card ≤ 2 * n + M.card - 2
        · obtain ⟨M, hMK, hMne, hMdisj, hcard⟩ := hu1m
          exact E19Wave5.theorem_u_one_matching_past_2n K M hr hunif linear hMK hMne hMdisj hcard
        have hu1m_gt : ∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
            2 * n + M.card ≤ K.card + 1 := by
          intro M hMK hMne hMdisj
          have hMpos : 1 ≤ M.card := Finset.card_pos.mpr hMne
          by_contra hlt; exact hu1m ⟨M, hMK, hMne, hMdisj, by omega⟩
        by_cases huplus : ∃ T : ℕ,
            1 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) + 2 * T ≤ 2 * n ∧
            max ((n - 1) / (r - 1)) (r * r - r + 1) + T ≤ n ∧
            2 * (r - 1) * T + (r - 1) * (2 * r * r - 1) < (r - 2) * n ∧
            K.card ≤ 2 * n + T
        · obtain ⟨T, hC1, hC2, hC3, hcard⟩ := huplus
          exact E19Wave5.theorem_u_plus_peeling K hr hunif linear hC1 hC2 hC3 hcard
        have huplus_gt : ∀ T : ℕ,
            1 + r * ((n - r) / (r - 1)) + max ((n - r - 1) / (r - 1)) (r * r - r + 1) + 2 * T ≤ 2 * n →
            max ((n - 1) / (r - 1)) (r * r - r + 1) + T ≤ n →
            2 * (r - 1) * T + (r - 1) * (2 * r * r - 1) < (r - 2) * n →
            2 * n + T + 1 ≤ K.card := by
          intro T hC1 hC2 hC3; by_contra hlt; exact huplus ⟨T, hC1, hC2, hC3, by omega⟩
        obtain ⟨G', hG'1, hG'2, hsav'⟩ := branch3 n r K hr hn_ge pack hunif linear degree three
          hu1_gt hu1m_gt huplus_gt k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out hinjL hUK
          hdisjU hUmeet hLmeet' hKeq hbig h2rk hno5 hnomerge hzero
        have hsav_lt : (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card := by omega
        exact ((hmax G' hG'1 hG'2).not_gt (E19GroupPack.score_lt_of_saving_lt hG1 hG2 hsav_lt)).elim
      · have hnonunif : ∃ A ∈ K, r < A.card := by
          push Not at hunif
          obtain ⟨A, hAK, hne⟩ := hunif
          have hge := size A hAK
          exact ⟨A, hAK, by omega⟩
        obtain ⟨G', hG'1, hG'2, hsav'⟩ := branch2 n r K hr hn_ge pack witness size linear degree three
          hK_big hK_ratio_gt hncs_gt ht1m_gt hnonunif k L R U hLK hRK hRcard hLnotR hdisj_in hdisj_out
          hinjL hUK hdisjU hUmeet hLmeet' hKeq hbig h2rk hno5 hnomerge hzero
        have hsav_lt : (G.biUnion id).card - G.card < (G'.biUnion id).card - G'.card := by omega
        exact ((hmax G' hG'1 hG'2).not_gt (E19GroupPack.score_lt_of_saving_lt hG1 hG2 hsav_lt)).elim

end

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1
