import OMAReductions.R_mo_387264_R1
import Mathlib

/-!
* **Upper bound.** Split a feasible family by set size. For each `1 ≤ r ≤ k ≤ n/2`, the sets of
  size `r` form an intersecting `r`-uniform family. By Erdős–Ko–Rado (`erdos_ko_rado`) there are at
  most `C(n-1, r-1)` of them. If `∅` belongs to the family, then the family is `{∅}`.
* **Lower bound.** The star `{A : 0 ∈ A, |A| ≤ k}` is feasible. Its sets of size `r` correspond to
  the `(r-1)`-subsets of `[n] \ {0}` (via `A ↦ A.erase 0`), so it has exactly
  `Σ_{r=1}^k C(n-1, r-1)` members. For `k = 0` the family `{∅}` gives `1`.
-/

namespace OMA.P387264

open OMA.S_mo_387264 Finset

/-- Splitting a family of sets of sizes in `[1, k]` by size. -/
lemma card_layers {n k : ℕ} (F : Finset (Finset (Fin n))) (h : ∀ A ∈ F, 1 ≤ A.card ∧ A.card ≤ k) :
    F.card = ∑ r ∈ Icc 1 k, (F.filter fun A => A.card = r).card := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := Icc 1 k)]
  intro A hA
  exact mem_Icc.mpr (h A hA)

lemma upper (n k : ℕ) (hnk : 2 * k ≤ n) (F : Finset (Finset (Fin n))) (hF : feasible n k F) :
    F.card ≤ bound n k := by
  obtain ⟨hcard, hpair⟩ := hF
  by_cases he : ∅ ∈ F
  · have hF1 : F = {∅} := by
      ext A
      simp only [mem_singleton]
      constructor
      · intro hA
        by_contra hne
        exact hpair hA he hne (disjoint_empty_right A)
      · rintro rfl
        exact he
    rw [hF1, card_singleton]
    unfold bound
    split_ifs with hk
    · exact le_rfl
    · calc 1 = (n - 1).choose (1 - 1) := by simp
        _ ≤ ∑ r ∈ Icc 1 k, (n - 1).choose (r - 1) :=
          single_le_sum (f := fun r => (n - 1).choose (r - 1)) (fun _ _ => Nat.zero_le _)
            (show 1 ∈ Icc 1 k from mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hF0 : F = ∅ := by
        ext A
        simp only [notMem_empty, iff_false]
        intro hA
        have h0 := card_eq_zero.mp (Nat.le_zero.mp (hcard A hA))
        subst h0
        exact he hA
      simp [hF0, bound]
    · have hpos : ∀ A ∈ F, 1 ≤ A.card ∧ A.card ≤ k := by
        intro A hA
        refine ⟨?_, hcard A hA⟩
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        rw [card_eq_zero] at h0
        subst h0
        exact he hA
      rw [card_layers F hpos, bound, if_neg (by omega)]
      apply sum_le_sum
      intro r hr
      have hr' := mem_Icc.mp hr
      apply erdos_ko_rado
      · intro a ha b hb
        simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
        by_cases hab : a = b
        · subst hab
          rw [disjoint_self]
          intro h
          rw [h, bot_eq_empty, card_empty] at ha
          omega
        · exact hpair ha.1 hb.1 hab
      · intro a ha
        simp only [coe_filter, Set.mem_ofPred_eq] at ha
        exact ha.2
      · omega

/-- The `r`-sets containing a fixed point. -/
lemma card_layer (n r : ℕ) (z : Fin n) (hr : 1 ≤ r) :
    (univ.filter fun A : Finset (Fin n) => z ∈ A ∧ A.card = r).card = (n - 1).choose (r - 1) := by
  have hc : (univ.erase z).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
  rw [← hc, ← card_powersetCard]
  apply card_nbij' (fun A => A.erase z) (fun B => insert z B)
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
    simp only [mem_coe, mem_powersetCard]
    refine ⟨erase_subset_erase z (subset_univ A), ?_⟩
    rw [card_erase_of_mem hA.1, hA.2]
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have hz : z ∉ B := fun h => by simpa using hB.1 h
    refine ⟨mem_insert_self z B, ?_⟩
    rw [card_insert_of_notMem hz, hB.2]
    omega
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
    exact insert_erase hA.1
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    have hz : z ∉ B := fun h => by simpa using hB.1 h
    exact erase_insert hz

lemma lower (n k : ℕ) (hnk : 2 * k ≤ n) :
    ∃ F : Finset (Finset (Fin n)), feasible n k F ∧ F.card = bound n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨{∅}, ⟨fun A hA => by simp at hA; simp [hA], ?_⟩, by simp [bound]⟩
    simp
  · have hn : 0 < n := by omega
    set z : Fin n := ⟨0, hn⟩
    refine ⟨univ.filter fun A => z ∈ A ∧ A.card ≤ k, ⟨fun A hA => (mem_filter.mp hA).2.2, ?_⟩, ?_⟩
    · intro A hA B hB _ hAB
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA hB
      exact disjoint_left.mp hAB hA.1 hB.1
    · rw [card_layers _ (fun A hA => ⟨card_pos.mpr ⟨z, (mem_filter.mp hA).2.1⟩,
        (mem_filter.mp hA).2.2⟩), bound, if_neg (by omega)]
      refine sum_congr rfl fun r hr => ?_
      have hr' := mem_Icc.mp hr
      rw [← card_layer n r z hr'.1, filter_filter]
      congr 1
      apply filter_congr
      intro A _
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, h2⟩

end OMA.P387264

theorem S6Wrap_mo_387264.rootMain : type_of% @OMA.S_mo_387264.main := by
  intro n k hnk
  obtain ⟨F, hF, hc⟩ := OMA.P387264.lower n k hnk
  refine ⟨⟨F, hF, hc⟩, ?_⟩
  rintro s ⟨G, hG, rfl⟩
  exact OMA.P387264.upper n k hnk G hG

theorem OMA.solution : OMA.R_mo_387264_R1.H2 := by
  intro n k hnk m hm
  exact (S6Wrap_mo_387264.rootMain n k hnk).2 hm
