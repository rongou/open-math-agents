import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R3.H2.R1.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R3.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1_H3

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

private lemma od_lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      ↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma od_pair_bound (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, od_card_P (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (od_line_eq_of_two (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S

private lemma od_lineSum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card := by
  rw [Finset.sum_congr rfl (fun L hL => od_card_P (hA L hL)), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma od_lines_finset (S : Finset ℝ²) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (A : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 4 (S : Set ℝ²) := by
  refine ⟨((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²)), ?_⟩
  ext L
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  · intro h
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (od_lines_subset_image 4 S h), h⟩)

private lemma od_t4_pair (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * U.card - U.card := by
  obtain ⟨A, hA⟩ := od_lines_finset U
  rw [← hA, Set.ncard_coe_finset]
  exact od_pair_bound U A (fun L hL => by rw [← hA]; exact Finset.mem_coe.mpr hL)

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1.H3 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1.H3
  intro k
  let T : ZMod 12 → Fin 3 := fun u => (![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2] : Fin 12 → Fin 3) u
  let g : ℕ → Fin 3 := fun a => T (a : ZMod 12)
  have base : ∀ u v : ZMod 12, v ≠ 0 → T u = T (u + v) → T (u + v) = T (u + v + v) → False := by
    set_option maxRecDepth 100000 in decide
  have base' : ∀ x s : ℕ, s % 12 ≠ 0 → g x = g (x + s) → g (x + s) = g (x + 2 * s) → False := by
    intro x s hs h1 h2
    have hv : (s : ZMod 12) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff (ZMod 12) 12] at h0
      omega
    have h1' : T ((x : ℕ) : ZMod 12) = T (((x : ℕ) : ZMod 12) + ((s : ℕ) : ZMod 12)) := by
      rw [← Nat.cast_add]
      exact h1
    have h2' : T (((x : ℕ) : ZMod 12) + ((s : ℕ) : ZMod 12)) =
        T (((x : ℕ) : ZMod 12) + ((s : ℕ) : ZMod 12) + ((s : ℕ) : ZMod 12)) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show x + s + s = x + 2 * s by ring]
      exact h2
    exact base _ _ hv h1' h2'
  refine ⟨fun a => finFunctionFinEquiv (fun i : Fin k => g (a / 12 ^ (i : ℕ))), ?_⟩
  intro a t h1 h2
  have f1 := finFunctionFinEquiv.injective h1
  have f2 := finFunctionFinEquiv.injective h2
  by_contra hnd
  classical
  have hex : ∃ i, ¬ 12 ^ (i + 1) ∣ t := ⟨k - 1, by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp at hnd
    · rwa [Nat.sub_add_cancel hk]⟩
  obtain ⟨i0, hi0def⟩ : ∃ i0, i0 = Nat.find hex := ⟨_, rfl⟩
  have hi0 : ¬ 12 ^ (i0 + 1) ∣ t := by rw [hi0def]; exact Nat.find_spec hex
  have hdi : 12 ^ i0 ∣ t := by
    rcases Nat.eq_zero_or_pos i0 with h0 | h0
    · rw [h0, pow_zero]
      exact one_dvd t
    · have h3 := Nat.find_min hex (show i0 - 1 < Nat.find hex by omega)
      rw [not_not, Nat.sub_add_cancel h0] at h3
      exact h3
  have hik : i0 < k := by
    by_contra h
    push_neg at h
    exact hnd ((pow_dvd_pow 12 h).trans hdi)
  obtain ⟨s, hs⟩ := hdi
  have hs12 : s % 12 ≠ 0 := by
    intro h
    apply hi0
    rw [hs, pow_succ]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)
  have e1 : g (a / 12 ^ i0) = g ((a + t) / 12 ^ i0) := congrFun f1 ⟨i0, hik⟩
  have e2 : g ((a + t) / 12 ^ i0) = g ((a + 2 * t) / 12 ^ i0) := congrFun f2 ⟨i0, hik⟩
  have hpos : 0 < 12 ^ i0 := by positivity
  have hd1 : (a + t) / 12 ^ i0 = a / 12 ^ i0 + s := by
    rw [hs, show 12 ^ i0 * s = s * 12 ^ i0 by ring, Nat.add_mul_div_right _ _ hpos]
  have hd2 : (a + 2 * t) / 12 ^ i0 = a / 12 ^ i0 + 2 * s := by
    rw [hs, show 2 * (12 ^ i0 * s) = (2 * s) * 12 ^ i0 by ring, Nat.add_mul_div_right _ _ hpos]
  rw [hd1] at e1 e2
  rw [hd2] at e2
  exact base' _ _ hs12 e1 e2

end ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1.H3 := ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1_H3.leaf
