import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3
open Finset
namespace OMAProof81513H1
open EuclideanGeometry
open scoped Classical
lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

lemma l4_fin (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply Set.Finite.subset (finite_toSet ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])))
  intro L hL
  obtain ⟨p, hp, q, hq, -, he⟩ := l4_det hL
  rw [coe_image]
  exact ⟨(p, q), mem_coe.mpr (mem_product.mpr ⟨hp, hq⟩), he⟩

theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3.H1 := by
  intro s hs T B hT2 h5 hBT U hTU hlines hanch hgen
  have hUT : U ⊆ T := sdiff_subset
  have hUle : U.card ≤ T.card := card_le_card hUT
  set L4 := (l4_fin U).toFinset with hL4
  have hL4m : ∀ L, L ∈ L4 ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L => Set.Finite.mem_toFinset _
  have hL4card : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = L4.card :=
    Set.ncard_eq_toFinset_card _ (l4_fin U)
  rw [hL4card] at hlines
  set D : ℝ² → ℕ := fun p => (L4.filter (fun L => p ∈ L)).card with hD
  -- double count
  have hsum : ∑ p ∈ U, D p = 4 * L4.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L) (s := U) (t := L4)
    simp only [bipartiteAbove, bipartiteBelow] at h
    rw [hD]
    dsimp only
    rw [h]
    rw [sum_congr rfl (fun L hL => l4_four ((hL4m L).mp hL)), sum_const, smul_eq_mul,
      mul_comm]
  -- degree cap
  have hdeg : ∀ p ∈ U, 3 * D p + 1 ≤ U.card := by
    intro p hp
    have hdisj : (L4.filter (fun L => p ∈ L) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (U.filter (fun x => x ∈ L)).erase p) := by
      intro L hL M hM hne
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      obtain ⟨hxp, hx⟩ := mem_erase.mp hx
      obtain ⟨-, hx'⟩ := mem_erase.mp hx'
      have hL' := mem_filter.mp (mem_coe.mp hL)
      have hM' := mem_filter.mp (mem_coe.mp hM)
      apply hne
      rw [← line_eq_of_two ((hL4m L).mp hL'.1) hL'.2 (mem_filter.mp hx).2 (Ne.symm hxp),
        line_eq_of_two ((hL4m M).mp hM'.1) hM'.2 (mem_filter.mp hx').2 (Ne.symm hxp)]
    have hsub : (L4.filter (fun L => p ∈ L)).biUnion (fun L => (U.filter (fun x => x ∈ L)).erase p)
        ⊆ U.erase p := by
      intro x hx
      obtain ⟨L, -, hx⟩ := mem_biUnion.mp hx
      obtain ⟨hxp, hx⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨hxp, (mem_filter.mp hx).1⟩
    have h1 := card_le_card hsub
    rw [card_biUnion hdisj, card_erase_of_mem hp] at h1
    have h3 : ∀ L ∈ L4.filter (fun L => p ∈ L), ((U.filter (fun x => x ∈ L)).erase p).card = 3 := by
      intro L hL
      have hL' := mem_filter.mp hL
      rw [card_erase_of_mem (mem_filter.mpr ⟨hp, hL'.2⟩), l4_four ((hL4m L).mp hL'.1)]
    rw [sum_congr rfl h3, sum_const, smul_eq_mul] at h1
    have : 1 ≤ U.card := card_pos.mpr ⟨p, hp⟩
    rw [hD]; dsimp only
    omega
  -- high degree points
  set U' := U.filter (fun p => 3 * U.card ≤ 2 * s * D p) with hU'
  have hsplit : ∑ p ∈ U', D p + ∑ p ∈ U.filter (fun p => ¬ 3 * U.card ≤ 2 * s * D p), D p =
      ∑ p ∈ U, D p := sum_filter_add_sum_filter_not _ _ _
  have hlow : 2 * s * ∑ p ∈ U.filter (fun p => ¬ 3 * U.card ≤ 2 * s * D p), D p ≤
      U.card * (3 * U.card) := by
    rw [mul_sum]
    calc ∑ p ∈ U.filter (fun p => ¬ 3 * U.card ≤ 2 * s * D p), 2 * s * D p
        ≤ ∑ _p ∈ U.filter (fun p => ¬ 3 * U.card ≤ 2 * s * D p), 3 * U.card :=
          sum_le_sum (fun p hp => le_of_lt (not_le.mp (mem_filter.mp hp).2))
      _ = (U.filter (fun p => ¬ 3 * U.card ≤ 2 * s * D p)).card * (3 * U.card) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ U.card * (3 * U.card) := Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hhigh : 3 * ∑ p ∈ U', D p ≤ U'.card * U.card := by
    rw [mul_sum]
    calc ∑ p ∈ U', 3 * D p ≤ ∑ _p ∈ U', U.card :=
          sum_le_sum (fun p hp => by
            have := hdeg p (mem_filter.mp hp).1; omega)
      _ = U'.card * U.card := by rw [sum_const, smul_eq_mul]
  have hTsq : U.card ^ 2 ≤ T.card ^ 2 := Nat.pow_le_pow_left hUle 2
  -- anchors
  have hBpairs : 2 * U.card ≤ B.card * (B.card - 1) := by
    set E := B.powersetCard 2 with hE
    have hE2 : ∀ e ∈ E, (U.filter (fun p => p ∈ affineSpan ℝ (e : Set ℝ²))).card ≤ 2 := by
      intro e he
      obtain ⟨heB, he2⟩ := mem_powersetCard.mp he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
      rw [coe_pair]
      exact hanch a (heB (by simp)) b (heB (by simp)) hab
    have hN : ∀ p ∈ U, 2 ≤ (E.filter (fun e : Finset ℝ² => p ∈ affineSpan ℝ (e : Set ℝ²))).card := by
      intro p hp
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, -, -, -, -, hcd, hne, hpab, hpcd⟩ := hgen p hp
      have m1 : ({a, b} : Finset ℝ²) ∈ E.filter (fun e : Finset ℝ² => p ∈ affineSpan ℝ (e : Set ℝ²)) := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hab⟩, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [coe_pair]; exact hpab
      have m2 : ({c, d} : Finset ℝ²) ∈ E.filter (fun e : Finset ℝ² => p ∈ affineSpan ℝ (e : Set ℝ²)) := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hcd⟩, ?_⟩
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [coe_pair]; exact hpcd
      have hne' : ({a, b} : Finset ℝ²) ≠ {c, d} := by
        intro h
        apply hne
        have := congrArg (fun e : Finset ℝ² => affineSpan ℝ (e : Set ℝ²)) h
        simpa only [coe_pair] using this
      have hsub : ({{a, b}, {c, d}} : Finset (Finset ℝ²)) ⊆
          E.filter (fun e : Finset ℝ² => p ∈ affineSpan ℝ (e : Set ℝ²)) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact m1
        · exact m2
      have := card_le_card hsub
      rwa [card_pair hne'] at this
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (p : ℝ²) (e : Finset ℝ²) => p ∈ affineSpan ℝ (e : Set ℝ²)) (s := U) (t := E)
    simp only [bipartiteAbove, bipartiteBelow] at h
    have h1 : ∑ _p ∈ U, 2 ≤ ∑ p ∈ U, (E.filter (fun e : Finset ℝ² => p ∈ affineSpan ℝ (e : Set ℝ²))).card :=
      sum_le_sum hN
    have h2 : ∑ e ∈ E, (U.filter (fun p => p ∈ affineSpan ℝ (e : Set ℝ²))).card ≤ ∑ _e ∈ E, 2 :=
      sum_le_sum hE2
    rw [sum_const, smul_eq_mul] at h1 h2
    rw [hE, card_powersetCard, Nat.choose_two_right] at h2
    have h3 := Nat.div_mul_le_self (B.card * (B.card - 1)) 2
    have h4 : U.card * 2 ≤ B.card * (B.card - 1) / 2 * 2 := by
      have := h1.trans (h.le.trans h2)
      exact this
    omega
  refine ⟨U', filter_subset _ _, L4, fun L hL => (hL4m L).mp hL, ?_, ?_, ?_, hBpairs, ?_⟩
  · nlinarith
  · rcases Nat.eq_zero_or_pos U.card with h0 | hpos
    · rw [h0]; simp
    · have e1 : 2 * s * ∑ p ∈ U, D p = 2 * s * (4 * L4.card) := by rw [hsum]
      have e2 : 9 * U.card * U.card ≤ 2 * s * U'.card * U.card := by
        have := hhigh
        nlinarith
      exact Nat.le_of_mul_le_mul_right e2 hpos
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro L hL a ha b hb hab he
    have h1 := hanch a ha b hb hab
    rw [he] at h1
    have := l4_four ((hL4m L).mp hL)
    omega

end OMAProof81513H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3.H1 := OMAProof81513H1.main
