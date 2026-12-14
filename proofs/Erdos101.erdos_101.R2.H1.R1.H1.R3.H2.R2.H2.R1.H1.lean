import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R1
open Finset

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R1
-- Credit: @joffewilliam
-- Each listed line meets 8 secants of B (16 ordered pairs); a secant has at most two further points,
-- and each point lies on at most |W| / 3 listed lines.

open EuclideanGeometry
open scoped Classical Affine

namespace OMA.ScoutSecants

lemma eq_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  dsimp only [linesWithPointsFor] at hL
  obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := hL
  -- here `hab : line[ℝ, a, b] = L`
  refine hab.symm.trans (Eq.symm ?_)
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hp) (by rw [hab]; exact hq) hpq

lemma four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter fun p => p ∈ L).card = 4 := by
  dsimp only [linesWithPointsFor] at hL
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  have h := hL.2
  rwa [e, Set.ncard_coe_finset] at h

lemma degree (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card := by
  have hsum : ∑ L ∈ A.filter (fun L => p ∈ L), ((S.filter fun q => q ∈ L).erase p).card
      ≤ (S.erase p).card := by
    rw [← card_biUnion]
    · apply card_le_card
      intro q hq
      obtain ⟨L, _, hq⟩ := mem_biUnion.1 hq
      obtain ⟨hne, hq⟩ := mem_erase.1 hq
      exact mem_erase.2 ⟨hne, (mem_filter.1 hq).1⟩
    · intro L₁ h1 L₂ h2 hne
      refine disjoint_left.2 fun q hq1 hq2 => hne ?_
      obtain ⟨hqp, a⟩ := mem_erase.1 hq1
      obtain ⟨_, b⟩ := mem_erase.1 hq2
      have c := mem_filter.1 h1
      have d := mem_filter.1 h2
      exact (eq_line (hA L₁ c.1) c.2 (mem_filter.1 a).2 hqp.symm).trans
        (eq_line (hA L₂ d.1) d.2 (mem_filter.1 b).2 hqp.symm).symm
  have h3 : ∀ L ∈ A.filter (fun L => p ∈ L), ((S.filter fun q => q ∈ L).erase p).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := mem_filter.1 hL
    rw [card_erase_of_mem (mem_filter.2 ⟨hp, hpL⟩), four_pts (hA L hLA)]
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, card_erase_of_mem hp] at hsum
  omega

/-- A secant of `B` carries at most two points of `W \ B`. -/
lemma secant (W B : Finset ℝ²) (h5 : NonCollinearFor 5 (W : Set ℝ²)) (hBW : B ⊆ W)
    (a b : ℝ²) (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((W \ B).filter fun p => p ∈ line[ℝ, a, b]).card ≤ 2 := by
  have hZ : (W.filter fun p => p ∈ line[ℝ, a, b]).card ≤ 4 := by
    by_contra hc
    obtain ⟨U, hU, hU5⟩ := exists_subset_card_eq
      (show 5 ≤ (W.filter fun p => p ∈ line[ℝ, a, b]).card by omega)
    apply h5 (U : Set ℝ²) (coe_subset.mpr (hU.trans (filter_subset _ _)))
      U.finite_toSet (by simpa using hU5)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, fun p hp => ?_⟩
    have hpl : p ∈ line[ℝ, a, b] := (mem_filter.1 (hU hp)).2
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hpl
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  set T := (W \ B).filter fun p => p ∈ line[ℝ, a, b] with hT
  have haT : a ∉ T := fun h => (mem_sdiff.1 (mem_filter.1 h).1).2 ha
  have hbT : b ∉ T := fun h => (mem_sdiff.1 (mem_filter.1 h).1).2 hb
  have hsub : insert a (insert b T) ⊆ W.filter fun p => p ∈ line[ℝ, a, b] := by
    intro x hx
    rcases mem_insert.1 hx with h | hx
    · rw [h]
      exact mem_filter.2 ⟨hBW ha, left_mem_affineSpan_pair ℝ _ _⟩
    rcases mem_insert.1 hx with h | hx
    · rw [h]
      exact mem_filter.2 ⟨hBW hb, right_mem_affineSpan_pair ℝ _ _⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨(mem_sdiff.1 h1).1, h2⟩
  have hcard : (insert a (insert b T)).card = T.card + 2 := by
    rw [card_insert_of_notMem, card_insert_of_notMem hbT]
    rw [mem_insert, not_or]
    exact ⟨hab, haT⟩
  have := card_le_card hsub
  omega

end OMA.ScoutSecants

open OMA.ScoutSecants in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R1.H1 := by
  intro W B A h5 hBW hA
  have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) := fun L hL => (hA L hL).1
  have h16 : ∀ L ∈ A, 16 ≤ (B.offDiag.filter fun z =>
      ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L).card := by
    intro L hL
    obtain ⟨_, _, p₁, h1, p₂, h2, p₃, h3, p₄, h4, _, l1, l2, l3, l4,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄, hVB, hV16,
      _, m1, n1, _, m2, n2, _, m3, n3, _, m4, n4⟩ := hA L hL
    set img := (B.offDiag.filter fun z =>
      ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L).image Prod.fst with himg
    set l : List ℝ² := [a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄] with hl
    have hlV : l.toFinset
        = ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) := by
      simp [hl]
    have hnd : l.Nodup := by
      have h : l.toFinset.card = l.length := by
        rw [hlV, hV16]
        rfl
      exact Multiset.toFinset_card_eq_card_iff_nodup.1 h
    have ne : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i] ≠ l[j] :=
      fun i j hi hj h e => h (hnd.getElem_inj_iff.1 e)
    have mk : ∀ u w p : ℝ², u ∈ B → w ∈ B → u ≠ w → p ∈ W \ B → p ∈ line[ℝ, u, w] → p ∈ L →
        u ∈ img ∧ w ∈ img := by
      intro u w p hu hw huw hp hline hpL
      refine ⟨mem_image.2 ⟨(u, w), mem_filter.2
        ⟨mem_offDiag.2 ⟨hu, hw, huw⟩, p, hp, hline, hpL⟩, rfl⟩,
        mem_image.2 ⟨(w, u), mem_filter.2
        ⟨mem_offDiag.2 ⟨hw, hu, huw.symm⟩, p, hp, ?_, hpL⟩, rfl⟩⟩
      show p ∈ line[ℝ, w, u]
      rw [Set.pair_comm]
      exact hline
    have q1 := mk a₁ b₁ p₁ (hVB (by simp)) (hVB (by simp))
      (ne 0 1 (by simp [hl]) (by simp [hl]) (by omega)) h1 m1 l1
    have q2 := mk c₁ d₁ p₁ (hVB (by simp)) (hVB (by simp))
      (ne 2 3 (by simp [hl]) (by simp [hl]) (by omega)) h1 n1 l1
    have q3 := mk a₂ b₂ p₂ (hVB (by simp)) (hVB (by simp))
      (ne 4 5 (by simp [hl]) (by simp [hl]) (by omega)) h2 m2 l2
    have q4 := mk c₂ d₂ p₂ (hVB (by simp)) (hVB (by simp))
      (ne 6 7 (by simp [hl]) (by simp [hl]) (by omega)) h2 n2 l2
    have q5 := mk a₃ b₃ p₃ (hVB (by simp)) (hVB (by simp))
      (ne 8 9 (by simp [hl]) (by simp [hl]) (by omega)) h3 m3 l3
    have q6 := mk c₃ d₃ p₃ (hVB (by simp)) (hVB (by simp))
      (ne 10 11 (by simp [hl]) (by simp [hl]) (by omega)) h3 n3 l3
    have q7 := mk a₄ b₄ p₄ (hVB (by simp)) (hVB (by simp))
      (ne 12 13 (by simp [hl]) (by simp [hl]) (by omega)) h4 m4 l4
    have q8 := mk c₄ d₄ p₄ (hVB (by simp)) (hVB (by simp))
      (ne 14 15 (by simp [hl]) (by simp [hl]) (by omega)) h4 n4 l4
    have hsub : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²)
        ⊆ img := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2,
        q7.1, q7.2, q8.1, q8.2⟩
    have := (card_le_card hsub).trans card_image_le
    omega
  have hz : ∀ z ∈ B.offDiag, 3 * (A.filter fun L =>
      ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L).card ≤ 2 * W.card := by
    intro z hz
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.1 hz
    set T := (W \ B).filter fun p => p ∈ line[ℝ, z.1, z.2] with hT
    have hT2 : T.card ≤ 2 := secant W B h5 hBW z.1 z.2 ha hb hab
    have hsub : (A.filter fun L => ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L)
        ⊆ T.biUnion (fun p => A.filter fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLA, p, hp, hline, hpL⟩ := mem_filter.1 hL
      exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, hline⟩,
        mem_filter.2 ⟨hLA, hpL⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    calc 3 * (A.filter fun L => ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L).card
        ≤ 3 * ∑ p ∈ T, (A.filter fun L => p ∈ L).card := Nat.mul_le_mul_left _ h1
      _ = ∑ p ∈ T, 3 * (A.filter fun L => p ∈ L).card := mul_sum _ _ _
      _ ≤ ∑ _p ∈ T, W.card := sum_le_sum fun p hp =>
          degree W A hA4 p (mem_sdiff.1 (mem_filter.1 hp).1).1
      _ = T.card * W.card := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * W.card := Nat.mul_le_mul_right _ hT2
  have hswap : ∑ L ∈ A, (B.offDiag.filter fun z =>
        ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L).card
      = ∑ z ∈ B.offDiag, (A.filter fun L =>
        ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L).card := by
    simp only [card_filter]
    exact sum_comm
  have hoff : B.offDiag.card ≤ B.card ^ 2 := by
    rw [offDiag_card, sq]
    exact Nat.sub_le _ _
  have key : 3 * (A.card * 16) ≤ B.card ^ 2 * (2 * W.card) := by
    calc 3 * (A.card * 16)
        = 3 * ∑ _L ∈ A, 16 := by rw [sum_const, smul_eq_mul]
      _ ≤ 3 * ∑ L ∈ A, (B.offDiag.filter fun z =>
            ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L).card :=
          Nat.mul_le_mul_left _ (sum_le_sum h16)
      _ = ∑ z ∈ B.offDiag, 3 * (A.filter fun L =>
            ∃ p ∈ W \ B, p ∈ line[ℝ, z.1, z.2] ∧ p ∈ L).card := by
          rw [hswap, mul_sum]
      _ ≤ ∑ _z ∈ B.offDiag, 2 * W.card := sum_le_sum hz
      _ = B.offDiag.card * (2 * W.card) := by rw [sum_const, smul_eq_mul]
      _ ≤ B.card ^ 2 * (2 * W.card) := Nat.mul_le_mul_right _ hoff
  have e : B.card ^ 2 * (2 * W.card) = 2 * (B.card ^ 2 * W.card) := by ring
  rw [e] at key
  omega
