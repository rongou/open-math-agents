import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R2
open Finset
namespace OMAProof68732H1
open EuclideanGeometry
open scoped Classical
lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [← Set.ncard_coe_finset, ← e]
  exact h.2
lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma l4fin (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply Set.Finite.subset ((T ×ˢ T : Finset (ℝ² × ℝ²)).finite_toSet.image
    (fun pq => line[ℝ, pq.1, pq.2]))
  intro L hL
  obtain ⟨p, hp, q, hq, -, he⟩ := l4_det hL
  exact ⟨(p, q), mem_coe.mpr (mem_product.mpr ⟨hp, hq⟩), he⟩
theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R2.H1 := by
  intro U B hcap hcov
  have hW0 : ∀ p : ℝ², ∃ Wp : Finset (AffineSubspace ℝ ℝ²), p ∈ U → (Wp.card = 2 ∧
      ∀ L ∈ Wp, p ∈ L ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L) := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, -, -, -, -, hcd, hne, hp1, hp2⟩ := hcov p hp
      refine ⟨{line[ℝ, a, b], line[ℝ, c, d]}, fun _ => ⟨card_pair hne, ?_⟩⟩
      intro L hL
      rcases mem_insert.mp hL with h | h
      · subst h; exact ⟨hp1, a, ha, b, hb, hab, rfl⟩
      · rw [mem_singleton] at h; subst h; exact ⟨hp2, c, hc, d, hd, hcd, rfl⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose W hW using hW0
  have hWcap : ∀ p ∈ U, ∀ M ∈ W p, (U.filter (fun x => x ∈ M)).card ≤ 2 := by
    intro p hp M hM
    obtain ⟨-, a, ha, b, hb, hab, rfl⟩ := (hW p hp).2 M hM
    exact hcap a ha b hb hab
  set Nb : ℝ² → Finset ℝ² := fun p => U.filter (fun q => q ≠ p ∧ ¬ Disjoint (W p) (W q))
  have hNb : ∀ p ∈ U, (Nb p).card ≤ 2 := by
    intro p hp
    have hsub : Nb p ⊆ (W p).biUnion (fun M => (U.filter (fun x => x ∈ M)).erase p) := by
      intro q hq
      obtain ⟨hqU, hqp, hnd⟩ := mem_filter.mp hq
      obtain ⟨M, hMp, hMq⟩ := not_disjoint_iff.mp hnd
      exact mem_biUnion.mpr ⟨M, hMp, mem_erase.mpr ⟨hqp,
        mem_filter.mpr ⟨hqU, ((hW q hqU).2 M hMq).1⟩⟩⟩
    calc (Nb p).card ≤ _ := card_le_card hsub
      _ ≤ ∑ M ∈ W p, ((U.filter (fun x => x ∈ M)).erase p).card := card_biUnion_le
      _ ≤ ∑ _M ∈ W p, 1 := by
          apply sum_le_sum
          intro M hM
          rw [card_erase_of_mem (mem_filter.mpr ⟨hp, ((hW p hp).2 M hM).1⟩)]
          have h7 : (filter (Membership.mem M) U).card ≤ 2 := hWcap p hp M hM
          omega
      _ = 2 := by simp [(hW p hp).1]
  set VX : Finset ℝ² → Finset ℝ² := fun X => X.filter (fun p => ∀ q ∈ Nb p, q ∉ X)
  have hVXU : ∀ X ⊆ U, VX X ⊆ U := fun X hX p hp => hX (mem_filter.mp hp).1
  have hFin := l4fin U
  set F := hFin.toFinset
  have hFmem : ∀ L, L ∈ F ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L => Set.Finite.mem_toFinset hFin
  set A : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => U.filter (fun p => p ∈ L)
  set Z : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (A L).biUnion Nb
  have hAZ : ∀ L ∈ F, Disjoint (A L) (Z L) := by
    intro L hLF
    have hL := (hFmem L).mp hLF
    rw [disjoint_left]
    intro x hxA hxZ
    obtain ⟨p, hpA, hxN⟩ := mem_biUnion.mp hxZ
    obtain ⟨hxU, hxp, hnd⟩ := mem_filter.mp hxN
    obtain ⟨hpU, hpL⟩ := mem_filter.mp hpA
    obtain ⟨-, hxL⟩ := mem_filter.mp hxA
    obtain ⟨M, hMp, hMx⟩ := not_disjoint_iff.mp hnd
    obtain ⟨p0, -, q0, -, -, he⟩ := l4_det hL
    have hpM := ((hW p hpU).2 M hMp).1
    have hxM := ((hW x hxU).2 M hMx).1
    have hpL' : p ∈ line[ℝ, p0, q0] := by rw [he]; exact hpL
    have hxL' : x ∈ line[ℝ, p0, q0] := by rw [he]; exact hxL
    have hle : L ≤ M := by
      rw [← he, ← affineSpan_pair_eq_of_mem_of_mem_of_ne hpL' hxL' hxp.symm]
      exact affineSpan_pair_le_of_mem_of_mem hpM hxM
    have h4 := l4_four hL
    have hsub : U.filter (fun y => y ∈ L) ⊆ U.filter (fun y => y ∈ M) := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1, hle (mem_filter.mp hy).2⟩
    have h5 := card_le_card hsub
    have h6 := hWcap p hpU M hMp
    omega
  have hZc : ∀ L ∈ F, (Z L).card ≤ 8 := by
    intro L hLF
    have h4 : (A L).card = 4 := l4_four ((hFmem L).mp hLF)
    calc (Z L).card ≤ ∑ p ∈ A L, (Nb p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ A L, 2 := sum_le_sum (fun p hp => hNb p (mem_filter.mp hp).1)
      _ = 8 := by simp [h4]
  have hgood : ∀ X ⊆ U, ∀ L ∈ F, A L ⊆ X → Disjoint (Z L) X →
      L ∈ linesWithPointsFor 4 ((VX X : Finset ℝ²) : Set ℝ²) := by
    intro X hXU L hLF hAX hZX
    have hL := (hFmem L).mp hLF
    have hAV : A L ⊆ VX X := by
      intro p hp
      refine mem_filter.mpr ⟨hAX hp, fun q hq hqX => ?_⟩
      exact disjoint_left.mp hZX (mem_biUnion.mpr ⟨p, hp, hq⟩) hqX
    obtain ⟨p0, hp0, q0, hq0, hpq, he⟩ := l4_det hL
    have hp0A : p0 ∈ A L := mem_filter.mpr ⟨hp0, by rw [← he]; exact left_mem_affineSpan_pair ℝ _ _⟩
    have hq0A : q0 ∈ A L := mem_filter.mpr ⟨hq0, by rw [← he]; exact right_mem_affineSpan_pair ℝ _ _⟩
    refine ⟨⟨p0, mem_coe.mpr (hAV hp0A), q0, mem_coe.mpr (hAV hq0A), hpq, he⟩, ?_⟩
    have e : (L : Set ℝ²) ∩ ((VX X : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, hVXU X hXU h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hAV (mem_filter.mpr ⟨h2, h1⟩)⟩
    show ((L : Set ℝ²) ∩ ((VX X : Finset ℝ²) : Set ℝ²)).ncard = 4
    rw [e]; exact hL.2
  have hcnt : ∀ L ∈ F, 2 ^ U.card ≤
      4096 * (U.powerset.filter (fun X => A L ⊆ X ∧ Disjoint (Z L) X)).card := by
    intro L hLF
    set R := U \ (A L ∪ Z L)
    have hmaps : ∀ Y ∈ R.powerset,
        Y ∪ A L ∈ U.powerset.filter (fun X => A L ⊆ X ∧ Disjoint (Z L) X) := by
      intro Y hY
      have hYR := mem_powerset.mp hY
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        (hYR.trans sdiff_subset) (filter_subset _ _)), subset_union_right, ?_⟩
      rw [disjoint_union_right]
      refine ⟨?_, (hAZ L hLF).symm⟩
      rw [disjoint_right]
      intro y hy hyZ
      have h1 := hYR hy
      rw [mem_sdiff] at h1
      exact h1.2 (mem_union_right _ hyZ)
    have hdis : ∀ Y ∈ R.powerset, Disjoint Y (A L) := by
      intro Y hY
      rw [disjoint_left]
      intro y hy hyA
      have h1 := mem_powerset.mp hY hy
      rw [mem_sdiff] at h1
      exact h1.2 (mem_union_left _ hyA)
    have hio : Set.InjOn (fun Y => Y ∪ A L) (R.powerset : Set (Finset ℝ²)) := by
      intro Y1 h1 Y2 h2 he
      have h3 := congrArg (fun T => T \ A L) he
      simp only at h3
      rwa [union_sdiff_cancel_right (hdis Y1 h1),
        union_sdiff_cancel_right (hdis Y2 h2)] at h3
    have hc := card_le_card_of_injOn (fun Y => Y ∪ A L) hmaps hio
    rw [card_powerset] at hc
    have hRc : U.card ≤ R.card + 12 := by
      have h1 := card_le_card_sdiff_add_card (s := U) (t := A L ∪ Z L)
      have h2 := card_union_le (A L) (Z L)
      have h3 : (A L).card = 4 := l4_four ((hFmem L).mp hLF)
      have h4 := hZc L hLF
      have h5 : R.card = (U \ (A L ∪ Z L)).card := rfl
      omega
    calc 2 ^ U.card ≤ 2 ^ (R.card + 12) := Nat.pow_le_pow_right (by decide) hRc
      _ = 4096 * 2 ^ R.card := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hsum : F.card * 2 ^ U.card ≤
      4096 * ∑ X ∈ U.powerset, (F.filter (fun L => A L ⊆ X ∧ Disjoint (Z L) X)).card := by
    have hswap : ∑ X ∈ U.powerset, (F.filter (fun L => A L ⊆ X ∧ Disjoint (Z L) X)).card =
        ∑ L ∈ F, (U.powerset.filter (fun X => A L ⊆ X ∧ Disjoint (Z L) X)).card := by
      simp only [card_filter]
      exact sum_comm
    rw [hswap, mul_sum]
    calc F.card * 2 ^ U.card = ∑ _L ∈ F, 2 ^ U.card := by simp
      _ ≤ _ := sum_le_sum hcnt
  have hle : ∀ X ∈ U.powerset, (F.filter (fun L => A L ⊆ X ∧ Disjoint (Z L) X)).card ≤
      (linesWithPointsFor 4 ((VX X : Finset ℝ²) : Set ℝ²)).ncard := by
    intro X hX
    have hXU := mem_powerset.mp hX
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (l4fin _)
    intro L hL
    obtain ⟨hLF, hAX, hZX⟩ := mem_filter.mp (mem_coe.mp hL)
    exact hgood X hXU L hLF hAX hZX
  have hex : ∃ X ∈ U.powerset,
      F.card ≤ 4096 * (linesWithPointsFor 4 ((VX X : Finset ℝ²) : Set ℝ²)).ncard := by
    by_contra hcon
    push Not at hcon
    have h1 : 4096 * ∑ X ∈ U.powerset, (F.filter (fun L => A L ⊆ X ∧ Disjoint (Z L) X)).card <
        ∑ _X ∈ U.powerset, F.card := by
      rw [mul_sum]
      apply sum_lt_sum_of_nonempty ⟨∅, empty_mem_powerset U⟩
      intro X hX
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hle X hX)) (hcon X hX)
    rw [sum_const, card_powerset, smul_eq_mul] at h1
    have h2 := lt_of_le_of_lt hsum h1
    rw [mul_comm] at h2
    exact lt_irrefl _ h2
  obtain ⟨X, hX, hXc⟩ := hex
  have hXU := mem_powerset.mp hX
  refine ⟨VX X, hVXU X hXU, W, fun p hp => hW p (hVXU X hXU hp), ?_, ?_⟩
  · intro p hp q hq hpq
    by_contra hnd
    have hqN : q ∈ Nb p := mem_filter.mpr ⟨hVXU X hXU hq, fun h => hpq h.symm, hnd⟩
    exact (mem_filter.mp hp).2 q hqN (mem_filter.mp hq).1
  · rw [Set.ncard_eq_toFinset_card _ hFin]
    exact hXc
end OMAProof68732H1
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R2.H1 := OMAProof68732H1.main