import OMAStatements.S_oeis_a104310

/-!
A small total shortfall from eight-unit gaps is incompatible with the long
distances near the ends of a complete ruler. Comparison rulers need not
satisfy the gap restriction themselves.
-/

namespace OMA.R_oeis_a104310_R2
open OMA.S_oeis_a104310

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem length81_witness : ∃ R : Finset ℕ, IsCompleteRuler R 81 ∧
    SegmentsAtMost 8 R 81 ∧ R.card = 16 := by
  let R : Finset ℕ := {0, 1, 5, 10, 18, 26, 34, 42, 50, 58, 66, 74, 77, 78, 80, 81}
  refine ⟨R, ⟨⟨by dsimp only [R]; decide +kernel, by dsimp only [R]; decide +kernel, ?_⟩, ?_⟩, ?_, by dsimp only [R]; decide +kernel⟩
  · dsimp only [R]
    decide +kernel
  · have hd : ∀ d : Fin 82, 1 ≤ d.val → ∃ x ∈ R, ∃ y ∈ R, x + d.val = y := by
      dsimp only [R]
      decide +kernel
    exact fun d h hd' => hd ⟨d, by omega⟩ h
  · unfold SegmentsAtMost
    dsimp only [R]
    decide +kernel

/-- No complete ruler at length 81 uses fewer than sixteen marks. -/
def H1 : Prop := ∀ R : Finset ℕ, IsCompleteRuler R 81 → 16 ≤ R.card

/-- For any longer complete ruler with bounded gaps, the sum of the differences
between eight and the actual gaps is at least 39. -/
def H2 : Prop := ∀ (L : ℕ) (R : Finset ℕ), 82 ≤ L → IsCompleteRuler R L →
  SegmentsAtMost 8 R L → L + 38 < 8 * (R.card - 1)

/-- For each such length, an unrestricted complete comparison ruler beats
the mark count forced by the bounded-gap condition. -/
def H3 : Prop := ∀ L : ℕ, 82 ≤ L →
  ∃ C : Finset ℕ, IsCompleteRuler C L ∧ 8 * (C.card - 1) ≤ L + 38

theorem upper_bound (sparse : H2) (comparison : H3) {L : ℕ} {R : Finset ℕ}
    (perfect : IsPerfectRuler R L) (gaps : SegmentsAtMost 8 R L) : L ≤ 81 := by
  by_contra! h
  obtain ⟨C,hC,cost⟩ := comparison L h
  have bound := sparse L R h perfect.1 gaps
  have smaller := perfect.2 C hC
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a104310.main := by
  intro lower sparse comparison
  obtain ⟨R, hc, hg, size⟩ := length81_witness
  constructor
  · exact ⟨R, ⟨hc, fun C hC => size.le.trans (lower C hC)⟩, hg⟩
  · intro L hL
    obtain ⟨C,perfect,gaps⟩ := hL
    exact upper_bound sparse comparison perfect gaps

end OMA.R_oeis_a104310_R2
