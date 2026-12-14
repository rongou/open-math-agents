import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R1

/-! A bound on each marked fiber forces many lines to carry at least half the average load. -/

open EuclideanGeometry
open scoped Classical

private lemma point_eq_of_two_lines {a b q r : ℝ²} (hab : b ≠ a)
    (hqa : q 1 = a 0 * q 0 - a 1) (hqb : q 1 = b 0 * q 0 - b 1)
    (hra : r 1 = a 0 * r 0 - a 1) (hrb : r 1 = b 0 * r 0 - b 1) : q = r := by
  have hs : b 0 ≠ a 0 := by
    intro h
    apply hab
    ext i
    fin_cases i
    · exact h
    · change b 1 = a 1
      rw [h] at hqb
      linarith
  have hp : (b 0 - a 0) * (q 0 - r 0) = 0 := by linarith only [hqa, hqb, hra, hrb]
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hs))
  ext i
  fin_cases i
  · exact hx
  · exact hqa.trans ((by rw [hx]) : a 0 * q 0 - a 1 = a 0 * r 0 - a 1) |>.trans hra.symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R1.H1 := by
  classical
  intro η hη U Q f hsize hfour hf
  let fiber (a : ℝ²) := Q.filter (fun q => f q = a)
  have cap (a : ℝ²) : (fiber a).card ≤ U.card := by
    have other (q : ℝ²) (hq : q ∈ fiber a) :
        ∃ b ∈ U, b ≠ a ∧ q 1 = b 0 * q 0 - b 1 := by
      have h := hfour q (Finset.mem_filter.mp hq).1
      obtain ⟨b, c, hb, hc, hbc⟩ := Finset.one_lt_card_iff.mp (by omega :
        1 < (U.filter (fun b => q 1 = b 0 * q 0 - b 1)).card)
      by_cases he : b = a
      · exact ⟨c, (Finset.mem_filter.mp hc).1, he ▸ hbc.symm, (Finset.mem_filter.mp hc).2⟩
      · exact ⟨b, (Finset.mem_filter.mp hb).1, he, (Finset.mem_filter.mp hb).2⟩
    let g (q : ℝ²) := if h : q ∈ fiber a then (other q h).choose else a
    have hg (q : ℝ²) (hq : q ∈ fiber a) :
        g q ∈ U ∧ g q ≠ a ∧ q 1 = g q 0 * q 0 - g q 1 := by
      simpa [g, hq] using (other q hq).choose_spec
    have marked (q : ℝ²) (hq : q ∈ fiber a) : q 1 = a 0 * q 0 - a 1 := by
      obtain ⟨hQ, he⟩ := Finset.mem_filter.mp hq
      simpa only [he] using (hf q hQ).2
    apply Finset.card_le_card_of_injOn g (fun q hq => (hg q hq).1)
    intro q hq r hr he
    exact point_eq_of_two_lines (hg q hq).2.1 (marked q hq) (hg q hq).2.2
      (marked r hr) (he ▸ (hg r hr).2.2)
  let k := η / 2 * U.card
  let T := U.filter (fun a => k ≤ ((fiber a).card : ℝ))
  refine ⟨T, Finset.filter_subset .., ?_, fun a ha => (Finset.mem_filter.mp ha).2⟩
  have total : (Q.card : ℝ) = ∑ a ∈ U, ((fiber a).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := f) (s := Q) (t := U)
      (fun q hq => (hf q hq).1)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have bound : (Q.card : ℝ) ≤ ∑ a ∈ U,
      ((if k ≤ ((fiber a).card : ℝ) then (U.card : ℝ) else 0) + k) := by
    rw [total]
    apply Finset.sum_le_sum
    intro a ha
    split_ifs with h
    · exact (Nat.cast_le.mpr (cap a)).trans (le_add_of_nonneg_right hk)
    · simpa using le_of_not_ge h
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at bound
  simp only [Finset.sum_const, nsmul_eq_mul] at bound
  change (Q.card : ℝ) ≤ T.card * (U.card : ℝ) + U.card * k at bound
  by_cases hz : U.card = 0
  · simp [hz]
  have hpos : (0 : ℝ) < U.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply le_of_mul_le_mul_right _ hpos
  dsimp [k] at bound ⊢
  nlinarith only [bound, hsize]
