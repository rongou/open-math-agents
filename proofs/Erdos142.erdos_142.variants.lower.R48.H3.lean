import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48

/-!
# The two-term case: r_2(N) is o(N / log N)

Step H3 of reduction R48 of Erdős 142, lower-bound variant (reduction by @zangetsu787).

Proof. Any two distinct naturals form a 2-term progression, so a set without a nontrivial
2-term progression has at most one element and r_2(N) ≤ 1 for every N. The constant 1 is
o(N / log N) because log x = o(x), so x / log x tends to infinity.
-/

namespace OMATwoTerm

open Filter Asymptotics

/-- A set of naturals without a nontrivial 2-term progression has at most one element. -/
theorem card_le_one (S : Finset ℕ) (hS : (S : Set ℕ).IsAPOfLengthFree 2) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have hsub : ({a, b} : Set ℕ) ⊆ (S : Set ℕ) := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have := hS _ hsub (Nat.isAPOfLength_pair h)
    norm_num at this
  · have hsub : ({b, a} : Set ℕ) ⊆ (S : Set ℕ) := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hb
      · exact ha
    have := hS _ hsub (Nat.isAPOfLength_pair h)
    norm_num at this

theorem r_two_le (N : ℕ) : Erdos142.r 2 N ≤ 1 := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hap
    obtain rfl : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    exact absurd hap (Set.not_isAPOfLength_empty (by norm_num))
  · rintro n ⟨S, _, hS, rfl⟩
    exact card_le_one S hS

theorem one_isLittleO :
    (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) := by
  rw [isLittleO_const_left]
  right
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)⟩
  have h3 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    refine (h2.inv_tendsto_nhdsGT_zero).congr fun x => ?_
    simp [inv_div]
  exact tendsto_norm_atTop_atTop.comp (h3.comp tendsto_natCast_atTop_atTop)

theorem two_term :
    (fun N : ℕ ↦ (Erdos142.r 2 N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) / Real.log (N : ℝ)) := by
  refine IsBigO.trans_isLittleO ?_ one_isLittleO
  refine IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_)
  simp only [Real.norm_natCast, norm_one, mul_one]
  exact_mod_cast r_two_le N

end OMATwoTerm

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48.H3 :=
  OMATwoTerm.two_term
