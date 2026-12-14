import OMAStatements.S_mo_211495

open OMA.S_mo_211495
open Filter Set MeasureTheory
open scoped Topology

namespace OMA.P_mo_211495

lemma pinj (x₀ c : ℝ) (hc : 0 < c) (N M : ℕ)
    (h : x₀ + c / ((N : ℝ) + 2) = x₀ + c / ((M : ℝ) + 2)) : N = M := by
  have h1 : c / ((N : ℝ) + 2) = c / ((M : ℝ) + 2) := by linarith
  have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hM : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  rw [div_eq_div_iff hN.ne' hM.ne'] at h1
  have h2 : ((M : ℝ) + 2) = ((N : ℝ) + 2) := by
    have := mul_left_cancel₀ hc.ne' h1
    linarith
  have h3 : (M : ℝ) = (N : ℝ) := by linarith
  exact_mod_cast h3.symm

end OMA.P_mo_211495

theorem OMA.solution : type_of% @OMA.S_mo_211495.main := by
  intro f a b x₀ _ _ _ _ _ hx₀ _ G hG
  obtain ⟨hax, hxb⟩ := hx₀
  set c : ℝ := b - x₀ with hc_def
  have hc : 0 < c := by linarith
  let p : ℕ → ℝ := fun N => x₀ + c / ((N : ℝ) + 2)
  have hp_mem : ∀ N, p N ∈ Icc a b := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have h1 : 0 < c / ((N : ℝ) + 2) := div_pos hc hN
    have h2 : c / ((N : ℝ) + 2) ≤ c := by
      rw [div_le_iff₀ hN]
      have : (1 : ℝ) ≤ (N : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      nlinarith
    constructor
    · show a ≤ x₀ + c / ((N : ℝ) + 2)
      linarith
    · show x₀ + c / ((N : ℝ) + 2) ≤ b
      linarith
  have ha_mem : a ∈ Icc a b := ⟨le_refl a, by linarith⟩
  have hp_ne : ∀ N, p N ≠ a := by
    intro N h
    have := (hp_mem N)
    have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have h1 : 0 < c / ((N : ℝ) + 2) := div_pos hc hN
    have h3 : x₀ + c / ((N : ℝ) + 2) = a := h
    linarith
  classical
  refine ⟨fun N d x => if x = p N then G N d a + ((N : ℝ) + 1) else G N d x, ?_, ?_, ?_⟩
  · have key : ∀ x, ∀ᶠ N in atTop, x ≠ p N := by
      intro x
      by_cases h : ∃ N0, x = p N0
      · obtain ⟨N0, h0⟩ := h
        filter_upwards [eventually_gt_atTop N0] with N hN
        intro hx
        have := OMA.P_mo_211495.pinj x₀ c hc N N0 (hx.symm.trans h0)
        omega
      · exact Eventually.of_forall (fun N hx => h ⟨N, hx⟩)
    intro x
    filter_upwards [key x] with N hN
    intro d
    simp only [if_neg hN]
  · intro x
    have key : ∀ᶠ N in atTop, x ≠ p N := by
      by_cases h : ∃ N0, x = p N0
      · obtain ⟨N0, h0⟩ := h
        filter_upwards [eventually_gt_atTop N0] with N hN
        intro hx
        have := OMA.P_mo_211495.pinj x₀ c hc N N0 (hx.symm.trans h0)
        omega
      · exact Eventually.of_forall (fun N hx => h ⟨N, hx⟩)
    refine (hG x).congr' ?_
    filter_upwards [key] with N hN
    simp only [if_neg hN]
  · apply ENNReal.tendsto_nhds_top
    intro n
    filter_upwards [eventually_ge_atTop n] with N hN
    have hle := eVariationOn.edist_le
      (fun x => if x = p N then G N (data f N) a + ((N : ℝ) + 1) else G N (data f N) x)
      (hp_mem N) ha_mem
    refine lt_of_lt_of_le ?_ hle
    simp only [if_neg (hp_ne N).symm, if_true]
    rw [edist_dist, Real.dist_eq]
    have : G N (data f N) a + ((N : ℝ) + 1) - G N (data f N) a = (N : ℝ) + 1 := by ring
    rw [this, abs_of_pos (by positivity)]
    rw [← ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
