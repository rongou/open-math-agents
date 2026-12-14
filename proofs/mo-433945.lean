import OMAStatements.S_mo_433945
import Mathlib

open MeasureTheory Set Filter in
theorem W246_ae_mem : ∀ᵐ y ∂OMA.S_mo_433945.deck, y ∈ Ioo (0:ℝ) 1 := by
  unfold OMA.S_mo_433945.deck
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0:ℝ)) (b := 1)).symm]
  exact ae_restrict_mem measurableSet_Ioo

open MeasureTheory Set Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_433945.main := by
  filter_upwards [W246_ae_mem] with y hy
  filter_upwards [W246_ae_mem] with z hz
  intro hW
  set a := min y z with ha
  set b := max y z with hb
  have hb0 : 0 < b := lt_of_lt_of_le hy.1 (le_max_left _ _)
  have hb1 : b < 1 := max_lt hy.2 hz.2
  have hab : a ≤ b := min_le_max
  have hfix : ∀ x ∈ Ioi b, OMA.S_mo_433945.shuffle a b x = x := by
    intro x hx
    have hx' : b < x := hx
    unfold OMA.S_mo_433945.shuffle
    rw [if_neg (by linarith), if_neg (by linarith)]
  have hiter : ∀ k : ℕ, ∀ x ∈ Ioi b, (OMA.S_mo_433945.shuffle a b)^[k] x = x := by
    intro k x hx
    exact Function.iterate_fixed (hfix x hx) k
  have hset : ∀ k : ℕ, Ioi b ∩ (OMA.S_mo_433945.shuffle a b)^[k] ⁻¹' Ioi b = Ioi b := by
    intro k
    ext x
    constructor
    · intro h; exact h.1
    · intro h
      refine ⟨h, ?_⟩
      show (OMA.S_mo_433945.shuffle a b)^[k] x ∈ Ioi b
      rw [hiter k x h]; exact h
  have hdeck : OMA.S_mo_433945.deck (Ioi b) = ENNReal.ofReal (1 - b) := by
    unfold OMA.S_mo_433945.deck
    rw [Measure.restrict_apply measurableSet_Ioi]
    have : Ioi b ∩ Icc (0:ℝ) 1 = Ioc b 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [this, Real.volume_Ioc]
  have h := hW (Ioi b) (Ioi b) measurableSet_Ioi measurableSet_Ioi
  simp only [hset, hdeck] at h
  rw [ENNReal.toReal_ofReal (by linarith)] at h
  set c := |(1 - b) - (1 - b) * (1 - b)| with hc
  have hcpos : 0 < c := by
    rw [hc, abs_pos]
    have : (1 - b) - (1 - b) * (1 - b) = (1 - b) * b := by ring
    rw [this]
    exact (mul_pos (by linarith) hb0).ne'
  have h2 : Tendsto (fun n : ℕ => (∑ _k ∈ Finset.range n, c) / (n : ℝ)) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have := tendsto_nhds_unique h h2
  linarith
