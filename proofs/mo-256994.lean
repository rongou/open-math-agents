import OMAStatements.S_mo_256994
open OMA.S_mo_256994

theorem OMA.solution : type_of% @OMA.S_mo_256994.main := by
  rintro e he ⟨φ, k, hc, h0, hadd, hd, h1⟩
  let z : P := (0, 2 * Real.pi * (k + 1) / e)
  have hz : φ 1 z = deck (2 * k + 1) z := by
    rw [h1]; ext <;> simp [standard, deck, z] <;> field_simp <;> ring
  have hs t : Real.sin (φ t z).1 = 0 := by
    have h := congrArg Prod.snd (show deck k (standard e (φ t z)) = deck (2 * k + 1) (φ t z) by
      rw [← h1, ← hadd, add_comm, hadd, hz, hd])
    simp [deck, standard] at h; aesop
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := 1) (continuous_fst.comp (hc z)).continuousOn
    (show Real.pi * (2 * k + 1) / 2 ∈ Set.uIcc (φ 0 z).1 (φ 1 z).1 by
      simp [hz, h0, z, deck, Set.mem_uIcc]
      rcases le_or_gt (0 : ℝ) (2 * k + 1) with h | h <;> [left; right] <;> constructor <;> nlinarith [Real.pi_pos])
  have := hs t
  rw [show (φ t z).1 = _ from ht] at this
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 this
  have : 2 * n = 2 * k + 1 := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (show (2 * n : ℝ) * _ = (2 * k + 1) * _ by linarith)
  omega
