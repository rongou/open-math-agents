import OMAStatements.S_mse_4989540
open Finset

-- Original construction: @ivillar; related range-indexed proof: @amtamaddon (#34705).
-- Compare power exponents directly instead of bounding positive integer divisors.

open OMA.S_mse_4989540 in
theorem OMA.solution : type_of% @OMA.S_mse_4989540.main := by
  let C : ℕ → Finset (ℤ × ℤ) := fun n =>
    (range n).image (fun j => ((2 : ℤ) ^ j, (2 : ℤ) ^ (j + 1)))
  have hC : ∀ n, ∀ c ∈ C n, c.2 ≠ 0 := by
    intro n c hc
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    exact pow_ne_zero _ (by norm_num)
  refine ⟨fun n => {x | ∃ c ∈ C n, c.2 ∣ x - c.1},
    strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · rintro x ⟨c, hc, hd⟩
      exact ⟨c, image_subset_image (range_mono (by omega)) hc, hd⟩
    · intro h
      have hm : (2 : ℤ) ^ n ∈ {x | ∃ c ∈ C (n + 1), c.2 ∣ x - c.1} := by
        exact ⟨(2 ^ n, 2 ^ (n + 1)),
          mem_image.mpr ⟨n, mem_range.mpr (by omega), rfl⟩, by simp⟩
      obtain ⟨c, hc, hd⟩ := h hm
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
      have hjn := mem_range.mp hj
      have hdj : (2 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ j := by
        simpa using dvd_sub (pow_dvd_pow (2 : ℤ) (show j + 1 ≤ n by omega)) hd
      have := (pow_dvd_pow_iff (by norm_num : (2 : ℤ) ≠ 0)
        (by norm_num [Int.isUnit_iff] : ¬ IsUnit (2 : ℤ))).mp hdj
      omega
  · exact fun n => ⟨C n, hC n, rfl⟩
  · exact fun n => ⟨↑(C n), hC n, rfl⟩
