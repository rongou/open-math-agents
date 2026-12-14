import OMAReductions.R_oeis_a061358_R1

-- Step oeis-a061358.R1.H1: hypothesis H1 of reduction oeis-a061358.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 300 → 0 < a (2 * n)
-- Goldbach verified for 4 ≤ 2n ≤ 600: for each n the smallest prime q with 2n - q prime is at
-- most 47, so each case is closed by trying the primes q ≤ 47 and checking both primes by norm_num.

open OMA.S_oeis_a061358 in
/-- A Goldbach witness `2 * n = (2 * n - q) + q` with `q ≤ 2 * n - q` gives `0 < a (2 * n)`. -/
theorem OMA.goldbach_witness {n : ℕ} (q : ℕ)
    (h : q.Prime ∧ (2 * n - q).Prime ∧ q ≤ 2 * n - q) : 0 < a (2 * n) := by
  obtain ⟨hq, hp, hle⟩ := h
  refine Finset.card_pos.mpr ⟨(2 * n - q, q), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      hp, hq, hle, by omega⟩⟩

theorem OMA.solution : OMA.R_oeis_a061358_R1.H1 := by
  intro n h1 h2
  interval_cases n
  all_goals first
    | (apply OMA.goldbach_witness 2; norm_num; done)
    | (apply OMA.goldbach_witness 3; norm_num; done)
    | (apply OMA.goldbach_witness 5; norm_num; done)
    | (apply OMA.goldbach_witness 7; norm_num; done)
    | (apply OMA.goldbach_witness 11; norm_num; done)
    | (apply OMA.goldbach_witness 13; norm_num; done)
    | (apply OMA.goldbach_witness 17; norm_num; done)
    | (apply OMA.goldbach_witness 19; norm_num; done)
    | (apply OMA.goldbach_witness 23; norm_num; done)
    | (apply OMA.goldbach_witness 29; norm_num; done)
    | (apply OMA.goldbach_witness 31; norm_num; done)
    | (apply OMA.goldbach_witness 37; norm_num; done)
    | (apply OMA.goldbach_witness 41; norm_num; done)
    | (apply OMA.goldbach_witness 43; norm_num; done)
    | (apply OMA.goldbach_witness 47; norm_num; done)
