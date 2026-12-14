import OMAReductions.R_mo_429783_R1

-- Credit: @Aranduil
-- Continuing the prime-gap approach in desk notes #532113 and #546136.
namespace OMA.R_mo_429783_R1_H1_R1

open Finset Filter Topology

/-- The positive prime-count fiber is contained in the corresponding prime gap. -/
def H1 : Prop := ∀ n k : ℕ,
    ((Icc 1 n).filter fun x => x.primeCounting = k + 1).card ≤
      Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k

/-- The unconditional mean-square prime gap estimate with exponent 5/4.
This is Theorem 1 of Stadlmann, arXiv:2212.10867, with epsilon = 0.02. -/
def H2 : Prop := ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ range n.primeCounting, ((Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i : ℕ) : ℝ)^2) ≤ C * (n : ℝ) ^ (5 / 4 : ℝ)

theorem main : H1 → H2 → OMA.R_mo_429783_R1.H1 := by
  classical
  intro fiber ⟨C, hC⟩
  let gap (i : ℕ) := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
  let size (n k : ℕ) := (((Icc 1 n).filter fun x => x.primeCounting = k).card : ℝ)
  let moment (n : ℕ) := ∑ k ∈ (Icc 1 n).image Nat.primeCounting, size n k ^ 2
  have bound (n : ℕ) : moment n ≤ 1 + ∑ i ∈ range n.primeCounting, (gap i : ℝ)^2 := by
    have sub : (Icc 1 n).image Nat.primeCounting ⊆ range (n.primeCounting + 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.monotone_primeCounting (mem_Icc.mp hx).2))
    have zerof : (Icc 1 n).filter (fun x => x.primeCounting = 0) ⊆ {1} := by
      intro x hx
      obtain ⟨hxI, hx0⟩ := mem_filter.mp hx
      simp only [mem_singleton]
      exact le_antisymm (Nat.primeCounting_eq_zero_iff.mp hx0) (mem_Icc.mp hxI).1
    have hz : size n 0 ≤ 1 := by
      have h := Finset.card_le_card zerof
      simp only [card_singleton] at h
      dsimp only [size]
      exact_mod_cast h
    calc
      moment n ≤ ∑ k ∈ range (n.primeCounting + 1), size n k ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
      _ = (∑ i ∈ range n.primeCounting, size n (i+1)^2) + size n 0^2 := sum_range_succ' _ _
      _ ≤ (∑ i ∈ range n.primeCounting, (gap i : ℝ)^2) + 1 := by
        apply add_le_add
        · apply sum_le_sum
          intro i _
          have hi : size n (i+1) ≤ (gap i : ℝ) := by
            dsimp only [size]
            exact_mod_cast fiber n i
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
        · have hz' : 0 ≤ size n 0 := Nat.cast_nonneg _
          nlinarith [sq_nonneg (1 - size n 0), mul_nonneg hz' (sub_nonneg.mpr hz)]
      _ = _ := add_comm _ _
  have decay : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have both := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add (decay.const_mul C)
  change Tendsto (fun n : ℕ => moment n / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 0)
  apply squeeze_zero' _ _ (by simpa using both)
  · exact Eventually.of_forall fun n => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs : 1 ≤ Real.sqrt n := by
      exact (Real.one_le_sqrt).mpr (by exact_mod_cast hn1)
    have divide : 0 < (n : ℝ) * Real.sqrt n := mul_pos hn' (by linarith)
    have factor : (n : ℝ) ^ (5/4:ℝ) / ((n : ℝ) * Real.sqrt n) = (n : ℝ)^ (-(1/4):ℝ) := by
      have denominator : (n : ℝ) * Real.sqrt n = (n : ℝ) ^ (1 + 1/2 : ℝ) := by
        rw [Real.rpow_add hn', Real.rpow_one, Real.sqrt_eq_rpow]
      rw [denominator, ← Real.rpow_sub hn']
      norm_num
    calc
      moment n / ((n : ℝ) * Real.sqrt n) ≤ (1 + C * (n : ℝ) ^ (5/4:ℝ)) / ((n : ℝ) * Real.sqrt n) :=
        div_le_div_of_nonneg_right ((bound n).trans (add_le_add_right hn 1)) divide.le
      _ = 1 / ((n : ℝ) * Real.sqrt n) + C * ((n : ℝ) ^ (5/4:ℝ) / ((n : ℝ) * Real.sqrt n)) := by ring
      _ ≤ 1 / (n : ℝ) + C * (n : ℝ)^ (-(1/4):ℝ) := by
        rw [factor]
        gcongr
        nlinarith
      _ = _ := by simp [one_div]
end OMA.R_mo_429783_R1_H1_R1
