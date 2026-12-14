import OMAStatements.S_arxiv_1810_05630

-- Reduction arxiv-1810.05630.R1 of Strichartz estimates for the Schroedinger equation on non-rectangular two-dimensional tori
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The local-time Strichartz estimate of Bourgain--Demeter, summed over unit time intervals as in
Deng--Germain--Guth--Rydin Myerson (arXiv:1810.05630v3, equation (1.6)), proves the conjecture below
the critical exponent `2 * (d + 2) / d`.  Indeed, in this range `d / 2 - (d + 2) / p ≤ 0`, while
the `n = 0` term in the conjectured long-time sum is `1`.  Thus it suffices to assume the general
local estimate in `H1` and the refined generic estimate only above the critical exponent in `H2`.
-/

namespace OMA.R_arxiv_1810_05630_R1

open OMA.S_arxiv_1810_05630
open MeasureTheory
open scoped BigOperators

/-- The published short-time Strichartz input, summed over unit intervals, below the critical
exponent.  This is equation (1.6) of arXiv:1810.05630v3, restricted to the range where it already
implies the conjecture. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ a : Upper d → ℝ, InRegion a →
      ∀ p ε : ℝ, 2 ≤ p → 0 < ε → p ≤ 2 * ((d : ℝ) + 2) / (d : ℝ) →
        ∃ K : ℝ, 0 < K ∧
          ∀ (N T : ℝ), 1 ≤ N → 1 ≤ T →
            ∀ f : (Fin d → ℤ) →₀ ℂ,
              (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
                (∫ t in Set.Icc 0 T,
                  ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                    ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
                  K * N ^ ε * (T ^ (1 / p) *
                    (1 + N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p))) *
                    Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)

/-- The open refinement of long-time Strichartz estimates, now only at and above the critical
exponent. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ᵐ a : Upper d → ℝ ∂volume, InRegion a →
      ∀ p ε : ℝ, 2 ≤ p → 0 < ε → 2 * ((d : ℝ) + 2) / (d : ℝ) ≤ p →
        ∃ K : ℝ, 0 < K ∧
          ∀ (N T : ℝ), 1 ≤ N → 1 ≤ T →
            ∀ f : (Fin d → ℤ) →₀ ℂ,
              (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
                (∫ t in Set.Icc 0 T,
                  ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                    ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
                  K * N ^ ε *
                    (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
                      T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
                        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                    Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1810_05630.main := by
  intro hshort hlong d hd
  filter_upwards [hlong d hd] with a ha
  intro hregion p ε hp hε
  by_cases hcrit : p ≤ 2 * ((d : ℝ) + 2) / (d : ℝ)
  · obtain ⟨K, hK, hbound⟩ := hshort d hd a hregion p ε hp hε hcrit
    refine ⟨2 * K, by positivity, ?_⟩
    intro N T hN hT f hf
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hp0 : (0 : ℝ) < p := by linarith
    have hN0 : (0 : ℝ) ≤ N := by linarith
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have hpd : p * (d : ℝ) ≤ 2 * ((d : ℝ) + 2) :=
      (le_div_iff₀ hd0).mp hcrit
    have hs : (d : ℝ) / 2 - ((d : ℝ) + 2) / p ≤ 0 := by
      rw [sub_nonpos]
      exact (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hp0).2 (by nlinarith)
    have hNs0 : 0 ≤ N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) :=
      Real.rpow_nonneg hN0 _
    have hNs1 : N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN hs
    have hq0 : 0 ≤ T ^ (1 / p) := Real.rpow_nonneg hT0 _
    have hsum0 : 0 ≤ ∑ n ∈ Finset.range (d + 1),
        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p) := by
      positivity
    have hsum1 : 1 ≤ ∑ n ∈ Finset.range (d + 1),
        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p) := by
      calc
        1 = N ^ (((0 : ℕ) : ℝ) / 2 -
            (((0 : ℕ) : ℝ) ^ 2 + 2 * ((0 : ℕ) : ℝ)) / p) := by norm_num
        _ ≤ ∑ n ∈ Finset.range (d + 1),
            N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p) :=
          Finset.single_le_sum
            (f := fun n : ℕ => N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p))
            (fun n hn => Real.rpow_nonneg hN0 _)
            (Finset.mem_range.mpr (Nat.zero_lt_succ d))
    have hqsum : T ^ (1 / p) ≤ T ^ (1 / p) *
        ∑ n ∈ Finset.range (d + 1),
          N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p) := by
      calc
        T ^ (1 / p) = T ^ (1 / p) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum1 hq0
    have hqNs : T ^ (1 / p) * N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) ≤
        T ^ (1 / p) := by
      calc
        T ^ (1 / p) * N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) ≤
            T ^ (1 / p) * 1 := mul_le_mul_of_nonneg_left hNs1 hq0
        _ = T ^ (1 / p) := by ring
    have hbracket : T ^ (1 / p) *
        (1 + N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p)) ≤
        2 * (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
          T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
            N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) := by
      nlinarith
    calc
      (∫ t in Set.Icc 0 T,
          ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
            ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
          K * N ^ ε * (T ^ (1 / p) *
            (1 + N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p))) *
            Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) := hbound N T hN hT f hf
      _ ≤ K * N ^ ε *
          (2 * (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
            T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
              N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p))) *
          Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) := by
            have hNε : 0 ≤ N ^ ε := Real.rpow_nonneg hN0 _
            have hnorm : 0 ≤ Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) := Real.sqrt_nonneg _
            gcongr
      _ = (2 * K) * N ^ ε *
          (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
            T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
              N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
          Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) := by ring
  · exact ha hregion p ε hp hε (le_of_lt (lt_of_not_ge hcrit))

end OMA.R_arxiv_1810_05630_R1
