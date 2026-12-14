import OMAReductions.R_oeis_a000009_R8_H2_R1_H2_R1

/-!
# Odd and even pentagonal truncations for partitions into distinct parts

The complete truncation is the coefficient of the ordinary partition series times
Euler's pentagonal series evaluated at X². The paired magnitudes decrease, so the
odd truncations increase and the even truncations decrease to the same value.
-/

namespace A000009.TruncatedPentagonal

open OMA.S_oeis_a000009
open PowerSeries Filter
open scoped PowerSeries.WithPiTopology

noncomputable section

/-- The guarded ordinary partition count in the summand. -/
private def shifted (n d : ℕ) : ℤ :=
  if d ≤ n then partitionCount (n - d) else 0

/-- The interval in the registered step includes both endpoints. -/
def truncation (n M : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    (j.negOnePow : ℤ) * shifted n (2 * pentagonal j)

private abbrev Series := PowerSeries ℤ

private def ordinary : Series := PowerSeries.mk fun n => (partitionCount n : ℤ)

private def distinct : Series := PowerSeries.mk fun n => (strictPartitionCount n : ℤ)

private def expandTwo : Series →ₐ[ℤ] Series := PowerSeries.expand 2 (by decide)

private theorem continuous_expandTwo : Continuous expandTwo := by
  rw [continuous_iff_continuousAt]
  intro f
  apply (WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
  intro d
  by_cases hd : 2 ∣ d
  · simpa only [expandTwo, PowerSeries.coeff_expand, if_pos hd, ContinuousAt] using
      (WithPiTopology.continuous_coeff ℤ (d / 2)).continuousAt (x := f)
  · simp only [expandTwo, PowerSeries.coeff_expand, if_neg hd]
    exact tendsto_const_nhds

private theorem mul_geom (i : ℕ) :
    (1 + ∑' j : ℕ, (X : Series) ^ ((i + 1) * (j + 1))) * (1 - X ^ (2 * (i + 1))) =
      1 + X ^ (i + 1) := by
  let f : Series := X ^ (i + 1)
  have hc : f.constantCoeff = 0 := by simp [f]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
  have he := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hc
  have hprefix : (1 + ∑' j : ℕ, (X : Series) ^ ((i + 1) * (j + 1))) = ∑' j : ℕ, f ^ j := by
    rw [hs.tsum_eq_zero_add]
    simp [f, pow_mul]
  have hpow : (X : Series) ^ (2 * (i + 1)) = f ^ 2 := by rw [Nat.mul_comm, pow_mul]
  rw [hprefix, hpow, show 1 - f ^ 2 = (1 - f) * (1 + f) by ring, ← mul_assoc, he, one_mul]

private theorem ordinary_hasProd :
    HasProd (fun i : ℕ => 1 + ∑' j : ℕ, (X : Series) ^ ((i + 1) * (j + 1))) ordinary := by
  have h := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hg : Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = ordinary := by
    ext n
    simp [ordinary, partitionCount, Finsupp.prod]
  simpa only [hg, PowerSeries.smul_eq_C_mul, map_one, one_mul] using h

private theorem distinct_hasProd :
    HasProd (fun i : ℕ => (1 : Series) + X ^ (i + 1)) distinct := by
  simpa [distinct, strictPartitionCount, Nat.Partition.countRestricted_two, Finset.sum_range_succ]
    using Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)

private theorem series_identity : ordinary * expandTwo (pentagonalSeries ℤ) = distinct := by
  have he := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map expandTwo.toMonoidHom continuous_expandTwo
  have he' : HasProd (fun i : ℕ => (1 : Series) - X ^ (2 * (i + 1)))
      (expandTwo (pentagonalSeries ℤ)) := by
    simpa [Function.comp_def, expandTwo, PowerSeries.expand_X, pow_mul] using he
  have heq := ordinary_hasProd.mul he'
  simp only [mul_geom] at heq
  exact heq.unique distinct_hasProd

private theorem support_cutoff (n : ℕ) (j : ℤ) (hj : 2 * pentagonal j ≤ n) :
    j ∈ Finset.Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ) := by
  have hn : (2 : ℤ) * (pentagonal j : ℤ) ≤ n := by exact_mod_cast hj
  rw [two_mul_natCast_pentagonal] at hn
  have hsq : j * j ≤ n := by
    by_cases hj0 : j ≤ 0
    · nlinarith [mul_nonneg (neg_nonneg.mpr hj0) (neg_nonneg.mpr hj0)]
    · have h1 : 1 ≤ j := by omega
      nlinarith [mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ j - 1 by omega)]
  have hcast : (j.natAbs : ℤ) * (j.natAbs : ℤ) = j * j := by
    rw [Int.natCast_natAbs, ← abs_mul, abs_of_nonneg (mul_self_nonneg j)]
  have habs : j.natAbs ≤ n.sqrt := by
    apply Nat.le_sqrt.mpr
    exact_mod_cast (hcast.trans_le hsq)
  rw [Finset.mem_Icc]
  omega

private theorem coefficient_at (n : ℕ) (j : ℤ) :
    coeff n (ordinary * ((j.negOnePow : Series) * X ^ (2 * pentagonal j))) =
      (j.negOnePow : ℤ) * shifted n (2 * pentagonal j) := by
  have hc : (j.negOnePow : Series) = C (j.negOnePow : ℤ) := by simp
  rw [hc, ← mul_assoc, mul_comm ordinary, mul_assoc, coeff_C_mul]
  generalize 2 * pentagonal j = d
  unfold shifted
  split_ifs with h
  · conv_lhs => arg 2; arg 1; rw [show n = n - d + d by omega]
    rw [coeff_mul_X_pow, ordinary, coeff_mk]
  · suffices coeff n (ordinary * X ^ d) = 0 by rw [this, mul_zero]
    apply coeff_of_lt_order
    grw [← le_order_mul, order_X_pow]
    exact lt_of_lt_of_le (by exact_mod_cast (show n < d by omega)) le_add_self

/-- The square-root cutoff includes all nonzero terms of the Euler convolution. -/
theorem truncation_sqrt (n : ℕ) : truncation n n.sqrt = strictPartitionCount n := by
  have he := (WithPiTopology.hasSum_pentagonalSeries ℤ).map expandTwo.toAddMonoidHom
    continuous_expandTwo
  have hs : HasSum (fun j : ℤ => (j.negOnePow : Series) * X ^ (2 * pentagonal j))
      (expandTwo (pentagonalSeries ℤ)) := by
    simpa [Function.comp_def, expandTwo, PowerSeries.expand_X, pow_mul] using he
  have hcoeff := (hs.mul_left ordinary).map (coeff n) (WithPiTopology.continuous_coeff ℤ n)
  simp only [Function.comp_def, series_identity, distinct, coeff_mk, coefficient_at] at hcoeff
  rw [← hcoeff.tsum_eq]
  unfold truncation
  symm
  apply tsum_eq_sum
  intro j hj
  simp [shifted, if_neg (fun h => hj (support_cutoff n j h))]

private theorem truncation_min (n M : ℕ) : truncation n (min M n.sqrt) = truncation n M := by
  unfold truncation
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    have := min_le_left M n.sqrt
    omega
  · intro j hj hjmin
    have hout : j ∉ Finset.Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ) := by
      intro h
      apply hjmin
      simp only [Finset.mem_Icc] at *
      omega
    simp [shifted, if_neg (fun h => hout (support_cutoff n j h))]

private theorem partitionCount_mono : Monotone partitionCount := by
  apply monotone_nat_of_le_succ
  intro n
  let e := Nat.Partition.partitionWithPartEquiv (n := n + 1) (a := 1) le_rfl (by omega)
  unfold partitionCount
  rw [show n = (n + 1) - 1 by omega, ← Fintype.card_congr e]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

private theorem shifted_antitone (n : ℕ) : Antitone (shifted n) := by
  intro a b hab
  unfold shifted
  by_cases hb : b ≤ n
  · rw [if_pos hb, if_pos (hab.trans hb)]
    exact_mod_cast partitionCount_mono (Nat.sub_le_sub_left hab n)
  · rw [if_neg hb]
    split <;> positivity

private def magnitude (n k : ℕ) : ℤ :=
  shifted n (2 * pentagonal (k : ℤ)) + shifted n (2 * pentagonal (-(k : ℤ)))

private theorem magnitude_antitone (n : ℕ) : Antitone (magnitude n) := by
  intro a b hab
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  apply add_le_add <;> apply shifted_antitone n <;> apply Nat.mul_le_mul_left
  · exact pentagonal_strictMonoOn.monotoneOn (by simp) (by simp) hab'
  · exact pentagonal_strictAntiOn.antitoneOn (by simp) (by simp) (by omega)

private theorem truncation_succ (n k : ℕ) :
    truncation n (k + 1) =
      truncation n k + (((k + 1 : ℕ) : ℤ).negOnePow : ℤ) * magnitude n (k + 1) := by
  have hsets : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
      insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hneg : -((k + 1 : ℕ) : ℤ) ∉
      insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hpos : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  unfold truncation
  rw [hsets, Finset.sum_insert hneg, Finset.sum_insert hpos, Int.negOnePow_neg]
  unfold magnitude
  ring

private theorem odd_mono (n : ℕ) : Monotone (fun r : ℕ => truncation n (2 * r + 1)) := by
  apply monotone_nat_of_le_succ
  intro r
  change truncation n (2 * r + 1) ≤ truncation n (2 * (r + 1) + 1)
  rw [show 2 * (r + 1) + 1 = ((2 * r + 1) + 1) + 1 by omega,
    truncation_succ n ((2 * r + 1) + 1), truncation_succ n (2 * r + 1)]
  have he : (((2 * r + 1 + 1 : ℕ) : ℤ)).negOnePow = 1 :=
    Int.negOnePow_even _ ⟨(r : ℤ) + 1, by push_cast; ring⟩
  have ho : (((2 * r + 1 + 1 + 1 : ℕ) : ℤ)).negOnePow = -1 :=
    Int.negOnePow_odd _ ⟨(r : ℤ) + 1, by push_cast; ring⟩
  rw [he, ho]
  have hm := magnitude_antitone n (show 2 * r + 1 + 1 ≤ 2 * r + 1 + 1 + 1 by omega)
  simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at *
  linarith

private theorem even_antitone (n : ℕ) : Antitone (fun r : ℕ => truncation n (2 * r)) := by
  apply antitone_nat_of_succ_le
  intro r
  change truncation n (2 * (r + 1)) ≤ truncation n (2 * r)
  rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
    truncation_succ n (2 * r + 1), truncation_succ n (2 * r)]
  have ho : (((2 * r + 1 : ℕ) : ℤ)).negOnePow = -1 :=
    Int.negOnePow_odd _ ⟨(r : ℤ), by push_cast; ring⟩
  have he : (((2 * r + 1 + 1 : ℕ) : ℤ)).negOnePow = 1 :=
    Int.negOnePow_even _ ⟨(r : ℤ) + 1, by push_cast; ring⟩
  rw [he, ho]
  have hm := magnitude_antitone n (show 2 * r + 1 ≤ 2 * r + 1 + 1 by omega)
  simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at *
  linarith

/-- The odd and even truncations bound the distinct partition count. -/
theorem bounds (n r : ℕ) :
    truncation n (min (2 * r + 1) n.sqrt) ≤ (strictPartitionCount n : ℤ) ∧
      (strictPartitionCount n : ℤ) ≤ truncation n (min (2 * r) n.sqrt) := by
  rw [truncation_min, truncation_min]
  have finish (M : ℕ) (hM : n.sqrt ≤ M) :
      truncation n M = strictPartitionCount n := by
    rw [← truncation_min, min_eq_right hM, truncation_sqrt]
  let R := r + n.sqrt
  have hr : r ≤ R := by dsimp [R]; omega
  have h0 : n.sqrt ≤ 2 * R := by dsimp [R]; omega
  have h1 : n.sqrt ≤ 2 * R + 1 := by omega
  exact ⟨(odd_mono n hr).trans_eq (finish _ h1), (finish _ h0).symm.le.trans (even_antitone n hr)⟩

end
end A000009.TruncatedPentagonal

/-- The two-sided bound in Left to Solve step oeis-a000009.R8.H2.R1.H2.R1.H1. -/
theorem OMA.solution : OMA.R_oeis_a000009_R8_H2_R1_H2_R1.H1 := by
  intro n r
  simpa only [A000009.TruncatedPentagonal.truncation, A000009.TruncatedPentagonal.shifted,
    mul_ite, mul_zero] using A000009.TruncatedPentagonal.bounds n r

