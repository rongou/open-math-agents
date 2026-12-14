import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1_R1
/- References:
T. Kővári, V. T. Sós and P. Turán, On a problem of K. Zarankiewicz (1954), https://doi.org/10.4064/cm-3-1-50-57
-/
import Mathlib

/-! The balanced rectangle bound via counting subsets of column neighbors. -/

open Finset

private lemma shiftedDegreePow_le (d k : ℕ) :
    (d - k) ^ k ≤ k.factorial * d.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    (d - k) ^ k = ∏ _i ∈ range k, (d - k) := by simp
    _ ≤ ∏ i ∈ range k, (d - i) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by
        have := mem_range.mp hi
        omega)

private lemma rowSubsetMoment {m k : ℕ} (N : ℕ → Finset ℕ)
    (hN : ∀ u ∈ range m, N u ⊆ range m)
    (hRows : ∀ V ∈ (range m).powersetCard k,
      ((range m).filter fun u => V ⊆ N u).card ≤ k) :
    ∑ u ∈ range m, ((N u).card - k) ^ k ≤ k * m ^ k := by
  classical
  have count :
      ∑ u ∈ range m, ((N u).card).choose k =
        ∑ V ∈ (range m).powersetCard k, ((range m).filter fun u => V ⊆ N u).card := by
    calc
      _ = ∑ u ∈ range m,
          (((range m).powersetCard k).filter fun V => V ⊆ N u).card := by
        apply sum_congr rfl
        intro u hu
        rw [← card_powersetCard]
        congr 1
        ext V
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨⟨h.1.trans (hN u hu), h.2⟩, h.1⟩,
          fun h => ⟨h.2, h.1.2⟩⟩
      _ = _ := by simp only [card_filter]; rw [sum_comm]
  have upper : ∑ u ∈ range m, ((N u).card).choose k ≤ m.choose k * k := by
    rw [count]
    calc
      _ ≤ ∑ _V ∈ (range m).powersetCard k, k := sum_le_sum hRows
      _ = _ := by simp [card_powersetCard, mul_comm]
  calc
    _ ≤ ∑ u ∈ range m, k.factorial * ((N u).card).choose k :=
      sum_le_sum fun u _ => shiftedDegreePow_le (N u).card k
    _ ≤ k.factorial * (m.choose k * k) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ upper
    _ = k * m.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow m k)

private lemma card_le_rowDegrees {m : ℕ} (hm : 0 < m) (A : Finset ℕ)
    (hA : A ⊆ range (m * m)) :
    A.card ≤ ∑ u ∈ range m, ((range m).filter fun v => m * u + v ∈ A).card := by
  classical
  let N := fun u => (range m).filter fun v => m * u + v ∈ A
  have hcover : A ⊆ (range m).biUnion (fun u => (N u).image (m * u + ·)) := by
    intro a ha
    refine mem_biUnion.mpr ⟨a / m, mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hm).2 (mem_range.mp (hA ha))), ?_⟩
    exact mem_image.mpr ⟨a % m, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
      by rwa [Nat.div_add_mod]⟩, Nat.div_add_mod _ _⟩
  change A.card ≤ ∑ u ∈ range m, (N u).card
  exact (card_le_card hcover).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

private lemma shiftedMean_bound {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (d : ℕ → ℕ) (h : ∑ u ∈ range m, (d u - k) ^ k ≤ k * m ^ k) :
    (∑ u ∈ range m, (d u : ℝ)) ≤ (2 * (k : ℝ)) * (m : ℝ) ^ (2 - 1 / (k : ℝ)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkNe : (k : ℝ) ≠ 0 := ne_of_gt hkR
  let x := fun u => ((d u - k : ℕ) : ℝ)
  have moment : ∑ u ∈ range m, (x u) ^ k ≤ (k : ℝ) * (m : ℝ) ^ k := by
    dsimp [x]
    exact_mod_cast h
  have jensen := (convexOn_pow (𝕜 := ℝ) k).map_sum_le
    (t := range m) (w := fun _ => (m : ℝ)⁻¹) (p := x)
    (fun _ _ => inv_nonneg.mpr hmR.le)
    (by simp [hmR.ne'])
    (fun u _ => show 0 ≤ x u from Nat.cast_nonneg _)
  simp only [smul_eq_mul, ← mul_sum] at jensen
  let b : ℝ := (m : ℝ) ^ (1 - 1 / (k : ℝ))
  have hb : 1 ≤ b := by
    apply Real.one_le_rpow hmOne
    rw [sub_nonneg, div_le_iff₀ hkR, one_mul]
    exact_mod_cast hk
  have hbpow : b ^ k * m = (m : ℝ) ^ k := by
    calc
      b ^ k * m = (m : ℝ) ^ ((1 - 1 / (k : ℝ)) * (k : ℝ)) * m := by
        rw [Real.rpow_mul hmR.le, Real.rpow_natCast]
      _ = (m : ℝ) ^ ((1 - 1 / (k : ℝ)) * (k : ℝ) + 1) := by
        rw [Real.rpow_add hmR, Real.rpow_one]
      _ = (m : ℝ) ^ k := by
        rw [← Real.rpow_natCast]
        congr 1
        field_simp
        ring
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ k := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ k by exact_mod_cast hk) hk)
  have havg : (m : ℝ)⁻¹ * (∑ u ∈ range m, x u) ≤ (k : ℝ) * b := by
    by_contra! hlt
    have hnonneg : 0 ≤ (k : ℝ) * b := mul_nonneg hkR.le (by linarith)
    have hstrict := pow_lt_pow_left₀ hlt hnonneg (show k ≠ 0 by omega)
    have hupper : (m : ℝ)⁻¹ * (∑ u ∈ range m, (x u) ^ k) ≤ ((k : ℝ) * b) ^ k := by
      rw [inv_mul_le_iff₀ hmR, mul_pow, mul_left_comm (m : ℝ), mul_comm (m : ℝ), hbpow]
      exact moment.trans (mul_le_mul_of_nonneg_right hkpow (by positivity))
    exact (not_lt_of_ge (jensen.trans hupper)) hstrict
  have hsum : ∑ u ∈ range m, x u ≤ (m : ℝ) * ((k : ℝ) * b) :=
    (inv_mul_le_iff₀ hmR).1 havg
  have hscale : (m : ℝ) * b = (m : ℝ) ^ (2 - 1 / (k : ℝ)) := by
    calc
      (m : ℝ) * b = (m : ℝ) ^ (1 + (1 - 1 / (k : ℝ))) := by
        rw [Real.rpow_add hmR, Real.rpow_one]
      _ = _ := by
        congr 1
        ring
  calc
    _ ≤ ∑ u ∈ range m, (x u + (k : ℝ)) := sum_le_sum fun u _ => by
      have hsub : d u ≤ (d u - k) + k := by omega
      dsimp [x]
      exact_mod_cast hsub
    _ = (∑ u ∈ range m, x u) + (m : ℝ) * k := by simp [sum_add_distrib]
    _ ≤ (m : ℝ) * ((k : ℝ) * b) + (m : ℝ) * ((k : ℝ) * b) :=
      add_le_add hsum (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hkR.le hb) hmR.le)
    _ = _ := by rw [← hscale]; ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1_R1.H1 := by
  classical
  intro k hk
  have hk' : 1 ≤ k := by omega
  refine ⟨2 * (k : ℝ), by positivity, ?_⟩
  intro m hm A hA hd
  by_contra noRectangle
  let N := fun u => (range m).filter fun v => m * u + v ∈ A
  have hRows : ∀ V ∈ (range m).powersetCard k,
      ((range m).filter fun u => V ⊆ N u).card ≤ k := by
    intro V hV
    by_contra! hlarge
    obtain ⟨U, hU, hUk⟩ := exists_subset_card_eq hlarge.le
    obtain ⟨hVsub, hVk⟩ := mem_powersetCard.mp hV
    apply noRectangle
    refine ⟨U, V, hUk, hVk, hVsub, ?_⟩
    intro u hu v hv
    exact (mem_filter.mp ((mem_filter.mp (hU hu)).2 hv)).2
  have hmoment := rowSubsetMoment N (fun _ _ => filter_subset _ _) hRows
  have hbound := shiftedMean_bound hm hk' (fun u => (N u).card) hmoment
  have hcard : (A.card : ℝ) ≤ ∑ u ∈ range m, ((N u).card : ℝ) := by
    exact_mod_cast card_le_rowDegrees hm A hA
  exact (not_lt_of_ge (hcard.trans hbound)) hd
