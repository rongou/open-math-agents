import OMAReductions.R_Green59_green_59_variants_balog_R1

/-!
# Prime incidences in Balog's dyadic box

Separate the elementary box estimate from mixing in Jain's triple count.
The discrepancy is summed before taking absolute values: individual large
primes may see just one multiple in the box.
-/

namespace OMA.R_Green59_green_59_variants_balog_R1_H2_R1

open Filter Green59
open scoped Classical

/-- Uniform upper bound for the mean number of large prime divisors. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∀ Y : ℝ, 0 ≤ Y →
    let I := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
    let P := (Finset.Ioc ⌊Y⌋₊ ⌊2 * M⌋₊).filter Nat.Prime
    (∑ p ∈ P, ((I.filter fun m => p ∣ m).card : ℝ)) ≤
      ((∑ p ∈ P, (p : ℝ)⁻¹) + ε) * I.card

/-- Existence for each sufficiently large fixed smoothness exponent. -/
def H2 : Prop :=
  ∀ a : ℝ, 4 / (9 * Real.sqrt (Real.exp 1)) < a → a < 4 / 9 →
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let Y := (N : ℝ) ^ a
      let M := (N : ℝ) ^ (4 / 9 : ℝ)
      let L := (N : ℝ) ^ (1 / 9 : ℝ) / Real.log (Real.log N)
      let I := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
      let J : Finset ℕ := (Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊).filter fun ℓ => (ℓ : ℝ) ≤ Y
      let T := (J ×ˢ (I ×ˢ I)).filter fun (ℓ, m, n) =>
        let v : ℕ := ℓ * (m * n)
        v < N ∧ IsSmooth (min Y ((Real.log N) ^ K)) (N - v)
      Y < (N.minFac : ℝ) → T.Nonempty

/-- On rough targets the triple measure and uniform box measure agree
on the first moment of large prime incidence, up to arbitrarily small error. -/
def H3 : Prop :=
  ∀ a : ℝ, 4 / (9 * Real.sqrt (Real.exp 1)) < a → a < 4 / 9 → ∀ ε : ℝ, 0 < ε →
    ∀ K₀ : ℕ, ∃ K ≥ K₀, ∀ᶠ N : ℕ in atTop,
      let Y := (N : ℝ) ^ a
      let M := (N : ℝ) ^ (4 / 9 : ℝ)
      let L := (N : ℝ) ^ (1 / 9 : ℝ) / Real.log (Real.log N)
      let I := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
      let J : Finset ℕ := (Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊).filter fun ℓ => (ℓ : ℝ) ≤ Y
      let T := (J ×ˢ (I ×ˢ I)).filter fun (ℓ, m, n) =>
        let v : ℕ := ℓ * (m * n)
        v < N ∧ IsSmooth (min Y ((Real.log N) ^ K)) (N - v)
      let P := (Finset.Ioc ⌊Y⌋₊ ⌊2 * M⌋₊).filter Nat.Prime
      Y < (N.minFac : ℝ) →
        |(∑ p ∈ P, ((T.filter fun t => p ∣ t.2.1).card : ℝ)) * I.card -
          (∑ p ∈ P, ((I.filter fun m => p ∣ m).card : ℝ)) * T.card| ≤
            ε * T.card * I.card

theorem main : H1 → H2 → H3 → OMA.R_Green59_green_59_variants_balog_R1.H2 := by
  intro box mass mix a ha hb η hη
  obtain ⟨B, hB⟩ := eventually_atTop.mp (mass a ha hb)
  obtain ⟨K, hK, hm⟩ := mix a ha hb (η / 2) (half_pos hη) B
  refine ⟨K, ?_⟩
  have grow := (tendsto_rpow_atTop (show (0 : ℝ) < 4 / 9 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hB K hK, hm, grow.eventually (box (η / 2) (half_pos hη))] with N hn hmix hbox
  intro Y M L I J T P rough
  have hne := hn rough
  have hd := hmix rough
  refine ⟨hne, ?_⟩
  have coord (t : ℕ × ℕ × ℕ) (ht : t ∈ T) : t.2.1 ∈ I :=
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).1
  have hi : (0 : ℝ) < I.card := by
    obtain ⟨t, ht⟩ := hne
    exact_mod_cast Finset.card_pos.mpr (show I.Nonempty from ⟨_, coord t ht⟩)
  let F := fun p : ℕ => T.filter fun t => p ∣ t.2.1
  have sub : (T.filter fun t => ¬ IsSmooth Y t.2.1) ⊆ P.biUnion F := by
    intro t ht
    obtain ⟨ht, bad⟩ := Finset.mem_filter.mp ht
    unfold IsSmooth at bad
    push Not at bad
    obtain ⟨p, hp, hlt⟩ := bad
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have lo : ⌊Y⌋₊ < p := by
      exact_mod_cast (Nat.floor_le (show 0 ≤ Y by unfold Y; positivity)).trans_lt hlt
    have up := (Nat.le_of_mem_primeFactors hp).trans (Finset.mem_Ioc.mp (coord t ht)).2
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨lo, up⟩, prime⟩, Finset.mem_filter.mpr ⟨ht, dvd⟩⟩
  apply le_trans (b := ∑ p ∈ P, ((F p).card : ℝ))
  · exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have h := mul_le_mul_of_nonneg_right (hbox Y (by unfold Y; positivity))
    (Nat.cast_nonneg (α := ℝ) T.card)
  apply le_of_mul_le_mul_right _ hi
  refine (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hd)).trans ?_
  refine (add_le_add le_rfl h).trans_eq ?_
  change η / 2 * (T.card : ℝ) * I.card +
    ((∑ p ∈ P, (p : ℝ)⁻¹) + η / 2) * I.card * T.card =
    ((∑ p ∈ P, (p : ℝ)⁻¹) + η) * T.card * I.card
  ring

end OMA.R_Green59_green_59_variants_balog_R1_H2_R1
