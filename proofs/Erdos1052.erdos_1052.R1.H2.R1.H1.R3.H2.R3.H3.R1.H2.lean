import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1

/-! A quadratic witness bound from Bernoulli's inequality on the inverse factors. -/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1.H2 := by
  intro K
  let D := 526 * (K + 1)
  refine ⟨max 127 ((K + 3) * D), ?_⟩
  intro S _ hcard hbad
  by_contra! hlarge
  have hD : (0 : ℚ) < D := by dsimp [D]; positivity
  let delta : ℚ := 1 / D
  have hdelta : delta ≤ 1 := by
    apply (div_le_iff₀ hD).mpr
    have h : 1 ≤ D := by dsimp [D]; omega
    simpa only [one_mul] using (show (1 : ℚ) ≤ D by exact_mod_cast h)
  have hbound (z : ℕ) (hz : z ∈ S) : (S.card + 3) * D ≤ z :=
    (Nat.mul_le_mul_right D (Nat.add_le_add_right hcard 3)).trans
      ((le_max_right 127 _).trans (hlarge z hz).le)
  let f : ℕ → ℚ := fun z => ((z : ℚ) - 2 - (S.card : ℚ)) / ((z : ℚ) + 1)
  have hfactor (z : ℕ) (hz : z ∈ S) : 1 - delta ≤ f z := by
    have h : ((S.card : ℚ) + 3) * (D : ℚ) ≤ (z : ℚ) + 1 := by
      exact_mod_cast ((hbound z hz).trans (by omega : z ≤ z + 1))
    apply (le_div_iff₀ (show (0 : ℚ) < (z : ℚ) + 1 by positivity)).mpr
    rw [sub_mul, one_mul, one_div_mul_eq_div]
    linarith [(le_div_iff₀ hD).mpr h]
  have hscaled : (S.card : ℚ) * delta ≤ 1 / 526 := by
    dsimp [delta]
    rw [mul_one_div]
    apply (div_le_div_iff₀ hD (by norm_num : (0 : ℚ) < 526)).mpr
    have h : (S.card : ℚ) ≤ K := by exact_mod_cast hcard
    simp only [D, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, one_mul]
    linarith
  have hlower : (2097 / 2101 : ℚ) ≤ ∏ z ∈ S, f z := by
    calc
      _ ≤ 1 - (S.card : ℚ) * delta := by linarith
      _ ≤ (1 - delta) ^ S.card := by
        simpa only [mul_neg, ← sub_eq_add_neg] using
          one_add_mul_le_pow (a := -delta) (by linarith) S.card
      _ = ∏ _z ∈ S, (1 - delta) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr hdelta) hfactor
  apply hbad
  refine ⟨fun z hz => ?_, ?_⟩
  · have h := (le_max_left 127 ((K + 3) * D)).trans_lt (hlarge z hz)
    have hd : 1 ≤ D := by dsimp [D]; omega
    have hb := (Nat.mul_le_mul_left (S.card + 3) hd).trans (hbound z hz)
    simp only [Nat.mul_one] at hb
    exact ⟨by omega, hb⟩
  · have hpos : 0 < ∏ z ∈ S, f z := lt_of_lt_of_le (by norm_num) hlower
    calc
      _ = (∏ z ∈ S, f z)⁻¹ := by simp only [← Finset.prod_inv_distrib, f, inv_div]
      _ ≤ _ := by
        rw [inv_eq_one_div]
        apply (div_le_iff₀ hpos).mpr
        linarith
