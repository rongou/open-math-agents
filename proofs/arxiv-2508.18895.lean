import OMAStatements.S_arxiv_2508_18895
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_18895.main := by
  intro p q hp hq hpq r s hr hs
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hW : ∀ a1 a2 : ℤ, p * a2 ≤ q * a1 →
      (OMA.S_arxiv_2508_18895.conformalWeight p q a1 a2 =
        OMA.S_arxiv_2508_18895.conformalWeight p q r s ↔ q * a1 - p * a2 = |q * r - p * s|) := by
    intro a1 a2 h
    unfold OMA.S_arxiv_2508_18895.conformalWeight
    rw [div_left_inj' (mul_ne_zero (mul_ne_zero four_ne_zero hp0) hq0), sub_left_inj]
    constructor
    · intro h'
      have h2 : (q * a1 - p * a2) ^ 2 = (q * r - p * s) ^ 2 := by exact_mod_cast h'
      rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (by linarith)] at h2
      exact h2
    · intro h'
      have h2 : (q * a1 - p * a2) ^ 2 = (q * r - p * s) ^ 2 := by rw [h', sq_abs]
      exact_mod_cast h2
  obtain ⟨u, v, huv⟩ := hpq
  set c := |q * r - p * s| with hcdef
  have hc : 0 ≤ c := abs_nonneg _
  have hq' : (0 : ℤ) < q := by omega
  have e1 : 0 ≤ (-c * u - 1) % q := Int.emod_nonneg _ (ne_of_gt hq')
  have e2 : (-c * u - 1) % q < q := Int.emod_lt_of_pos _ hq'
  have e3 := Int.emod_def (-c * u - 1) q
  set k := (-c * u - 1) / q
  set a2 := (-c * u - 1) % q + 1 with ha2
  set a1 := c * v - p * k with ha1
  have hlin : q * a1 - p * a2 = c := by
    rw [ha1, ha2, e3]; linear_combination c * huv
  refine ⟨(a1, a2), ⟨?_, by omega, by omega, by nlinarith, (hW a1 a2 (by nlinarith)).2 hlin⟩, ?_⟩
  · show 1 ≤ a1
    by_contra hcon
    push Not at hcon
    nlinarith
  · rintro ⟨b1, b2⟩ ⟨hb1, hb2, hb2q, hbp, hbw⟩
    have hb := (hW b1 b2 hbp).1 hbw
    have hrel : q * (b1 - a1) = p * (b2 - a2) := by linarith
    have hcop : IsCoprime q p := by
      rw [IsCoprime]; exact ⟨v, u, by linarith⟩
    have hd : q ∣ p * (b2 - a2) := ⟨b1 - a1, hrel.symm⟩
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left hd
    have hm0 : m = 0 := by
      have hb2a : b2 - a2 < q := by omega
      have hb2b : -q < b2 - a2 := by omega
      rcases lt_trichotomy m 0 with h | h | h
      · have : m ≤ -1 := by omega
        nlinarith
      · exact h
      · have : 1 ≤ m := by omega
        nlinarith
    rw [hm0, mul_zero] at hm
    have hb2e : b2 = a2 := by linarith
    have hq1 : q * (b1 - a1) = 0 := by rw [hrel, hb2e, sub_self, mul_zero]
    have hb1e : b1 = a1 := by
      rcases mul_eq_zero.1 hq1 with h | h
      · omega
      · linarith
    simp [hb1e, hb2e]
