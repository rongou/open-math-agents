import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2

open Nat OMA
namespace OMA.Row1093

/-- A two-stage choice singles out the factor at position i in the falling product. -/
lemma position_dvd_choose_prod {n k i : ℕ} (hi : i < k) :
    n - i ∣ (k * (k - 1).choose i) * n.choose k := by
  cases k with
  | zero => omega
  | succ k =>
    change n - i ∣ ((k + 1) * k.choose i) * n.choose (k + 1)
    refine ⟨n.choose i * (n - (i + 1)).choose (k + 1 - (i + 1)), ?_⟩
    calc
      _ = (n.choose (k + 1) * (k + 1).choose (i + 1)) * (i + 1) := by
        rw [add_one_mul_choose_eq k i]
        ac_rfl
      _ = (n.choose (i + 1) * (i + 1)) * (n - (i + 1)).choose (k + 1 - (i + 1)) := by
        rw [choose_mul (by omega)]
        ac_rfl
      _ = _ := by
        rw [choose_succ_right_eq n i]
        ac_rfl

/-- The Pascal-row weight at each position divides the factorial of the row length. -/
lemma row_weight_dvd_factorial {k i : ℕ} (hi : i < k) :
    k * (k - 1).choose i ∣ k.factorial := by
  cases k with
  | zero => omega
  | succ k =>
    change (k + 1) * k.choose i ∣ (k + 1).factorial
    rw [factorial_succ]
    apply mul_dvd_mul_left
    exact ⟨i.factorial * (k - i).factorial, by
      rw [← mul_assoc, choose_mul_factorial_mul_factorial (by omega)]⟩

/-- For an admissible binomial coefficient, smooth positions are exactly the shifted
divisors of the Pascal-row weights. The forward implication is the smooth-term case
of Erdős–Lacampagne–Selfridge, 1993, Lemma 2. -/
lemma smooth_iff_dvd_row_weight {n k i : ℕ} (hi : i < k)
    (hC : ∀ p, p.Prime → p ∣ n.choose k → k < p) :
    n - i ∈ smoothNumbers (k + 1) ↔ n - i ∣ k * (k - 1).choose i := by
  constructor
  · intro hs
    exact (R_Erdos1093_erdos_1093_parts_ii_R1.coprime_smooth hs hC).dvd_of_dvd_mul_right
      (position_dvd_choose_prod hi)
  · intro h
    apply mem_smoothNumbers'.2
    intro p hp hd
    exact lt_succ_of_le (hp.dvd_factorial.mp (hd.trans (h.trans (row_weight_dvd_factorial hi))))

end OMA.Row1093

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2.H1 := by
  intro k n i _ hi hc
  apply Row1093.smooth_iff_dvd_row_weight hi
  intro p hp hpn
  by_contra! hpk
  exact (Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpn, hp.dvd_factorial.mpr hpk⟩) hc
