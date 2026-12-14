import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1
import Mathlib

/-!
# Erdos52.erdos_52.R2.H2.R1.H1: integer moments recover any ε

Take k ≥ 3 with 2/k < ε and c = 1/M. Then M·max < |A|^(2-ε) ≤ |A|^(2-2/k), so (M·max)^k < |A|^(2k-2),
and the conclusion |A|^(2k-1) ≤ (|I|^2)^k gives |A|^(2-ε/2) ≤ |A|^(2-1/k) ≤ |I|^2.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R2_H2_R1.H1 := by
  intro h ε hε hε1
  obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / ε)
  set k := n0 + 3 with hkdef
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by positivity
  have hkne : k ≠ 0 := by omega
  have hkε : 2 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hε] at hn0
    have : (n0 : ℝ) < k := by rw [hkdef]; push_cast; linarith
    nlinarith
  obtain ⟨K, M, hM, hKM⟩ := h k hk3
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨K, 1 / (M : ℝ), by positivity, fun A hA hmax => ?_⟩
  set x : ℝ := (A.card : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast (show 1 ≤ A.card by omega)
  have hx0 : (0 : ℝ) < x := by linarith
  set V := max (A + A).card (A * A).card with hV
  have hVR : (V : ℝ) < 1 / (M : ℝ) * x ^ (2 - ε) := by
    rw [hV, Nat.cast_max]; exact hmax
  have hMV : (M : ℝ) * V < x ^ (2 - 2 / (k : ℝ)) := by
    have h1 : (M : ℝ) * V < x ^ (2 - ε) := by
      have := mul_lt_mul_of_pos_left hVR hM0
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hM0), one_mul] at this
    exact lt_of_lt_of_le h1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hpowk : ((x ^ (2 - 2 / (k : ℝ))) ^ k) = x ^ (2 * k - 2) := by
    rw [← Real.rpow_natCast (x ^ (2 - 2 / (k : ℝ))), ← Real.rpow_mul hx0.le,
      ← Real.rpow_natCast x (2 * k - 2)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hlt : ((M : ℝ) * V) ^ k < x ^ (2 * k - 2) := by
    rw [← hpowk]
    exact pow_lt_pow_left₀ hMV (by positivity) hkne
  have hltN : (M * V) ^ k < A.card ^ (2 * k - 2) := by
    rw [hx] at hlt; exact_mod_cast hlt
  obtain ⟨I, a, d, hd, hI, hcard⟩ := hKM A hA hltN
  refine ⟨I, a, d, hd, hI, ?_⟩
  have hcR : x ^ (2 * k - 1) ≤ (((I.card : ℝ)) ^ 2) ^ k := by
    rw [hx]; exact_mod_cast hcard
  have hpowk2 : (x ^ (2 - 1 / (k : ℝ))) ^ k = x ^ (2 * k - 1) := by
    rw [← Real.rpow_natCast (x ^ (2 - 1 / (k : ℝ))), ← Real.rpow_mul hx0.le,
      ← Real.rpow_natCast x (2 * k - 1)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have h2 : x ^ (2 - 1 / (k : ℝ)) ≤ (I.card : ℝ) ^ 2 := by
    rw [← hpowk2] at hcR
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hkne).mp hcR
  have h3 : x ^ (2 - ε / 2) ≤ x ^ (2 - 1 / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by
      have : 1 / (k : ℝ) = (2 / (k : ℝ)) / 2 := by ring
      linarith)
  exact le_trans h3 h2
