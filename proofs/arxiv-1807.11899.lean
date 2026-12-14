import OMAStatements.S_arxiv_1807_11899
import Mathlib

open OMA.S_arxiv_1807_11899

-- Lemma 9 of arXiv:1807.11899. Coefficientwise: in characteristic 2 the square of a series has
-- coefficients f_{n/2} at even n and 0 at odd n (off-diagonal terms cancel in pairs), and the
-- period-doubling sequence satisfies d_{2m} = 0, d_{2m+1} = 1 + d_m.

namespace OMA.Proof_arxiv_1807_11899

open PowerSeries Finset

theorem coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  have h := congrArg (coeff n)
    (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := f))
  change coeff n (map (frobenius (ZMod 2) 2) (expand 2 (by decide) f)) = _ at h
  simpa only [coeff_map, frobenius_def, ZMod.pow_card, coeff_expand,
    ← even_iff_two_dvd] using h.symm

theorem d_even (m : ℕ) : d (2 * m) = 0 := by
  unfold d
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  rfl

theorem d_odd (m : ℕ) :
    d (2 * m + 1) = 1 + d m := by
  unfold d
  have h : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  rw [h, padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  push_cast
  rfl

theorem main_proof :
    (X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * D ^ 2
      + (1 + X ^ 2) * D + X = 0 := by
  have e : (X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * D ^ 2
      + (1 + X ^ 2) * D + X
      = X ^ 1 * D ^ 2 + X ^ 3 * D ^ 2
        + D + X ^ 2 * D + X := by ring
  rw [e]
  ext n
  simp only [map_add, coeff_X_pow_mul', coeff_sq, coeff_X, map_zero]
  unfold D
  simp only [coeff_mk]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · have h0 : d 0 = 0 := d_even 0
      simp [h0]
    · have h1 : ¬ Even (2 * (m + 1) - 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨m, by omega⟩
      have h3 : (if 3 ≤ 2 * (m + 1) then
          (if Even (2 * (m + 1) - 3) then d ((2 * (m + 1) - 3) / 2)
            else 0) else (0 : ZMod 2)) = 0 := by
        rcases m with _ | m
        · rfl
        · have : ¬ Even (2 * (m + 1 + 1) - 3) := by
            rw [Nat.not_even_iff_odd]; exact ⟨m, by omega⟩
          simp only [if_neg this, ite_self]
      have h2 : 2 * (m + 1) - 2 = 2 * m := by omega
      have h4 : ¬ (2 * (m + 1) = 1) := by omega
      simp only [h3, h2, d_even, if_neg h1, if_neg h4, ite_self, add_zero]
  · rcases m with _ | m
    · have h0 : d 0 = 0 := d_even 0
      have h1 : d 1 = 1 := by
        have := d_odd 0
        rw [h0] at this
        simpa using this
      simp [h0, h1]
      decide
    · have a1 : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
      have a2 : 2 * (m + 1) + 1 - 3 = 2 * m := by omega
      have a3 : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
      have a4 : ¬ (2 * (m + 1) + 1 = 1) := by omega
      have a5 : 2 * (m + 1) / 2 = m + 1 := by omega
      have a6 : 2 * m / 2 = m := by omega
      have b1 : 1 ≤ 2 * (m + 1) + 1 := by omega
      have b2 : 3 ≤ 2 * (m + 1) + 1 := by omega
      have b3 : 2 ≤ 2 * (m + 1) + 1 := by omega
      have c := d_odd (m + 1)
      simp only [a1, a2, a3, a5, a6, c, d_odd, if_pos b1, if_pos b2, if_pos b3,
        if_pos (even_two_mul _), if_neg a4]
      generalize d (m + 1) = x
      generalize d m = y
      revert x y
      decide

end OMA.Proof_arxiv_1807_11899

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11899.main :=
  OMA.Proof_arxiv_1807_11899.main_proof

