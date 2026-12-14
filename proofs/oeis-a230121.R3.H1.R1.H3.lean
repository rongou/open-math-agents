import OMAReductions.R_oeis_a230121_R3_H1_R1

namespace OMA.A230121H3

theorem finish (n : ℕ) (x y z t : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 ≤ t)
    (hs : x + y + z = n) (he : x*(x+1)+y*(y+1)+z*(z+1) = t*(t+1)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx.le
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy.le
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  have he' : a*(a+1)+b*(b+1)+c*(c+1) = e*(e+1) := by exact_mod_cast he
  have hs' : a + b + c = n := by exact_mod_cast hs
  have ha : 0 < a := by exact_mod_cast hx
  have hb : 0 < b := by exact_mod_cast hy
  have hc : 0 < c := by exact_mod_cast hz
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
      | exact ⟨a, b, c, e, by omega, by omega, by omega, by omega,
          OMA.R_oeis_a230121_R3.tri_sum _ _ _ _ (by linarith)⟩
      | exact ⟨a, c, b, e, by omega, by omega, by omega, by omega,
          OMA.R_oeis_a230121_R3.tri_sum _ _ _ _ (by linarith)⟩
      | exact ⟨b, a, c, e, by omega, by omega, by omega, by omega,
          OMA.R_oeis_a230121_R3.tri_sum _ _ _ _ (by linarith)⟩
      | exact ⟨b, c, a, e, by omega, by omega, by omega, by omega,
          OMA.R_oeis_a230121_R3.tri_sum _ _ _ _ (by linarith)⟩
      | exact ⟨c, a, b, e, by omega, by omega, by omega, by omega,
          OMA.R_oeis_a230121_R3.tri_sum _ _ _ _ (by linarith)⟩
      | exact ⟨c, b, a, e, by omega, by omega, by omega, by omega,
          OMA.R_oeis_a230121_R3.tri_sum _ _ _ _ (by linarith)⟩

end OMA.A230121H3

theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1.H3 := by
  unfold OMA.R_oeis_a230121_R3_H1_R1.H3
  intro n k hk70 hk hres
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 31 ∧ k = 31*q + r :=
    ⟨k/31, k%31, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 31).symm⟩
  have hq2 : 2 ≤ q := by omega
  obtain ⟨w, hw⟩ : ∃ w, 2*w = q*(31*q+2*r+1) := by
    rcases Nat.even_or_odd q with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a*(31*q+2*r+1), by rw [ha]; ring⟩
    · exact ⟨q*(31*a+r+16), by rw [ha]; ring⟩
  have h1 : (31*q+r)*(31*q+r+1) = 31*(q*(31*q+2*r+1)) + r*(r+1) := by ring
  have hn : 2*(n+3) = 62*w + r*(r+1) := by
    first | linarith | nlinarith [hk, h1, hw]
  have hw' : (2:ℤ)*w = q*(31*q+2*r+1) := by exact_mod_cast hw
  have hn' : (2:ℤ)*(n+3) = 62*w + r*(r+1) := by exact_mod_cast hn
  have hq2' : (2:ℤ) ≤ q := by exact_mod_cast hq2
  have hqq : (2:ℤ)*q ≤ q*q := mul_le_mul_of_nonneg_right hq2' (by positivity)
  have hcase : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 12 ∨
      r = 13 ∨ r = 15 ∨ r = 17 ∨ r = 18 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 27 ∨
      r = 28 ∨ r = 29 ∨ r = 30 := by omega
  clear h1 hk hn hw
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (3*(w:ℤ) - 21*q - 2) (6*(w:ℤ) - 11*q - 1) (22*(w:ℤ) + 32*q) (23*(w:ℤ) + 25*q + 1) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ)) (10*(w:ℤ) - 1) (15*(w:ℤ) - 1) (19*(w:ℤ) - 1) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | ring
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) + 16*q + 1) (10*(w:ℤ) - 25*q - 2) (15*(w:ℤ) + 9*q + 1) (19*(w:ℤ) - q + 2) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (4*(w:ℤ) - 19*q - 3) (8*(w:ℤ) + 24*q + 3) (19*(w:ℤ) - 5*q + 3) (21*(w:ℤ) + q + 5) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) + 21*q + 7) (10*(w:ℤ) + 4*q + 7) (15*(w:ℤ) - 25*q + 4) (19*(w:ℤ) - 11*q + 11) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) - 16*q) (10*(w:ℤ) + 25*q + 14) (15*(w:ℤ) - 9*q + 11) (19*(w:ℤ) + q + 18) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (3*(w:ℤ) + 19*q + 7) (6*(w:ℤ) - 24*q - 1) (22*(w:ℤ) + 5*q + 27) (23*(w:ℤ) + q + 28) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) + 8) (10*(w:ℤ) + 14) (15*(w:ℤ) + 20) (19*(w:ℤ) + 26) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | ring
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) + 16*q + 20) (10*(w:ℤ) - 25*q + 14) (15*(w:ℤ) + 9*q + 41) (19*(w:ℤ) - q + 48) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) - 21*q + 7) (10*(w:ℤ) - 4*q + 27) (15*(w:ℤ) + 25*q + 54) (19*(w:ℤ) + 11*q + 61) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (4*(w:ℤ) - 19*q + 5) (8*(w:ℤ) + 24*q + 42) (19*(w:ℤ) - 5*q + 70) (21*(w:ℤ) + q + 82) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) + 21*q + 40) (10*(w:ℤ) + 4*q + 51) (15*(w:ℤ) - 25*q + 59) (19*(w:ℤ) - 11*q + 88) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) - 16*q + 22) (10*(w:ℤ) + 25*q + 69) (15*(w:ℤ) - 9*q + 77) (19*(w:ℤ) + q + 106) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) + 44) (10*(w:ℤ) + 74) (15*(w:ℤ) + 110) (19*(w:ℤ) + 140) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | ring
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (3*(w:ℤ) - 19*q + 9) (6*(w:ℤ) + 24*q + 65) (22*(w:ℤ) - 5*q + 176) (23*(w:ℤ) - q + 188) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) + 16*q + 64) (10*(w:ℤ) - 25*q + 69) (15*(w:ℤ) + 9*q + 140) (19*(w:ℤ) - q + 169) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) - 21*q + 40) (10*(w:ℤ) - 4*q + 93) (15*(w:ℤ) + 25*q + 164) (19*(w:ℤ) + 11*q + 193) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (4*(w:ℤ) + 19*q + 64) (8*(w:ℤ) - 24*q + 75) (19*(w:ℤ) + 5*q + 236) (21*(w:ℤ) - q + 256) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) - 16*q + 63) (10*(w:ℤ) + 25*q + 153) (15*(w:ℤ) - 9*q + 187) (19*(w:ℤ) + q + 250) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (6*(w:ℤ) + 84) (10*(w:ℤ) + 139) (15*(w:ℤ) + 209) (19*(w:ℤ) + 265) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | ring
  · try norm_num at hw' hn'
    refine OMA.A230121H3.finish n (3*(w:ℤ) + 21*q + 64) (6*(w:ℤ) + 11*q + 100) (22*(w:ℤ) - 32*q + 298) (23*(w:ℤ) - 25*q + 321) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | linarith | nlinarith [hw', hqq, hq2'] | linear_combination (-31:ℤ) * hw'
