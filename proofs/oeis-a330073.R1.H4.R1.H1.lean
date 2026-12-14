import OMAReductions.R_oeis_a330073_R1_H4_R1

/-!
For `5 ∣ a`, `f (a * q + b)` is again affine in `q`: `(a / 5) * q + b / 5` when `5 ∣ b`, and
`6a * q + 5 (b / 5 + b + 1)` otherwise. Iterating this symbolically from `3125 * q + r` reaches
`a' * q + b'` with `a' < 3125` and `b' < r` within nine steps for each of the 144 classes, which a
Boolean checker confirms by `decide`.
-/

namespace OMA.P_a330073H4H1F1h

open OMA.S_oeis_a330073

/-- One symbolic step on `a * q + b` (valid when `5 ∣ a`). -/
def stp (a b : ℕ) : ℕ × ℕ :=
  if b % 5 = 0 then (a / 5, b / 5) else (6 * a, 5 * (b / 5 + b + 1))

lemma f_affine (a b q : ℕ) (ha : 5 ∣ a) : f (a * q + b) = (stp a b).1 * q + (stp a b).2 := by
  obtain ⟨c, rfl⟩ := ha
  have hm : (5 * c * q + b) % 5 = b % 5 := by
    rw [mul_assoc]
    omega
  have hd : (5 * c * q + b) / 5 = c * q + b / 5 := by
    rw [mul_assoc]
    omega
  have h5 : 5 * c / 5 = c := by omega
  unfold f stp
  rw [hm, hd]
  split_ifs with h
  · show c * q + b / 5 = 5 * c / 5 * q + b / 5
    rw [h5]
  · show 5 * (c * q + b / 5 + (5 * c * q + b) + 1) = 6 * (5 * c) * q + 5 * (b / 5 + b + 1)
    ring

/-- Checks a descent certificate within `n` symbolic steps. -/
def desc (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | a, b, 0 => decide (a < 3125 ∧ b < r)
  | a, b, n + 1 => decide (a < 3125 ∧ b < r) || (decide (a % 5 = 0) && desc r (stp a b).1 (stp a b).2 n)

lemma base {a b r q : ℕ} (h : decide (a < 3125 ∧ b < r) = true) : a * q + b < 3125 * q + r := by
  obtain ⟨ha, hb⟩ := of_decide_eq_true h
  have : a * q ≤ 3125 * q := Nat.mul_le_mul_right q ha.le
  omega

lemma desc_sound (r : ℕ) : ∀ n a b, desc r a b n = true →
    ∀ q, ∃ k, f^[k] (a * q + b) < 3125 * q + r := by
  intro n
  induction n with
  | zero =>
    intro a b h q
    exact ⟨0, base h⟩
  | succ n ih =>
    intro a b h q
    simp only [desc, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h5, h⟩
    · exact ⟨0, base h⟩
    · have ha : 5 ∣ a := Nat.dvd_of_mod_eq_zero (of_decide_eq_true h5)
      obtain ⟨k, hk⟩ := ih _ _ h q
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, f_affine a b q ha]
      exact hk

set_option maxRecDepth 100000 in
theorem sol : OMA.R_oeis_a330073_R1_H4_R1.H1 := by
  intro y _ _ hmem
  have hall : ∀ r ∈ ([59, 64, 74, 89, 109, 124, 134, 144, 164, 184, 199, 219, 264, 269, 334, 339, 349, 384, 419, 439, 459, 469, 474, 494, 514, 539, 544, 549, 609, 624, 674, 714, 734, 744, 749, 769, 789, 809, 814, 824, 844, 884, 934, 949, 1009, 1014, 1019, 1044, 1064, 1084, 1089, 1099, 1119, 1139, 1174, 1209, 1219, 1224, 1289, 1294, 1339, 1359, 1374, 1394, 1414, 1424, 1434, 1449, 1469, 1484, 1494, 1499, 1564, 1634, 1669, 1684, 1689, 1699, 1709, 1724, 1744, 1759, 1764, 1769, 1799, 1839, 1889, 1959, 1964, 1969, 1974, 1984, 1999, 2019, 2039, 2044, 2059, 2074, 2094, 2164, 2174, 2234, 2244, 2249, 2259, 2294, 2314, 2334, 2349, 2369, 2389, 2424, 2434, 2439, 2449, 2509, 2519, 2589, 2609, 2624, 2639, 2644, 2664, 2684, 2699, 2709, 2714, 2719, 2724, 2794, 2844, 2884, 2914, 2919, 2924, 2939, 2959, 2974, 2984, 2994, 2999, 3014, 3049, 3119] : List ℕ), desc r 3125 r 9 = true := by
    decide
  obtain ⟨k, hk⟩ := desc_sound (y % 3125) 9 3125 (y % 3125) (hall _ hmem) (y / 3125)
  refine ⟨k, ?_⟩
  rw [Nat.div_add_mod] at hk
  exact hk

end OMA.P_a330073H4H1F1h

theorem OMA.solution : OMA.R_oeis_a330073_R1_H4_R1.H1 := OMA.P_a330073H4H1F1h.sol
