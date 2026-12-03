import OMAStatements.S_oeis_a132064
import Mathlib

-- Based on Air-crypto’s digit invariant in the first proof, PR #50802.
open Filter Topology OMA.S_oeis_a132064

namespace OMA.Rev

-- Reading a digit list in the opposite order puts its leading digit in the units place.
lemma edge_digits {l : List ℕ} {k : ℕ} (len : l.length = k + 1)
    (digits : ∀ x ∈ l, x < 10) :
    let c := Nat.ofDigits 10 l.reverse % 10
    c * 10 ^ k ≤ Nat.ofDigits 10 l ∧ Nat.ofDigits 10 l < (c + 1) * 10 ^ k := by
  have ne : l ≠ [] := by intro h; simp [h] at len
  obtain ⟨t, x, rfl⟩ : ∃ t x, l = t ++ [x] :=
    ⟨l.dropLast, l.getLast ne, (List.dropLast_append_getLast ne).symm⟩
  have ht : t.length = k := by simpa using len
  have hx : x < 10 := digits x (by simp)
  have hb := Nat.ofDigits_lt_base_pow_length (l := t) (by decide : 1 < 10)
    (fun d hd => digits d (by simp [hd]))
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.ofDigits_append, ht, Nat.ofDigits_nil, mul_zero, add_zero]
  rw [ht] at hb
  rw [Nat.add_mul, one_mul, mul_comm x (10 ^ k)]
  omega

lemma rev_spec (m k c d : ℕ) (hc1 : 1 ≤ c) (hc : c ≤ 9) (hd : m % 10 = d)
    (h1 : c * 10 ^ k ≤ m) (h2 : m < (c + 1) * 10 ^ k) :
    let r := Nat.ofDigits 10 (Nat.digits 10 m).reverse
    d * 10 ^ k ≤ r ∧ r < (d + 1) * 10 ^ k ∧ r % 10 = c := by
  have len : (Nat.digits 10 m).length = k + 1 := by
    apply le_antisymm
    · apply (Nat.digits_length_le_iff (by decide) _).2
      rw [pow_succ, mul_comm]
      exact h2.trans_le (Nat.mul_le_mul_right _ (by omega))
    · apply Nat.succ_le_of_lt ((Nat.lt_digits_length_iff (by decide) _).2 ?_)
      exact (Nat.le_mul_of_pos_left _ hc1).trans h1
  have digits := fun x (hx : x ∈ Nat.digits 10 m) => Nat.digits_lt_base (by decide) hx
  have first := edge_digits len digits
  have last := edge_digits (l := (Nat.digits 10 m).reverse) (by simpa using len)
    (fun x hx => digits x (by simpa using hx))
  simp only [List.reverse_reverse, Nat.ofDigits_digits, hd] at last
  simp only [Nat.ofDigits_digits] at first
  exact ⟨last.1, last.2, (Nat.div_eq_of_lt_le first.1 first.2).symm.trans (Nat.div_eq_of_lt_le h1 h2)⟩

lemma root_limit (f : ℕ → ℕ) (h : ∀ᶠ n in atTop, 10 ^ (n - 2) ≤ f n ∧ f n ≤ 10 ^ n) :
    Tendsto (fun n : ℕ => (f n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 10) := by
  have hlim : Tendsto (fun n : ℕ => 1 - 2 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  have hl : Tendsto (fun n : ℕ => (10 : ℝ) ^ (1 - 2 / (n : ℝ))) atTop (𝓝 10) := by
    simpa only [Real.rpow_one] using (tendsto_const_nhds (x := (10 : ℝ))).rpow hlim
      (Or.inl (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have e : 1 - 2 / (n : ℝ) = ((n - 2 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
      rw [Nat.cast_sub hn2]; push_cast; field_simp
    rw [e, Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn.1) (by positivity)
  · filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
    have bound := Real.rpow_le_rpow (show (0 : ℝ) ≤ f n by positivity)
      (show (f n : ℝ) ≤ (10 : ℝ) ^ n by exact_mod_cast hn.2) (show 0 ≤ 1 / (n : ℝ) by positivity)
    simpa only [one_div, Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 10 by norm_num)
      (show n ≠ 0 by omega)] using bound

-- From index 8 each term begins with 4 and ends with 1.
lemma stable (j : ℕ) : 4 * 10 ^ (j + 6) ≤ a (j + 8) ∧
    a (j + 8) < 5 * 10 ^ (j + 6) ∧ a (j + 8) % 10 = 1 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    obtain ⟨lo, hi, units⟩ := ih
    have step := rev_spec (4 * a (j + 8)) (j + 6 + 1) 1 4 (by decide) (by decide)
      (by omega) (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    exact step

end OMA.Rev

theorem OMA.solution : type_of% @OMA.S_oeis_a132064.main := by
  apply OMA.Rev.root_limit
  filter_upwards [eventually_ge_atTop 8] with n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
  obtain ⟨lo, hi, _⟩ := OMA.Rev.stable j
  have upper : 5 * 10 ^ (j + 6) ≤ 10 ^ (j + 8) := by
    calc 5 * 10 ^ (j + 6) ≤ 100 * 10 ^ (j + 6) := by omega
      _ = 10 ^ (j + 8) := by rw [show j + 8 = (j + 6) + 2 by omega, pow_add]; ring
  rw [show j + 8 - 2 = j + 6 by omega]
  exact ⟨by omega, hi.le.trans upper⟩
