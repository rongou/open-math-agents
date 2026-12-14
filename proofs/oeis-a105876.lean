import OMAStatements.S_oeis_a105876

-- Credit: @max-otc (statement and original proof), @Masquer (shorter proof #213912).
-- Instead of comparing magnitudes of powers, use divisibility by 2 and its cube.
open OMA.S_oeis_a105876 in
theorem OMA.solution : type_of% @OMA.S_oeis_a105876.main := by
  intro hA
  have hm : ∀ k : ℕ, (∃ b : ℤ, b ^ k = -4) → k ≤ 1 := by
    rintro k ⟨b, hb⟩
    by_contra! hk
    by_cases h : k = 2
    · subst k
      nlinarith [sq_nonneg b]
    have hn : b.natAbs ^ k = 4 := by rw [← Int.natAbs_pow, hb] <;> rfl
    have hd : 2 ∣ b.natAbs :=
      Nat.prime_two.dvd_of_dvd_pow (n := k) (by rw [hn]; decide)
    have h8 : (2 : ℕ) ^ 3 ∣ b.natAbs ^ k :=
      pow_dvd_pow_of_dvd_of_le hd (by omega)
    rw [hn] at h8
    norm_num at h8
  have hd : artinDensity 1 (-1) = artinConstant := by
    unfold artinDensity
    rw [if_neg (by decide)]
    unfold artinFactor artinConstant
    exact tprod_congr fun q => if_neg (fun h => q.prop.ne_one (Nat.dvd_one.mp h))
  rw [← hd]
  refine hA (-4) 1 (-1) 2 (by norm_num) ?_ ⟨-4, by norm_num⟩ hm
    (isUnit_one.neg).squarefree (by norm_num)
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]
