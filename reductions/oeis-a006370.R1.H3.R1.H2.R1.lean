import OMAReductions.R_oeis_a006370_R1_H3_R1

/-!
# Reduction of `oeis-a006370.R1.H3.R1.H2` modulo `2^21 = 2097152`

Lifting the 71 surviving residue classes modulo `2^13 = 8192` in `oeis-a006370.R1.H3.R1.H2` by
8 more 2-adic bits (`256` lifts each, `18176` classes modulo `2,097,152`):
* `9708` classes (`53.41%`) have a uniform affine accelerated Collatz chain of at most `21` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^21`,
  certified by `checkDropAux_sound`.
* The remaining `8468` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 71 mod-8192 classes (`[18, 18, 18, 17]`).
-/

namespace OMA.R_oeis_a006370_R1_H3_R1_H2_R1

open OMA.S_oeis_a006370

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_eq_collatzStep (m : ℕ) : ∃ d : ℕ, collatzStep^[d] m = T m := by
  unfold T
  by_cases h : m % 2 = 0
  · refine ⟨1, ?_⟩
    simp [collatzStep, Nat.even_iff.mpr h, h]
  · refine ⟨2, ?_⟩
    have hodd : ¬ Even m := by rw [Nat.even_iff]; exact h
    have heven : Even (3 * m + 1) := by rw [Nat.even_iff]; omega
    simp [Function.iterate_succ_apply', collatzStep, hodd, heven, h]

private lemma accelerated_iterate (n : ℕ) : ∀ j : ℕ, ∃ k : ℕ, collatzStep^[k] n = T^[j] n
  | 0 => ⟨0, rfl⟩
  | j + 1 => by
    obtain ⟨k, hk⟩ := accelerated_iterate n j
    obtain ⟨d, hd⟩ := T_eq_collatzStep (T^[j] n)
    refine ⟨d + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hd, Function.iterate_succ_apply']

private lemma T_step (a x cur : ℕ) :
    T (2 * (a * x) + cur) = (if cur % 2 == 0 then a else 3 * a) * x + T cur := by
  unfold T
  by_cases h : cur % 2 = 0
  · have h2 : (2 * (a * x) + cur) % 2 = 0 := by omega
    simp [h, h2]
    omega
  · have h2 : (2 * (a * x) + cur) % 2 ≠ 0 := by omega
    have hbeq : (cur % 2 == 0) = false := beq_false_of_ne h
    simp only [h, h2, hbeq, ite_false, Bool.false_eq_true]
    rw [show 3 * (2 * (a * x) + cur) + 1 = (3 * cur + 1) + 2 * (3 * a * x) by ring,
      Nat.add_mul_div_left _ _ (by decide), add_comm]

private def checkDropAux (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, j, a, cur =>
    if 0 < j && cur < b && a ≤ 2 ^ j then true
    else
      let a' := if cur % 2 == 0 then a else 3 * a
      let cur' := T cur
      checkDropAux b fuel (j + 1) a' cur'

private lemma checkDropAux_sound (e b : ℕ) : ∀ fuel j a cur : ℕ,
    j + fuel = e + 1 →
    cur = T^[j] b →
    (∀ x : ℕ, T^[j] (2 ^ j * x + b) = a * x + cur) →
    checkDropAux b fuel j a cur = true →
    ∃ j' ≤ e, T^[j'] b < b ∧ ∀ x : ℕ, T^[j'] (2 ^ j' * x + b) ≤ 2 ^ j' * x + T^[j'] b
  | 0, _, _, _, _, _, _, h => by simp [checkDropAux] at h
  | fuel + 1, j, a, cur, hsum, hcur, haff, h => by
    unfold checkDropAux at h
    by_cases hc : (0 < j && cur < b && a ≤ 2 ^ j) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨j, by omega, hcur ▸ hc.1.2, fun x => ?_⟩
      rw [haff x, hcur]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right x hc.2) _
    · rw [if_neg hc] at h
      refine checkDropAux_sound e b fuel (j + 1) (if cur % 2 == 0 then a else 3 * a) (T cur)
        (by omega) ?_ (fun x => ?_) h
      · rw [Function.iterate_succ_apply', hcur]
      · rw [Function.iterate_succ_apply', pow_succ',
          show 2 * 2 ^ j * x + b = 2 ^ j * (2 * x) + b by ring,
          haff (2 * x), show a * (2 * x) + cur = 2 * (a * x) + cur by ring]
        exact T_step a x cur

private lemma forward_descent_21 {n : ℕ}
    (hc : checkDropAux (n % 2 ^ 21) 22 0 1 (n % 2 ^ 21) = true) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  let b := n % 2 ^ 21
  let q := n / 2 ^ 21
  have hn : 2 ^ 21 * q + b = n := Nat.div_add_mod n (2 ^ 21)
  obtain ⟨j', hj', hdrop, hbound⟩ := checkDropAux_sound 21 b 22 0 1 b rfl rfl (by simp) hc
  let x := 2 ^ (21 - j') * q
  have hx : 2 ^ j' * x + b = n := by
    dsimp [x]
    rw [← Nat.mul_assoc, ← pow_add, show j' + (21 - j') = 21 by omega]
    exact hn
  have hle := hbound x
  rw [hx] at hle
  have hlt : T^[j'] n < n := by
    calc T^[j'] n ≤ 2 ^ j' * x + T^[j'] b := hle
      _ < 2 ^ j' * x + b := Nat.add_lt_add_left hdrop _
      _ = n := hx
  obtain ⟨k, hk⟩ := accelerated_iterate n j'
  exact ⟨k, hk ▸ hlt⟩

private theorem chk_0 :
    ∀ s ∈ ([27, 91, 155, 251, 283, 411, 603, 667, 763, 795, 859, 1051, 1115, 1179, 1275, 1307, 1627, 1691] : List ℕ), ∀ q ∈ List.range 256,
      (0x14170413171014001317141310131410141710031317140314131410130314b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a0009875fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ffe202800262e282620262820282e2006262e28062826282026062800282e08262504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c1410141710031317140314131410130314001417041317101400131714131013fe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6d504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c77d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d776070a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a085d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf4c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c502620262820282e2006262e28062826282026062800282e08262e202800262e2819db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb05c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c50005aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5ebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bb : ℕ).testBit (([27, 91, 155, 251, 283, 411, 603, 667, 763, 795, 859, 1051, 1115, 1179, 1275, 1307, 1627, 1691] : List ℕ).findIdx (· == s) * 256 + q) = true ∨
        checkDropAux (s + 8192 * q) 22 0 1 (s + 8192 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([1819, 1883, 2043, 2139, 2299, 2459, 2651, 2715, 2811, 2843, 3099, 3163, 3227, 3323, 3355, 3611, 3739, 3867] : List ℕ), ∀ q ∈ List.range 256,
      (0x8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df282e08262e202800262e282620262820282e2006262e2806282628202606280031abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f0262e282620262820282e2006262e28062826282026062800282e08262e20280f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7b5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19dad8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefae317141310131410141710031317140314131410130314001417041317101400101898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b88bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b7962820282e2006262e28062826282026062800282e08262e202800262e282620269b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be2c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c400ffff7dff7fffff7fffffffff7fffffffffffffffffffffef7ff7ffff7fffffff : ℕ).testBit (([1819, 1883, 2043, 2139, 2299, 2459, 2651, 2715, 2811, 2843, 3099, 3163, 3227, 3323, 3355, 3611, 3739, 3867] : List ℕ).findIdx (· == s) * 256 + q) = true ∨
        checkDropAux (s + 8192 * q) 22 0 1 (s + 8192 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([3931, 4123, 4187, 4347, 4379, 4635, 4699, 4763, 4891, 5147, 5211, 5403, 5659, 5915, 6139, 6171, 6235, 6395] : List ℕ), ∀ q ∈ List.range 256,
      (0x5636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d57ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa41014171003131714031413141013031400141704131710140013171413101310314131410130314001417041317101400131714131013141014171003131714ffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fc50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c5046de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaacab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6af515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5d1317140314131410130314001417041317101400131714131013141014171003fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7772aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c504000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c50f6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7f2e2006262e28062826282026062800282e08262e202800262e282620262820288b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801897636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f615 : ℕ).testBit (([3931, 4123, 4187, 4347, 4379, 4635, 4699, 4763, 4891, 5147, 5211, 5403, 5659, 5915, 6139, 6171, 6235, 6395] : List ℕ).findIdx (· == s) * 256 + q) = true ∨
        checkDropAux (s + 8192 * q) 22 0 1 (s + 8192 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([6427, 6555, 6811, 6907, 6939, 7163, 7195, 7323, 7419, 7451, 7579, 7707, 7835, 7931, 7963, 8027, 8187] : List ℕ), ∀ q ∈ List.range 256,
      (0x82e2006262e28062826282026062800282e08262e202800262e28262026282021410130314001417041317101400131714131013141014171003131714031413fbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbffff50004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c404050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c76d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c670413171014001317141310131410141710031317140314131410130314001412098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b80988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a4171003131714031413141013031400141704131710140013171413101314101141314101303140014170413171014001317141310131410141710031317140300262e282620262820282e2006262e28062826282026062800282e08262e2028ffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffb5f7d3fff5728062826282026062800282e08262e202800262e282620262820282e2006262eaebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a : ℕ).testBit (([6427, 6555, 6811, 6907, 6939, 7163, 7195, 7323, 7419, 7451, 7579, 7707, 7835, 7931, 7963, 8027, 8187] : List ℕ).findIdx (· == s) * 256 + q) = true ∨
        checkDropAux (s + 8192 * q) 22 0 1 (s + 8192 * q) = true := by
  decide +kernel

private theorem part_256 :
    ∀ q ∈ List.range 256,
      (27 + 32 * q) ∈ ([59, 123, 187, 219, 315, 347, 379, 443, 475, 507, 539, 571, 635, 699, 731, 827, 891, 923, 955, 987, 1019, 1083, 1147, 1211, 1243, 1339, 1371, 1403, 1435, 1467, 1499, 1531, 1563, 1595, 1659, 1723, 1755, 1787, 1851, 1915, 1947, 1979, 2011, 2075, 2107, 2171, 2203, 2235, 2267, 2331, 2363, 2395, 2427, 2491, 2523, 2555, 2587, 2619, 2683, 2747, 2779, 2875, 2907, 2939, 2971, 3003, 3035, 3067, 3131, 3195, 3259, 3291, 3387, 3419, 3451, 3483, 3515, 3547, 3579, 3643, 3675, 3707, 3771, 3803, 3835, 3899, 3963, 3995, 4027, 4059, 4091, 4155, 4219, 4251, 4283, 4315, 4411, 4443, 4475, 4507, 4539, 4571, 4603, 4667, 4731, 4795, 4827, 4859, 4923, 4955, 4987, 5019, 5051, 5083, 5115, 5179, 5243, 5275, 5307, 5339, 5371, 5435, 5467, 5499, 5531, 5563, 5595, 5627, 5691, 5723, 5755, 5787, 5819, 5851, 5883, 5947, 5979, 6011, 6043, 6075, 6107, 6203, 6267, 6299, 6331, 6363, 6459, 6491, 6523, 6587, 6619, 6651, 6683, 6715, 6747, 6779, 6843, 6875, 6971, 7003, 7035, 7067, 7099, 7131, 7227, 7259, 7291, 7355, 7387, 7483, 7515, 7547, 7611, 7643, 7675, 7739, 7771, 7803, 7867, 7899, 7995, 8059, 8091, 8123, 8155] : List ℕ) ∨
        (27 + 32 * q) ∈ (([27, 91, 155, 251, 283, 411, 603, 667, 763, 795, 859, 1051, 1115, 1179, 1275, 1307, 1627, 1691] ++ [1819, 1883, 2043, 2139, 2299, 2459, 2651, 2715, 2811, 2843, 3099, 3163, 3227, 3323, 3355, 3611, 3739, 3867]) ++
          ([3931, 4123, 4187, 4347, 4379, 4635, 4699, 4763, 4891, 5147, 5211, 5403, 5659, 5915, 6139, 6171, 6235, 6395] ++ [6427, 6555, 6811, 6907, 6939, 7163, 7195, 7323, 7419, 7451, 7579, 7707, 7835, 7931, 7963, 8027, 8187]) : List ℕ) := by
  decide +kernel

/-- Surviving lifts mod `2^21 = 2097152`, group 1 of 4 (`18` mod-8192 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, n % 8192 ∈ ([27, 91, 155, 251, 283, 411, 603, 667, 763, 795, 859, 1051, 1115, 1179, 1275, 1307, 1627, 1691] : List ℕ) →
    (0x14170413171014001317141310131410141710031317140314131410130314b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a0009875fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ffe202800262e282620262820282e2006262e28062826282026062800282e08262504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c1410141710031317140314131410130314001417041317101400131714131013fe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6d504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c77d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d776070a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a085d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf4c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c502620262820282e2006262e28062826282026062800282e08262e202800262e2819db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb05c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c50005aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5ebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bb : ℕ).testBit (([27, 91, 155, 251, 283, 411, 603, 667, 763, 795, 859, 1051, 1115, 1179, 1275, 1307, 1627, 1691] : List ℕ).findIdx (· == n % 8192) * 256 + n / 8192 % 256) = true →
    ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving lifts mod `2^21 = 2097152`, group 2 of 4 (`18` mod-8192 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8192 ∈ ([1819, 1883, 2043, 2139, 2299, 2459, 2651, 2715, 2811, 2843, 3099, 3163, 3227, 3323, 3355, 3611, 3739, 3867] : List ℕ) →
    (0x8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df282e08262e202800262e282620262820282e2006262e2806282628202606280031abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f0262e282620262820282e2006262e28062826282026062800282e08262e20280f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7b5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19dad8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefae317141310131410141710031317140314131410130314001417041317101400101898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b88bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b7962820282e2006262e28062826282026062800282e08262e202800262e282620269b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be2c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c400ffff7dff7fffff7fffffffff7fffffffffffffffffffffef7ff7ffff7fffffff : ℕ).testBit (([1819, 1883, 2043, 2139, 2299, 2459, 2651, 2715, 2811, 2843, 3099, 3163, 3227, 3323, 3355, 3611, 3739, 3867] : List ℕ).findIdx (· == n % 8192) * 256 + n / 8192 % 256) = true →
    ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving lifts mod `2^21 = 2097152`, group 3 of 4 (`18` mod-8192 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, n % 8192 ∈ ([3931, 4123, 4187, 4347, 4379, 4635, 4699, 4763, 4891, 5147, 5211, 5403, 5659, 5915, 6139, 6171, 6235, 6395] : List ℕ) →
    (0x5636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d57ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa41014171003131714031413141013031400141704131710140013171413101310314131410130314001417041317101400131714131013141014171003131714ffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fc50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c5046de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaacab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6af515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5d1317140314131410130314001417041317101400131714131013141014171003fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7772aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c504000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c50f6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7f2e2006262e28062826282026062800282e08262e202800262e282620262820288b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801897636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f615 : ℕ).testBit (([3931, 4123, 4187, 4347, 4379, 4635, 4699, 4763, 4891, 5147, 5211, 5403, 5659, 5915, 6139, 6171, 6235, 6395] : List ℕ).findIdx (· == n % 8192) * 256 + n / 8192 % 256) = true →
    ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving lifts mod `2^21 = 2097152`, group 4 of 4 (`17` mod-8192 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, n % 8192 ∈ ([6427, 6555, 6811, 6907, 6939, 7163, 7195, 7323, 7419, 7451, 7579, 7707, 7835, 7931, 7963, 8027, 8187] : List ℕ) →
    (0x82e2006262e28062826282026062800282e08262e202800262e28262026282021410130314001417041317101400131714131013141014171003131714031413fbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbffff50004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c404050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c76d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c670413171014001317141310131410141710031317140314131410130314001412098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b80988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a4171003131714031413141013031400141704131710140013171413101314101141314101303140014170413171014001317141310131410141710031317140300262e282620262820282e2006262e28062826282026062800282e08262e2028ffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffb5f7d3fff5728062826282026062800282e08262e202800262e282620262820282e2006262eaebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a : ℕ).testBit (([6427, 6555, 6811, 6907, 6939, 7163, 7195, 7323, 7419, 7451, 7579, 7707, 7835, 7931, 7963, 8027, 8187] : List ℕ).findIdx (· == n % 8192) * 256 + n / 8192 % 256) = true →
    ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006370_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n h32 hnot
  have hmod : n % 8192 + 8192 * (n / 8192 % 256) = n % 2 ^ 21 := by omega
  have hq : n / 8192 % 256 ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hq256 : n % 8192 / 32 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have hmod32 : 27 + 32 * (n % 8192 / 32) = n % 8192 := by omega
  have hr : n % 8192 ∈ ((([27, 91, 155, 251, 283, 411, 603, 667, 763, 795, 859, 1051, 1115, 1179, 1275, 1307, 1627, 1691] ++ [1819, 1883, 2043, 2139, 2299, 2459, 2651, 2715, 2811, 2843, 3099, 3163, 3227, 3323, 3355, 3611, 3739, 3867]) ++ ([3931, 4123, 4187, 4347, 4379, 4635, 4699, 4763, 4891, 5147, 5211, 5403, 5659, 5915, 6139, 6171, 6235, 6395] ++ [6427, 6555, 6811, 6907, 6939, 7163, 7195, 7323, 7419, 7451, 7579, 7707, 7835, 7931, 7963, 8027, 8187])) : List ℕ) := by
    rcases part_256 (n % 8192 / 32) hq256 with hex | hsurv
    · rw [hmod32] at hex
      exact absurd hex hnot
    · rw [hmod32] at hsurv
      exact hsurv
  simp only [List.mem_append] at hr
  rcases hr with (hs | hs) | (hs | hs)
  · rcases chk_0 (n % 8192) hs (n / 8192 % 256) hq with hm | hc
    · exact h1 n hs hm
    · rw [hmod] at hc
      exact forward_descent_21 hc
  · rcases chk_1 (n % 8192) hs (n / 8192 % 256) hq with hm | hc
    · exact h2 n hs hm
    · rw [hmod] at hc
      exact forward_descent_21 hc
  · rcases chk_2 (n % 8192) hs (n / 8192 % 256) hq with hm | hc
    · exact h3 n hs hm
    · rw [hmod] at hc
      exact forward_descent_21 hc
  · rcases chk_3 (n % 8192) hs (n / 8192 % 256) hq with hm | hc
    · exact h4 n hs hm
    · rw [hmod] at hc
      exact forward_descent_21 hc

end OMA.R_oeis_a006370_R1_H3_R1_H2_R1
