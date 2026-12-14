import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Mod-`2 ^ 20` accelerated Collatz sieve for `CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3`

Lifting the 16 classes modulo `1024` (`9152` surviving classes modulo `65536`, `16384` classes
modulo `2 ^ 20 = 1,048,576`):
* Every excluded class and `1701` of the `9152` surviving mod-`65536` classes
  (`18.59%` new elimination; `54.52%` overall mod `2 ^ 20`) have a uniform affine
  accelerated Collatz chain of at most `20` steps (`≤ 40` unaccelerated `collatzStep` steps) whose
  constant term drops strictly below `b = n % 2 ^ 20` with multiplier `a ≤ 2 ^ j`, contradicting the
  leaf's non-descent invariant via `checkDropAux_sound` and `prefix_eq_collatz`.
* The remaining `7451` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 16 mod-1024 classes (`[4, 4, 4, 4]`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

open CollatzConjecture

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_eq_collatzStep (x : ℕ) : ∃ d ≤ 2, collatzStep^[d] x = T x := by
  unfold T
  by_cases h : x % 2 = 0
  · refine ⟨1, by omega, ?_⟩
    simp [collatzStep, Nat.even_iff.mpr h, h]
  · refine ⟨2, by omega, ?_⟩
    have hodd : ¬ Even x := by rw [Nat.even_iff]; exact h
    have heven : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
    simp [Function.iterate_succ_apply', collatzStep, hodd, heven, h]

private lemma accelerated_iterate (n : ℕ) : ∀ j : ℕ, ∃ m ≤ 2 * j, collatzStep^[m] n = T^[j] n
  | 0 => ⟨0, by omega, rfl⟩
  | j + 1 => by
    obtain ⟨m, hm, hmk⟩ := accelerated_iterate n j
    obtain ⟨d, hd, hdk⟩ := T_eq_collatzStep (T^[j] n)
    refine ⟨d + m, by omega, ?_⟩
    rw [Function.iterate_add_apply, hmk, hdk, Function.iterate_succ_apply']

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

private lemma forward_descent_20 {n : ℕ}
    (hc : checkDropAux (n % 2 ^ 20) 21 0 1 (n % 2 ^ 20) = true) :
    ∃ m ≤ 40, collatzStep^[m] n < n := by
  let b := n % 2 ^ 20
  let q := n / 2 ^ 20
  have hn : 2 ^ 20 * q + b = n := Nat.div_add_mod n (2 ^ 20)
  obtain ⟨j', hj', hdrop, hbound⟩ := checkDropAux_sound 20 b 21 0 1 b rfl rfl (by simp) hc
  let x := 2 ^ (20 - j') * q
  have hx : 2 ^ j' * x + b = n := by
    dsimp [x]
    rw [← Nat.mul_assoc, ← pow_add, show j' + (20 - j') = 20 by omega]
    exact hn
  have hle := hbound x
  rw [hx] at hle
  have hlt : T^[j'] n < n := by
    calc T^[j'] n ≤ 2 ^ j' * x + T^[j'] b := hle
      _ < 2 ^ j' * x + b := Nat.add_lt_add_left hdrop _
      _ = n := hx
  obtain ⟨m, hm, hmk⟩ := accelerated_iterate n j'
  exact ⟨m, by omega, hmk ▸ hlt⟩

private theorem chk_0 :
    ∀ s ∈ ([91, 127, 319, 359] : List ℕ), ∀ q ∈ List.range 1024,
      (0x6fac892dafaccea82d848905afacccaa6fac892caea84eaa6fececa90facceaa6fac88290b2ccea82dc4eca90d84ccaa6fecedacaea84eaa6fececa80ea84eaa6fac892caea80a282dc4edadafacccaa6fecedacaea84caa6fececa90facccaa4fac892dafaccea82dc4edadafaccca82dc4edacaea84ea82cc064a90facceaa5f5999505b89db595d509d505980c9521f599d54df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b64a90facceaa6fac892dafaccea82d848905afacccaa6fac892caea84eaa6fececa90facceaa6fac88290b2ccea82dc4eca90d84ccaa6fecedacaea84eaa6fececa80ea84eaa6fac892caea80a282dc4edadafacccaa6fecedacaea84caa6fececa90facccaa4fac892dafaccea82dc4edadafaccca82dc4edacaea84ea82cc025487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d644148596675416e2765486c2665537f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d6665527d64496d7d6675416e276d6d7d6665416e276d65754275416603 : ℕ).testBit (([91, 127, 319, 359] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkDropAux (s + 1024 * q) 21 0 1 (s + 1024 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([383, 447, 495, 511] : List ℕ), ∀ q ∈ List.range 1024,
      (0xffd7cd161fd5efddfff7ffddc7dfefddffd7cd1dc51fefdddfe7ffddc7cfefd4fff7ffdfdfd5efddfff7ffddc7d5e7ddffd7cd1fdfd5cd1ddfe7ffdfdfdfefd4fff7ffdfdfd5efd4fff7ffddc7dfefd4e6d7cd1fdfdfefdddfe7ffdfdfdfefd4dfe6ffdfdfd5efdddfe5ffddc7dfefddffd7cd1fdfdfefdddfc7cd0bdfdfefd454df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599de68fefeff7eeeff3ffefefeff7ea6ff37fefefeaf7eeeff2ffeee3eff7eeffebe68fefeff7eeefe3e685efeff7ea7febe68b0feaf7eefffbffeee3eff7eeffebe68ee28ff7eeeff3ffeee3e7f7ea7ffbffefefeaf7eefffbffeee3eaf3eeffebe68fefeae68eeff3ffefefeff7ea7ffbffefefeaf7ea7ffbffeee3eff7ea736b82008282c222000282008282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c2224022 : ℕ).testBit (([383, 447, 495, 511] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkDropAux (s + 1024 * q) 21 0 1 (s + 1024 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([615, 667, 743, 795] : List ℕ), ∀ q ∈ List.range 1024,
      (0xeee3e7f7ea7ffbffefefeaf7eefffbffeee3eaf3eeffebe68fefeae68eeff3ffefefeff7ea7ffbffefefeaf7ea7ffbffeee3eff7ea736be68fefeff7eeeff3ffefefeff7ea6ff37fefefeaf7eeeff2ffeee3eff7eeffebe68fefeff7eeefe3e685efeff7ea7febe68b0feaf7eefffbffeee3eff7eeffebe68ee28ff7eeeff3ff7f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d6665527d64496d7d6675416e276d6d7d6665416e276d6575427541660325487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d644148596675416e2765486c266553509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599d54df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d000282008282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c222402282008282c222 : ℕ).testBit (([615, 667, 743, 795] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkDropAux (s + 1024 * q) 21 0 1 (s + 1024 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([831, 927, 935, 1007] : List ℕ), ∀ q ∈ List.range 1024,
      (0xc4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c4450505844480c5c4450404804480c524062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c222402282008282c222000282008282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e22282024020888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b0889008a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b000085c4450505844480c5c4450404804480c5c4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400 : ℕ).testBit (([831, 927, 935, 1007] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkDropAux (s + 1024 * q) 21 0 1 (s + 1024 * q) = true := by
  decide +kernel

private theorem split_16 :
    ([91, 127, 319, 359, 383, 447, 495, 511, 615, 667, 743, 795, 831, 927, 935, 1007] : List ℕ) =
      ([91, 127, 319, 359] ++ [383, 447, 495, 511]) ++
      ([615, 667, 743, 795] ++ [831, 927, 935, 1007]) := by
  rfl

/-- Surviving lifts mod `2^20 = 1048576`, group 1 of 4 (`4` mod-1024 classes). -/
def H1 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([91, 127, 319, 359] : List ℕ) →
    (0x6fac892dafaccea82d848905afacccaa6fac892caea84eaa6fececa90facceaa6fac88290b2ccea82dc4eca90d84ccaa6fecedacaea84eaa6fececa80ea84eaa6fac892caea80a282dc4edadafacccaa6fecedacaea84caa6fececa90facccaa4fac892dafaccea82dc4edadafaccca82dc4edacaea84ea82cc064a90facceaa5f5999505b89db595d509d505980c9521f599d54df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b64a90facceaa6fac892dafaccea82d848905afacccaa6fac892caea84eaa6fececa90facceaa6fac88290b2ccea82dc4eca90d84ccaa6fecedacaea84eaa6fececa80ea84eaa6fac892caea80a282dc4edadafacccaa6fecedacaea84caa6fececa90facccaa4fac892dafaccea82dc4edadafaccca82dc4edacaea84ea82cc025487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d644148596675416e2765486c2665537f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d6665527d64496d7d6675416e276d6d7d6665416e276d65754275416603 : ℕ).testBit (([91, 127, 319, 359] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

/-- Surviving lifts mod `2^20 = 1048576`, group 2 of 4 (`4` mod-1024 classes). -/
def H2 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([383, 447, 495, 511] : List ℕ) →
    (0xffd7cd161fd5efddfff7ffddc7dfefddffd7cd1dc51fefdddfe7ffddc7cfefd4fff7ffdfdfd5efddfff7ffddc7d5e7ddffd7cd1fdfd5cd1ddfe7ffdfdfdfefd4fff7ffdfdfd5efd4fff7ffddc7dfefd4e6d7cd1fdfdfefdddfe7ffdfdfdfefd4dfe6ffdfdfd5efdddfe5ffddc7dfefddffd7cd1fdfdfefdddfc7cd0bdfdfefd454df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599de68fefeff7eeeff3ffefefeff7ea6ff37fefefeaf7eeeff2ffeee3eff7eeffebe68fefeff7eeefe3e685efeff7ea7febe68b0feaf7eefffbffeee3eff7eeffebe68ee28ff7eeeff3ffeee3e7f7ea7ffbffefefeaf7eefffbffeee3eaf3eeffebe68fefeae68eeff3ffefefeff7ea7ffbffefefeaf7ea7ffbffeee3eff7ea736b82008282c222000282008282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c2224022 : ℕ).testBit (([383, 447, 495, 511] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

/-- Surviving lifts mod `2^20 = 1048576`, group 3 of 4 (`4` mod-1024 classes). -/
def H3 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([615, 667, 743, 795] : List ℕ) →
    (0xeee3e7f7ea7ffbffefefeaf7eefffbffeee3eaf3eeffebe68fefeae68eeff3ffefefeff7ea7ffbffefefeaf7ea7ffbffeee3eff7ea736be68fefeff7eeeff3ffefefeff7ea6ff37fefefeaf7eeeff2ffeee3eff7eeffebe68fefeff7eeefe3e685efeff7ea7febe68b0feaf7eefffbffeee3eff7eeffebe68ee28ff7eeeff3ff7f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d6665527d64496d7d6675416e276d6d7d6665416e276d6575427541660325487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d644148596675416e2765486c266553509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599d54df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d000282008282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c222402282008282c222 : ℕ).testBit (([615, 667, 743, 795] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

/-- Surviving lifts mod `2^20 = 1048576`, group 4 of 4 (`4` mod-1024 classes). -/
def H4 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 1024 ∈ ([831, 927, 935, 1007] : List ℕ) →
    (0xc4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c4450505844480c5c4450404804480c524062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c222402282008282c222000282008282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e22282024020888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b0889008a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b000085c4450505844480c5c4450404804480c5c4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400 : ℕ).testBit (([831, 927, 935, 1007] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n k b o e c hn h1024 _ _ _ _ hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  have hpre := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.prefix_eq_collatz n k b o e c ho0 he0 hc0 hcount hInt hParity
  have hmod : n % 1024 + 1024 * (n / 1024 % 1024) = n % 2 ^ 20 := by omega
  have hq : n / 1024 % 1024 ∈ List.range 1024 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_16] at h1024
  simp only [List.mem_append] at h1024
  rcases h1024 with (hs | hs) | (hs | hs)
  · rcases chk_0 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h1 n k b o e c hn hs hm hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
    · rw [hmod] at hc
      obtain ⟨m, hm, hlt⟩ := forward_descent_20 hc
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
  · rcases chk_1 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h2 n k b o e c hn hs hm hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
    · rw [hmod] at hc
      obtain ⟨m, hm, hlt⟩ := forward_descent_20 hc
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
  · rcases chk_2 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h3 n k b o e c hn hs hm hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
    · rw [hmod] at hc
      obtain ⟨m, hm, hlt⟩ := forward_descent_20 hc
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega
  · rcases chk_3 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h4 n k b o e c hn hs hm hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
    · rw [hmod] at hc
      obtain ⟨m, hm, hlt⟩ := forward_descent_20 hc
      have hge := (hInt m (by omega)).2
      rw [(hpre m (by omega)).1] at hge
      omega

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
