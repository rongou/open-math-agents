import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1

/-!
# Mod-`2 ^ 20` accelerated Collatz sieve for `CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H3`

Lifting the 16 classes modulo `1024` (`7840` surviving classes modulo `65536`, `16384` classes
modulo `2 ^ 20 = 1,048,576`):
* Every excluded class and `1567` of the `7840` surviving mod-`65536` classes
  (`19.99%` new elimination; `61.71%` overall mod `2 ^ 20`) have a uniform affine
  accelerated Collatz chain of at most `20` steps whose multiplier satisfies `a ≤ 2 ^ j` and whose
  constant term drops strictly below `b = n % 2 ^ 20`, certified via `checkDropAux_sound`.
* The remaining `6273` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 16 mod-1024 classes (`[4, 4, 4, 4]`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1

open CollatzConjecture

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_eq_collatzStep (x : ℕ) : ∃ d : ℕ, collatzStep^[d] x = T x := by
  unfold T
  by_cases h : x % 2 = 0
  · refine ⟨1, ?_⟩
    simp [collatzStep, Nat.even_iff.mpr h, h]
  · refine ⟨2, ?_⟩
    have hodd : ¬ Even x := by rw [Nat.even_iff]; exact h
    have heven : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
    simp [Function.iterate_succ_apply', collatzStep, hodd, heven, h]

private lemma accelerated_iterate (n : ℕ) : ∀ j : ℕ, ∃ m : ℕ, collatzStep^[m] n = T^[j] n
  | 0 => ⟨0, rfl⟩
  | j + 1 => by
    obtain ⟨m, hmk⟩ := accelerated_iterate n j
    obtain ⟨d, hdk⟩ := T_eq_collatzStep (T^[j] n)
    refine ⟨d + m, ?_⟩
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
    ∃ i : ℕ, collatzStep^[i] n < n := by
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
  obtain ⟨m, hmk⟩ := accelerated_iterate n j'
  exact ⟨m, hmk ▸ hlt⟩

private theorem chk_0 :
    ∀ s ∈ ([31, 47, 127, 155] : List ℕ), ∀ q ∈ List.range 1024,
      (0x8a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b088964a90facceaa6fac892dafaccea82d848905afacccaa6fac892caea84eaa6fececa90facceaa6fac88290b2ccea82dc4eca90d84ccaa6fecedacaea84eaa6fececa80ea84eaa6fac892caea80a282dc4edadafacccaa6fecedacaea84caa6fececa90facccaa4fac892dafaccea82dc4edadafaccca82dc4edacaea84ea82cc000004061110021711100416111203171114101201120317111000120112011410041010000002171114141611120317111410120112031711100416111201141004141611100217111414161110021711141012011002130110041611120114100414161110001410041416111201141004101201120317111004161112011412a9beb224b2baa13aa9bfb3b2a43eb33aa9beb220a42cb33aa0b713b2a4361332a9bfb3b6b2baa13aa9bfb3b2a03aa13aa9beb224b2baa028a0b713b6b6beb332a9bfb3b6b2baa132a9bfb3b2a43eb332a93eb224b6beb33aa0b713b6b6beb332a0b713b6b2baa13aa0b30192a43eb33aa9beb224b6beb33aa0b6122416beb33 : ℕ).testBit (([31, 47, 127, 155] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkDropAux (s + 1024 * q) 21 0 1 (s + 1024 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([159, 251, 303, 463] : List ℕ), ∀ q ∈ List.range 1024,
      (0x28200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c222402282008282c222000282008282c222402b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b0889008a080208090089018b8888020b0889008a080002030888010125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599d54df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59fdfefdddfc7cd0bdfdfefd4ffd7cd161fd5efddfff7ffddc7dfefddffd7cd1dc51fefdddfe7ffddc7cfefd4fff7ffdfdfd5efddfff7ffddc7d5e7ddffd7cd1fdfd5cd1ddfe7ffdfdfdfefd4fff7ffdfdfd5efd4fff7ffddc7dfefd4e6d7cd1fdfdfefdddfe7ffdfdfdfefd4dfe6ffdfdfd5efdddfe5ffddc7dfefddffd7cd1fd : ℕ).testBit (([159, 251, 303, 463] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkDropAux (s + 1024 * q) 21 0 1 (s + 1024 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([495, 543, 603, 639] : List ℕ), ∀ q ∈ List.range 1024,
      (0xffaf9a3b8a3fdfbbbfcfffbb8f9fdfa9ffefffbfbfabdfbbffefffbb8fabcfbbffaf9a3fbfab9a3bbfcfffbfbfbfdfa9ffefffbfbfabdfa9ffefffbb8fbfdfa9cdaf9a3fbfbfdfbbbfcfffbfbfbfdfa9bfcdffbfbfabdfbbbfcbffbb8fbfdfbbffaf9a3fbfbfdfbbbf8f9a17bfbfdfa9ffaf9a2c3fabdfbbffefffbb8fbfdfbb1201120317111004161112011410041416111002171114141611100217111410120110021301100416111201141004141611100014100414161112011410041012011203171110041611120114100004061110021711100416111203171114101201120317111000120112011410041010000002171114141611120317111410b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b0889008a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b088801054df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599d : ℕ).testBit (([495, 543, 603, 639] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkDropAux (s + 1024 * q) 21 0 1 (s + 1024 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([719, 799, 879, 991] : List ℕ), ∀ q ∈ List.range 1024,
      (0x1120317111410120112031711100012011201141004101000000217111414161112031711141012011203171110041611120114100414161110021711141416111002171114101201100213011004161112011410041416111000141004141611120114100410120112031711100416111201141000040611100217111004161282c2220042e2228282c2220042e22282024022004260220082c222402282008282c222000282008282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c4450505844480c5c4450404804480c5c4440105844480450401050584440085c445050584440a6fecedacaea84eaa6fececa80ea84eaa6fac892caea80a282dc4edadafacccaa6fecedacaea84caa6fececa90facccaa4fac892dafaccea82dc4edadafaccca82dc4edacaea84ea82cc064a90facceaa6fac892dafaccea82d848905afacccaa6fac892caea84eaa6fececa90facceaa6fac88290b2ccea82dc4eca90d84cca : ℕ).testBit (([719, 799, 879, 991] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkDropAux (s + 1024 * q) 21 0 1 (s + 1024 * q) = true := by
  decide +kernel

private theorem split_16 :
    ([31, 47, 127, 155, 159, 251, 303, 463, 495, 543, 603, 639, 719, 799, 879, 991] : List ℕ) =
      ([31, 47, 127, 155] ++ [159, 251, 303, 463]) ++
      ([495, 543, 603, 639] ++ [719, 799, 879, 991]) := by
  rfl

/-- Surviving lifts mod `2^20 = 1048576`, group 1 of 4 (`4` mod-1024 classes). -/
def H1 : Prop :=
  ∀ n k : ℕ,
    600000 ≤ n →
    n % 1024 ∈ ([31, 47, 127, 155] : List ℕ) →
    (0x8a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b088964a90facceaa6fac892dafaccea82d848905afacccaa6fac892caea84eaa6fececa90facceaa6fac88290b2ccea82dc4eca90d84ccaa6fecedacaea84eaa6fececa80ea84eaa6fac892caea80a282dc4edadafacccaa6fecedacaea84caa6fececa90facccaa4fac892dafaccea82dc4edadafaccca82dc4edacaea84ea82cc000004061110021711100416111203171114101201120317111000120112011410041010000002171114141611120317111410120112031711100416111201141004141611100217111414161110021711141012011002130110041611120114100414161110001410041416111201141004101201120317111004161112011412a9beb224b2baa13aa9bfb3b2a43eb33aa9beb220a42cb33aa0b713b2a4361332a9bfb3b6b2baa13aa9bfb3b2a03aa13aa9beb224b2baa028a0b713b6b6beb332a9bfb3b6b2baa132a9bfb3b2a43eb332a93eb224b6beb33aa0b713b6b6beb332a0b713b6b2baa13aa0b30192a43eb33aa9beb224b6beb33aa0b6122416beb33 : ℕ).testBit (([31, 47, 127, 155] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    5948 ≤ k →
    collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o →
    3647 ≤ e →
    1054 * o < 665 * e →
    1636 * e < 2593 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Surviving lifts mod `2^20 = 1048576`, group 2 of 4 (`4` mod-1024 classes). -/
def H2 : Prop :=
  ∀ n k : ℕ,
    600000 ≤ n →
    n % 1024 ∈ ([159, 251, 303, 463] : List ℕ) →
    (0x28200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c222402282008282c222000282008282c222402b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b0889008a080208090089018b8888020b0889008a080002030888010125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599d54df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59fdfefdddfc7cd0bdfdfefd4ffd7cd161fd5efddfff7ffddc7dfefddffd7cd1dc51fefdddfe7ffddc7cfefd4fff7ffdfdfd5efddfff7ffddc7d5e7ddffd7cd1fdfd5cd1ddfe7ffdfdfdfefd4fff7ffdfdfd5efd4fff7ffddc7dfefd4e6d7cd1fdfdfefdddfe7ffdfdfdfefd4dfe6ffdfdfd5efdddfe5ffddc7dfefddffd7cd1fd : ℕ).testBit (([159, 251, 303, 463] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    5948 ≤ k →
    collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o →
    3647 ≤ e →
    1054 * o < 665 * e →
    1636 * e < 2593 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Surviving lifts mod `2^20 = 1048576`, group 3 of 4 (`4` mod-1024 classes). -/
def H3 : Prop :=
  ∀ n k : ℕ,
    600000 ≤ n →
    n % 1024 ∈ ([495, 543, 603, 639] : List ℕ) →
    (0xffaf9a3b8a3fdfbbbfcfffbb8f9fdfa9ffefffbfbfabdfbbffefffbb8fabcfbbffaf9a3fbfab9a3bbfcfffbfbfbfdfa9ffefffbfbfabdfa9ffefffbb8fbfdfa9cdaf9a3fbfbfdfbbbfcfffbfbfbfdfa9bfcdffbfbfabdfbbbfcbffbb8fbfdfbbffaf9a3fbfbfdfbbbf8f9a17bfbfdfa9ffaf9a2c3fabdfbbffefffbb8fbfdfbb1201120317111004161112011410041416111002171114141611100217111410120110021301100416111201141004141611100014100414161112011410041012011203171110041611120114100004061110021711100416111203171114101201120317111000120112011410041010000002171114141611120317111410b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b0889008a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b088801054df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599d : ℕ).testBit (([495, 543, 603, 639] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    5948 ≤ k →
    collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o →
    3647 ≤ e →
    1054 * o < 665 * e →
    1636 * e < 2593 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Surviving lifts mod `2^20 = 1048576`, group 4 of 4 (`4` mod-1024 classes). -/
def H4 : Prop :=
  ∀ n k : ℕ,
    600000 ≤ n →
    n % 1024 ∈ ([719, 799, 879, 991] : List ℕ) →
    (0x1120317111410120112031711100012011201141004101000000217111414161112031711141012011203171110041611120114100414161110021711141416111002171114101201100213011004161112011410041416111000141004141611120114100410120112031711100416111201141000040611100217111004161282c2220042e2228282c2220042e22282024022004260220082c222402282008282c222000282008282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c4450505844480c5c4450404804480c5c4440105844480450401050584440085c445050584440a6fecedacaea84eaa6fececa80ea84eaa6fac892caea80a282dc4edadafacccaa6fecedacaea84caa6fececa90facccaa4fac892dafaccea82dc4edadafaccca82dc4edacaea84ea82cc064a90facceaa6fac892dafaccea82d848905afacccaa6fac892caea84eaa6fececa90facceaa6fac88290b2ccea82dc4eca90d84cca : ℕ).testBit (([719, 799, 879, 991] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    5948 ≤ k →
    collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o →
    3647 ≤ e →
    1054 * o < 665 * e →
    1636 * e < 2593 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n k hn h1024 _ _ _ hk hper
  dsimp only
  intro ho he hlow hhigh h32 hbound
  have hmod : n % 1024 + 1024 * (n / 1024 % 1024) = n % 2 ^ 20 := by omega
  have hq : n / 1024 % 1024 ∈ List.range 1024 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_16] at h1024
  simp only [List.mem_append] at h1024
  rcases h1024 with (hs | hs) | (hs | hs)
  · rcases chk_0 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h1 n k hn hs hm hk hper ho he hlow hhigh h32 hbound
    · rw [hmod] at hc
      exact forward_descent_20 hc
  · rcases chk_1 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h2 n k hn hs hm hk hper ho he hlow hhigh h32 hbound
    · rw [hmod] at hc
      exact forward_descent_20 hc
  · rcases chk_2 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h3 n k hn hs hm hk hper ho he hlow hhigh h32 hbound
    · rw [hmod] at hc
      exact forward_descent_20 hc
  · rcases chk_3 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h4 n k hn hs hm hk hper ho he hlow hhigh h32 hbound
    · rw [hmod] at hc
      exact forward_descent_20 hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
