import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Mod-`2 ^ 20` Terras sieve for `CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`

Lifting the 16 classes modulo `1024` (`8800` surviving classes modulo `65536`, `16384` classes
modulo `2 ^ 20 = 1,048,576`):
* Every excluded class and `1650` of the `8800` surviving mod-`65536` classes
  (`18.75%` new elimination; `56.36%` overall mod `2 ^ 20`) are certified inside Lean
  via `checkTerrasAux_sound` contradicting the Terras cylinder hypothesis `hcyl` at `k = 20`.
* The remaining `7150` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 16 mod-1024 classes (`[4, 4, 4, 4]`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture

private lemma collatzStep_even {x : ℕ} (h : x % 2 = 0) : collatzStep x = x / 2 := by
  simp [CollatzConjecture.collatzStep, Nat.even_iff.mpr h]

private lemma collatzStep_odd {x : ℕ} (h : x % 2 ≠ 0) : collatzStep x = 3 * x + 1 := by
  simp [CollatzConjecture.collatzStep, Nat.even_iff, h]

private def checkTerrasAux (K : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, cur, e, o =>
    if e ≤ K && 3 ^ o < 2 ^ e then true
    else if K < e then false
    else
      if cur % 2 == 0 then checkTerrasAux K fuel (cur / 2) (e + 1) o
      else checkTerrasAux K fuel (3 * cur + 1) e (o + 1)

private lemma checkTerrasAux_sound (K r : ℕ) : ∀ fuel t e o : ℕ,
    e = ((Finset.range t).filter (fun i => collatzStep^[i] r % 2 = 0)).card →
    o = ((Finset.range t).filter (fun i => collatzStep^[i] r % 2 = 1)).card →
    checkTerrasAux K fuel (collatzStep^[t] r) e o = true →
    ∃ t' : ℕ,
      ((Finset.range t').filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K ∧
      3 ^ ((Finset.range t').filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range t').filter (fun i => collatzStep^[i] r % 2 = 0)).card
  | 0, _, _, _, _, _, h => by simp [checkTerrasAux] at h
  | fuel + 1, t, e, o, he, ho, h => by
    unfold checkTerrasAux at h
    by_cases hc : (e ≤ K && 3 ^ o < 2 ^ e) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨t, he ▸ hc.1, he ▸ ho ▸ hc.2⟩
    · rw [if_neg hc] at h
      by_cases hk : K < e
      · rw [if_pos hk] at h
        exact Bool.noConfusion h
      · rw [if_neg hk] at h
        have h0 : ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
            e + (if collatzStep^[t] r % 2 = 0 then 1 else 0) := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with hp
          · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter, Finset.mem_range]), he]
          · rw [he, Nat.add_zero]
        have h1 : ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
            o + (if collatzStep^[t] r % 2 = 1 then 1 else 0) := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with hp
          · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter, Finset.mem_range]), ho]
          · rw [ho, Nat.add_zero]
        by_cases hp : collatzStep^[t] r % 2 = 0
        · have hbeq : (collatzStep^[t] r % 2 == 0) = true := beq_iff_eq.mpr hp
          rw [if_pos hbeq] at h
          have hstep : collatzStep^[t] r / 2 = collatzStep^[t + 1] r := by
            rw [Function.iterate_succ_apply', collatzStep_even hp]
          rw [hstep] at h
          refine checkTerrasAux_sound K r fuel (t + 1) (e + 1) o ?_ ?_ h
          · rw [h0, if_pos hp]
          · rw [h1, if_neg (by omega), Nat.add_zero]
        · have hbeq : (collatzStep^[t] r % 2 == 0) = false := beq_false_of_ne hp
          rw [if_neg (by simp [hbeq])] at h
          have hp1 : collatzStep^[t] r % 2 = 1 := by omega
          have hstep : 3 * collatzStep^[t] r + 1 = collatzStep^[t + 1] r := by
            rw [Function.iterate_succ_apply', collatzStep_odd hp]
          rw [hstep] at h
          refine checkTerrasAux_sound K r fuel (t + 1) e (o + 1) ?_ ?_ h
          · rw [h0, if_neg hp, Nat.add_zero]
          · rw [h1, if_pos hp1]

private lemma terras_contra {n : ℕ}
    (hc : checkTerrasAux 20 40 (n % 2 ^ 20) 0 0 = true)
    (hcyl : ∀ k t : ℕ,
      ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
      3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) :
    False := by
  obtain ⟨t', he, hlt⟩ := checkTerrasAux_sound 20 (n % 2 ^ 20) 40 0 0 0 rfl rfl hc
  exact absurd (hcyl 20 t' he) (not_le.mpr hlt)

private theorem chk_0 :
    ∀ s ∈ ([63, 91, 111, 167] : List ℕ), ∀ q ∈ List.range 1024,
      (0x9d505980c9521f599d54df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d525b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599d54df59125487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d644148596675416e2765486c2665537f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d6665527d64496d7d6675416e276d6d7d6665416e276d65754275416603844480c5c4450404804480c5c4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c4450505 : ℕ).testBit (([63, 91, 111, 167] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkTerrasAux 20 40 (s + 1024 * q) 0 0 = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([231, 327, 415, 447] : List ℕ), ∀ q ∈ List.range 1024,
      (0xe68fefeff7eeeff3ffefefeff7ea6ff37fefefeaf7eeeff2ffeee3eff7eeffebe68fefeff7eeefe3e685efeff7ea7febe68b0feaf7eefffbffeee3eff7eeffebe68ee28ff7eeeff3ffeee3e7f7ea7ffbffefefeaf7eefffbffeee3eaf3eeffebe68fefeae68eeff3ffefefeff7ea7ffbffefefeaf7ea7ffbffeee3eff7ea736b16beb332a9beb224b2baa13aa9bfb3b2a43eb33aa9beb220a42cb33aa0b713b2a4361332a9bfb3b6b2baa13aa9bfb3b2a03aa13aa9beb224b2baa028a0b713b6b6beb332a9bfb3b6b2baa132a9bfb3b2a43eb332a93eb224b6beb33aa0b713b6b6beb332a0b713b6b2baa13aa0b30192a43eb33aa9beb224b6beb33aa0b612246665527d64496d7d6675416e276d6d7d6665416e276d6575427541660325487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d644148596675416e2765486c2665537f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d08282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c222402282008282c2220002820 : ℕ).testBit (([231, 327, 415, 447] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkTerrasAux 20 40 (s + 1024 * q) 0 0 = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([511, 539, 679, 763] : List ℕ), ∀ q ∈ List.range 1024,
      (0x4804480450401040400000085c4450505844480c5c4450404804480c5c4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c444000c5c4450404804480c5c4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c445050584448a0b0889008a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020ffd7cd161fd5efddfff7ffddc7dfefddffd7cd1dc51fefdddfe7ffddc7cfefd4fff7ffdfdfd5efddfff7ffddc7d5e7ddffd7cd1fdfd5cd1ddfe7ffdfdfdfefd4fff7ffdfdfd5efd4fff7ffddc7dfefd4e6d7cd1fdfdfefdddfe7ffdfdfdfefd4dfe6ffdfdfd5efdddfe5ffddc7dfefddffd7cd1fdfdfefdddfc7cd0bdfdfefd4 : ℕ).testBit (([511, 539, 679, 763] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkTerrasAux 20 40 (s + 1024 * q) 0 0 = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([795, 859, 895, 1007] : List ℕ), ∀ q ∈ List.range 1024,
      (0xc4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c4450505844480c5c4450404804480c55416e2765486c2665537f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d6665527d64496d7d6675416e276d6d7d6665416e276d6575427541660325487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d64414859667020b0889008a08020a0b0888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b0889008a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888eee3e7f7ea7ffbffefefeaf7eefffbffeee3eaf3eeffebe68fefeae68eeff3ffefefeff7ea7ffbffefefeaf7ea7ffbffeee3eff7ea736be68fefeff7eeeff3ffefefeff7ea6ff37fefefeaf7eeeff2ffeee3eff7eeffebe68fefeff7eeefe3e685efeff7ea7febe68b0feaf7eefffbffeee3eff7eeffebe68ee28ff7eeeff3ff : ℕ).testBit (([795, 859, 895, 1007] : List ℕ).findIdx (· == s) * 1024 + q) = true ∨
        checkTerrasAux 20 40 (s + 1024 * q) 0 0 = true := by
  decide +kernel

private theorem split_16 :
    ([63, 91, 111, 167, 231, 327, 415, 447, 511, 539, 679, 763, 795, 859, 895, 1007] : List ℕ) =
      ([63, 91, 111, 167] ++ [231, 327, 415, 447]) ++
      ([511, 539, 679, 763] ++ [795, 859, 895, 1007]) := by
  rfl

/-- Surviving lifts mod `2^20 = 1048576`, group 1 of 4 (`4` mod-1024 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 ≤ n →
    n % 1024 ∈ ([63, 91, 111, 167] : List ℕ) →
    (0x9d505980c9521f599d54df59125b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d525b5f599d505b09120b5f599954df5912595d509d54dfd9d9521f599d54df59105216599d505b89d9521b099954dfd9db595d509d54dfd9d9501d509d54df5912595d5014505b89db5b5f599954dfd9db595d509954dfd9d9521f5999549f59125b5f599d505b89db5b5f5999505b89db595d509d505980c9521f599d54df59125487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d644148596675416e2765486c2665537f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d6665527d64496d7d6675416e276d6d7d6665416e276d65754275416603844480c5c4450404804480c5c4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c4450505 : ℕ).testBit (([63, 91, 111, 167] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    (∀ t : ℕ, n ≤ collatzStep^[t] n) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ k t : ℕ,
      ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
      3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
    (∀ t : ℕ, 0 < t →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
    False

/-- Surviving lifts mod `2^20 = 1048576`, group 2 of 4 (`4` mod-1024 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n →
    n % 1024 ∈ ([231, 327, 415, 447] : List ℕ) →
    (0xe68fefeff7eeeff3ffefefeff7ea6ff37fefefeaf7eeeff2ffeee3eff7eeffebe68fefeff7eeefe3e685efeff7ea7febe68b0feaf7eefffbffeee3eff7eeffebe68ee28ff7eeeff3ffeee3e7f7ea7ffbffefefeaf7eefffbffeee3eaf3eeffebe68fefeae68eeff3ffefefeff7ea7ffbffefefeaf7ea7ffbffeee3eff7ea736b16beb332a9beb224b2baa13aa9bfb3b2a43eb33aa9beb220a42cb33aa0b713b2a4361332a9bfb3b6b2baa13aa9bfb3b2a03aa13aa9beb224b2baa028a0b713b6b6beb332a9bfb3b6b2baa132a9bfb3b2a43eb332a93eb224b6beb33aa0b713b6b6beb332a0b713b6b2baa13aa0b30192a43eb33aa9beb224b6beb33aa0b612246665527d64496d7d6675416e276d6d7d6665416e276d6575427541660325487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d644148596675416e2765486c2665537f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d08282c22240228200820240224062e2220082c222402282000080c2220042e2220082c2224062e222820240224062e2220002402240228200820200000042e2228282c2224062e222820240224062e2220082c222402282008282c2220042e2228282c2220042e22282024022004260220082c222402282008282c2220002820 : ℕ).testBit (([231, 327, 415, 447] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    (∀ t : ℕ, n ≤ collatzStep^[t] n) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ k t : ℕ,
      ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
      3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
    (∀ t : ℕ, 0 < t →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
    False

/-- Surviving lifts mod `2^20 = 1048576`, group 3 of 4 (`4` mod-1024 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 ≤ n →
    n % 1024 ∈ ([511, 539, 679, 763] : List ℕ) →
    (0x4804480450401040400000085c4450505844480c5c4450404804480c5c4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c444000c5c4450404804480c5c4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c445050584448a0b0889008a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888020b0889008a08020a0b0888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020ffd7cd161fd5efddfff7ffddc7dfefddffd7cd1dc51fefdddfe7ffddc7cfefd4fff7ffdfdfd5efddfff7ffddc7d5e7ddffd7cd1fdfd5cd1ddfe7ffdfdfdfefd4fff7ffdfdfd5efd4fff7ffddc7dfefd4e6d7cd1fdfdfefdddfe7ffdfdfdfefd4dfe6ffdfdfd5efdddfe5ffddc7dfefddffd7cd1fdfdfefdddfc7cd0bdfdfefd4 : ℕ).testBit (([511, 539, 679, 763] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    (∀ t : ℕ, n ≤ collatzStep^[t] n) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ k t : ℕ,
      ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
      3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
    (∀ t : ℕ, 0 < t →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
    False

/-- Surviving lifts mod `2^20 = 1048576`, group 4 of 4 (`4` mod-1024 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 10000 ≤ n →
    n % 1024 ∈ ([795, 859, 895, 1007] : List ℕ) →
    (0xc4440105844480450401050584440085c445050584440085c445040480440084c0440105844480450401050584440005040105058444804504010404804480c5c4440105844480450400010184440085c4440105844480c5c4450404804480c5c4440004804480450401040400000085c4450505844480c5c4450404804480c55416e2765486c2665537f676d65754275537f676540754275537d644965754051416e276d6d7d6665537f676d65754265537f6765487d6665527d64496d7d6675416e276d6d7d6665416e276d6575427541660325487d6675537d64496d7d6675416c24482d7d6665537d644965754275537f6765487d6675537d64414859667020b0889008a08020a0b0888010b888a0a0b0888010b888a0809008801098088020b0889008a08020a0b0888000a08020a0b0889008a080208090089018b8888020b0889008a080002030888010b8888020b0889018b888a08090089018b888800090089008a080208080000010b888a0a0b0889018b888a08090089018b8888eee3e7f7ea7ffbffefefeaf7eefffbffeee3eaf3eeffebe68fefeae68eeff3ffefefeff7ea7ffbffefefeaf7ea7ffbffeee3eff7ea736be68fefeff7eeeff3ffefefeff7ea6ff37fefefeaf7eeeff2ffeee3eff7eeffebe68fefeff7eeefe3e685efeff7ea7febe68b0feaf7eefffbffeee3eff7eeffebe68ee28ff7eeeff3ff : ℕ).testBit (([795, 859, 895, 1007] : List ℕ).findIdx (· == n % 1024) * 1024 + n / 1024 % 1024) = true →
    (∀ t : ℕ, n ≤ collatzStep^[t] n) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ k t : ℕ,
      ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
      3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
    (∀ t : ℕ, 0 < t →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn hr _ _ _ hmin hunb hcyl hlin
  have hmod : n % 1024 + 1024 * (n / 1024 % 1024) = n % 2 ^ 20 := by omega
  have hq : n / 1024 % 1024 ∈ List.range 1024 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_16] at hr
  simp only [List.mem_append] at hr
  rcases hr with (hs | hs) | (hs | hs)
  · rcases chk_0 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h1 n hn hs hm hmin hunb hcyl hlin
    · rw [hmod] at hc
      exact terras_contra hc hcyl
  · rcases chk_1 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h2 n hn hs hm hmin hunb hcyl hlin
    · rw [hmod] at hc
      exact terras_contra hc hcyl
  · rcases chk_2 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h3 n hn hs hm hmin hunb hcyl hlin
    · rw [hmod] at hc
      exact terras_contra hc hcyl
  · rcases chk_3 (n % 1024) hs (n / 1024 % 1024) hq with hm | hc
    · exact h4 n hn hs hm hmin hunb hcyl hlin
    · rw [hmod] at hc
      exact terras_contra hc hcyl

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
