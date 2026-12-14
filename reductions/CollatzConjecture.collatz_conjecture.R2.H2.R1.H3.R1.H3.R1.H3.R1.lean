import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1

/-!
Mod-`2^21 = 2,097,152` Terras modular-invariance sieve for
`CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H3`.

Lifts the `93` surviving mod-`8192` classes (covering all `534` surviving mod-`65536`
classes of `H3`) to `23,808` classes modulo `2^21` (`17,088` inside `H3`), certifies via
`terras_invariance` and `lift_cert` that `5,400` of the `17,088` `H3` lifts (`31.60%`)
plus all `6,720` excluded mod-`32768`/`65536` lifts reach `3001^o < 2^e * 1000^o` with
`e ≤ 21`, and partitions the `11,688` surviving classes into `H1..H4` via `Nat.testBit`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1

private lemma terras_inv_step (r i e o : ℕ)
    (he : e = ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 0)).card)
    (ho : o = ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 1)).card) :
    (if collatzStep^[i] r % 2 = 0 then
      e + 1 = ((Finset.range (i + 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card ∧
      o = ((Finset.range (i + 1)).filter (fun j => collatzStep^[j] r % 2 = 1)).card
    else
      e = ((Finset.range (i + 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card ∧
      o + 1 = ((Finset.range (i + 1)).filter (fun j => collatzStep^[j] r % 2 = 1)).card) := by
  have hni : i ∉ Finset.range i := Finset.notMem_range_self
  split_ifs with hpar
  · constructor
    · rw [Finset.range_add_one, Finset.filter_insert, if_pos hpar, Finset.card_insert_of_notMem]
      · exact congrArg (· + 1) he
      · intro hmem; exact hni (Finset.mem_filter.mp hmem).1
    · rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
      exact ho
  · have hodd : collatzStep^[i] r % 2 = 1 := by omega
    constructor
    · rw [Finset.range_add_one, Finset.filter_insert, if_neg hpar]
      exact he
    · rw [Finset.range_add_one, Finset.filter_insert, if_pos hodd, Finset.card_insert_of_notMem]
      · exact congrArg (· + 1) ho
      · intro hmem; exact hni (Finset.mem_filter.mp hmem).1

private lemma terrasRec_sound (r rem : ℕ) :
    ∀ (v i e o : ℕ), v = collatzStep^[i] r →
    e = ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 0)).card →
    o = ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 1)).card →
    (@Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
      (fun _ rec v' e' o' =>
        if e' ≤ 21 ∧ 3001 ^ o' < 2 ^ e' * 1000 ^ o' then true
        else if v' % 2 = 0 then
          if 21 ≤ e' then false else rec (v' / 2) (e' + 1) o'
        else rec (3 * v' + 1) e' (o' + 1)) rem v e o) = true →
    ∃ m0 : ℕ,
      ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 0)).card ≤ 21 ∧
      3001 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 1)).card <
        2 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 0)).card *
        1000 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 1)).card := by
  induction rem with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ rem ih =>
    intro v i e o hv he ho hrec
    change (if e ≤ 21 ∧ 3001 ^ o < 2 ^ e * 1000 ^ o then true
      else if v % 2 = 0 then
        if 21 ≤ e then false
        else @Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
          (fun _ rec v' e' o' =>
            if e' ≤ 21 ∧ 3001 ^ o' < 2 ^ e' * 1000 ^ o' then true
            else if v' % 2 = 0 then
              if 21 ≤ e' then false else rec (v' / 2) (e' + 1) o'
            else rec (3 * v' + 1) e' (o' + 1)) rem (v / 2) (e + 1) o
      else @Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
        (fun _ rec v' e' o' =>
          if e' ≤ 21 ∧ 3001 ^ o' < 2 ^ e' * 1000 ^ o' then true
          else if v' % 2 = 0 then
            if 21 ≤ e' then false else rec (v' / 2) (e' + 1) o'
          else rec (3 * v' + 1) e' (o' + 1)) rem (3 * v + 1) e (o + 1)) = true at hrec
    by_cases hwin : e ≤ 21 ∧ 3001 ^ o < 2 ^ e * 1000 ^ o
    · refine ⟨i, ?_, ?_⟩
      · rw [← he]; exact hwin.1
      · rw [← he, ← ho]; exact hwin.2
    · simp only [hwin, ↓reduceIte] at hrec
      by_cases hpar : v % 2 = 0
      · simp only [hpar, ↓reduceIte] at hrec
        by_cases hge : 21 ≤ e
        · simp only [hge, ↓reduceIte] at hrec; cases hrec
        · simp only [hge, ↓reduceIte] at hrec
          have hstep := terras_inv_step r i e o he ho
          simp only [← hv, hpar, ↓reduceIte] at hstep
          have hv' : v / 2 = collatzStep^[i + 1] r := by
            rw [Function.iterate_succ_apply', ← hv]
            simp [collatzStep, Nat.even_iff.mpr hpar]
          exact ih (v / 2) (i + 1) (e + 1) o hv' hstep.1 hstep.2 hrec
      · simp only [hpar, ↓reduceIte] at hrec
        have hstep := terras_inv_step r i e o he ho
        simp only [← hv, hpar, ↓reduceIte] at hstep
        have hne : ¬ Even v := by rwa [Nat.even_iff]
        have hv' : 3 * v + 1 = collatzStep^[i + 1] r := by
          rw [Function.iterate_succ_apply', ← hv]
          simp [collatzStep, hne]
        exact ih (3 * v + 1) (i + 1) e (o + 1) hv' hstep.1 hstep.2 hrec

private lemma block_run (base : List ℕ) (mask n : ℕ) (hn : 50000 ≤ n) (hmem : n % 8192 ∈ base) (h3 : n % 3 ≠ 2)
    (hcov : base.all (fun r => (List.range 256).all (fun t =>
      mask.testBit (base.idxOf r * 256 + t) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
        (fun _ rec v' e' o' =>
          if e' ≤ 21 ∧ 3001 ^ o' < 2 ^ e' * 1000 ^ o' then true
          else if v' % 2 = 0 then
            if 21 ≤ e' then false else rec (v' / 2) (e' + 1) o'
          else rec (3 * v' + 1) e' (o' + 1)) 35 (r + 8192 * t) 0 0)) = true)
    (hh : ∀ m0 : ℕ, 50000 ≤ m0 → m0 % 8192 ∈ base →
      mask.testBit (base.idxOf (m0 % 8192) * 256 + m0 / 8192 % 256) = true → m0 % 3 ≠ 2 →
      ∃ m : ℕ,
        let e := ((Finset.range m).filter (fun i => collatzStep^[i] m0 % 2 = 0)).card
        let o := ((Finset.range m).filter (fun i => collatzStep^[i] m0 % 2 = 1)).card
        3001 ^ o < 2 ^ e * 1000 ^ o) :
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o := by
  have ht : n / 8192 % 256 ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by norm_num))
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcov (n % 8192) hmem) (n / 8192 % 256) ht
  rcases Bool.or_eq_true_iff.mp hc with hbit | hter
  · exact hh n hn hmem hbit h3
  · obtain ⟨m0, he0, hr0⟩ := terrasRec_sound (n % 8192 + 8192 * (n / 8192 % 256)) 35
      (n % 8192 + 8192 * (n / 8192 % 256)) 0 0 0 rfl (by simp) (by simp) hter
    have hmod : n % 2 ^ 21 = (n % 8192 + 8192 * (n / 8192 % 256)) % 2 ^ 21 := by omega
    exact lift_cert n (n % 8192 + 8192 * (n / 8192 % 256)) 21 m0 hmod he0 hr0

private lemma surv13_part :
    (([47, 103, 155, 159, 167, 283, 303, 359, 543, 559, 639, 703, 799, 879, 959, 991] : List ℕ).flatMap (fun r0 => (List.range 8).map (fun q => r0 + 1024 * q))).filter
      (fun r => !decide (r ∈ ([303, 543, 799, 879, 1071, 1191, 1327, 1567, 1727, 1823, 1983, 2015, 2095, 2203, 2331, 2351, 2591, 2607, 3039, 3119, 4063, 4199, 4251, 4455, 4975, 5275, 5919, 6299, 6447, 6687, 7023, 7215, 7967, 8047, 8159] : List ℕ))) =
    [47, 4143, 5167, 6191, 103, 1127, 2151, 3175, 5223, 6247, 7271, 155, 1179, 3227, 7323, 159, 1183, 2207, 3231, 4255, 5279, 6303, 7327, 167] ++ [2215, 3239, 4263, 5287, 6311, 7335, 283, 1307, 3355, 4379, 5403, 6427, 7451, 3375, 4399, 5423, 7471, 359, 1383, 2407, 3431, 5479, 6503] ++ [7527, 3615, 4639, 5663, 7711, 559, 1583, 3631, 4655, 5679, 6703, 7727, 639, 1663, 2687, 3711, 4735, 5759, 6783, 7807, 703, 2751, 3775] ++ [4799, 5823, 6847, 7871, 2847, 3871, 4895, 6943, 1903, 2927, 3951, 5999, 959, 3007, 4031, 5055, 6079, 7103, 8127, 991, 5087, 6111, 7135] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b0 :
    ([47, 4143, 5167, 6191, 103, 1127, 2151, 3175, 5223, 6247, 7271, 155, 1179, 3227, 7323, 159, 1183, 2207, 3231, 4255, 5279, 6303, 7327, 167] : List ℕ).all (fun r => (List.range 256).all (fun t =>
      (0xe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bfeffffffffffffffffffffffdeffeffffefffffffffffefbfefffffeffffffff8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6dffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7d7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed00505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5031abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba41710031317140314131410130314001417041317101400131714131013141012d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c05c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c50005efaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0e5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c37aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b677fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5013171413101314101417100313171403141314101303140014170413171014014001417041317101400131714131013141014171003131714031413141013030131410141710031317140314131410130314001417041317101400131714131131710140013171413101314101417100313171403141314101303140014170401898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8803bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb : ℕ).testBit (([47, 4143, 5167, 6191, 103, 1127, 2151, 3175, 5223, 6247, 7271, 155, 1179, 3227, 7323, 159, 1183, 2207, 3231, 4255, 5279, 6303, 7327, 167] : List ℕ).idxOf r * 256 + t) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
        (fun _ rec v' e' o' =>
          if e' ≤ 21 ∧ 3001 ^ o' < 2 ^ e' * 1000 ^ o' then true
          else if v' % 2 = 0 then
            if 21 ≤ e' then false else rec (v' / 2) (e' + 1) o'
          else rec (3 * v' + 1) e' (o' + 1)) 35 (r + 8192 * t) 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b1 :
    ([2215, 3239, 4263, 5287, 6311, 7335, 283, 1307, 3355, 4379, 5403, 6427, 7451, 3375, 4399, 5423, 7471, 359, 1383, 2407, 3431, 5479, 6503] : List ℕ).all (fun r => (List.range 256).all (fun t =>
      (0x820282e2006262e28062826282026062800282e08262e202800262e282620262dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5ffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fc6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaa8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b98b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a000eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a098808b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8209c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c4002098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac00505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5031abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf417041317101400131714131013141014171003131714031413141013031400103141314101303140014170413171014001317141310131410141710031317145558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b18a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a098a080986d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c67 : ℕ).testBit (([2215, 3239, 4263, 5287, 6311, 7335, 283, 1307, 3355, 4379, 5403, 6427, 7451, 3375, 4399, 5423, 7471, 359, 1383, 2407, 3431, 5479, 6503] : List ℕ).idxOf r * 256 + t) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
        (fun _ rec v' e' o' =>
          if e' ≤ 21 ∧ 3001 ^ o' < 2 ^ e' * 1000 ^ o' then true
          else if v' % 2 = 0 then
            if 21 ≤ e' then false else rec (v' / 2) (e' + 1) o'
          else rec (3 * v' + 1) e' (o' + 1)) 35 (r + 8192 * t) 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b2 :
    ([7527, 3615, 4639, 5663, 7711, 559, 1583, 3631, 4655, 5679, 6703, 7727, 639, 1663, 2687, 3711, 4735, 5759, 6783, 7807, 703, 2751, 3775] : List ℕ).all (fun r => (List.range 256).all (fun t =>
      (0xc404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c5041b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffbebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7fe006262e28062826282026062800282e08262e202800262e282620262820282e2d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf533b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b6ffffffefbfefffffefffffffffeffffffffffffffffffffffdeffeffffefffffc0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeefffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeeffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed7df4fff04c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c55c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000507f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c0262e282620262820282e2006262e28062826282026062800282e08262e20280bdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffdebaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b880189888098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0904c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c5046c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c53 : ℕ).testBit (([7527, 3615, 4639, 5663, 7711, 559, 1583, 3631, 4655, 5679, 6703, 7727, 639, 1663, 2687, 3711, 4735, 5759, 6783, 7807, 703, 2751, 3775] : List ℕ).idxOf r * 256 + t) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
        (fun _ rec v' e' o' =>
          if e' ≤ 21 ∧ 3001 ^ o' < 2 ^ e' * 1000 ^ o' then true
          else if v' % 2 = 0 then
            if 21 ≤ e' then false else rec (v' / 2) (e' + 1) o'
          else rec (3 * v' + 1) e' (o' + 1)) 35 (r + 8192 * t) 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b3 :
    ([4799, 5823, 6847, 7871, 2847, 3871, 4895, 6943, 1903, 2927, 3951, 5999, 959, 3007, 4031, 5055, 6079, 7103, 8127, 991, 5087, 6111, 7135] : List ℕ).all (fun r => (List.range 256).all (fun t =>
      (0x14001417041317101400131714131013141014171003131714031413141013033171403141314101303140014170413171014001317141310131410141710031b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098bea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31ab56c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d74c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c500505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c50456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d428062826282026062800282e08262e202800262e282620262820282e2006262e55d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c502620262820282e2006262e28062826282026062800282e08262e202800262e287c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c04c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c46062800282e08262e202800262e282620262820282e2006262e2806282628202eadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeede080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a80a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b8def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6 : ℕ).testBit (([4799, 5823, 6847, 7871, 2847, 3871, 4895, 6943, 1903, 2927, 3951, 5999, 959, 3007, 4031, 5055, 6079, 7103, 8127, 991, 5087, 6111, 7135] : List ℕ).idxOf r * 256 + t) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
        (fun _ rec v' e' o' =>
          if e' ≤ 21 ∧ 3001 ^ o' < 2 ^ e' * 1000 ^ o' then true
          else if v' % 2 = 0 then
            if 21 ≤ e' then false else rec (v' / 2) (e' + 1) o'
          else rec (3 * v' + 1) e' (o' + 1)) 35 (r + 8192 * t) 0 0)) = true := by
  decide +kernel

/-- Surviving classes mod `2,097,152` (`2^21`), block 1 (`24` of `93` mod-`8192` classes). -/
def H1 : Prop :=
  let L : List ℕ := [47,4143,5167,6191,103,1127,2151,3175,5223,6247,7271,155,1179,3227,7323,159,1183,2207,3231,4255,5279,6303,7327,167]
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ L → (0xe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bfeffffffffffffffffffffffdeffeffffefffffffffffefbfefffffeffffffff8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6dffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7d7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed00505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5031abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba41710031317140314131410130314001417041317101400131714131013141012d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c05c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c50005efaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0e5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c37aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b677fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5013171413101314101417100313171403141314101303140014170413171014014001417041317101400131714131013141014171003131714031413141013030131410141710031317140314131410130314001417041317101400131714131131710140013171413101314101417100313171403141314101303140014170401898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8803bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → n % 3 ≠ 2 → ∃ m : ℕ, let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 3001 ^ o < 2 ^ e * 1000 ^ o

/-- Surviving classes mod `2,097,152` (`2^21`), block 2 (`23` of `93` mod-`8192` classes). -/
def H2 : Prop :=
  let L : List ℕ := [2215,3239,4263,5287,6311,7335,283,1307,3355,4379,5403,6427,7451,3375,4399,5423,7471,359,1383,2407,3431,5479,6503]
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ L → (0x820282e2006262e28062826282026062800282e08262e202800262e282620262dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5ffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fc6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaa8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b98b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a000eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a098808b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8209c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c4002098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac00505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5031abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf417041317101400131714131013141014171003131714031413141013031400103141314101303140014170413171014001317141310131410141710031317145558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b18a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a098a080986d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c67 : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → n % 3 ≠ 2 → ∃ m : ℕ, let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 3001 ^ o < 2 ^ e * 1000 ^ o

/-- Surviving classes mod `2,097,152` (`2^21`), block 3 (`23` of `93` mod-`8192` classes). -/
def H3 : Prop :=
  let L : List ℕ := [7527,3615,4639,5663,7711,559,1583,3631,4655,5679,6703,7727,639,1663,2687,3711,4735,5759,6783,7807,703,2751,3775]
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ L → (0xc404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c5041b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffbebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7fe006262e28062826282026062800282e08262e202800262e282620262820282e2d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf533b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b6ffffffefbfefffffefffffffffeffffffffffffffffffffffdeffeffffefffffc0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeefffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeeffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed7df4fff04c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c55c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000507f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c0262e282620262820282e2006262e28062826282026062800282e08262e20280bdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffdebaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b880189888098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0904c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c5046c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c53 : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → n % 3 ≠ 2 → ∃ m : ℕ, let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 3001 ^ o < 2 ^ e * 1000 ^ o

/-- Surviving classes mod `2,097,152` (`2^21`), block 4 (`23` of `93` mod-`8192` classes). -/
def H4 : Prop :=
  let L : List ℕ := [4799,5823,6847,7871,2847,3871,4895,6943,1903,2927,3951,5999,959,3007,4031,5055,6079,7103,8127,991,5087,6111,7135]
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ L → (0x14001417041317101400131714131013141014171003131714031413141013033171403141314101303140014170413171014001317141310131410141710031b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098bea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31ab56c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d74c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c500505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c50456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d428062826282026062800282e08262e202800262e282620262820282e2006262e55d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c502620262820282e2006262e28062826282026062800282e08262e202800262e287c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c04c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c46062800282e08262e202800262e282620262820282e2006262e2806282628202eadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeede080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a80a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b8def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6 : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → n % 3 ≠ 2 → ∃ m : ℕ, let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 3001 ^ o < 2 ^ e * 1000 ^ o

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n hn hG hX _ _ h3mod
  have hmem : n % 8192 ∈
      (([47, 103, 155, 159, 167, 283, 303, 359, 543, 559, 639, 703, 799, 879, 959, 991] : List ℕ).flatMap (fun r0 => (List.range 8).map (fun q => r0 + 1024 * q))).filter
        (fun r => !decide (r ∈ ([303, 543, 799, 879, 1071, 1191, 1327, 1567, 1727, 1823, 1983, 2015, 2095, 2203, 2331, 2351, 2591, 2607, 3039, 3119, 4063, 4199, 4251, 4455, 4975, 5275, 5919, 6299, 6447, 6687, 7023, 7215, 7967, 8047, 8159] : List ℕ))) := by
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨n % 1024, hG,
      List.mem_map.mpr ⟨n % 8192 / 1024, List.mem_range.mpr (by omega), by omega⟩⟩, ?_⟩
    simp [hX]
  rw [surv13_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((hb0 | hb1) | hb2) | hb3
  · exact block_run [47, 4143, 5167, 6191, 103, 1127, 2151, 3175, 5223, 6247, 7271, 155, 1179, 3227, 7323, 159, 1183, 2207, 3231, 4255, 5279, 6303, 7327, 167] 0xe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bfeffffffffffffffffffffffdeffeffffefffffffffffefbfefffffeffffffff8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6dffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7d7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed00505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5031abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba41710031317140314131410130314001417041317101400131714131013141012d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c05c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c50005efaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0e5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c37aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b677fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5013171413101314101417100313171403141314101303140014170413171014014001417041317101400131714131013141014171003131714031413141013030131410141710031317140314131410130314001417041317101400131714131131710140013171413101314101417100313171403141314101303140014170401898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8803bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb n hn hb0 h3mod cover_b0 h1
  · exact block_run [2215, 3239, 4263, 5287, 6311, 7335, 283, 1307, 3355, 4379, 5403, 6427, 7451, 3375, 4399, 5423, 7471, 359, 1383, 2407, 3431, 5479, 6503] 0x820282e2006262e28062826282026062800282e08262e202800262e282620262dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5ffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fc6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaa8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b98b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a000eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a098808b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8209c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c4002098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac00505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5031abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf417041317101400131714131013141014171003131714031413141013031400103141314101303140014170413171014001317141310131410141710031317145558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b18a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a098a080986d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c67 n hn hb1 h3mod cover_b1 h2
  · exact block_run [7527, 3615, 4639, 5663, 7711, 559, 1583, 3631, 4655, 5679, 6703, 7727, 639, 1663, 2687, 3711, 4735, 5759, 6783, 7807, 703, 2751, 3775] 0xc404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c5041b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffbebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7fe006262e28062826282026062800282e08262e202800262e282620262820282e2d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf533b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b6ffffffefbfefffffefffffffffeffffffffffffffffffffffdeffeffffefffffc0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeefffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeeffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed7df4fff04c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c55c104c5c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000507f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c0262e282620262820282e2006262e28062826282026062800282e08262e20280bdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffdebaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b880189888098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0904c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c5046c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c53 n hn hb2 h3mod cover_b2 h3
  · exact block_run [4799, 5823, 6847, 7871, 2847, 3871, 4895, 6943, 1903, 2927, 3951, 5999, 959, 3007, 4031, 5055, 6079, 7103, 8127, 991, 5087, 6111, 7135] 0x14001417041317101400131714131013141014171003131714031413141013033171403141314101303140014170413171014001317141310131410141710031b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098bea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31ab56c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d74c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c500505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c50456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d428062826282026062800282e08262e202800262e282620262820282e2006262e55d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776c4050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504c502620262820282e2006262e28062826282026062800282e08262e202800262e287c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c04c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c46062800282e08262e202800262e282620262820282e2006262e2806282628202eadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeede080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a80a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b8def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6 n hn hb3 h3mod cover_b3 h4

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H3_R1
