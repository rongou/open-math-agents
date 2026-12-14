import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Hybrid mod-`2^21` / mod-`2^20` Terras descent sieve for
`CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2`.

Lifts the `94` surviving mod-`8192` classes of `H2` (`G2` minus `X2`, subsuming all
parent mod-`32768` and mod-`65536` exclusions): `63` classes
lifted to `2^21 = 2,097,152` across `H1..H3` and `31` classes lifted to
`2^20 = 1,048,576` in `H4`. Eliminates `27.38%` of `H2` (`4818 / 17600`
mod-`2^21`-weighted lifts, contradicting `(∀ s ≤ t, n ≤ collatzStep^[s] n)` via
`sv_terras`, `sv_affine`, `sv_lin`), packing surviving classes via `Nat.testBit`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

private lemma r1_inv_step (r i e o : ℕ)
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

private lemma r1Rec_sound (r K rem : ℕ) :
    ∀ (v i e o : ℕ), v = collatzStep^[i] r →
    i + rem = 41 →
    (i = 0 ∨ ((Finset.range (i - 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card < K) →
    e = ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 0)).card →
    o = ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 1)).card →
    (@Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
      (fun _ rec v' i' e' o' =>
        if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
            2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * r then true
        else if e' < K then
          if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
          else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
        else false) rem v i e o) = true →
    ∃ m0 : ℕ, 1 ≤ m0 ∧ m0 ≤ 40 ∧
      ((Finset.range (m0 - 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card < K ∧
      3 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 1)).card <
        2 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 0)).card ∧
      2 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 0)).card * collatzStep^[m0] r +
        3 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 1)).card * 10000000000 <
      2 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 0)).card * 10000000000 +
        3 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 1)).card * r := by
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ h; cases h
  | succ rem ih =>
    intro v i e o hv hsum hprev he ho hrec
    change (if 1 ≤ i ∧ 3 ^ o < 2 ^ e ∧
        2 ^ e * v + 3 ^ o * 10000000000 < 2 ^ e * 10000000000 + 3 ^ o * r then true
      else if e < K then
        if v % 2 = 0 then
          @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
            (fun _ rec v' i' e' o' =>
              if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
                  2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * r then true
              else if e' < K then
                if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
                else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
              else false) rem (v / 2) (i + 1) (e + 1) o
        else
          @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
            (fun _ rec v' i' e' o' =>
              if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
                  2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * r then true
              else if e' < K then
                if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
                else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
              else false) rem (3 * v + 1) (i + 1) e (o + 1)
      else false) = true at hrec
    by_cases hwin : 1 ≤ i ∧ 3 ^ o < 2 ^ e ∧
        2 ^ e * v + 3 ^ o * 10000000000 < 2 ^ e * 10000000000 + 3 ^ o * r
    · rcases hwin with ⟨hi1, hratio, hlin⟩
      have hprev' : ((Finset.range (i - 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card < K := by
        rcases hprev with h0 | hlt
        · omega
        · exact hlt
      refine ⟨i, hi1, by omega, hprev', ?_, ?_⟩
      · rw [← he, ← ho]; exact hratio
      · rw [← he, ← ho, ← hv]; exact hlin
    · simp only [hwin, ↓reduceIte] at hrec
      by_cases heK : e < K
      · simp only [heK, ↓reduceIte] at hrec
        have hprev_next : i + 1 = 0 ∨
            ((Finset.range (i + 1 - 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card < K := by
          right
          simpa [Nat.add_sub_cancel, ← he] using heK
        by_cases hpar : v % 2 = 0
        · simp only [hpar, ↓reduceIte] at hrec
          have hstep := r1_inv_step r i e o he ho
          simp only [← hv, hpar, ↓reduceIte] at hstep
          have hv' : v / 2 = collatzStep^[i + 1] r := by
            rw [Function.iterate_succ_apply', ← hv]
            simp [collatzStep, Nat.even_iff.mpr hpar]
          exact ih (v / 2) (i + 1) (e + 1) o hv' (by omega) hprev_next hstep.1 hstep.2 hrec
        · simp only [hpar, ↓reduceIte] at hrec
          have hstep := r1_inv_step r i e o he ho
          simp only [← hv, hpar, ↓reduceIte] at hstep
          have hne : ¬ Even v := by rwa [Nat.even_iff]
          have hv' : 3 * v + 1 = collatzStep^[i + 1] r := by
            rw [Function.iterate_succ_apply', ← hv]
            simp [collatzStep, hne]
          exact ih (3 * v + 1) (i + 1) e (o + 1) hv' (by omega) hprev_next hstep.1 hstep.2 hrec
      · simp only [heK, ↓reduceIte] at hrec; cases hrec

private lemma block_run (K W : ℕ) (hW : W = 2 ^ (K - 13)) (hK13 : 13 ≤ K)
    (base : List ℕ) (mask n t : ℕ) (hn : 10000000000 ≤ n) (hmem : n % 8192 ∈ base)
    (hnon : ∀ s ≤ t, n ≤ collatzStep^[s] n) (ht40 : 40 ≤ t)
    (hcov : base.all (fun r => (List.range W).all (fun q =>
      mask.testBit (base.idxOf r * W + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < K then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true)
    (hh : n % 8192 ∈ base → mask.testBit (base.idxOf (n % 8192) * W + n / 8192 % W) = true → False) :
    False := by
  have hWpos : 0 < W := by rw [hW]; positivity
  have hq : n / 8192 % W ∈ List.range W := List.mem_range.mpr (Nat.mod_lt _ hWpos)
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcov (n % 8192) hmem) (n / 8192 % W) hq
  rcases Bool.or_eq_true_iff.mp hc with hbit | hter
  · exact hh hmem hbit
  · obtain ⟨m0, _, hm40, he, hr, hlin⟩ := r1Rec_sound (n % 8192 + 8192 * (n / 8192 % W)) K 41
      (n % 8192 + 8192 * (n / 8192 % W)) 0 0 0 rfl rfl (Or.inl rfl) (by simp) (by simp) hter
    have h2K : 2 ^ K = 8192 * W := by
      rw [hW, show (8192 : ℕ) = 2 ^ 13 by norm_num, ← pow_add, show 13 + (K - 13) = K by omega]
    have hmod : n % 2 ^ K = (n % 8192 + 8192 * (n / 8192 % W)) % 2 ^ K := by
      rw [h2K]
      have h1 : n % (8192 * W) = n % 8192 + 8192 * (n / 8192 % W) := by
        have ha : n % (8192 * W) % 8192 = n % 8192 := Nat.mod_mod_of_dvd n ⟨W, rfl⟩
        have hb : n % (8192 * W) / 8192 = n / 8192 % W := Nat.mod_mul_right_div_self n 8192 W
        rw [← ha, ← hb, add_comm]
        exact (Nat.div_add_mod (n % (8192 * W)) 8192).symm
      rw [← h1, Nat.mod_mod]
    have hlt : ∀ i < m0, ((Finset.range i).filter (fun j => collatzStep^[j] (n % 8192 + 8192 * (n / 8192 % W)) % 2 = 0)).card < K :=
      fun i hi => lt_of_le_of_lt (sv_mono _ (by omega : i ≤ m0 - 1)) he
    have hpar := (sv_terras n (n % 8192 + 8192 * (n / 8192 % W)) m0 K hmod hlt).2
    have hlt_n : collatzStep^[m0] n < n :=
      sv_lin _ _ _ _ _ _ _ (sv_affine n (n % 8192 + 8192 * (n / 8192 % W)) m0 hpar) hlin hr hn
    have hle_n : n ≤ collatzStep^[m0] n := hnon m0 (by omega)
    omega

set_option maxRecDepth 32768 in
private lemma surv13_part :
    ((([63,91,111,167,231,327,415,447,511,539,679,763,795,859,895,1007] : List ℕ).flatMap (fun r0 => (List.range 8).map (fun q => r0 + 1024 * q))).filter
      (fun r => !decide (r ∈ ([231,539,679,1087,1135,1191,1563,1703,1787,2031,2587,2907,3135,3835,3967,4079,4159,4327,4859,4955,5103,5183,5799,5883,5979,6127,6375,6559,6683,7003,7259,7399,7495,7847] : List ℕ)))).all (fun x =>
        decide (x ∈ ([7707,7583,7335,7279,7039,6823,5447,5351,5211,4991,4607,4511,4263,4207,3931,3867,3583,3519,3055,2843,2811] : List ℕ)) || decide (x ∈ ([2495,2375,2215,2159,2139,2111,1919,1535,1439,795,447,327,91,7963,7679,7615,6939,6655,6591,6471,6235] : List ℕ)) ||
        decide (x ∈ ([5915,5567,5535,2943,511,167,111,8175,8063,8027,7931,7231,7151,6907,6311,6255,6207,6015,5659,5631,5287] : List ℕ)) || decide (x ∈ ([5231,4891,4775,4635,4543,4423,4187,3751,3611,3487,3399,3303,3239,3183,3163,2727,2463,2279,1883,1351,1255,1115,1007,895,859,763,415,63,2559,1819,1471] : List ℕ))) = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b0 :
    ([7707,7583,7335,7279,7039,6823,5447,5351,5211,4991,4607,4511,4263,4207,3931,3867,3583,3519,3055,2843,2811] : List ℕ).all (fun r => (List.range 256).all (fun q =>
      (0xad8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaeb5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19d5d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d529b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead7636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6151b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b76d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c6ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81d8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaeaab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6a3b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b63d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8555d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6fabbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c76d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c6 : ℕ).testBit (([7707,7583,7335,7279,7039,6823,5447,5351,5211,4991,4607,4511,4263,4207,3931,3867,3583,3519,3055,2843,2811] : List ℕ).idxOf r * 256 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 21 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b1 :
    ([2495,2375,2215,2159,2139,2111,1919,1535,1439,795,447,327,91,7963,7679,7615,6939,6655,6591,6471,6235] : List ℕ).all (fun r => (List.range 256).all (fun q =>
      (0x7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7df777f3ff75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffb5f7d3fff57ffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfca7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6beffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbffffaeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb77d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d77607f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d556365aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760d75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1b9b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be28c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae6d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c67dbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75dfec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8 : ℕ).testBit (([2495,2375,2215,2159,2139,2111,1919,1535,1439,795,447,327,91,7963,7679,7615,6939,6655,6591,6471,6235] : List ℕ).idxOf r * 256 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 21 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b2 :
    ([5915,5567,5535,2943,511,167,111,8175,8063,8027,7931,7231,7151,6907,6311,6255,6207,6015,5659,5631,5287] : List ℕ).all (fun r => (List.range 256).all (fun q =>
      (0x31413141013031400141704131710140013171413101314101417100313171482e2006262e28062826282026062800282e08262e202800262e2826202628202c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c50431317140314131410130314001417041317101400131714131013141014171004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c40500008262e202800262e282620262820282e2006262e28062826282026062800282e417041317101400131714131013141014171003131714031413141013031400128062826282026062800282e08262e202800262e282620262820282e2006262ec50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a01850004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c401410130314001417041317101400131714131013141014171003131714031413262820282e2006262e28062826282026062800282e08262e202800262e2826208a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098bdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefecdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffff7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffddaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75f : ℕ).testBit (([5915,5567,5535,2943,511,167,111,8175,8063,8027,7931,7231,7151,6907,6311,6255,6207,6015,5659,5631,5287] : List ℕ).idxOf r * 256 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 21 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b3 :
    ([5231,4891,4775,4635,4543,4423,4187,3751,3611,3487,3399,3303,3239,3183,3163,2727,2463,2279,1883,1351,1255,1115,1007,895,859,763,415,63,2559,1819,1471] : List ℕ).all (fun r => (List.range 128).all (fun q =>
      (0xffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffef14131717140317171413131314101417282e28262e2e28062e2e2826262628200a0b8a098b8b8a018b8b8a0989898a08504c4c4c5040505c504c5c5c500c5c5c00c5c5c504c4c4c5040505c504c5c5c5317171403171714131313141014171411410141714131717140317171413131314171413171714031717141313131410a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c504282e28262e2e28062e2e282626262820c504c4c4c5040505c504c5c5c500c5c5e2e282626262820282e28262e2e2806262e2e282626262820282e28262e2e2801014171413171714031717141313131498a080a0b8a098b8b8a018b8b8a09898e282626262820282e28262e2e28062e2171714031717141313131410141714134c5c5c500c5c5c504c4c4c5040505c50282e28262e2e28062e2e282626262820c5c504c4c4c5040505c504c5c5c500c52e28262e2e28062e2e28262626282028314101417141317171403171714131310989898a080a0b8a098b8b8a018b8b8a505c504c5c5c500c5c5c504c4c4c5040504c5c5c500c5c5c504c4c4c5040505c17171403171714131313141014171413e2e282626262820282e28262e2e28062 : ℕ).testBit (([5231,4891,4775,4635,4543,4423,4187,3751,3611,3487,3399,3303,3239,3183,3163,2727,2463,2279,1883,1351,1255,1115,1007,895,859,763,415,63,2559,1819,1471] : List ℕ).idxOf r * 128 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 20 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

def H1 : Prop :=
  let L : List ℕ := [7707,7583,7335,7279,7039,6823,5447,5351,5211,4991,4607,4511,4263,4207,3931,3867,3583,3519,3055,2843,2811]
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → n % 8192 ∈ L → (0xad8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaeb5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19d5d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d529b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead7636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6151b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b76d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c6ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81d8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaeaab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6a3b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b63d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8555d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6fabbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c76d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c6 : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → (∀ s ≤ t, n ≤ collatzStep^[s] n) → let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e → 79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H2 : Prop :=
  let L : List ℕ := [2495,2375,2215,2159,2139,2111,1919,1535,1439,795,447,327,91,7963,7679,7615,6939,6655,6591,6471,6235]
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → n % 8192 ∈ L → (0x7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7df777f3ff75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffb5f7d3fff57ffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfca7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6beffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbffffaeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb77d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d77607f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d556365aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760d75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1b9b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be28c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae6d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c67dbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75dfec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8 : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → (∀ s ≤ t, n ≤ collatzStep^[s] n) → let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e → 79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H3 : Prop :=
  let L : List ℕ := [5915,5567,5535,2943,511,167,111,8175,8063,8027,7931,7231,7151,6907,6311,6255,6207,6015,5659,5631,5287]
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → n % 8192 ∈ L → (0x31413141013031400141704131710140013171413101314101417100313171482e2006262e28062826282026062800282e08262e202800262e2826202628202c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c50431317140314131410130314001417041317101400131714131013141014171004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c40500008262e202800262e282620262820282e2006262e28062826282026062800282e417041317101400131714131013141014171003131714031413141013031400128062826282026062800282e08262e202800262e282620262820282e2006262ec50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a01850004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c401410130314001417041317101400131714131013141014171003131714031413262820282e2006262e28062826282026062800282e08262e202800262e2826208a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098bdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefecdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffff7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffddaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75f : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → (∀ s ≤ t, n ≤ collatzStep^[s] n) → let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e → 79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H4 : Prop :=
  let L : List ℕ := [5231,4891,4775,4635,4543,4423,4187,3751,3611,3487,3399,3303,3239,3183,3163,2727,2463,2279,1883,1351,1255,1115,1007,895,859,763,415,63,2559,1819,1471]
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → n % 8192 ∈ L → (0xffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffef14131717140317171413131314101417282e28262e2e28062e2e2826262628200a0b8a098b8b8a018b8b8a0989898a08504c4c4c5040505c504c5c5c500c5c5c00c5c5c504c4c4c5040505c504c5c5c5317171403171714131313141014171411410141714131717140317171413131314171413171714031717141313131410a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c504282e28262e2e28062e2e282626262820c504c4c4c5040505c504c5c5c500c5c5e2e282626262820282e28262e2e2806262e2e282626262820282e28262e2e2801014171413171714031717141313131498a080a0b8a098b8b8a018b8b8a09898e282626262820282e28262e2e28062e2171714031717141313131410141714134c5c5c500c5c5c504c4c4c5040505c50282e28262e2e28062e2e282626262820c5c504c4c4c5040505c504c5c5c500c52e28262e2e28062e2e28262626282028314101417141317171403171714131310989898a080a0b8a098b8b8a018b8b8a505c504c5c5c500c5c5c504c4c4c5040504c5c5c500c5c5c504c4c4c5040505c17171403171714131313141014171413e2e282626262820282e28262e2e28062 : ℕ).testBit (L.idxOf (n % 8192) * 128 + n / 8192 % 128) = true → (∀ s ≤ t, n ≤ collatzStep^[s] n) → let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e → 79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨M1, hM1, f1⟩ ⟨M2, hM2, f2⟩ ⟨M3, hM3, f3⟩ ⟨M4, hM4, f4⟩
  refine ⟨max (max M1 M2) (max M3 M4), le_trans hM1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n t hn hG hX _ _ hnon
  dsimp only
  intro ho he ht hlin1 hlin2 hpow1 hpow2
  have hn10 : 10000000000 ≤ n := le_trans hM1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have ht40 : 40 ≤ t := by omega
  have hmem : n % 8192 ∈
      (([63,91,111,167,231,327,415,447,511,539,679,763,795,859,895,1007] : List ℕ).flatMap (fun r0 => (List.range 8).map (fun q => r0 + 1024 * q))).filter
        (fun r => !decide (r ∈ ([231,539,679,1087,1135,1191,1563,1703,1787,2031,2587,2907,3135,3835,3967,4079,4159,4327,4859,4955,5103,5183,5799,5883,5979,6127,6375,6559,6683,7003,7259,7399,7495,7847] : List ℕ))) := by
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨n % 1024, hG,
      List.mem_map.mpr ⟨n % 8192 / 1024, List.mem_range.mpr (by omega), by omega⟩⟩, ?_⟩
    simp [hX]
  have hmb := List.all_eq_true.mp surv13_part (n % 8192) hmem
  rcases Bool.or_eq_true_iff.mp hmb with h123 | hb3
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | hb2
    · rcases Bool.or_eq_true_iff.mp h12 with hb0 | hb1
      · exact block_run 21 256 rfl (by decide) [7707,7583,7335,7279,7039,6823,5447,5351,5211,4991,4607,4511,4263,4207,3931,3867,3583,3519,3055,2843,2811] 0xad8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaeb5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19d5d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d529b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead7636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6151b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b76d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c6ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81d8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaeaab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6a3b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b63d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8555d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6fabbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c76d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c6 n t hn10 (of_decide_eq_true hb0) hnon ht40 cover_b0
          (fun hm htb => f1 n t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) hm htb hnon ho he ht hlin1 hlin2 hpow1 hpow2)
      · exact block_run 21 256 rfl (by decide) [2495,2375,2215,2159,2139,2111,1919,1535,1439,795,447,327,91,7963,7679,7615,6939,6655,6591,6471,6235] 0x7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7df777f3ff75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffb5f7d3fff57ffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfca7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6beffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbffffaeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb77d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d77607f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d556365aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760d75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1b9b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be28c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae6d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c67dbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75dfec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8 n t hn10 (of_decide_eq_true hb1) hnon ht40 cover_b1
          (fun hm htb => f2 n t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) hm htb hnon ho he ht hlin1 hlin2 hpow1 hpow2)
    · exact block_run 21 256 rfl (by decide) [5915,5567,5535,2943,511,167,111,8175,8063,8027,7931,7231,7151,6907,6311,6255,6207,6015,5659,5631,5287] 0x31413141013031400141704131710140013171413101314101417100313171482e2006262e28062826282026062800282e08262e202800262e2826202628202c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c50431317140314131410130314001417041317101400131714131013141014171004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c40500008262e202800262e282620262820282e2006262e28062826282026062800282e417041317101400131714131013141014171003131714031413141013031400128062826282026062800282e08262e202800262e282620262820282e2006262ec50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5c500c504a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a01850004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c401410130314001417041317101400131714131013141014171003131714031413262820282e2006262e28062826282026062800282e08262e202800262e2826208a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098bdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefecdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffff7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffddaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75f n t hn10 (of_decide_eq_true hb2) hnon ht40 cover_b2
        (fun hm htb => f3 n t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) hm htb hnon ho he ht hlin1 hlin2 hpow1 hpow2)
  · exact block_run 20 128 rfl (by decide) [5231,4891,4775,4635,4543,4423,4187,3751,3611,3487,3399,3303,3239,3183,3163,2727,2463,2279,1883,1351,1255,1115,1007,895,859,763,415,63,2559,1819,1471] 0xffffffffffbfffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffef14131717140317171413131314101417282e28262e2e28062e2e2826262628200a0b8a098b8b8a018b8b8a0989898a08504c4c4c5040505c504c5c5c500c5c5c00c5c5c504c4c4c5040505c504c5c5c5317171403171714131313141014171411410141714131717140317171413131314171413171714031717141313131410a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c504282e28262e2e28062e2e282626262820c504c4c4c5040505c504c5c5c500c5c5e2e282626262820282e28262e2e2806262e2e282626262820282e28262e2e2801014171413171714031717141313131498a080a0b8a098b8b8a018b8b8a09898e282626262820282e28262e2e28062e2171714031717141313131410141714134c5c5c500c5c5c504c4c4c5040505c50282e28262e2e28062e2e282626262820c5c504c4c4c5040505c504c5c5c500c52e28262e2e28062e2e28262626282028314101417141317171403171714131310989898a080a0b8a098b8b8a018b8b8a505c504c5c5c500c5c5c504c4c4c5040504c5c5c500c5c5c504c4c4c5040505c17171403171714131313141014171413e2e282626262820282e28262e2e28062 n t hn10 (of_decide_eq_true hb3) hnon ht40 cover_b3
      (fun hm htb => f4 n t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) hm htb hnon ho he ht hlin1 hlin2 hpow1 hpow2)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
