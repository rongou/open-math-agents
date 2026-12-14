import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
Hybrid mod-`2^21` / mod-`2^20` Terras descent sieve for
`CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H4`.

Lifts the `93` surviving mod-`8192` classes (covering all `534` surviving mod-`65536`
classes of `H4`): `36` classes lifted to `2^21 = 2,097,152` across `H1..H2` and
`57` classes lifted to `2^20 = 1,048,576` across `H3..H4`. Eliminates `25.34%` of `H4`
(contradicting `n ≤ z / 2 ^ e i` via `sv_terras`, `sv_affine`, `sv_lin`, and
`prefix_eq_collatz`), packing surviving classes via `Nat.testBit`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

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
            2 ^ e' * v' + 3 ^ o' * 100000 < 2 ^ e' * 100000 + 3 ^ o' * r then true
        else if e' < K then
          if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
          else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
        else false) rem v i e o) = true →
    ∃ m0 : ℕ, 1 ≤ m0 ∧ m0 ≤ 40 ∧
      ((Finset.range (m0 - 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card < K ∧
      3 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 1)).card <
        2 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 0)).card ∧
      2 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 0)).card * collatzStep^[m0] r +
        3 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range m0).filter (fun j => collatzStep^[j] r % 2 = 1)).card * r := by
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ h; cases h
  | succ rem ih =>
    intro v i e o hv hsum hprev he ho hrec
    change (if 1 ≤ i ∧ 3 ^ o < 2 ^ e ∧
        2 ^ e * v + 3 ^ o * 100000 < 2 ^ e * 100000 + 3 ^ o * r then true
      else if e < K then
        if v % 2 = 0 then
          @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
            (fun _ rec v' i' e' o' =>
              if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
                  2 ^ e' * v' + 3 ^ o' * 100000 < 2 ^ e' * 100000 + 3 ^ o' * r then true
              else if e' < K then
                if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
                else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
              else false) rem (v / 2) (i + 1) (e + 1) o
        else
          @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
            (fun _ rec v' i' e' o' =>
              if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
                  2 ^ e' * v' + 3 ^ o' * 100000 < 2 ^ e' * 100000 + 3 ^ o' * r then true
              else if e' < K then
                if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
                else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
              else false) rem (3 * v + 1) (i + 1) e (o + 1)
      else false) = true at hrec
    by_cases hwin : 1 ≤ i ∧ 3 ^ o < 2 ^ e ∧
        2 ^ e * v + 3 ^ o * 100000 < 2 ^ e * 100000 + 3 ^ o * r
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
    (base : List ℕ) (mask n k : ℕ) (o e c : ℕ → ℕ)
    (hn : 100000 ≤ n) (hk : 2510 ≤ k) (hmem : n % 8192 ∈ base)
    (hInt : ∀ i ≤ k, let z := 3 ^ o i * n + c i; 2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i)
    (hpre : ∀ i ≤ k, (3 ^ o i * n + c i) / 2 ^ e i = collatzStep^[i] n ∧
      (∀ j < i, True))
    (hcov : base.all (fun r => (List.range W).all (fun q =>
      mask.testBit (base.idxOf r * W + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 100000 < 2 ^ e' * 100000 + 3 ^ o' * (r + 8192 * q) then true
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
    have hge := (hInt m0 (by omega)).2
    rw [(hpre m0 (by omega)).1] at hge
    omega

private lemma surv13_part :
    ((([31, 63, 71, 103, 111, 159, 191, 255, 327, 411, 479, 623, 639, 671, 839, 991] : List ℕ).flatMap (fun r0 => (List.range 8).map (fun q => r0 + 1024 * q))).filter
      (fun r => !decide (r % 4096 ∈ ([1087, 1435, 1647, 2239, 3143, 3911, 4063] : List ℕ)) && !decide (r ∈ ([191, 255, 623, 1135, 1215, 2015, 2079, 3039, 3135, 3483, 3551, 4159, 4199, 4507, 5191, 5959, 6215, 6815, 6983, 7495, 7791] : List ℕ)))).all
      (fun x =>
        decide (x ∈ ([7839,7359,7327,7279,7271,6767,6623,6399,5759,5447,5279,5223,5151,4935,4767,4735,4575,4207] : List ℕ)) || decide (x ∈ ([4167,3327,3103,2687,2459,2375,2159,2151,2111,1695,1503,1279,991,327,159,31,7807,7423] : List ℕ)) ||
        decide (x ∈ ([6471,5791,4255,3231,3175,2527,2207,1663,1055,639,111,7647,7579,7231,7199,7135,6783,6555,6255,6247,6207,6175,6111,5599,5375,5311,5231,5087] : List ℕ)) || decide (x ∈ ([4719,4423,4351,4287,4127,3743,3695,3399,3263,3183,2887,2719,2671,2303,2119,1863,1351,1183,1127,1095,839,671,479,411,103,71,63,6303,3711] : List ℕ))) = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b0 :
    ([7839,7359,7327,7279,7271,6767,6623,6399,5759,5447,5279,5223,5151,4935,4767,4735,4575,4207] : List ℕ).all (fun r => (List.range 256).all (fun q =>
      (0x1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aabdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8db33b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b6b7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebb456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577db6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b63337aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b68cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6dd8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf53577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d746d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5edeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0e633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7b63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d : ℕ).testBit (([7839,7359,7327,7279,7271,6767,6623,6399,5759,5447,5279,5223,5151,4935,4767,4735,4575,4207] : List ℕ).idxOf r * 256 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 100000 < 2 ^ e' * 100000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 21 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b1 :
    ([4167,3327,3103,2687,2459,2375,2159,2151,2111,1695,1503,1279,991,327,159,31,7807,7423] : List ℕ).all (fun r => (List.range 256).all (fun q =>
      (0xfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7fe2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7cbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31ab5b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df512aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fecb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bdf515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d58c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedaedbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75dbbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796c0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeeeefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec00777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d776b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2 : ℕ).testBit (([4167,3327,3103,2687,2459,2375,2159,2151,2111,1695,1503,1279,991,327,159,31,7807,7423] : List ℕ).idxOf r * 256 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 100000 < 2 ^ e' * 100000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 21 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b2 :
    ([6471,5791,4255,3231,3175,2527,2207,1663,1055,639,111,7647,7579,7231,7199,7135,6783,6555,6255,6247,6207,6175,6111,5599,5375,5311,5231,5087] : List ℕ).all (fun r => (List.range 128).all (fun q =>
      (0xb8b8a018b8b8a0989898a080a0b8a098e2e282626262820282e28262e2e2806282e28262e2e28062e2e2826262628202500c5c5c504c4c4c5040505c504c5c5c2e282626262820282e28262e2e28062e71714031717141313131410141714131282626262820282e28262e2e28062e2e5c5c504c4c4c5040505c504c5c5c500c5c5c500c5c5c504c4c4c5040505c504c28262e2e28062e2e282626262820282eb8a098b8b8a018b8b8a0989898a080a08262e2e28062e2e282626262820282e21410141714131717140317171413131362e2e28062e2e282626262820282e282b8b8a0989898a080a0b8a098b8b8a0187141317171403171714131313141014104c5c5c500c5c5c504c4c4c5040505c5fd7ffffffddffffffdfffffffdfdfcffd7ffffffddffffffdfffffffdfdfcfffffffffddffffffdfffffffdfdfcfffd7fffefffffffefefe7ffebffffffeeffffdfcfffd7ffffffddffffffdfffffffdfffffbfbf9fffafffffffbbffffffbff7ffffff7fffffff7f7f3fff5fffffff7fdfcfffd7ffffffddffffffdfffffffdffeeffffffefffffffefefe7ffebffffffefefe7ffebffffffeeffffffeffffffff7f7f3fff5fffffff77ffffff7ffff : ℕ).testBit (([6471,5791,4255,3231,3175,2527,2207,1663,1055,639,111,7647,7579,7231,7199,7135,6783,6555,6255,6247,6207,6175,6111,5599,5375,5311,5231,5087] : List ℕ).idxOf r * 128 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 100000 < 2 ^ e' * 100000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 20 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b3 :
    ([4719,4423,4351,4287,4127,3743,3695,3399,3263,3183,2887,2719,2671,2303,2119,1863,1351,1183,1127,1095,839,671,479,411,103,71,63,6303,3711] : List ℕ).all (fun r => (List.range 128).all (fun q =>
      (0xffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffff1413171714031717141313131410141740317171413131314101417141317171141014171413171714031717141313132626262820282e28262e2e28062e2e289898a080a0b8a098b8b8a018b8b8a09841313131410141714131717140317171e28062e2e282626262820282e28262e28062e2e282626262820282e28262e2e23171714131313141014171413171714040505c504c5c5c500c5c5c504c4c4c50a0989898a080a0b8a098b8b8a018b8b8c500c5c5c504c4c4c5040505c504c5c5282e28262e2e28062e2e282626262820262e2e28062e2e282626262820282e28504c4c4c5040505c504c5c5c500c5c5c2e2e28062e2e282626262820282e282640505c504c5c5c500c5c5c504c4c4c50101417141317171403171714131313140317171413131314101417141317171417171403171714131313141014171413a0989898a080a0b8a098b8b8a018b8b862820282e28262e2e28062e2e282626241714131717140317171413131314101062e2e282626262820282e28262e2e28c4c5040505c504c5c5c500c5c5c504c4314101417141317171403171714131318b8b8a018b8b8a0989898a080a0b8a09 : ℕ).testBit (([4719,4423,4351,4287,4127,3743,3695,3399,3263,3183,2887,2719,2671,2303,2119,1863,1351,1183,1127,1095,839,671,479,411,103,71,63,6303,3711] : List ℕ).idxOf r * 128 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 100000 < 2 ^ e' * 100000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 20 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

/-- Surviving classes mod `2,097,152` (`2^21`), block 1 (`18` of `93` mod-`8192` classes). -/
def H1 : Prop :=
  let L : List ℕ := [7839,7359,7327,7279,7271,6767,6623,6399,5759,5447,5279,5223,5151,4935,4767,4735,4575,4207]
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n → n % 8192 ∈ L → (0x1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aabdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8db33b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b6b7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebb456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577db6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b63337aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b68cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6dd8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf53577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d746d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5edeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0e633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7b63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → 2510 ≤ k → 971 ≤ o k → 1539 ≤ e k → 1054 * o k < 665 * e k → 306 * e k < 485 * o k → o 0 = 0 → e 0 = 0 → c 0 = 0 → (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧ e (i + 1) = e i + (if b i then 0 else 1) ∧ c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) → (∀ i ≤ k, let z := 3 ^ o i * n + c i; 2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) → (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) → (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k → 2 ^ e k * n = 3 ^ o k * n + c k → False

/-- Surviving classes mod `2,097,152` (`2^21`), block 2 (`18` of `93` mod-`8192` classes). -/
def H2 : Prop :=
  let L : List ℕ := [4167,3327,3103,2687,2459,2375,2159,2151,2111,1695,1503,1279,991,327,159,31,7807,7423]
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n → n % 8192 ∈ L → (0xfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7fe2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7cbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31ab5b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df512aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fecb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bdf515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d58c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedaedbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75dbbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796c0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeeeefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec00777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d776b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2 : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → 2510 ≤ k → 971 ≤ o k → 1539 ≤ e k → 1054 * o k < 665 * e k → 306 * e k < 485 * o k → o 0 = 0 → e 0 = 0 → c 0 = 0 → (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧ e (i + 1) = e i + (if b i then 0 else 1) ∧ c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) → (∀ i ≤ k, let z := 3 ^ o i * n + c i; 2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) → (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) → (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k → 2 ^ e k * n = 3 ^ o k * n + c k → False

/-- Surviving classes mod `1,048,576` (`2^20`), block 3 (`28` of `93` mod-`8192` classes). -/
def H3 : Prop :=
  let L : List ℕ := [6471,5791,4255,3231,3175,2527,2207,1663,1055,639,111,7647,7579,7231,7199,7135,6783,6555,6255,6247,6207,6175,6111,5599,5375,5311,5231,5087]
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n → n % 8192 ∈ L → (0xb8b8a018b8b8a0989898a080a0b8a098e2e282626262820282e28262e2e2806282e28262e2e28062e2e2826262628202500c5c5c504c4c4c5040505c504c5c5c2e282626262820282e28262e2e28062e71714031717141313131410141714131282626262820282e28262e2e28062e2e5c5c504c4c4c5040505c504c5c5c500c5c5c500c5c5c504c4c4c5040505c504c28262e2e28062e2e282626262820282eb8a098b8b8a018b8b8a0989898a080a08262e2e28062e2e282626262820282e21410141714131717140317171413131362e2e28062e2e282626262820282e282b8b8a0989898a080a0b8a098b8b8a0187141317171403171714131313141014104c5c5c500c5c5c504c4c4c5040505c5fd7ffffffddffffffdfffffffdfdfcffd7ffffffddffffffdfffffffdfdfcfffffffffddffffffdfffffffdfdfcfffd7fffefffffffefefe7ffebffffffeeffffdfcfffd7ffffffddffffffdfffffffdfffffbfbf9fffafffffffbbffffffbff7ffffff7fffffff7f7f3fff5fffffff7fdfcfffd7ffffffddffffffdfffffffdffeeffffffefffffffefefe7ffebffffffefefe7ffebffffffeeffffffeffffffff7f7f3fff5fffffff77ffffff7ffff : ℕ).testBit (L.idxOf (n % 8192) * 128 + n / 8192 % 128) = true → 2510 ≤ k → 971 ≤ o k → 1539 ≤ e k → 1054 * o k < 665 * e k → 306 * e k < 485 * o k → o 0 = 0 → e 0 = 0 → c 0 = 0 → (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧ e (i + 1) = e i + (if b i then 0 else 1) ∧ c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) → (∀ i ≤ k, let z := 3 ^ o i * n + c i; 2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) → (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) → (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k → 2 ^ e k * n = 3 ^ o k * n + c k → False

/-- Surviving classes mod `1,048,576` (`2^20`), block 4 (`29` of `93` mod-`8192` classes). -/
def H4 : Prop :=
  let L : List ℕ := [4719,4423,4351,4287,4127,3743,3695,3399,3263,3183,2887,2719,2671,2303,2119,1863,1351,1183,1127,1095,839,671,479,411,103,71,63,6303,3711]
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n → n % 8192 ∈ L → (0xffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffff1413171714031717141313131410141740317171413131314101417141317171141014171413171714031717141313132626262820282e28262e2e28062e2e289898a080a0b8a098b8b8a018b8b8a09841313131410141714131717140317171e28062e2e282626262820282e28262e28062e2e282626262820282e28262e2e23171714131313141014171413171714040505c504c5c5c500c5c5c504c4c4c50a0989898a080a0b8a098b8b8a018b8b8c500c5c5c504c4c4c5040505c504c5c5282e28262e2e28062e2e282626262820262e2e28062e2e282626262820282e28504c4c4c5040505c504c5c5c500c5c5c2e2e28062e2e282626262820282e282640505c504c5c5c500c5c5c504c4c4c50101417141317171403171714131313140317171413131314101417141317171417171403171714131313141014171413a0989898a080a0b8a098b8b8a018b8b862820282e28262e2e28062e2e282626241714131717140317171413131314101062e2e282626262820282e28262e2e28c4c5040505c504c5c5c500c5c5c504c4314101417141317171403171714131318b8b8a018b8b8a0989898a080a0b8a09 : ℕ).testBit (L.idxOf (n % 8192) * 128 + n / 8192 % 128) = true → 2510 ≤ k → 971 ≤ o k → 1539 ≤ e k → 1054 * o k < 665 * e k → 306 * e k < 485 * o k → o 0 = 0 → e 0 = 0 → c 0 = 0 → (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧ e (i + 1) = e i + (if b i then 0 else 1) ∧ c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) → (∀ i ≤ k, let z := 3 ^ o i * n + c i; 2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) → (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) → (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k → 2 ^ e k * n = 3 ^ o k * n + c k → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 n k b o e c hn hG hX12 hX13 _ _ hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  have hpre := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.prefix_eq_collatz n k b o e c ho0 he0 hc0 hcount hInt hParity
  have hpre' : ∀ i ≤ k, (3 ^ o i * n + c i) / 2 ^ e i = collatzStep^[i] n ∧ (∀ _ < i, True) :=
    fun i hi => ⟨(hpre i hi).1, fun _ _ => trivial⟩
  have hmem : n % 8192 ∈
      (([31, 63, 71, 103, 111, 159, 191, 255, 327, 411, 479, 623, 639, 671, 839, 991] : List ℕ).flatMap (fun r0 => (List.range 8).map (fun q => r0 + 1024 * q))).filter
        (fun r => !decide (r % 4096 ∈ ([1087, 1435, 1647, 2239, 3143, 3911, 4063] : List ℕ)) && !decide (r ∈ ([191, 255, 623, 1135, 1215, 2015, 2079, 3039, 3135, 3483, 3551, 4159, 4199, 4507, 5191, 5959, 6215, 6815, 6983, 7495, 7791] : List ℕ))) := by
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨n % 1024, hG,
      List.mem_map.mpr ⟨n % 8192 / 1024, List.mem_range.mpr (by omega), by omega⟩⟩, ?_⟩
    simp [show (n % 8192) % 4096 = n % 4096 by omega, hX12, hX13]
  have hmb := List.all_eq_true.mp surv13_part (n % 8192) hmem
  rcases Bool.or_eq_true_iff.mp hmb with h123 | hb3
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | hb2
    · rcases Bool.or_eq_true_iff.mp h12 with hb0 | hb1
      · exact block_run 21 256 rfl (by decide) [7839,7359,7327,7279,7271,6767,6623,6399,5759,5447,5279,5223,5151,4935,4767,4735,4575,4207] 0x1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aabdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8db33b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b6b7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebb456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577db6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b63337aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b68cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6dd8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf53577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d746d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5edeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0e633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7b63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d n k o e c hn hk (of_decide_eq_true hb0) hInt hpre' cover_b0
          (fun hm htb => h1 n k b o e c hn hm htb hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret)
      · exact block_run 21 256 rfl (by decide) [4167,3327,3103,2687,2459,2375,2159,2151,2111,1695,1503,1279,991,327,159,31,7807,7423] 0xfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7fe2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7cbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31ab5b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df512aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fecb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bdf515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d58c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedaedbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75dbbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796c0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeeeefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec00777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d776b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2 n k o e c hn hk (of_decide_eq_true hb1) hInt hpre' cover_b1
          (fun hm htb => h2 n k b o e c hn hm htb hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret)
    · exact block_run 20 128 rfl (by decide) [6471,5791,4255,3231,3175,2527,2207,1663,1055,639,111,7647,7579,7231,7199,7135,6783,6555,6255,6247,6207,6175,6111,5599,5375,5311,5231,5087] 0xb8b8a018b8b8a0989898a080a0b8a098e2e282626262820282e28262e2e2806282e28262e2e28062e2e2826262628202500c5c5c504c4c4c5040505c504c5c5c2e282626262820282e28262e2e28062e71714031717141313131410141714131282626262820282e28262e2e28062e2e5c5c504c4c4c5040505c504c5c5c500c5c5c500c5c5c504c4c4c5040505c504c28262e2e28062e2e282626262820282eb8a098b8b8a018b8b8a0989898a080a08262e2e28062e2e282626262820282e21410141714131717140317171413131362e2e28062e2e282626262820282e282b8b8a0989898a080a0b8a098b8b8a0187141317171403171714131313141014104c5c5c500c5c5c504c4c4c5040505c5fd7ffffffddffffffdfffffffdfdfcffd7ffffffddffffffdfffffffdfdfcfffffffffddffffffdfffffffdfdfcfffd7fffefffffffefefe7ffebffffffeeffffdfcfffd7ffffffddffffffdfffffffdfffffbfbf9fffafffffffbbffffffbff7ffffff7fffffff7f7f3fff5fffffff7fdfcfffd7ffffffddffffffdfffffffdffeeffffffefffffffefefe7ffebffffffefefe7ffebffffffeeffffffeffffffff7f7f3fff5fffffff77ffffff7ffff n k o e c hn hk (of_decide_eq_true hb2) hInt hpre' cover_b2
        (fun hm htb => h3 n k b o e c hn hm htb hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret)
  · exact block_run 20 128 rfl (by decide) [4719,4423,4351,4287,4127,3743,3695,3399,3263,3183,2887,2719,2671,2303,2119,1863,1351,1183,1127,1095,839,671,479,411,103,71,63,6303,3711] 0xffffffffffffffffffffffffffeffffffeffffffffffffffffffffffffffffff1413171714031717141313131410141740317171413131314101417141317171141014171413171714031717141313132626262820282e28262e2e28062e2e289898a080a0b8a098b8b8a018b8b8a09841313131410141714131717140317171e28062e2e282626262820282e28262e28062e2e282626262820282e28262e2e23171714131313141014171413171714040505c504c5c5c500c5c5c504c4c4c50a0989898a080a0b8a098b8b8a018b8b8c500c5c5c504c4c4c5040505c504c5c5282e28262e2e28062e2e282626262820262e2e28062e2e282626262820282e28504c4c4c5040505c504c5c5c500c5c5c2e2e28062e2e282626262820282e282640505c504c5c5c500c5c5c504c4c4c50101417141317171403171714131313140317171413131314101417141317171417171403171714131313141014171413a0989898a080a0b8a098b8b8a018b8b862820282e28262e2e28062e2e282626241714131717140317171413131314101062e2e282626262820282e28262e2e28c4c5040505c504c5c5c500c5c5c504c4314101417141317171403171714131318b8b8a018b8b8a0989898a080a0b8a09 n k o e c hn hk (of_decide_eq_true hb3) hInt hpre' cover_b3
      (fun hm htb => h4 n k b o e c hn hm htb hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
