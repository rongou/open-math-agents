import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Hybrid mod-`2^21` / mod-`2^20` Terras descent sieve for
`CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4`.

Lifts the `93` surviving mod-`8192` classes (covering all `534` surviving mod-`65536`
classes of `H4`): `63` classes lifted to `2^21 = 2,097,152` across `H1..H3` and
`30` classes lifted to `2^20 = 1,048,576` in `H4`. Eliminates `28.41%` of `H4`
(contradicting `(∀ s ≤ t, n ≤ collatzStep^[s] n)` via `sv_terras`, `sv_affine`, `sv_lin`),
packing surviving classes via `Nat.testBit`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1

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

private lemma surv13_part :
    ((([191, 207, 239, 255, 283, 383, 479, 615, 667, 671, 743, 751, 767, 831, 935, 1019] : List ℕ).flatMap (fun r0 => (List.range 8).map (fun q => r0 + 1024 * q))).filter
      (fun r => !decide (r ∈ ([191, 207, 255, 383, 615, 935, 1019, 1215, 1231, 1855, 2239, 2331, 2431, 2663, 3067, 3455, 3551, 3687, 3903, 4091, 4479, 4711, 4927, 5031, 5115, 5327, 5787, 5871, 5951, 6335, 6815, 7079, 7375, 7911, 8103] : List ℕ)))).all (fun x =>
        decide (x ∈ ([7839,7407,7359,6911,6895,6811,6623,6399,6383,6351,6055,5863,5403,4767,4575,4335,3823,3739,3355,3327,2879] : List ℕ)) || decide (x ∈ ([2791,2043,1791,1695,1639,1503,1407,1279,767,751,743,667,283,7423,6887,5887,5791,4863,4847,4763,3839] : List ℕ)) ||
        decide (x ∈ ([3311,2527,2287,1307,1263,8187,7999,7919,7835,7783,7647,7551,7451,7163,6975,6759,6527,6427,6139,5735,5599] : List ℕ)) || decide (x ∈ ([5503,5375,5311,4839,4379,4351,4303,4287,4007,3815,3743,3279,3263,2983,2815,2799,2719,2715,2303,2255,1959,1775,1767,1691,831,671,479,239,7935,5359] : List ℕ))) = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b0 :
    ([7839, 7407, 7359, 6911, 6895, 6811, 6623, 6399, 6383, 6351, 6055, 5863, 5403, 4767, 4575, 4335, 3823, 3739, 3355, 3327, 2879] : List ℕ).all (fun r => (List.range 256).all (fun q =>
      (0x37aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b60777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d77631abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fbaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadadf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebb6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaacfaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558db1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0ab3577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d746d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b163fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebabb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbc55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d : ℕ).testBit (([7839, 7407, 7359, 6911, 6895, 6811, 6623, 6399, 6383, 6351, 6055, 5863, 5403, 4767, 4575, 4335, 3823, 3739, 3355, 3327, 2879] : List ℕ).idxOf r * 256 + q) ||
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
    ([2791, 2043, 1791, 1695, 1639, 1503, 1407, 1279, 767, 751, 743, 667, 283, 7423, 6887, 5887, 5791, 4863, 4847, 4763, 3839] : List ℕ).all (fun r => (List.range 256).all (fun q =>
      (0xbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbfffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7777fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9bff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcff7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9bfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffd19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddffb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63ebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637afa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6ae5b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df51b19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14d2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec6f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d5563b1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0ab36f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f61576c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756fa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6ae : ℕ).testBit (([2791, 2043, 1791, 1695, 1639, 1503, 1407, 1279, 767, 751, 743, 667, 283, 7423, 6887, 5887, 5791, 4863, 4847, 4763, 3839] : List ℕ).idxOf r * 256 + q) ||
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
    ([3311, 2527, 2287, 1307, 1263, 8187, 7999, 7919, 7835, 7783, 7647, 7551, 7451, 7163, 6975, 6759, 6527, 6427, 6139, 5735, 5599] : List ℕ).all (fun r => (List.range 256).all (fun q =>
      (0x26282026062800282e08262e202800262e282620262820282e2006262e28062801417100313171403141314101303140014170413171014001317141310131410314131410130314001417041317101400131714131013141014171003131714098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a0282e08262e202800262e282620262820282e2006262e28062826282026062800098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a000262e282620262820282e2006262e28062826282026062800282e08262e20282098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a01800c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c42e282620262820282e2006262e28062826282026062800282e08262e202800264050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a314131410130314001417041317101400131714131013141014171003131714082e2006262e28062826282026062800282e08262e202800262e2826202628202f7dddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffd75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3fffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcfffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf9fffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebf : ℕ).testBit (([3311, 2527, 2287, 1307, 1263, 8187, 7999, 7919, 7835, 7783, 7647, 7551, 7451, 7163, 6975, 6759, 6527, 6427, 6139, 5735, 5599] : List ℕ).idxOf r * 256 + q) ||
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
    ([5503, 5375, 5311, 4839, 4379, 4351, 4303, 4287, 4007, 3815, 3743, 3279, 3263, 2983, 2815, 2799, 2719, 2715, 2303, 2255, 1959, 1775, 1767, 1691, 831, 671, 479, 239, 7935, 5359] : List ℕ).all (fun r => (List.range 128).all (fun q =>
      (0xffffefffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffc5040505c504c5c5c500c5c5c504c4c49898a080a0b8a098b8b8a018b8b8a098413131314101417141317171403171712e28262e2e28062e2e2826262628202810141714131717140317171413131314c5c500c5c5c504c4c4c5040505c504c58262e2e28062e2e282626262820282e2714131313141014171413171714031710a0b8a098b8b8a018b8b8a0989898a08262e2e28062e2e282626262820282e28717141313131410141714131717140312e2e28062e2e282626262820282e282626262820282e28262e2e28062e2e28268b8b8a0989898a080a0b8a098b8b8a01e282626262820282e28262e2e28062e2031717141313131410141714131717141417141317171403171714131313141062820282e28262e2e28062e2e2826262a080a0b8a098b8b8a018b8b8a0989898262e2e28062e2e282626262820282e28062e2e282626262820282e28262e2e2871413131314101417141317171403171c4c5040505c504c5c5c500c5c5c504c440505c504c5c5c500c5c5c504c4c4c508b8b8a0989898a080a0b8a098b8b8a0182e28262e2e28062e2e2826262628202500c5c5c504c4c4c5040505c504c5c5c040505c504c5c5c500c5c5c504c4c4c5 : ℕ).testBit (([5503, 5375, 5311, 4839, 4379, 4351, 4303, 4287, 4007, 3815, 3743, 3279, 3263, 2983, 2815, 2799, 2719, 2715, 2303, 2255, 1959, 1775, 1767, 1691, 831, 671, 479, 239, 7935, 5359] : List ℕ).idxOf r * 128 + q) ||
      @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => false)
        (fun _ rec v' i' e' o' =>
          if 1 ≤ i' ∧ 3 ^ o' < 2 ^ e' ∧
              2 ^ e' * v' + 3 ^ o' * 10000000000 < 2 ^ e' * 10000000000 + 3 ^ o' * (r + 8192 * q) then true
          else if e' < 20 then
            if v' % 2 = 0 then rec (v' / 2) (i' + 1) (e' + 1) o'
            else rec (3 * v' + 1) (i' + 1) e' (o' + 1)
          else false) 41 (r + 8192 * q) 0 0 0)) = true := by
  decide +kernel

/-- Surviving classes mod `2,097,152` (`2^21`), block 1 (`21` of `93` mod-`8192` classes). -/
def H1 : Prop :=
  let L : List ℕ := [7839,7407,7359,6911,6895,6811,6623,6399,6383,6351,6055,5863,5403,4767,4575,4335,3823,3739,3355,3327,2879]
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → n % 8192 ∈ L → (0x37aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b60777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d77631abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fbaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadadf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebb6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaacfaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558db1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0ab3577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d746d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b163fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebabb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbc55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → (∀ s ≤ t, n ≤ collatzStep^[s] n) → let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e → 79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

/-- Surviving classes mod `2,097,152` (`2^21`), block 2 (`21` of `93` mod-`8192` classes). -/
def H2 : Prop :=
  let L : List ℕ := [2791,2043,1791,1695,1639,1503,1407,1279,767,751,743,667,283,7423,6887,5887,5791,4863,4847,4763,3839]
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → n % 8192 ∈ L → (0xbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbfffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7777fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9bff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcff7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9bfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffd19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddffb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63ebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637afa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6ae5b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df51b19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14d2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec6f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d5563b1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0ab36f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f61576c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756fa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6ae : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → (∀ s ≤ t, n ≤ collatzStep^[s] n) → let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e → 79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

/-- Surviving classes mod `2,097,152` (`2^21`), block 3 (`21` of `93` mod-`8192` classes). -/
def H3 : Prop :=
  let L : List ℕ := [3311,2527,2287,1307,1263,8187,7999,7919,7835,7783,7647,7551,7451,7163,6975,6759,6527,6427,6139,5735,5599]
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → n % 8192 ∈ L → (0x26282026062800282e08262e202800262e282620262820282e2006262e28062801417100313171403141314101303140014170413171014001317141310131410314131410130314001417041317101400131714131013141014171003131714098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a0282e08262e202800262e282620262820282e2006262e28062826282026062800098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a000262e282620262820282e2006262e28062826282026062800282e08262e20282098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a01800c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c42e282620262820282e2006262e28062826282026062800282e08262e202800264050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a314131410130314001417041317101400131714131013141014171003131714082e2006262e28062826282026062800282e08262e202800262e2826202628202f7dddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffd75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3fffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcfffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf9fffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebf : ℕ).testBit (L.idxOf (n % 8192) * 256 + n / 8192 % 256) = true → (∀ s ≤ t, n ≤ collatzStep^[s] n) → let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e → 79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

/-- Surviving classes mod `1,048,576` (`2^20`), block 4 (`30` of `93` mod-`8192` classes). -/
def H4 : Prop :=
  let L : List ℕ := [5503,5375,5311,4839,4379,4351,4303,4287,4007,3815,3743,3279,3263,2983,2815,2799,2719,2715,2303,2255,1959,1775,1767,1691,831,671,479,239,7935,5359]
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → n % 8192 ∈ L → (0xffffefffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffc5040505c504c5c5c500c5c5c504c4c49898a080a0b8a098b8b8a018b8b8a098413131314101417141317171403171712e28262e2e28062e2e2826262628202810141714131717140317171413131314c5c500c5c5c504c4c4c5040505c504c58262e2e28062e2e282626262820282e2714131313141014171413171714031710a0b8a098b8b8a018b8b8a0989898a08262e2e28062e2e282626262820282e28717141313131410141714131717140312e2e28062e2e282626262820282e282626262820282e28262e2e28062e2e28268b8b8a0989898a080a0b8a098b8b8a01e282626262820282e28262e2e28062e2031717141313131410141714131717141417141317171403171714131313141062820282e28262e2e28062e2e2826262a080a0b8a098b8b8a018b8b8a0989898262e2e28062e2e282626262820282e28062e2e282626262820282e28262e2e2871413131314101417141317171403171c4c5040505c504c5c5c500c5c5c504c440505c504c5c5c500c5c5c504c4c4c508b8b8a0989898a080a0b8a098b8b8a0182e28262e2e28062e2e2826262628202500c5c5c504c4c4c5040505c504c5c5c040505c504c5c5c500c5c5c504c4c4c5 : ℕ).testBit (L.idxOf (n % 8192) * 128 + n / 8192 % 128) = true → (∀ s ≤ t, n ≤ collatzStep^[s] n) → let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e → 79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  rintro ⟨M1, hM1, f1⟩ ⟨M2, hM2, f2⟩ ⟨M3, hM3, f3⟩ ⟨M4, hM4, f4⟩
  refine ⟨max (max M1 M2) (max M3 M4), le_trans hM1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n t hn hG hX _ _ hnon
  dsimp only
  intro ho he ht hlin1 hlin2 hpow1 hpow2
  have hn10 : 10000000000 ≤ n := le_trans hM1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have ht40 : 40 ≤ t := by omega
  have hmem : n % 8192 ∈
      (([191, 207, 239, 255, 283, 383, 479, 615, 667, 671, 743, 751, 767, 831, 935, 1019] : List ℕ).flatMap (fun r0 => (List.range 8).map (fun q => r0 + 1024 * q))).filter
        (fun r => !decide (r ∈ ([191, 207, 255, 383, 615, 935, 1019, 1215, 1231, 1855, 2239, 2331, 2431, 2663, 3067, 3455, 3551, 3687, 3903, 4091, 4479, 4711, 4927, 5031, 5115, 5327, 5787, 5871, 5951, 6335, 6815, 7079, 7375, 7911, 8103] : List ℕ))) := by
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨n % 1024, hG,
      List.mem_map.mpr ⟨n % 8192 / 1024, List.mem_range.mpr (by omega), by omega⟩⟩, ?_⟩
    simp [hX]
  have hmb := List.all_eq_true.mp surv13_part (n % 8192) hmem
  rcases Bool.or_eq_true_iff.mp hmb with h123 | hb3
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | hb2
    · rcases Bool.or_eq_true_iff.mp h12 with hb0 | hb1
      · exact block_run 21 256 rfl (by decide) [7839,7407,7359,6911,6895,6811,6623,6399,6383,6351,6055,5863,5403,4767,4575,4335,3823,3739,3355,3327,2879] 0x37aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b60777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d77631abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fbaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadadf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebb6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaacfaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558db1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0ab3577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d746d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b163fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebabb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbc55636f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d n t hn10 (of_decide_eq_true hb0) hnon ht40 cover_b0
          (fun hm htb => f1 n t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) hm htb hnon ho he ht hlin1 hlin2 hpow1 hpow2)
      · exact block_run 21 256 rfl (by decide) [2791,2043,1791,1695,1639,1503,1407,1279,767,751,743,667,283,7423,6887,5887,5791,4863,4847,4763,3839] 0xbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbfffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7777fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9bff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcff7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9bfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffd19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddffb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63ebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637afa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6ae5b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df51b19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14d2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec6f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d5563b1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0ab36f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f61576c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756fa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6ae n t hn10 (of_decide_eq_true hb1) hnon ht40 cover_b1
          (fun hm htb => f2 n t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) hm htb hnon ho he ht hlin1 hlin2 hpow1 hpow2)
    · exact block_run 21 256 rfl (by decide) [3311,2527,2287,1307,1263,8187,7999,7919,7835,7783,7647,7551,7451,7163,6975,6759,6527,6427,6139,5735,5599] 0x26282026062800282e08262e202800262e282620262820282e2006262e28062801417100313171403141314101303140014170413171014001317141310131410314131410130314001417041317101400131714131013141014171003131714098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a080a0b8801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a0282e08262e202800262e282620262820282e2006262e28062826282026062800098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a000262e282620262820282e2006262e28062826282026062800282e08262e20282098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a0b8a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a01800c4c5c500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c42e282620262820282e2006262e28062826282026062800282e08262e202800264050004c5c504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b8a018a314131410130314001417041317101400131714131013141014171003131714082e2006262e28062826282026062800282e08262e202800262e2826202628202f7dddfcffdd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffd75fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3fffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcffdd7ffffdfdddfffffdfffcfffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf9fffefeeefffffefffe7ff6befa7ffeaffffffe6dfe3ffebe7fefbeeefe7feebf n t hn10 (of_decide_eq_true hb2) hnon ht40 cover_b2
        (fun hm htb => f3 n t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) hm htb hnon ho he ht hlin1 hlin2 hpow1 hpow2)
  · exact block_run 20 128 rfl (by decide) [5503,5375,5311,4839,4379,4351,4303,4287,4007,3815,3743,3279,3263,2983,2815,2799,2719,2715,2303,2255,1959,1775,1767,1691,831,671,479,239,7935,5359] 0xffffefffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffc5040505c504c5c5c500c5c5c504c4c49898a080a0b8a098b8b8a018b8b8a098413131314101417141317171403171712e28262e2e28062e2e2826262628202810141714131717140317171413131314c5c500c5c5c504c4c4c5040505c504c58262e2e28062e2e282626262820282e2714131313141014171413171714031710a0b8a098b8b8a018b8b8a0989898a08262e2e28062e2e282626262820282e28717141313131410141714131717140312e2e28062e2e282626262820282e282626262820282e28262e2e28062e2e28268b8b8a0989898a080a0b8a098b8b8a01e282626262820282e28262e2e28062e2031717141313131410141714131717141417141317171403171714131313141062820282e28262e2e28062e2e2826262a080a0b8a098b8b8a018b8b8a0989898262e2e28062e2e282626262820282e28062e2e282626262820282e28262e2e2871413131314101417141317171403171c4c5040505c504c5c5c500c5c5c504c440505c504c5c5c500c5c5c504c4c4c508b8b8a0989898a080a0b8a098b8b8a0182e28262e2e28062e2e2826262628202500c5c5c504c4c4c5040505c504c5c5c040505c504c5c5c500c5c5c504c4c4c5 n t hn10 (of_decide_eq_true hb3) hnon ht40 cover_b3
      (fun hm htb => f4 n t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) hm htb hnon ho he ht hlin1 hlin2 hpow1 hpow2)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
