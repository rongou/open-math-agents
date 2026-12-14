import OMAReductions.R_oeis_a006884_R1

/-!
Reduction `oeis-a006884.R1.H3.R1` of `oeis-a006884.R1.H3`.

Strengthens `OMA.R_oeis_a006884_R1.H3` (`∀ n, n % 16 = 15 → ∃ k, collatz^[k] n = 1`) by:
1. Verifying all `n < 65536` with `n % 16 = 15` directly inside Lean (`reachOne 340`).
2. Applying a mod-`2^18` (`262144`) Terras return-to-`15 (mod 16)` descent sieve, eliminating
   `1807 / 16384` (`11.029%`) of all residue classes `n ≡ 15 (mod 16)` for
   `n ≥ 65536` via strong induction on `n`.
3. Packing the `14577` surviving mod-`2^18` classes into four `4096`-bit `Nat.testBit`
   masks `H1..H4`.
-/

namespace OMA.R_oeis_a006884_R1_H3_R1

open OMA.S_oeis_a006884

private def reachOne : ℕ → ℕ → Bool
  | 0, x => decide (x = 1)
  | k + 1, x => if x = 1 then true else reachOne k (collatz x)

private lemma reachOne_sound : ∀ k x : ℕ, reachOne k x = true → ∃ m : ℕ, collatz^[m] x = 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [reachOne, decide_eq_true_eq] at hx
    exact ⟨0, hx⟩
  | succ k ih =>
    intro x hx
    simp only [reachOne] at hx
    split_ifs at hx with h1
    · exact ⟨0, h1⟩
    · obtain ⟨m, hm⟩ := ih (collatz x) hx
      exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma small_check :
    (List.range 4096).all (fun j => reachOne 340 (15 + 16 * j)) = true := by
  decide +kernel

private def terrasRec (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, v, e, o =>
    if e ≤ 14 ∧ 1 ≤ e + o ∧ v % 16 = 15 ∧ 3 ^ o < 2 ^ e ∧
        2 ^ e * v + 3 ^ o * 65536 < 2 ^ e * 65536 + 3 ^ o * r then true
    else if e < 14 then
      if v % 2 = 0 then terrasRec r rem (v / 2) (e + 1) o
      else terrasRec r rem (3 * v + 1) e (o + 1)
    else false

private lemma terrasRec_sound (r Q : ℕ) (_hr : r < 262144) (hn : 65536 ≤ r + 262144 * Q) :
    ∀ rem v e o : ℕ,
      collatz^[e + o] (r + 262144 * Q) = v + 3 ^ o * 2 ^ (18 - e) * Q →
      e ≤ 14 →
      terrasRec r rem v e o = true →
      ∃ m : ℕ, collatz^[m] (r + 262144 * Q) < r + 262144 * Q ∧
        (collatz^[m] (r + 262144 * Q)) % 16 = 15 := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ h
    simp [terrasRec] at h
  | succ rem ih =>
    intro v e o hcol he hrec
    simp only [terrasRec] at hrec
    split_ifs at hrec with hwin he14 hpar
    · rcases hwin with ⟨_, _, hv15, hpow, hlin⟩
      refine ⟨e + o, ?_, ?_⟩
      · have h18 : 2 ^ e * 2 ^ (18 - e) = 262144 := by
          rw [← pow_add, show e + (18 - e) = 18 by omega]
          norm_num
        have heq1 : 2 ^ e * collatz^[e + o] (r + 262144 * Q) =
            2 ^ e * v + 3 ^ o * (262144 * Q) := by
          rw [hcol, mul_add]
          congr 1
          calc 2 ^ e * (3 ^ o * 2 ^ (18 - e) * Q)
              = 3 ^ o * ((2 ^ e * 2 ^ (18 - e)) * Q) := by ring
            _ = 3 ^ o * (262144 * Q) := by rw [h18]
        have h1 : (2 : ℤ) ^ e * (collatz^[e + o] (r + 262144 * Q)) =
            (2 : ℤ) ^ e * v + 3 ^ o * (262144 * Q) := by exact_mod_cast heq1
        have h2 : (2 : ℤ) ^ e * v + 3 ^ o * 65536 < (2 : ℤ) ^ e * 65536 + 3 ^ o * r := by exact_mod_cast hlin
        have h3 : (3 : ℤ) ^ o < 2 ^ e := by exact_mod_cast hpow
        have h4 : (65536 : ℤ) ≤ r + 262144 * Q := by exact_mod_cast hn
        have hmul : (2 : ℤ) ^ e * 65536 + 3 ^ o * (r + 262144 * Q) ≤
            (2 : ℤ) ^ e * (r + 262144 * Q) + 3 ^ o * 65536 := by nlinarith
        have hlt_mul : (2 : ℤ) ^ e * collatz^[e + o] (r + 262144 * Q) <
            (2 : ℤ) ^ e * ((r : ℤ) + 262144 * Q) := by linarith
        have h2pos : (0 : ℤ) < 2 ^ e := by positivity
        exact_mod_cast lt_of_mul_lt_mul_left hlt_mul h2pos.le
      · have hdvd : 16 ∣ 2 ^ (18 - e) := by
          rw [show 16 = 2 ^ 4 by norm_num]
          exact Nat.pow_dvd_pow 2 (by omega)
        rcases hdvd with ⟨c, hc⟩
        rw [hcol, hc]
        have hmul : v + 3 ^ o * (16 * c) * Q = v + 16 * (3 ^ o * c * Q) := by ring
        rw [hmul, Nat.add_mul_mod_self_left, hv15]
    · have hpow_split : 2 ^ (18 - e) = 2 * 2 ^ (18 - (e + 1)) := by
        rw [← pow_succ', show 18 - (e + 1) + 1 = 18 - e by omega]
      have hv2 : v = 2 * (v / 2) := by omega
      have hev : v + 3 ^ o * 2 ^ (18 - e) * Q = 2 * (v / 2 + 3 ^ o * 2 ^ (18 - (e + 1)) * Q) := by
        conv_lhs => rw [hv2, hpow_split]
        ring
      have hcol_even : (v + 3 ^ o * 2 ^ (18 - e) * Q) % 2 = 0 := by
        rw [hev]
        omega
      have hnext : collatz^[e + 1 + o] (r + 262144 * Q) =
          v / 2 + 3 ^ o * 2 ^ (18 - (e + 1)) * Q := by
        rw [show e + 1 + o = e + o + 1 by omega, Function.iterate_succ_apply', hcol,
          collatz, if_pos hcol_even, hev, Nat.mul_div_right _ (by decide)]
      exact ih (v / 2) (e + 1) o hnext (by omega) hrec
    · have hpow_split : 2 ^ (18 - e) = 2 * 2 ^ (17 - e) := by
        rw [← pow_succ', show 17 - e + 1 = 18 - e by omega]
      have hv2 : v = 2 * (v / 2) + 1 := by omega
      have hodd_eq : v + 3 ^ o * 2 ^ (18 - e) * Q = 2 * (v / 2 + 3 ^ o * 2 ^ (17 - e) * Q) + 1 := by
        conv_lhs => rw [hv2, hpow_split]
        ring
      have hcol_odd : (v + 3 ^ o * 2 ^ (18 - e) * Q) % 2 ≠ 0 := by
        rw [hodd_eq]
        omega
      have hnext : collatz^[e + (o + 1)] (r + 262144 * Q) =
          (3 * v + 1) + 3 ^ (o + 1) * 2 ^ (18 - e) * Q := by
        rw [show e + (o + 1) = e + o + 1 by omega, Function.iterate_succ_apply', hcol,
          collatz, if_neg hcol_odd, pow_succ']
        ring
      exact ih (3 * v + 1) e (o + 1) hnext he hrec

private lemma block_elim (b mask : ℕ)
    (hcov : (List.range 4096).all (fun q =>
      mask.testBit q || terrasRec (15 + 16 * (4096 * b + q)) 30 (15 + 16 * (4096 * b + q)) 0 0) = true)
    (n : ℕ) (hn : 65536 ≤ n) (hn16 : n % 16 = 15) (hb : n / 65536 % 4 = b)
    (hmask : mask.testBit (n / 16 % 4096) = false) :
    ∃ m : ℕ, collatz^[m] n < n ∧ (collatz^[m] n) % 16 = 15 := by
  have hmem : n / 16 % 4096 ∈ List.range 4096 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [List.all_eq_true] at hcov
  have h1 := hcov (n / 16 % 4096) hmem
  simp only [Bool.or_eq_true, hmask, Bool.false_eq_true, false_or] at h1
  have hr_eq : n % 262144 = 15 + 16 * (4096 * b + n / 16 % 4096) := by
    omega
  have hr_lt : n % 262144 < 262144 := Nat.mod_lt _ (by decide)
  have hn_eq : n % 262144 + 262144 * (n / 262144) = n := by omega
  rw [← hn_eq]
  apply terrasRec_sound (n % 262144) (n / 262144) hr_lt (by omega) 30 (n % 262144) 0 0
  · simp [hn_eq]
  · decide
  · rw [hr_eq]; exact h1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cov0 : (List.range 4096).all (fun q =>
    (0xcffffffffbffffdffffffadefffefbdefefbfbf7fbffffefbdfffefffecdff7efbe6dfeefbdfffdfedfbdefefbfefbfffffff7edfff9dff6effffecfffaefefffefeffffffbfdfdfefdfdefefbfffbffeaffff9ffffffffeb8dffaffffcdffefdfdfffeffbdfffcfffeffef2fffcfbfffffeffefffbffeffffffdefeeeedfffffbffffeffedcfedfffbffecefffffbfffefffbb6fffefff7fbbffadfff8ffffffe4fdffffbfffbdffbfbfefefffefbffeffdffafffdffbeeeffffaffffeff6feffdfdff7ffefffdfff9ffefeffbef3fffaffdffffefffffffff7fef6ffcfffeffffbfefffbfdffdfffffdaeefefcfbfffffaffefffbffffbffeefefffecff7ffefffdfd7ffefffdbfefefedeffdffbfef8fffbf7ffbfeefffffffefffbcfffffdfefdff7fb8fffdefffafef6fb7edbffbbfffbeffffcfffaeffffeefff0ffeffeffffafeffffffdfffdffefceffbfbfffacfffdffffffff7fefffadfef8fffefeaffffffdbffffdfffeefefeff7cdaefbfdefbefffbdefefffdffeeffeef7fffffb8fffffffefedffffffed6fefffbffaefdfbf6fffdfffffffffeeeffcefbdfffcfdfffdbffffdffbfbfefcfffafadfffefffcffffff7aeeafffefffbeffefffffffffffffdffdeffdffeeefffffafffaffbffffefffeefeffbfef7ffcffbcfffffffdffbffffdfeeffdefefffcfbfbdff2ffeefebffffffffefefffeefffff : ℕ).testBit q ||
      terrasRec (15 + 16 * (4096 * 0 + q)) 30 (15 + 16 * (4096 * 0 + q)) 0 0) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cov1 : (List.range 4096).all (fun q =>
    (0xcfffffffffffffdfffdffedefffdfbfefefffbe7fbdfffffffeffeffffcdffffefeedfeefb5fffd7fddbfedefbfefbeadef7ffeffffdfef6effafec7ffaefefffeffffbfeffedfdfffdffafefffffbffbaf7ff9ffffdfffffadffaefffcfffeffffffffffb7fffc7fdeffed6fffcfbfffefeffeffbbffffffffdcefefeeffffffffffffffefefedffdfffedefffffaeffefffbf6bfffffdfffbffeffffcfffffffcbdffffafedfcffbebfefefefefbfdffdfffe7ffcffbeeeffffeffffeffefefbfffff7ffefffdfffcffcfeffbff3fffaffdeffbeffffdfffbffef7fbcfffeefffffefffbfffededfffdafefffcfbffeffaffefffbfffffffaafef7feefffffefdfffffffffefdbfffefcdeffdff3fefeffdaf7ffffeafffffffeffffcfffe7bfefdffffb9dffdffffbfeeefbfef3ffbffedfeffbfcfffeefffdeadff2bfeefffeffbffffffefdbffdffefcffdbfbfffacbffdffff6fffffefefaffeecefeeffbfffffffbffdfdbffeffefeffdcfaeff7feffefff9ffffffffffebdfe6bffffffebfbffffbefedffffffedef8fffbffeefcfbf6fffffffeffffdeffff4fffffffcfdbfffbfffedffbfbfafeffeefbdff7ffffefffffffeeeffffeffebeffefffffffffffffdffcefbdbfee6fffffbfffafffffffedffbfffffbfef7ffcfff6ffff7ffdffaffffdfeeffdefeffacfbdffff0ffefffbffffffffefefffeefefff : ℕ).testBit q ||
      terrasRec (15 + 16 * (4096 * 1 + q)) 30 (15 + 16 * (4096 * 1 + q)) 0 0) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cov2 : (List.range 4096).all (fun q =>
    (0xcffffffffbffffdffffbfadefffefbdefefffbf7fbffffffbdfffeffffcdfffeffeedfeefbdfffdbfdfbfefefbdefbfffffff7edfef9dff6effffecfffaeeeffdefffffffbffdfdfefdfdefefffffbfffaffff9ffffffffffacffaffff4fffefdffefbfffbffffcfffeffef2fffcfbfefffef7edffbbdff7fbffdedefeadfffffaffffeffedefedfffbffedefffffbfffefffbf6fffefff7ffbffedfff8ffffffe4fdfdffbfffbdffafbfefafffefbffefffffafffdffbeeeffffafeffeff6feffdfdff7ffefffdfffdffefeffbff3cffaffdffffefffffffff7fef6ffcfffefff7ffefefbfcfbdfffffdaeefffcfbfffffaffefffbffffbffeefefffecfffffefffffdfffffffdbeefededeffdffbfefcfffbf7ffbfeeffffd7feffffcfffffffefdef7fb8fffdffffafefefb7edbffbbfffbeffffcfffeeffffeefff2dfefffffffaeeffdfffdfffdffefceffbfbfff8cfffdfffbfeffffefffaffefcfffefebffffffdbffffdfffeffefefffcfaeffffeffafffbfefffffdffafffeef7fffffb8fffffffefedffffffed4eefbfbffaecdfbd6fefdfffffefffeefffcffbdfffcfdffffbffffdffbfbfefcfffafbdfffefffcffffff7aeeaeffefffbef7effffbdfffffffdffdeffdefeeefffffafefafebffefeffffefeffbdef7ffcfffefffffffd7fbefffdfeeffdefefffcfbfbdbf2ffeefebff7bffffefefffeefffff : ℕ).testBit q ||
      terrasRec (15 + 16 * (4096 * 2 + q)) 30 (15 + 16 * (4096 * 2 + q)) 0 0) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cov3 : (List.range 4096).all (fun q =>
    (0xcffffeffffffffdffbfffedefffdfbfefeffbbe7fbffffffefeafef7ffcdffffffeedfeefb5fffd7fddbfedefbbefbfefeffffeffffdeef6effbfec7ffaefefffefbffbfefffdfdfffdffefefefdfbfffaf7ff8ffbfffffffadffaffffcfffeffffffffffbffffcfffeffef4fff8fbffffeeffcffbbffffffefdcefefaefffffffffffbfeefedecefdfffedefffffbeffefffbf6bfffffdfffbffeffffcfffffffcbdffffbfedfdffbfbfefefefefbfdffdfffe6ffcffbeeeffdeeffffeffefefffffff7feeffedfffcffcfeffbff3fffaffdefffefffffffffffef7fbcfffeffffffefffbfffededfdfdafefffcfbfdfffaffe7ffaffbffffaefefffeeefffeefffffffffffefdbfffefedeffdffbfefef7fbf7ffffeafffffffeffffcffff7bfefdffffb9fffdfdffbfefefbfef3ffbffbdfeffffcfffeeffffeadfe2bfeefffeffbdfffffffdffcdffefcfffbfbfffacbffdffff7fffffefefaffeecefee7bbfffffffbbfffdbfbeffefefbdcfaeff7feffefffbefffefffffefffeeffffffffbfffeffbefedfffeffedef8bffbffeefcfbf6fff7fffeffffdeffef4ffeffffcfdbfffbffffdffbfbfefeffeefbdfffffffefffffffeeef9ffeffebeffefffffffffffffdffcefbdbfeeefdfffbfffafdfffffedffffffffbfef7ffcfff6ffff7ffdffaffffdfeeffdefeffbcf3fffff0dfefffbffffffffefefffeefefef : ℕ).testBit q ||
      terrasRec (15 + 16 * (4096 * 3 + q)) 30 (15 + 16 * (4096 * 3 + q)) 0 0) = true := by
  decide +kernel

def H1 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → n % 16 = 15 → n / 65536 % 4 = 0 →
    (0xcffffffffbffffdffffffadefffefbdefefbfbf7fbffffefbdfffefffecdff7efbe6dfeefbdfffdfedfbdefefbfefbfffffff7edfff9dff6effffecfffaefefffefeffffffbfdfdfefdfdefefbfffbffeaffff9ffffffffeb8dffaffffcdffefdfdfffeffbdfffcfffeffef2fffcfbfffffeffefffbffeffffffdefeeeedfffffbffffeffedcfedfffbffecefffffbfffefffbb6fffefff7fbbffadfff8ffffffe4fdffffbfffbdffbfbfefefffefbffeffdffafffdffbeeeffffaffffeff6feffdfdff7ffefffdfff9ffefeffbef3fffaffdffffefffffffff7fef6ffcfffeffffbfefffbfdffdfffffdaeefefcfbfffffaffefffbffffbffeefefffecff7ffefffdfd7ffefffdbfefefedeffdffbfef8fffbf7ffbfeefffffffefffbcfffffdfefdff7fb8fffdefffafef6fb7edbffbbfffbeffffcfffaeffffeefff0ffeffeffffafeffffffdfffdffefceffbfbfffacfffdffffffff7fefffadfef8fffefeaffffffdbffffdfffeefefeff7cdaefbfdefbefffbdefefffdffeeffeef7fffffb8fffffffefedffffffed6fefffbffaefdfbf6fffdfffffffffeeeffcefbdfffcfdfffdbffffdffbfbfefcfffafadfffefffcffffff7aeeafffefffbeffefffffffffffffdffdeffdffeeefffffafffaffbffffefffeefeffbfef7ffcffbcfffffffdffbffffdfeeffdefefffcfbfbdff2ffeefebffffffffefefffeefffff : ℕ).testBit (n / 16 % 4096) = true → ∃ k : ℕ, collatz^[k] n = 1

def H2 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → n % 16 = 15 → n / 65536 % 4 = 1 →
    (0xcfffffffffffffdfffdffedefffdfbfefefffbe7fbdfffffffeffeffffcdffffefeedfeefb5fffd7fddbfedefbfefbeadef7ffeffffdfef6effafec7ffaefefffeffffbfeffedfdfffdffafefffffbffbaf7ff9ffffdfffffadffaefffcfffeffffffffffb7fffc7fdeffed6fffcfbfffefeffeffbbffffffffdcefefeeffffffffffffffefefedffdfffedefffffaeffefffbf6bfffffdfffbffeffffcfffffffcbdffffafedfcffbebfefefefefbfdffdfffe7ffcffbeeeffffeffffeffefefbfffff7ffefffdfffcffcfeffbff3fffaffdeffbeffffdfffbffef7fbcfffeefffffefffbfffededfffdafefffcfbffeffaffefffbfffffffaafef7feefffffefdfffffffffefdbfffefcdeffdff3fefeffdaf7ffffeafffffffeffffcfffe7bfefdffffb9dffdffffbfeeefbfef3ffbffedfeffbfcfffeefffdeadff2bfeefffeffbffffffefdbffdffefcffdbfbfffacbffdffff6fffffefefaffeecefeeffbfffffffbffdfdbffeffefeffdcfaeff7feffefff9ffffffffffebdfe6bffffffebfbffffbefedffffffedef8fffbffeefcfbf6fffffffeffffdeffff4fffffffcfdbfffbfffedffbfbfafeffeefbdff7ffffefffffffeeeffffeffebeffefffffffffffffdffcefbdbfee6fffffbfffafffffffedffbfffffbfef7ffcfff6ffff7ffdffaffffdfeeffdefeffacfbdffff0ffefffbffffffffefefffeefefff : ℕ).testBit (n / 16 % 4096) = true → ∃ k : ℕ, collatz^[k] n = 1

def H3 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → n % 16 = 15 → n / 65536 % 4 = 2 →
    (0xcffffffffbffffdffffbfadefffefbdefefffbf7fbffffffbdfffeffffcdfffeffeedfeefbdfffdbfdfbfefefbdefbfffffff7edfef9dff6effffecfffaeeeffdefffffffbffdfdfefdfdefefffffbfffaffff9ffffffffffacffaffff4fffefdffefbfffbffffcfffeffef2fffcfbfefffef7edffbbdff7fbffdedefeadfffffaffffeffedefedfffbffedefffffbfffefffbf6fffefff7ffbffedfff8ffffffe4fdfdffbfffbdffafbfefafffefbffefffffafffdffbeeeffffafeffeff6feffdfdff7ffefffdfffdffefeffbff3cffaffdffffefffffffff7fef6ffcfffefff7ffefefbfcfbdfffffdaeefffcfbfffffaffefffbffffbffeefefffecfffffefffffdfffffffdbeefededeffdffbfefcfffbf7ffbfeeffffd7feffffcfffffffefdef7fb8fffdffffafefefb7edbffbbfffbeffffcfffeeffffeefff2dfefffffffaeeffdfffdfffdffefceffbfbfff8cfffdfffbfeffffefffaffefcfffefebffffffdbffffdfffeffefefffcfaeffffeffafffbfefffffdffafffeef7fffffb8fffffffefedffffffed4eefbfbffaecdfbd6fefdfffffefffeefffcffbdfffcfdffffbffffdffbfbfefcfffafbdfffefffcffffff7aeeaeffefffbef7effffbdfffffffdffdeffdefeeefffffafefafebffefeffffefeffbdef7ffcfffefffffffd7fbefffdfeeffdefefffcfbfbdbf2ffeefebff7bffffefefffeefffff : ℕ).testBit (n / 16 % 4096) = true → ∃ k : ℕ, collatz^[k] n = 1

def H4 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → n % 16 = 15 → n / 65536 % 4 = 3 →
    (0xcffffeffffffffdffbfffedefffdfbfefeffbbe7fbffffffefeafef7ffcdffffffeedfeefb5fffd7fddbfedefbbefbfefeffffeffffdeef6effbfec7ffaefefffefbffbfefffdfdfffdffefefefdfbfffaf7ff8ffbfffffffadffaffffcfffeffffffffffbffffcfffeffef4fff8fbffffeeffcffbbffffffefdcefefaefffffffffffbfeefedecefdfffedefffffbeffefffbf6bfffffdfffbffeffffcfffffffcbdffffbfedfdffbfbfefefefefbfdffdfffe6ffcffbeeeffdeeffffeffefefffffff7feeffedfffcffcfeffbff3fffaffdefffefffffffffffef7fbcfffeffffffefffbfffededfdfdafefffcfbfdfffaffe7ffaffbffffaefefffeeefffeefffffffffffefdbfffefedeffdffbfefef7fbf7ffffeafffffffeffffcffff7bfefdffffb9fffdfdffbfefefbfef3ffbffbdfeffffcfffeeffffeadfe2bfeefffeffbdfffffffdffcdffefcfffbfbfffacbffdffff7fffffefefaffeecefee7bbfffffffbbfffdbfbeffefefbdcfaeff7feffefffbefffefffffefffeeffffffffbfffeffbefedfffeffedef8bffbffeefcfbf6fff7fffeffffdeffef4ffeffffcfdbfffbffffdffbfbfefeffeefbdfffffffefffffffeeef9ffeffebeffefffffffffffffdffcefbdbfeeefdfffbfffafdfffffedffffffffbfef7ffcfff6ffff7ffdffaffffdfeeffdefeffbcf3fffff0dfefffbffffffffefefffeefefef : ℕ).testBit (n / 16 % 4096) = true → ∃ k : ℕ, collatz^[k] n = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006884_R1.H3 := by
  intro h1 h2 h3 h4 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall : n < 65536
    · have hmem : n / 16 ∈ List.range 4096 := List.mem_range.mpr (by omega)
      have hsc := small_check
      rw [List.all_eq_true] at hsc
      have hok := hsc (n / 16) hmem
      rw [show 15 + 16 * (n / 16) = n by omega] at hok
      exact reachOne_sound 340 n hok
    · have hn65 : 65536 ≤ n := by omega
      have hdesc : (∃ m : ℕ, collatz^[m] n < n ∧ (collatz^[m] n) % 16 = 15) →
          ∃ k : ℕ, collatz^[k] n = 1 := by
        rintro ⟨m, hm_lt, hm16⟩
        obtain ⟨k, hk⟩ := ih (collatz^[m] n) hm_lt hm16
        exact ⟨k + m, by rw [Function.iterate_add_apply, hk]⟩
      rcases (by omega : n / 65536 % 4 = 0 ∨ n / 65536 % 4 = 1 ∨
          n / 65536 % 4 = 2 ∨ n / 65536 % 4 = 3) with hb | hb | hb | hb
      · cases hbit : (0xcffffffffbffffdffffffadefffefbdefefbfbf7fbffffefbdfffefffecdff7efbe6dfeefbdfffdfedfbdefefbfefbfffffff7edfff9dff6effffecfffaefefffefeffffffbfdfdfefdfdefefbfffbffeaffff9ffffffffeb8dffaffffcdffefdfdfffeffbdfffcfffeffef2fffcfbfffffeffefffbffeffffffdefeeeedfffffbffffeffedcfedfffbffecefffffbfffefffbb6fffefff7fbbffadfff8ffffffe4fdffffbfffbdffbfbfefefffefbffeffdffafffdffbeeeffffaffffeff6feffdfdff7ffefffdfff9ffefeffbef3fffaffdffffefffffffff7fef6ffcfffeffffbfefffbfdffdfffffdaeefefcfbfffffaffefffbffffbffeefefffecff7ffefffdfd7ffefffdbfefefedeffdffbfef8fffbf7ffbfeefffffffefffbcfffffdfefdff7fb8fffdefffafef6fb7edbffbbfffbeffffcfffaeffffeefff0ffeffeffffafeffffffdfffdffefceffbfbfffacfffdffffffff7fefffadfef8fffefeaffffffdbffffdfffeefefeff7cdaefbfdefbefffbdefefffdffeeffeef7fffffb8fffffffefedffffffed6fefffbffaefdfbf6fffdfffffffffeeeffcefbdfffcfdfffdbffffdffbfbfefcfffafadfffefffcffffff7aeeafffefffbeffefffffffffffffdffdeffdffeeefffffafffaffbffffefffeefeffbfef7ffcffbcfffffffdffbffffdfeeffdefefffcfbfbdff2ffeefebffffffffefefffeefffff : ℕ).testBit (n / 16 % 4096)
        · exact hdesc (block_elim 0 0xcffffffffbffffdffffffadefffefbdefefbfbf7fbffffefbdfffefffecdff7efbe6dfeefbdfffdfedfbdefefbfefbfffffff7edfff9dff6effffecfffaefefffefeffffffbfdfdfefdfdefefbfffbffeaffff9ffffffffeb8dffaffffcdffefdfdfffeffbdfffcfffeffef2fffcfbfffffeffefffbffeffffffdefeeeedfffffbffffeffedcfedfffbffecefffffbfffefffbb6fffefff7fbbffadfff8ffffffe4fdffffbfffbdffbfbfefefffefbffeffdffafffdffbeeeffffaffffeff6feffdfdff7ffefffdfff9ffefeffbef3fffaffdffffefffffffff7fef6ffcfffeffffbfefffbfdffdfffffdaeefefcfbfffffaffefffbffffbffeefefffecff7ffefffdfd7ffefffdbfefefedeffdffbfef8fffbf7ffbfeefffffffefffbcfffffdfefdff7fb8fffdefffafef6fb7edbffbbfffbeffffcfffaeffffeefff0ffeffeffffafeffffffdfffdffefceffbfbfffacfffdffffffff7fefffadfef8fffefeaffffffdbffffdfffeefefeff7cdaefbfdefbefffbdefefffdffeeffeef7fffffb8fffffffefedffffffed6fefffbffaefdfbf6fffdfffffffffeeeffcefbdfffcfdfffdbffffdffbfbfefcfffafadfffefffcffffff7aeeafffefffbeffefffffffffffffdffdeffdffeeefffffafffaffbffffefffeefeffbfef7ffcffbcfffffffdffbffffdfeeffdefefffcfbfbdff2ffeefebffffffffefefffeefffff cov0 n hn65 hn hb hbit)
        · exact h1 n hn65 hn hb hbit
      · cases hbit : (0xcfffffffffffffdfffdffedefffdfbfefefffbe7fbdfffffffeffeffffcdffffefeedfeefb5fffd7fddbfedefbfefbeadef7ffeffffdfef6effafec7ffaefefffeffffbfeffedfdfffdffafefffffbffbaf7ff9ffffdfffffadffaefffcfffeffffffffffb7fffc7fdeffed6fffcfbfffefeffeffbbffffffffdcefefeeffffffffffffffefefedffdfffedefffffaeffefffbf6bfffffdfffbffeffffcfffffffcbdffffafedfcffbebfefefefefbfdffdfffe7ffcffbeeeffffeffffeffefefbfffff7ffefffdfffcffcfeffbff3fffaffdeffbeffffdfffbffef7fbcfffeefffffefffbfffededfffdafefffcfbffeffaffefffbfffffffaafef7feefffffefdfffffffffefdbfffefcdeffdff3fefeffdaf7ffffeafffffffeffffcfffe7bfefdffffb9dffdffffbfeeefbfef3ffbffedfeffbfcfffeefffdeadff2bfeefffeffbffffffefdbffdffefcffdbfbfffacbffdffff6fffffefefaffeecefeeffbfffffffbffdfdbffeffefeffdcfaeff7feffefff9ffffffffffebdfe6bffffffebfbffffbefedffffffedef8fffbffeefcfbf6fffffffeffffdeffff4fffffffcfdbfffbfffedffbfbfafeffeefbdff7ffffefffffffeeeffffeffebeffefffffffffffffdffcefbdbfee6fffffbfffafffffffedffbfffffbfef7ffcfff6ffff7ffdffaffffdfeeffdefeffacfbdffff0ffefffbffffffffefefffeefefff : ℕ).testBit (n / 16 % 4096)
        · exact hdesc (block_elim 1 0xcfffffffffffffdfffdffedefffdfbfefefffbe7fbdfffffffeffeffffcdffffefeedfeefb5fffd7fddbfedefbfefbeadef7ffeffffdfef6effafec7ffaefefffeffffbfeffedfdfffdffafefffffbffbaf7ff9ffffdfffffadffaefffcfffeffffffffffb7fffc7fdeffed6fffcfbfffefeffeffbbffffffffdcefefeeffffffffffffffefefedffdfffedefffffaeffefffbf6bfffffdfffbffeffffcfffffffcbdffffafedfcffbebfefefefefbfdffdfffe7ffcffbeeeffffeffffeffefefbfffff7ffefffdfffcffcfeffbff3fffaffdeffbeffffdfffbffef7fbcfffeefffffefffbfffededfffdafefffcfbffeffaffefffbfffffffaafef7feefffffefdfffffffffefdbfffefcdeffdff3fefeffdaf7ffffeafffffffeffffcfffe7bfefdffffb9dffdffffbfeeefbfef3ffbffedfeffbfcfffeefffdeadff2bfeefffeffbffffffefdbffdffefcffdbfbfffacbffdffff6fffffefefaffeecefeeffbfffffffbffdfdbffeffefeffdcfaeff7feffefff9ffffffffffebdfe6bffffffebfbffffbefedffffffedef8fffbffeefcfbf6fffffffeffffdeffff4fffffffcfdbfffbfffedffbfbfafeffeefbdff7ffffefffffffeeeffffeffebeffefffffffffffffdffcefbdbfee6fffffbfffafffffffedffbfffffbfef7ffcfff6ffff7ffdffaffffdfeeffdefeffacfbdffff0ffefffbffffffffefefffeefefff cov1 n hn65 hn hb hbit)
        · exact h2 n hn65 hn hb hbit
      · cases hbit : (0xcffffffffbffffdffffbfadefffefbdefefffbf7fbffffffbdfffeffffcdfffeffeedfeefbdfffdbfdfbfefefbdefbfffffff7edfef9dff6effffecfffaeeeffdefffffffbffdfdfefdfdefefffffbfffaffff9ffffffffffacffaffff4fffefdffefbfffbffffcfffeffef2fffcfbfefffef7edffbbdff7fbffdedefeadfffffaffffeffedefedfffbffedefffffbfffefffbf6fffefff7ffbffedfff8ffffffe4fdfdffbfffbdffafbfefafffefbffefffffafffdffbeeeffffafeffeff6feffdfdff7ffefffdfffdffefeffbff3cffaffdffffefffffffff7fef6ffcfffefff7ffefefbfcfbdfffffdaeefffcfbfffffaffefffbffffbffeefefffecfffffefffffdfffffffdbeefededeffdffbfefcfffbf7ffbfeeffffd7feffffcfffffffefdef7fb8fffdffffafefefb7edbffbbfffbeffffcfffeeffffeefff2dfefffffffaeeffdfffdfffdffefceffbfbfff8cfffdfffbfeffffefffaffefcfffefebffffffdbffffdfffeffefefffcfaeffffeffafffbfefffffdffafffeef7fffffb8fffffffefedffffffed4eefbfbffaecdfbd6fefdfffffefffeefffcffbdfffcfdffffbffffdffbfbfefcfffafbdfffefffcffffff7aeeaeffefffbef7effffbdfffffffdffdeffdefeeefffffafefafebffefeffffefeffbdef7ffcfffefffffffd7fbefffdfeeffdefefffcfbfbdbf2ffeefebff7bffffefefffeefffff : ℕ).testBit (n / 16 % 4096)
        · exact hdesc (block_elim 2 0xcffffffffbffffdffffbfadefffefbdefefffbf7fbffffffbdfffeffffcdfffeffeedfeefbdfffdbfdfbfefefbdefbfffffff7edfef9dff6effffecfffaeeeffdefffffffbffdfdfefdfdefefffffbfffaffff9ffffffffffacffaffff4fffefdffefbfffbffffcfffeffef2fffcfbfefffef7edffbbdff7fbffdedefeadfffffaffffeffedefedfffbffedefffffbfffefffbf6fffefff7ffbffedfff8ffffffe4fdfdffbfffbdffafbfefafffefbffefffffafffdffbeeeffffafeffeff6feffdfdff7ffefffdfffdffefeffbff3cffaffdffffefffffffff7fef6ffcfffefff7ffefefbfcfbdfffffdaeefffcfbfffffaffefffbffffbffeefefffecfffffefffffdfffffffdbeefededeffdffbfefcfffbf7ffbfeeffffd7feffffcfffffffefdef7fb8fffdffffafefefb7edbffbbfffbeffffcfffeeffffeefff2dfefffffffaeeffdfffdfffdffefceffbfbfff8cfffdfffbfeffffefffaffefcfffefebffffffdbffffdfffeffefefffcfaeffffeffafffbfefffffdffafffeef7fffffb8fffffffefedffffffed4eefbfbffaecdfbd6fefdfffffefffeefffcffbdfffcfdffffbffffdffbfbfefcfffafbdfffefffcffffff7aeeaeffefffbef7effffbdfffffffdffdeffdefeeefffffafefafebffefeffffefeffbdef7ffcfffefffffffd7fbefffdfeeffdefefffcfbfbdbf2ffeefebff7bffffefefffeefffff cov2 n hn65 hn hb hbit)
        · exact h3 n hn65 hn hb hbit
      · cases hbit : (0xcffffeffffffffdffbfffedefffdfbfefeffbbe7fbffffffefeafef7ffcdffffffeedfeefb5fffd7fddbfedefbbefbfefeffffeffffdeef6effbfec7ffaefefffefbffbfefffdfdfffdffefefefdfbfffaf7ff8ffbfffffffadffaffffcfffeffffffffffbffffcfffeffef4fff8fbffffeeffcffbbffffffefdcefefaefffffffffffbfeefedecefdfffedefffffbeffefffbf6bfffffdfffbffeffffcfffffffcbdffffbfedfdffbfbfefefefefbfdffdfffe6ffcffbeeeffdeeffffeffefefffffff7feeffedfffcffcfeffbff3fffaffdefffefffffffffffef7fbcfffeffffffefffbfffededfdfdafefffcfbfdfffaffe7ffaffbffffaefefffeeefffeefffffffffffefdbfffefedeffdffbfefef7fbf7ffffeafffffffeffffcffff7bfefdffffb9fffdfdffbfefefbfef3ffbffbdfeffffcfffeeffffeadfe2bfeefffeffbdfffffffdffcdffefcfffbfbfffacbffdffff7fffffefefaffeecefee7bbfffffffbbfffdbfbeffefefbdcfaeff7feffefffbefffefffffefffeeffffffffbfffeffbefedfffeffedef8bffbffeefcfbf6fff7fffeffffdeffef4ffeffffcfdbfffbffffdffbfbfefeffeefbdfffffffefffffffeeef9ffeffebeffefffffffffffffdffcefbdbfeeefdfffbfffafdfffffedffffffffbfef7ffcfff6ffff7ffdffaffffdfeeffdefeffbcf3fffff0dfefffbffffffffefefffeefefef : ℕ).testBit (n / 16 % 4096)
        · exact hdesc (block_elim 3 0xcffffeffffffffdffbfffedefffdfbfefeffbbe7fbffffffefeafef7ffcdffffffeedfeefb5fffd7fddbfedefbbefbfefeffffeffffdeef6effbfec7ffaefefffefbffbfefffdfdfffdffefefefdfbfffaf7ff8ffbfffffffadffaffffcfffeffffffffffbffffcfffeffef4fff8fbffffeeffcffbbffffffefdcefefaefffffffffffbfeefedecefdfffedefffffbeffefffbf6bfffffdfffbffeffffcfffffffcbdffffbfedfdffbfbfefefefefbfdffdfffe6ffcffbeeeffdeeffffeffefefffffff7feeffedfffcffcfeffbff3fffaffdefffefffffffffffef7fbcfffeffffffefffbfffededfdfdafefffcfbfdfffaffe7ffaffbffffaefefffeeefffeefffffffffffefdbfffefedeffdffbfefef7fbf7ffffeafffffffeffffcffff7bfefdffffb9fffdfdffbfefefbfef3ffbffbdfeffffcfffeeffffeadfe2bfeefffeffbdfffffffdffcdffefcfffbfbfffacbffdffff7fffffefefaffeecefee7bbfffffffbbfffdbfbeffefefbdcfaeff7feffefffbefffefffffefffeeffffffffbfffeffbefedfffeffedef8bffbffeefcfbf6fff7fffeffffdeffef4ffeffffcfdbfffbffffdffbfbfefeffeefbdfffffffefffffffeeef9ffeffebeffefffffffffffffdffcefbdbfeeefdfffbfffafdfffffedffffffffbfef7ffcfff6ffff7ffdffaffffdfeeffdefeffbcf3fffff0dfefffbffffffffefefffeefefef cov3 n hn65 hn hb hbit)
        · exact h4 n hn65 hn hb hbit

end OMA.R_oeis_a006884_R1_H3_R1
