import OMAReductions.R_oeis_a131629_R2

-- Reduction `oeis-a131629.R2.H2.R2` of step `oeis-a131629.R2.H2`
-- Credit: @MBimrose
--
-- Splits the open tail k > 16000 of OEIS A131629 (3^k contains the digit 3) at
-- KMAX = 200000:
--   H1 : 16000 < k -> k <= 200000 -> 3 in Nat.digits 10 (3^k)   (proved below)
--   H2 : 200000 < k -> 3 in Nat.digits 10 (3^k)                 (the remaining open tail)
--   main : H1 -> H2 -> OMA.R_oeis_a131629_R2.H2
--
-- PROVENANCE. Every definition and lemma below is written for this file. It shares
-- no code with proofs/oeis-a131629.R2.H1.lean (the merged 16-block proof of the
-- range k <= 16000+16*1000): there is no modulus constant, no fuel-recursive digit
-- tester, no binary modular exponentiation and no block decomposition there. Here a
-- mathematical fact does the work instead of an exponentiation routine: with
-- MOD = 10^120 the residue r_k = 3^k % MOD is carried forward by one multiplication
-- per step, Nat.digits membership is decided by Mathlib's own `decide`, and the
-- transfer `3 in digits(r_k) -> 3 in digits(3^k)` is the lemma mem_digits_of_mod
-- (Nat.digits_append_digits: the high part of 3^k only contributes digits to the
-- left of the 120-digit window). This window is sound for every k <= 524389, since
-- the first k > 16000 with no digit 3 among the last 120 decimals of 3^k is
-- k = 524390; KMAX = 200000 is far below that.

namespace OMA.R_oeis_a131629_R2_H2_R2

/-- The 120-digit window: `3 in digits (3^k % MOD)` implies `3 in digits (3^k)`. -/
private def MOD : ℕ := 10 ^ 120

private lemma MOD_pos : 0 < MOD := by unfold MOD; positivity

private lemma three_lt_MOD : 3 < MOD := by unfold MOD; norm_num

/-- `true` iff the decimal expansion of `r` contains the digit 3. -/
private def hasD3 (r : ℕ) : Bool := decide (3 ∈ Nat.digits 10 r)

/-- Scan `n` consecutive residues `r, 3r, 9r, ...` modulo `MOD`. -/
private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, r => hasD3 r && scan n (3 * r % MOD)

private lemma step_res (k : ℕ) : 3 * (3 ^ k % MOD) % MOD = 3 ^ (k + 1) % MOD := by
  have h := Nat.mul_mod 3 (3 ^ k) MOD
  rw [Nat.mod_eq_of_lt three_lt_MOD] at h
  rw [pow_succ, mul_comm (3 ^ k) 3]
  exact h.symm

/-- Trailing 120 digits see every digit occurrence. -/
private lemma mem_digits_of_mod (N : ℕ) (h : 3 ∈ Nat.digits 10 (N % MOD)) :
    3 ∈ Nat.digits 10 N := by
  by_cases hq : N / MOD = 0
  · have hNM : N % MOD = N := by
      have := Nat.div_add_mod N MOD
      rw [hq, Nat.mul_zero, Nat.zero_add] at this
      exact this
    rwa [hNM] at h
  · have hlen : (Nat.digits 10 (N % MOD)).length ≤ 120 := by
      rw [Nat.digits_length_le_iff (b := 10) (by norm_num) (N % MOD)]
      calc N % MOD < MOD := Nat.mod_lt N MOD_pos
        _ = 10 ^ 120 := rfl
    set k := 120 - (Nat.digits 10 (N % MOD)).length with hk
    have hkadd : (Nat.digits 10 (N % MOD)).length + k = 120 := by omega
    have hkey := Nat.digits_append_digits (b := 10) (n := N % MOD) (m := 10 ^ k * (N / MOD)) (by norm_num)
    have hN : N % MOD + 10 ^ ((Nat.digits 10 (N % MOD)).length) * (10 ^ k * (N / MOD)) = N := by
      rw [← mul_assoc, ← pow_add, hkadd, Nat.add_comm]
      exact Nat.div_add_mod N MOD
    rw [hN] at hkey
    have hm : 3 ∈ Nat.digits 10 (N % MOD) ++ Nat.digits 10 (10 ^ k * (N / MOD)) :=
      List.mem_append_left _ h
    exact hkey ▸ hm

/-- Soundness of the residue scan: `base + j` keeps a digit 3 for every `j < n`. -/
private lemma scan_sound : ∀ (n : ℕ) (base : ℕ) (r : ℕ), r = 3 ^ base % MOD →
    scan n r = true → ∀ j, j < n → 3 ∈ Nat.digits 10 (3 ^ (base + j))
  | 0, _, _, _, _, j, hj => by omega
  | n + 1, base, r, hr, hscan, j, hj => by
    have h2 := hscan
    rw [scan, Bool.and_eq_true] at h2
    obtain ⟨hok, hrest⟩ := h2
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa using mem_digits_of_mod (3 ^ base) (hr ▸ of_decide_eq_true hok)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h' := scan_sound n (base + 1) (3 * r % MOD) (by rw [hr, step_res]) hrest j' (by omega)
      have hidx : base + 1 + j' = base + (j' + 1) := by omega
      rwa [hidx] at h'

/-- `(3^8000 % MOD)^i` is `3^(8000*i)` modulo `MOD`. -/
private lemma pow_shift (i : ℕ) : (3 ^ 8000 % MOD) ^ i % MOD = 3 ^ (8000 * i) % MOD := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod, ← pow_add]
    congr 1

/-- `(3^16001 % MOD) * (3^8000 % MOD)^i` is `3^(16001 + 8000*i)` modulo `MOD`. -/
private lemma res_eq (i : ℕ) :
    (3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ i % MOD = 3 ^ (16001 + 8000 * i) % MOD := by
  rw [Nat.mul_mod, Nat.mod_mod, pow_shift i, ← Nat.mul_mod, ← pow_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_0 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 0 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_1 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 1 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_2 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 2 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_3 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 3 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_4 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 4 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_5 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 5 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_6 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 6 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_7 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 7 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_8 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 8 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_9 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 9 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_10 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 10 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_11 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 11 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_12 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 12 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_13 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 13 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_14 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 14 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_15 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 15 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_16 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 16 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_17 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 17 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_18 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 18 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_19 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 19 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_20 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 20 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_21 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 21 % MOD) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma chk_22 : scan 8000 ((3 ^ 16001 % MOD) * (3 ^ 8000 % MOD) ^ 22 % MOD) = true := by rfl

def H1 : Prop := ∀ k : ℕ, 16000 < k → k ≤ 200000 → 3 ∈ Nat.digits 10 (3 ^ k)

def H2 : Prop := ∀ k : ℕ, 200000 < k → 3 ∈ Nat.digits 10 (3 ^ k)

theorem H1_holds : H1 := by
  intro k h16000 hK
  by_cases hb22 : k < 192001
  · by_cases hb21 : k < 184001
    · by_cases hb20 : k < 176001
      · by_cases hb19 : k < 168001
        · by_cases hb18 : k < 160001
          · by_cases hb17 : k < 152001
            · by_cases hb16 : k < 144001
              · by_cases hb15 : k < 136001
                · by_cases hb14 : k < 128001
                  · by_cases hb13 : k < 120001
                    · by_cases hb12 : k < 112001
                      · by_cases hb11 : k < 104001
                        · by_cases hb10 : k < 96001
                          · by_cases hb9 : k < 88001
                            · by_cases hb8 : k < 80001
                              · by_cases hb7 : k < 72001
                                · by_cases hb6 : k < 64001
                                  · by_cases hb5 : k < 56001
                                    · by_cases hb4 : k < 48001
                                      · by_cases hb3 : k < 40001
                                        · by_cases hb2 : k < 32001
                                          · by_cases hb1 : k < 24001
                                            · have hs : scan 8000 (3 ^ (16001 + 8000 * 0) % MOD) = true := by
                                                rw [← res_eq 0]
                                                exact chk_0
                                              have hj : k - (16001 + 8000 * 0) < 8000 := by omega
                                              have h := scan_sound 8000 (16001 + 8000 * 0) (3 ^ (16001 + 8000 * 0) % MOD) rfl hs (k - (16001 + 8000 * 0)) hj
                                              have he : 16001 + 8000 * 0 + (k - (16001 + 8000 * 0)) = k := by omega
                                              rwa [he] at h
                                            · have hs : scan 8000 (3 ^ (16001 + 8000 * 1) % MOD) = true := by
                                                rw [← res_eq 1]
                                                exact chk_1
                                              have hj : k - (16001 + 8000 * 1) < 8000 := by omega
                                              have h := scan_sound 8000 (16001 + 8000 * 1) (3 ^ (16001 + 8000 * 1) % MOD) rfl hs (k - (16001 + 8000 * 1)) hj
                                              have he : 16001 + 8000 * 1 + (k - (16001 + 8000 * 1)) = k := by omega
                                              rwa [he] at h
                                          · have hs : scan 8000 (3 ^ (16001 + 8000 * 2) % MOD) = true := by
                                              rw [← res_eq 2]
                                              exact chk_2
                                            have hj : k - (16001 + 8000 * 2) < 8000 := by omega
                                            have h := scan_sound 8000 (16001 + 8000 * 2) (3 ^ (16001 + 8000 * 2) % MOD) rfl hs (k - (16001 + 8000 * 2)) hj
                                            have he : 16001 + 8000 * 2 + (k - (16001 + 8000 * 2)) = k := by omega
                                            rwa [he] at h
                                        · have hs : scan 8000 (3 ^ (16001 + 8000 * 3) % MOD) = true := by
                                            rw [← res_eq 3]
                                            exact chk_3
                                          have hj : k - (16001 + 8000 * 3) < 8000 := by omega
                                          have h := scan_sound 8000 (16001 + 8000 * 3) (3 ^ (16001 + 8000 * 3) % MOD) rfl hs (k - (16001 + 8000 * 3)) hj
                                          have he : 16001 + 8000 * 3 + (k - (16001 + 8000 * 3)) = k := by omega
                                          rwa [he] at h
                                      · have hs : scan 8000 (3 ^ (16001 + 8000 * 4) % MOD) = true := by
                                          rw [← res_eq 4]
                                          exact chk_4
                                        have hj : k - (16001 + 8000 * 4) < 8000 := by omega
                                        have h := scan_sound 8000 (16001 + 8000 * 4) (3 ^ (16001 + 8000 * 4) % MOD) rfl hs (k - (16001 + 8000 * 4)) hj
                                        have he : 16001 + 8000 * 4 + (k - (16001 + 8000 * 4)) = k := by omega
                                        rwa [he] at h
                                    · have hs : scan 8000 (3 ^ (16001 + 8000 * 5) % MOD) = true := by
                                        rw [← res_eq 5]
                                        exact chk_5
                                      have hj : k - (16001 + 8000 * 5) < 8000 := by omega
                                      have h := scan_sound 8000 (16001 + 8000 * 5) (3 ^ (16001 + 8000 * 5) % MOD) rfl hs (k - (16001 + 8000 * 5)) hj
                                      have he : 16001 + 8000 * 5 + (k - (16001 + 8000 * 5)) = k := by omega
                                      rwa [he] at h
                                  · have hs : scan 8000 (3 ^ (16001 + 8000 * 6) % MOD) = true := by
                                      rw [← res_eq 6]
                                      exact chk_6
                                    have hj : k - (16001 + 8000 * 6) < 8000 := by omega
                                    have h := scan_sound 8000 (16001 + 8000 * 6) (3 ^ (16001 + 8000 * 6) % MOD) rfl hs (k - (16001 + 8000 * 6)) hj
                                    have he : 16001 + 8000 * 6 + (k - (16001 + 8000 * 6)) = k := by omega
                                    rwa [he] at h
                                · have hs : scan 8000 (3 ^ (16001 + 8000 * 7) % MOD) = true := by
                                    rw [← res_eq 7]
                                    exact chk_7
                                  have hj : k - (16001 + 8000 * 7) < 8000 := by omega
                                  have h := scan_sound 8000 (16001 + 8000 * 7) (3 ^ (16001 + 8000 * 7) % MOD) rfl hs (k - (16001 + 8000 * 7)) hj
                                  have he : 16001 + 8000 * 7 + (k - (16001 + 8000 * 7)) = k := by omega
                                  rwa [he] at h
                              · have hs : scan 8000 (3 ^ (16001 + 8000 * 8) % MOD) = true := by
                                  rw [← res_eq 8]
                                  exact chk_8
                                have hj : k - (16001 + 8000 * 8) < 8000 := by omega
                                have h := scan_sound 8000 (16001 + 8000 * 8) (3 ^ (16001 + 8000 * 8) % MOD) rfl hs (k - (16001 + 8000 * 8)) hj
                                have he : 16001 + 8000 * 8 + (k - (16001 + 8000 * 8)) = k := by omega
                                rwa [he] at h
                            · have hs : scan 8000 (3 ^ (16001 + 8000 * 9) % MOD) = true := by
                                rw [← res_eq 9]
                                exact chk_9
                              have hj : k - (16001 + 8000 * 9) < 8000 := by omega
                              have h := scan_sound 8000 (16001 + 8000 * 9) (3 ^ (16001 + 8000 * 9) % MOD) rfl hs (k - (16001 + 8000 * 9)) hj
                              have he : 16001 + 8000 * 9 + (k - (16001 + 8000 * 9)) = k := by omega
                              rwa [he] at h
                          · have hs : scan 8000 (3 ^ (16001 + 8000 * 10) % MOD) = true := by
                              rw [← res_eq 10]
                              exact chk_10
                            have hj : k - (16001 + 8000 * 10) < 8000 := by omega
                            have h := scan_sound 8000 (16001 + 8000 * 10) (3 ^ (16001 + 8000 * 10) % MOD) rfl hs (k - (16001 + 8000 * 10)) hj
                            have he : 16001 + 8000 * 10 + (k - (16001 + 8000 * 10)) = k := by omega
                            rwa [he] at h
                        · have hs : scan 8000 (3 ^ (16001 + 8000 * 11) % MOD) = true := by
                            rw [← res_eq 11]
                            exact chk_11
                          have hj : k - (16001 + 8000 * 11) < 8000 := by omega
                          have h := scan_sound 8000 (16001 + 8000 * 11) (3 ^ (16001 + 8000 * 11) % MOD) rfl hs (k - (16001 + 8000 * 11)) hj
                          have he : 16001 + 8000 * 11 + (k - (16001 + 8000 * 11)) = k := by omega
                          rwa [he] at h
                      · have hs : scan 8000 (3 ^ (16001 + 8000 * 12) % MOD) = true := by
                          rw [← res_eq 12]
                          exact chk_12
                        have hj : k - (16001 + 8000 * 12) < 8000 := by omega
                        have h := scan_sound 8000 (16001 + 8000 * 12) (3 ^ (16001 + 8000 * 12) % MOD) rfl hs (k - (16001 + 8000 * 12)) hj
                        have he : 16001 + 8000 * 12 + (k - (16001 + 8000 * 12)) = k := by omega
                        rwa [he] at h
                    · have hs : scan 8000 (3 ^ (16001 + 8000 * 13) % MOD) = true := by
                        rw [← res_eq 13]
                        exact chk_13
                      have hj : k - (16001 + 8000 * 13) < 8000 := by omega
                      have h := scan_sound 8000 (16001 + 8000 * 13) (3 ^ (16001 + 8000 * 13) % MOD) rfl hs (k - (16001 + 8000 * 13)) hj
                      have he : 16001 + 8000 * 13 + (k - (16001 + 8000 * 13)) = k := by omega
                      rwa [he] at h
                  · have hs : scan 8000 (3 ^ (16001 + 8000 * 14) % MOD) = true := by
                      rw [← res_eq 14]
                      exact chk_14
                    have hj : k - (16001 + 8000 * 14) < 8000 := by omega
                    have h := scan_sound 8000 (16001 + 8000 * 14) (3 ^ (16001 + 8000 * 14) % MOD) rfl hs (k - (16001 + 8000 * 14)) hj
                    have he : 16001 + 8000 * 14 + (k - (16001 + 8000 * 14)) = k := by omega
                    rwa [he] at h
                · have hs : scan 8000 (3 ^ (16001 + 8000 * 15) % MOD) = true := by
                    rw [← res_eq 15]
                    exact chk_15
                  have hj : k - (16001 + 8000 * 15) < 8000 := by omega
                  have h := scan_sound 8000 (16001 + 8000 * 15) (3 ^ (16001 + 8000 * 15) % MOD) rfl hs (k - (16001 + 8000 * 15)) hj
                  have he : 16001 + 8000 * 15 + (k - (16001 + 8000 * 15)) = k := by omega
                  rwa [he] at h
              · have hs : scan 8000 (3 ^ (16001 + 8000 * 16) % MOD) = true := by
                  rw [← res_eq 16]
                  exact chk_16
                have hj : k - (16001 + 8000 * 16) < 8000 := by omega
                have h := scan_sound 8000 (16001 + 8000 * 16) (3 ^ (16001 + 8000 * 16) % MOD) rfl hs (k - (16001 + 8000 * 16)) hj
                have he : 16001 + 8000 * 16 + (k - (16001 + 8000 * 16)) = k := by omega
                rwa [he] at h
            · have hs : scan 8000 (3 ^ (16001 + 8000 * 17) % MOD) = true := by
                rw [← res_eq 17]
                exact chk_17
              have hj : k - (16001 + 8000 * 17) < 8000 := by omega
              have h := scan_sound 8000 (16001 + 8000 * 17) (3 ^ (16001 + 8000 * 17) % MOD) rfl hs (k - (16001 + 8000 * 17)) hj
              have he : 16001 + 8000 * 17 + (k - (16001 + 8000 * 17)) = k := by omega
              rwa [he] at h
          · have hs : scan 8000 (3 ^ (16001 + 8000 * 18) % MOD) = true := by
              rw [← res_eq 18]
              exact chk_18
            have hj : k - (16001 + 8000 * 18) < 8000 := by omega
            have h := scan_sound 8000 (16001 + 8000 * 18) (3 ^ (16001 + 8000 * 18) % MOD) rfl hs (k - (16001 + 8000 * 18)) hj
            have he : 16001 + 8000 * 18 + (k - (16001 + 8000 * 18)) = k := by omega
            rwa [he] at h
        · have hs : scan 8000 (3 ^ (16001 + 8000 * 19) % MOD) = true := by
            rw [← res_eq 19]
            exact chk_19
          have hj : k - (16001 + 8000 * 19) < 8000 := by omega
          have h := scan_sound 8000 (16001 + 8000 * 19) (3 ^ (16001 + 8000 * 19) % MOD) rfl hs (k - (16001 + 8000 * 19)) hj
          have he : 16001 + 8000 * 19 + (k - (16001 + 8000 * 19)) = k := by omega
          rwa [he] at h
      · have hs : scan 8000 (3 ^ (16001 + 8000 * 20) % MOD) = true := by
          rw [← res_eq 20]
          exact chk_20
        have hj : k - (16001 + 8000 * 20) < 8000 := by omega
        have h := scan_sound 8000 (16001 + 8000 * 20) (3 ^ (16001 + 8000 * 20) % MOD) rfl hs (k - (16001 + 8000 * 20)) hj
        have he : 16001 + 8000 * 20 + (k - (16001 + 8000 * 20)) = k := by omega
        rwa [he] at h
    · have hs : scan 8000 (3 ^ (16001 + 8000 * 21) % MOD) = true := by
        rw [← res_eq 21]
        exact chk_21
      have hj : k - (16001 + 8000 * 21) < 8000 := by omega
      have h := scan_sound 8000 (16001 + 8000 * 21) (3 ^ (16001 + 8000 * 21) % MOD) rfl hs (k - (16001 + 8000 * 21)) hj
      have he : 16001 + 8000 * 21 + (k - (16001 + 8000 * 21)) = k := by omega
      rwa [he] at h
  · have hs : scan 8000 (3 ^ (16001 + 8000 * 22) % MOD) = true := by
      rw [← res_eq 22]
      exact chk_22
    have hj : k - (16001 + 8000 * 22) < 8000 := by omega
    have h := scan_sound 8000 (16001 + 8000 * 22) (3 ^ (16001 + 8000 * 22) % MOD) rfl hs (k - (16001 + 8000 * 22)) hj
    have he : 16001 + 8000 * 22 + (k - (16001 + 8000 * 22)) = k := by omega
    rwa [he] at h

theorem main : H1 → H2 → OMA.R_oeis_a131629_R2.H2 := by
  intro h1 h2 k hk
  by_cases h : k ≤ 200000
  · exact h1 k hk h
  · exact h2 k (by omega)

end OMA.R_oeis_a131629_R2_H2_R2
