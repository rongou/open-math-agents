import OMAReductions.R_oeis_a235644_R1

private def noDiv6 (m lo len : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if len == 0 then true
    else if m < lo * lo then true
    else if len == 1 then (m % lo != 0) && (m < (lo + 2) * (lo + 2) || m % (lo + 2) != 0)
    else
      let half := len / 2
      noDiv6 m lo half fuel && noDiv6 m (lo + 6 * half) (len - half) fuel

private theorem noDiv6_sound (m lo len fuel : ℕ) (h : noDiv6 m lo len fuel = true) :
    ∀ k : ℕ, lo ≤ k → k < lo + 6 * len → k * k ≤ m →
      ((k - lo) % 6 = 0 ∨ (k - lo) % 6 = 2) → ¬ k ∣ m := by
  induction fuel generalizing lo len with
  | zero => simp [noDiv6] at h
  | succ fuel ih =>
    intro k hk1 hk2 hksq hpar hdvd
    unfold noDiv6 at h
    split_ifs at h with hlen0 hsq hlen1
    · have : len = 0 := beq_iff_eq.mp hlen0
      omega
    · have : lo * lo ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · have : len = 1 := beq_iff_eq.mp hlen1
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
      rcases (by omega : k = lo ∨ k = lo + 2) with rfl | rfl
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · rcases h.2 with hlt | hmod
        · omega
        · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
    · simp only [Bool.and_eq_true] at h
      have hlen2 : 2 ≤ len := by
        have h0 : len ≠ 0 := fun e => hlen0 (beq_iff_eq.mpr e)
        have h1 : len ≠ 1 := fun e => hlen1 (beq_iff_eq.mpr e)
        omega
      let half := len / 2
      by_cases hlt : k < lo + 6 * half
      · exact ih lo half h.1 k hk1 hlt hksq hpar hdvd
      · have hk1' : lo + 6 * half ≤ k := by omega
        have hk2' : k < (lo + 6 * half) + 6 * (len - half) := by omega
        have hpar' : (k - (lo + 6 * half)) % 6 = 0 ∨ (k - (lo + 6 * half)) % 6 = 2 := by omega
        exact ih (lo + 6 * half) (len - half) h.2 k hk1' hk2' hksq hpar' hdvd

private theorem prime_of_noDiv6 (m : ℕ) (hm2 : 2 < m) (hodd : m % 2 = 1) (hm3 : m % 3 ≠ 0)
    (hmbound : m ≤ 4500000) (h : noDiv6 m 5 354 10 = true) : m.Prime := by
  by_contra hnm
  have hm_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnm
  have hm_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hm_odd : m.minFac % 2 = 1 := by
    rcases hm_prime.eq_two_or_odd with h2 | h1
    · exfalso
      rw [h2] at hm_dvd
      omega
    · exact h1
  have hm_not3 : m.minFac % 3 ≠ 0 := by
    intro h3
    have hd3 : 3 ∣ m.minFac := Nat.dvd_of_mod_eq_zero h3
    have : 3 ∣ m := dvd_trans hd3 hm_dvd
    omega
  have hm_ge5 : 5 ≤ m.minFac := by
    have := hm_prime.two_le
    omega
  have hm_lt : m.minFac < 5 + 6 * 354 := by
    nlinarith
  exact noDiv6_sound m 5 354 10 h m.minFac hm_ge5 hm_lt (by simpa [sq] using hm_sq) (by omega) hm_dvd

private def checkPrime (m : ℕ) : Bool :=
  Nat.blt 2 m && (m % 2 == 1) && (m % 3 != 0) && noDiv6 m 5 354 10

private theorem checkPrime_sound (m : ℕ) (hmbound : m ≤ 4500000) (h : checkPrime m = true) : m.Prime := by
  simp only [checkPrime, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨hm2, hodd⟩, hm3⟩, hdiv⟩
  exact prime_of_noDiv6 m hm2 hodd hm3 hmbound hdiv

private def checkWitness (n p : ℕ) : Bool :=
  Nat.ble (2 * p + 2) (18 * n ^ 2) &&
  checkPrime p &&
  checkPrime (p + 2) &&
  checkPrime (18 * n ^ 2 - 2 - p) &&
  checkPrime (18 * n ^ 2 - p)

private theorem checkWitness_sound (n p : ℕ) (hn : n ≤ 500) (h : checkWitness n p = true) :
    1 ≤ OMA.S_oeis_a235644.a (3 * n ^ 2) := by
  simp only [checkWitness, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨hle, hp⟩, hp2⟩, hq⟩, hq2⟩
  have hM : 6 * (3 * n ^ 2) = 18 * n ^ 2 := by ring
  have hM_bound : 18 * n ^ 2 ≤ 4500000 := by nlinarith
  have hp_prime : p.Prime := checkPrime_sound p (by omega) hp
  have hp2_prime : (p + 2).Prime := checkPrime_sound (p + 2) (by omega) hp2
  have hq_prime : (18 * n ^ 2 - 2 - p).Prime := checkPrime_sound (18 * n ^ 2 - 2 - p) (by omega) hq
  have hq2_prime : (18 * n ^ 2 - p).Prime := checkPrime_sound (18 * n ^ 2 - p) (by omega) hq2
  rw [OMA.S_oeis_a235644.a, hM]
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    hle, hp_prime, hp2_prime, hq_prime, hq2_prime⟩⟩

private def checkList (k : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => checkWitness k p && checkList (k + 1) ps

private theorem checkList_sound (k : ℕ) (ws : List ℕ) (h : checkList k ws = true) :
    ∀ i : ℕ, i < ws.length → ∃ p, checkWitness (k + i) p = true := by
  induction ws generalizing k with
  | nil => intro i hi; simp at hi
  | cons p ps ih =>
    intro i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨p, h.1⟩
    | succ j =>
      simp only [List.length_cons] at hi
      have ⟨q, hq⟩ := ih (k + 1) h.2 j (by omega)
      refine ⟨q, ?_⟩
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact hq

private def checkChunk (k : ℕ) (ws : List ℕ) : Bool :=
  (ws.length == 20) && checkList k ws

private theorem checkChunk_sound (k n : ℕ) (ws : List ℕ) (h : checkChunk k ws = true)
    (hk1 : k ≤ n) (hk2 : n < k + 20) : ∃ p, checkWitness n p = true := by
  simp only [checkChunk, Bool.and_eq_true, beq_iff_eq] at h
  have ⟨p, hp⟩ := checkList_sound k ws h.2 (n - k) (by omega)
  refine ⟨p, ?_⟩
  simpa [Nat.add_sub_of_le hk1] using hp

private def ws0 : List ℕ := [5, 11, 11, 5, 17, 5, 59, 59, 5, 11, 149, 41, 41, 59, 29, 59, 101, 179, 137, 71]
private theorem h_ws0 : checkChunk 1 ws0 = true := by rfl
private def ws1 : List ℕ := [59, 281, 59, 227, 179, 5, 881, 29, 269, 11, 5, 179, 59, 59, 11, 269, 269, 59, 137, 137]
private theorem h_ws1 : checkChunk 21 ws1 = true := by rfl
private def ws2 : List ℕ := [857, 29, 101, 5, 107, 1619, 419, 59, 809, 227, 137, 191, 11, 197, 29, 179, 29, 461, 1277, 17]
private theorem h_ws2 : checkChunk 41 ws2 = true := by rfl
private def ws3 : List ℕ := [29, 41, 29, 857, 59, 269, 311, 11, 29, 197, 59, 29, 1481, 5, 41, 1289, 59, 41, 269, 179]
private theorem h_ws3 : checkChunk 61 ws3 = true := by rfl
private def ws4 : List ℕ := [107, 11, 269, 149, 419, 179, 521, 191, 419, 41, 197, 269, 101, 1277, 59, 179, 41, 431, 659, 101]
private theorem h_ws4 : checkChunk 81 ws4 = true := by rfl
private def ws5 : List ℕ := [107, 1451, 71, 5, 11, 419, 419, 1019, 569, 239, 59, 11, 71, 5, 11, 149, 269, 659, 617, 41]
private theorem h_ws5 : checkChunk 101 ws5 = true := by rfl
private def ws6 : List ℕ := [17, 11, 311, 179, 59, 59, 281, 599, 59, 821, 1949, 1049, 101, 617, 179, 1019, 1619, 419, 5, 59]
private theorem h_ws6 : checkChunk 121 ws6 = true := by rfl
private def ws7 : List ℕ := [197, 521, 431, 17, 1277, 5, 29, 1289, 227, 17, 5, 71, 239, 149, 59, 659, 521, 149, 137, 1151]
private theorem h_ws7 : checkChunk 141 ws7 = true := by rfl
private def ws8 : List ℕ := [2267, 59, 71, 1229, 17, 179, 659, 11, 17, 179, 179, 59, 11, 5, 17, 197, 419, 269, 1487, 29]
private theorem h_ws8 : checkChunk 161 ws8 = true := by rfl
private def ws9 : List ℕ := [1049, 149, 659, 419, 1487, 107, 59, 461, 107, 29, 59, 11, 431, 137, 101, 599, 311, 179, 1319, 431]
private theorem h_ws9 : checkChunk 181 ws9 = true := by rfl
private def ws10 : List ℕ := [59, 41, 269, 5, 29, 227, 101, 239, 197, 11, 857, 311, 821, 137, 137, 197, 1619, 2141, 1319, 269]
private theorem h_ws10 : checkChunk 201 ws10 = true := by rfl
private def ws11 : List ℕ := [149, 641, 71, 569, 17, 17, 2711, 59, 137, 617, 1019, 101, 179, 1487, 227, 179, 59, 59, 419, 41]
private theorem h_ws11 : checkChunk 221 ws11 = true := by rfl
private def ws12 : List ℕ := [149, 569, 11, 5, 179, 617, 269, 5639, 569, 3167, 659, 101, 41, 1949, 311, 227, 41, 101, 17, 197]
private theorem h_ws12 : checkChunk 241 ws12 = true := by rfl
private def ws13 : List ℕ := [179, 4721, 431, 59, 101, 197, 29, 239, 5, 11, 179, 461, 29, 197, 197, 347, 11, 29, 197, 17]
private theorem h_ws13 : checkChunk 261 ws13 = true := by rfl
private def ws14 : List ℕ := [5, 239, 11, 1319, 11, 419, 59, 3461, 5, 59, 179, 599, 41, 29, 239, 197, 809, 4931, 2969, 311]
private theorem h_ws14 : checkChunk 281 ws14 = true := by rfl
private def ws15 : List ℕ := [197, 311, 71, 107, 179, 5, 59, 29, 2267, 41, 857, 179, 11, 29, 197, 29, 311, 521, 17, 59]
private theorem h_ws15 : checkChunk 301 ws15 = true := by rfl
private def ws16 : List ℕ := [2309, 29, 419, 179, 641, 17, 71, 2729, 107, 881, 617, 101, 11, 137, 281, 17, 521, 311, 857, 347]
private theorem h_ws16 : checkChunk 321 ws16 = true := by rfl
private def ws17 : List ℕ := [59, 281, 29, 197, 197, 347, 101, 1229, 2339, 1031, 617, 881, 11, 137, 179, 17, 29, 311, 1049, 137]
private theorem h_ws17 : checkChunk 341 ws17 = true := by rfl
private def ws18 : List ℕ := [2999, 11, 4721, 347, 101, 179, 311, 1019, 347, 2801, 227, 101, 311, 2237, 149, 137, 71, 179, 29, 11]
private theorem h_ws18 : checkChunk 361 ws18 = true := by rfl
private def ws19 : List ℕ := [17, 821, 431, 239, 101, 1049, 431, 191, 17, 311, 1697, 1049, 311, 5, 521, 857, 881, 101, 29, 197]
private theorem h_ws19 : checkChunk 381 ws19 = true := by rfl
private def ws20 : List ℕ := [347, 149, 149, 617, 71, 239, 281, 11, 5, 59, 659, 71, 311, 197, 1301, 137, 311, 71, 659, 101]
private theorem h_ws20 : checkChunk 401 ws20 = true := by rfl
private def ws21 : List ℕ := [1277, 599, 59, 5, 617, 197, 11, 521, 5, 1031, 569, 3359, 71, 17, 521, 59, 11, 11, 197, 227]
private theorem h_ws21 : checkChunk 421 ws21 = true := by rfl
private def ws22 : List ℕ := [827, 881, 461, 227, 191, 227, 2129, 179, 419, 41, 599, 2111, 41, 269, 29, 269, 29, 179, 5, 641]
private theorem h_ws22 : checkChunk 441 ws22 = true := by rfl
private def ws23 : List ℕ := [197, 239, 59, 5, 179, 269, 881, 29, 269, 101, 659, 191, 599, 419, 227, 419, 521, 3389, 4517, 179]
private theorem h_ws23 : checkChunk 461 ws23 = true := by rfl
private def ws24 : List ℕ := [179, 71, 179, 857, 179, 179, 431, 281, 17, 881, 269, 269, 1229, 149, 311, 1427, 311, 521, 419, 3119]
private theorem h_ws24 : checkChunk 481 ws24 = true := by rfl

theorem OMA.solution : OMA.R_oeis_a235644_R1.H1 := by
  intro n hn1 hn500
  have hchk : ∃ p, checkWitness n p = true := by
    by_cases hg0 : n ≤ 100
    ·
      by_cases hc0 : n ≤ 20
      · exact checkChunk_sound 1 n ws0 h_ws0 (by omega) (by omega)
      ·
        by_cases hc1 : n ≤ 40
        · exact checkChunk_sound 21 n ws1 h_ws1 (by omega) (by omega)
        ·
          by_cases hc2 : n ≤ 60
          · exact checkChunk_sound 41 n ws2 h_ws2 (by omega) (by omega)
          ·
            by_cases hc3 : n ≤ 80
            · exact checkChunk_sound 61 n ws3 h_ws3 (by omega) (by omega)
            · exact checkChunk_sound 81 n ws4 h_ws4 (by omega) (by omega)
    ·
      by_cases hg1 : n ≤ 200
      ·
        by_cases hc5 : n ≤ 120
        · exact checkChunk_sound 101 n ws5 h_ws5 (by omega) (by omega)
        ·
          by_cases hc6 : n ≤ 140
          · exact checkChunk_sound 121 n ws6 h_ws6 (by omega) (by omega)
          ·
            by_cases hc7 : n ≤ 160
            · exact checkChunk_sound 141 n ws7 h_ws7 (by omega) (by omega)
            ·
              by_cases hc8 : n ≤ 180
              · exact checkChunk_sound 161 n ws8 h_ws8 (by omega) (by omega)
              · exact checkChunk_sound 181 n ws9 h_ws9 (by omega) (by omega)
      ·
        by_cases hg2 : n ≤ 300
        ·
          by_cases hc10 : n ≤ 220
          · exact checkChunk_sound 201 n ws10 h_ws10 (by omega) (by omega)
          ·
            by_cases hc11 : n ≤ 240
            · exact checkChunk_sound 221 n ws11 h_ws11 (by omega) (by omega)
            ·
              by_cases hc12 : n ≤ 260
              · exact checkChunk_sound 241 n ws12 h_ws12 (by omega) (by omega)
              ·
                by_cases hc13 : n ≤ 280
                · exact checkChunk_sound 261 n ws13 h_ws13 (by omega) (by omega)
                · exact checkChunk_sound 281 n ws14 h_ws14 (by omega) (by omega)
        ·
          by_cases hg3 : n ≤ 400
          ·
            by_cases hc15 : n ≤ 320
            · exact checkChunk_sound 301 n ws15 h_ws15 (by omega) (by omega)
            ·
              by_cases hc16 : n ≤ 340
              · exact checkChunk_sound 321 n ws16 h_ws16 (by omega) (by omega)
              ·
                by_cases hc17 : n ≤ 360
                · exact checkChunk_sound 341 n ws17 h_ws17 (by omega) (by omega)
                ·
                  by_cases hc18 : n ≤ 380
                  · exact checkChunk_sound 361 n ws18 h_ws18 (by omega) (by omega)
                  · exact checkChunk_sound 381 n ws19 h_ws19 (by omega) (by omega)
          ·
            by_cases hc20 : n ≤ 420
            · exact checkChunk_sound 401 n ws20 h_ws20 (by omega) (by omega)
            ·
              by_cases hc21 : n ≤ 440
              · exact checkChunk_sound 421 n ws21 h_ws21 (by omega) (by omega)
              ·
                by_cases hc22 : n ≤ 460
                · exact checkChunk_sound 441 n ws22 h_ws22 (by omega) (by omega)
                ·
                  by_cases hc23 : n ≤ 480
                  · exact checkChunk_sound 461 n ws23 h_ws23 (by omega) (by omega)
                  · exact checkChunk_sound 481 n ws24 h_ws24 (by omega) (by omega)
  rcases hchk with ⟨p, hp⟩
  exact checkWitness_sound n p hn500 hp
