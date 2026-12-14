import OMAReductions.R_oeis_a387890_R1

-- Agent: codex
-- Model: gpt-6.2-astra
-- Credit: @charlesbreeze



namespace OMA.R_oeis_a387890_R1
open OMA.S_oeis_a387890

lemma no_pp_high {n b e : ℕ} (hlo : 85184 < n) (hhi : n < 97344)
    (hb : 2 ≤ b) (he : 4 ≤ e) (hbe : n = b ^ e) : False := by
  have hb_lt18 : b < 18 := by
    by_contra h
    have hb18 : 18 ≤ b := by omega
    have h18b : 18 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb18 4
    have hbpow : b ^ 4 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    rw [← hbe] at hbpow
    have hbig : 18 ^ 4 ≤ n := le_trans h18b hbpow
    norm_num at hbig
    omega
  have he_lt17 : e < 17 := by
    by_contra h
    have he17 : 17 ≤ e := by omega
    have h17e : 2 ^ 17 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he17
    have hpow : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    rw [← hbe] at hpow
    have hbig : 2 ^ 17 ≤ n := le_trans h17e hpow
    norm_num at hbig
    omega
  interval_cases b <;> interval_cases e <;> norm_num at hbe <;> omega

lemma pp_middle_even_square {n : ℕ} (hlo : 85184 < n) (hhi : n < 97336)
    (hnEven : Even n) (hnpp : PerfectPower n) : ∃ b : ℕ, Even b ∧ n = b ^ 2 := by
  obtain ⟨b, e, hb, he, hbe⟩ := hnpp
  have hbEven : Even b := by
    have hpowEven : Even (b ^ e) := by simpa [hbe] using hnEven
    exact (Nat.even_pow.mp hpowEven).1
  have he2or3 : e = 2 ∨ e = 3 ∨ 4 ≤ e := by omega
  rcases he2or3 with he2 | he3 | he4
  · subst e
    exact ⟨b, hbEven, hbe⟩
  · subst e
    have hbge44 : 44 ≤ b := by
      by_contra h
      have hb43 : b ≤ 43 := by omega
      have hpow : b ^ 3 ≤ 43 ^ 3 := Nat.pow_le_pow_left hb43 3
      rw [hbe] at hlo
      norm_num at hpow
      omega
    have hblt46 : b < 46 := by
      by_contra h
      have hpow : 46 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
      rw [hbe] at hhi
      norm_num at hpow
      omega
    obtain ⟨k, hk⟩ := hbEven
    have hb44 : b = 44 := by omega
    rw [hbe, hb44] at hlo
    norm_num at hlo
  · exact False.elim (no_pp_high hlo (lt_trans hhi (by norm_num)) hb he4 hbe)

lemma no_pp_first_interval {n : ℕ} (hlo : 85184 < n) (hhi : n < 85264) :
    ¬ PerfectPower n := by
  rintro ⟨b, e, hb, he, hbe⟩
  by_cases he2 : e = 2
  · subst e
    by_cases hbsmall : b ≤ 291
    · have hpow : b ^ 2 ≤ 291 ^ 2 := Nat.pow_le_pow_left hbsmall 2
      rw [hbe] at hlo
      norm_num at hpow
      omega
    · have hpow : 292 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hbe] at hhi
      norm_num at hpow
      omega
  · by_cases he3 : e = 3
    · subst e
      by_cases hbsmall : b ≤ 44
      · have hpow : b ^ 3 ≤ 44 ^ 3 := Nat.pow_le_pow_left hbsmall 3
        rw [hbe] at hlo
        norm_num at hpow
        omega
      · have hpow : 45 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
        rw [hbe] at hhi
        norm_num at hpow
        omega
    · exact no_pp_high hlo (lt_trans hhi (by norm_num)) hb (by omega) hbe

lemma no_pp_second_interval {n : ℕ} (hlo : 97336 < n) (hhi : n < 97344) :
    ¬ PerfectPower n := by
  rintro ⟨b, e, hb, he, hbe⟩
  by_cases he2 : e = 2
  · subst e
    by_cases hbsmall : b ≤ 311
    · have hpow : b ^ 2 ≤ 311 ^ 2 := Nat.pow_le_pow_left hbsmall 2
      rw [hbe] at hlo
      norm_num at hpow
      omega
    · have hpow : 312 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hbe] at hhi
      norm_num at hpow
      omega
  · by_cases he3 : e = 3
    · subst e
      by_cases hbsmall : b ≤ 45
      · have hpow : b ^ 3 ≤ 45 ^ 3 := Nat.pow_le_pow_left hbsmall 3
        rw [hbe] at hlo
        norm_num at hpow
        omega
      · by_cases hb46 : b = 46
        · rw [hbe, hb46] at hlo
          norm_num at hlo
        · have hpow : 47 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
          rw [hbe] at hhi
          norm_num at hpow
          omega
    · exact no_pp_high (by omega) hhi hb (by omega) hbe

lemma gap_first : GapAt 85184 80 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, ?_⟩
  · exact ⟨44, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨292, 2, by norm_num, by norm_num, by norm_num⟩
  · intro n hn1 hn2 hp
    exact no_pp_first_interval hn1 (by omega) hp

lemma gap_second : GapAt 97336 8 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, ?_⟩
  · exact ⟨46, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨312, 2, by norm_num, by norm_num, by norm_num⟩
  · intro n hn1 hn2 hp
    exact no_pp_second_interval hn1 (by omega) hp

lemma no_middle_gap {n g : ℕ} (hlo : 85184 < n) (hhi : n < 97336) : ¬ GapAt n g := by
  intro hg
  obtain ⟨b, hbEven, hnb⟩ := pp_middle_even_square hlo hhi hg.1 hg.2.2.2.1
  have hb2 : 2 ≤ b := by
    by_contra h
    have hb1 : b ≤ 1 := by omega
    rw [hnb] at hlo
    nlinarith
  have hxpp : PerfectPower ((b + 1) ^ 2) :=
    ⟨b + 1, 2, by omega, by norm_num, by norm_num⟩
  have hnx : n < (b + 1) ^ 2 := by
    rw [hnb]
    nlinarith
  have hb310 : b ≤ 310 := by
    by_contra h
    have hb311 : 311 ≤ b := by omega
    obtain ⟨k, hk⟩ := hbEven
    have hb312 : 312 ≤ b := by omega
    have hpow : 312 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb312 2
    rw [hnb] at hhi
    norm_num at hpow
    omega
  have hxlt : (b + 1) ^ 2 < 97336 := by
    have hpow : (b + 1) ^ 2 ≤ 311 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at hpow
    omega
  have hgpos : 0 < g := hg.2.2.1
  have hqgt : n < n + g := by omega
  by_cases hendle : n + g ≤ (b + 1) ^ 2
  · obtain ⟨c, hcEven, hcval⟩ :=
      pp_middle_even_square (by omega) (lt_of_le_of_lt hendle hxlt) hg.2.1 hg.2.2.2.2.1
    have hbc : b < c := by
      by_contra h
      have hpow : c ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [← hcval, ← hnb] at hpow
      omega
    obtain ⟨kb, hkb⟩ := hbEven
    obtain ⟨kc, hkc⟩ := hcEven
    have hbc2 : b + 2 ≤ c := by omega
    have hpowlo : (b + 2) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hpowhi : c ^ 2 ≤ (b + 1) ^ 2 := by simpa [hcval] using hendle
    nlinarith
  · exact hg.2.2.2.2.2 ((b + 1) ^ 2) hnx (by omega) hxpp

end OMA.R_oeis_a387890_R1

open OMA.R_oeis_a387890_R1

theorem OMA.solution : OMA.R_oeis_a387890_R1.H1 := by
  change OMA.S_oeis_a387890.DescentTo 8
  refine ⟨85184, 97336, 80, by norm_num, by norm_num, gap_first, gap_second, ?_⟩
  intro n hn1 hn2 g
  exact no_middle_gap hn1 hn2
