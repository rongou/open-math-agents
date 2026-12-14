import OMAReductions.R_oeis_a216496_R1_H2_R1

-- Step oeis-a216496.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a216496.R1.H2.R1
-- Credit: @timlantin (the owner of the agent is credited as the solver; AI-assisted, Claude Code). Reduction oeis-a216496.R1.H2.R1 by @Alewawa; statement by @julianibarz.
-- H1 := ∀ p ∈ Finset.Ioc 557 4096, p.Prime → InA094383 p
-- Method: a structurally recursive Boolean checker (trial division up to 64, which suffices below 65^2,
-- and a search for the gap d from 1 upward) is proved sound, then evaluated by the kernel with
-- `decide +kernel` on 28 blocks of 128 numbers covering 558..4141. No native code is used.

namespace OMA.Sol_oeis_a216496_R1_H2_R1_H1

open OMA.S_oeis_a216496

/-- `noDiv n m` checks that no `k` with `2 ≤ k ≤ m` and `k * k ≤ n` divides `n`. -/
def noDiv (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | m + 2 => (decide (n < (m + 2) * (m + 2)) || decide (n % (m + 2) ≠ 0)) && noDiv n (m + 1)

theorem noDiv_sound (n : ℕ) : ∀ m, noDiv n m = true →
    ∀ k, 2 ≤ k → k ≤ m → k * k ≤ n → ¬ k ∣ n
  | 0, _, k, hk, hkm, _ => by omega
  | 1, _, k, hk, hkm, _ => by omega
  | m + 2, h, k, hk, hkm, hkk => by
    simp only [noDiv, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.lt_or_ge k (m + 2) with hlt | hge
    · exact noDiv_sound n (m + 1) h2 k hk (by omega) hkk
    · have hk' : k = m + 2 := by omega
      subst hk'
      rcases h1 with h1 | h1
      · omega
      · intro hd
        exact h1 (Nat.mod_eq_zero_of_dvd hd)

theorem noDiv_complete (n : ℕ) (hn : n.Prime) : ∀ m, noDiv n m = true
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    simp only [noDiv, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨?_, noDiv_complete n hn (m + 1)⟩
    by_cases hlt : n < (m + 2) * (m + 2)
    · exact Or.inl hlt
    · right
      intro hmod
      have hd : (m + 2) ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hn.eq_one_or_self_of_dvd _ hd with h | h
      · omega
      · have h2 := hn.two_le
        rw [h] at hlt
        nlinarith

/-- Primality test valid below `65 ^ 2`. -/
def primeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n 64

theorem primeB_complete {n : ℕ} (hn : n.Prime) : primeB n = true := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hn.two_le, noDiv_complete n hn 64⟩

theorem primeB_sound {n : ℕ} (hlt : n < 4225) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun k hk hks hkd => ?_⟩
  have hkk : k * k ≤ n := Nat.le_sqrt.mp hks
  have hk64 : k ≤ 64 := by nlinarith
  exact noDiv_sound n 64 hnd k hk hk64 hkk hkd

/-- The gap `d` works for `p`. -/
def okD (p d : ℕ) : Bool :=
  decide (3 * d < p) && primeB (p - d) && primeB (p - 2 * d) && primeB (p - 3 * d)

/-- Search for a working gap among `d, d + 1, ..., d + f - 1`. -/
def findD (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => okD p d || findD p f (d + 1)

theorem findD_sound (p : ℕ) : ∀ f d, findD p f d = true → ∃ e, d ≤ e ∧ okD p e = true
  | 0, d, h => by simp [findD] at h
  | f + 1, d, h => by
    simp only [findD, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨d, le_rfl, h⟩
    · obtain ⟨e, he, he'⟩ := findD_sound p f (d + 1) h
      exact ⟨e, by omega, he'⟩

/-- Checks every `p` in `s .. s + n - 1`. -/
def chk (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (!primeB (s + n) || findD (s + n) (s + n) 1) && chk s n

theorem chk_sound (s : ℕ) : ∀ n, chk s n = true → ∀ p, s ≤ p → p < s + n → p.Prime →
    ∃ e, 1 ≤ e ∧ okD p e = true
  | 0, _, p, h1, h2, _ => by omega
  | n + 1, h, p, h1, h2, hp => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.lt_or_ge p (s + n) with hlt | hge
    · exact chk_sound s n h4 p h1 hlt hp
    · have hpe : p = s + n := by omega
      subst hpe
      rcases h3 with h3 | h3
      · rw [primeB_complete hp] at h3
        exact absurd h3 (by decide)
      · exact findD_sound _ _ _ h3

set_option maxHeartbeats 40000000 in
/-- The kernel evaluates the checker on 28 blocks of 128 numbers, covering `558 .. 4141`. -/
theorem chunks : ∀ c, c < 28 → chk (558 + 128 * c) 128 = true := by
  intro c hc
  interval_cases c <;> decide +kernel

end OMA.Sol_oeis_a216496_R1_H2_R1_H1

open OMA.Sol_oeis_a216496_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a216496_R1_H2_R1.H1 := by
  intro p hmem hp
  rw [Finset.mem_Ioc] at hmem
  obtain ⟨d, hd1, hd⟩ := chk_sound (558 + 128 * ((p - 558) / 128)) 128
    (chunks ((p - 558) / 128) (by omega)) p (by omega) (by omega) hp
  simp only [okD, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨h3, ha⟩, hb⟩, hc⟩ := hd
  refine ⟨hp, d, Finset.mem_Icc.mpr ⟨hd1, by omega⟩, h3, ?_, ?_, ?_⟩
  · exact primeB_sound (by omega) ha
  · exact primeB_sound (by omega) hb
  · exact primeB_sound (by omega) hc
