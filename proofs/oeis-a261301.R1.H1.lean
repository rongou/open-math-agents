import OMAReductions.R_oeis_a261301_R1

-- Step oeis-a261301.R1.H1: hypothesis H1 of reduction oeis-a261301.R1
-- Credit: @JJYYY-JJY
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → a n = 0 → (n).Prime
--
-- Proof: one linear pass `go` follows the recurrence from a 1 = 1 up to n = 3000 and, wherever
-- the value is 0, checks that the index is prime by trial division (the zeros are at 2, 5, 11,
-- 23, 47, 79, 157, 313, 619, 1237, 2473). `go_sound` shows the pass tracks `a`.

namespace OMA.A261301Proof

open OMA.S_oeis_a261301

/-- Trial division by every `d` with `2 ≤ d ≤ 55`; decides primality below `56 ^ 2`. -/
def isPrimeS (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range' 2 54).all (fun d => decide (m ≤ d) || m % d != 0)

theorem isPrimeS_iff {m : ℕ} (hm : m < 3136) : isPrimeS m = true ↔ m.Prime := by
  unfold isPrimeS
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hm0 : 0 < m := by omega
    have hsq := Nat.minFac_sq_le_self hm0 hp
    have hge : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have h56 : m.minFac < 56 := by nlinarith
    rcases hall m.minFac ⟨hge, by omega⟩ with h | h
    · have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h2).1 hp
      omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdm : m ≤ d
    · exact Or.inl hdm
    · right
      intro h0
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

theorem a_succ (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) n : ℤ)) := by
  rw [a, if_neg (by omega)]

/-- `go f n v` follows the recurrence for `f` indices from the value `v` at `n`, checking that
every index with value 0 is prime. -/
def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, v => (v != 0 || isPrimeS n) && go f (n + 1) (Int.natAbs ((v : ℤ) - (Nat.gcd v n : ℤ)))

theorem go_sound : ∀ (f n v : ℕ), go f n v = true → 1 ≤ n → n + f ≤ 3136 → a n = v →
    ∀ m, n ≤ m → m < n + f → a m = 0 → m.Prime
  | 0, n, v, _, _, _, _, m, h1, h2, _ => absurd h2 (by omega)
  | f + 1, n, v, h, hn, hb, ha, m, h1, h2, h0 => by
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hv, hgo⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases hv with hv | hv
      · exact absurd (ha ▸ h0) hv
      · exact (isPrimeS_iff (by omega)).1 hv
    · refine go_sound f (n + 1) _ hgo (by omega) (by omega) ?_ m hlt (by omega) h0
      rw [a_succ n hn, ha]

set_option maxRecDepth 100000 in
theorem walk : go 3000 1 1 = true := by decide +kernel

end OMA.A261301Proof

open OMA.S_oeis_a261301 OMA.A261301Proof in
theorem OMA.solution : OMA.R_oeis_a261301_R1.H1 := by
  intro n h1 h2 h0
  exact go_sound 3000 1 1 walk le_rfl (by norm_num) rfl n h1 (by omega) h0
