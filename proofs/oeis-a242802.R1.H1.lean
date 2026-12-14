import OMAReductions.R_oeis_a242802_R1

-- Step oeis-a242802.R1.H1: hypothesis H1 of reduction oeis-a242802.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 3 < n → n ≤ 3000 → ∃ p : ℕ, Nat.Prime p ∧ p < n ∧ InA242754 (n - p)
-- The `def x : PLift (P) := ⟨by decide +kernel⟩` chunking of kernel checks is @Genbox's trick
-- (proofs/OeisA111291.colton_conjecture.R1.H1.lean).

namespace OMA.A242802H1

open OMA.S_oeis_a242802

/-- Trial division: `td n fuel d` is `true` when no `k` with `d ≤ k < d + fuel` and `k * k ≤ n` divides `n`. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

/-- Primality by trial division up to the square root. -/
def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_sound (n : ℕ) : ∀ fuel d, td n fuel d = true →
    ∀ k, d ≤ k → k * k ≤ n → k < d + fuel → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d _ k _ _ h3; omega
  | succ f ih =>
    intro d h k hk hkk hkf
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (le_trans (Nat.mul_le_mul hk hk) hkk) (by omega)
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 k hlt hkk (by omega)

/-- Soundness of trial division, via `Nat.minFac_sq_le_self`. -/
theorem isPr_sound {n : ℕ} (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hkk : n.minFac * n.minFac ≤ n := by nlinarith [hsq]
  exact td_sound n n 2 ht n.minFac hm hkk (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime :=
  ⟨isPr_sound, fun hp => by simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]⟩

/-- `cnt k` counts the `j < k` with `isPr j`. -/
def cnt : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt k + if isPr k then 1 else 0

theorem cnt_eq : ∀ k, cnt k = Nat.count Nat.Prime k
  | 0 => by simp [cnt]
  | k + 1 => by
    rw [Nat.count_succ, cnt, cnt_eq k]
    by_cases h : k.Prime <;> simp [h, isPr_iff]

/-- Certificates `(m, P, q)`: `P` is the `m`-th prime, `q` is prime, `q < P` and `m * q ≡ 1 (mod P)`. -/
def certs : List (ℕ × ℕ × ℕ) := [
  (2, 3, 2), (21, 73, 7), (4, 7, 2), (53, 241, 191), (37, 157, 17), (6, 13, 11), (18, 61, 17), (85, 439, 31),
  (100, 541, 211), (117, 643, 11), (149, 859, 761), (194, 1181, 347), (52, 239, 23), (13, 41, 19), (3, 5, 2), (72, 359, 5),
  (41, 179, 131), (146, 839, 431), (40, 173, 13), (119, 653, 439), (73, 367, 181), (102, 557, 71), (64, 311, 277), (17, 59, 7),
  (140, 809, 757), (48, 223, 79), (75, 379, 283), (7, 17, 5), (96, 503, 131)]

/-- Checks one certificate; the count `cnt P = m - 1` pins `P = Nat.nth Nat.Prime (m - 1)`. -/
def certOK (c : ℕ × ℕ × ℕ) : Bool :=
  isPr c.2.1 && cnt c.2.1 == c.1 - 1 && 1 ≤ c.1 && isPr c.2.2 && c.2.2 < c.2.1 && c.1 * c.2.2 % c.2.1 == 1

theorem cert_sound (m P q : ℕ) (h : certOK (m, P, q) = true) : InA242754 m := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hP, hc⟩, h1⟩, hq⟩, hqP⟩, hmod⟩ := h
  have hn : nthPrime m = P := by
    unfold nthPrime
    rw [← hc, cnt_eq]
    exact Nat.nth_count (isPr_sound hP)
  exact ⟨h1, q, isPr_sound hq, hn ▸ hqP, hn ▸ hmod⟩

private def allCerts : PLift (certs.all certOK = true) := ⟨by decide +kernel⟩

/-- Some certified `m < n` has `n - m` prime. -/
def rowOK (n : ℕ) : Bool := certs.any (fun c => c.1 < n && isPr (n - c.1))

/-- `rowOK` holds for every `n` with `lo ≤ n < lo + len`. -/
def rangeOK (lo len : ℕ) : Bool := (List.range' lo len).all rowOK

private def range0 : PLift (rangeOK 4 500 = true) := ⟨by decide +kernel⟩
private def range1 : PLift (rangeOK 504 500 = true) := ⟨by decide +kernel⟩
private def range2 : PLift (rangeOK 1004 500 = true) := ⟨by decide +kernel⟩
private def range3 : PLift (rangeOK 1504 500 = true) := ⟨by decide +kernel⟩
private def range4 : PLift (rangeOK 2004 500 = true) := ⟨by decide +kernel⟩
private def range5 : PLift (rangeOK 2504 497 = true) := ⟨by decide +kernel⟩

theorem rangeOK_row {lo len n : ℕ} (h : rangeOK lo len = true) (h1 : lo ≤ n) (h2 : n < lo + len) :
    rowOK n = true :=
  List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨h1, h2⟩)

theorem rowOK_all (n : ℕ) (h3 : 3 < n) (hn : n ≤ 3000) : rowOK n = true := by
  by_cases h0 : n < 504
  · exact rangeOK_row range0.down (by omega) h0
  by_cases h1 : n < 1004
  · exact rangeOK_row range1.down (by omega) h1
  by_cases h2 : n < 1504
  · exact rangeOK_row range2.down (by omega) h2
  by_cases h3 : n < 2004
  · exact rangeOK_row range3.down (by omega) h3
  by_cases h4 : n < 2504
  · exact rangeOK_row range4.down (by omega) h4
  exact rangeOK_row range5.down (by omega) (by omega)

end OMA.A242802H1

open OMA.A242802H1 in
theorem OMA.solution : OMA.R_oeis_a242802_R1.H1 := by
  intro n h3 hn
  have hrow := rowOK_all n h3 hn
  unfold rowOK at hrow
  obtain ⟨⟨m, P, q⟩, hmem, h⟩ := List.any_eq_true.1 hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hA := cert_sound m P q (List.all_eq_true.1 allCerts.down _ hmem)
  refine ⟨n - m, isPr_sound h.2, ?_, ?_⟩
  · have := hA.1; omega
  · rw [show n - (n - m) = m by omega]; exact hA
