import OMAReductions.R_oeis_a037020_R1

-- Step oeis-a037020.R1.H1: hypothesis H1 of reduction oeis-a037020.R1
-- Credit: @mkahugu
-- H1 := ∀ m : ℕ, 8 ≤ m → Even m → m ≤ 1000 →     ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q + r

/-! A kernel-checked search: for each even `m` in `[8, 1000]` find a prime `q < m - q`
with `m - q` prime, using trial division proved sound via `Nat.minFac_sq_le_self`. -/

namespace OMA.A037020H1

/-- `noDiv n fuel d`: no `k` in `[d, d + fuel)` with `k * k ≤ n` divides `n`. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if n < d * d then true else n % d != 0 && noDiv n fuel (d + 1)

/-- Trial-division primality test. -/
def primeB (n : ℕ) : Bool := 2 ≤ n && noDiv n n 2

theorem noDiv_sound (n : ℕ) : ∀ fuel d, noDiv n fuel d = true → n < (d + fuel) * (d + fuel) →
    ∀ k, d ≤ k → k * k ≤ n → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ h k hk hkn
    have := Nat.mul_le_mul hk hk
    simp at h; omega
  | succ f ih =>
    intro d h hlt k hk hkn
    simp only [noDiv] at h
    split at h
    · have := Nat.mul_le_mul hk hk; omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hk with rfl | hk'
      · exact h.1
      · exact ih (d + 1) h.2 (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hlt) k hk' hkn

theorem primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hle : n < (2 + n) * (2 + n) := by nlinarith
  exact noDiv_sound n n 2 h hle n.minFac hmp.two_le (by rw [← pow_two]; exact hsq)
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- Search `q, q+1, …` (at most `fuel` values) for a prime `q < m - q` with `m - q` prime. -/
def searchQ (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q => (decide (q < m - q) && primeB q && primeB (m - q)) || searchQ m fuel (q + 1)

theorem searchQ_sound (m : ℕ) : ∀ fuel q, searchQ m fuel q = true →
    ∃ q, q < m - q ∧ q.Prime ∧ (m - q).Prime := by
  intro fuel
  induction fuel with
  | zero => intro q h; simp [searchQ] at h
  | succ f ih =>
    intro q h
    simp only [searchQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨q, h1, primeB_sound h2, primeB_sound h3⟩
    · exact ih _ h

/-- The finite check over all `m ≤ 1000`. -/
def allB : Bool := (List.range 1001).all fun m => decide (m < 8) || m % 2 == 1 || searchQ m m 2

theorem allB_true : allB = true := by decide +kernel

end OMA.A037020H1

open OMA.A037020H1 in
theorem OMA.solution : OMA.R_oeis_a037020_R1.H1 := by
  intro m h8 hev h1000
  have h := List.all_eq_true.mp allB_true m (List.mem_range.mpr (by omega))
  have hm2 : m % 2 = 0 := Nat.even_iff.mp hev
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (h | h) | h
  · omega
  · omega
  · obtain ⟨q, hq, hqp, hrp⟩ := searchQ_sound m m 2 h
    exact ⟨q, m - q, hqp, hrp, by omega, by omega⟩
