import OMAReductions.R_oeis_a072779_R1

/-!
Step H1 of `reductions/oeis-a072779.R1.lean`.

Write `X n = φ(n) σ(n)` and `Y n = σ₂(n)` (both multiplicative). For a prime power `p^(k+1)`,
`X = p^(2k+2) - p^k` and `Y = p^(2k+2) + Σ_{j ≤ k} p^(2j)`, so `X ≤ n² ≤ Y` and `X + Y ≥ 2n²`, with
equality only for `k = 0`. For coprime `a, b > 1` with `A = a²`, `B = b²`:
`X(ab) + Y(ab) ≥ Xa Xb + (2A - Xa)(2B - Xb) = 2AB + 2(A - Xa)(B - Xb) > 2AB`.
Induction over `Nat.recOnPrimeCoprime` gives the bound and its equality case.
-/

namespace OMA.R_oeis_a072779_R1.ProofH1

open OMA.S_oeis_a072779 Finset

def X (n : ℕ) : ℤ := ((n.totient * ArithmeticFunction.sigma 1 n : ℕ) : ℤ)
def Y (n : ℕ) : ℤ := ((ArithmeticFunction.sigma 2 n : ℕ) : ℤ)

lemma sigma_eq (k n : ℕ) : sigma k n = ArithmeticFunction.sigma k n := by
  simp [OMA.S_oeis_a072779.sigma, ArithmeticFunction.sigma_apply]

lemma a_eq (n : ℕ) : (a n : ℤ) = Y n + X n := by
  simp [a, X, Y, sigma_eq]

lemma X_nonneg (n : ℕ) : 0 ≤ X n := by unfold X; positivity

lemma X_mul {a b : ℕ} (h : a.Coprime b) : X (a * b) = X a * X b := by
  unfold X
  rw [Nat.totient_mul h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  ring

lemma Y_mul {a b : ℕ} (h : a.Coprime b) : Y (a * b) = Y a * Y b := by
  unfold Y
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  ring

lemma X_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : X (p ^ (k + 1)) = (p : ℤ) ^ (2 * k + 2) - (p : ℤ) ^ k := by
  unfold X
  rw [Nat.totient_prime_pow_succ hp, ArithmeticFunction.sigma_apply_prime_pow hp]
  have h1 : 1 ≤ p := hp.one_le
  push_cast [h1]
  simp only [mul_one]
  rw [mul_assoc, mul_comm ((p : ℤ) - 1), geom_sum_mul]
  ring

lemma Y_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Y (p ^ (k + 1)) = (∑ j ∈ range (k + 1), (p : ℤ) ^ (j * 2)) + (p : ℤ) ^ (2 * k + 2) := by
  unfold Y
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  push_cast
  rw [sum_range_succ]
  congr 2
  ring

/-- The induction invariant. -/
def P (n : ℕ) : Prop :=
  X n ≤ (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 ≤ Y n ∧ 2 * (n : ℤ) ^ 2 ≤ X n + Y n ∧
    (1 < n → X n < (n : ℤ) ^ 2) ∧ (X n + Y n = 2 * (n : ℤ) ^ 2 → n ≤ 1 ∨ n.Prime)

lemma P_zero : P 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [X, Y]

lemma P_one : P 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [X, Y]

lemma P_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : P (p ^ (k + 1)) := by
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℤ) < p := by linarith
  have hN : (((p ^ (k + 1) : ℕ) : ℤ)) ^ 2 = (p : ℤ) ^ (2 * k + 2) := by push_cast; ring
  set T := ∑ j ∈ range (k + 1), (p : ℤ) ^ (j * 2) with hT
  have hTk : (p : ℤ) ^ (k * 2) ≤ T := by
    rw [hT]
    exact single_le_sum (f := fun j => (p : ℤ) ^ (j * 2)) (fun j _ => by positivity)
      (mem_range.2 (by omega))
  have hkk : (p : ℤ) ^ k ≤ (p : ℤ) ^ (k * 2) := pow_le_pow_right₀ hp1 (by omega)
  have hpk : (0 : ℤ) < (p : ℤ) ^ k := by positivity
  rw [P, hN, X_pp hp, Y_pp hp, ← hT]
  refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith, fun heq => ?_⟩
  right
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hp
  · exfalso
    have h2 : (p : ℤ) ^ (0 * 2) + (p : ℤ) ^ (k * 2) ≤ T := by
      rw [hT, ← sum_pair (f := fun j => (p : ℤ) ^ (j * 2)) (show (0 : ℕ) ≠ k by omega)]
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp
      · intro j _ _
        positivity
    simp only [zero_mul, pow_zero] at h2
    linarith

lemma P_mul {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b) (Pa : P a) (Pb : P b) :
    P (a * b) := by
  obtain ⟨a1, a2, a3, a4, -⟩ := Pa
  obtain ⟨b1, b2, b3, b4, -⟩ := Pb
  have a4 := a4 ha
  have b4 := b4 hb
  have xa := X_nonneg a
  have xb := X_nonneg b
  have hA : (0 : ℤ) < (a : ℤ) ^ 2 := by positivity
  have hB : (0 : ℤ) < (b : ℤ) ^ 2 := by positivity
  have hN : ((a * b : ℕ) : ℤ) ^ 2 = (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by push_cast; ring
  rw [P, hN, X_mul h, Y_mul h]
  set A := (a : ℤ) ^ 2
  set B := (b : ℤ) ^ 2
  have hY : (2 * A - X a) * (2 * B - X b) ≤ Y a * Y b :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < (A - X a) * (B - X b) := mul_pos (by linarith) (by linarith)
  have h1 : X a * X b ≤ A * B := mul_le_mul a1 b1 xb (by linarith)
  have h2 : A * B ≤ Y a * Y b := mul_le_mul a2 b2 (by linarith) (by linarith)
  have h3 : 2 * (A * B) < X a * X b + Y a * Y b := by nlinarith
  have h4 : X a * X b < A * B := by
    calc X a * X b ≤ X a * B := mul_le_mul_of_nonneg_left b1 xa
      _ < A * B := mul_lt_mul_of_pos_right a4 hB
  exact ⟨h1, h2, h3.le, fun _ => h4, fun heq => absurd heq (ne_of_gt h3)⟩

lemma P_all (n : ℕ) : P n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact P_zero
  | prime_pow p k hp =>
    rcases k with _ | k
    · simpa using P_one
    · exact P_pp hp k
  | coprime a b ha hb h Pa Pb => exact P_mul ha hb h Pa Pb

theorem solution : H1 := by
  intro n hn
  obtain ⟨-, -, h3, -, h5⟩ := P_all n
  have ha := a_eq n
  refine ⟨?_, ?_⟩
  · have : (2 * n ^ 2 : ℤ) ≤ (a n : ℤ) := by rw [ha]; linarith
    exact_mod_cast this
  · constructor
    · intro heq
      have : X n + Y n = 2 * (n : ℤ) ^ 2 := by
        have : (a n : ℤ) = 2 * (n : ℤ) ^ 2 := by exact_mod_cast heq
        linarith
      rcases h5 this with h | h
      · left; omega
      · right; exact h
    · rintro (rfl | hp)
      · decide
      · have hx : X n = (n : ℤ) ^ 2 - 1 := by
          have := X_pp hp 0
          rw [zero_add, pow_one] at this
          rw [this]; ring
        have hy : Y n = 1 + (n : ℤ) ^ 2 := by
          have := Y_pp hp 0
          rw [zero_add, pow_one] at this
          rw [this]; simp
        have : (a n : ℤ) = 2 * (n : ℤ) ^ 2 := by
          rw [ha, hx, hy]
          ring
        exact_mod_cast this

end OMA.R_oeis_a072779_R1.ProofH1

theorem OMA.solution : OMA.R_oeis_a072779_R1.H1 := OMA.R_oeis_a072779_R1.ProofH1.solution
