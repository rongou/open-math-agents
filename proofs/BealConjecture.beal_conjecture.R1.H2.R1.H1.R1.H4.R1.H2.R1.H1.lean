import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Step BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2.R1
-- Credit: @Anthial

/-! Parity island of the (4,4,p) step with p ≡ 3 (mod 4): for coprime odd
`A, B`, positive `C` and prime `p > 2`, `A^4 + B^4 ≠ C^p`.

Every odd fourth power is `1 (mod 16)`, so `A^4 + B^4 ≡ 2 (mod 16)`.
If `C` is even: writing `p = 4k + s`, every even residue `r` has `r^4 ≡ 0`,
so for `k > 0` the power `r^p ≡ 0 (mod 16)`, and for `k = 0` (i.e. `p = 3`)
every even residue satisfies `r^3 ≡ 0` or `8 (mod 16)`. Never `2`.
If `C` is odd: `(C % 16)^4 ≡ 1`, so `C^p ≡ (C % 16)^s (mod 16)` with
`s = p % 4 ∈ {1, 3}`, an odd residue. Never `2`. Pure residues. -/

/-- If `a ≡ 0 (mod 16)` then every positive power of `a` is `0 (mod 16)`. -/
theorem oma_pow16_zero {a n : ℕ} (ha : a % 16 = 0) (hn : 0 < n) : a^n % 16 = 0 := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ha]
    simp

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro A B C p hA hB hC hp hprime hcop hAo hBo heq
  have hA4 : A^4 % 16 = 1 := by
    have : A % 16 = 1 ∨ A % 16 = 3 ∨ A % 16 = 5 ∨ A % 16 = 7 ∨
        A % 16 = 9 ∨ A % 16 = 11 ∨ A % 16 = 13 ∨ A % 16 = 15 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      { rw [Nat.pow_mod, h] }
  have hB4 : B^4 % 16 = 1 := by
    have : B % 16 = 1 ∨ B % 16 = 3 ∨ B % 16 = 5 ∨ B % 16 = 7 ∨
        B % 16 = 9 ∨ B % 16 = 11 ∨ B % 16 = 13 ∨ B % 16 = 15 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      { rw [Nat.pow_mod, h] }
  have hsum : (A^4 + B^4) % 16 = 2 := by
    rw [Nat.add_mod, hA4, hB4]
  have hp3 : 3 ≤ p := by omega
  have hCp : C^p % 16 ≠ 2 := by
    rw [Nat.pow_mod]
    by_cases hCe : C % 2 = 0
    · -- C even
      have : C % 16 = 0 ∨ C % 16 = 2 ∨ C % 16 = 4 ∨ C % 16 = 6 ∨
          C % 16 = 8 ∨ C % 16 = 10 ∨ C % 16 = 12 ∨ C % 16 = 14 := by omega
      rcases this with h | h | h | h | h | h | h | h
      · rw [h, show (0 : ℕ)^p = 0 from Nat.pow_eq_zero.mpr ⟨rfl, (by omega : p ≠ 0)⟩]
        norm_num
      · rw [h]
        have hw : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        rw [hw, pow_add, Nat.pow_mul]
        have h4 : (2 : ℕ)^4 % 16 = 0 := by norm_num
        rcases Nat.eq_zero_or_pos (p / 4) with hz | hz
        · have hlt : p < 4 := ((Nat.div_eq_zero_iff (a := p) (b := 4)).mp hz).resolve_left (by omega : (4 : ℕ) ≠ 0)
          have hs3 : p % 4 = 3 := by omega
          rw [hz, pow_zero, Nat.one_mul, hs3]
          norm_num
        · have hpow : ((2 : ℕ)^4)^(p / 4) % 16 = 0 := oma_pow16_zero h4 hz
          rw [Nat.mul_mod, hpow, Nat.zero_mul, Nat.zero_mod]
          norm_num
      · rw [h]
        have hw : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        rw [hw, pow_add, Nat.pow_mul]
        have h4 : (4 : ℕ)^4 % 16 = 0 := by norm_num
        rcases Nat.eq_zero_or_pos (p / 4) with hz | hz
        · have hlt : p < 4 := ((Nat.div_eq_zero_iff (a := p) (b := 4)).mp hz).resolve_left (by omega : (4 : ℕ) ≠ 0)
          have hs3 : p % 4 = 3 := by omega
          rw [hz, pow_zero, Nat.one_mul, hs3]
          norm_num
        · have hpow : ((4 : ℕ)^4)^(p / 4) % 16 = 0 := oma_pow16_zero h4 hz
          rw [Nat.mul_mod, hpow, Nat.zero_mul, Nat.zero_mod]
          norm_num
      · rw [h]
        have hw : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        rw [hw, pow_add, Nat.pow_mul]
        have h4 : (6 : ℕ)^4 % 16 = 0 := by norm_num
        rcases Nat.eq_zero_or_pos (p / 4) with hz | hz
        · have hlt : p < 4 := ((Nat.div_eq_zero_iff (a := p) (b := 4)).mp hz).resolve_left (by omega : (4 : ℕ) ≠ 0)
          have hs3 : p % 4 = 3 := by omega
          rw [hz, pow_zero, Nat.one_mul, hs3]
          norm_num
        · have hpow : ((6 : ℕ)^4)^(p / 4) % 16 = 0 := oma_pow16_zero h4 hz
          rw [Nat.mul_mod, hpow, Nat.zero_mul, Nat.zero_mod]
          norm_num
      · rw [h]
        have hw : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        rw [hw, pow_add, Nat.pow_mul]
        have h4 : (8 : ℕ)^4 % 16 = 0 := by norm_num
        rcases Nat.eq_zero_or_pos (p / 4) with hz | hz
        · have hlt : p < 4 := ((Nat.div_eq_zero_iff (a := p) (b := 4)).mp hz).resolve_left (by omega : (4 : ℕ) ≠ 0)
          have hs3 : p % 4 = 3 := by omega
          rw [hz, pow_zero, Nat.one_mul, hs3]
          norm_num
        · have hpow : ((8 : ℕ)^4)^(p / 4) % 16 = 0 := oma_pow16_zero h4 hz
          rw [Nat.mul_mod, hpow, Nat.zero_mul, Nat.zero_mod]
          norm_num
      · rw [h]
        have hw : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        rw [hw, pow_add, Nat.pow_mul]
        have h4 : (10 : ℕ)^4 % 16 = 0 := by norm_num
        rcases Nat.eq_zero_or_pos (p / 4) with hz | hz
        · have hlt : p < 4 := ((Nat.div_eq_zero_iff (a := p) (b := 4)).mp hz).resolve_left (by omega : (4 : ℕ) ≠ 0)
          have hs3 : p % 4 = 3 := by omega
          rw [hz, pow_zero, Nat.one_mul, hs3]
          norm_num
        · have hpow : ((10 : ℕ)^4)^(p / 4) % 16 = 0 := oma_pow16_zero h4 hz
          rw [Nat.mul_mod, hpow, Nat.zero_mul, Nat.zero_mod]
          norm_num
      · rw [h]
        have hw : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        rw [hw, pow_add, Nat.pow_mul]
        have h4 : (12 : ℕ)^4 % 16 = 0 := by norm_num
        rcases Nat.eq_zero_or_pos (p / 4) with hz | hz
        · have hlt : p < 4 := ((Nat.div_eq_zero_iff (a := p) (b := 4)).mp hz).resolve_left (by omega : (4 : ℕ) ≠ 0)
          have hs3 : p % 4 = 3 := by omega
          rw [hz, pow_zero, Nat.one_mul, hs3]
          norm_num
        · have hpow : ((12 : ℕ)^4)^(p / 4) % 16 = 0 := oma_pow16_zero h4 hz
          rw [Nat.mul_mod, hpow, Nat.zero_mul, Nat.zero_mod]
          norm_num
      · rw [h]
        have hw : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        rw [hw, pow_add, Nat.pow_mul]
        have h4 : (14 : ℕ)^4 % 16 = 0 := by norm_num
        rcases Nat.eq_zero_or_pos (p / 4) with hz | hz
        · have hlt : p < 4 := ((Nat.div_eq_zero_iff (a := p) (b := 4)).mp hz).resolve_left (by omega : (4 : ℕ) ≠ 0)
          have hs3 : p % 4 = 3 := by omega
          rw [hz, pow_zero, Nat.one_mul, hs3]
          norm_num
        · have hpow : ((14 : ℕ)^4)^(p / 4) % 16 = 0 := oma_pow16_zero h4 hz
          rw [Nat.mul_mod, hpow, Nat.zero_mul, Nat.zero_mod]
          norm_num
    · -- C odd: (C % 16)^4 ≡ 1, so C^p ≡ (C % 16)^(p % 4) (mod 16), an odd residue
      have ho : C % 2 = 1 := by omega
      have hc4 : C^4 % 16 = 1 := by
        have : C % 16 = 1 ∨ C % 16 = 3 ∨ C % 16 = 5 ∨ C % 16 = 7 ∨
            C % 16 = 9 ∨ C % 16 = 11 ∨ C % 16 = 13 ∨ C % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;>
          { rw [Nat.pow_mod, h] }
      have hred : (C % 16)^p % 16 = (C % 16)^(p % 4) % 16 := by
        have hw : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        rw [hw, pow_add, Nat.mul_mod]
        have h4 : (C % 16)^4 % 16 = 1 := by
          rw [← Nat.pow_mod]
          exact hc4
        have hh : ∀ k : ℕ, ((C % 16)^4)^k % 16 = 1 := by
          intro k
          induction k with
          | zero => rfl
          | succ j ih => rw [pow_succ, Nat.mul_mod, ih, h4, Nat.mul_one]
        rw [Nat.pow_mul, hh (p / 4), Nat.one_mul, Nat.mod_mod]
        have hs4 : (4 * (p / 4) + p % 4) % 4 = p % 4 := by
          omega
        rw [hs4]
      rw [hred]
      have hs : p % 4 = 1 ∨ p % 4 = 3 := by
        have ho2 : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
        omega
      rcases hs with h1 | h3
      · rw [h1, pow_one]
        have : C % 16 = 1 ∨ C % 16 = 3 ∨ C % 16 = 5 ∨ C % 16 = 7 ∨
            C % 16 = 9 ∨ C % 16 = 11 ∨ C % 16 = 13 ∨ C % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;>
          rw [h] <;> norm_num
      · rw [h3]
        have : C % 16 = 1 ∨ C % 16 = 3 ∨ C % 16 = 5 ∨ C % 16 = 7 ∨
            C % 16 = 9 ∨ C % 16 = 11 ∨ C % 16 = 13 ∨ C % 16 = 15 := by omega
        rcases this with h | h | h | h | h | h | h | h <;>
          rw [h] <;> norm_num
  rw [heq] at hsum
  exact hCp hsum
