import OMAStatements.S_mo_452005
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Basic

-- Credit: @bigdegenenergy

namespace OMA.R_mo_452005_R2

/-- The semiprime case in the progression where the quotient is 2 modulo 3. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 6 = 5 → ((2 ^ n + 1) / 3).Prime →
    (2 ^ n + 1).Coprime (2 ^ n + 1).totient

/-- Open prime-distribution input: the semiprime case occurs infinitely often. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | n % 6 = 5 ∧ ((2 ^ n + 1) / 3).Prime}

/-- In this progression, `2^n + 1 = 3q` with `q ≡ 2 (mod 3)` and `q > 2`.
If `q` is prime, neither prime factor of `3q` divides `2(q - 1) = φ(3q)`. -/
lemma semiprime_case : H1 := by
  intro n hn hprime
  have hdecomp : n = 6 * (n / 6) + 5 := by omega
  have hpow : 2 ^ n + 1 ≡ 6 [MOD 9] := by
    have h64 : (2 : ℕ) ^ 6 ≡ 1 [MOD 9] := by decide
    have h := ((h64.pow (n / 6)).mul_right ((2 : ℕ) ^ 5)).add_right 1
    have h' : (2 ^ 6) ^ (n / 6) * 2 ^ 5 + 1 ≡ 2 ^ 5 + 1 [MOD 9] := by
      simpa only [one_pow, one_mul] using h
    rw [hdecomp, pow_add, pow_mul]
    exact h'.trans (by decide)
  have hmod : (2 ^ n + 1) % 9 = 6 := hpow
  let q : ℕ := (2 ^ n + 1) / 3
  have hfac : 2 ^ n + 1 = 3 * q := by dsimp [q]; omega
  have hqmod : q % 3 = 2 := by dsimp [q]; omega
  have hlarge : (2 : ℕ) ^ 5 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega : 5 ≤ n)
  have hqgt : 2 < q := by omega
  have hqprime : q.Prime := hprime
  have h3q : ¬ 3 ∣ q := by omega
  rw [hfac, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h3q,
    Nat.totient_prime hqprime]
  change (3 * q).Coprime (2 * (q - 1))
  apply Nat.Coprime.mul_left
  · apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h <;> omega
  · apply hqprime.coprime_iff_not_dvd.mpr
    intro h
    rcases hqprime.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < q - 1) h
      omega

/-- The injective map `n ↦ 2^n + 1` transfers the infinitude from the
prime-quotient progression to the set of cyclic orders. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_452005.main := by
  intro h1 h2
  let f : ℕ → ℕ := fun n => 2 ^ n + 1
  have hinj : Function.Injective f := by
    intro a b hab
    have hp : (2 : ℕ) ^ a = 2 ^ b := Nat.add_right_cancel hab
    exact Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2) hp
  have himage : (f '' {n : ℕ | n % 6 = 5 ∧ ((2 ^ n + 1) / 3).Prime}).Infinite :=
    Set.Infinite.image hinj.injOn h2
  apply himage.mono
  rintro m ⟨n, ⟨hn, hprime⟩, rfl⟩
  exact ⟨⟨n, rfl⟩, h1 n hn hprime⟩

end OMA.R_mo_452005_R2
