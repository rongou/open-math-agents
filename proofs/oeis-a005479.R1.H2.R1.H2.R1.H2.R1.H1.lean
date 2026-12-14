import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a005479.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a005479.R1.H2.R1.H2.R1.H2.R1
-- Credit: @MatEE404
-- H1 := explicit proper factors of lucas (2 ^ a) for a = 19, 22, 23, 28
-- Certificate: Fibonacci doubling (fib_add) of the triple (F(n-1), F(n), F(n+1)) reduced mod q.

namespace LucasDoublingQ2
open OMA.S_oeis_a005479

private lemma lucas_succ (m : ℕ) : lucas (m+1) = Nat.fib m + Nat.fib (m+2) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m h₀ h₁ =>
    change lucas (m+1+1) + lucas (m+1) = Nat.fib (m+2) + Nat.fib (m+2+2)
    rw [h₁, h₀, @Nat.fib_add_two (m+2), @Nat.fib_add_two m, show m+1+2 = m+2+1 by omega]
    omega

/-- Triple (F(2^j-1), F(2^j), F(2^j+1)) reduced mod q. -/
private def tri (q : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 1)
  | j + 1 =>
    let t := tri q j
    ((t.1 * t.1 + t.2.1 * t.2.1) % q, (t.2.1 * (t.1 + t.2.2)) % q,
      (t.2.1 * t.2.1 + t.2.2 * t.2.2) % q)

private lemma tri_spec (q j : ℕ) :
    (tri q j).1 ≡ Nat.fib (2^j - 1) [MOD q] ∧ (tri q j).2.1 ≡ Nat.fib (2^j) [MOD q] ∧
      (tri q j).2.2 ≡ Nat.fib (2^j + 1) [MOD q] := by
  induction j with
  | zero => simp [tri, Nat.ModEq]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k, 2^j = k + 1 := ⟨2^j - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
    have e1 : 2^(j+1) - 1 = k + k + 1 := by rw [pow_succ]; omega
    have e2 : 2^(j+1) = k + (k + 1) + 1 := by rw [pow_succ]; omega
    have e3 : 2^(j+1) + 1 = (k + 1) + (k + 1) + 1 := by rw [pow_succ]; omega
    rw [hk] at h1 h2 h3
    rw [show k + 1 - 1 = k by omega] at h1
    rw [show k + 1 + 1 = k + 2 by omega] at h3
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, Nat.fib_add]
      exact (Nat.mod_modEq _ _).trans ((h1.mul h1).add (h2.mul h2))
    · rw [e2, Nat.fib_add, show k + 1 + 1 = k + 2 by omega]
      refine (Nat.mod_modEq _ _).trans ?_
      have := h2.mul (h1.add h3)
      calc (tri q j).2.1 * ((tri q j).1 + (tri q j).2.2)
          ≡ Nat.fib (k+1) * (Nat.fib k + Nat.fib (k+2)) [MOD q] := this
        _ = Nat.fib k * Nat.fib (k+1) + Nat.fib (k+1) * Nat.fib (k+2) := by ring
    · rw [e3, Nat.fib_add, show k + 1 + 1 = k + 2 by omega]
      exact (Nat.mod_modEq _ _).trans ((h2.mul h2).add (h3.mul h3))

private lemma lucas_pow_eq (a : ℕ) : lucas (2^a) = Nat.fib (2^a - 1) + Nat.fib (2^a + 1) := by
  have h : 0 < 2 ^ a := by positivity
  have := lucas_succ (2^a - 1)
  rwa [show 2^a - 1 + 1 = 2^a by omega, show 2^a - 1 + 2 = 2^a + 1 by omega] at this

lemma dvd_lucas (q a : ℕ) (h : ((tri q a).1 + (tri q a).2.2) % q = 0) :
    q ∣ lucas (2^a) := by
  obtain ⟨h1, -, h3⟩ := tri_spec q a
  rw [lucas_pow_eq, Nat.dvd_iff_mod_eq_zero]
  have := (h1.add h3).symm
  unfold Nat.ModEq at this
  rw [this, h]

lemma big_lucas (q a : ℕ) (ha : 19 ≤ a) (hq : q < Nat.fib 60) : q < lucas (2^a) := by
  rw [lucas_pow_eq]
  have : 60 ≤ 2^a + 1 := by
    have : 2^19 ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  have := Nat.fib_mono this
  omega

end LucasDoublingQ2

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1.H1
  have hf : (16074670081 : ℕ) < Nat.fib 60 := by decide +kernel
  refine ⟨⟨LucasDoublingQ2.dvd_lucas _ _ (by decide +kernel), LucasDoublingQ2.big_lucas _ _ (by norm_num) (by omega)⟩,
    ⟨LucasDoublingQ2.dvd_lucas _ _ (by decide +kernel), LucasDoublingQ2.big_lucas _ _ (by norm_num) (by omega)⟩,
    ⟨LucasDoublingQ2.dvd_lucas _ _ (by decide +kernel), LucasDoublingQ2.big_lucas _ _ (by norm_num) (by omega)⟩,
    ⟨LucasDoublingQ2.dvd_lucas _ _ (by decide +kernel), LucasDoublingQ2.big_lucas _ _ (by norm_num) (by omega)⟩⟩
