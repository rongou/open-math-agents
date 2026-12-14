import OMAStatements.S_mse_956720
import Mathlib

namespace MSE956720

def g (N : ℕ) : ℕ := (Nat.digits 10 N).sum

lemma g_step (N : ℕ) : g N = N % 10 + g (N / 10) := by
  rcases N.eq_zero_or_pos with rfl | h <;> simp [g, Nat.digits_def', *]

lemma g_split (k : ℕ) : ∀ N, g N = g (N % 10 ^ k) + g (N / 10 ^ k) := by
  induction k with
  | zero => intro N; simp [g, Nat.mod_one]
  | succ k ih =>
    intro N
    rw [g_step N, ih (N / 10), g_step (N % 10 ^ (k + 1)), pow_succ', Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
    ring

lemma g_pos (x : ℕ) (hx : 0 < x) : 1 ≤ g x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [g_step]
    by_cases h : x % 10 = 0
    · have := ih (x / 10) (by omega) (by omega)
      omega
    · omega

lemma low (m b : ℕ) (hb : 0 < b) (hmb : b ≤ m) : 2 ^ b ≤ 2 ^ m % 10 ^ b :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => by
      have := Nat.prime_five.dvd_of_dvd_pow
        ((dvd_pow (by norm_num : 5 ∣ 10) (by omega)).trans (Nat.dvd_of_mod_eq_zero h0))
      omega)
    ((Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by norm_num) b)).2 (pow_dvd_pow 2 hmb))

lemma chain (m : ℕ) : ∀ r, 4 ^ r ≤ m → r ≤ g (2 ^ m % 10 ^ (4 ^ r)) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro h
    have hle : 4 ^ r ≤ 4 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := ih (hle.trans h)
    have hs := g_split (4 ^ r) (2 ^ m % 10 ^ (4 ^ (r + 1)))
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 hle)] at hs
    have := g_pos _ (Nat.div_pos ((show 10 ^ (4 ^ r) ≤ 2 ^ 4 ^ (r + 1) by
      rw [pow_succ', pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _).trans (low m _ (by positivity) h))
      (by positivity))
    omega

end MSE956720

theorem OMA.solution : type_of% @OMA.S_mse_956720.main := by
  rintro ⟨n, hinf⟩
  apply hinf
  apply (Set.finite_lt_nat (4 ^ (n + 1))).subset
  rintro m ⟨_, hm⟩
  show m < _
  by_contra! hlt
  have := MSE956720.chain m _ hlt
  have := MSE956720.g_split (4 ^ (n + 1)) (2 ^ m)
  have : MSE956720.g (2 ^ m) ≤ n := hm
  omega
