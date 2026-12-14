import OMAStatements.S_oeis_a182209
import Mathlib

/-!
Shevelev's observation in A182209 covers both residues 0 and 1. We prove
that version for every natural number. The first Lean proof of the odd
case, PR #62674, used five-bit blocks. Padding the low word with zeros
gives additivity of distance directly from the decomposition of digits.
Within each block, a failed endpoint has a witness in that block. At
either good endpoint the witness can be taken in the block of the start.
-/

namespace OMA.HammingBlocks
open OMA.S_oeis_a182209

private theorem splitDistance (a b : ℕ) :
    D a b = D (a / 32) (b / 32) + D (a % 32) (b % 32) := by
  let x := a ^^^ b
  have hr := Nat.xor_mod_two_pow (a := a) (b := b) (n := 5)
  have hq := Nat.xor_div_two_pow (a := a) (b := b) (n := 5)
  unfold D
  rw [← hq, ← hr]
  change (Nat.digits 2 x).sum = (Nat.digits 2 (x / 32)).sum + (Nat.digits 2 (x % 32)).sum
  by_cases h : x / 32 = 0
  · simp [h, Nat.mod_eq_of_lt (show x < 32 by omega)]
  have len := (Nat.digits_length_le_iff (by decide : 1 < 2) (x % 32) (k := 5)).mpr (by omega)
  have eq := Nat.digits_append_zeroes_append_digits (n := x % 32)
    (k := 5 - (Nat.digits 2 (x % 32)).length) (by decide : 1 < 2) (Nat.pos_of_ne_zero h)
  rw [Nat.add_sub_of_le len] at eq
  simpa [Nat.mod_add_div, add_comm] using (congrArg List.sum eq).symm

private theorem positive {a b : ℕ} (hne : a ≠ b) : 0 < D a b := by
  have hn : a ^^^ b ≠ 0 := by
    intro he
    apply hne
    simpa [← Nat.xor_assoc] using congrArg (a ^^^ ·) he.symm
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem _, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)⟩

private theorem inside {a b : ℕ} (hq : a / 32 = b / 32) :
    D a b = D (a % 32) (b % 32) := by
  rw [splitDistance a b, hq]
  simp [D]

private theorem bad : ∀ c < 32, 1 < c → ∃ r < c,
    2 ≤ D r c ∧ D r c ≤ 3 ∧ ∀ s < c, r < s → D r s ≠ D r c := by decide +kernel

private theorem jump : ∀ (r : Fin 32) (c : Fin 2) (d : Fin 4),
    2 ≤ d.val → D r c < d.val → ∃ j : Fin 8, 0 < j.val ∧ r.val + j.val < 32 ∧
    D r (r.val + j.val) = d.val := by decide +kernel

/-- A witness at either exceptional residue is within seven of the start. -/
theorem nearby {n m : ℕ} (hc : n % 32 ≤ 1) (hm : m < n)
    (hd : 2 ≤ D m n) (hu : D m n ≤ 3) :
    ∃ j : Fin 8, 0 < j.val ∧ m + j.val < n ∧ D m (m + j.val) = D m n := by
  have q : m / 32 < n / 32 := by
    by_contra! h
    have eq := inside (show m / 32 = n / 32 by omega)
    have small : ∀ i < 2, ∀ j < 2, D i j ≤ 1 := by decide
    have := small (m % 32) (by omega) (n % 32) (by omega)
    omega
  have lt : D (m % 32) (n % 32) < D m n := by
    have := positive q.ne
    rw [splitDistance m n]
    omega
  obtain ⟨j, hj, bound, eq⟩ := jump ⟨m % 32, by omega⟩ ⟨n % 32, by omega⟩
    ⟨D m n, by omega⟩ hd lt
  change m % 32 + j.val < 32 at bound
  refine ⟨j, hj, by omega, ?_⟩
  rw [inside (show m / 32 = (m + j.val) / 32 by omega),
    show (m + j.val) % 32 = m % 32 + j.val by omega]
  exact eq

theorem classify (n : ℕ) : S 3 n ↔ n % 32 ≤ 1 := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨r, hr, hd, hu, stop⟩ := bad _ (Nat.mod_lt n (by decide)) hc
    let m := 32 * (n / 32) + r
    have rem : m % 32 = r := by dsimp [m]; omega
    have q : m / 32 = n / 32 := by dsimp [m]; omega
    have dist : D m n = D r (n % 32) := by rw [inside q, rem]
    obtain ⟨s, hs, hs', eq⟩ := h m (by dsimp [m]; omega) (dist ▸ hd) (dist ▸ hu)
    rw [inside (show m / 32 = s / 32 by omega), rem, dist] at eq
    exact stop _ (by omega) (by omega) eq
  · intro hc m hm hd hu
    obtain ⟨j, hj, lt, eq⟩ := nearby hc hm hd hu
    exact ⟨m + j.val, by omega, lt, eq⟩

end OMA.HammingBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a182209.main := by
  rintro n ⟨u, hu⟩ _
  rw [OMA.HammingBlocks.classify]
  constructor
  · intro h
    exact ⟨n / 32, by omega⟩
  · rintro ⟨t, rfl⟩
    omega
