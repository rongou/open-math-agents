import OMAReductions.R_oeis_a364615_R1
import Mathlib

/-! The 27 exponents `j ≤ 1000` with `|2 s(2^j) - 9 ℓ(2^j)| = 1` (`s` = decimal digit sum,
`ℓ` = number of digits) are verified by the kernel with a structural digit loop, proved equal to
`(Nat.digits 10 x).sum` and `.length`; every `9 ≤ k ≤ 1000` has one of them in `[k/2, k)`. -/

namespace OMA.Helpers.A364615H1

/-- Digit sum and digit count of `x` (fuel `f`). -/
def dsl (f : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0, 0))
    (fun _ ih x => cond (Nat.beq x 0) (0, 0) ((ih (x / 10)).1 + x % 10, (ih (x / 10)).2 + 1)) f

theorem dsl_spec : ∀ f x, x < 10 ^ f →
    dsl f x = ((Nat.digits 10 x).sum, (Nat.digits 10 x).length) := by
  intro f
  induction f with
  | zero => intro x hx; simp at hx; subst hx; rfl
  | succ f ih =>
    intro x hx
    have e : dsl (f + 1) x = cond (Nat.beq x 0) (0, 0)
        ((dsl f (x / 10)).1 + x % 10, (dsl f (x / 10)).2 + 1) := rfl
    rw [e]
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · rfl
    have hb : Nat.beq x 0 = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Nat.beq_eq] at h; omega
    rw [hb, cond_false, ih (x / 10) (by rw [pow_succ] at hx; omega),
      Nat.digits_def' (by norm_num) hpos]
    simp only [List.sum_cons, List.length_cons]
    ext <;> simp <;> ring

/-- The exponents. -/
def G : List ℕ := [2, 8, 14, 20, 29, 47, 62, 80, 113, 134, 182, 206, 209, 281, 287, 299, 302, 326, 419, 500, 560, 620, 638, 641, 674, 833, 911]

/-- `|2 s - 9 ℓ| = 1`, as a Boolean on the digit data of `2 ^ j`. -/
def cond1 (j : ℕ) : Bool :=
  Nat.beq (2 * (dsl 1001 (2 ^ j)).1) (9 * (dsl 1001 (2 ^ j)).2 + 1) ||
    Nat.beq (9 * (dsl 1001 (2 ^ j)).2) (2 * (dsl 1001 (2 ^ j)).1 + 1)

theorem allG : G.all cond1 = true := by decide +kernel

theorem cover : (List.range 1001).all (fun k => Nat.blt k 9 ||
    G.any (fun j => Nat.ble k (2 * j) && Nat.blt j k)) = true := by decide +kernel

theorem G_le : G.all (fun j => Nat.ble j 1000) = true := by decide +kernel

end OMA.Helpers.A364615H1

open OMA.Helpers.A364615H1 in
theorem OMA.solution : OMA.R_oeis_a364615_R1.H1 := by
  intro k h9 h1000
  have hk := List.all_eq_true.mp cover k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at hk
  rcases hk with hk | ⟨j, hjG, hj1, hj2⟩
  · omega
  refine ⟨j, hj1, hj2, ?_⟩
  have hc := List.all_eq_true.mp allG j hjG
  have hle := List.all_eq_true.mp G_le j hjG
  simp only [Nat.ble_eq] at hle
  have hlt : 2 ^ j < 10 ^ 1001 :=
    lt_of_lt_of_le (Nat.pow_lt_pow_left (by norm_num) (by omega) : 2 ^ j < 10 ^ j)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold cond1 at hc
  rw [dsl_spec 1001 _ hlt] at hc
  simp only [Bool.or_eq_true, Nat.beq_eq] at hc
  rcases hc with h | h
  · rw [show 2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * ((Nat.digits 10 (2 ^ j)).length : ℤ) = 1 by
      omega]
    rfl
  · rw [show 2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * ((Nat.digits 10 (2 ^ j)).length : ℤ) = -1 by
      omega]
    rfl
