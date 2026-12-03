import OMAStatements.S_oeis_a099188
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert

namespace OMA.P_oeis_a099188

open OMA.S_oeis_a099188

private lemma lower_data {x y t : ℤ} (p : Path x y t) :
    (x : ℝ) + y ≤ Real.sqrt 2 * t ∧ (t - x - y) % 2 = 0 := by
  induction p with
  | zero => simp
  | edge x y t ht he =>
    refine ⟨?_, ?_⟩
    · have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
      have he' : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 = (t : ℝ) ^ 2 := by exact_mod_cast he
      have hr : (Real.sqrt 2 * t) ^ 2 = 2 * (t : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hsq : ((x : ℝ) + y) ^ 2 ≤ (Real.sqrt 2 * t) ^ 2 := by
        nlinarith [sq_nonneg ((x : ℝ) - y)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg 2) ht']
    · have hsq : ∀ a : ℤ, a ^ 2 % 2 = a % 2 := fun a => by
        rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h <;>
          rw [pow_two, Int.mul_emod, h] <;> decide
      have h := congrArg (· % 2) he
      change (x ^ 2 + y ^ 2) % 2 = t ^ 2 % 2 at h
      rw [Int.add_emod, hsq, hsq, hsq] at h; omega
  | join _ _ hp hq => exact ⟨by push_cast; linarith [hp.1, hq.1], by omega⟩

private lemma step {x y t : ℤ} (p : Path x y t) :
    Path (2 * x + y + 2 * t) (x + 2 * y + 2 * t) (2 * x + 2 * y + 3 * t) := by
  induction p with
  | zero => simpa using Path.zero
  | edge x y t ht he =>
    have hnn : 0 ≤ 2 * x + 2 * y + 3 * t := by
      have : (2 * x + 2 * y) ^ 2 ≤ (3 * t) ^ 2 := by nlinarith [sq_nonneg (x - y)]
      nlinarith
    exact Path.edge _ _ _ hnn (by
      have : (2 * x + y + 2 * t) ^ 2 + (x + 2 * y + 2 * t) ^ 2 - (2 * x + 2 * y + 3 * t) ^ 2 =
        x ^ 2 + y ^ 2 - t ^ 2 := by ring
      linarith)
  | join _ _ p q => convert Path.join p q using 1 <;> ring

private lemma combine {n m u v a b : ℤ}
    (pn : Path n n (2 * m)) (pu : Path u u (2 * v)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Path (a * n + b * u) (a * n + b * u) (2 * (a * m + b * v)) := by
  have scale : ∀ {x y t : ℤ}, Path x y t → ∀ k : ℕ, Path (k * x) (k * y) (k * t) := by
    intro x y t p k
    induction k with
    | zero => simpa using Path.zero
    | succ k ih => convert Path.join ih p using 1 <;> (push_cast; ring)
  have pa := scale pn a.toNat
  have pb := scale pu b.toNat
  rw [Int.toNat_of_nonneg ha] at pa; rw [Int.toNat_of_nonneg hb] at pb
  convert Path.join pa pb using 1 <;> ring

private lemma diagonal : ∀ (m : ℕ) (n : ℤ), (m : ℤ) ≤ n → n ^ 2 ≤ 2 * (m : ℤ) ^ 2 →
    Path n n (2 * m) := by
  have s1 : Path 1 1 2 :=
    Path.join (Path.edge 1 0 1 (by decide) (by decide)) (Path.edge 0 1 1 (by decide) (by decide))
  have s4 : Path 4 4 6 :=
    Path.join (Path.edge 3 4 5 (by decide) (by decide)) (Path.edge 1 0 1 (by decide) (by decide))
  have s7 : Path 7 7 10 := by convert step s1 using 1 <;> norm_num
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hmn hs
    by_cases h1 : 3 * n ≤ 4 * (m : ℤ)
    · convert combine (m := 1) (v := 3) s1 s4 (a := 4 * m - 3 * n) (b := n - m)
        (by omega) (by omega) using 1 <;> ring
    by_cases h2 : 5 * n ≤ 7 * (m : ℤ)
    · convert combine (m := 3) (v := 5) s4 s7 (a := 7 * m - 5 * n) (b := 3 * n - 4 * m)
        (by omega) (by omega) using 1 <;> ring
    let n' : ℤ := 3 * n - 4 * m
    let m' : ℤ := 3 * m - 2 * n
    have hmp : 0 ≤ m' := by dsimp [m']; nlinarith
    have hcast := Int.toNat_of_nonneg hmp
    have hp := step (ih m'.toNat (by omega) n' (by omega) (by rw [hcast]; dsimp [m', n']; nlinarith))
    rw [hcast] at hp; dsimp [m', n'] at hp
    convert hp using 1 <;> ring

theorem exact_diagonal (n : ℕ) :
    IsLeast {t : ℤ | Path (n : ℤ) n t} (2 * ⌈(n : ℝ) / Real.sqrt 2⌉) := by
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let m : ℤ := ⌈(n : ℝ) / Real.sqrt 2⌉
  have hm : 0 ≤ m := Int.ceil_nonneg (div_nonneg (Nat.cast_nonneg n) hroot.le)
  have hmn : m ≤ n := Int.ceil_le.mpr (by
    push_cast; exact (div_le_iff₀ hroot).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  have hb : (n : ℝ) ≤ Real.sqrt 2 * m := by
    simpa [mul_comm] using (div_le_iff₀ hroot).1 (Int.le_ceil _)
  have hb' : (n : ℤ) ^ 2 ≤ 2 * m ^ 2 := by
    have : (n : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hroot.le (show (0 : ℝ) ≤ m by exact_mod_cast hm), Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  refine ⟨?_, fun t ht => ?_⟩
  · have hp := diagonal m.toNat n (by omega) (by simpa [Int.toNat_of_nonneg hm] using hb')
    simpa [m, Int.toNat_of_nonneg hm] using hp
  · obtain ⟨hbound, hpar⟩ := lower_data ht
    have hmq : m ≤ t / 2 := Int.ceil_le.mpr ((div_le_iff₀ hroot).2 (by
      have hq : (2 : ℝ) * ((t / 2 : ℤ) : ℝ) = t := by exact_mod_cast (show 2 * (t / 2) = t by omega)
      push_cast at hbound; nlinarith))
    omega

end OMA.P_oeis_a099188

theorem OMA.solution : type_of% @OMA.S_oeis_a099188.main := OMA.P_oeis_a099188.exact_diagonal
