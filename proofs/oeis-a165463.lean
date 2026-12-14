import OMAStatements.S_oeis_a165463
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace R
open Finset

def f (N i : ℕ) : ℤ := jacobiSym i (12 * N + 7)

def A0 (N : ℕ) : ℤ := ∑ i ∈ range (2 * N + 2), f N i
def A1 (N : ℕ) : ℤ := ∑ t ∈ range (2 * N + 1), f N (2 * N + 2 + t)
def A2 (N : ℕ) : ℤ := ∑ t ∈ range (2 * N + 1), f N (4 * N + 3 + t)
def S4 (N : ℕ) : ℤ := ∑ i ∈ range (4 * N + 3), f N i
def S6 (N : ℕ) : ℤ := ∑ i ∈ range (6 * N + 4), f N i

theorem split2 (g : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range (2 * k + 1), g i =
      ∑ t ∈ range (k + 1), g (2 * t) + ∑ t ∈ range k, g (2 * t + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ g (2 * k + 1 + 1),
      Finset.sum_range_succ g (2 * k + 1), ih, Finset.sum_range_succ (fun t => g (2 * t)) (k + 1),
      Finset.sum_range_succ (fun t => g (2 * t + 1)) k, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    ring

theorem split3 (g : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range (3 * k + 1), g i =
      ∑ t ∈ range (k + 1), g (3 * t) + ∑ t ∈ range k, g (3 * t + 1) +
        ∑ t ∈ range k, g (3 * t + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) + 1 = 3 * k + 1 + 1 + 1 + 1 by ring,
      Finset.sum_range_succ g (3 * k + 1 + 1 + 1), Finset.sum_range_succ g (3 * k + 1 + 1),
      Finset.sum_range_succ g (3 * k + 1), ih, Finset.sum_range_succ (fun t => g (3 * t)) (k + 1),
      Finset.sum_range_succ (fun t => g (3 * t + 1)) k,
      Finset.sum_range_succ (fun t => g (3 * t + 2)) k,
      show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, show 3 * k + 2 = 3 * k + 1 + 1 by ring]
    ring

theorem f2 (N t : ℕ) : f N (2 * t) = jacobiSym 2 (12 * N + 7) * f N t := by
  unfold f; push_cast; exact jacobiSym.mul_left _ _ _

theorem f3 (N t : ℕ) : f N (3 * t) = -f N t := by
  unfold f; push_cast
  rw [jacobiSym.mul_left, jacobiSym.mod_right 3 (b := 12 * N + 7) ⟨6 * N + 3, by ring⟩,
    show 4 * (3 : ℤ).natAbs = 12 from rfl, show (12 * N + 7) % 12 = 7 by omega]
  norm_num

theorem f_neg (N a b : ℕ) (h : a + b = 12 * N + 7) : f N a = -f N b := by
  unfold f
  have hm : (a : ℤ) % ((12 * N + 7 : ℕ) : ℤ) = (-(b : ℤ)) % ((12 * N + 7 : ℕ) : ℤ) := by
    rw [show (a : ℤ) = -b + ((12 * N + 7 : ℕ) : ℤ) by push_cast; omega, Int.add_emod_right]
  rw [jacobiSym.mod_left' hm, jacobiSym.neg _ (b := 12 * N + 7) ⟨6 * N + 3, by ring⟩,
    ZMod.χ₄_nat_three_mod_four (n := 12 * N + 7) (by omega)]
  ring

theorem f_per (N a b : ℕ) (h : a + (12 * N + 7) = b) : f N b = f N a := by
  unfold f
  exact jacobiSym.mod_left' (by rw [show (b : ℤ) = a + ((12 * N + 7 : ℕ) : ℤ) by push_cast; omega,
    Int.add_emod_right])

theorem c2 (N : ℕ) : jacobiSym 2 (12 * N + 7) = if N % 2 = 0 then 1 else -1 := by
  rw [jacobiSym.at_two (b := 12 * N + 7) ⟨6 * N + 3, by ring⟩, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

theorem core (N : ℕ) : S4 N = A0 N + A1 N ∧ S6 N = S4 N + A2 N ∧
    S4 N = jacobiSym 2 (12 * N + 7) * (A0 N - A2 N) ∧
    S6 N = -(A0 N - A1 N + A2 N) := by
  have h2 := split2 (f N) (2 * N + 1)
  have h3 := split3 (f N) (2 * N + 1)
  rw [show 2 * (2 * N + 1) + 1 = 4 * N + 3 by ring, show 2 * N + 1 + 1 = 2 * N + 2 by ring] at h2
  rw [show 3 * (2 * N + 1) + 1 = 6 * N + 4 by ring, show 2 * N + 1 + 1 = 2 * N + 2 by ring] at h3
  unfold S4 S6 A0 A1 A2
  refine ⟨by rw [show 4 * N + 3 = (2 * N + 2) + (2 * N + 1) by ring, Finset.sum_range_add],
    by rw [show 6 * N + 4 = (4 * N + 3) + (2 * N + 1) by ring, Finset.sum_range_add], ?_, ?_⟩
  · rw [h2, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_range_reflect (fun t => f N (2 * t + 1)) (2 * N + 1)]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => f2 N t
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      show f N (2 * (2 * N + 1 - 1 - t) + 1) = _
      rw [f_neg N (2 * (2 * N + 1 - 1 - t) + 1) (2 * (4 * N + 3 + t)) (by omega), f2]
  · have e1 : ∀ t ∈ range (2 * N + 1), f N (3 * (2 * N + 1 - 1 - t) + 1) = f N (2 * N + 2 + t) :=
      fun t ht => by
        rw [Finset.mem_range] at ht
        rw [f_neg N (3 * (2 * N + 1 - 1 - t) + 1) (3 * (2 * N + 2 + t)) (by omega), f3, neg_neg]
    have e2 : ∀ t, f N (3 * t + 2) = -f N (4 * N + 3 + t) := fun t => by
      rw [← f_per N (3 * t + 2) (3 * (4 * N + 3 + t)) (by omega), f3]
    rw [h3, ← Finset.sum_range_reflect (fun t => f N (3 * t + 1)) (2 * N + 1),
      Finset.sum_congr rfl e1]
    simp only [f3, e2, Finset.sum_neg_distrib]
    ring

theorem ev (N : ℕ) (h : N % 2 = 0) : S4 N = 2 * A0 N ∧ S6 N = A0 N := by
  obtain ⟨a, b, c, d⟩ := core N
  rw [c2, if_pos h] at c
  constructor <;> linarith

theorem od (N : ℕ) (h : N % 2 = 1) : S4 N = -2 * A0 N ∧ S6 N = -3 * A0 N := by
  obtain ⟨a, b, c, d⟩ := core N
  rw [c2, if_neg (by omega)] at c
  constructor <;> linarith

theorem zi (n : ℕ) : S4 n = 0 ↔ S6 n = 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨a, b⟩ := ev n h; constructor <;> intro <;> linarith
  · obtain ⟨a, b⟩ := od n h; constructor <;> intro <;> linarith

theorem e6 (n : ℕ) :
    ∑ i ∈ range (2 * (3 * n + 1) + 2), jacobiSym i (4 * (3 * n + 1) + 3) = S6 n := by
  rw [show 2 * (3 * n + 1) + 2 = 6 * n + 4 by ring, show 4 * (3 * n + 1) + 3 = 12 * n + 7 by ring]
  rfl

end R

open OMA.S_oeis_a165463 R in
theorem OMA.solution : type_of% @OMA.S_oeis_a165463.main := by
  have z : ∀ n, a165460 n = 0 ↔ a165601 (3 * n + 1) = 0 := fun n => by
    rw [a165601, e6, show a165460 = S4 from rfl]
    exact zi n
  unfold IsInA165463 IsInA165603
  have f : ∀ m : ℕ, (∃ n, m = 12 * n + 7 ∧ a165460 n = 0) → ∃ k, m = 4 * k + 3 ∧ a165601 k = 0 := by
    rintro m ⟨n, rfl, h⟩
    exact ⟨3 * n + 1, by ring, (z n).1 h⟩
  refine ⟨f, fun m => ⟨fun h => ⟨f m h, ?_⟩, ?_⟩⟩
  · obtain ⟨n, rfl, -⟩ := h
    omega
  · rintro ⟨⟨k, rfl, h⟩, hm⟩
    exact ⟨k / 3, by omega, (z _).2 (by rwa [show 3 * (k / 3) + 1 = k by omega])⟩
