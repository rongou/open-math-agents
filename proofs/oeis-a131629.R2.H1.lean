import OMAReductions.R_oeis_a131629_R2
import Mathlib

-- Step oeis-a131629.R2.H1: 3^84 has no digit 3 (full kernel digit walk); for 84 < k <= 16000 a digit 3 occurs among the last 200 decimal digits of 3^k (structural digit walk, in chunks) (9 kernel chunks).

namespace OMAHelp_dg

/-- Scan the low-order base-`b` digits of `x` (at most `f` of them), erasing each digit seen
from the list `t`; succeed once `t` is empty. -/
def scanL (b : ℕ) (t : List ℕ) (x : ℕ) : ℕ → Bool
  | 0 => t.isEmpty
  | f + 1 => if t.isEmpty then true else if x = 0 then false else scanL b (t.erase (x % b)) (x / b) f

lemma scanL_spec (b : ℕ) (hb : 1 < b) : ∀ f t x, scanL b t x f = true → ∀ d ∈ t, d ∈ Nat.digits b x := by
  intro f
  induction f with
  | zero =>
    intro t x h d hd
    simp only [scanL, List.isEmpty_iff] at h
    subst h
    simp at hd
  | succ f ih =>
    intro t x h d hd
    simp only [scanL] at h
    split_ifs at h with h1 h2
    · rw [List.isEmpty_iff] at h1
      subst h1
      simp at hd
    · rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h2)]
      by_cases hdx : d = x % b
      · subst hdx
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h d ((List.mem_erase_of_ne hdx).2 hd))

lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this

/-- Check that no base-`b` digit of `x` equals `d`, walking at most `f` digits. -/
def noD (b d x : ℕ) : ℕ → Bool
  | 0 => decide (x = 0)
  | f + 1 => if x = 0 then true else decide (x % b ≠ d) && noD b d (x / b) f

lemma noD_spec (b d : ℕ) (hb : 1 < b) : ∀ f x, noD b d x f = true → d ∉ Nat.digits b x := by
  intro f
  induction f with
  | zero =>
    intro x h
    simp only [noD, decide_eq_true_eq] at h
    subst h
    simp
  | succ f ih =>
    intro x h
    simp only [noD] at h
    split_ifs at h with h1
    · subst h1
      simp
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h1)]
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => h.1 e.symm, ih _ h.2⟩

end OMAHelp_dg

namespace OMAHelp_ck

open OMAHelp_dg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck1 : ∀ i < 85, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (0 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck2 : ∀ i < 2000, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (85 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck3 : ∀ i < 2000, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (2085 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck4 : ∀ i < 2000, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (4085 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck5 : ∀ i < 2000, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (6085 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck6 : ∀ i < 2000, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (8085 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck7 : ∀ i < 2000, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (10085 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck8 : ∀ i < 2000, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (12085 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck9 : ∀ i < 1916, ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) (14085 + i) := by decide +kernel

end OMAHelp_ck

open OMAHelp_dg in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a131629_R2.H1 := by
  have r0 : ∀ n < 0, (fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 0 85 r0 OMAHelp_ck.ck1
  have r2 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 85 2000 r1 OMAHelp_ck.ck2
  have r3 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 2085 2000 r2 OMAHelp_ck.ck3
  have r4 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 4085 2000 r3 OMAHelp_ck.ck4
  have r5 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 6085 2000 r4 OMAHelp_ck.ck5
  have r6 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 8085 2000 r5 OMAHelp_ck.ck6
  have r7 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 10085 2000 r6 OMAHelp_ck.ck7
  have r8 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 12085 2000 r7 OMAHelp_ck.ck8
  have r9 := ext_range ((fun k => 84 < k → scanL 10 [3] (3 ^ k) 200 = true)) 14085 1916 r8 OMAHelp_ck.ck9
  have key : ∀ k < 16001, 84 < k → scanL 10 [3] (3 ^ k) 200 = true := fun n hn => r9 n (by omega)
  refine ⟨noD_spec 10 3 (by norm_num) 100 _ (by decide +kernel), fun k h1 h2 => ?_⟩
  exact scanL_spec 10 (by norm_num) 200 [3] _ (key k (by omega) h1) 3 List.mem_cons_self
