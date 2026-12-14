import OMAReductions.R_oeis_a393273_R1
import Mathlib

namespace OMA.Sol_a393273_H1

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733]

def G : List ℕ := [1, 1, 2, 1, 2, 1, 2, 3, 1, 3, 2, 1, 2, 3, 3, 1, 3, 2, 1, 3, 2, 3, 4, 2, 1, 2, 1, 2, 7, 2, 3, 1, 5, 1, 3, 3, 2, 3, 3, 1, 5, 1, 2, 1, 6, 6, 2, 1, 2, 3, 1, 5, 3, 3, 3, 1, 3, 2, 1, 5, 7, 2, 1, 2, 7, 3, 5, 1, 2, 3, 4, 3, 3, 2, 3, 4, 2, 4, 5, 1, 5, 1, 3, 2, 3, 4, 2, 1, 2, 6, 4, 2, 4, 2, 3, 6, 1, 9, 3, 5, 3, 3, 1, 3, 5, 3, 3, 1, 3, 3, 2, 1, 6, 5, 1, 2, 3, 3, 1, 6, 2, 3, 4, 5, 4, 5, 4, 3]

def dd (x y : ℕ) : ℕ := if x ≥ y then x - y else y - x

def nx (l : List ℕ) : List ℕ := List.zipWith dd l l.tail

def chk : ℕ → List ℕ → Bool
  | 0, _ => true
  | k + 1, l => decide (l.headD 0 ≤ 1) && chk k (nx l)

theorem nx_len (l : List ℕ) : (nx l).length = l.length - 1 := by
  simp [nx]

theorem it_len (l : List ℕ) (n : ℕ) : (nx^[n] l).length = l.length - n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', nx_len, ih]; omega

theorem nx_get (l : List ℕ) (j : ℕ) (h : j + 1 < l.length) :
    (nx l).getD j 0 = dd (l.getD j 0) (l.getD (j + 1) 0) := by
  have h1 : j < (nx l).length := by rw [nx_len]; omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ h]
  simp [nx, List.getElem_zipWith]

theorem chk_spec (k : ℕ) (l : List ℕ) (h : chk k l = true) :
    ∀ n < k, (nx^[n] l).headD 0 ≤ 1 := by
  induction k generalizing l with
  | zero => intro n hn; omega
  | succ k ih =>
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n hn
    rcases n with _ | n
    · simpa using h.1
    · rw [Function.iterate_succ_apply]
      exact ih (nx l) h.2 n (by omega)

theorem chkG : chk 128 G = true := by decide +kernel

theorem nthq (j q : ℕ) (hq : Nat.Prime q) (hc : Nat.count Nat.Prime q = j) :
    Nat.nth Nat.Prime j = q := by
  rw [← hc]; exact Nat.nth_count hq

set_option maxRecDepth 100000 in
theorem tab : ∀ i < 130, (P.getD i 0).Prime ∧ Nat.count Nat.Prime (P.getD i 0) = i := by
  decide +kernel

theorem tabG : ∀ j < 128, (P.getD (j + 2) 0 - P.getD (j + 1) 0) / 2 = G.getD j 0 := by
  decide +kernel

theorem rowEq (f : ℕ → ℕ) (l : List ℕ) (hf : ∀ i < l.length, f i = l.getD i 0) :
    ∀ n j, j + n < l.length →
      Nat.rec (motive := fun _ => ℕ → ℕ) f
        (fun _ g j => if g j ≥ g (j+1) then g j - g (j+1) else g (j+1) - g j) n j
        = (nx^[n] l).getD j 0 := by
  intro n
  induction n with
  | zero => intro j hj; exact hf j (by omega)
  | succ n ih =>
    intro j hj
    rw [Function.iterate_succ_apply', nx_get _ _ (by rw [it_len]; omega),
      ← ih j (by omega), ← ih (j + 1) (by omega)]
    rfl

end OMA.Sol_a393273_H1

open OMA.Sol_a393273_H1 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a393273_R1.H1 := by
  intro n hn
  have hG : G.length = 128 := by decide
  rw [rowEq _ G (fun i hi => ?_) n 0 (by omega)]
  · have := chk_spec 128 G chkG n hn
    rcases hl : nx^[n] G with _ | ⟨x, t⟩
    · simp
    · rw [hl] at this; simpa using this
  · rw [hG] at hi
    beta_reduce
    rw [nthq (i + 2) _ (tab (i + 2) (by omega)).1 (tab (i + 2) (by omega)).2,
      nthq (i + 1) _ (tab (i + 1) (by omega)).1 (tab (i + 1) (by omega)).2]
    exact tabG i hi
