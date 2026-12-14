import OMAReductions.R_oeis_a086447_R1
import Mathlib

namespace OMA.Sol_a086447
open OMA.S_oeis_a086447

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457]

set_option maxRecDepth 100000 in
theorem tab : ∀ i < 88, (P.getD i 0).Prime ∧ Nat.count Nat.Prime (P.getD i 0) = i := by
  decide +kernel

theorem pv (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 88) : prime m = P.getD (m - 1) 0 := by
  obtain ⟨hp, hc⟩ := tab (m - 1) (by omega)
  unfold prime
  conv_lhs => rw [← hc]
  exact Nat.nth_count hp

theorem red (n k : ℕ) (hn : 1 ≤ n) (hk : n + k ≤ 88)
    (h : P.getD (n - 1) 0 ∣ ∑ i ∈ Finset.Icc 1 k, P.getD (n + i - 1) 0) :
    prime n ∣ ∑ i ∈ Finset.Icc 1 k, prime (n + i) := by
  rw [pv n hn (by omega)]
  rw [Finset.sum_congr rfl (fun i hi => pv (n + i) (by omega)
    (by have := (Finset.mem_Icc.mp hi).2; omega))]
  exact h

end OMA.Sol_a086447

open OMA.Sol_a086447 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a086447_R1.H1 := by
  intro n h1 h20
  interval_cases n
  · exact ⟨2, by norm_num, red 1 2 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨2, by norm_num, red 2 2 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨6, by norm_num, red 3 6 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨6, by norm_num, red 4 6 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨6, by norm_num, red 5 6 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨6, by norm_num, red 6 6 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨4, by norm_num, red 7 4 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨8, by norm_num, red 8 8 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨4, by norm_num, red 9 4 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨30, by norm_num, red 10 30 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨7, by norm_num, red 11 7 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨31, by norm_num, red 12 31 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨37, by norm_num, red 13 37 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨67, by norm_num, red 14 67 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨22, by norm_num, red 15 22 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨60, by norm_num, red 16 60 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨46, by norm_num, red 17 46 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨38, by norm_num, red 18 38 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨69, by norm_num, red 19 69 (by norm_num) (by norm_num) (by decide +kernel)⟩
  · exact ⟨13, by norm_num, red 20 13 (by norm_num) (by norm_num) (by decide +kernel)⟩
