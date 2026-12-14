import OMAReductions.R_oeis_a069748_R1_H2_R1
import Mathlib

/-!
Closes the finite band of palindromic bases ending in 9 from 1000 to 999999.
Palindromic symmetry leaves only 210 possible bases in these three lengths.
Their cubes are checked by kernel reduction. The unbounded tail remains open.
Credits @AaronChapman for the finite-band reduction, @Dugongue for the statement,
and @i-kacba and @perturbedmuffin for the parent reduction and its source audit.
-/

namespace PalindromeNineBand
open OMA.S_oeis_a069748

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checked4 : ∀ a : Fin 10,
    ¬ IsPalindrome10 ((Nat.ofDigits 10 [9, a.val, a.val, 9]) ^ 3) := by
  unfold IsPalindrome10
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checked5 : ∀ a b : Fin 10,
    ¬ IsPalindrome10 ((Nat.ofDigits 10 [9, a.val, b.val, a.val, 9]) ^ 3) := by
  unfold IsPalindrome10
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checked6 : ∀ a b : Fin 10,
    ¬ IsPalindrome10 ((Nat.ofDigits 10 [9, a.val, b.val, b.val, a.val, 9]) ^ 3) := by
  unfold IsPalindrome10
  decide +kernel

private theorem short_list (l : List ℕ) (hl : 3 ≤ l.length) (hu : l.length ≤ 5)
    (hd : ∀ x ∈ l, x < 10) (hp : (9 :: l).reverse = 9 :: l) :
    ¬ IsPalindrome10 ((Nat.ofDigits 10 (9 :: l)) ^ 3) := by
  have hlen : l.length = 3 ∨ l.length = 4 ∨ l.length = 5 := by omega
  rcases hlen with hlen | hlen | hlen
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
    have hc : c = 9 := by simpa using congrArg (fun (xs : List ℕ) => xs[(0 : ℕ)]?) hp
    have hb : b = a := by simpa using congrArg (fun (xs : List ℕ) => xs[(1 : ℕ)]?) hp
    subst c; subst b
    exact checked4 ⟨a, hd a (by simp)⟩
  · obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
    have hd9 : d = 9 := by simpa using congrArg (fun (xs : List ℕ) => xs[(0 : ℕ)]?) hp
    have hc : c = a := by simpa using congrArg (fun (xs : List ℕ) => xs[(1 : ℕ)]?) hp
    subst d; subst c
    exact checked5 ⟨a, hd a (by simp)⟩ ⟨b, hd b (by simp)⟩
  · obtain ⟨a, t, ht, htlen⟩ := List.length_eq_succ_iff.mp hlen
    subst l
    obtain ⟨b, c, d, e, rfl⟩ := List.length_eq_four.mp htlen
    have he : e = 9 := by simpa using congrArg (fun (xs : List ℕ) => xs[(0 : ℕ)]?) hp
    have hd0 : d = a := by simpa using congrArg (fun (xs : List ℕ) => xs[(1 : ℕ)]?) hp
    have hc : c = b := by simpa using congrArg (fun (xs : List ℕ) => xs[(2 : ℕ)]?) hp
    subst e; subst d; subst c
    exact checked6 ⟨a, hd a (by simp)⟩ ⟨b, hd b (by simp)⟩

end PalindromeNineBand

open PalindromeNineBand OMA.S_oeis_a069748 in
theorem OMA.solution : OMA.R_oeis_a069748_R1_H2_R1.H2 := by
  intro k d hk hkhi hend _hlen _hcube hpal
  let l := Nat.digits 10 (k / 10)
  have he : Nat.digits 10 k = 9 :: l := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : k ≠ 0), hend]
  have hlo : 3 < (Nat.digits 10 k).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) k).mpr (by simpa using hk)
  have hhi : (Nat.digits 10 k).length ≤ 6 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) k).mpr hkhi
  have hp : (9 :: l).reverse = 9 :: l := by simpa only [IsPalindrome10, he] using hpal
  have hv : Nat.ofDigits 10 (9 :: l) = k := by rw [← he, Nat.ofDigits_digits]
  rw [he, List.length_cons] at hlo hhi
  have h := short_list l (by omega) (by omega)
    (fun x hx => Nat.digits_lt_base (by decide : 1 < 10) hx) hp
  simpa only [hv] using h
