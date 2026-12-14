import OMAReductions.R_oeis_a370394_R1_H2_R1

/-!
For A370394, each accelerated step divides an even term by three, first
applying the odd rule if necessary. On each residue modulo 2 * 3^12 the
first twelve accelerated steps act affinely in the quotient. In 2004 of
the 2187 residue classes inside n = 405 mod 486, an affine image has slope
at most the starting slope and a strictly smaller constant term within
twenty applications of the original map. The three
remaining lists use the shorter period 729 in the quotient n / 486 and
correspond to nine, ten and eleven odd rules respectively.
-/

namespace OMA.R_oeis_a370394_R1_H2_R1_H3_R1

open OMA.S_oeis_a370394

/-- Residues still needing descent after 9 odd rules in twelve accelerated steps. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 486 = 405 → (n / 486) % 729 ∈ ([10, 22, 28, 38, 46, 52, 123, 127, 145, 154, 157, 163,
      173, 181, 187, 199, 211, 217, 235, 241, 254, 262, 285, 289,
      334, 346, 352, 376, 397, 415, 416, 420, 424, 427, 433, 451,
      457, 474, 478, 577, 578, 586, 589, 595, 609, 619, 690, 713] : List ℕ) →
    ∃ k : ℕ, f^[k] n < n

/-- Residues still needing descent after 10 odd rules in twelve accelerated steps. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 486 = 405 → (n / 486) % 729 ∈ ([91, 103, 109, 133, 316, 366, 532, 559, 640, 659, 667, 721] : List ℕ) →
    ∃ k : ℕ, f^[k] n < n

/-- Residues still needing descent after 11 odd rules in twelve accelerated steps. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 486 = 405 → (n / 486) % 729 ∈ ([73] : List ℕ) →
    ∃ k : ℕ, f^[k] n < n

/-- Quotients in a fixed residue class follow the same branch while the
coefficient remains a multiple of six. -/
lemma affine_step (m : ℕ) (z : ℕ × ℕ) :
    let a := z.1
    let b := z.2
    let z' := if a % 6 = 0 then
      if b % 2 = 1 then (5 * a, 5 * b + 1) else (a / 3, b / 3)
      else z
    ∃ k : ℕ, k ≤ 1 ∧ f^[k] (a * m + b) = z'.1 * m + z'.2 := by
  obtain ⟨a,b⟩ := z
  dsimp only
  by_cases h : a % 6 = 0
  · obtain ⟨c, rfl⟩ : ∃ c, a = 6 * c := ⟨a / 6, by omega⟩
    let u := c * m
    have ha : 6 * c * m = 6 * u := by dsimp [u]; ring
    by_cases ho : b % 2 = 1
    · refine ⟨1, by decide, ?_⟩
      simp only [h, ho, if_true, Function.iterate_one, f, ha]
      rw [if_pos (show (6 * u + b) % 2 = 1 by omega)]
      dsimp [u]
      ring
    · refine ⟨1, by decide, ?_⟩
      simp only [h, ho, if_true, if_false, Function.iterate_one, f, ha]
      rw [if_neg (by omega)]
      have hv : 6 * c / 3 = 2 * c := by omega
      rw [hv, show 6 * u = 3 * (2 * u) by omega, Nat.mul_add_div (by decide : 0 < 3)]
      dsimp [u]
      ring
  · exact ⟨0, by decide, by simp [h]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma descent_or_exception (n : ℕ) (hn : n % 486 = 405) :
    (∃ k : ℕ, k ≤ 20 ∧ f^[k] n < n) ∨
      (n / 486) % 729 ∈ ([10, 22, 28, 38, 46, 52, 123, 127, 145, 154, 157, 163,
      173, 181, 187, 199, 211, 217, 235, 241, 254, 262, 285, 289,
      334, 346, 352, 376, 397, 415, 416, 420, 424, 427, 433, 451,
      457, 474, 478, 577, 578, 586, 589, 595, 609, 619, 690, 713] : List ℕ) ∨
      (n / 486) % 729 ∈ ([91, 103, 109, 133, 316, 366, 532, 559, 640, 659, 667, 721] : List ℕ) ∨
      (n / 486) % 729 ∈ ([73] : List ℕ) := by
  let advance (z : ℕ × ℕ) : ℕ × ℕ := if z.1 % 6 = 0 then
    if z.2 % 2 = 1 then (5 * z.1, 5 * z.2 + 1) else (z.1 / 3, z.2 / 3)
    else z
  let init (j : ℕ) : ℕ × ℕ := (1062882, 486*j+405)
  have table : ∀ j : Fin 2187,
      (∃ t : Fin 21, let z := advance^[t.val] (init j.val)
                     z.1 ≤ 1062882 ∧ z.2 < 486*j.val+405) ∨
      j.val % 729 ∈ ([10, 22, 28, 38, 46, 52, 123, 127, 145, 154, 157, 163,
      173, 181, 187, 199, 211, 217, 235, 241, 254, 262, 285, 289,
      334, 346, 352, 376, 397, 415, 416, 420, 424, 427, 433, 451,
      457, 474, 478, 577, 578, 586, 589, 595, 609, 619, 690, 713] : List ℕ) ∨
      j.val % 729 ∈ ([91, 103, 109, 133, 316, 366, 532, 559, 640, 659, 667, 721] : List ℕ) ∨
      j.val % 729 ∈ ([73] : List ℕ) := by
    decide +kernel
  let j : Fin 2187 := ⟨(n/486)%2187, Nat.mod_lt _ (by decide)⟩
  rcases table j with ⟨t, ht⟩ | hr | hr | hr
  · left
    let m := n/1062882
    have hn' : n = 1062882 * m + (486*j.val+405) := by dsimp [m,j]; omega
    have orbit (d : ℕ) (z : ℕ × ℕ) : ∃ k : ℕ, k ≤ d ∧
        f^[k] (z.1*m+z.2) = (advance^[d] z).1*m+(advance^[d] z).2 := by
      induction d generalizing z with
      | zero => exact ⟨0, le_rfl, rfl⟩
      | succ d ih =>
        obtain ⟨s, hsb, hs⟩ := affine_step m z
        obtain ⟨k, hkb, hk⟩ := ih (advance z)
        exact ⟨k+s, by omega, by rw [Function.iterate_add_apply, hs]; exact hk⟩
    obtain ⟨k,hkb,hk⟩ := orbit t.val (init j.val)
    refine ⟨k, hkb.trans (by have := t.isLt; omega), ?_⟩
    change f^[k] (1062882 * m + (486*j.val+405)) = _ at hk
    conv_lhs => rw [hn', hk]
    exact (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right m ht.1) ht.2).trans_le hn'.ge
  · right; left
    change ((n/486)%2187)%729 ∈ _ at hr
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 2187)] using hr
  · right; right; left
    change ((n/486)%2187)%729 ∈ _ at hr
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 2187)] using hr
  · right; right; right
    change ((n/486)%2187)%729 ∈ _ at hr
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 2187)] using hr

theorem main : H1 → H2 → H3 → OMA.R_oeis_a370394_R1_H2_R1.H3 := by
  intro h1 h2 h3 n hn
  rcases descent_or_exception n hn with ⟨k, _, hk⟩ | h | h | h
  · exact ⟨k,hk⟩
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h

end OMA.R_oeis_a370394_R1_H2_R1_H3_R1
