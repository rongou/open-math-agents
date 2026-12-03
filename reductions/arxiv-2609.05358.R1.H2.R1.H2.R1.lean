import OMAReductions.R_arxiv_2609_05358_R1_H2_R1
import Mathlib

/-!
For a small ratio between the first two moves, write `b = a+d`.
At winding number two, write `c = 2*(a+b)+r` with `0 < r < d < a`.
Manabe's Conjecture 52 predicts that this angle is inadmissible.
This reduction excludes every positive pure period when `d+r < a`
or `a+r < 2*d`. The residual keeps every other parameter.

A hypothetical period would extend the initial outcome word through a finite
window to its left. The first two blocks of losing positions force the
contradiction below: a position loses exactly when all of its options win.
The signed offsets are evaluated at a sufficiently large multiple of the
period, so every required option exists.

Source: Hikaru Manabe, *Purely Periodic Three-move Subtraction Games*,
arXiv:2609.05358v2, Section 6. Proposition 55 handles small least periods,
and Remark 53 and the discussion after Conjecture 56 separate the known
subfamilies. Zhang's ultimately bipartite lines do not cover these ranges.
-/

namespace OMA.SubtractionWindingTwo
open OMA.S_arxiv_2609_05358

private theorem grundy_zero (S : Finset ℕ) (x : ℕ) :
    grundy S x = 0 ↔ ∀ s ∈ S, 0 < s → s ≤ x → grundy S (x - s) ≠ 0 := by
  rw [grundy, mex, Nat.find_eq_zero]
  constructor
  · intro h s hs hs0 hsx h0
    exact h (Finset.mem_image.mpr ⟨⟨s, Finset.mem_filter.mpr ⟨hs, hs0, hsx⟩⟩,
      Finset.mem_attach _ _, h0⟩)
  · intro h hmem
    obtain ⟨⟨s, hs⟩, -, h0⟩ := Finset.mem_image.mp hmem
    obtain ⟨hsS, hs0, hsx⟩ := Finset.mem_filter.mp hs
    exact h s hsS hs0 hsx h0

set_option maxHeartbeats 1500000 in
/-- Two ranges in the second winding with no purely periodic game. -/
theorem not_periodic (a d r : ℕ) (hr : 0 < r) (hrd : r < d) (hda : d < a)
    (hslab : d + r < a ∨ a + r < 2*d) :
    ¬ ∃ p ≥ 1, ∀ x, grundy {a, a + d, 4*a + 2*d + r} (x+p) =
      grundy {a, a+d, 4*a+2*d+r} x := by
  classical
  rintro ⟨p, hp, hper⟩
  let b := a+d
  let c := 4*a+2*d+r
  let S : Finset ℕ := {a,b,c}
  have ha : 0 < a := by omega
  have hab : a < b := by dsimp [b]; omega
  have hbc : b < c := by dsimp [b,c]; omega
  have hc : 0 < c := by omega
  change ∀ x, grundy S (x+p) = grundy S x at hper
  have mulPeriod (k x : ℕ) : grundy S (x+k*p) = grundy S x := by
    induction k with
    | zero => simp
    | succ j hj => rw [Nat.succ_mul, ← Nat.add_assoc, hper, hj]
  let K := 20*c
  have hK : K ≤ K*p := Nat.le_mul_of_pos_right _ hp
  let P (x : ℤ) := grundy S ((K*p : ℕ) + x).toNat = 0
  have recP (x : ℤ) (hx : -(19*(c : ℤ)) ≤ x) :
      P x ↔ ∀ s ∈ S, ¬P (x-(s : ℤ)) := by
    dsimp only [P]
    rw [grundy_zero]
    refine forall₂_congr fun s hs => ?_
    have hs' : 0 < s ∧ s ≤ c := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with h|h|h <;> omega
    have hk' : (20 * c : ℕ) ≤ K*p := hK
    have he : ((↑(K*p) : ℤ)+x).toNat-s = ((↑(K*p) : ℤ)+ (x-↑s)).toNat := by omega
    have hle : s ≤ ((↑(K*p) : ℤ)+x).toNat := by omega
    rw [he]
    exact ⟨fun h => h hs'.1 hle, fun h _ _ => h⟩
  have forbid (x y : ℤ) (s : ℕ) (hx : -(19*(c : ℤ)) ≤ x) (hs : s ∈ S)
      (hy : y = x-↑s) (_ : -(19*(c : ℤ)) ≤ y) (h : P x) : ¬ P y := by
    subst y
    exact (recP x hx).mp h s hs
  have forbidForward (x y : ℤ) (s : ℕ) (_ : -(19*(c : ℤ)) ≤ x) (hs : s ∈ S)
      (hx : x = y-↑s) (hy : -(19*(c : ℤ)) ≤ y) (h : P x) : ¬ P y := by
    subst x
    exact fun hyP => (recP y hy).mp hyP s hs h
  have allN (x : ℤ) (hx : -(19*(c : ℤ)) ≤ x)
      (h1 : ¬P (x-↑a)) (h2 : ¬P (x-↑b)) (h3 : ¬P (x-↑c)) : P x := by
    apply (recP x hx).mpr
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h|h|h <;> rwa [h]
  have forced (x y : ℤ) (s : ℕ) (hx : -(19*(c : ℤ)) ≤ x) (hs : s ∈ S)
      (hy : y = x-↑s) (_ : -(19*(c : ℤ)) ≤ y) (h : ¬P x)
      (hoth : ∀ t ∈ S, t ≠ s → ¬P (x-↑t)) : P y := by
    subst y
    by_contra hn
    exact h ((recP x hx).mpr (fun t ht => by
      by_cases he : t=s
      · rwa [he]
      · exact hoth t ht he))
  have small (x : ℕ) (hx : x < a) : grundy S x = 0 := by
    rw [grundy_zero]
    intro s hs _ hle
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h|h|h <;> omega
  have winning (x : ℕ) (hx : a ≤ x) (hx' : x < a+b) : grundy S x ≠ 0 := by
    intro h
    by_cases hi : x < 2*a
    · exact (grundy_zero S x).mp h a (by simp [S]) ha hx (small _ (by omega))
    · have hl : b ≤ x := by dsimp [b]; omega
      exact (grundy_zero S x).mp h b (by simp [S]) (by omega) hl (small _ (by omega))
  have repeatSmall (x : ℕ) (hx : a+b ≤ x) (hx' : x < 2*a+b) :
      grundy S x = 0 := by
    rw [grundy_zero]
    intro s hs _ hle
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h|h|h
    · rw [h]
      exact winning _ (by omega) (by omega)
    · rw [h]
      exact winning _ (by omega) (by dsimp [b]; omega)
    · dsimp [b,c] at *
      omega
  have reduceP (x : ℤ) (hx : 0 ≤ x) : P x ↔ grundy S x.toNat = 0 := by
    have he : ((↑(K*p) : ℤ)+x).toNat = x.toNat+K*p := by omega
    dsimp only [P]
    rw [he, mulPeriod]
  have initial (x : ℤ) (hx : 0 ≤ x) (hx' : x < (a : ℤ)) : P x :=
    (reduceP x hx).mpr (small _ (by omega))
  have second (x : ℤ) (hx : (a : ℤ)+(b : ℤ) ≤ x) (hx' : x < 2*(a : ℤ)+(b : ℤ)) : P x :=
    (reduceP x (by omega)).mpr (repeatSmall _ (by omega) (by omega))
  rcases hslab with hshort | hgap
  · have state0 : P ((a : ℤ) + (-1) * (r : ℤ)) := by
      exact initial ((a : ℤ) + (-1) * (r : ℤ)) (by omega) (by omega)
    have state1 : ¬ P ((-1) * (r : ℤ)) := by
      exact forbid ((a : ℤ) + (-1) * (r : ℤ)) ((-1) * (r : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state0
    have state2 : P ((d : ℤ) + (-1) * (r : ℤ)) := by
      exact initial ((d : ℤ) + (-1) * (r : ℤ)) (by omega) (by omega)
    have state3 : ¬ P ((-1) * (a : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((d : ℤ) + (-1) * (r : ℤ)) ((-1) * (a : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state2
    have state4 : P ((2) * (a : ℤ) + (2) * (d : ℤ)) := by
      exact second ((2) * (a : ℤ) + (2) * (d : ℤ)) (by omega) (by omega)
    have state5 : ¬ P ((-2) * (a : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((2) * (a : ℤ) + (2) * (d : ℤ)) ((-2) * (a : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state4
    have state6 : P ((2) * (a : ℤ) + (d : ℤ)) := by
      exact second ((2) * (a : ℤ) + (d : ℤ)) (by omega) (by omega)
    have state7 : ¬ P ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((2) * (a : ℤ) + (d : ℤ)) ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state6
    have state8 : P ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) := by
      apply forced ((-1) * (a : ℤ) + (-1) * (r : ℤ)) ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state3
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (a : ℤ) + (-1) * (r : ℤ)) - (a : ℤ) = ((-2) * (a : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state5
      · rw [h, show ((-1) * (a : ℤ) + (-1) * (r : ℤ)) - (b : ℤ) = ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state7
      · exact False.elim (hne h)
    have state9 : ¬ P ((-4) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) := by
      exact forbidForward ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) ((-4) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state8
    have state10 : P ((-1) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) := by
      apply forced ((-1) * (r : ℤ)) ((-1) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state1
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (r : ℤ)) - (a : ℤ) = ((-1) * (a : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state3
      · exact False.elim (hne h)
      · rw [h, show ((-1) * (r : ℤ)) - (c : ℤ) = ((-4) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state9
    have state11 : ¬ P ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((-1) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state10
    have state12 : P ((a : ℤ) + (-1) * (d : ℤ)) := by
      exact initial ((a : ℤ) + (-1) * (d : ℤ)) (by omega) (by omega)
    have state13 : ¬ P ((-1) * (d : ℤ)) := by
      exact forbid ((a : ℤ) + (-1) * (d : ℤ)) ((-1) * (d : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state12
    have state14 : P 0 := by
      exact initial 0 (by omega) (by omega)
    have state15 : ¬ P ((-1) * (a : ℤ) + (-1) * (d : ℤ)) := by
      exact forbid 0 ((-1) * (a : ℤ) + (-1) * (d : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state14
    have state16 : P ((3) * (a : ℤ) + (r : ℤ)) := by
      exact second ((3) * (a : ℤ) + (r : ℤ)) (by omega) (by omega)
    have state17 : ¬ P ((-1) * (a : ℤ) + (-2) * (d : ℤ)) := by
      exact forbid ((3) * (a : ℤ) + (r : ℤ)) ((-1) * (a : ℤ) + (-2) * (d : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state16
    have state18 : P ((-4) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) := by
      apply forced ((-1) * (d : ℤ)) ((-4) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state13
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (d : ℤ)) - (a : ℤ) = ((-1) * (a : ℤ) + (-1) * (d : ℤ)) by (try dsimp [b, c]); omega]; exact state15
      · rw [h, show ((-1) * (d : ℤ)) - (b : ℤ) = ((-1) * (a : ℤ) + (-2) * (d : ℤ)) by (try dsimp [b, c]); omega]; exact state17
      · exact False.elim (hne h)
    have state19 : ¬ P ((-3) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbidForward ((-4) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) ((-3) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state18
    have state20 : ¬ P ((-3) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((a : ℤ) + (-1) * (d : ℤ)) ((-3) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state12
    have state21 : P ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) := by
      apply forced ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state11
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) - (a : ℤ) = ((-3) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state19
      · rw [h, show ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) - (b : ℤ) = ((-3) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state20
      · exact False.elim (hne h)
    have state22 : ¬ P ((-7) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) := by
      exact forbid ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) ((-7) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state21
    have state23 : ¬ P ((-5) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((-4) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) ((-5) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state18
    have state24 : ¬ P ((-1) * (a : ℤ)) := by
      exact forbid 0 ((-1) * (a : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state14
    have state25 : P ((2) * (a : ℤ) + (2) * (d : ℤ) + (r : ℤ)) := by
      exact second ((2) * (a : ℤ) + (2) * (d : ℤ) + (r : ℤ)) (by omega) (by omega)
    have state26 : ¬ P ((-2) * (a : ℤ)) := by
      exact forbid ((2) * (a : ℤ) + (2) * (d : ℤ) + (r : ℤ)) ((-2) * (a : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state25
    have state27 : P ((2) * (a : ℤ) + (d : ℤ) + (r : ℤ)) := by
      exact second ((2) * (a : ℤ) + (d : ℤ) + (r : ℤ)) (by omega) (by omega)
    have state28 : ¬ P ((-2) * (a : ℤ) + (-1) * (d : ℤ)) := by
      exact forbid ((2) * (a : ℤ) + (d : ℤ) + (r : ℤ)) ((-2) * (a : ℤ) + (-1) * (d : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state27
    have state29 : P ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) := by
      apply forced ((-1) * (a : ℤ)) ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state24
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (a : ℤ)) - (a : ℤ) = ((-2) * (a : ℤ)) by (try dsimp [b, c]); omega]; exact state26
      · rw [h, show ((-1) * (a : ℤ)) - (b : ℤ) = ((-2) * (a : ℤ) + (-1) * (d : ℤ)) by (try dsimp [b, c]); omega]; exact state28
      · exact False.elim (hne h)
    have state30 : ¬ P ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state29
    have state31 : P ((-2) * (a : ℤ) + (-2) * (d : ℤ)) := by
      apply forced ((-1) * (a : ℤ) + (-1) * (d : ℤ)) ((-2) * (a : ℤ) + (-2) * (d : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state15
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (a : ℤ) + (-1) * (d : ℤ)) - (a : ℤ) = ((-2) * (a : ℤ) + (-1) * (d : ℤ)) by (try dsimp [b, c]); omega]; exact state28
      · exact False.elim (hne h)
      · rw [h, show ((-1) * (a : ℤ) + (-1) * (d : ℤ)) - (c : ℤ) = ((-5) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state23
    have state32 : ¬ P ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((-2) * (a : ℤ) + (-2) * (d : ℤ)) ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state31
    have state33 : P ((-9) * (a : ℤ) + (-5) * (d : ℤ) + (-2) * (r : ℤ)) := by
      apply forced ((-5) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) ((-9) * (a : ℤ) + (-5) * (d : ℤ) + (-2) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state23
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-5) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) - (a : ℤ) = ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state30
      · rw [h, show ((-5) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) - (b : ℤ) = ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state32
      · exact False.elim (hne h)
    have state34 : ¬ P ((-8) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) := by
      exact forbidForward ((-9) * (a : ℤ) + (-5) * (d : ℤ) + (-2) * (r : ℤ)) ((-8) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state33
    have state35 : ¬ P ((-8) * (a : ℤ) + (-5) * (d : ℤ) + (-2) * (r : ℤ)) := by
      exact forbid ((-4) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) ((-8) * (a : ℤ) + (-5) * (d : ℤ) + (-2) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state18
    have state36 : ¬ P ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) := by
      exact forbid ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state8
    have state37 : P ((-3) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) := by
      apply forced ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) ((-3) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state7
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · exact False.elim (hne h)
      · rw [h, show ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) - (b : ℤ) = ((-3) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state19
      · rw [h, show ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) - (c : ℤ) = ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state36
    have state38 : ¬ P ((-7) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) := by
      exact forbid ((-3) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) ((-7) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state37
    have state39 : P ((-10) * (a : ℤ) + (-5) * (d : ℤ) + (-3) * (r : ℤ)) := by
      apply forced ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) ((-10) * (a : ℤ) + (-5) * (d : ℤ) + (-3) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state36
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) - (a : ℤ) = ((-7) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state38
      · rw [h, show ((-6) * (a : ℤ) + (-3) * (d : ℤ) + (-2) * (r : ℤ)) - (b : ℤ) = ((-7) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state22
      · exact False.elim (hne h)
    have state40 : ¬ P ((-11) * (a : ℤ) + (-6) * (d : ℤ) + (-3) * (r : ℤ)) := by
      exact forbid ((-10) * (a : ℤ) + (-5) * (d : ℤ) + (-3) * (r : ℤ)) ((-11) * (a : ℤ) + (-6) * (d : ℤ) + (-3) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state39
    have state41 : P ((-7) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) := by
      refine allN ((-7) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) (by omega) ?_ ?_ ?_
      · rw [show ((-7) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) - (a : ℤ) = ((-8) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state34
      · rw [show ((-7) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) - (b : ℤ) = ((-8) * (a : ℤ) + (-5) * (d : ℤ) + (-2) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state35
      · rw [show ((-7) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) - (c : ℤ) = ((-11) * (a : ℤ) + (-6) * (d : ℤ) + (-3) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state40
    exact state22 state41
  · have state0 : P ((a : ℤ) + (-1) * (r : ℤ)) := by
      exact initial ((a : ℤ) + (-1) * (r : ℤ)) (by omega) (by omega)
    have state1 : ¬ P ((-1) * (r : ℤ)) := by
      exact forbid ((a : ℤ) + (-1) * (r : ℤ)) ((-1) * (r : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state0
    have state2 : P ((d : ℤ) + (-1) * (r : ℤ)) := by
      exact initial ((d : ℤ) + (-1) * (r : ℤ)) (by omega) (by omega)
    have state3 : ¬ P ((-1) * (a : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((d : ℤ) + (-1) * (r : ℤ)) ((-1) * (a : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state2
    have state4 : P ((2) * (a : ℤ) + (2) * (d : ℤ)) := by
      exact second ((2) * (a : ℤ) + (2) * (d : ℤ)) (by omega) (by omega)
    have state5 : ¬ P ((-2) * (a : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((2) * (a : ℤ) + (2) * (d : ℤ)) ((-2) * (a : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state4
    have state6 : P ((2) * (a : ℤ) + (d : ℤ)) := by
      exact second ((2) * (a : ℤ) + (d : ℤ)) (by omega) (by omega)
    have state7 : ¬ P ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((2) * (a : ℤ) + (d : ℤ)) ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state6
    have state8 : P ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) := by
      apply forced ((-1) * (a : ℤ) + (-1) * (r : ℤ)) ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state3
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (a : ℤ) + (-1) * (r : ℤ)) - (a : ℤ) = ((-2) * (a : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state5
      · rw [h, show ((-1) * (a : ℤ) + (-1) * (r : ℤ)) - (b : ℤ) = ((-2) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state7
      · exact False.elim (hne h)
    have state9 : ¬ P ((-4) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) := by
      exact forbidForward ((-5) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) ((-4) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state8
    have state10 : P ((-1) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) := by
      apply forced ((-1) * (r : ℤ)) ((-1) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state1
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (r : ℤ)) - (a : ℤ) = ((-1) * (a : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state3
      · exact False.elim (hne h)
      · rw [h, show ((-1) * (r : ℤ)) - (c : ℤ) = ((-4) * (a : ℤ) + (-2) * (d : ℤ) + (-2) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state9
    have state11 : ¬ P ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((-1) * (a : ℤ) + (-1) * (d : ℤ) + (-1) * (r : ℤ)) ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state10
    have state12 : P ((a : ℤ) + (-1) * (d : ℤ)) := by
      exact initial ((a : ℤ) + (-1) * (d : ℤ)) (by omega) (by omega)
    have state13 : ¬ P ((-1) * (d : ℤ)) := by
      exact forbid ((a : ℤ) + (-1) * (d : ℤ)) ((-1) * (d : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state12
    have state14 : P 0 := by
      exact initial 0 (by omega) (by omega)
    have state15 : ¬ P ((-1) * (a : ℤ) + (-1) * (d : ℤ)) := by
      exact forbid 0 ((-1) * (a : ℤ) + (-1) * (d : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state14
    have state16 : P ((3) * (a : ℤ) + (r : ℤ)) := by
      exact second ((3) * (a : ℤ) + (r : ℤ)) (by omega) (by omega)
    have state17 : ¬ P ((-1) * (a : ℤ) + (-2) * (d : ℤ)) := by
      exact forbid ((3) * (a : ℤ) + (r : ℤ)) ((-1) * (a : ℤ) + (-2) * (d : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state16
    have state18 : P ((-4) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) := by
      apply forced ((-1) * (d : ℤ)) ((-4) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state13
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (d : ℤ)) - (a : ℤ) = ((-1) * (a : ℤ) + (-1) * (d : ℤ)) by (try dsimp [b, c]); omega]; exact state15
      · rw [h, show ((-1) * (d : ℤ)) - (b : ℤ) = ((-1) * (a : ℤ) + (-2) * (d : ℤ)) by (try dsimp [b, c]); omega]; exact state17
      · exact False.elim (hne h)
    have state19 : ¬ P ((-3) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbidForward ((-4) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) ((-3) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state18
    have state20 : ¬ P ((-3) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((a : ℤ) + (-1) * (d : ℤ)) ((-3) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state12
    have state21 : P ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) := by
      apply forced ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state11
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) - (a : ℤ) = ((-3) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state19
      · rw [h, show ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) - (b : ℤ) = ((-3) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state20
      · exact False.elim (hne h)
    have state22 : P ((3) * (a : ℤ)) := by
      exact second ((3) * (a : ℤ)) (by omega) (by omega)
    have state23 : ¬ P ((-1) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbid ((3) * (a : ℤ)) ((-1) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state22
    have state24 : P ((2) * (a : ℤ) + (-2) * (d : ℤ)) := by
      exact initial ((2) * (a : ℤ) + (-2) * (d : ℤ)) (by omega) (by omega)
    have state25 : ¬ P ((a : ℤ) + (-2) * (d : ℤ)) := by
      exact forbid ((2) * (a : ℤ) + (-2) * (d : ℤ)) ((a : ℤ) + (-2) * (d : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state24
    have state26 : ¬ P ((-2) * (d : ℤ)) := by
      exact forbid ((a : ℤ) + (-1) * (d : ℤ)) ((-2) * (d : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state12
    have state27 : P ((4) * (a : ℤ) + (-1) * (d : ℤ) + (r : ℤ)) := by
      exact second ((4) * (a : ℤ) + (-1) * (d : ℤ) + (r : ℤ)) (by omega) (by omega)
    have state28 : ¬ P ((-3) * (d : ℤ)) := by
      exact forbid ((4) * (a : ℤ) + (-1) * (d : ℤ) + (r : ℤ)) ((-3) * (d : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state27
    have state29 : P ((-3) * (a : ℤ) + (-4) * (d : ℤ) + (-1) * (r : ℤ)) := by
      apply forced ((a : ℤ) + (-2) * (d : ℤ)) ((-3) * (a : ℤ) + (-4) * (d : ℤ) + (-1) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state25
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((a : ℤ) + (-2) * (d : ℤ)) - (a : ℤ) = ((-2) * (d : ℤ)) by (try dsimp [b, c]); omega]; exact state26
      · rw [h, show ((a : ℤ) + (-2) * (d : ℤ)) - (b : ℤ) = ((-3) * (d : ℤ)) by (try dsimp [b, c]); omega]; exact state28
      · exact False.elim (hne h)
    have state30 : ¬ P ((-2) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) := by
      exact forbidForward ((-3) * (a : ℤ) + (-4) * (d : ℤ) + (-1) * (r : ℤ)) ((-2) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) b (by omega) (by simp [S, b, c]) (by omega) (by omega) state29
    have state31 : P ((-5) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) := by
      apply forced ((-1) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) ((-5) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) c (by omega) (by simp [S, b, c]) (by omega) (by omega) state23
      intro t ht hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h, show ((-1) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) - (a : ℤ) = ((-2) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state11
      · rw [h, show ((-1) * (a : ℤ) + (-2) * (d : ℤ) + (-1) * (r : ℤ)) - (b : ℤ) = ((-2) * (a : ℤ) + (-3) * (d : ℤ) + (-1) * (r : ℤ)) by (try dsimp [b, c]); omega]; exact state30
      · exact False.elim (hne h)
    have state32 : ¬ P ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) := by
      exact forbid ((-5) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) ((-6) * (a : ℤ) + (-4) * (d : ℤ) + (-2) * (r : ℤ)) a (by omega) (by simp [S, b, c]) (by omega) (by omega) state31
    exact state32 state21

end OMA.SubtractionWindingTwo

namespace OMA.R_arxiv_2609_05358_R1_H2_R1_H2_R1
open OMA.S_arxiv_2609_05358

/-- Small ratios outside the two prior slabs and with an uncovered angle. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 2 ≤ a → a < b → b < c → Nat.gcd (Nat.gcd a b) c = 1 → c ≠ a + b →
    b ≤ 2*a → ¬ (b<2*a ∧ a+b<c ∧ c<2*b) →
    (0<c%(a+b) ∧ c%(a+b)<b-a) →
    (¬ ∃ d r : ℕ, b = a+d ∧ c = 4*a+2*d+r ∧
      0 < r ∧ r < d ∧ d < a ∧ (d+r < a ∨ a+r < 2*d)) →
    (∃ p ≥ 1, ∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) →
    T0 a b c ∨ T1 a b c ∨ T2 a b c

/-- The necessity direction at larger ratios. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 2 ≤ a → 2*a < b → b < c → Nat.gcd (Nat.gcd a b) c = 1 → c ≠ a + b →
    (∃ p ≥ 1, ∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) →
    T0 a b c ∨ T1 a b c ∨ T2 a b c

theorem main : H1 → H2 → OMA.R_arxiv_2609_05358_R1_H2_R1.H2 := by
  intro hsmall hlarge a b c ha hab hbc hg hne hn hin hper
  by_cases hl : 2*a < b
  · exact hlarge a b c ha hl hbc hg hne hper
  have hang : 0<c%(a+b) ∧ c%(a+b)<b-a := hin.resolve_left hl
  by_cases hs : ∃ d r : ℕ, b = a+d ∧ c = 4*a+2*d+r ∧
      0 < r ∧ r < d ∧ d < a ∧ (d+r < a ∨ a+r < 2*d)
  · obtain ⟨d, r, rfl, rfl, hr0, hrd, hda, hslab⟩ := hs
    exact False.elim (OMA.SubtractionWindingTwo.not_periodic a d r hr0 hrd hda hslab hper)
  · exact hsmall a b c ha hab hbc hg hne (by omega) hn hang hs hper

end OMA.R_arxiv_2609_05358_R1_H2_R1_H2_R1
