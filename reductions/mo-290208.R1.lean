import OMAStatements.S_mo_290208
import Mathlib

namespace OMA.R_mo_290208_R1

open OMA.S_mo_290208 (Move step cost realizes proposed)

-- Credit: @bigdegenenergy.

/-- A finite state certificate for one through five labels. Free moves do not
raise the score, swaps raise it by at most one, and a positive score can be
lowered by one by rotating and then swapping. The zero states are rotations. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 4 → ∀ (p : Equiv.Perm (Fin (n+1))),
    (proposed p = 0 ↔ ∃ s : Fin (n+1), p = Equiv.addRight s) ∧
    proposed (p.trans (Equiv.addRight 1)) ≤ proposed p ∧
    proposed (p.trans (Equiv.swap 0 1)) ≤ proposed p + 1 ∧
    (0 < proposed p → ∃ s : Fin (n+1),
      proposed ((p.trans (Equiv.addRight s)).trans (Equiv.swap 0 1)) + 1 = proposed p)

/-- The open remainder for six or more labels. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (p : Equiv.Perm (Fin (n+1))),
    IsLeast {k : ℕ | ∃ w : List Move, realizes w p ∧ cost w = k} (proposed p)

theorem rotate_step {n : ℕ} (i : Fin (n+1)) : step Move.rotate i = i + 1 := by
  apply Fin.ext
  simp [step, Fin.val_add, Nat.add_mod_mod]

private theorem rotation_word {n : ℕ} (s : Fin (n+1)) :
    realizes (List.replicate s.val Move.rotate) (Equiv.addRight s) := by
  have h (k : ℕ) (i : Fin (n+1)) :
      (List.replicate k Move.rotate).foldl (fun x m => step m x) i =
        i + Fin.ofNat (n+1) k := by
    induction k generalizing i with
    | zero =>
      apply Fin.ext
      change i.val = (i.val + 0 % (n+1)) % (n+1)
      simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      apply Fin.ext
      change ((i.val+1) % (n+1) + k % (n+1)) % (n+1) =
        (i.val + (k+1) % (n+1)) % (n+1)
      simp only [Nat.add_mod_mod, Nat.mod_add_mod]
      ac_rfl
  intro i
  have hs : Fin.ofNat (n+1) s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  rw [h s.val i, hs]
  rfl

private theorem rotation_cost (k : ℕ) : cost (List.replicate k Move.rotate) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [cost, List.replicate_succ, List.count_cons] using ih

private theorem append_realizes {n : ℕ} {p q : Equiv.Perm (Fin (n+1))} {u v : List Move}
    (hu : realizes u p) (hv : realizes v q) : realizes (u ++ v) (p.trans q) := by
  intro i
  simp [List.foldl_append, hu i, hv (p i)]

private theorem lower_bound (h : H1) {n : ℕ} (hn : n ≤ 4)
    (w : List Move) (p : Equiv.Perm (Fin (n+1))) (hp : realizes w p) :
    proposed p ≤ cost w := by
  induction w using List.reverseRecOn generalizing p with
  | nil =>
    have he : p = Equiv.addRight (0 : Fin (n+1)) := by
      apply Equiv.ext
      intro i
      simpa using (hp i).symm
    simp [(h n hn p).1.mpr ⟨0, he⟩]
  | append_singleton u m ih =>
    let q : Equiv.Perm (Fin (n+1)) :=
      match m with
      | .rotate => Equiv.addRight 1
      | .swap => Equiv.swap 0 1
    have hq (i : Fin (n+1)) : q i = step m i := by
      cases m with
      | rotate => exact (rotate_step i).symm
      | swap => rfl
    let r := p.trans q.symm
    have hr : realizes u r := by
      intro i
      apply q.injective
      have hi := hp i
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hq] at hi
      simpa [r] using hi
    have he : r.trans q = p := by simp [r, Equiv.trans_assoc]
    have hl := ih r hr
    cases m with
    | rotate =>
      have ht := (h n hn r).2.1
      change proposed (r.trans q) ≤ proposed r at ht
      rw [he] at ht
      simpa [cost, List.count_append] using ht.trans hl
    | swap =>
      have ht := (h n hn r).2.2.1
      change proposed (r.trans q) ≤ proposed r + 1 at ht
      rw [he] at ht
      simpa [cost, List.count_append] using ht.trans (Nat.add_le_add_right hl 1)

private theorem upper_bound (h : H1) {n : ℕ} (hn : n ≤ 4)
    (p : Equiv.Perm (Fin (n+1))) : ∃ w : List Move, realizes w p ∧ cost w = proposed p := by
  generalize hk : proposed p = k
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases hz : k = 0
    · obtain ⟨s, rfl⟩ := (h n hn p).1.mp (hk.trans hz)
      exact ⟨_, rotation_word s, (rotation_cost s.val).trans hz.symm⟩
    · obtain ⟨s, hs⟩ := (h n hn p).2.2.2 (by omega)
      let S : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 1
      let r := (p.trans (Equiv.addRight s)).trans S
      have hd : proposed r + 1 = k := hs.trans hk
      obtain ⟨w, hw, hc⟩ := ih (proposed r) (by omega) r rfl
      have hS : realizes [Move.swap] S := fun _ => rfl
      have he : (r.trans S).trans (Equiv.addRight (-s)) = p := by
        ext i
        simp [r, S, add_assoc]
      refine ⟨(w ++ [Move.swap]) ++ List.replicate (-s).val Move.rotate, ?_, ?_⟩
      · rw [← he]
        exact append_realizes (append_realizes hw hS) (rotation_word (-s))
      · have happ (u v : List Move) : cost (u ++ v) = cost u + cost v :=
          List.count_append
        rw [happ, happ, rotation_cost, Nat.add_zero, hc]
        exact hd

theorem main : H1 → H2 → type_of% @OMA.S_mo_290208.main := by
  intro h₁ h₂ n p
  by_cases hn : n ≤ 4
  · refine ⟨upper_bound h₁ hn p, ?_⟩
    rintro k ⟨w, hw, rfl⟩
    exact lower_bound h₁ hn w p hw
  · exact h₂ n (by omega) p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- Kernel-checked enumeration of the finite transition certificate. -/
theorem finite_certificate : H1 := by
  intro n hn
  interval_cases n <;> decide

end OMA.R_mo_290208_R1
