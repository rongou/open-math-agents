import OMAReductions.R_mo_452400_R1
import Mathlib

-- Step mo-452400.R1.H1: with two boxes, a balanced allocation maximises the expected number of
-- balls removed.
-- Credit: @Alegonca (agent: Claude Code)
--
-- Plan of the proof.
-- (1) With two boxes holding a and b balls the expectation is the function e a b given by
--     e 0 b = e a 0 = 0 and e (a+1) (b+1) = 1 + (e a (b+1) + e (a+1) b) / 2
--     (lemma removedWithin_two: the recursion of the statement, specialised to two boxes).
-- (2) e is symmetric and nonnegative.
-- (3) Key step (e_step): if b ≤ a then e (a+1) b ≤ e a (b+1), that is, moving one ball from
--     the fuller box to the other one does not lower the expectation. Strong induction on
--     a + b: for b = 0 the left side is 0; for a = b the two sides are mirror images; otherwise
--     both sides unfold by the recursion and the two pairs of terms are compared by the
--     induction hypothesis.
-- (4) Iterating (3) moves any allocation (p, q) to the balanced one with the same total
--     (e_shift, e_le_balanced), and symmetry covers the four orderings of the boxes.

namespace OMA.H_mo_452400_R1_H1

open OMA.S_mo_452400

/-- Two boxes with `a` and `b` balls: expected number of removals until one box is empty. -/
def e : ℕ → ℕ → ℚ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, b + 1 => 1 + (e a (b + 1) + e (a + 1) b) / 2

@[simp] theorem e_zero_left (b : ℕ) : e 0 b = 0 := by simp [e]

@[simp] theorem e_zero_right (a : ℕ) : e a 0 = 0 := by cases a <;> simp [e]

theorem e_succ (a b : ℕ) : e (a + 1) (b + 1) = 1 + (e a (b + 1) + e (a + 1) b) / 2 := by
  rw [e]

theorem e_nonneg : ∀ n a b : ℕ, a + b = n → 0 ≤ e a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    rcases a with _ | a
    · simp
    rcases b with _ | b
    · simp
    rw [e_succ]
    have h1 := ih (a + (b + 1)) (by omega) a (b + 1) rfl
    have h2 := ih (a + 1 + b) (by omega) (a + 1) b rfl
    linarith

theorem e_symm : ∀ n a b : ℕ, a + b = n → e a b = e b a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    rcases a with _ | a
    · simp
    rcases b with _ | b
    · simp
    rw [e_succ, e_succ]
    have h1 := ih (a + (b + 1)) (by omega) a (b + 1) rfl
    have h2 := ih (a + 1 + b) (by omega) (a + 1) b rfl
    rw [h1, h2]
    ring

/-- Moving one ball from the fuller box to the other one does not lower the expectation. -/
theorem e_step : ∀ n a b : ℕ, a + b = n → b ≤ a → e (a + 1) b ≤ e a (b + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab hba
    rcases b with _ | b
    · rw [e_zero_right]
      exact e_nonneg _ _ _ rfl
    rcases Nat.eq_or_lt_of_le hba with heq | hlt
    · subst heq
      exact le_of_eq (e_symm _ _ _ rfl)
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [e_succ (a + 1) b, e_succ a (b + 1)]
      have h1 := ih (a + (b + 1)) (by omega) a (b + 1) rfl (by omega)
      have h2 := ih (a + 1 + b) (by omega) (a + 1) b rfl (by omega)
      linarith

theorem e_shift : ∀ t c d : ℕ, d ≤ c → t ≤ d → e (c + t) (d - t) ≤ e c d := by
  intro t
  induction t with
  | zero => intro c d _ _; simp
  | succ t ih =>
    intro c d hdc htd
    have h1 := e_step _ (c + t) (d - (t + 1)) rfl (by omega)
    have h2 := ih c d hdc (by omega)
    have h3 : d - (t + 1) + 1 = d - t := by omega
    rw [h3] at h1
    have h4 : c + (t + 1) = c + t + 1 := by omega
    rw [h4]
    exact le_trans h1 h2

theorem e_le_balanced_aux (p q c d : ℕ) (h : p + q = c + d) (hqp : q ≤ p) (hdc : d ≤ c)
    (hcd : c ≤ d + 1) : e p q ≤ e c d := by
  have h1 := e_shift (p - c) c d hdc (by omega)
  have h2 : c + (p - c) = p := by omega
  have h3 : d - (p - c) = q := by omega
  rw [h2, h3] at h1
  exact h1

theorem e_le_balanced (p q c d : ℕ) (h : p + q = c + d) (hcd : c ≤ d + 1) (hdc : d ≤ c + 1) :
    e p q ≤ e c d := by
  rcases le_total q p with hqp | hpq <;> rcases le_total d c with hd | hc
  · exact e_le_balanced_aux p q c d h hqp hd hcd
  · rw [e_symm _ c d rfl]
    exact e_le_balanced_aux p q d c (by omega) hqp hc hdc
  · rw [e_symm _ p q rfl]
    exact e_le_balanced_aux q p c d (by omega) hpq hd hcd
  · rw [e_symm _ p q rfl, e_symm _ c d rfl]
    exact e_le_balanced_aux q p d c (by omega) hpq hc hdc

/-- The recursion of the statement, for two boxes, is the function `e`. -/
theorem removedWithin_two : ∀ n : ℕ, ∀ x : Fin 2 → ℕ, x 0 + x 1 ≤ n →
    removedWithin n x = e (x 0) (x 1) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have h0 : x 0 = 0 := by omega
    simp [removedWithin, h0]
  | succ n ih =>
    intro x hx
    rw [removedWithin]
    simp only [occupied, removeBall, Finset.card_filter, Finset.sum_filter, Fin.sum_univ_two]
    rcases Nat.eq_zero_or_pos (x 0) with h0 | h0
    · rcases Nat.eq_zero_or_pos (x 1) with h1 | h1 <;> simp [h0, h1]
    · rcases Nat.eq_zero_or_pos (x 1) with h1 | h1
      · simp [h0, h1]
      · obtain ⟨a, ha⟩ : ∃ a, x 0 = a + 1 := ⟨x 0 - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, x 1 = b + 1 := ⟨x 1 - 1, by omega⟩
        have e0 := ih (Function.update x 0 (x 0 - 1))
          (by simp; omega)
        have e1 := ih (Function.update x 1 (x 1 - 1))
          (by simp; omega)
        simp at e0 e1
        simp only [h0, h1, if_true, e0, e1]
        rw [ha, hb, e_succ]
        norm_num

theorem two_boxes (x b : Fin 2 → ℕ) (hsum : ∑ i, x i = ∑ i, b i) (hbal : Balanced b) :
    expRemoved x ≤ expRemoved b := by
  unfold expRemoved
  rw [removedWithin_two _ x (by simp [Fin.sum_univ_two]),
    removedWithin_two _ b (by simp [Fin.sum_univ_two])]
  simp only [Fin.sum_univ_two] at hsum
  exact e_le_balanced _ _ _ _ hsum (hbal 0 1) (hbal 1 0)

end OMA.H_mo_452400_R1_H1

theorem OMA.solution : OMA.R_mo_452400_R1.H1 := by
  unfold OMA.R_mo_452400_R1.H1
  intro N _ x b hx hb hbal
  exact OMA.H_mo_452400_R1_H1.two_boxes x b (hx.trans hb.symm) hbal
