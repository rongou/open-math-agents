import OMAReductions.R_oeis_a000079_R1_H3_R1

-- Step oeis-a000079.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a000079.R1.H3.R1
-- Credit: @dotneet
-- Each listed residue r modulo 8192 has a finite affine certificate: following the hailstone map on the
-- family 8192 * t + r, the parity of every iterate is decided by r alone until the iterate has the form
-- a * t + b with a ≤ 8192 and b < r, which is below the start for every t.

open OMA.S_oeis_a000079

namespace OMA.A79H3

/-- `desc f a b A B` is true when, within `f` hailstone steps, the affine family `a * t + b` reaches a
family `a' * t + b'` with `a' ≤ A` and `b' < B` (parities being decided by the constant term). -/
def desc : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, A, B => decide (a ≤ A) && decide (b < B)
  | f + 1, a, b, A, B =>
    (decide (a ≤ A) && decide (b < B)) ||
      (decide (a % 2 = 0) &&
        (if b % 2 = 0 then desc f (a / 2) (b / 2) A B else desc f (3 * a) (3 * b + 1) A B))

lemma step_even (x : ℕ) (h : x % 2 = 0) : hailstoneStep x = x / 2 := by
  simp [hailstoneStep, h]

lemma step_odd (x : ℕ) (h : x % 2 = 1) : hailstoneStep x = 3 * x + 1 := by
  simp [hailstoneStep, h]

lemma below (a b A B t : ℕ) (h : a ≤ A ∧ b < B) :
    ∃ k : ℕ, hailstoneStep^[k] (a * t + b) < A * t + B := by
  refine ⟨0, ?_⟩
  have h1 : a * t ≤ A * t := Nat.mul_le_mul_right t h.1
  have h2 : b < B := h.2
  simp only [Function.iterate_zero, id_eq]
  omega

lemma desc_sound (A B : ℕ) : ∀ f a b : ℕ, desc f a b A B = true →
    ∀ t : ℕ, ∃ k : ℕ, hailstoneStep^[k] (a * t + b) < A * t + B := by
  intro f
  induction f with
  | zero =>
    intro a b h t
    simp only [desc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact below a b A B t h
  | succ f ih =>
    intro a b h t
    simp only [desc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨ha, h⟩
    · exact below a b A B t h
    · obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
      have hc : 2 * c / 2 = c := by omega
      have hm : 2 * c * t = 2 * (c * t) := Nat.mul_assoc 2 c t
      by_cases hb : b % 2 = 0
      · rw [if_pos hb, hc] at h
        obtain ⟨k, hk⟩ := ih c (b / 2) h t
        refine ⟨k + 1, ?_⟩
        have hx : hailstoneStep (2 * c * t + b) = c * t + b / 2 := by
          rw [step_even _ (by rw [hm]; omega), hm]; omega
        rw [Function.iterate_succ_apply, hx]
        exact hk
      · rw [if_neg hb] at h
        obtain ⟨k, hk⟩ := ih (3 * (2 * c)) (3 * b + 1) h t
        refine ⟨k + 1, ?_⟩
        have hx : hailstoneStep (2 * c * t + b) = 3 * (2 * c) * t + (3 * b + 1) := by
          rw [step_odd _ (by rw [hm]; omega)]; ring
        rw [Function.iterate_succ_apply, hx]
        exact hk

end OMA.A79H3

theorem OMA.solution : OMA.R_oeis_a000079_R1_H3_R1.H1 := by
  intro n _ _ hmem
  have hall : ∀ r ∈ ([207, 303, 367, 463, 623, 719, 815, 879, 975, 1071, 1135, 1231, 1327, 1391, 1647, 1839, 1999, 2031, 2095, 2351, 2415, 2607, 2863, 3023, 3119, 3439, 3887, 4047, 4079, 4463, 4559, 4911, 4975, 5071, 5103, 5327, 5487, 5615, 5743, 5871, 5935, 6095, 6127, 6447, 6511, 6607, 6959, 7023, 7119, 7215, 7375, 7535, 7631, 7791, 7983, 8047, 8143] : List ℕ),
      OMA.A79H3.desc 24 8192 r 8192 r = true := by decide
  have h := OMA.A79H3.desc_sound 8192 (n % 8192) 24 8192 (n % 8192) (hall _ hmem) (n / 8192)
  rwa [Nat.div_add_mod] at h
