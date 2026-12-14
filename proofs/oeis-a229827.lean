import OMAStatements.S_oeis_a229827

/-!
Sun's A229827(ii), statement #17522, first disproved in #63832 using a cubic.
The linear polynomial `2X` already fails on the arithmetic progression {0,1,2}.

For an affine map the constant term cancels in all label differences. The product of
the three differences detects a collision. Adding and subtracting those products for
the two cyclic orders isolates the midpoint condition and the three exceptional slopes.
-/

namespace A229827

variable {K : Type*} [Field K]

def cycleProduct (k a b c : K) : K :=
  (k*(a-b)+(b-c)) * (k*(b-c)+(c-a)) * (k*(c-a)+(a-b))

/-- Classify affine failures on triples over every field of characteristic other than two. -/
theorem both_orders {k a b c : K} (two : (2 : K) ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    cycleProduct k a b c = 0 ∧ cycleProduct k c b a = 0 ↔
      (k = -1 ∨ k = 2 ∨ 2*k = 1) ∧
      (a+c = 2*b ∨ a+b = 2*c ∨ b+c = 2*a) := by
  let f := cycleProduct k a b c
  let r := cycleProduct k c b a
  have diff : f-r = -(a-b)*(a-c)*(b-c)*(k-2)*(k+1)*(2*k-1) := by
    unfold f r cycleProduct; ring
  have sum : f+r = k*(k-1)*(a-2*b+c)*(a+b-2*c)*(2*a-b-c) := by
    unfold f r cycleProduct; ring
  change f = 0 ∧ r = 0 ↔ _
  have eqs : f = 0 ∧ r = 0 ↔ f-r = 0 ∧ f+r = 0 := by
    constructor
    · rintro ⟨h,j⟩; simp [h,j]
    · rintro ⟨h,j⟩
      have e := sub_eq_zero.mp h
      rw [e, ← two_mul] at j
      exact ⟨e.trans ((mul_eq_zero.mp j).resolve_left two), (mul_eq_zero.mp j).resolve_left two⟩
  rw [eqs, diff, sum]
  simp only [mul_eq_zero, neg_eq_zero, sub_eq_zero, ab, ac, bc, false_or]
  clear sum diff eqs
  have nonzero : (1:K)+1 ≠ 0 := by rwa [one_add_one_eq_two]
  grind only

end A229827

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229827.main) := by
  intro H
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let A : Finset (ZMod 11) := {0,1,2}
  let P : (ZMod 11)[X] := X + X
  obtain ⟨f, hf⟩ := H (ZMod 11) (Or.inr ⟨inferInstance, by decide⟩) 3 (by decide)
    A (by decide) P (by
      intro p hp hc
      have := CharP.eq (ZMod 11) hc (ZMod.charP 11)
      subst p
      exact lt_of_le_of_lt (natDegree_add_le _ _) (by simp)) (by
      intro c e
      have := congrArg (fun q : (ZMod 11)[X] => q.coeff 1) e
      norm_num [P] at this
      exact (by decide : (2 : ZMod 11) ≠ -1) this)
  have bad : ∀ g : Fin 3 ≃ A, ¬ Function.Injective (fun i : Fin 3 =>
      (g i).val + (g i).val + (g ⟨(i.val+1)%3, by omega⟩).val) := by decide
  exact bad f (by simpa [P] using hf)
