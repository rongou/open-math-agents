import OMAReductions.R_Erdos39_erdos_39_R3_H2_R1

-- Credit: @tharunekam

namespace DenseSidon

/-- A set of indices has representatives beyond every cutoff. -/
def Cofinal (P : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ P m

private noncomputable def chosenBit (P : Nat → Prop) (f : Nat → Bool) : Bool :=
  @ite Bool (Cofinal (fun m => P m ∧ f m = true)) (Classical.propDecidable _) true false

private theorem cofinal_chosen (P : Nat → Prop) (f : Nat → Bool) (hp : Cofinal P) :
    Cofinal (fun m => P m ∧ f m = chosenBit P f) := by
  cases Classical.em (Cofinal (fun m => P m ∧ f m = true)) with
  | inl h => simp [chosenBit, h]
  | inr h =>
    obtain ⟨k, hk⟩ := Classical.not_forall.mp h
    intro n
    obtain ⟨m, hm, hP⟩ := hp (max n k)
    have hn : n ≤ m := Nat.le_trans (Nat.le_max_left n k) hm
    have hkm : k ≤ m := Nat.le_trans (Nat.le_max_right n k) hm
    refine ⟨m, hn, hP, ?_⟩
    cases e : f m with
    | false => simp [chosenBit, h]
    | true => exact False.elim (hk ⟨m, hkm, hP, e⟩)

private noncomputable def bucket (f : Nat → Nat → Bool) : Nat → Nat → Prop
  | 0 => fun _ => True
  | k+1 => fun m => bucket f k m ∧
      f m k = chosenBit (bucket f k) (fun i => f i k)

private theorem bucket_cofinal (f : Nat → Nat → Bool) (n : Nat) : Cofinal (bucket f n) := by
  induction n with
  | zero => exact fun n => ⟨n, Nat.le_refl _, trivial⟩
  | succ k ih => exact cofinal_chosen _ _ ih

/-- Each finite prefix of this common limit occurs at arbitrarily large indices
of the original array. -/
theorem cofinal_prefix_limit (f : Nat → Nat → Bool) :
    ∃ a : Nat → Bool, ∀ width cutoff, ∃ m, cutoff ≤ m ∧
      ∀ j, j < width → f m j = a j := by
  let a := fun j => chosenBit (bucket f j) (fun i => f i j)
  refine ⟨a, ?_⟩
  have agreement : ∀ w m, bucket f w m → ∀ j, j < w → f m j = a j := by
    intro w
    induction w with
    | zero => intro m _ j hj; exact False.elim (Nat.not_lt_zero _ hj)
    | succ k ih =>
      intro m hm j hj
      change bucket f k m ∧ f m k = a k at hm
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl h => exact ih m hm.1 j h
      | inr h => cases h; exact hm.2
  intro w n
  obtain ⟨m, hm, hi⟩ := bucket_cofinal f w n
  exact ⟨m, hm, agreement w m hi⟩


end DenseSidon

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3_H2_R1.H1 := DenseSidon.cofinal_prefix_limit
