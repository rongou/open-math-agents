import OMAStatements.S_mo_331510

/-! Credit: @gearashi. The integer graph is the one in the previous proof.
The strictly decreasing height |3a-1| gives a uniform walk to the origin.
The same two families of edges supply the four-cycle. -/

open SimpleGraph Sum

private def across (f : ℤ → ℤ → Prop) : SimpleGraph (ℤ ⊕ ℤ) :=
  .fromRel fun u v => match u, v with
    | inl a, inr b => f a b
    | _, _ => False

theorem OMA.solution : type_of% @OMA.S_mo_331510.main := by
  let X := across (fun a b => b / 2 = a)
  let Y := across (fun a b => (4-a) / 2 = b)
  let G := X ⊔ Y
  have left (a : ℤ) : G.Adj (inl a) (inr ((4-a)/2)) := by simp [G,X,Y,across]
  have right (b : ℤ) : G.Adj (inr b) (inl (b/2)) := by simp [G,X,Y,across]
  refine ⟨_,G,X,{v | v.isLeft},2,1,1,2,le_sup_left,?_,by decide,by decide,by decide,rfl,rfl,?_,?_,?_,?_⟩
  · rintro (a | a) (b | b) h <;> simp [G,X,Y,across] at h ⊢
  · rintro (a | a) h
    · constructor
      · rw [show X.neighborSet (inl a) = {inr (2*a),inr (2*a+1)} by
              ext (c | b) <;> simp [X,across]; omega, Set.encard_pair (by simp)]
        rfl
      · rw [show (G \ X).neighborSet (inl a) = {inr ((4-a)/2)} by
              ext (c | b) <;> simp [G,X,Y,across]; omega, Set.encard_singleton]
        rfl
    · simp at h
  · rintro (b | b) h
    · simp at h
    · constructor
      · rw [show X.neighborSet (inr b) = {inl (b/2)} by
              ext (a | c) <;> simp [X,across,eq_comm], Set.encard_singleton]
        rfl
      · rw [show (G \ X).neighborSet (inr b) = {inl (4-2*b),inl (3-2*b)} by
              ext (a | c) <;> simp [G,X,Y,across]; omega, Set.encard_pair (by simp)]
        rfl
  · have reach (a : ℤ) : G.Reachable (inl a) (inl 0) := by
      induction e : (3*a-1).natAbs using Nat.strong_induction_on generalizing a with
      | _ n ih =>
        by_cases eq : a = 0
        · subst a; rfl
        · exact (left a).reachable.trans ((right _).reachable.trans (ih _ (by omega) _ rfl))
    have both : ∀ u, G.Reachable u (inl 0) := by
      rintro (a | b)
      · exact reach a
      · exact (right b).reachable.trans (reach _)
    exact (connected_iff _).2 ⟨fun u v => (both u).trans (both v).symm,⟨inl 0⟩⟩
  · intro h
    exact h (.cons (left 0) (.cons (right 2) (.cons (left 1) (.cons (right 1) .nil))))
      (by simp [Walk.cons_isCycle_iff,Walk.cons_isPath_iff])
