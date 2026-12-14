import OMAStatements.S_mo_286014

open OMA.S_mo_286014

private theorem eval_bounded {n : ℕ} {L : Type} [Lattice L] [BoundedOrder L]
    (v : Fin n → L) (w : Word (BoundedVar n)) :
    (w.substitute clamp).eval (boundedVal v) = w.eval (boundedVal v) := by
  induction w with
  | var i =>
    cases i with
    | none => simp [Word.substitute, clamp, Word.eval, boundedVal]
    | some i =>
      cases i <;> simp [Word.substitute, clamp, Word.eval, boundedVal]
  | meet s t hs ht => simp [Word.substitute, Word.eval, hs, ht]
  | join s t hs ht => simp [Word.substitute, Word.eval, hs, ht]

theorem OMA.solution : type_of% @OMA.S_mo_286014.main := by
  intro n rels s t
  constructor
  · intro h L _ v hr
    let a := v none ⊓ v (some none)
    let b := v none ⊔ v (some none)
    have hab : a ≤ b := le_trans inf_le_left le_sup_left
    letI : Fact (a ≤ b) := ⟨hab⟩
    let u : Fin n → Set.Icc a b := fun i =>
      ⟨a ⊔ (v (some (some i)) ⊓ b), le_sup_left, sup_le hab inf_le_right⟩
    have he (w : Word (BoundedVar n)) :
        ((w.eval (boundedVal u) : Set.Icc a b) : L) =
          (w.substitute clamp).eval v := by
      induction w with
      | var i =>
        cases i with
        | none => rfl
        | some i => cases i <;> rfl
      | meet x y hx hy =>
        simp [Word.eval, Word.substitute, hx, hy]
      | join x y hx hy =>
        simp [Word.eval, Word.substitute, hx, hy]
    have hu : ∀ p ∈ rels, p.1.eval (boundedVal u) = p.2.eval (boundedVal u) := by
      intro p hp
      apply Subtype.ext
      rw [he, he]
      exact hr _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hh := h (Set.Icc a b) u hu
    rw [← he, ← he, hh]
  · intro h L _ _ v hr
    have hv : ∀ p ∈ rels.map (fun p => (p.1.substitute clamp, p.2.substitute clamp)),
        p.1.eval (boundedVal v) = p.2.eval (boundedVal v) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (eval_bounded v q.1).trans ((hr q hq).trans (eval_bounded v q.2).symm)
    have hh := h L (boundedVal v) hv
    exact (eval_bounded v s).symm.trans (hh.trans (eval_bounded v t))
