import OMAStatements.S_mo_347743
import Mathlib

def OMA.W2686.sc : ℕ ⊕ₗ ℤ → ℕ ⊕ₗ ℤ := fun x =>
  match ofLex x with
  | Sum.inl n => toLex (Sum.inl (n + 1))
  | Sum.inr z => toLex (Sum.inr (z + 1))

def OMA.W2686.M : OMA.S_mo_347743.DiscreteOrder where
  carrier := ℕ ⊕ₗ ℤ
  instLinearOrder := inferInstance
  zero := toLex (Sum.inl 0)
  succ := OMA.W2686.sc
  zero_le := by
    intro x
    show toLex (Sum.inl 0) ≤ x
    rcases x with n | z
    · exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le n)
    · exact Sum.Lex.inl_le_inr _ _
  lt_succ := by
    intro x
    show x < OMA.W2686.sc x
    rcases x with n | z
    · exact Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self n)
    · exact Sum.Lex.inr_lt_inr_iff.mpr (Int.lt_succ z)
  lt_succ_iff := by
    intro x y
    show x < OMA.W2686.sc y ↔ x ≤ y
    rcases x with n | z <;> rcases y with m | w
    · show toLex (Sum.inl n) < toLex (Sum.inl (m+1)) ↔ toLex (Sum.inl n) ≤ toLex (Sum.inl m)
      rw [Sum.Lex.inl_lt_inl_iff, Sum.Lex.inl_le_inl_iff]; omega
    · show toLex (Sum.inl n) < toLex (Sum.inr (w+1)) ↔ toLex (Sum.inl n) ≤ toLex (Sum.inr w)
      exact iff_of_true (Sum.Lex.inl_lt_inr _ _) (Sum.Lex.inl_le_inr _ _)
    · show toLex (Sum.inr z) < toLex (Sum.inl (m+1)) ↔ toLex (Sum.inr z) ≤ toLex (Sum.inl m)
      exact iff_of_false Sum.Lex.not_inr_lt_inl Sum.Lex.not_inr_le_inl
    · show toLex (Sum.inr z) < toLex (Sum.inr (w+1)) ↔ toLex (Sum.inr z) ≤ toLex (Sum.inr w)
      rw [Sum.Lex.inr_lt_inr_iff, Sum.Lex.inr_le_inr_iff]; omega
  zero_or_succ := by
    intro x
    rcases x with n | z
    · rcases n with _ | n
      · exact Or.inl rfl
      · exact Or.inr ⟨toLex (Sum.inl n), rfl⟩
    · refine Or.inr ⟨toLex (Sum.inr (z - 1)), ?_⟩
      show toLex (Sum.inr z) = toLex (Sum.inr (z - 1 + 1))
      rw [sub_add_cancel]

theorem OMA.W2686.part1 (M : OMA.S_mo_347743.DiscreteOrder) (C : Set (M.carrier → M.carrier → Prop))
    (hC : OMA.S_mo_347743.IsDelta0Closed M C) :
    ((∀ R ∈ C, OMA.S_mo_347743.TI_omega2 M R) ↔
        (∀ R ∈ C, ∀ a, OMA.S_mo_347743.StrongInd M (fun b => R a b)) ∧
        (∀ R ∈ C, OMA.S_mo_347743.OrdInd M (fun a => ∀ b, R a b))) := by
  let _ := M.instLinearOrder
  have zl := M.zero_le
  have ls := M.lt_succ
  have lsi := M.lt_succ_iff
  have zs := M.zero_or_succ
  constructor
  · intro hTI
    refine ⟨?_, ?_⟩
    · intro R hR a H
      have h2 := hTI _ (hC.2 R hR a)
      intro x
      refine h2 ?_ a x
      intro a0 b hb
      apply H
      intro y hy
      exact hb a0 y (Or.inr ⟨rfl, hy⟩)
    · intro R hR h0 hs x
      have h2 := hTI R hR
      have : ∀ a b, R a b := by
        refine h2 ?_
        intro a b hb
        rcases zs a with rfl | ⟨y, rfl⟩
        · exact h0 b
        · exact hs y (fun b' => hb y b' (Or.inl (ls y))) b
      exact fun b => this x b
  · rintro ⟨hS, hO⟩ R hR Prog
    have hR' := hC.1 R hR
    have key := hO _ hR'
    have hstep : ∀ x, (∀ a' b', M.instLinearOrder.lt a' x → R a' b') → ∀ b, R x b := by
      intro x hx
      have := hS R hR x
      refine this ?_
      intro b hb
      apply Prog
      rintro a' b' (h | ⟨rfl, h⟩)
      · exact hx a' b' h
      · exact hb b' h
    have hall : ∀ a b, ∀ a', M.instLinearOrder.le a' a → R a' b := by
      refine key ?_ ?_
      · intro b a' ha'
        have : a' = M.zero := le_antisymm ha' (zl a')
        subst this
        refine hstep _ ?_ b
        intro a'' b'' h
        exact absurd (zl a'') (not_le.mpr h)
      · intro x hx b a' ha'
        rcases lt_or_eq_of_le ha' with h | rfl
        · exact hx b a' ((lsi a' x).mp h)
        · refine hstep _ ?_ b
          intro a'' b'' h
          exact hx b'' a'' ((lsi a'' x).mp h)
    intro a b
    exact hall a b a le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_347743.main := by
  refine ⟨OMA.W2686.part1, OMA.W2686.M, fun a _ => ∃ n : ℕ, a = toLex (Sum.inl n), ?_, ?_⟩
  · intro h
    have := h ?_ (toLex (Sum.inr 0)) (toLex (Sum.inl 0))
    · obtain ⟨n, hn⟩ := this
      cases hn
    · intro a b hb
      rcases a with n | z
      · exact ⟨n, rfl⟩
      · exfalso
        have := hb (toLex (Sum.inr (z - 1))) b (Or.inl (Sum.Lex.inr_lt_inr_iff.mpr (by omega)))
        obtain ⟨n, hn⟩ := this
        cases hn
  · intro h
    have := h ?_ ?_ (toLex (Sum.inr 0)) (toLex (Sum.inl 0))
    · obtain ⟨n, hn⟩ := this
      cases hn
    · intro _; exact ⟨0, rfl⟩
    · intro x hx b
      obtain ⟨n, rfl⟩ := hx b
      exact ⟨n + 1, rfl⟩
