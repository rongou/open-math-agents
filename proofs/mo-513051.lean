import OMAStatements.S_mo_513051
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_513051

theorem sumInt_eq_sum : ∀ (n : Nat) (g : Fin n → Int), sumInt n g = ∑ j, g j
  | 0, _ => by simp [sumInt]
  | n + 1, g => by
    rw [sumInt, sumInt_eq_sum n, Fin.sum_univ_succ]
    rfl

theorem interPair_eq (k : Nat) (γ : RelCycle k) (D : DivClass k) :
    interPair k γ D = γ.f * D.h - ∑ j, γ.e j * D.e j := by
  rw [interPair, sumInt_eq_sum]

theorem numEquiv_iff (k : Nat) (γ1 γ2 : RelCycle k) : numEquiv k γ1 γ2 ↔ γ1 = γ2 := by
  constructor
  · intro h
    have hf := h ⟨1, 0, fun _ => 0⟩
    simp only [interPair_eq, mul_zero, Finset.sum_const_zero, sub_zero, mul_one] at hf
    have he : ∀ i, γ1.e i = γ2.e i := by
      intro i
      have := h ⟨0, 0, fun j => if j = i then 1 else 0⟩
      simpa [interPair_eq] using this
    cases γ1; cases γ2
    simp only at hf he
    subst hf
    congr
    funext i
    exact he i
  · rintro rfl D
    rfl

theorem linComb_e (k : Nat) : ∀ (m : Nat) (a : Fin m → Int) (C : Fin m → RelCycle k),
    (∀ j : Fin m, ∃ n : Int, C j = RelCycle.smul n (fiberClass k)) →
    ∀ i, (RelCycle.linComb k m a C).e i = 0
  | 0, _, _, _, i => rfl
  | m + 1, a, C, hC, i => by
    have ih := linComb_e k m (fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => C ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (fun j => hC _) i
    obtain ⟨n, hn⟩ := hC 0
    show (RelCycle.smul (a 0) (C 0)).e i + _ = 0
    rw [ih, hn]
    simp [RelCycle.smul, fiberClass]

end OMA.S_mo_513051

open OMA.S_mo_513051 in
theorem OMA.solution : type_of% @OMA.S_mo_513051.main := by
  refine ⟨numEquiv_iff, ?_, ?_, ?_, ?_⟩
  · intro k i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [RelCycle.add, excClass, strictFiberClass, fiberClass, RelCycle.mk.injEq,
        true_and, zero_add]
      funext j
      split_ifs <;> simp
    all_goals simp [interPair_eq, excClass, strictFiberClass, fiberClass, sectionDiv,
      RelCycle.toDiv]
  · intro k i m a C hC d hd
    have he := linComb_e k m a C hC i
    constructor
    · intro h
      rw [numEquiv_iff] at h
      have := congrArg (fun γ => RelCycle.e γ i) h
      simp [RelCycle.smul, excClass, he] at this
      exact hd this
    · intro h
      rw [numEquiv_iff] at h
      have := congrArg (fun γ => RelCycle.e γ i) h
      simp [RelCycle.smul, strictFiberClass, he] at this
      exact hd this
  · intro u v w t _ _ hv hu h2
    refine ⟨hu, hv, ?_⟩
    have : t * w = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ‹_›
    · exact h
  · intro u v w
    simp [conicEq]
