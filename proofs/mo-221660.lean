import OMAStatements.S_mo_221660
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_221660.Pf

variable {A : Type*} [Ring A]

theorem exists_of_ne {M N : ℕ → ℕ → A} {i j : ℕ} (h : coneMul M N i j ≠ 0) :
    ∃ k, M i k ≠ 0 ∧ N k j ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold coneMul
  have : (fun k => M i k * N k j) = fun _ => 0 := by
    funext k
    by_cases hk : M i k = 0
    · simp [hk]
    · simp [hc k hk]
  rw [this, finsum_zero]

theorem closure (M N : ℕ → ℕ → A) (hM : IsConeMatrix M) (hN : IsConeMatrix N) :
    IsConeMatrix (coneMul M N) := by
  constructor
  · intro i
    refine ((hM.1 i).biUnion fun k _ => hN.1 k).subset ?_
    intro j hj
    obtain ⟨k, hk1, hk2⟩ := exists_of_ne hj
    exact Set.mem_biUnion hk1 hk2
  · intro j
    refine ((hN.2 j).biUnion fun k _ => hM.2 k).subset ?_
    intro i hi
    obtain ⟨k, hk1, hk2⟩ := exists_of_ne hi
    exact Set.mem_biUnion hk2 hk1

theorem absorb (M N : ℕ → ℕ → A) (hM : IsConeMatrix M) (hN : IsFinSupp N) :
    IsFinSupp (coneMul M N) ∧ IsFinSupp (coneMul N M) := by
  constructor
  · refine (hN.biUnion fun p _ => (hM.2 p.1).prod (Set.finite_singleton p.2)).subset ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨k, hk1, hk2⟩ := exists_of_ne hij
    refine Set.mem_biUnion (x := (k, j)) hk2 ?_
    exact ⟨hk1, rfl⟩
  · refine (hN.biUnion fun p _ => (Set.finite_singleton p.1).prod (hM.1 p.2)).subset ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨k, hk1, hk2⟩ := exists_of_ne hij
    refine Set.mem_biUnion (x := (i, k)) hk1 ?_
    exact ⟨rfl, hk2⟩

theorem shift_cone : IsConeMatrix (shift A) := by
  constructor
  · intro i
    refine (Set.finite_Iic (i + 1)).subset ?_
    intro j hj
    simp only [Set.mem_setOf_eq, shift, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
    simp [hj.1]
  · intro j
    refine (Set.finite_Iic j).subset ?_
    intro i hi
    simp only [Set.mem_setOf_eq, shift, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    simp only [Set.mem_Iic]
    omega

theorem shiftT_cone : IsConeMatrix (shiftT A) := by
  constructor
  · intro i
    refine (Set.finite_Iic i).subset ?_
    intro j hj
    simp only [Set.mem_setOf_eq, shiftT, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
    simp only [Set.mem_Iic]
    omega
  · intro j
    refine (Set.finite_Iic (j + 1)).subset ?_
    intro i hi
    simp only [Set.mem_setOf_eq, shiftT, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    simp [hi.1]

theorem sst (i j : ℕ) : coneMul (shift A) (shiftT A) i j = coneOne A i j := by
  unfold coneMul
  rw [finsum_eq_single _ (i + 1)]
  · simp only [shift, shiftT, coneOne]
    by_cases h : i = j
    · simp [h]
    · have : ¬ (i + 1 = j + 1) := by omega
      simp [h, this]
  · intro k hk
    simp [shift, hk]

theorem sts (i j : ℕ) :
    coneMul (shiftT A) (shift A) i j = if i = j ∧ i ≠ 0 then 1 else 0 := by
  unfold coneMul
  rw [finsum_eq_single _ (i - 1)]
  · simp only [shift, shiftT]
    by_cases h : i = j ∧ i ≠ 0
    · have h1 : i = i - 1 + 1 := by omega
      have h2 : j = i - 1 + 1 := by omega
      obtain ⟨rfl, _⟩ := h
      simp only [if_pos h1]
      simp [‹i ≠ 0›]
    · rw [if_neg h]
      by_cases h3 : i = i - 1 + 1
      · have h4 : ¬ (j = i - 1 + 1) := by omega
        simp [h4]
      · simp [h3]
  · intro k hk
    have : ¬ (i = k + 1) := by omega
    simp [shiftT, this]

end OMA.S_mo_221660.Pf

open OMA.S_mo_221660 OMA.S_mo_221660.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_221660.main := by
  intro A _
  refine ⟨closure, absorb, shift_cone, shiftT_cone, ?_, ?_, ?_⟩
  · funext i j
    exact sst i j
  · refine (Set.finite_singleton ((0 : ℕ), (0 : ℕ))).subset ?_
    rintro ⟨i, j⟩ hij
    simp only [Set.mem_setOf_eq, sts, coneOne] at hij
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    by_contra hc
    apply hij
    by_cases h : i = j
    · have : j ≠ 0 := by omega
      subst h
      simp [this]
    · simp [h]
  · intro hA heq
    have := congrFun (congrFun heq 0) 0
    rw [sst, sts] at this
    simp [coneOne] at this
