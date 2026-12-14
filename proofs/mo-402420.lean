import OMAStatements.S_mo_402420
import Mathlib
open OMA.S_mo_402420

theorem OMA.S_mo_402420.omit_eq (a0 z : ℚ) : ∀ ps : List (ℚ × ℚ),
    (∀ p ∈ ps, p.1 ≠ a0) → mlOmit a0 ps z = mlSum ps z
  | [], _ => rfl
  | (a, c) :: ps, h => by
    have ha : a ≠ a0 := h (a, c) (by simp)
    simp only [mlOmit, mlSum, ha, if_false]
    rw [OMA.S_mo_402420.omit_eq a0 z ps (fun p hp => h p (by simp [hp]))]

theorem OMA.S_mo_402420.split (a0 c0 z : ℚ) : ∀ ps : List (ℚ × ℚ), distinctPoles ps →
    (a0, c0) ∈ ps → mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z
  | [], _, h => by simp at h
  | (a, c) :: ps, ⟨hd, hps⟩, h => by
    by_cases ha : a = a0
    · subst ha
      have hc : c = c0 := by
        rcases List.mem_cons.mp h with h' | h'
        · exact (Prod.mk.injEq _ _ _ _ ▸ h').2.symm
        · exact absurd rfl (hd _ h')
      subst hc
      simp only [mlSum, mlOmit, if_true]
      rw [OMA.S_mo_402420.omit_eq a z ps hd]
    · have h' : (a0, c0) ∈ ps := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd (Prod.mk.injEq _ _ _ _ ▸ h').1.symm ha
        · exact h'
      simp only [mlSum, mlOmit, ha, if_false]
      rw [OMA.S_mo_402420.split a0 c0 z ps hps h']
      ring

theorem OMA.S_mo_402420.dot_nonneg : ∀ (g : ℕ) (h : Fin g → ℤ), 0 ≤ dotG g h h
  | 0, _ => le_refl 0
  | k + 1, h => by
    simp only [dotG]
    have := OMA.S_mo_402420.dot_nonneg k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    nlinarith [mul_self_nonneg (h ⟨k, Nat.lt_succ_self k⟩)]

theorem OMA.S_mo_402420.dot_zero_iff : ∀ (g : ℕ) (h : Fin g → ℤ),
    dotG g h h = 0 ↔ ∀ i : Fin g, h i = 0
  | 0, h => by simp [dotG]
  | k + 1, h => by
    simp only [dotG]
    have ih := OMA.S_mo_402420.dot_zero_iff k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hn := OMA.S_mo_402420.dot_nonneg k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hs := mul_self_nonneg (h ⟨k, Nat.lt_succ_self k⟩)
    constructor
    · intro h0
      have h1 : h ⟨k, Nat.lt_succ_self k⟩ * h ⟨k, Nat.lt_succ_self k⟩ = 0 := by linarith
      have h2 := ih.mp (by linarith)
      intro ⟨i, hi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact h2 ⟨i, hlt⟩
      · subst heq; exact mul_self_eq_zero.mp h1
    · intro h0
      rw [h0, (ih.mpr (fun i => h0 _))]; ring

theorem OMA.S_mo_402420.dot_zero_left : ∀ (g : ℕ) (ω : Fin g → ℤ), dotG g (fun _ => 0) ω = 0
  | 0, _ => rfl
  | k + 1, ω => by
    simp only [dotG, zero_mul, zero_add]
    exact OMA.S_mo_402420.dot_zero_left k _

/-- Induction on the pole list for the Mittag-Leffler split; integer algebra for genus one;
induction on g for positivity of the Euclidean form. -/
theorem OMA.solution : type_of% @OMA.S_mo_402420.main := by
  refine ⟨⟨fun ps hps a0 c0 h z => OMA.S_mo_402420.split a0 c0 z ps hps h, ?_⟩, ⟨?_, ?_, ?_⟩,
    OMA.S_mo_402420.dot_nonneg, OMA.S_mo_402420.dot_zero_iff, ?_⟩
  · intro ps _ a0 c0 _ p _ hp; exact sub_ne_zero.mpr (Ne.symm hp)
  · intro ω1 ω2 η1 η2 hη cs
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hs
      have e1 : η1 = 0 := (mul_eq_zero.mp h1).resolve_left hs
      have e2 : η2 = 0 := (mul_eq_zero.mp h2).resolve_left hs
      apply hη; rw [e1, e2]; ring
    · intro hs; rw [hs]; simp
  · intro c hc; simpa [sumInt] using hc
  · intro c; simp [sumInt]
  · intro g h
    constructor
    · intro hω; exact (OMA.S_mo_402420.dot_zero_iff g h).mp (hω h)
    · intro h0 ω
      have : h = fun _ => 0 := funext h0
      subst this
      exact OMA.S_mo_402420.dot_zero_left g ω
