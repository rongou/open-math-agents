import OMAStatements.S_mo_206746
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_206746

theorem boxDiff_eq' (v : ℤ → Bool × Bool × Bool × Bool) (k : ℤ) :
    boxDiff v k = (false, (v k).1, (v k).1, xor (v k).2.1 (v k).2.2.1) := rfl

theorem box_part1 (p q s : ℤ) (v : ℤ → Bool × Bool × Bool × Bool) :
    (∀ k, boxDiff (boxDiff v) k = boxZero) ∧
      (∀ k, boxDiff (uShift v) k = uShift (boxDiff v) k) ∧
      (InBoxAs p q s v → InBoxAs p q s (boxDiff v)) ∧
      (InBoxAs p q s v → InBoxAs p q s (uShift v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rw [boxDiff_eq', boxDiff_eq']
    simp [boxZero]
  · intro k; rfl
  · intro hv k
    obtain ⟨h1, h2, h3, h4⟩ := hv k
    rw [boxDiff_eq']
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; simp at h
    · intro h; have := h1 h; omega
    · intro h; have := h1 h; omega
    · intro h
      simp only at h
      cases hb : (v k).2.1
      · cases hc : (v k).2.2.1
        · rw [hb, hc] at h; simp at h
        · have := h3 hc; omega
      · have := h2 hb; omega
  · intro hv k
    obtain ⟨h1, h2, h3, h4⟩ := hv (k - 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := h1 h; omega
    · intro h; have := h2 h; omega
    · intro h; have := h3 h; omega
    · intro h; have := h4 h; omega

theorem box_acyclic (p q s : ℤ) (hs : s ≠ q - p) (v : ℤ → Bool × Bool × Bool × Bool)
    (hv : InBoxAs p q s v) (hc : ∀ k, boxDiff v k = boxZero) :
    ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = v k := by
  refine ⟨fun k => ((v k).2.1, if q - k ≤ s then (v k).2.2.2 else false,
    if q - k ≤ s then false else (v k).2.2.2, false), ?_, ?_⟩
  · intro k
    obtain ⟨h1, h2, h3, h4⟩ := hv k
    have hk := hc k
    rw [boxDiff_eq'] at hk
    simp only [boxZero, Prod.mk.injEq] at hk
    obtain ⟨-, ha, -, hx⟩ := hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      simp only at h
      have := h2 h
      have hc' : (v k).2.2.1 = true := by
        revert hx h; cases (v k).2.1 <;> cases (v k).2.2.1 <;> simp
      have := h3 hc'
      omega
    · intro h
      simp only at h
      split_ifs at h with hq
      · have := h4 h; omega
    · intro h
      simp only at h
      split_ifs at h with hq
      · have := h4 h
        constructor
        · by_contra hp
          apply hs
          omega
        · omega
    · intro h; simp at h
  · intro k
    have hk := hc k
    rw [boxDiff_eq'] at hk
    simp only [boxZero, Prod.mk.injEq] at hk
    obtain ⟨-, ha, -, hx⟩ := hk
    rw [boxDiff_eq']
    have hbc : (v k).2.2.1 = (v k).2.1 := by
      revert hx; cases (v k).2.1 <;> cases (v k).2.2.1 <;> simp
    generalize v k = t at ha hbc ⊢
    obtain ⟨a, b, c, e⟩ := t
    simp only at ha hbc ⊢
    subst ha hbc
    split_ifs <;> simp

theorem box_torsion (p q s : ℤ) (hs : s = q - p) :
    InBoxAs p q s (torsionCycle p) ∧
        (∀ k, boxDiff (torsionCycle p) k = boxZero) ∧
        (¬ ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = torsionCycle p k) ∧
        (∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = uShift (torsionCycle p) k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    unfold torsionCycle
    split_ifs with hk
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h ⊢ <;> omega
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [boxZero] at h
  · intro k
    rw [boxDiff_eq']
    unfold torsionCycle
    split_ifs <;> simp [boxZero]
  · rintro ⟨w, hw, hd⟩
    have hk := hd (p - 1)
    rw [boxDiff_eq'] at hk
    have hx := congrArg (fun t => t.2.2.2) hk
    simp only [torsionCycle] at hx
    obtain ⟨-, h2, h3, -⟩ := hw (p - 1)
    cases hb : (w (p - 1)).2.1
    · cases hc : (w (p - 1)).2.2.1
      · rw [hb, hc] at hx; simp at hx
      · have := h3 hc; omega
    · have := h2 hb; omega
  · refine ⟨fun k => if k = p then (false, true, false, false) else boxZero, ?_, ?_⟩
    · intro k
      by_cases hk : k = p
      · simp only [hk, if_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h ⊢ <;> omega
      · simp only [hk, if_false]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [boxZero] at h
    · intro k
      rw [boxDiff_eq']
      unfold uShift torsionCycle
      by_cases hk : k = p
      · simp [hk]
      · have : k - 1 ≠ p - 1 := by omega
        simp [hk, this, boxZero]

end OMA.S_mo_206746

open OMA.S_mo_206746 in
theorem OMA.solution : type_of% @OMA.S_mo_206746.main := by
  refine ⟨fun p q s v => box_part1 p q s v,
    fun p q s => ⟨fun hs => box_acyclic p q s hs, fun hs => box_torsion p q s hs⟩, ?_, ?_⟩
  · intro s x
    refine ⟨?_, ?_⟩
    · intro hx k h
      have := hx (k - 1) h
      omega
    · intro h k
      have := h (k + 1)
      simpa [uShift] using this
  · refine ⟨?_, box_torsion (-1) 1 2 (by norm_num), box_torsion 1 (-1) (-2) (by norm_num)⟩
    intro v1 v2 h1 c1 h2 c2
    exact ⟨box_acyclic 1 (-1) 0 (by norm_num) v1 h1 c1,
      box_acyclic (-1) 1 0 (by norm_num) v2 h2 c2⟩
