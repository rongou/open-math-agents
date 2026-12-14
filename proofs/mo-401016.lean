import OMAStatements.S_mo_401016
import Mathlib

open OMA.S_mo_401016

private lemma projCenter_rep_succ (n : ℕ) (i : Fin (n + 1)) :
    (projCenter n).rep i.succ = 0 := by
  have hmk : Projectivization.mk ℂ (projCenter n).rep (Projectivization.rep_nonzero _) =
      projCenter n := Projectivization.mk_rep _
  unfold projCenter at hmk
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨c, hc⟩
  have h := congr_fun hc i.succ
  simp [Pi.smul_apply] at h
  exact h.symm

theorem OMA.solution : type_of% @OMA.S_mo_401016.main := by
  intro n _
  refine ⟨?_, ?_⟩
  · intro x hx
    let v : Fin (n + 1) → ℂ := fun i => x.rep i.succ
    have hv : v ≠ 0 := by
      intro hv0
      apply hx
      have hxrep : x.rep ≠ 0 := Projectivization.rep_nonzero x
      have hx0 : x.rep 0 ≠ 0 := by
        intro h0
        apply hxrep
        ext k
        refine Fin.cases h0 (fun i => ?_) k
        exact congr_fun hv0 i
      rw [← Projectivization.mk_rep x]
      unfold projCenter
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (x.rep 0) hx0, ?_⟩
      ext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp
      · have hi : x.rep i.succ = 0 := congr_fun hv0 i
        simp [hi]
    let y : Projectivization ℂ (Fin (n + 1) → ℂ) := Projectivization.mk ℂ v hv
    have hy_rep : ∃ c : ℂˣ, c • v = y.rep := by
      have hmk : Projectivization.mk ℂ y.rep (Projectivization.rep_nonzero y) = y :=
        Projectivization.mk_rep y
      dsimp only [y] at hmk
      rw [Projectivization.mk_eq_mk_iff] at hmk
      exact hmk
    rcases hy_rep with ⟨c, hc⟩
    refine ⟨⟨(x, y), ?_⟩, rfl, ?_⟩
    · intro i j
      have hi := congr_fun hc i
      have hj := congr_fun hc j
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hi hj
      rw [← hi, ← hj]
      dsimp only [v]
      ring
    · rintro ⟨⟨x', y'⟩, hw⟩ hx'
      dsimp only at hx'
      subst hx'
      refine Subtype.ext (Prod.ext rfl ?_)
      dsimp only
      have hk : ∃ k : Fin (n + 1), v k ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext k
        exact h k
      rcases hk with ⟨k, hvk⟩
      have hy'k : y'.rep k ≠ 0 := by
        intro hk0
        apply Projectivization.rep_nonzero y'
        ext i
        have hwi := hw i k
        rw [hk0, mul_zero] at hwi
        have := mul_eq_zero.mp hwi.symm
        exact this.resolve_left hvk
      rw [← Projectivization.mk_rep y']
      dsimp only [y]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (y'.rep k / v k) (div_ne_zero hy'k hvk), ?_⟩
      ext i
      simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
      have hwi := hw i k
      dsimp only [v] at hvk ⊢
      field_simp [hvk]
      dsimp only at hwi
      linear_combination hwi
  · intro y
    refine ⟨⟨(projCenter n, y), ?_⟩, rfl, rfl⟩
    intro i j
    rw [projCenter_rep_succ n i, projCenter_rep_succ n j]
    simp
