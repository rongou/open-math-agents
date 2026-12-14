import OMAStatements.S_mo_76628
import Mathlib

open OMA.S_mo_76628

theorem norm_two_76628 (d : ℤ) : (2 : ℤ√d).norm = 4 := by
  rw [Zsqrtd.norm_def]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd hmod hdom hufd
  have hd5 : (5 : ℤ) ≤ (d : ℤ) := by omega
  have hnorm : ∀ a : ℤ√(-(d:ℤ)), a.norm = a.re * a.re + (d:ℤ) * a.im * a.im := by
    intro a
    rw [Zsqrtd.norm_def]
    ring
  have hnn : ∀ a : ℤ√(-(d:ℤ)), 0 ≤ a.norm := by
    intro a
    rw [hnorm]
    nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
  have hne2 : ∀ a : ℤ√(-(d:ℤ)), a.norm ≠ 2 := by
    intro a h
    rw [hnorm] at h
    by_cases hy : a.im = 0
    · rw [hy] at h
      have h1 : a.re ≤ 1 := by nlinarith
      have h2 : -1 ≤ a.re := by nlinarith
      interval_cases a.re <;> omega
    · have : 1 ≤ a.im * a.im := by
        rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
      nlinarith [mul_self_nonneg a.re]
  have hirr : Irreducible (2 : ℤ√(-(d:ℤ))) := by
    rw [irreducible_iff]
    constructor
    · rw [Zsqrtd.isUnit_iff_norm_isUnit, norm_two_76628, Int.isUnit_iff]
      omega
    · intro a b hab
      have hn := congrArg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul, norm_two_76628] at hn
      rw [Zsqrtd.isUnit_iff_norm_isUnit, Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff,
        Int.isUnit_iff]
      have ha := hnn a
      have hb := hnn b
      have ha2 := hne2 a
      have hle : a.norm ≤ 4 := by
        by_contra hc
        push_neg at hc
        have : 1 ≤ b.norm := by
          by_contra hc2
          push_neg at hc2
          have : b.norm = 0 := by omega
          rw [this] at hn
          omega
        nlinarith
      generalize a.norm = A at *
      generalize b.norm = B at *
      interval_cases A <;> omega
  have hnp : ¬ Prime (2 : ℤ√(-(d:ℤ))) := by
    intro hp
    have hdiv : (2 : ℤ√(-(d:ℤ))) ∣ (⟨1, 1⟩ : ℤ√(-(d:ℤ))) * ⟨1, -1⟩ := by
      refine ⟨⟨((d:ℤ) + 1) / 2, 0⟩, ?_⟩
      ext
      · simp
        omega
      · simp
    rcases hp.dvd_or_dvd hdiv with ⟨c, hc⟩ | ⟨c, hc⟩
    · have := congrArg Zsqrtd.re hc
      simp at this
      omega
    · have := congrArg Zsqrtd.re hc
      simp at this
      omega
  exact hnp (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
