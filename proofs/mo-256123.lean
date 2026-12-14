import OMAStatements.S_mo_256123
import Mathlib

open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_256123.main := by
  intro R _
  constructor
  · intro H I a
    constructor
    · intro ha b hb
      exact hb a ha
    · intro hab
      by_contra ha
      have hne : (LinearMap.toSpanSingleton R (R ⧸ (I : Submodule R R))
          (Submodule.Quotient.mk a)) ≠ 0 := by
        intro h0
        have := LinearMap.congr_fun h0 1
        simp only [LinearMap.toSpanSingleton_apply, one_smul, LinearMap.zero_apply,
          Submodule.Quotient.mk_eq_zero] at this
        exact ha this
      obtain ⟨h, hh⟩ := H I R _ 0 hne
      apply hh
      have key : ∀ r : R, h (Submodule.Quotient.mk r) = r * h (Submodule.Quotient.mk 1) := by
        intro r
        have : (Submodule.Quotient.mk r : R ⧸ (I : Submodule R R)) = r • Submodule.Quotient.mk 1 := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        rw [this, LinearMap.map_smul, smul_eq_mul]
      have hb : ∀ x ∈ I, x * h (Submodule.Quotient.mk 1) = 0 := by
        intro x hx
        rw [← key, (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]
      have hab' := hab _ hb
      apply LinearMap.ext
      intro r
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.zero_apply,
        map_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      rw [key, mul_assoc, hab', mul_zero]
  · intro H2 I M _ _ f g hfg
    obtain ⟨m, hm⟩ : ∃ m, f m ≠ g m := by
      by_contra hc
      push Not at hc
      exact hfg (LinearMap.ext hc)
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I : Submodule R R) (f m - g m)
    have haI : a ∉ I := by
      intro hI
      have : f m - g m = 0 := by rw [← ha]; exact (Submodule.Quotient.mk_eq_zero _).2 hI
      exact hm (sub_eq_zero.1 this)
    have := mt (H2 I a).2 haI
    push Not at this
    obtain ⟨b, hb, hab⟩ := this
    refine ⟨(I : Submodule R R).liftQ (LinearMap.toSpanSingleton R R b) ?_, ?_⟩
    · intro x hx
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hb x hx
    · intro heq
      have h1 := LinearMap.congr_fun heq m
      simp only [LinearMap.comp_apply] at h1
      have h2 := sub_eq_zero.2 h1
      rw [← map_sub, ← ha, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
        smul_eq_mul] at h2
      exact hab h2
