-- Upstream: statements/mo-300419.lean (declaration OMA.S_mo_300419.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_300419
import Mathlib

open OMA.S_mo_300419 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_300419.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V_W V_Z _ _ _ gStar c
    have hb : ∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0 := by
      intro x
      simp [cotangentBeta, cotangentAlpha]
    have hs : Function.Surjective (cotangentBeta K gStar) := by
      intro z
      exact ⟨((0, z), 0), by simp [cotangentBeta]⟩
    refine ⟨hb, hs, ?_⟩
    constructor
    · rintro ⟨hinj, -, -⟩ hc
      have h := @hinj (1, 0) (0, 0) (by simp [cotangentAlpha, hc])
      simp at h
    · intro hc
      refine ⟨?_, hs, ?_⟩
      · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        simp only [cotangentAlpha, Prod.mk.injEq, neg_inj] at h
        obtain ⟨⟨h1, -⟩, h2⟩ := h
        have : a1 = a2 := mul_left_cancel₀ hc h1
        rw [this, h2]
      · rintro ⟨⟨k, z⟩, w⟩
        constructor
        · intro h
          simp only [cotangentBeta] at h
          refine ⟨(k / c, -w), ?_⟩
          simp only [cotangentAlpha, map_neg, neg_neg, Prod.mk.injEq, and_true]
          refine ⟨by field_simp, ?_⟩
          exact (eq_neg_of_add_eq_zero_left h).symm
        · rintro ⟨x, hx⟩
          rw [← hx]
          exact hb x
  · intro K _ u hu
    have h1 : conormalDerivCoeff u 1 = u.eval 0 := by
      simp [conormalDerivCoeff, derivative_mul]
    have h2 : ∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0 := by
      intro e he
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
      simp [conormalDerivCoeff, derivative_mul, derivative_X_pow]
    refine ⟨h1, h2, ?_⟩
    intro e he
    constructor
    · intro h
      by_contra hne
      exact h (h2 e (by omega))
    · rintro rfl
      rw [h1]
      exact hu
  · intro K _ u e he
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    refine ⟨?_, ?_⟩
    · simp only [logDerivNumer, derivative_mul, derivative_X_pow, Nat.add_sub_cancel]
      ring
    · intro hu
      simp only [logResidueAtZero, logDerivNumer, eval_add, eval_mul, eval_C, eval_X, zero_mul,
        add_zero]
      field_simp
  · intro n e m
    simp [tameResidueMod]
  · intro n m
    simp [tameResidueMod]
  · intro n e he
    simp only [tameResidueMod]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  · intro n hn h
    simp only [tameResidueMod] at h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have h' : (n : ℤ) ∣ 1 := by
      rw [show (1 : ℤ) - 2 = -1 by norm_num, dvd_neg] at h
      exact h
    have := Int.eq_one_of_dvd_one (by positivity) h'
    omega
