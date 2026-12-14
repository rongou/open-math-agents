import OMAStatements.S_mo_441965
import Mathlib

-- Proof of both claims. If p(T) < u(T), take the last time s <= T with u(s) <= p(s). On (s, T] we
-- have u > p >= 0, so u' = h <= p' a.e. there, and the fundamental theorem of calculus for the
-- Lipschitz (hence absolutely continuous) function p - u gives p(T) - u(T) >= p(s) - u(s) >= 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_441965
open MeasureTheory Set

lemma sol_adm {h : ℝ → ℝ} {a : ℝ} {u : ℝ → ℝ} (hu : IsSol h a u) : IsAdm h a u :=
  ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.2⟩

/-- A solution lies below every competitor. -/
lemma sol_le_adm {h : ℝ → ℝ} {a : ℝ} {u p : ℝ → ℝ} (hu : IsSol h a u) (hp : IsAdm h a p)
    (T : ℝ) (hT : 0 ≤ T) : u T ≤ p T := by
  obtain ⟨⟨Ku, hKu⟩, -, -, hcomp, hu0⟩ := hu
  obtain ⟨⟨Kp, hKp⟩, hpnn, hpd, hp0⟩ := hp
  refine le_of_not_gt fun hlt => ?_
  set S : Set ℝ := {t ∈ Icc 0 T | u t ≤ p t} with hS
  have hsub : Icc 0 T ⊆ Ici (0:ℝ) := fun x hx => hx.1
  have hcl : IsClosed S :=
    isClosed_Icc.isClosed_le ((hKu.mono hsub).continuousOn) ((hKp.mono hsub).continuousOn)
  have hcpt : IsCompact S := isCompact_Icc.of_isClosed_subset hcl (sep_subset _ _)
  have h0S : (0:ℝ) ∈ S := ⟨⟨le_refl 0, hT⟩, by rw [hu0, hp0]⟩
  have hbdd : BddAbove S := ⟨T, fun x hx => hx.1.2⟩
  set s := sSup S with hs
  have hsS : s ∈ S := hcpt.sSup_mem ⟨0, h0S⟩
  have hs0 : 0 ≤ s := le_csSup hbdd h0S
  have hsT : s ≤ T := hsS.1.2
  -- after s, u stays strictly above p
  have hgt : ∀ x ∈ Ioc s T, p x < u x := by
    intro x hx
    refine lt_of_not_ge fun hle => ?_
    have hxS : x ∈ S := ⟨⟨le_trans hs0 hx.1.le, hx.2⟩, hle⟩
    have := le_csSup hbdd hxS
    linarith [hx.1]
  have hsub2 : uIcc s T ⊆ Ici (0:ℝ) := by
    rw [uIcc_of_le hsT]
    intro x hx
    exact le_trans hs0 hx.1
  have hpac : AbsolutelyContinuousOnInterval p s T :=
    (hKp.mono hsub2).absolutelyContinuousOnInterval
  have huac : AbsolutelyContinuousOnInterval u s T :=
    (hKu.mono hsub2).absolutelyContinuousOnInterval
  have hfac : AbsolutelyContinuousOnInterval (fun x => p x - u x) s T := hpac.sub huac
  have hftc := hfac.integral_deriv_eq_sub
  have hIoc : Ioc s T ⊆ Ioi (0:ℝ) := fun x hx => lt_of_le_of_lt hs0 hx.1
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioc s T)), 0 ≤ deriv (fun x => p x - u x) x := by
    have e1 := ae_restrict_of_ae_restrict_of_subset hIoc hcomp
    have e2 := ae_restrict_of_ae_restrict_of_subset hIoc hpd
    have e3 : ∀ᵐ x ∂(volume.restrict (Ioc s T)), x ∈ Ioc s T := ae_restrict_mem measurableSet_Ioc
    have e4 := ae_restrict_of_ae (μ := volume) (s := Ioc s T) hpac.ae_differentiableAt
    have e5 := ae_restrict_of_ae (μ := volume) (s := Ioc s T) huac.ae_differentiableAt
    filter_upwards [e1, e2, e3, e4, e5] with x hx1 hx2 hx3 hx4 hx5
    have hxI : x ∈ uIcc s T := by
      rw [uIcc_of_le hsT]
      exact ⟨hx3.1.le, hx3.2⟩
    have hdp := hx4 hxI
    have hdu := hx5 hxI
    have hux : 0 < u x := lt_of_le_of_lt (hpnn x (le_of_lt (hIoc hx3))) (hgt x hx3)
    have heq : deriv u x = h x := by
      rcases mul_eq_zero.mp hx1 with h1 | h1
      · linarith
      · linarith
    have hfun : (fun x => p x - u x) = p - u := rfl
    rw [hfun, (hdp.hasDerivAt.sub hdu.hasDerivAt).deriv]
    linarith
  have hint : 0 ≤ ∫ x in s..T, deriv (fun x => p x - u x) x := by
    rw [intervalIntegral.integral_of_le hsT]
    exact setIntegral_nonneg_of_ae_restrict hnn
  rw [hftc] at hint
  have := hsS.2
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_441965.main := by
  intro h _ _ a _
  refine ⟨fun u v hu hv t ht => le_antisymm (sol_le_adm hu (sol_adm hv) t ht)
    (sol_le_adm hv (sol_adm hu) t ht), fun u hu T hT => ⟨⟨u, sol_adm hu, rfl⟩, ?_⟩⟩
  rintro y ⟨p, hp, rfl⟩
  exact sol_le_adm hu hp T hT

