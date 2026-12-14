import OMAStatements.S_mo_258066
import Mathlib
open OMA.S_mo_258066
private def f (a : ℕ) := 3*((a+2)/3)+4
private def g (a : ℕ) := 3*((a+1)/3)+4
private theorem stuck {a b k} (h : PD f a b k) : a % 3 = 1 → b = a+3 → False := by
  induction h with
  | proj a => unfold f; omega
  | step h1 h2 h ih =>
    intro ha hb
    apply ih
    · omega
    · unfold f; omega
private theorem small : Bound f 1 := by
  intro a b k h
  cases h with
  | proj => decide
  | step h1 h2 h =>
    generalize he : f a = t at h
    cases h with
    | proj => decide
    | step h3 h4 h =>
      exfalso
      apply stuck h
      · unfold f at he; omega
      · unfold f at *; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258066.main) := by
  intro h
  have hf : Kup 3 f := by unfold Kup Monotone f; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  have hg : Kup 3 g := by unfold Kup Monotone g; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  have hb := (h 3 (by decide) f g hf hg (by intro a; unfold f g; omega) 1).mp small
  have hp : PD g 0 3 2 := PD.step (by decide) (by decide) (PD.step (by decide) (by decide) (PD.proj 4))
  have := hb _ _ _ hp
  omega
