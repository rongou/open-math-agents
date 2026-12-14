import OMAStatements.S_mo_218650
import Mathlib

-- Problem: mo-218650
-- Upstream: https://mathoverflow.net/questions/218650
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_218650

theorem OMA.solution : type_of% @OMA.S_mo_218650.main := by
  constructor
  · intro r m
    let W := {w : Word r | w.length ≤ m}
    have hw : W.Finite := List.finite_length_le (Sym r) m
    have hf : Finite (DehnPres r m) := by
      let f : DehnPres r m → Set (Word r × Word r) := fun P => ↑P.rules
      have hinj : Function.Injective f := by
        intro P Q h
        have he : P.rules = Q.rules := Finset.coe_injective h
        cases P
        cases Q
        congr
      refine @Finite.of_injective_finite_range _ _ f hinj ?_
      apply (hw.prod hw).powerset.subset
      rintro _ ⟨P, rfl⟩ p hp
      have h := (P.valid p hp).2
      change p.1.length ≤ m ∧ p.2.length ≤ m
      omega
    refine ⟨hf, fun δ => ?_⟩
    exact (Set.finite_range δ).bddAbove.imp fun B h P => h (Set.mem_range_self P)
  · intro r m P k w₁ w₂ steps
    induction steps with
    | refl => simp
    | step hs _ ih =>
      obtain ⟨pre, suf, rule, hr, rfl, rfl⟩ := hs
      have h := (P.valid rule hr).1
      simp only [List.length_append] at ih ⊢
      omega
