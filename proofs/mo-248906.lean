-- Upstream: statements/mo-248906.lean (declaration OMA.S_mo_248906.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_248906
import Mathlib

open OMA.S_mo_248906

namespace SBmo248906

theorem cm_iff {G : Type} [Group G] (c : G) (hc : c * c = 1) (H : Subgroup' G) :
    IsCMSubfield c H ↔ (¬ H.carrier c ∧ ∀ g : G, H.carrier (g⁻¹ * c * g * c)) := by
  have cinv : c⁻¹ = c := (eq_inv_of_mul_eq_one_left hc).symm
  constructor
  · rintro ⟨Hp, hsub, htr, him, hidx⟩
    refine ⟨?_, fun g => ?_⟩
    · have := him 1
      simpa using this
    · rcases hidx _ (htr g) with h | h
      · exact absurd h (him g)
      · exact h
  · rintro ⟨hnc, hall⟩
    have hconj : ∀ h, H.carrier h → H.carrier (c * h * c) := by
      intro h hh
      have := H.mul_mem hh (hall h)
      have e : h * (h⁻¹ * c * h * c) = c * h * c := by group
      rwa [e] at this
    let Hp : Subgroup' G :=
      { carrier := fun h => H.carrier h ∨ H.carrier (h * c)
        one_mem := Or.inl H.one_mem
        mul_mem := by
          intro a b ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact Or.inl (H.mul_mem ha hb)
          · right
            have := H.mul_mem ha hb
            rwa [← mul_assoc] at this
          · right
            have := H.mul_mem ha (hconj b hb)
            have e : a * c * (c * b * c) = a * b * c := by
              calc a * c * (c * b * c) = a * (c * c) * b * c := by group
                _ = a * b * c := by rw [hc, mul_one]
            rwa [e] at this
          · left
            have := H.mul_mem ha (hconj _ hb)
            have e : a * c * (c * (b * c) * c) = a * b := by
              calc a * c * (c * (b * c) * c) = a * (c * c) * b * (c * c) := by group
                _ = a * b := by rw [hc, mul_one, mul_one]
            rwa [e] at this
        inv_mem := by
          intro a ha
          rcases ha with ha | ha
          · exact Or.inl (H.inv_mem ha)
          · right
            have := hconj _ (H.inv_mem ha)
            have e : c * (a * c)⁻¹ * c = a⁻¹ * c := by
              rw [mul_inv_rev, cinv]
              calc c * (c * a⁻¹) * c = (c * c) * a⁻¹ * c := by group
                _ = a⁻¹ * c := by rw [hc, one_mul]
            rwa [e] at this }
    refine ⟨Hp, fun h hh => Or.inl hh, fun g => Or.inr (hall g), fun g hg => ?_, fun h hh => hh⟩
    have := H.mul_mem (H.inv_mem hg) (hall g)
    have e : (g⁻¹ * c * g)⁻¹ * (g⁻¹ * c * g * c) = c := by group
    rw [e] at this
    exact hnc this

variable {C : Type} [AddCommGroup C]

theorem mul_def (p q : GenDihedral C) :
    p * q = (if p.2 then p.1 - q.1 else p.1 + q.1, xor p.2 q.2) := rfl

theorem inv_def (p : GenDihedral C) : p⁻¹ = (if p.2 then p.1 else -p.1, p.2) := rfl

theorem one_def : (1 : GenDihedral C) = (0, false) := rfl

theorem conjc (x : C) (b : Bool) :
    ((x, b) : GenDihedral C)⁻¹ * dihConj C * (x, b) =
      (if b then x + x else -(x + x), true) := by
  cases b <;> refine Prod.ext ?_ rfl <;> simp [mul_def, inv_def, dihConj] <;> abel

theorem cc : dihConj C * dihConj C = 1 := by
  rw [one_def]; refine Prod.ext ?_ rfl; simp [mul_def, dihConj]

theorem tr_iff : IsTotallyReal (dihConj C) (dihNoEndSubgroup C) ↔ ∀ x : C, x + x = 0 := by
  constructor
  · intro h x
    have := h (x, true)
    rw [conjc] at this
    simpa [dihNoEndSubgroup] using this
  · rintro h ⟨x, b⟩
    rw [conjc]
    cases b <;> simp [dihNoEndSubgroup, h x]

theorem cm_dih : IsCMSubfield (dihConj C) (dihEndSubgroup C) ↔ ∀ x : C, x + x = 0 := by
  rw [cm_iff _ cc]
  have e : ∀ (x : C) (b : Bool), ((x, b) : GenDihedral C)⁻¹ * dihConj C * (x, b) * dihConj C =
      (if b then x + x else -(x + x), false) := by
    intro x b
    rw [conjc]
    refine Prod.ext ?_ rfl
    simp [mul_def, dihConj]
  have hne : ¬ (dihEndSubgroup C).carrier (dihConj C) := by
    intro h
    have := congrArg Prod.snd h
    simp [dihConj, one_def] at this
  constructor
  · rintro ⟨-, h⟩ x
    have := h (x, true)
    rw [e] at this
    have := congrArg Prod.fst this
    simpa [one_def] using this
  · intro h
    refine ⟨hne, ?_⟩
    rintro ⟨x, b⟩
    rw [e]
    show _ = 1
    rw [one_def]
    cases b <;> simp [h x]

end SBmo248906

open SBmo248906 in
theorem OMA.solution : type_of% @OMA.S_mo_248906.main := by
  refine ⟨fun c hc H => cm_iff c hc H, ?_, ?_, ?_⟩
  · intro G Φ _ S Ψ hne hcm
    refine ⟨?_, ?_⟩
    · rw [cm_iff _ S.c_sq]
      refine ⟨?_, fun g => ?_⟩
      · intro h
        obtain ⟨φ⟩ := hne
        have h1 := h φ
        have h2 := hcm φ
        tauto
      · have e : g⁻¹ * S.c * g * S.c = 1 := by
          rw [mul_assoc g⁻¹, ← S.c_central g, ← mul_assoc, inv_mul_cancel, one_mul, S.c_sq]
        rw [e]
        exact (reflexSubgroup S Ψ).one_mem
    · intro X conj x h
      have := congrArg Prod.fst h
      simp only [cmPairConj] at this
      obtain ⟨φ⟩ := hne
      have h1 := congrFun this φ
      have h2 := hcm φ
      rw [h1] at h2
      tauto
  · intro C _
    refine ⟨Or.inr rfl, tr_iff, cm_dih⟩
  · refine ⟨ZMod 3, inferInstance, ZMod 2, inferInstance, Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · rw [tr_iff]
      intro h
      exact absurd (h 1) (by decide)
    · rw [cm_dih]
      intro h
      exact absurd (h 1) (by decide)
    · rw [tr_iff]
      decide
    · rw [cm_dih]
      decide
