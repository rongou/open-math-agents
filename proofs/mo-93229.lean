import OMAStatements.S_mo_93229
import Mathlib
open OMA.S_mo_93229
private theorem impossible (f : Polynomial ℂ) (h : ∀ t : ℂˣ, f.eval (t : ℂ) = (↑t⁻¹ : ℂ)) : False := by
  have he : Set.EqOn (fun z : ℂ => z * f.eval z) (fun _ => 1) ({0}ᶜ : Set ℂ) := by
    intro z hz
    let t := Units.mk0 z (by simpa using hz)
    change (t : ℂ) * f.eval (t : ℂ) = 1
    rw [h]; simp
  have hc := he.closure (continuous_id.mul f.continuous) continuous_const
  have hh := hc (x := 0) (by simp : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ))
  simpa using hh
theorem OMA.solution : type_of% @OMA.S_mo_93229.main := by
  refine ⟨by simp [act], by simp [act, mul_assoc, mul_comm, mul_left_comm], ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      let t := Units.mk0 (-1 : ℂ) (by norm_num)
      have h := hp t
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      simp [act,t] at a b
      exact Prod.ext (by linear_combination -a / 2) (by linear_combination -b / 2)
    · rintro rfl t
      simp [act]
  · intro neg he
    have h : ((1,1) : Plane) ∈ ⋃ q ∈ fixed, basin neg q := he.symm ▸ Set.mem_univ _
    simp only [Set.mem_iUnion] at h
    obtain ⟨q, _, f, g, _, H⟩ := h
    cases neg with
    | false => exact impossible g (fun t => by simpa [act] using congrArg Prod.snd (H t))
    | true => exact impossible f (fun t => by simpa [act] using congrArg Prod.fst (H t))
