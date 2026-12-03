import OMAStatements.S_mo_379035
import Mathlib
open OMA.S_mo_379035
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379035.main) := by
  rintro ⟨e⟩
  have vanish (c : cycles) : c = 0 := by
    have hc := c.property
    change ∀ g h, c.val (mul g h) = c.val g + c.val h at hc
    have hid := hc (0,false) (0,false)
    simp [mul] at hid
    have refl (x : ℤ_[3]) : c.val (x,true) = 0 := by
      have h := hc (x,true) (x,true)
      simp [mul, hid] at h
      linear_combination -h / 2
    apply Subtype.ext
    ext ⟨x,b⟩
    cases b with
    | true => exact refl x
    | false =>
      have h := hc (x,true) (0,true)
      simpa [mul, refl] using h
  have h := vanish (e.symm LinearMap.id)
  have z : (LinearMap.id : ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3]) = 0 := by simpa using congrArg e h
  have := LinearMap.congr_fun z 1
  simpa using this
