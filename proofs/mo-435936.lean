import OMAStatements.S_mo_435936
import Mathlib
open OMA.S_mo_435936
 theorem OMA.solution : type_of% @OMA.S_mo_435936.main := by
  intro G H S T _ _ _ _ ρ σ f F sq fin b c hb hc nb nc _ _ _ _ reg
  let d (p : G × G) : σ.ker := ⟨F (b p.1 p.2) * (c (f p.1) (f p.2))⁻¹, by simp [MonoidHom.mem_ker, sq, hb, hc, S_mo_435936.comm]⟩
  have hd : Continuous d := reg.subtype_mk _
  intro x y
  have h : d (x,y) = d (1,1) := (isPreconnected_range hd).subsingleton ⟨_, rfl⟩ ⟨_, rfl⟩
  have hh := congrArg Subtype.val h
  simpa [d, nb, nc, mul_inv_eq_one] using hh
