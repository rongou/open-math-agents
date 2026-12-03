import OMAStatements.S_mo_162312
import Mathlib
open Matrix OMA.S_mo_162312
 theorem OMA.solution : type_of% @OMA.S_mo_162312.main := by
  intro F _ _ ψ _ hn _ ⟨γ,h⟩
  let f := algebraMap F (Ad F)
  let G := γ.val.map f
  let H := γ.inv.map f
  have hi : G * H = 1 := by
    have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M.map f) γ.val_inv
    simpa [G,H,Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] using hm
  have hid : (!![1,0;0,1] : Matrix (Fin 2) (Fin 2) (Ad F)) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  apply hn
  apply AddMonoidHom.ext
  intro t
  let c : Matrix (Fin 2) (Fin 1) (Ad F) := fun _ _ => t
  let u : Matrix I I (Ad F) := fromBlocks 1 (H * c) 0 1
  have hu : N u := ⟨0,H * c, by simp [u,hid]⟩
  have eqn := (h u hu).2
  change ψ (firstRoot u) = ψ (standardArg (embed G * u * embed H)) at eqn
  have e : embed G * u * embed H = fromBlocks 1 c 0 1 := by
    simp [embed,u,Matrix.fromBlocks_multiply,← Matrix.mul_assoc,hi]
  rw [e] at eqn
  change ψ ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) 0 1) = ψ ((1 : Matrix (Fin 2) (Fin 2) (Ad F)) 0 1 + t) at eqn
  simpa [Matrix.one_apply] using eqn.symm
