import OMAStatements.S_mo_326198
import Mathlib
open OMA.S_mo_326198 MulOpposite
section
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
private lemma br (x y : L) : envelopingBracket R L x y = toEnveloping R L (TensorAlgebra.ι R x) * toEnveloping R L (TensorAlgebra.ι R y) - toEnveloping R L (TensorAlgebra.ι R y) * toEnveloping R L (TensorAlgebra.ι R x) := by
  change UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ = _
  simp [toEnveloping]
  aesop
private lemma ls (t : TensorAlgebra R L) (a : UniversalEnvelopingAlgebra R L) : t • a = toEnveloping R L t * a := rfl
private lemma rs (t : TensorAlgebra R L) (a : UniversalEnvelopingAlgebra R L) : op t • a = a * toEnveloping R L t := rfl
end
 theorem OMA.solution : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  constructor
  · intro x; simp [br]
  · intro x y u v t
    simp only [rs, ls, br, map_mul, map_sub, mul_assoc]
  · intro x y z
    simp only [rs, ls, br]
    noncomm_ring
