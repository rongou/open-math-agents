import OMAStatements.S_mo_217779

open OMA.S_mo_217779

/-
Crux: For every m : ℕ, equations : Equations ℚ m, and fields K and L
of characteristic zero with an algebra structure of K on L, extending
equations from ℚ to K and then to L equals extending them from ℚ to L,
using the canonical rational algebra structures. In particular the finite
extension in HasAbsoluteType inherits the relative-rank bound imposed by
the target on all finite extensions of the same p-adic field.
-/
private theorem extend_rational_tower {K L : Type} [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] {m : ℕ}
    (equations : Equations ℚ m) :
    extendEquations (L := L) (extendEquations (L := K) equations) =
      extendEquations (L := L) equations := by
  have coefficientMap :
      (algebraMap K L).comp (algebraMap ℚ K) = algebraMap ℚ L :=
    Subsingleton.elim _ _
  simp only [extendEquations, Set.image_image, MvPolynomial.map_map, coefficientMap]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217779.main) := by
  intro existsGroup
  have listed : ListedType 3 (CartanMatrix.B 3) 2 := by
    exact Or.inl ⟨by decide, rfl, rfl⟩
  obtain ⟨m, equations, _, localProperties⟩ := existsGroup 3 (CartanMatrix.B 3) 2 listed
  letI primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have atBase := localProperties 2 primeTwo (Padic 2)
    inferInstance inferInstance inferInstance
  obtain ⟨L, fieldL, algebraL, finiteL, splitTorus, _⟩ := atBase.2.1
  letI : Field L := fieldL
  letI : Algebra (Padic 2) L := algebraL
  letI : CharZero L := charZero_of_injective_algebraMap
    (algebraMap (Padic 2) L).injective
  have splitOverL : HasSplitTorus
      (extendEquations (L := L) (extendEquations (L := Padic 2) equations)) 3 :=
    splitTorus
  rw [extend_rational_tower] at splitOverL
  have atExtension := localProperties 2 primeTwo L fieldL algebraL finiteL
  have impossible : 3 ≤ 2 := atExtension.2.2.2 3 splitOverL
  exact (by decide : ¬ (3 ≤ 2)) impossible
