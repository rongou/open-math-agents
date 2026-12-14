import Mathlib

namespace OMA.S_mo_409985

/-- The Cartan realization of a rank `n` Kac–Moody algebra on its complex
Cartan dual `V`, with simple roots `root` and evaluation on the simple
coroots given by `coroot`. -/
structure CartanRealization (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  A : Matrix (Fin n) (Fin n) ℤ
  diagonal (i : Fin n) : A i i = 2
  offDiagonal (i j : Fin n) : i ≠ j → A i j ≤ 0
  zeroSymmetric (i j : Fin n) : A i j = 0 → A j i = 0
  root : Fin n → V
  coroot : Fin n → Module.Dual ℂ V
  rootIndependent : LinearIndependent ℂ root
  corootIndependent : LinearIndependent ℂ coroot
  pairing (i j : Fin n) : coroot i (root j) = (A i j : ℂ)
  dimension : Module.finrank ℂ V + (A.map (Int.castRingHom ℂ)).rank = 2 * n

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

def simpleReflection (D : CartanRealization n V) (i : Fin n) : V ≃ₗ[ℂ] V :=
  Module.reflection (x := D.root i) (f := D.coroot i) (by
    rw [D.pairing, D.diagonal]
    norm_num)

abbrev weylGroup (D : CartanRealization n V) :=
  Subgroup.closure (Set.range (simpleReflection D))

def coxeterExponent (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℕ :=
  if i = j then 1 else
    match A i j * A j i with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | _ => 0

def coxeterMatrix (A : Matrix (Fin n) (Fin n) ℤ) : CoxeterMatrix (Fin n) where
  M := Matrix.of (coxeterExponent A)
  isSymm := by
    ext i j
    change coxeterExponent A j i = coxeterExponent A i j
    simp [coxeterExponent, eq_comm, mul_comm]
  diagonal i := by
    change coxeterExponent A i i = 1
    simp [coxeterExponent]
  off_diagonal i j hij := by
    change coxeterExponent A i j ≠ 1
    unfold coxeterExponent
    rw [if_neg hij]
    split <;> decide

/--
MathOverflow https://mathoverflow.net/questions/409985, asked by fool rabbit.
Credit @evnsnclr.

The Weyl group of a Kac–Moody algebra is isomorphic to the Coxeter group
with the same simple generators and pairwise Coxeter exponents. The
isomorphism sends each Coxeter generator to its fundamental reflection,
as in the question's canonical homomorphism from W′ to W.

The opening sentence specifies a Kac–Moody algebra and its fundamental
reflections. We use the complex Cartan realization of its generalized
Cartan matrix, with independent simple roots and coroots and Cartan
dimension twice the number of simple roots minus the matrix rank
(Kac, §§1.1, 3.7). The Cartan data determine the Weyl group.
The range from 1 through n is reindexed by `Fin n`. The pairwise
exponents in the first paragraph use the table of Kac, Proposition 3.13,
as referenced by Exercise 3.10. The diagonal exponent 1 gives the
involution relation. Mathlib encodes infinity by 0, giving no relation
for that pair.

Integer matrix checks in rank two: for off-diagonal pairs
(`0, 0`), (`-1, -1`), (`-1, -2`), and (`-1, -3`), the orders of the
products were 2, 3, 4, and 6, and the generated groups had the expected
dihedral sizes 4, 6, 8, and 12. For (`-2, -2`) and (`-1, -5`), the
first 20 powers of the product and their translates by the first
reflection gave 40 distinct matrices, as in the infinite dihedral group.

Not stated here: the homeomorphism of the restricted covering map, which
is the geometric step toward the group isomorphism named in the title.
-/
theorem main :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (D : CartanRealization n V),
    ∃ e : (coxeterMatrix D.A).Group ≃* weylGroup D,
      ∀ i, (e ((coxeterMatrix D.A).simple i) : V ≃ₗ[ℂ] V) = simpleReflection D i := by
  sorry

end OMA.S_mo_409985
