import Mathlib

/-!
# Lie structure over $R$-module

Source: https://mathoverflow.net/questions/326198
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

## The question, as the source states it

In Higgins' paper *Baer invariants and the Birkhoff-Witt theorem* (J. Algebra 11 (1969) 469–482,
doi:10.1016/0021-8693(69)90086-6) the following definition is given:

A Lie structure over the `R`-module `M` is a `T(M)`-bimodule `A` together with a bilinear function
`M ⊗ M → A` taking `x ⊗ y ↦ ⟨x, y⟩`, satisfying

* `⟨x, x⟩ = 0`;
* `⟨x, y⟩ t (uv - vu) = (xy - yx) t ⟨u, v⟩`, for all `x, y, u, v ∈ M` and `t ∈ T(M)`; and
* `(⟨x,y⟩z - z⟨x,y⟩) + (⟨y,z⟩x - x⟨y,z⟩) + (⟨z,x⟩y - y⟨z,x⟩) = 0`, for `x, y, z ∈ M`.

"My question is, how does this generalize the case of a Lie algebra over a field? And what is the
motivation behind the second condition? Why can't we simply define a Lie structure over a ring to
be an alternating bilinear law which satisfies the Jacobi identity?"

## How it is formalized

The question is a soft one (the MathOverflow post has no answers); what is stated here is the
precise mathematical content of its first part, "how does this generalize the case of a Lie
algebra": **every Lie algebra `L` over a commutative ring `R` (in particular over a field) carries
a canonical Lie structure over its underlying `R`-module in Higgins' sense**, namely
`A = U(L)`, the universal enveloping algebra, regarded as a `T(L)`-bimodule through the canonical
algebra map `T(L) → U(L)`, with `⟨x, y⟩ := ι ⁅x, y⁆` (`ι : L → U(L)` the canonical map).
In `U(L)` one has `ι⁅x, y⁆ = ι x * ι y - ι y * ι x`, so the second condition says exactly that the
bracket behaves like the commutator `xy - yx` (both sides become `(xy - yx) t (uv - vu)`).

How every notion is read:

* `R` is a commutative ring, `M` an `R`-module, `T(M) = TensorAlgebra R M`, and for `x y : M` the
  product `xy ∈ T(M)` is `TensorAlgebra.ι R x * TensorAlgebra.ι R y`.
* A `T(M)`-bimodule `A` is encoded by the Mathlib bimodule convention: a left module over `T(M)`
  and a left module over `T(M)ᵐᵒᵖ` (the right action `a · t` is `MulOpposite.op t • a`) whose
  actions commute (`SMulCommClass`), both compatible with the `R`-module structure of `A`
  (`IsScalarTower`).  Thus `⟨x,y⟩ t (uv - vu)` is `op (t * (uv - vu)) • ⟨x, y⟩` and
  `(xy - yx) t ⟨u,v⟩` is `((xy - yx) * t) • ⟨u, v⟩`.
* The bilinear function `M ⊗ M → A` is a bilinear map `bracket : M →ₗ[R] M →ₗ[R] A`.
* `IsLieStructure R M A bracket` is the conjunction of Higgins' three conditions, verbatim.
* For a Lie algebra `L`, `U(L) = UniversalEnvelopingAlgebra R L`, `φ = toEnveloping R L` is the
  canonical quotient map `T(L) → U(L)` (`UniversalEnvelopingAlgebra.mkAlgHom`, the unique
  `R`-algebra map extending `ι`), the bimodule structure is `t • a = φ(t) * a`,
  `a · t = a * φ(t)`, and `envelopingBracket R L x y = φ(⁅x, y⁆) = ι ⁅x, y⁆`.
-/

namespace OMA.S_mo_326198

open MulOpposite

/-- **Higgins' Lie structure over the `R`-module `M`** (P. J. Higgins, *Baer invariants and the
Birkhoff-Witt theorem*, J. Algebra 11 (1969) 469–482).

`A` is a `T(M)`-bimodule, `T(M) = TensorAlgebra R M`: following the Mathlib convention for
bimodules, the left action is `t • a` and the right action `a · t` is `MulOpposite.op t • a`; the
two actions commute (`SMulCommClass`) and both are compatible with the `R`-module structure of `A`
(`IsScalarTower`).  `bracket` is the bilinear function `M ⊗ M → A`, `x ⊗ y ↦ ⟨x, y⟩`, and for
`x y : M` the product `xy` is `ι x * ι y` in `T(M)`. -/
structure IsLieStructure (R : Type*) (M : Type*) (A : Type*)
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
    [Module (TensorAlgebra R M) A] [Module (TensorAlgebra R M)ᵐᵒᵖ A]
    [SMulCommClass (TensorAlgebra R M) (TensorAlgebra R M)ᵐᵒᵖ A]
    [IsScalarTower R (TensorAlgebra R M) A] [IsScalarTower R (TensorAlgebra R M)ᵐᵒᵖ A]
    (bracket : M →ₗ[R] M →ₗ[R] A) : Prop where
  /-- (i) `⟨x, x⟩ = 0`. -/
  bracket_self : ∀ x : M, bracket x x = 0
  /-- (ii) `⟨x, y⟩ t (uv - vu) = (xy - yx) t ⟨u, v⟩` for all `x y u v ∈ M`, `t ∈ T(M)`. -/
  bracket_mul_comm : ∀ (x y u v : M) (t : TensorAlgebra R M),
    op (t * (TensorAlgebra.ι R u * TensorAlgebra.ι R v
        - TensorAlgebra.ι R v * TensorAlgebra.ι R u)) • bracket x y =
      ((TensorAlgebra.ι R x * TensorAlgebra.ι R y
        - TensorAlgebra.ι R y * TensorAlgebra.ι R x) * t) • bracket u v
  /-- (iii) `(⟨x,y⟩z - z⟨x,y⟩) + (⟨y,z⟩x - x⟨y,z⟩) + (⟨z,x⟩y - y⟨z,x⟩) = 0`. -/
  jacobi : ∀ x y z : M,
    (op (TensorAlgebra.ι R z) • bracket x y - TensorAlgebra.ι R z • bracket x y) +
      (op (TensorAlgebra.ι R x) • bracket y z - TensorAlgebra.ι R x • bracket y z) +
      (op (TensorAlgebra.ι R y) • bracket z x - TensorAlgebra.ι R y • bracket z x) = 0

section Enveloping

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The canonical `R`-algebra map `φ : T(L) → U(L)`: the quotient map defining `U(L)`.  It sends
`x ∈ L ⊆ T(L)` to `ι x`, where `ι = UniversalEnvelopingAlgebra.ι R : L → U(L)`. -/
noncomputable def toEnveloping : TensorAlgebra R L →ₐ[R] UniversalEnvelopingAlgebra R L :=
  UniversalEnvelopingAlgebra.mkAlgHom R L

/-- Left `T(L)`-action on `U(L)`: `t • a = φ(t) * a`, `φ = toEnveloping`. -/
noncomputable instance instLeftModule :
    Module (TensorAlgebra R L) (UniversalEnvelopingAlgebra R L) :=
  Module.compHom (UniversalEnvelopingAlgebra R L) (toEnveloping R L).toRingHom

/-- Right `T(L)`-action on `U(L)`: `a · t = op t • a = a * φ(t)`. -/
noncomputable instance instRightModule :
    Module (TensorAlgebra R L)ᵐᵒᵖ (UniversalEnvelopingAlgebra R L) :=
  Module.compHom (UniversalEnvelopingAlgebra R L) (RingHom.op (toEnveloping R L).toRingHom)

instance instSMulCommClass : SMulCommClass (TensorAlgebra R L) (TensorAlgebra R L)ᵐᵒᵖ
    (UniversalEnvelopingAlgebra R L) where
  smul_comm t s a := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective s
    show toEnveloping R L t * (a * toEnveloping R L s) = toEnveloping R L t * a * toEnveloping R L s
    rw [mul_assoc]

instance instIsScalarTowerLeft :
    IsScalarTower R (TensorAlgebra R L) (UniversalEnvelopingAlgebra R L) where
  smul_assoc r t a := by
    show toEnveloping R L (r • t) * a = r • (toEnveloping R L t * a)
    rw [map_smul, smul_mul_assoc]

instance instIsScalarTowerRight :
    IsScalarTower R (TensorAlgebra R L)ᵐᵒᵖ (UniversalEnvelopingAlgebra R L) where
  smul_assoc r s a := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective s
    show a * toEnveloping R L (r • s) = r • (a * toEnveloping R L s)
    rw [map_smul, mul_smul_comm]

/-- The bracket `⟨x, y⟩ := ι ⁅x, y⁆ = φ(⁅x, y⁆)` of a Lie algebra `L` (the image in `U(L)` of
`⁅x, y⁆ ∈ L ⊆ T(L)`), as a bilinear map `L → L → U(L)`. -/
noncomputable def envelopingBracket : L →ₗ[R] L →ₗ[R] UniversalEnvelopingAlgebra R L :=
  LinearMap.mk₂ R (fun x y => toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆))
    (fun x₁ x₂ y => by first | (simp only [add_lie, map_add]; done) | simp)
    (fun c x y => by first | (simp only [smul_lie, map_smul]; done) | simp)
    (fun x y₁ y₂ => by first | (simp only [lie_add, map_add]; done) | simp)
    (fun c x y => by first | (simp only [lie_smul, map_smul]; done) | simp)

end Enveloping

/-- Every Lie algebra `L` over a commutative ring `R` gives a Lie structure over the `R`-module
`L` in Higgins' sense: `A = U(L)` (a `T(L)`-bimodule via `φ`) with `⟨x, y⟩ = ι ⁅x, y⁆`. -/
theorem main : ∀ (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L],
    IsLieStructure R L (UniversalEnvelopingAlgebra R L) (envelopingBracket R L) := by
  sorry

end OMA.S_mo_326198
