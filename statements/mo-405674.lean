import Mathlib

/-!
# Quillen–Suslin theorem in a more general context

Source https://mathoverflow.net/questions/405674, asked by Mare.
Credit @evnsnclr.

For every finite dimensional local Frobenius Koszul algebra over a field,
every finitely generated projective left module over its Koszul dual is free.

The opening sentence supplies the finite dimensionality, locality, Frobenius
condition, and Koszul condition. We use associative unital algebras over an
arbitrary field and the usual nonnegative grading in the term Koszul. In the
local case the semisimple degree-zero ring is a division ring. The Koszul
condition is a linear graded resolution of this ring via the degree-zero
projection. Each term can be taken finite free over the local algebra, with
its basis placed in its homological degree. The Frobenius functional need
only be nondegenerate, as the opening sentence specifies Frobenius without
a symmetry requirement.

For the question about the Koszul dual, we take the Yoneda ring of the
degree-zero left module, with multiplication written in composition order.
We take projective and free modules in the ordinary ungraded sense, as in
the exterior algebra example invoking the Quillen–Suslin theorem.

Not stated here: the follow-up asking for a criterion in the negative case
is open-ended. The exterior algebra example illustrates the claim.

The Jordan plane with relation xy - yx = y² is the quadratic dual of a
four-dimensional local Frobenius Koszul algebra. It has a nonfree stably
free module. See https://doi.org/10.1081/AGB-120024865. The kernel of the
split row (y - 1, x) gives a right module witness. The anti-isomorphism
sending x to -x and y to y gives a left module witness.

Controls run over the field of three elements: for the exterior algebra
on two generators and the quadratic dual of the Jordan plane, the
Frobenius pairing matrices both had rank four. The computed dimensions of
the input algebras through degree four were 1, 2, 1, 0, 0. Taking the
annihilator of each quadratic relation space recovered the commutator
relation and the Jordan plane relation, respectively. Both resulting
quadratic duals had dimensions 1, 2, 3, 4, 5, 6 through degree five,
as expected from their ordered monomial bases. Integer normal form
calculations in the Jordan plane verified the row splits and that
(y - 1)² and 1 - (y - 1)x belong to the projection of its kernel
onto the second coordinate.
-/

namespace OMA.S_mo_405674

open CategoryTheory CategoryTheory.Abelian
open scoped DirectSum

universe u v w

section Koszul

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
variable (grading : ℕ → Submodule k A) [GradedAlgebra grading]

/-- The degree-zero left module, with scalars acting via the grading projection. -/
instance degreeZeroModule : Module A (grading 0) :=
  Module.compHom (grading 0) (GradedRing.projZeroRingHom' grading)

def IsFrobenius : Prop :=
  ∃ functional : A →ₗ[k] k,
    (∀ a : A, (∀ b : A, functional (a * b) = 0) → a = 0) ∧
    (∀ b : A, (∀ a : A, functional (a * b) = 0) → b = 0)

/-- In the local case, a linear resolution has finite free terms with
basis in degree `n` in homological position `n`. -/
def IsKoszul : Prop :=
  (∀ a : grading 0, a ≠ 0 → IsUnit a) ∧
  ∃ (rank : ℕ → ℕ)
    (d : ∀ n : ℕ, (Fin (rank (n + 1)) → A) →ₗ[A] (Fin (rank n) → A))
    (augmentation : (Fin (rank 0) → A) →ₗ[A] grading 0),
    Function.Surjective augmentation ∧
    Function.Exact (d 0) augmentation ∧
    (∀ n, Function.Exact (d (n + 1)) (d n)) ∧
    ∀ (n : ℕ) (i : Fin (rank (n + 1))) (j : Fin (rank n)),
      d n (Pi.single i (1 : A)) j ∈ grading 1

end Koszul

/-- The graded ring structure on self-Ext given by Yoneda composition. -/
noncomputable instance yonedaGradedRing {A : Type v} [Ring A]
    (X : ModuleCat.{v} A) : DirectSum.GRing (fun n : ℕ => Ext.{v} X X n) := by
  letI : GradedMonoid.GMul (fun n : ℕ => Ext.{v} X X n) := ⟨fun a b => a.comp b rfl⟩
  letI : GradedMonoid.GOne (fun n : ℕ => Ext.{v} X X n) := ⟨Ext.mk₀ (𝟙 X)⟩
  exact {
    toGMul := inferInstance
    toGOne := inferInstance
    mul_zero a := Ext.comp_zero a X _ _ rfl
    zero_mul b := Ext.zero_comp X _ b _ rfl
    mul_add a b c := Ext.comp_add a b c rfl
    add_mul a b c := Ext.add_comp a b c rfl
    one_mul := by
      rintro ⟨n, a⟩
      change Sigma.mk (0 + n) ((Ext.mk₀ (𝟙 X)).comp a rfl) = Sigma.mk n a
      have h (m : ℕ) (hm : 0 + n = m) :
          Sigma.mk (0 + n) ((Ext.mk₀ (𝟙 X)).comp a rfl) =
            Sigma.mk m ((Ext.mk₀ (𝟙 X)).comp a hm) := by
        subst m
        rfl
      rw [h n (zero_add n), Ext.mk₀_id_comp]
    mul_one := by
      rintro ⟨n, a⟩
      exact congrArg (Sigma.mk n) (Ext.comp_mk₀_id a)
    mul_assoc := by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩
      change Sigma.mk (i + j + l) ((a.comp b rfl).comp c rfl) =
        Sigma.mk (i + (j + l)) (a.comp (b.comp c rfl) rfl)
      have h (m : ℕ) (hm : i + j + l = m) :
          Sigma.mk (i + j + l) ((a.comp b rfl).comp c rfl) =
            Sigma.mk m ((a.comp b rfl).comp c hm) := by
        subst m
        rfl
      rw [h _ (Nat.add_assoc i j l)]
      exact congrArg (Sigma.mk _) (Ext.comp_assoc a b c rfl rfl (Nat.add_assoc i j l))
    natCast n := n • Ext.mk₀ (𝟙 X)
    natCast_zero := zero_nsmul _
    natCast_succ n := succ_nsmul _ _
    intCast n := n • Ext.mk₀ (𝟙 X)
    intCast_ofNat _ := by simp
    intCast_negSucc_ofNat _ := by simp
  }

abbrev KoszulDual {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
    (grading : ℕ → Submodule k A) [GradedAlgebra grading] :=
  ⨁ n : ℕ, Ext.{v} (ModuleCat.of A (grading 0)) (ModuleCat.of A (grading 0)) n

theorem main :
    ∀ (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
      [Module.Finite k A] [IsLocalRing A]
      (grading : ℕ → Submodule k A) [GradedAlgebra grading],
      IsFrobenius (k := k) (A := A) → IsKoszul grading →
      ∀ (M : Type w) [AddCommGroup M] [Module (KoszulDual grading) M],
        Module.Finite (KoszulDual grading) M → Module.Projective (KoszulDual grading) M →
        Module.Free (KoszulDual grading) M := by
  sorry

end OMA.S_mo_405674
