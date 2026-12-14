import Mathlib

/-!
# Commutation preserving operators

Source: https://mathoverflow.net/questions/223592

Let `A` and `B` be unital `C*`-algebras and let `T : A → B` be a bounded linear bijection that
preserves commuting elements, i.e., `a * b = b * a` implies `T a * T b = T b * T a`.
Does the bitranspose `T** : A** → B**` also preserve commuting elements?

Here `A** = StrongDual ℂ (StrongDual ℂ A)` is equipped with the first Arens product `arensMul`
(which for any `C*`-algebra coincides with the second Arens product and with the multiplication
of the universal enveloping von Neumann algebra `A**`), and `T**` is the second dual
(bitranspose) `bidualMap T : Bidual A →L[ℂ] Bidual B`.

`theorem main` states the affirmative answer.
-/

namespace OMA.S_mo_223592

/-- The second continuous dual `A**` of a complex normed space `A`. -/
abbrev Bidual (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] : Type :=
  StrongDual ℂ (StrongDual ℂ A)

/-- The transpose (dual map) `T* : B* →L[ℂ] A*` of a bounded linear map `T : A →L[ℂ] B`. -/
noncomputable def dualMap {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) : StrongDual ℂ B →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A B ℂ).flip T

/-- The bitranspose (second dual map) `T** : A** →L[ℂ] B**` of `T : A →L[ℂ] B`. -/
noncomputable def bidualMap {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) : Bidual A →L[ℂ] Bidual B :=
  dualMap (dualMap T)

/-- For `Ψ ∈ A**`, the continuous linear map `f ↦ (a ↦ Ψ (b ↦ f (a * b)))` on `A*`. -/
noncomputable def rightActionBidual {A : Type} [CStarAlgebra A]
    (Ψ : Bidual A) : StrongDual ℂ A →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ Ψ).comp
    (((ContinuousLinearMap.compL ℂ A (A →L[ℂ] A) (StrongDual ℂ A)).flip
      (ContinuousLinearMap.mul ℂ A)).comp
      (ContinuousLinearMap.compL ℂ A A ℂ))

/-- The first Arens product `Φ □ Ψ` on the bidual `A**` of a unital `C*`-algebra `A`:
`(Φ □ Ψ) f = Φ (a ↦ Ψ (b ↦ f (a * b)))`.
Since every `C*`-algebra is Arens regular, this coincides with the second Arens product and
with the multiplication on the universal enveloping von Neumann algebra `A**`. -/
noncomputable def arensMul {A : Type} [CStarAlgebra A]
    (Φ Ψ : Bidual A) : Bidual A :=
  Φ.comp (rightActionBidual Ψ)

theorem main :
    ∀ (A : Type) [CStarAlgebra A] (B : Type) [CStarAlgebra B]
      (T : A →L[ℂ] B),
      Function.Bijective T →
      (∀ a b : A, a * b = b * a → T a * T b = T b * T a) →
      ∀ Φ Ψ : Bidual A,
        arensMul Φ Ψ = arensMul Ψ Φ →
        arensMul (bidualMap T Φ) (bidualMap T Ψ) =
          arensMul (bidualMap T Ψ) (bidualMap T Φ) := by
  sorry

end OMA.S_mo_223592
