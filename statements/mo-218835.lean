import Mathlib.RingTheory.Smooth.Basic

/-!
# Blow-Up Along a Section of a C-Smooth Morphism (MO 218835)

Source: https://mathoverflow.net/questions/218835
Title: Blow up along a section of a smooth morphism

Let C be a base scheme, and let π : S → B be a C-morphism of finite-type C-schemes that is
C-smooth in the sense that both S → C and B → C are smooth. Given a C-section σ : B → S of π
and the blow-up b : S̃ = Bl_{σ(B)}(S) → S along σ(B), consider the composite morphism
π̃ := π ∘ b : S̃ → B:

1. **Failure of smoothness of π̃ : S̃ → B**: Even when C = Spec(R) (for any nontrivial commutative
   ring R), B = 𝔸¹_R, S = 𝔸³_R (so both B → C and S → C are smooth), and σ(t) = (t, 0, 0) is a
   codimension-2 C-section of π(x, y, z) = x(1 - y) + z², the blow-up chart U₁ = S[z/y] ⊂ S_y of
   Bl_{V(y,z)}(𝔸³_R) is smooth over C = Spec(R), yet the composite π̃|_{U₁} : U₁ → B is NOT smooth
   (its fiber over t = 0 is singular at (x, y, z/y) = (0, 1, 0), obstructing infinitesimal lifting).

2. **C-smoothness of π̃ (and smoothness over B for smooth π)**: Generalizing Vakil Theorem 22.3.10
   to an arbitrary base C = Spec(R) and smooth B = Spec(A) over C, for any codimension r and any
   standard affine blow-up chart Uᵢ = P[I / Xᵢ] ⊂ P_{Xᵢ} of 𝔸ʳ_B = Spec(P) (where P = A[X₀, ..., X_{r-1}])
   along the zero section I = (X₀, ..., X_{r-1}):
   - Uᵢ is A-isomorphic to A[X₀, ..., X_{r-1}] (so Uᵢ ≅ 𝔸ʳ_B),
   - Uᵢ is smooth over both B = Spec(A) and C = Spec(R), and
   - for any smooth (in particular, étale) local neighborhood D over P of the section, the
     base-changed blow-up chart Uᵢ ⊗_P D is smooth over both B = Spec(A) and C = Spec(R).
-/

namespace OMA.S_mo_218835

theorem main :
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      let B := MvPolynomial (Fin 1) R
      let S := MvPolynomial (Fin 3) R
      let π : B →ₐ[R] S :=
        MvPolynomial.aeval (fun _ =>
          MvPolynomial.X (0 : Fin 3) * (1 - MvPolynomial.X (1 : Fin 3)) +
            MvPolynomial.X (2 : Fin 3) ^ 2)
      let σ : S →ₐ[R] B :=
        MvPolynomial.aeval (fun k : Fin 3 =>
          if k = 0 then MvPolynomial.X (0 : Fin 1) else 0)
      let L₁ := Localization.Away (MvPolynomial.X (1 : Fin 3) : S)
      let U₁ : Subalgebra S L₁ :=
        Algebra.adjoin S
          {algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
            IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)}
      let πtilde : B →ₐ[R] U₁ := (IsScalarTower.toAlgHom R S U₁).comp π
      Algebra.Smooth R B ∧
      Algebra.Smooth R S ∧
      σ.comp π = AlgHom.id R B ∧
      Algebra.Smooth R U₁ ∧
      ¬ @Algebra.Smooth B _ U₁ _ πtilde.toRingHom.toAlgebra) ∧
    (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
      (r : ℕ) (i : Fin r),
      let P := MvPolynomial (Fin r) A
      let L := Localization.Away (MvPolynomial.X i : P)
      let U : Subalgebra P L :=
        Algebra.adjoin P
          (Set.range (fun j : Fin r =>
            algebraMap P L (MvPolynomial.X j) *
              IsLocalization.Away.invSelf (MvPolynomial.X i : P)))
      Nonempty (U ≃ₐ[A] MvPolynomial (Fin r) A) ∧
      Algebra.Smooth A U ∧
      Algebra.Smooth R U ∧
      ∀ (D : Type) [CommRing D] [Algebra P D] [Algebra.Smooth P D],
        Algebra.Smooth A (TensorProduct P U D) ∧
        Algebra.Smooth R (TensorProduct P U D)) := by
  sorry

end OMA.S_mo_218835
