import OMAReductions.R_mo_361229_R1_H3_R1

namespace OMA.R_mo_361229_R1_H3_R1_H1_R1

open NumberField Polynomial Filter Topology

/-- An integral arithmetic domain of positive relative dimension and constant closed
height has a birational monic model over a localized number ring. Its finite-field
specializations satisfy the square-root point estimate away from finitely many primes. -/
def H1 : Prop :=
  let commonChart (X Y : Type) [CommRing X] [CommRing Y] : Prop :=
    ∃ (x : X) (y : Y), x ≠ 0 ∧ y ≠ 0 ∧ Nonempty (Localization.Away x ≃+* Localization.Away y)
  ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (k : ℕ), ringKrullDim A = ((k+1)+1 : ℕ) →
    (∀ m : MaximalSpectrum A, ringKrullDim (Localization.AtPrime m.asIdeal) = ((k+1)+1 : ℕ)) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (s : ℤ), s ≠ 0 ∧
      ∃ Q : Polynomial (MvPolynomial (Fin (k+1)) (Localization.Away (s : RingOfIntegers K))),
      let O := Localization.Away (s : RingOfIntegers K)
      let B := AdjoinRoot Q
      Q.Monic ∧ IsDomain B ∧ @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) ∧
      ringKrullDim B = ((k+1)+1 : ℕ) ∧
      commonChart A B ∧
      ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (F : Type) [Field F] [Fintype F] [Algebra O F], (z : F) ≠ 0 →
        let Q' := Q.map (MvPolynomial.map (algebraMap O F))
        |(Nat.card ((Polynomial (MvPolynomial (Fin (k+1)) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
          (Nat.card F : ℝ)^(k+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))

/-- A monic arithmetic model with square-root error on good finite-field
specializations has unit leading closed-point mass on every nonempty integer open. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (s : ℤ), s ≠ 0 →
    ∀ (k : ℕ) (Q : Polynomial (MvPolynomial (Fin (k+1)) (Localization.Away (s : RingOfIntegers K)))),
    Q.Monic → ∀ z : ℤ, z ≠ 0 → ∀ C : ℝ, 0 ≤ C →
    (∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away (s : RingOfIntegers K)) F], (z : F) ≠ 0 →
        let Q' := Q.map (MvPolynomial.map (algebraMap (Localization.Away (s : RingOfIntegers K)) F))
        |(Nat.card ((Polynomial (MvPolynomial (Fin (k+1)) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
          (Nat.card F : ℝ)^(k+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) →
    ∀ w : ℤ, w ≠ 0 →
      let T := Localization.Away (w : AdjoinRoot Q)
      Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum T,
        (Nat.card (T ⧸ m.asIdeal) : ℝ) ^ (-(((((k+1)+1 : ℕ)) : ℝ) + t))) / Real.log (1/t))
        (𝓝[>] (0 : ℝ)) (𝓝 1)

/-- Birational arithmetic domains of the same dimension share their leading
closed-point mass after removing finitely many rational primes, when every
integer open of the model already has leading coefficient one. -/
def H3 : Prop := ∀ (B A : Type) [CommRing B] [CommRing A] [IsDomain B] [IsDomain A]
    [Algebra.FiniteType ℤ B] [Algebra.FiniteType ℤ A] (D : ℕ),
    ringKrullDim B = D → ringKrullDim A = D →
    ∀ (b : B) (a : A), b ≠ 0 → a ≠ 0 → (Localization.Away b ≃+* Localization.Away a) →
    (∀ w : ℤ, w ≠ 0 →
      let T := Localization.Away (w : B)
      Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum T,
        (Nat.card (T ⧸ m.asIdeal) : ℝ) ^ (-((D : ℝ) + t))) / Real.log (1/t))
        (𝓝[>] (0 : ℝ)) (𝓝 1)) →
    ∃ w : ℤ, w ≠ 0 ∧
      let T := Localization.Away (w : A)
      Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum T,
        (Nat.card (T ⧸ m.asIdeal) : ℝ) ^ (-((D : ℝ) + t))) / Real.log (1/t))
        (𝓝[>] (0 : ℝ)) (𝓝 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_361229_R1_H3_R1.H1 := by
  intro geometry model transfer A _ _ _ _ k hd hu
  obtain ⟨K, hK, hNF, s, hs, Q, hQ, hB, hft, hdB, ⟨a,b,ha,hb,⟨e⟩⟩, z,hz,C,hC,hgood⟩ :=
    geometry A k hd hu
  letI : Field K := hK
  letI : NumberField K := hNF
  letI : IsDomain (AdjoinRoot Q) := hB
  letI : @Algebra.FiniteType ℤ (AdjoinRoot Q) _ _ (Ring.toIntAlgebra _) := hft
  exact transfer (AdjoinRoot Q) A ((k+1)+1) hdB hd b a hb ha e.symm (model K s hs k Q hQ z hz C hC hgood)

end OMA.R_mo_361229_R1_H3_R1_H1_R1
