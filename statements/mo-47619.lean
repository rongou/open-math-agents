import Mathlib

namespace OMA.S_mo_47619

open scoped Pointwise TensorProduct

universe u v w z

/-- Finite prime chains have bounded length between fixed endpoints, and saturated
chains with those endpoints have equal length. -/
def Catenary (A : Type u) [CommRing A] : Prop :=
  ∀ p q : PrimeSpectrum A, p ≤ q →
    (∃ N : ℕ, ∀ c : LTSeries (PrimeSpectrum A),
      c.head = p → c.last = q → c.length ≤ N) ∧
    (∀ c d : RelSeries {(a, b) : PrimeSpectrum A × PrimeSpectrum A | CovBy a b},
      c.head = p → c.last = q → d.head = p → d.last = q → c.length = d.length)

noncomputable abbrev LocalCompletion (A : Type u) [CommRing A] [IsLocalRing A] :=
  AdicCompletion (IsLocalRing.maximalIdeal A) A

/-- Excellence in the sense of Stacks Project, tag 07QS. The formal fibers of
each prime localization are geometrically regular, and every finite type
algebra is catenary and has open regular locus. -/
def Excellent (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    (∀ p : PrimeSpectrum R, ∀ q : PrimeSpectrum (Localization.AtPrime p.asIdeal),
      ∀ (k : Type u) [Field k] [Algebra q.asIdeal.ResidueField k]
        [Module.Finite q.asIdeal.ResidueField k],
        IsRegularRing (k ⊗[q.asIdeal.ResidueField]
          q.asIdeal.Fiber (LocalCompletion (Localization.AtPrime p.asIdeal)))) ∧
    (∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A],
      Catenary A ∧ IsOpen {q : PrimeSpectrum A |
        IsRegularLocalRing (Localization.AtPrime q.asIdeal)})

section CompletionMap

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  [IsLocalRing A] [IsLocalRing B]

/-- The map on completions induced by a local ring homomorphism, defined on the
quotients by the powers of the maximal ideals. -/
noncomputable def completionMap (f : A →+* B) [IsLocalHom f] :
    LocalCompletion A →+* LocalCompletion B := by
  let I := IsLocalRing.maximalIdeal A
  let J := IsLocalRing.maximalIdeal B
  let qmap (n : ℕ) : A ⧸ I ^ n →+* B ⧸ J ^ n :=
    Ideal.quotientMap (J ^ n) f (Ideal.map_le_iff_le_comap.mp (by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' (IsLocalRing.map_maximalIdeal_le f) n))
  refine AdicCompletion.liftRingHom J
    (fun n ↦ (qmap n).comp (AdicCompletion.evalₐ I n).toRingHom) ?_
  intro m n hmn
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  let b := AdicCompletion.of I A a
  have hn : x.val n = b.val n := by
    apply (Ideal.quotientEquivAlgOfEq A (Ideal.mul_top (I ^ n))).injective
    change AdicCompletion.evalₐ I n x = AdicCompletion.evalₐ I n b
    simpa [b] using ha.symm
  have hm : x.val m = b.val m := by
    rw [← x.property hmn, ← b.property hmn, hn]
  have hma : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) a := by
    have he : AdicCompletion.evalₐ I m x = AdicCompletion.evalₐ I m b :=
      congrArg (Ideal.quotientEquivAlgOfEq A (Ideal.mul_top (I ^ m))) hm
    simpa [b] using he
  change Ideal.Quotient.factorPow J hmn (qmap n (AdicCompletion.evalₐ I n x)) =
    qmap m (AdicCompletion.evalₐ I m x)
  rw [← ha, hma]
  simp [qmap, Ideal.Quotient.factorPow]

end CompletionMap

section DecompositionGroup

variable (R : Type u) (S : Type v) (F : Type w) (L : Type z)
  [CommRing R] [CommRing S] [Field F] [Field L] [Algebra R S]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
  [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
  [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]

/-- The stabilizer of P under restriction of the fraction-field Galois action. -/
noncomputable def decompositionGroup (P : Ideal S) : Subgroup (L ≃ₐ[F] L) :=
  (MulAction.stabilizer (S ≃ₐ[R] S) P).comap (galRestrict R F L S).toMonoidHom

noncomputable def completedAction (P : Ideal S) [P.IsPrime]
    (σ : decompositionGroup R S F L P) :
    LocalCompletion (Localization.AtPrime P) →+*
      LocalCompletion (Localization.AtPrime P) := by
  let e := galRestrict R F L S σ.val
  have he : P = P.comap e.toRingEquiv.toRingHom := by
    have h : e⁻¹ • P = P := by
      exact (MulAction.stabilizer (S ≃ₐ[R] S) P).inv_mem σ.property
    rw [Ideal.pointwise_smul_eq_comap] at h
    exact h.symm
  letI := Localization.isLocalHom_localRingHom P P e.toRingEquiv.toRingHom he
  exact completionMap (Localization.localRingHom P P e.toRingEquiv.toRingHom he)

end DecompositionGroup

noncomputable def completedInclusion {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S)) :
    LocalCompletion (Localization.AtPrime p) →+*
      LocalCompletion (Localization.AtPrime P) :=
  letI := Localization.isLocalHom_localRingHom p P (algebraMap R S) hp
  completionMap (Localization.localRingHom p P (algebraMap R S) hp)

/--
MathOverflow 47619, asked by oli.
https://mathoverflow.net/questions/47619

The first bullet asks whether extending the automorphisms in the decomposition
group at P to the fraction field of the completed local ring gives an isomorphism
onto the automorphism group over the fraction field of the completed base ring.

The opening assumptions interpret normality of each domain as integral closure
in its fraction field, and finiteness of S over R as module finiteness. The two
scalar towers express that the map of fraction fields is induced by R → S.
The sentence saying that p is the prime below P gives the contraction along R → S.
The parenthetical allowing primes of any height imposes no height restriction.
The sentence specifying adic completions of the local rings gives completion
at their respective maximal ideals. The question states that both completions
are domains. Their domain instances make the indicated fraction fields available.
The assertion that the map is natural is expressed by requiring the group
isomorphism to agree on the completed local ring with the action induced by
the stabilizer of P. The map on fraction fields comes from the canonical map
on completions. The injectivity assertion supplies that field embedding.

Not stated here: the second bullet about height-one realization and the
parenthetical about Galoisness are separate from the map comparison.

Controls at height two.
* For the constant extension 𝔽₄[x,y] over 𝔽₂[x,y] at (x,y), enumeration
  modulo (x,y)² found the identity and coefficient Frobenius as the two
  base-algebra automorphisms. The fixed ring had the eight base elements.
* For 𝔽₅[t,y] over 𝔽₅[x,y] with x = t², the involution exchanges the two
  primes over (x−1,y). At (t−1,y), substitution x−1 ↦ 2(t−1)+(t−1)²
  maps onto all 15625 elements in the quotient by the cube of the maximal ideal.
-/
theorem main :
    ∀ (R : Type u) (S : Type v) (F : Type w) (L : Type z)
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    (hR : Excellent R) (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))],
    let A := LocalCompletion (Localization.AtPrime p)
    let B := LocalCompletion (Localization.AtPrime P)
    let f := completedInclusion p P hp
    ∃ hf : Function.Injective f,
      letI : Algebra (FractionRing A) (FractionRing B) :=
        (IsFractionRing.map (K := FractionRing A) (L := FractionRing B) hf).toAlgebra
      ∃ e : decompositionGroup R S F L P ≃* (FractionRing B ≃ₐ[FractionRing A] FractionRing B),
        ∀ σ x, e σ (algebraMap B (FractionRing B) x) =
          algebraMap B (FractionRing B) (completedAction R S F L P σ x) := by
  sorry

end OMA.S_mo_47619
