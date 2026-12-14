import OMAStatements.S_mo_459066

/-!
Reduction for MathOverflow 459066. Credit: @bigdegenenergy.

At a single finite place a global uniformizer is not a square in the completion:
its valuation exponent is odd. Adjoining its square root gives a quadratic normal
extension, and irreducibility after base change makes the tensor product a field.
For the other quadratic cases we leave the simultaneous choice of a square class
as a separate hypothesis. Degrees at least three are left as a second remainder.
-/

namespace OMA.R_mo_459066_R1

open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct

/-- The quadratic case at a single finite place. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    ∃ L : IntermediateField K (AlgebraicClosure K),
      Module.finrank K L = 2 ∧ Normal K L ∧ IsField (L ⊗[K] v.adicCompletion K)

/-- For the remaining quadratic cases, choose one global nonsquare that stays
nonsquare at all the specified places. The global condition also covers the empty set. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
    S.card ≠ 1 → ∃ a : K, (∀ b : K, b ^ 2 ≠ a) ∧
      ∀ v ∈ S, ∀ b : v.adicCompletion K, b ^ 2 ≠ algebraMap K (v.adicCompletion K) a

/-- The higher-degree remainder. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ), 3 ≤ n →
    ∃ L : IntermediateField K (AlgebraicClosure K),
      Module.finrank K L = n ∧ Normal K L ∧
      ∀ v ∈ S, IsField (L ⊗[K] v.adicCompletion K)

section

private theorem tensor_isField_of_irreducible {K F : Type*} [Field K] [Field F]
    [Algebra K F] (p : K[X]) (hp : Irreducible (p.map (algebraMap K F))) :
    IsField (F ⊗[K] AdjoinRoot p) := by
  let e := Algebra.TensorProduct.rid K F F
  let q := p.map (Algebra.TensorProduct.includeRight : K →ₐ[K] F ⊗[K] K).toRingHom
  have hcomp : e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : K →ₐ[K] F ⊗[K] K).toRingHom =
      algebraMap K F := by
    ext x
    change e (1 ⊗ₜ[K] x) = algebraMap K F x
    simp [e, Algebra.smul_def]
  have heq : q.map e.toRingEquiv.toRingHom = p.map (algebraMap K F) := by
    simp only [q, Polynomial.map_map, hcomp]
  let iso := (AdjoinRoot.tensorAlgEquiv p q rfl).trans
    (AdjoinRoot.mapAlgEquiv e q (p.map (algebraMap K F)) (by
      change Associated (q.map e.toRingEquiv.toRingHom) (p.map (algebraMap K F))
      rw [heq]))
  let : Fact (Irreducible (p.map (algebraMap K F))) := ⟨hp⟩
  exact iso.toRingEquiv.toMulEquiv.isField (Field.toIsField (AdjoinRoot (p.map (algebraMap K F))))

private theorem quadratic_of_nonsquares (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (ha : ∀ b : K, b ^ 2 ≠ a)
    (hlocal : ∀ v ∈ S, ∀ b : v.adicCompletion K, b ^ 2 ≠ algebraMap K (v.adicCompletion K) a) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      Module.finrank K L = 2 ∧ Normal K L ∧ ∀ v ∈ S, IsField (L ⊗[K] v.adicCompletion K) := by
  let p : K[X] := X ^ 2 - C a
  let : Fact (Irreducible p) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two ha⟩
  let : Module.Finite K (AdjoinRoot p) :=
    (monic_X_pow_sub_C a (by decide : 2 ≠ 0)).finite_adjoinRoot
  let f : AdjoinRoot p →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let L := f.fieldRange
  let e : AdjoinRoot p ≃ₐ[K] L := f.equivFieldRange
  have hdim : Module.finrank K L = 2 := by
    rw [← e.toLinearEquiv.finrank_eq]
    exact finrank_quotient_span_eq_natDegree.trans natDegree_X_pow_sub_C
  let : Algebra.IsQuadraticExtension K L := ⟨hdim⟩
  refine ⟨L, hdim, inferInstance, ?_⟩
  intro v hv
  let F := v.adicCompletion K
  have hirr : Irreducible (p.map (algebraMap K F)) := by
    simpa [p] using X_pow_sub_C_irreducible_of_prime Nat.prime_two (hlocal v hv)
  let iso := (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : F ≃ₐ[K] F)).trans
    (Algebra.TensorProduct.comm K (AdjoinRoot p) F)
  exact iso.toRingEquiv.toMulEquiv.isField (tensor_isField_of_irreducible p hirr)

end

/-- A global uniformizer supplies the requisite nonsquare for the single place. -/
theorem singleton_quadratic : H1 := by
  classical
  intro K _ _ v
  obtain ⟨a, ha⟩ := v.valuation_exists_uniformizer K
  have hv : ∀ b : v.adicCompletion K, b ^ 2 ≠ algebraMap K (v.adicCompletion K) a := by
    intro b hb
    let w : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)) := Valued.v
    have hval : w (algebraMap K (v.adicCompletion K) a) = WithZero.exp (-1 : ℤ) := by
      change Valued.v (a : v.adicCompletion K) = _
      rw [IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe, ha]
    have hpow := congrArg w hb
    rw [map_pow, hval] at hpow
    have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hpow
    rw [WithZero.log_pow, WithZero.log_exp, two_nsmul] at hlog
    omega
  have hg : ∀ b : K, b ^ 2 ≠ a := by
    intro b hb
    exact hv (algebraMap K (v.adicCompletion K) b) (by rw [← map_pow, hb])
  obtain ⟨L, hdim, hn, hs⟩ := quadratic_of_nonsquares K {v} a hg
    (by intro u hu; rw [Finset.mem_singleton.mp hu]; exact hv)
  exact ⟨L, hdim, hn, hs v (Finset.mem_singleton_self v)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_459066.main := by
  classical
  intro h1 h2 h3 K _ _ S n hn
  by_cases htwo : n = 2
  · subst n
    by_cases hcard : S.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨L, hdim, hn, hv⟩ := h1 K v
      refine ⟨L, hdim, hn, ?_⟩
      intro u hu
      rwa [Finset.mem_singleton.mp hu]
    · obtain ⟨a, ha, hlocal⟩ := h2 K S hcard
      exact quadratic_of_nonsquares K S a ha hlocal
  · exact h3 K S n (by omega)

end OMA.R_mo_459066_R1
