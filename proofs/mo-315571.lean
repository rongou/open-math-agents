import OMAStatements.S_mo_315571

/- Crux: For every field k, every prime p with CharP k p, every nontrivial
commutative k-algebra A, every d : ℕ, and every t : Fin d → A for which
(MvPolynomial.aeval (R := k) t).toRingHom is étale, there is a basis b of A
over FrobeniusTwist k A, with scalars acting through relativeFrobenius k A p,
indexed by Fin d → Fin p, satisfying
∀ e : Fin d → Fin p, b e = ∏ i, t i ^ (e i : ℕ).
The étale Frobenius square gives this basis by extension of scalars from
the polynomial ring. The polynomial basis is obtained by division of
each exponent by p with remainder. -/

open scoped TensorProduct BigOperators
open Algebra AlgebraicGeometry CategoryTheory OMA.S_mo_315571
open MvPolynomial

universe u v

private noncomputable def polynomialFrobenius (k : Type u) [Field k] (d p : ℕ) :
    MvPolynomial (Fin d) (AdjoinPthRoots k) →+* MvPolynomial (Fin d) k :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (AdjoinPthRoots.root k).symm.toRingHom)
    (fun i => MvPolynomial.X i ^ p)

private noncomputable def joinExponents (d p : ℕ) [NeZero p] :
    ((Fin d →₀ ℕ) × (Fin d → Fin p)) ≃ (Fin d →₀ ℕ) :=
  calc
    _ ≃ (Fin d → ℕ) × (Fin d → Fin p) := Finsupp.equivFunOnFinite.prodCongr (Equiv.refl _)
    _ ≃ (Fin d → ℕ × Fin p) := (Equiv.arrowProdEquivProdArrow _ _ _).symm
    _ ≃ (Fin d → ℕ) := Equiv.piCongrRight fun _ => (Nat.divModEquiv p).symm
    _ ≃ _ := Finsupp.equivFunOnFinite.symm

private theorem joinExponents_apply (d p : ℕ) [NeZero p] (q : Fin d →₀ ℕ)
    (e : Fin d → Fin p) (i : Fin d) :
    joinExponents d p (q,e) i = q i * p + (e i : ℕ) := by
  simp [joinExponents, Nat.divModEquiv_symm_apply]

private theorem monomial_fin_prod {R : Type*} [CommSemiring R] {d : ℕ}
    (q : Fin d →₀ ℕ) (c : R) :
    monomial q c = C c * ∏ i, X i ^ q i := by
  rw [monomial_eq, Finsupp.prod_fintype]
  intro i
  exact pow_zero (X i)

private theorem polynomialFrobenius_monomial {k : Type u} [Field k] {d p : ℕ}
    (q : Fin d →₀ ℕ) (c : AdjoinPthRoots k) :
    polynomialFrobenius k d p (monomial q c) =
      monomial (Finsupp.equivFunOnFinite.symm fun i => q i * p)
        ((AdjoinPthRoots.root k).symm c) := by
  rw [monomial_fin_prod, map_mul, map_prod, monomial_fin_prod]
  simp [polynomialFrobenius, ← pow_mul, Nat.mul_comm]

private theorem polynomialFrobenius_coeff {k : Type u} [Field k] {d p : ℕ} [NeZero p]
    (q : Fin d →₀ ℕ) (e e' : Fin d → Fin p)
    (f : MvPolynomial (Fin d) (AdjoinPthRoots k)) :
    coeff (joinExponents d p (q,e))
      (polynomialFrobenius k d p f * monomial (Finsupp.equivFunOnFinite.symm fun i => (e' i : ℕ)) 1) =
      if e' = e then (AdjoinPthRoots.root k).symm (coeff q f) else 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [polynomialFrobenius_monomial, monomial_mul, mul_one]
    have h : (Finsupp.equivFunOnFinite.symm fun i => m i * p) +
        (Finsupp.equivFunOnFinite.symm fun i => (e' i : ℕ)) = joinExponents d p (m,e') := by
      ext i
      simp [joinExponents_apply]
    simp only [h, coeff_monomial, (joinExponents d p).injective.eq_iff, Prod.mk.injEq]
    by_cases he : e' = e <;> by_cases hm : m = q <;> simp [he, hm]
  | add f g hf hg =>
    rw [map_add, add_mul, coeff_add, hf, hg, coeff_add, map_add]
    split <;> simp

private theorem polynomialFrobenius_basis (k : Type u) [Field k] (d p : ℕ) [NeZero p] :
    letI : Algebra (MvPolynomial (Fin d) (AdjoinPthRoots k)) (MvPolynomial (Fin d) k) :=
      (polynomialFrobenius k d p).toAlgebra
    ∃ b : Module.Basis (Fin d → Fin p) (MvPolynomial (Fin d) (AdjoinPthRoots k))
      (MvPolynomial (Fin d) k), ∀ e, b e = ∏ i, MvPolynomial.X i ^ (e i : ℕ) := by
  classical
  let Q := MvPolynomial (Fin d) (AdjoinPthRoots k)
  let P := MvPolynomial (Fin d) k
  let E := Fin d → Fin p
  letI : Algebra Q P := (polynomialFrobenius k d p).toAlgebra
  let v : E → P := fun e => monomial (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) 1
  let L := Finsupp.linearCombination Q v
  have hL (c : E →₀ Q) (q : Fin d →₀ ℕ) (e : E) :
      coeff (joinExponents d p (q,e)) (L c) =
        (AdjoinPthRoots.root k).symm (coeff q (c e)) := by
    rw [show L c = ∑ j, c j • v j by simp [L, Finsupp.linearCombination_apply, Finsupp.sum_fintype]]
    rw [coeff_sum, Finset.sum_eq_single e]
    · change _ = _
      rw [Algebra.smul_def]
      change coeff _ (polynomialFrobenius k d p (c e) * v e) = _
      simpa [v] using polynomialFrobenius_coeff (k := k) q e e (c e)
    · intro j hj hje
      rw [Algebra.smul_def]
      change coeff _ (polynomialFrobenius k d p (c j) * v j) = _
      simpa only [if_neg hje] using polynomialFrobenius_coeff (k := k) q e j (c j)
    · simp
  have hbij : Function.Bijective L := by
    constructor
    · intro c c' h
      ext e q
      exact (AdjoinPthRoots.root k).symm.injective
        ((hL c q e).symm.trans ((congrArg (coeff (joinExponents d p (q,e))) h).trans (hL c' q e)))
    · intro f
      let c : E →₀ Q := Finsupp.equivFunOnFinite.symm fun e =>
        AddMonoidAlgebra.ofCoeff <| Finsupp.mapRange (AdjoinPthRoots.root k) (map_zero _)
          (Finsupp.comapDomain (fun q => joinExponents d p (q,e)) (AddMonoidAlgebra.coeff f)
            (fun _ _ _ _ h => (Prod.mk.inj ((joinExponents d p).injective h)).1))
      refine ⟨c, ?_⟩
      ext m
      obtain ⟨⟨q,e⟩,rfl⟩ := (joinExponents d p).surjective m
      rw [hL]
      change (AdjoinPthRoots.root k).symm (AddMonoidAlgebra.coeff (c e) q) =
        AddMonoidAlgebra.coeff f (joinExponents d p (q,e))
      simp [c]
      rfl
  refine ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective L hbij).symm, fun e => ?_⟩
  change L (Finsupp.single e 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  simp [v, monomial_fin_prod]

private theorem relativeFrobenius_tmul (k : Type u) [Field k] (A : Type v) [CommRing A]
    [Algebra k A] [Nontrivial A] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x : AdjoinPthRoots k) (a : A) :
    relativeFrobenius k A p (x ⊗ₜ[k] a) =
      algebraMap k A ((AdjoinPthRoots.root k).symm x) * a ^ p := by
  simp [relativeFrobenius, Algebra.TensorProduct.lift_tmul]
  rfl

private theorem twistedCoordinates_etale
    (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (d : ℕ)
    (t : Fin d → A) (ht : (MvPolynomial.aeval (R := k) t).toRingHom.Etale) :
    (MvPolynomial.aeval (R := AdjoinPthRoots k)
      (fun i => (1 : AdjoinPthRoots k) ⊗ₜ[k] t i)).toRingHom.Etale := by
  let K := AdjoinPthRoots k
  let P := MvPolynomial (Fin d) k
  let Q := MvPolynomial (Fin d) K
  let B := FrobeniusTwist k A
  let f : P →ₐ[k] A := MvPolynomial.aeval t
  let g : Q →ₐ[K] B := MvPolynomial.aeval (fun i => (1 : K) ⊗ₜ[k] t i)
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI : Algebra P Q := MvPolynomial.algebraMvPolynomial
  letI : Algebra P B := (Algebra.TensorProduct.includeRight.toRingHom.comp f.toRingHom).toAlgebra
  letI : Algebra A B := Algebra.TensorProduct.rightAlgebra
  haveI : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  haveI : IsScalarTower K Q B := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  haveI : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower P Q B := IsScalarTower.of_algebraMap_eq fun x => by
    change (1 : K) ⊗ₜ[k] f x = g (MvPolynomial.map (algebraMap k K) x)
    have hh : g.toRingHom.comp (MvPolynomial.map (algebraMap k K)) =
        Algebra.TensorProduct.includeRight.toRingHom.comp f.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change g (MvPolynomial.map (algebraMap k K) (MvPolynomial.C r)) =
          (1 : K) ⊗ₜ[k] f (MvPolynomial.C r)
        rw [MvPolynomial.map_C, show g (MvPolynomial.C (algebraMap k K r)) =
          algebraMap K B (algebraMap k K r) from MvPolynomial.aeval_C _ _,
          show f (MvPolynomial.C r) = algebraMap k A r from MvPolynomial.aeval_C _ _]
        exact Algebra.TensorProduct.algebraMap_apply' r
      · intro i
        change g (MvPolynomial.map (algebraMap k K) (MvPolynomial.X i)) =
          (1 : K) ⊗ₜ[k] f (MvPolynomial.X i)
        rw [MvPolynomial.map_X]
        exact (MvPolynomial.aeval_X _ _).trans
          (congrArg ((1 : K) ⊗ₜ[k] ·) (MvPolynomial.aeval_X _ _).symm)
    exact (DFunLike.congr_fun hh x).symm
  haveI : IsScalarTower k Q B := IsScalarTower.to₁₃₄ k K Q B
  haveI : Algebra.IsPushout P A Q B :=
    (Algebra.IsPushout.comp_iff k P K (T := A) (S' := Q) (T' := B)).mp inferInstance
  exact RingHom.Etale.isStableUnderBaseChange P A Q B ht

private theorem idempotentIdealEqBot {R : Type*} [CommRing R] (I : Ideal R)
    (hfg : I.FG) (hid : IsIdempotentElem I) (hnil : I ≤ nilradical R) : I = ⊥ := by
  obtain ⟨e, he, hI⟩ := (Ideal.isIdempotentElem_iff_of_fg I hfg).mp hid
  have he0 : e = 0 := he.eq_zero_of_isNilpotent
    (mem_nilradical.mp (hnil (hI.symm ▸ Ideal.subset_span (Set.mem_singleton e))))
  simp [hI, he0]

private theorem etaleFrobeniusFactors {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Nontrivial S] (p : ℕ) [Fact p.Prime] [CharP S p]
    (back : S →+* R) (hS : ∀ x, algebraMap R S (back x) = x ^ p)
    (hR : ∀ x, back (algebraMap R S x) = x ^ p) :
    Function.Bijective (algebraMap R S) := by
  have : Algebra.IsIntegral R S := ⟨fun x =>
    IsIntegral.of_pow (Fact.out : p.Prime).pos (hS x ▸ isIntegral_algebraMap)⟩
  letI : Module.Finite R S := Algebra.IsIntegral.finite
  let T := S ⊗[R] S
  let g : T →ₐ[R] S := Algebra.TensorProduct.lmul' R
  have hg : RingHom.ker g.toRingHom = ⊥ := by
    change KaehlerDifferential.ideal R S = ⊥
    apply idempotentIdealEqBot _ (KaehlerDifferential.ideal_fg R S)
      ((Ideal.cotangent_subsingleton_iff _).mp (inferInstanceAs (Subsingleton Ω[S⁄R])))
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    apply mem_nilradical.mpr
    haveI : Nontrivial T := g.toRingHom.domain_nontrivial
    haveI : CharP T p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr <| by
      change (p : S ⊗[R] S) = 0
      rw [← map_natCast (algebraMap S (S ⊗[R] S)), CharP.cast_eq_zero, map_zero]
    refine ⟨p, ?_⟩
    rw [sub_pow_expChar, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    rw [← hS x]
    have hm := TensorProduct.smul_tmul (R := R) (back x) (1 : S) (1 : S)
    simpa [Algebra.smul_def] using sub_eq_zero.mpr hm.symm
  have hsurj : Function.Surjective (algebraMap R S) := by
    apply ((Module.Flat.tfae_algebraMap_surjective R S).out 1 0).mp
    constructor
    · exact (RingHom.injective_iff_ker_eq_bot g.toRingHom).mpr hg
    · intro x
      exact ⟨x ⊗ₜ[R] 1, by simp [g]⟩
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, hsurj⟩
  apply idempotentIdealEqBot _
  · exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R S) hsurj
  · exact (Algebra.FormallyEtale.iff_of_surjective hsurj).mp inferInstance
  · intro x hx
    apply mem_nilradical.mpr
    exact ⟨p, by rw [← hR x, RingHom.mem_ker.mp hx, map_zero]⟩

private theorem frobeniusSquare
    (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] [Nontrivial A]
    (d p : ℕ) [Fact p.Prime] [CharP k p] (t : Fin d → A)
    (ht : (MvPolynomial.aeval (R := k) t).toRingHom.Etale) :
    let K := AdjoinPthRoots k
    let P := MvPolynomial (Fin d) k
    let Q := MvPolynomial (Fin d) K
    let B := FrobeniusTwist k A
    letI : Algebra Q B := (MvPolynomial.aeval (R := K)
      (fun i => (1 : K) ⊗ₜ[k] t i)).toRingHom.toAlgebra
    letI : Algebra Q P := (polynomialFrobenius k d p).toAlgebra
    letI : Algebra B A := (relativeFrobenius k A p).toAlgebra
    ∃ e : (B ⊗[Q] P) ≃ₐ[B] A, ∀ x : P, e ((1 : B) ⊗ₜ[Q] x) = MvPolynomial.aeval t x := by
  let K := AdjoinPthRoots k
  let P := MvPolynomial (Fin d) k
  let Q := MvPolynomial (Fin d) K
  let B := FrobeniusTwist k A
  let g : Q →ₐ[K] B := MvPolynomial.aeval (fun i => (1 : K) ⊗ₜ[k] t i)
  let f : P →ₐ[k] A := MvPolynomial.aeval t
  let φ : Q →+* P := polynomialFrobenius k d p
  let F : B →+* A := relativeFrobenius k A p
  letI : Algebra Q B := g.toRingHom.toAlgebra
  letI : Algebra Q P := φ.toAlgebra
  letI : Algebra B A := F.toAlgebra
  letI : Algebra P A := f.toRingHom.toAlgebra
  letI : Algebra Q A := (f.toRingHom.comp φ).toAlgebra
  let T := B ⊗[Q] P
  letI : Algebra P T := Algebra.TensorProduct.rightAlgebra
  let l : B →+* T := Algebra.TensorProduct.includeLeftRingHom
  let r : P →+* T := Algebra.TensorProduct.includeRight.toRingHom
  let j : A →+* B := Algebra.TensorProduct.includeRight.toRingHom
  have gC (z : K) : g (MvPolynomial.C z) = z ⊗ₜ[k] (1 : A) :=
    MvPolynomial.aeval_C _ _
  have fC (c : k) : f (MvPolynomial.C c) = algebraMap k A c :=
    MvPolynomial.aeval_C _ _
  have gX (i : Fin d) : g (MvPolynomial.X i) = (1 : K) ⊗ₜ[k] t i :=
    MvPolynomial.aeval_X _ _
  have fX (i : Fin d) : f (MvPolynomial.X i) = t i := MvPolynomial.aeval_X _ _
  have φC (z : K) : φ (MvPolynomial.C z) = MvPolynomial.C ((AdjoinPthRoots.root k).symm z) :=
    MvPolynomial.eval₂Hom_C _ _ _
  have φX (i : Fin d) : φ (MvPolynomial.X i) = MvPolynomial.X i ^ p :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hcomm : F.comp g.toRingHom = f.toRingHom.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change F (g (MvPolynomial.C z)) = f (φ (MvPolynomial.C z))
      rw [gC, φC, fC]
      change relativeFrobenius k A p (z ⊗ₜ[k] (1 : A)) = _
      rw [relativeFrobenius_tmul, one_pow, mul_one]
    · intro i
      change F (g (MvPolynomial.X i)) = f (φ (MvPolynomial.X i))
      rw [gX, φX, map_pow, fX]
      change relativeFrobenius k A p ((1 : K) ⊗ₜ[k] t i) = _
      rw [relativeFrobenius_tmul, map_one, map_one, one_mul]
  haveI : IsScalarTower Q B A := IsScalarTower.of_algebraMap_eq' hcomm.symm
  haveI : IsScalarTower Q P A := IsScalarTower.of_algebraMap_eq' rfl
  let h : T →ₐ[B] A :=
    Algebra.TensorProduct.lift (Algebra.ofId B A)
      (IsScalarTower.toAlgHom Q P A) (fun _ _ => .all _ _)
  have hB (b : B) : h (l b) = F b := by
    change h (b ⊗ₜ[Q] (1 : P)) = algebraMap B A b
    dsimp only [h]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hP (x : P) : h (r x) = f x := by
    change h ((1 : B) ⊗ₜ[Q] x) = algebraMap P A x
    dsimp only [h]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  letI : Algebra T A := h.toRingHom.toAlgebra
  haveI : IsScalarTower P T A := IsScalarTower.of_algebraMap_eq fun x => (hP x).symm
  haveI : Algebra.Etale Q B := twistedCoordinates_etale k A d t ht
  haveI : Algebra.Etale P A := ht
  haveI : Algebra.Etale P T := RingHom.etale_algebraMap.mp
    (RingHom.Etale.isStableUnderBaseChange Q B P T (RingHom.etale_algebraMap.mpr inferInstance))
  haveI : Algebra.Etale T A := Algebra.Etale.of_restrictScalars P T A
  haveI : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap k A) p (Fact.out : p.Prime).ne_zero
  have hbal (x : Q) : l (g x) = r (φ x) :=
    (IsScalarTower.algebraMap_apply Q B T x).symm.trans (IsScalarTower.algebraMap_apply Q P T x)
  let back := l.comp j
  have backf : back.comp f.toRingHom = r.comp (frobenius P p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change l (j (f (MvPolynomial.C c))) = r ((MvPolynomial.C c : P) ^ p)
      have hb : j (f (MvPolynomial.C c)) =
          g (MvPolynomial.C (algebraMap k K c)) := by
        rw [fC, gC]
        exact (Algebra.TensorProduct.algebraMap_apply' c).symm
      rw [hb, hbal, φC, ← AdjoinPthRoots.root_pow p, map_pow, RingEquiv.symm_apply_apply, map_pow,
        map_pow]
    · intro i
      change l (j (f (MvPolynomial.X i))) = r ((MvPolynomial.X i : P) ^ p)
      have hj : j (f (MvPolynomial.X i)) = g (MvPolynomial.X i) := by
        rw [fX, gX]
        rfl
      rw [hj, hbal, φX, map_pow]
  have hS (a : A) : h (back a) = a ^ p := by
    change h (l (j a)) = a ^ p
    rw [hB]
    change relativeFrobenius k A p ((1 : K) ⊗ₜ[k] a) = a ^ p
    simp [relativeFrobenius_tmul]
  haveI : Nontrivial T := h.toRingHom.domain_nontrivial
  haveI : CharP T p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr <| by
    change (p : T) = 0
    rw [← map_natCast ((r.comp MvPolynomial.C) : k →+* T), CharP.cast_eq_zero, map_zero]
  have hR : back.comp h.toRingHom = frobenius T p := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply Algebra.TensorProduct.ringHom_ext
      · apply RingHom.ext
        intro z
        change back (h (l (z ⊗ₜ[k] (1 : A)))) = l (z ⊗ₜ[k] (1 : A)) ^ p
        rw [hB]
        change back (relativeFrobenius k A p (z ⊗ₜ[k] (1 : A))) = _
        rw [relativeFrobenius_tmul, one_pow, mul_one, ← map_pow,
          Algebra.TensorProduct.tmul_pow, one_pow]
        have hz := DFunLike.congr_fun backf (MvPolynomial.C ((AdjoinPthRoots.root k).symm z))
        change back (f (MvPolynomial.C _)) = r ((MvPolynomial.C _ : P) ^ p) at hz
        rw [fC] at hz
        rw [hz, ← gC, hbal, φC, map_pow, map_pow]
        simp only [map_pow]
      · apply RingHom.ext
        intro a
        change back (h (back a)) = back a ^ p
        rw [hS, map_pow]
    · apply RingHom.ext
      intro x
      change back (h (r x)) = r x ^ p
      rw [hP, ← map_pow]
      exact DFunLike.congr_fun backf x
  have hbij := etaleFrobeniusFactors p back hS (DFunLike.congr_fun hR)
  exact ⟨AlgEquiv.ofBijective h hbij, hP⟩

private theorem relativeFrobenius_basis
    (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] [Nontrivial A]
    (p d : ℕ) [Fact p.Prime] [CharP k p] (t : Fin d → A)
    (ht : (MvPolynomial.aeval (R := k) t).toRingHom.Etale) :
    letI : Algebra (FrobeniusTwist k A) A := (relativeFrobenius k A p).toAlgebra
    ∃ b : Module.Basis (Fin d → Fin p) (FrobeniusTwist k A) A,
      ∀ e, b e = ∏ i, t i ^ (e i : ℕ) := by
  let K := AdjoinPthRoots k
  let P := MvPolynomial (Fin d) k
  let Q := MvPolynomial (Fin d) K
  let B := FrobeniusTwist k A
  letI : Algebra Q B := (MvPolynomial.aeval (R := K)
    (fun i => (1 : K) ⊗ₜ[k] t i)).toRingHom.toAlgebra
  letI : Algebra Q P := (polynomialFrobenius k d p).toAlgebra
  letI : Algebra B A := (relativeFrobenius k A p).toAlgebra
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨b, hb⟩ := polynomialFrobenius_basis k d p
  obtain ⟨e, he⟩ := frobeniusSquare k A d p t ht
  refine ⟨(b.baseChange B).map e.toLinearEquiv, fun j => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change e ((1 : B) ⊗ₜ[Q] b j) = _
  rw [he, hb, map_prod]
  simp only [map_pow, MvPolynomial.aeval_X]

private theorem chartDifferentialBasis
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (d : ℕ) (t : Fin d → A) (ht : (MvPolynomial.aeval (R := R) t).toRingHom.Etale) :
    ∃ b : Module.Basis (Fin d) A Ω[A⁄R], ∀ i, b i = KaehlerDifferential.D R A (t i) := by
  let P := MvPolynomial (Fin d) R
  let f : P →ₐ[R] A := MvPolynomial.aeval t
  letI : Algebra P A := f.toRingHom.toAlgebra
  haveI : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  haveI : Algebra.Etale P A := ht
  let L := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R P A
  let b := (KaehlerDifferential.mvPolynomialBasis R (Fin d)).baseChange (R := P) A
  refine ⟨b.map L, fun i => ?_⟩
  rw [Module.Basis.map_apply]
  change L (b i) = _
  rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  apply L.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hi : algebraMap P A (MvPolynomial.X i) = t i := MvPolynomial.aeval_X _ _
  rw [← hi]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R P A _).symm

private def topIndex (d : ℕ) : Set.powersetCard (Fin d) d :=
  Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin d)).toOrderEmbedding

private theorem topIndex_unique (d : ℕ) (s : Set.powersetCard (Fin d) d) :
    s = topIndex d := by
  apply Subtype.ext
  have hs : s.val = Finset.univ := Finset.eq_univ_of_card s.val (by simpa using s.prop)
  rw [hs]
  ext i
  change i ∈ Finset.univ ↔ i ∈ topIndex d
  rw [topIndex, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  simp

private noncomputable def topCoordinate
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (b : Module.Basis (Fin d) A Ω[A⁄R]) : Forms R A d ≃ₗ[A] A :=
  letI : Unique (Set.powersetCard (Fin d) d) :=
    ⟨⟨topIndex d⟩, topIndex_unique d⟩
  (b.exteriorPower d).equivFun.trans (LinearEquiv.funUnique _ _ _)

private theorem topCoordinate_apply
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (b : Module.Basis (Fin d) A Ω[A⁄R]) (v : Fin d → Ω[A⁄R]) :
    topCoordinate b (exteriorPower.ιMulti A d v) =
      (Matrix.of fun i j => b.coord j (v i)).det := by
  change (b.exteriorPower d).repr (exteriorPower.ιMulti A d v) (topIndex d) = _
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, topIndex,
    Equiv.symm_apply_apply]
  rfl

private theorem topCoordinate_equiv
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} {t : Fin d → A} (b : Module.Basis (Fin d) A Ω[A⁄R])
    (hb : ∀ i, b i = KaehlerDifferential.D R A (t i)) (a : A) :
    (topCoordinate b).symm a = a • wedgeD R A t := by
  have hg : (b.exteriorPower d) (topIndex d) = wedgeD R A t := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, topIndex, Equiv.symm_apply_apply]
    congr 1
    funext i
    exact hb i
  apply (topCoordinate b).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, ← hg]
  change a = a • ((b.exteriorPower d).repr ((b.exteriorPower d) (topIndex d)) (topIndex d))
  rw [Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

private theorem wedgeD_update
    {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {d : ℕ}
    (a : Fin d → A) (i : Fin d) (x : A) :
    wedgeD k A (Function.update a i x) =
      exteriorPower.ιMulti A d (Function.update (fun j => KaehlerDifferential.D k A (a j))
        i (KaehlerDifferential.D k A x)) := by
  unfold wedgeD
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

private theorem wedgeD_mul_at
    {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {d : ℕ}
    (a : Fin d → A) {i j : Fin d} (hij : i ≠ j) (c x r : A)
    (h : KaehlerDifferential.D k A c = r • KaehlerDifferential.D k A (a j)) :
    wedgeD k A (Function.update a i (c * x)) = c • wedgeD k A (Function.update a i x) := by
  simp only [wedgeD_update, Derivation.leibniz, h, AlternatingMap.map_update_add,
    AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hij, smul_zero, add_zero]

private theorem wedgeD_prod_at
    {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {d : ℕ}
    (a : Fin d → A) (i : Fin d) (x : A) (s : Finset (Fin d)) (hi : i ∉ s)
    (c r : Fin d → A)
    (h : ∀ j ∈ s, KaehlerDifferential.D k A (c j) = r j • KaehlerDifferential.D k A (a j)) :
    wedgeD k A (Function.update a i ((∏ j ∈ s, c j) * x)) =
      (∏ j ∈ s, c j) • wedgeD k A (Function.update a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
      have hij : i ≠ j := fun e => hi (by simp [e])
      have his : i ∉ s := fun hs => hi (Finset.mem_insert_of_mem hs)
      rw [Finset.prod_insert hjs, mul_assoc,
        wedgeD_mul_at a hij _ _ _ (h j (Finset.mem_insert_self j s)),
        ih his (fun y hy => h y (Finset.mem_insert_of_mem hy)), mul_smul]

private theorem exact_monomial_of_lt
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Nontrivial A]
    (p d : ℕ) [Fact p.Prime] [CharP k p] (t : Fin d → A)
    (e : Fin d → Fin p) (i : Fin d) (hi : (e i : ℕ) < p - 1) :
    letI : Module (FrobeniusTwist k A) (Forms k A d) :=
      Module.compHom (Forms k A d) (relativeFrobenius k A p)
    ((∏ j, t j ^ (e j : ℕ)) • wedgeD k A t) ∈ exactTopForms k A p d := by
  classical
  letI : Module (FrobeniusTwist k A) (Forms k A d) :=
    Module.compHom (Forms k A d) (relativeFrobenius k A p)
  let D := KaehlerDifferential.D k A
  let c : Fin d → A := fun j => t j ^ (e j : ℕ)
  let n := (e i : ℕ) + 1
  have hn : (n : k) ≠ 0 := by
    intro hz
    have hdiv := (CharP.cast_eq_zero_iff k p n).mp hz
    have hle := Nat.le_of_dvd (show 0 < n by dsimp [n]; omega) hdiv
    dsimp [n] at hle
    omega
  let x := algebraMap k A ((n : k)⁻¹) * t i ^ n
  have hx : D x = c i • D (t i) := by
    change D (algebraMap k A ((n : k)⁻¹) * t i ^ n) = _
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, Derivation.leibniz_pow]
    rw [← Nat.cast_smul_eq_nsmul A, smul_smul, smul_smul, ← map_natCast (algebraMap k A),
      ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
    rfl
  have hprod := wedgeD_prod_at t i x (Finset.univ.erase i) (Finset.notMem_erase i _)
    c (fun j => (e j : A) * t j ^ ((e j : ℕ) - 1)) (fun j _ => by
      change D (t j ^ (e j : ℕ)) = _
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, smul_smul])
  conv at hprod =>
    rhs
    rw [wedgeD_update]
    change (∏ j ∈ Finset.univ.erase i, c j) •
      exteriorPower.ιMulti A d (Function.update (fun j => D (t j)) i (D x))
    rw [hx, AlternatingMap.map_update_smul, Function.update_eq_self,
      ← mul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  change _ = (∏ j, c j) • wedgeD k A t at hprod
  change (∏ j, c j) • wedgeD k A t ∈ _
  rw [← hprod]
  have hd : d ≠ 0 := fun h => by subst d; exact Fin.elim0 i
  rw [exactTopForms, if_neg hd]
  exact Submodule.subset_span ⟨_, rfl⟩

open KaehlerDifferential Matrix

private theorem log_monomial
    {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {d : ℕ} (t : Fin d → A)
    (b : Module.Basis (Fin d) A Ω[A⁄k]) (hb : ∀ i, b i = D k A (t i))
    (j : Fin d) (n : Fin d → ℕ) :
    t j * b.coord j (D k A (∏ i, t i ^ n i)) = (n j : A) * ∏ i, t i ^ n i := by
  classical
  let δ := (b.coord j).compDer (D k A)
  change t j * δ (∏ i, t i ^ n i) = _
  have hδ (i : Fin d) : δ (t i) = if i = j then 1 else 0 := by
    change b.coord j (D k A (t i)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  have hpow (i : Fin d) : t j * δ (t i ^ n i) = (if i = j then (n j : A) else 0) * t i ^ n i := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, smul_eq_mul, smul_eq_mul, hδ]
    by_cases h : i = j
    · subst i
      rw [if_pos rfl, if_pos rfl, mul_one]
      cases he : n j with
      | zero => simp
      | succ m => rw [pow_succ, Nat.succ_sub_one]; ring
    · simp [h]
  have hh (s : Finset (Fin d)) :
      t j * δ (∏ i ∈ s, t i ^ n i) =
        (if j ∈ s then (n j : A) else 0) * ∏ i ∈ s, t i ^ n i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      calc
        _ = t i ^ n i * (t j * δ (∏ l ∈ s, t l ^ n l)) +
            (∏ l ∈ s, t l ^ n l) * (t j * δ (t i ^ n i)) := by ring
        _ = _ := by
          rw [ih, hpow]
          by_cases h : i = j
          · subst i
            simp [hi]
            ring
          · by_cases hj : j ∈ s <;> simp [h, Ne.symm h, hj] <;> ring
  simpa using hh Finset.univ

private theorem det_log_monomials
    {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {d : ℕ} (t : Fin d → A)
    (b : Module.Basis (Fin d) A Ω[A⁄k]) (hb : ∀ i, b i = D k A (t i))
    (n : Fin d → Fin d → ℕ) :
    let U : Matrix (Fin d) (Fin d) A := Matrix.of fun i j =>
      b.coord j (D k A (∏ l, t l ^ n i l))
    let V : Matrix (Fin d) (Fin d) A := Matrix.of fun i j => (n i j : A)
    U.det * (∏ j, t j) = V.det * ∏ j, t j ^ (∑ i, n i j) := by
  let U : Matrix (Fin d) (Fin d) A := Matrix.of fun i j =>
    b.coord j (D k A (∏ l, t l ^ n i l))
  let V : Matrix (Fin d) (Fin d) A := Matrix.of fun i j => (n i j : A)
  let m : Fin d → A := fun i => ∏ l, t l ^ n i l
  have hmat : U * diagonal t = diagonal m * V := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    change b.coord j (D k A (∏ l, t l ^ n i l)) * t j = m i * (n i j : A)
    rw [mul_comm _ (t j), log_monomial t b hb, mul_comm]
  have hd := congrArg Matrix.det hmat
  rw [det_mul, det_mul, det_diagonal, det_diagonal, mul_comm _ V.det] at hd
  change U.det * (∏ j, t j) = _
  rw [hd]
  congr 1
  exact (Finset.prod_comm.trans (Finset.prod_congr rfl (fun j _ => by
    rw [Finset.prod_pow_eq_pow_sum])))

private theorem det_nat_cast_zero
    {A : Type*} [CommRing A] {d p : ℕ} [CharP A p]
    (i : Fin d) (n : Fin d → Fin d → ℕ) (hn : ∀ j, p ∣ ∑ i, n i j) :
    (Matrix.of (fun i j => (n i j : A))).det = 0 := by
  let V := Matrix.of (fun i j => (n i j : A))
  rw [← det_transpose V]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (v := fun _ => 1) (i := i)
  · funext j
    simp only [mulVec, dotProduct, Pi.zero_apply, mul_one]
    change (∑ i, (n i j : A)) = 0
    rw [← Nat.cast_sum]
    exact (CharP.cast_eq_zero_iff A p _).mpr (hn j)
  · exact one_mem _

private theorem prime_dvd_binomial_difference {P : Type*} [CommRing P] (p : ℕ) (hp : p.Prime)
    (x y : P) : (p : P) ∣ (x + y)^p - x^p - y^p := by
  let f : ℕ → P := fun n => x^n * y^(p-n) * (p.choose n : P)
  rw [add_pow]
  change (p : P) ∣ (∑ n ∈ Finset.range (p + 1), f n) - x^p - y^p
  rw [Finset.sum_range_succ]
  have hs : (∑ n ∈ Finset.range p, f n) =
      (∑ n ∈ Finset.range (p-1), f (n+1)) + f 0 := by
    have h := Finset.sum_range_succ' f (p-1)
    rwa [show p - 1 + 1 = p by have := hp.pos; omega] at h
  have hf₀ : f 0 = y^p := by simp [f]
  have hfp : f p = x^p := by simp [f]
  rw [hs, hf₀, hfp, add_sub_cancel_right, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro n hn
  have hnp : n + 1 < p := by have := Finset.mem_range.mp hn; omega
  obtain ⟨m, hm⟩ := hp.dvd_choose_self (Nat.succ_ne_zero n) hnp
  change (p : P) ∣ x^(n+1) * y^(p-(n+1)) * (p.choose (n+1) : P)
  rw [hm, Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private theorem carry_exact
    (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (p : ℕ) [Fact p.Prime] (a b : A) :
    ∃ v : A, D k A v = (a+b)^(p-1) • D k A (a+b) - a^(p-1) • D k A a - b^(p-1) • D k A b := by
  let P := MvPolynomial (Fin 2) ℤ
  let x : P := MvPolynomial.X 0
  let y : P := MvPolynomial.X 1
  obtain ⟨w, hw⟩ := prime_dvd_binomial_difference p (Fact.out : p.Prime) x y
  have hD := congrArg (D ℤ P) hw
  rw [map_sub, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow,
    Derivation.leibniz_pow, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero,
    ← Nat.cast_smul_eq_nsmul P, ← Nat.cast_smul_eq_nsmul P, ← Nat.cast_smul_eq_nsmul P,
    ← smul_sub, ← smul_sub] at hD
  have h' : D ℤ P w =
      (x+y)^(p-1) • D ℤ P (x+y) - x^(p-1) • D ℤ P x - y^(p-1) • D ℤ P y := by
    let bas := mvPolynomialBasis ℤ (Fin 2)
    apply bas.repr.injective
    apply Finsupp.ext
    intro i
    have hi := congrArg (bas.coord i) hD
    rw [map_smul, map_smul] at hi
    have hp' : (p : P) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact (mul_left_cancel₀ hp' hi).symm
  let f : P →ₐ[ℤ] A := MvPolynomial.aeval (![a,b] : Fin 2 → A)
  letI : Algebra P A := f.toRingHom.toAlgebra
  haveI : IsScalarTower ℤ P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let g := KaehlerDifferential.map ℤ k P A
  have h := congrArg g h'
  change KaehlerDifferential.map ℤ k P A _ = KaehlerDifferential.map ℤ k P A _ at h
  have hx : algebraMap P A x = a := MvPolynomial.aeval_X _ _
  have hy : algebraMap P A y = b := MvPolynomial.aeval_X _ _
  refine ⟨algebraMap P A w, ?_⟩
  simp only [map_sub, map_smul, KaehlerDifferential.map_D] at h
  change D k A (algebraMap P A w) =
    (algebraMap P A ((x+y)^(p-1))) • D k A (algebraMap P A (x+y)) -
    (algebraMap P A (x^(p-1))) • D k A (algebraMap P A x) -
    (algebraMap P A (y^(p-1))) • D k A (algebraMap P A y) at h
  simpa only [map_pow, map_add, hx, hy] using h

set_option maxHeartbeats 800000 in
private theorem compareOnEtaleChart
    (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] [IsDomain A]
    (p d : ℕ) [Fact p.Prime] [CharP k p] (t : Fin d → A)
    (ht : (MvPolynomial.aeval (R := k) t).toRingHom.Etale) :
    CartierTraceOnChart k A p d t := by
  classical
  let K := AdjoinPthRoots k
  let B := FrobeniusTwist k A
  let M := Forms k A d
  let N := Forms K B d
  let F : B →+* A := relativeFrobenius k A p
  let j : A →+* B := Algebra.TensorProduct.includeRight.toRingHom
  letI : Algebra B A := F.toAlgebra
  letI : Module B M := Module.compHom M F
  let E : Submodule B M := exactTopForms k A p d
  obtain ⟨b, hb⟩ := relativeFrobenius_basis k A p d t ht
  obtain ⟨ba, hba⟩ := chartDifferentialBasis k A d t ht
  obtain ⟨bb, hbb⟩ := chartDifferentialBasis K B d (j ∘ t) (twistedCoordinates_etale k A d t ht)
  let sA : M ≃ₗ[B] A :=
    { (topCoordinate ba).toEquiv with
      map_add' := (topCoordinate ba).map_add
      map_smul' := fun z w => (topCoordinate ba).map_smul (F z) w }
  let sB : N ≃ₗ[B] B := topCoordinate bb
  have htA (a : A) : sA.symm a = a • wedgeD k A t := topCoordinate_equiv ba hba a
  have htB (a : B) : sB.symm a = a • wedgeD K B (j ∘ t) := topCoordinate_equiv bb hbb a
  let emax : Fin d → Fin p := fun _ => ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  let c : M →ₗ[B] B := (b.coord emax).comp sA.toLinearMap
  have hc (e : Fin d → Fin p) :
      c ((∏ i, t i ^ (e i : ℕ)) • wedgeD k A t) = if e = emax then 1 else 0 := by
    rw [← htA, ← hb]
    change b.coord emax (sA (sA.symm (b e))) = _
    rw [LinearEquiv.apply_symm_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  have hFj (a : A) : F (j a) = a ^ p := by
    change relativeFrobenius k A p ((1 : K) ⊗ₜ[k] a) = _
    simp [relativeFrobenius_tmul]
  let μ : (Fin d → ℕ) → A := fun n => ∏ i, t i ^ n i
  let e₀ : Fin d → Fin p := fun _ => ⟨0, (Fact.out : p.Prime).pos⟩
  let rmd (n : Fin d → ℕ) : Fin d → Fin p :=
    fun i => ⟨n i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
  let quot (n : Fin d → ℕ) : B := ∏ i, j (t i) ^ (n i / p)
  have hμ (n : Fin d → ℕ) : μ n = quot n • b (rmd n) := by
    rw [hb]
    change μ n = F (quot n) * _
    unfold μ quot
    rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow, hFj, ← pow_mul, ← pow_add]
    congr 1
    have := Nat.mod_add_div (n i) p
    change n i = p * (n i / p) + n i % p
    omega
  have hnz (n : Fin d → ℕ) (hn : ¬ ∀ i, p ∣ n i) : b.coord e₀ (μ n) = 0 := by
    rw [hμ, (b.coord e₀).map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    have hne : rmd n ≠ e₀ := by
      intro h
      apply hn
      intro i
      apply Nat.dvd_of_mod_eq_zero
      exact congrArg Fin.val (congrFun h i)
    rw [if_neg hne, smul_zero]
  have hshift (x : A) :
      b.coord e₀ ((∏ i, t i) * x) = (∏ i, j (t i)) * b.coord emax x := by
    have hlin (a : A) (l : B) :
        b.coord e₀ ((∏ i, t i) * (l • a)) = l * b.coord e₀ ((∏ i, t i) * a) := by
      have aux : (∏ i, t i) * (l • a) = l • ((∏ i, t i) * a) := by
        change _ * (F l * a) = F l * (_ * a)
        ring
      rw [aux, (b.coord e₀).map_smul, smul_eq_mul]
    rw [← b.sum_repr x, Finset.mul_sum, map_sum (b.coord e₀), map_sum (b.coord emax), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [hlin, (b.coord emax).map_smul, smul_eq_mul, ← mul_assoc, mul_comm (∏ i, j (t i)),
      mul_assoc]
    congr 1
    rw [show b.coord emax (b e) = if e = emax then 1 else 0 from b.repr_self_apply e emax]
    have hm : (∏ i, t i) * b e = μ (fun i => (e i : ℕ) + 1) := by
      rw [hb, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [pow_succ, mul_comm]
    rw [hm]
    by_cases he : e = emax
    · subst e
      rw [if_pos rfl, mul_one, hμ]
      have hp := (Fact.out : p.Prime).pos
      have hn (i : Fin d) : (emax i : ℕ) + 1 = p := by change p - 1 + 1 = p; omega
      simp only [hn]
      have hrmd : rmd (fun _ => p) = e₀ := by ext i; exact Nat.mod_self p
      rw [hrmd, (b.coord e₀).map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, if_pos rfl, smul_eq_mul, mul_one]
      simp [quot, Nat.div_self hp]
    · rw [if_neg he, mul_zero]
      apply hnz
      intro h
      apply he
      funext i
      apply Fin.ext
      have hi := h i
      have hm := (e i).isLt
      change (e i : ℕ) = p - 1
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hi
      omega
  haveI : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap k A) p (Fact.out : p.Prime).ne_zero
  have hD (z : B) : KaehlerDifferential.D k A (F z) = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul z a =>
      change KaehlerDifferential.D k A (relativeFrobenius k A p (z ⊗ₜ[k] a)) = 0
      rw [relativeFrobenius_tmul, Derivation.leibniz, Derivation.map_algebraMap,
        Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero,
        zero_smul, smul_zero, smul_zero, add_zero]
    | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
  have hFzero (z : B) (hz : F z = 0) : z = 0 := by
    have hh := (b.coord emax).map_smul z (b emax)
    change b.coord emax (F z * b emax) = z * b.coord emax (b emax) at hh
    rw [hz, zero_mul, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      if_pos rfl, mul_one] at hh
    exact hh.symm
  have hprod_ne : (∏ i, t i) ≠ 0 := by
    let P := MvPolynomial (Fin d) k
    letI : Algebra P A := (MvPolynomial.aeval (R := k) t).toRingHom.toAlgebra
    haveI : Algebra.Etale P A := ht
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hi : algebraMap P A (MvPolynomial.X i) = t i := MvPolynomial.aeval_X _ _
    rw [← hi, Algebra.algebraMap_eq_smul_one]
    exact smul_ne_zero (MvPolynomial.X_ne_zero i) one_ne_zero
  have hE₁ : E ≤ LinearMap.ker c := by
    by_cases hd : d = 0
    · change exactTopForms k A p d ≤ _
      rw [exactTopForms, if_pos hd]
      exact bot_le
    have i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hmono (ee : Fin d → Fin d → Fin p) :
        c (wedgeD k A (fun i => b (ee i))) = 0 := by
      let nn : Fin d → Fin d → ℕ := fun i l => (ee i l : ℕ)
      let ns : Fin d → ℕ := fun j => ∑ i, nn i j
      let V : Matrix (Fin d) (Fin d) A := Matrix.of (fun i j => (nn i j : A))
      have hdet : sA (wedgeD k A (fun i => b (ee i))) * (∏ i, t i) =
          V.det * μ ns := by
        change topCoordinate ba (exteriorPower.ιMulti A d _) * _ = _
        rw [topCoordinate_apply]
        simp_rw [hb]
        exact det_log_monomials t ba hba nn
      have hscalar : ∃ z : k, V.det = algebraMap k A z := by
        let W : Matrix (Fin d) (Fin d) k := Matrix.of (fun i j => (nn i j : k))
        refine ⟨W.det, ?_⟩
        rw [RingHom.map_det]
        congr 1
        ext i j
        exact (map_natCast (algebraMap k A) (nn i j)).symm
      obtain ⟨z, hz⟩ := hscalar
      let z' : B := AdjoinPthRoots.root k z ⊗ₜ[k] (1 : A)
      have hz' : F z' = V.det := by
        change relativeFrobenius k A p (AdjoinPthRoots.root k z ⊗ₜ[k] (1 : A)) = _
        rw [relativeFrobenius_tmul, RingEquiv.symm_apply_apply, one_pow, mul_one, hz]
      have hzero : b.coord e₀ (V.det * μ ns) = 0 := by
        by_cases hs : ∀ j, p ∣ ns j
        · rw [det_nat_cast_zero i₀ nn hs, zero_mul, map_zero]
        · rw [← hz']
          change b.coord e₀ (z' • μ ns) = 0
          rw [(b.coord e₀).map_smul, hnz ns hs, smul_zero]
      let w := wedgeD k A (fun i => b (ee i))
      have heq := hshift (sA w)
      rw [mul_comm (∏ i, t i), hdet, hzero] at heq
      change b.coord emax (sA w) = 0
      apply hFzero
      have hh := congrArg F heq.symm
      rw [map_mul, F.map_zero, map_prod] at hh
      simp_rw [hFj] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ ((Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)))
    let decFin : DecidableEq (Fin d) := inferInstance
    let L : MultilinearMap B (fun _ : Fin d => A) B :=
      { toFun := fun a => c (wedgeD k A a)
        map_update_add' := by
          intro dec a i x y
          have hde : dec = decFin := Subsingleton.elim _ _
          subst dec
          change c (wedgeD k A (Function.update a i (x + y))) =
            c (wedgeD k A (Function.update a i x)) + c (wedgeD k A (Function.update a i y))
          rw [wedgeD_update, wedgeD_update, wedgeD_update, (KaehlerDifferential.D k A).map_add,
            AlternatingMap.map_update_add, c.map_add]
        map_update_smul' := by
          intro dec a i r x
          have hde : dec = decFin := Subsingleton.elim _ _
          subst dec
          change c (wedgeD k A (Function.update a i (F r * x))) = r • c (wedgeD k A (Function.update a i x))
          rw [wedgeD_update, wedgeD_update, Derivation.leibniz, hD, smul_zero, add_zero,
            AlternatingMap.map_update_smul]
          exact c.map_smul r _ }
    change exactTopForms k A p d ≤ _
    rw [exactTopForms, if_neg hd, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change L a = 0
    have ha : a = fun i => ∑ e, b.repr (a i) e • b e := funext fun i => (b.sum_repr _).symm
    rw [ha, L.map_sum]
    apply Finset.sum_eq_zero
    intro ee _
    rw [L.map_smul_univ]
    change _ • c (wedgeD k A (fun i => b (ee i))) = 0
    rw [hmono, smul_zero]

  have hE₂ : LinearMap.ker c ≤ E := by
    intro w hw
    have hre (e : Fin d → Fin p) : sA.symm (b e) =
        (∏ j, t j ^ (e j : ℕ)) • wedgeD k A t := by rw [htA, hb]
    have hsum : w = ∑ e, b.repr (sA w) e • sA.symm (b e) := by
      calc
        w = sA.symm (sA w) := (sA.symm_apply_apply w).symm
        _ = sA.symm (∑ e, b.repr (sA w) e • b e) := congrArg sA.symm (b.sum_repr (sA w)).symm
        _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl (fun e _ => sA.symm.map_smul (b.repr (sA w) e) (b e))
    rw [hsum]
    apply Submodule.sum_mem
    intro e _
    by_cases he : e = emax
    · subst e
      have hz : b.repr (sA w) emax = 0 := LinearMap.mem_ker.mp hw
      rw [hz]
      change F (0 : B) • sA.symm (b emax) ∈ E
      rw [F.map_zero, zero_smul A]
      exact E.zero_mem
    · apply E.smul_mem
      rw [hre]
      have hi : ∃ i, (e i : ℕ) < p - 1 := by
        by_contra! hn
        apply he
        funext i
        apply Fin.ext
        have := (e i).isLt
        have := hn i
        change (e i : ℕ) = p - 1
        omega
      obtain ⟨i, hi⟩ := hi
      exact exact_monomial_of_lt k A p d t e i hi
  have hCart (a : Fin d → A) :
      sB (wedgeD K B (j ∘ a)) =
        c (exteriorPower.ιMulti A d (fun i => (a i ^ (p - 1)) • KaehlerDifferential.D k A (a i))) := by
    haveI : CharP B p := CharP.of_ringHom_of_ne_zero (algebraMap k B) p (Fact.out : p.Prime).ne_zero
    have hjF (z : B) : j (F z) = z ^ p := by
      have hjFr : j.comp F = frobenius B p := by
        apply Algebra.TensorProduct.ringHom_ext
        · apply RingHom.ext
          intro z
          change j (relativeFrobenius k A p (z ⊗ₜ[k] (1 : A))) = (z ⊗ₜ[k] (1 : A)) ^ p
          rw [relativeFrobenius_tmul, one_pow, mul_one, Algebra.TensorProduct.tmul_pow, one_pow]
          have hh := (Algebra.TensorProduct.algebraMap_apply' (A := K) (B := A)
            ((AdjoinPthRoots.root k).symm z)).symm
          change j (algebraMap k A _) = (algebraMap k K _) ⊗ₜ[k] (1 : A) at hh
          rw [hh, ← AdjoinPthRoots.root_pow p, RingEquiv.apply_symm_apply]
        · apply RingHom.ext
          intro a
          change j (F (j a)) = (j a) ^ p
          rw [hFj, map_pow]
      exact DFunLike.congr_fun hjFr z
    let Dₐ := KaehlerDifferential.D k A
    let Dᵦ := KaehlerDifferential.D K B
    let g : A → Ω[A⁄k] := fun a => a ^ (p - 1) • Dₐ a
    let C : (Fin d → A) → B := fun a =>
      c (exteriorPower.ιMulti A d (fun i => g (a i)))
    let H : (Fin d → A) → B := fun a => sB (wedgeD K B (j ∘ a))
    have gprod (x y : A) : g (x * y) = x ^ p • g y + y ^ p • g x := by
      have hp : p - 1 + 1 = p := by have := (Fact.out : p.Prime).pos; omega
      change (x*y)^(p-1) • Dₐ (x*y) = _
      rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
      change ((x*y)^(p-1)*x) • Dₐ y + ((x*y)^(p-1)*y) • Dₐ x =
        x^p • (y^(p-1) • Dₐ y) + y^p • (x^(p-1) • Dₐ x)
      rw [smul_smul, smul_smul, mul_pow]
      rw [← hp]
      simp only [Nat.add_sub_cancel, pow_succ]
      congr 2 <;> ring
    have gadd (a : Fin d → A) (i : Fin d) (x y : A) :
        C (Function.update a i (x + y)) =
          C (Function.update a i x) + C (Function.update a i y) := by
      obtain ⟨v, hv⟩ := carry_exact k A p x y
      have hcarry : g (x+y) = (g x + g y) + Dₐ v := by
        change Dₐ v = g (x+y) - g x - g y at hv
        rw [hv]
        abel
      have hkill :
          c (exteriorPower.ιMulti A d (Function.update (fun l => g (a l)) i (Dₐ v))) = 0 := by
        let w : Fin d → A := fun l => (a l) ^ (p-1)
        have hprod := wedgeD_prod_at a i v (Finset.univ.erase i) (Finset.notMem_erase i _)
          w (fun l => ((p-1 : ℕ) : A) * a l ^ (p-1-1)) (fun l _ => by
            change Dₐ (a l ^ (p-1)) = _
            rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, smul_smul])
        conv at hprod =>
          rhs
          rw [wedgeD_update (k := k)]
        have heq : (Function.update (fun l => g (a l)) i (Dₐ v)) =
            fun l => (if l = i then 1 else w l) •
              Function.update (fun l => Dₐ (a l)) i (Dₐ v) l := by
          funext l
          by_cases hl : l = i <;> simp [hl, g, w]
        rw [heq, AlternatingMap.map_smul_univ]
        have hw : (∏ l : Fin d, if l = i then (1 : A) else w l) =
            ∏ l ∈ Finset.univ.erase i, w l := by
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), if_pos rfl, mul_one]
          apply Finset.prod_congr rfl
          intro l hl
          rw [if_neg (Finset.ne_of_mem_erase hl)]
        rw [hw]
        have hh : (∏ l ∈ Finset.univ.erase i, w l) •
            exteriorPower.ιMulti A d (Function.update (fun l => Dₐ (a l)) i (Dₐ v)) ∈ E := by
          rw [← hprod]
          change _ ∈ exactTopForms k A p d
          rw [exactTopForms, if_neg (fun hd => by subst d; exact Fin.elim0 i)]
          exact Submodule.subset_span ⟨_, rfl⟩
        exact LinearMap.mem_ker.mp (hE₁ hh)
      have hupdate (z : A) : (fun l => g (Function.update a i z l)) =
          Function.update (fun l => g (a l)) i (g z) := by
        funext l
        by_cases h : l = i <;> simp [h]
      change c (exteriorPower.ιMulti A d _) = c (exteriorPower.ιMulti A d _) + c (exteriorPower.ιMulti A d _)
      simp_rw [hupdate]
      rw [hcarry, AlternatingMap.map_update_add, AlternatingMap.map_update_add, c.map_add,
        c.map_add, hkill, add_zero]
    have hlocal (a : Fin d → A) (i : Fin d) (hcoord : ∀ l,
        H (Function.update a i (t l)) = C (Function.update a i (t l))) (x : A) :
        H (Function.update a i x) = C (Function.update a i x) := by
      let Lₐ := exteriorPower.ιMulti A d (M := Ω[A⁄k])
      let Lᵦ := exteriorPower.ιMulti B d (M := Ω[B⁄K])
      let vₐ : Fin d → Ω[A⁄k] := fun l => g (a l)
      let vᵦ : Fin d → Ω[B⁄K] := fun l => Dᵦ (j (a l))
      have Hu (x : A) : H (Function.update a i x) =
          sB (Lᵦ (Function.update vᵦ i (Dᵦ (j x)))) := by
        unfold H wedgeD
        congr 2
        funext l
        by_cases h : l = i <;> simp [vᵦ, Dᵦ, h, Function.comp_apply]
      have Cu (x : A) : C (Function.update a i x) =
          c (Lₐ (Function.update vₐ i (g x))) := by
        unfold C
        congr 2
        funext l
        by_cases h : l = i <;> simp [vₐ, h]
      have hconst (z : B) : H (Function.update a i (F z)) = C (Function.update a i (F z)) := by
        have hdz : Dᵦ (j (F z)) = 0 := by
          rw [hjF, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, CharP.cast_eq_zero, zero_smul]
        have hgz : g (F z) = 0 := by
          change (F z)^(p-1) • Dₐ (F z) = _
          rw [hD, smul_zero]
        rw [Hu, Cu, hdz, hgz, AlternatingMap.map_update_zero, AlternatingMap.map_update_zero,
          sB.map_zero, c.map_zero]
      let S : Subalgebra B A :=
        { carrier := {z | H (Function.update a i z) = C (Function.update a i z)}
          algebraMap_mem' := hconst
          zero_mem' := by exact (F.map_zero ▸ hconst 0)
          one_mem' := by exact (F.map_one ▸ hconst 1)
          add_mem' := fun hx hy => by
            rename_i x y
            change H (Function.update a i x) = C (Function.update a i x) at hx
            change H (Function.update a i y) = C (Function.update a i y) at hy
            change H (Function.update a i (x+y)) = C (Function.update a i (x+y))
            rw [gadd, Hu, j.map_add, Dᵦ.map_add, AlternatingMap.map_update_add, sB.map_add,
              ← Hu, ← Hu, hx, hy]
          mul_mem' := fun hx hy => by
            rename_i x y
            change H (Function.update a i x) = C (Function.update a i x) at hx
            change H (Function.update a i y) = C (Function.update a i y) at hy
            change H (Function.update a i (x*y)) = C (Function.update a i (x*y))
            rw [Hu, Cu, j.map_mul, Derivation.leibniz, gprod, AlternatingMap.map_update_add,
              AlternatingMap.map_update_add,
              Lᵦ.map_update_smul vᵦ i (j x) (Dᵦ (j y)), Lᵦ.map_update_smul vᵦ i (j y) (Dᵦ (j x)),
              Lₐ.map_update_smul vₐ i (x ^ p) (g y), Lₐ.map_update_smul vₐ i (y ^ p) (g x),
              sB.map_add, c.map_add, sB.map_smul, sB.map_smul]
            have hcsmul (r : A) (v : M) : c (r ^ p • v) = j r • c v := by
              rw [← hFj]
              exact c.map_smul (j r) v
            rw [hcsmul x, hcsmul y, ← Hu y, ← Hu x, hy, hx, Cu y, Cu x] }
      change x ∈ S
      rw [← b.sum_repr x]
      apply S.sum_mem
      intro e _
      apply S.smul_mem
      rw [hb]
      exact S.prod_mem (fun l _ => S.pow_mem (hcoord l) _)
    have hbase (f : Fin d → Fin d) : H (t ∘ f) = C (t ∘ f) := by
      by_cases hf : Function.Injective f
      · let σ := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
        have hh : H t = C t := by
          change sB (wedgeD K B (j ∘ t)) = c (exteriorPower.ιMulti A d fun i => (t i) ^ (p - 1) • Dₐ (t i))
          rw [AlternatingMap.map_smul_univ]
          change sB (wedgeD K B (j ∘ t)) =
            c ((∏ i, t i ^ (emax i : ℕ)) • wedgeD k A t)
          rw [hc, if_pos rfl, ← sB.apply_symm_apply (1:B), htB, one_smul]
        change sB (exteriorPower.ιMulti B d ((fun i => Dᵦ (j (t i))) ∘ σ)) =
          c (exteriorPower.ιMulti A d ((fun i => g (t i)) ∘ σ))
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
        simp only [Units.smul_def, map_zsmul]
        exact congrArg (fun z : B => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • z) hh
      · have h : ∃ i l, f i = f l ∧ i ≠ l := by
          by_contra hh
          apply hf
          intro i l he
          by_contra hn
          exact hh ⟨i, l, he, hn⟩
        obtain ⟨i, l, he, hn⟩ := h
        change sB (exteriorPower.ιMulti B d (fun i => Dᵦ (j (t (f i))))) =
          c (exteriorPower.ιMulti A d (fun i => g (t (f i))))
        rw [(exteriorPower.ιMulti B d).map_eq_zero_of_eq _ (congrArg (fun x => Dᵦ (j (t x))) he) hn,
          (exteriorPower.ιMulti A d).map_eq_zero_of_eq _ (congrArg (fun x => g (t x)) he) hn,
          sB.map_zero, c.map_zero]
    have hall (s : Finset (Fin d)) (a : Fin d → A) (ha : ∀ i ∉ s, ∃ l, a i = t l) :
        H a = C a := by
      induction s using Finset.induction_on generalizing a with
      | empty =>
          choose f hf using fun i => ha i (Finset.notMem_empty i)
          have h : a = t ∘ f := funext hf
          rw [h]
          exact hbase f
      | insert i s hi ih =>
          have h := hlocal a i (fun l => by
            apply ih
            intro n hn
            by_cases he : n = i
            · subst n
              exact ⟨l, Function.update_self i (t l) a⟩
            · rw [Function.update_of_ne he]
              exact ha n (by simp [he, hn])) (a i)
          rwa [Function.update_eq_self] at h
    exact hall Finset.univ a (fun i hi => (hi (Finset.mem_univ i)).elim)
  let lc := E.liftQ c hE₁
  have hlc (x : M) : lc (E.mkQ x) = c x := rfl
  have hbij : Function.Bijective lc := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q
      obtain ⟨x, rfl⟩ := E.mkQ_surjective q
      intro hx
      exact (Submodule.Quotient.mk_eq_zero E).mpr (hE₂ (LinearMap.mem_ker.mpr (by simpa only [hlc] using hx)))
    · intro z
      refine ⟨E.mkQ (z • sA.symm (b emax)), ?_⟩
      rw [hlc, map_smul, htA, hb, hc, if_pos rfl, smul_eq_mul, mul_one]
  let e : (M ⧸ E) ≃ₗ[B] N := (LinearEquiv.ofBijective lc hbij).trans sB.symm
  change ∃ tr trOnCohomology inverseCartier, _
  refine ⟨sB.symm.toLinearMap.comp c, e.toLinearMap, e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_⟩
  · intro j'
    have hif : j' = emax ↔ ∀ i, (j' i : ℕ) = p - 1 := by
      constructor
      · rintro rfl i
        rfl
      · intro h
        funext i
        exact Fin.ext (h i)
    change sB.symm (c _) = _
    by_cases h : j' = emax
    · rw [hc, if_pos h, if_pos (hif.mp h), htB, one_smul]
      rfl
    · rw [hc, if_neg h, if_neg (fun hn => h (hif.mpr hn)), map_zero]
  · ext x
    rfl
  · intro a
    change e.symm (wedgeD K B (j ∘ a)) = E.mkQ _
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply sB.injective
    change sB (wedgeD K B (j ∘ a)) = sB (sB.symm (lc (E.mkQ _)))
    rw [LinearEquiv.apply_symm_apply, hlc]
    exact hCart a
  · exact LinearEquiv.comp_symm e
  · exact LinearEquiv.symm_comp e

theorem OMA.solution : type_of% @OMA.S_mo_315571.main := by
  intro k _ p d _ _ X s _ _ _ U _ _
  letI : Algebra k Γ(X, U) := sectionAlgebra s U
  haveI : IsDomain Γ(X, U) := IsIntegral.component_integral U
  intro t ht
  exact compareOnEtaleChart k Γ(X, U) p d t ht
