import OMAStatements.S_mo_360845

open MvPolynomial OMA.S_mo_360845

namespace OMA.P_mo_360845

section Coequalizer

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def coeqToKaehlerRaw : (S →₀ S) →ₗ[S] KaehlerDifferential R S :=
  Finsupp.linearCombination S (KaehlerDifferential.D R S)

private theorem coeqRel_le_ker :
    coeqRel R S ≤ LinearMap.ker (coeqToKaehlerRaw R S) := by
  rw [coeqRel, Submodule.span_le]
  rintro x ((⟨⟨a, b⟩, rfl⟩ | ⟨⟨f, g⟩, rfl⟩) | ⟨r, rfl⟩)
  · simp [coeqToKaehlerRaw, map_add]
  · simp [coeqToKaehlerRaw, Derivation.leibniz]
  · simp [coeqToKaehlerRaw, Derivation.map_algebraMap]

private noncomputable def coeqToKaehler : coeqKaehler R S →ₗ[S] KaehlerDifferential R S :=
  Submodule.liftQ (coeqRel R S) (coeqToKaehlerRaw R S) (coeqRel_le_ker R S)

private theorem coeq_mk_add (a b : S) :
    (Submodule.Quotient.mk (Finsupp.single (a + b) (1 : S)) : coeqKaehler R S) =
      Submodule.Quotient.mk (Finsupp.single a 1) + Submodule.Quotient.mk (Finsupp.single b 1) := by
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  have hmem : Finsupp.single (a + b) (1 : S) - Finsupp.single a 1 - Finsupp.single b 1 ∈
      coeqRel R S :=
    Submodule.subset_span (Or.inl (Or.inl ⟨(a, b), rfl⟩))
  simpa [sub_add_eq_sub_sub] using hmem

private theorem coeq_mk_mul (a b : S) :
    (Submodule.Quotient.mk (Finsupp.single (a * b) (1 : S)) : coeqKaehler R S) =
      a • Submodule.Quotient.mk (Finsupp.single b 1) +
      b • Submodule.Quotient.mk (Finsupp.single a 1) := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  have hmem : Finsupp.single (a * b) (1 : S) - a • Finsupp.single b 1 - b • Finsupp.single a 1 ∈
      coeqRel R S :=
    Submodule.subset_span (Or.inl (Or.inr ⟨(a, b), rfl⟩))
  simpa [sub_add_eq_sub_sub] using hmem

private theorem coeq_mk_algebraMap (r : R) :
    (Submodule.Quotient.mk (Finsupp.single (algebraMap R S r) (1 : S)) : coeqKaehler R S) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨r, rfl⟩)

private noncomputable def coeqDerivation : Derivation R S (coeqKaehler R S) where
  toFun a := Submodule.Quotient.mk (Finsupp.single a (1 : S))
  map_add' a b := coeq_mk_add R S a b
  map_smul' r a := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [coeq_mk_mul R S (algebraMap R S r) a, coeq_mk_algebraMap R S r, smul_zero, add_zero,
      algebraMap_smul]
  map_one_eq_zero' := by
    simpa [map_one] using coeq_mk_algebraMap R S 1
  leibniz' a b := coeq_mk_mul R S a b

private noncomputable def kaehlerToCoeq : KaehlerDifferential R S →ₗ[S] coeqKaehler R S :=
  (coeqDerivation R S).liftKaehlerDifferential

private noncomputable def coeqEquiv : coeqKaehler R S ≃ₗ[S] KaehlerDifferential R S :=
  LinearEquiv.ofLinearMap (coeqToKaehler R S) (kaehlerToCoeq R S)
    (by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      simp [kaehlerToCoeq, coeqToKaehler, coeqToKaehlerRaw, coeqDerivation])
    (by
      apply Submodule.linearMap_qext (coeqRel R S)
      ext a
      simp [kaehlerToCoeq, coeqToKaehler, coeqToKaehlerRaw, coeqDerivation])

end Coequalizer

section PolyProfunctorCoend

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

private theorem pderiv_comp_algHom {m l : ℕ}
    (g : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin l) R)
    (p : MvPolynomial (Fin m) R) (t : Fin l) :
    MvPolynomial.pderiv t (g p) =
      ∑ j : Fin m, g (MvPolynomial.pderiv j p) * MvPolynomial.pderiv t (g (X j)) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq, add_mul, Finset.sum_add_distrib]
  | mul_X p k ihp =>
    rw [map_mul, Derivation.leibniz, ihp]
    have h1 : ∀ j : Fin m,
        MvPolynomial.pderiv j (p * X k) =
          MvPolynomial.pderiv j p * X k + p * MvPolynomial.pderiv j (X k) := by
      intro j
      rw [Derivation.leibniz]
      simp [smul_eq_mul, mul_comm, add_comm]
    simp_rw [h1, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    have hX : ∀ j : Fin m,
        g (MvPolynomial.pderiv j (X k : MvPolynomial (Fin m) R)) =
          if j = k then 1 else 0 := by
      intro j
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    simp_rw [hX]
    have hsum1 :
        ∑ j : Fin m, g (MvPolynomial.pderiv j p) * g (X k) * MvPolynomial.pderiv t (g (X j)) =
          g (X k) • ∑ j : Fin m, g (MvPolynomial.pderiv j p) * MvPolynomial.pderiv t (g (X j)) := by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum2 :
        ∑ j : Fin m, g p * (if j = k then (1 : MvPolynomial (Fin l) R) else 0) *
            MvPolynomial.pderiv t (g (X j)) =
          g p • MvPolynomial.pderiv t (g (X k)) := by
      simp [smul_eq_mul]
    rw [hsum1, hsum2, add_comm]

private theorem polyMapLeft_id (n k : ℕ) :
    polyMapLeft (R := R) (S := S) (k := k) (AlgHom.id R (MvPolynomial (Fin n) R)) =
      LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro ψ
  apply LinearMap.ext
  intro v
  simp [polyMapLeft]

private theorem polyMapLeft_comp {n m l k : ℕ}
    (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R)
    (g : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin l) R) :
    polyMapLeft (S := S) (k := k) (g.comp f) =
      (polyMapLeft (S := S) (k := k) f).comp (polyMapLeft (S := S) (k := k) g) := by
  apply Finsupp.lhom_ext'
  intro ψ
  apply LinearMap.ext
  intro v
  simp [polyMapLeft, AlgHom.comp_assoc]

private theorem polyJacobian_id (n : ℕ) :
    polyJacobian (R := R) (AlgHom.id R (MvPolynomial (Fin n) R)) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext j
  simp [polyJacobian, MvPolynomial.pderiv_X, Pi.single_apply]

private theorem polyJacobian_comp {n m l : ℕ}
    (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R)
    (g : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin l) R) :
    polyJacobian (g.comp f) = (polyJacobian g).comp (polyJacobian f) := by
  apply LinearMap.ext
  intro v
  funext t
  simp only [polyJacobian, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    AlgHom.comp_apply]
  have h1 : ∀ i : Fin n,
      MvPolynomial.pderiv t (g (f (X i))) =
        ∑ j : Fin m, g (MvPolynomial.pderiv j (f (X i))) * MvPolynomial.pderiv t (g (X j)) :=
    fun i => pderiv_comp_algHom g (f (X i)) t
  simp_rw [h1, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem polyMapRight_id (k n : ℕ) :
    polyMapRight (R := R) (S := S) (k := k) (AlgHom.id R (MvPolynomial (Fin n) R)) =
      LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro ψ
  apply LinearMap.ext
  intro v
  simp [polyMapRight, polyJacobian_id]

private theorem polyMapRight_comp {k n m l : ℕ}
    (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R)
    (g : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin l) R) :
    polyMapRight (S := S) (k := k) (g.comp f) =
      (polyMapRight (S := S) (k := k) g).comp (polyMapRight (S := S) (k := k) f) := by
  apply Finsupp.lhom_ext'
  intro ψ
  apply LinearMap.ext
  intro v
  simp [polyMapRight, polyJacobian_comp]

private theorem polyMapLeft_comp_polyMapRight {n₁ n₂ m₁ m₂ : ℕ}
    (f : MvPolynomial (Fin n₁) R →ₐ[R] MvPolynomial (Fin n₂) R)
    (g : MvPolynomial (Fin m₁) R →ₐ[R] MvPolynomial (Fin m₂) R) :
    (polyMapLeft (S := S) (k := m₂) f).comp (polyMapRight (S := S) (k := n₂) g) =
      (polyMapRight (S := S) (k := n₁) g).comp (polyMapLeft (S := S) (k := m₁) f) := by
  apply Finsupp.lhom_ext'
  intro ψ
  apply LinearMap.ext
  intro v
  simp [polyMapLeft, polyMapRight]

private theorem D_eval_algHom {n : ℕ}
    (φ : MvPolynomial (Fin n) R →ₐ[R] S) (p : MvPolynomial (Fin n) R) :
    KaehlerDifferential.D R S (φ p) =
      ∑ i : Fin n, φ (MvPolynomial.pderiv i p) • KaehlerDifferential.D R S (φ (X i)) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [Derivation.map_algebraMap]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq, add_smul, Finset.sum_add_distrib]
  | mul_X p k ihp =>
    rw [map_mul, Derivation.leibniz, ihp]
    have h1 : ∀ i : Fin n,
        MvPolynomial.pderiv i (p * X k) =
          MvPolynomial.pderiv i p * X k + p * MvPolynomial.pderiv i (X k) := by
      intro i
      rw [Derivation.leibniz]
      simp [smul_eq_mul, mul_comm, add_comm]
    simp_rw [h1, map_add, map_mul, add_smul, Finset.sum_add_distrib]
    have hX : ∀ i : Fin n,
        φ (MvPolynomial.pderiv i (X k : MvPolynomial (Fin n) R)) = if i = k then 1 else 0 := by
      intro i
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · have hki : k ≠ i := Ne.symm hik
        simp [hik, hki]
    simp_rw [hX]
    have hsum1 :
        ∑ i : Fin n, (φ (MvPolynomial.pderiv i p) * φ (X k)) •
            KaehlerDifferential.D R S (φ (X i)) =
          φ (X k) • ∑ i : Fin n, φ (MvPolynomial.pderiv i p) •
            KaehlerDifferential.D R S (φ (X i)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, mul_smul]
    have hsum2 :
        ∑ i : Fin n, (φ p * if i = k then (1 : S) else 0) •
            KaehlerDifferential.D R S (φ (X i)) =
          φ p • KaehlerDifferential.D R S (φ (X k)) := by
      simp
    rw [hsum1, hsum2, add_comm]

private theorem polyCoendWedge_dinatural {n m : ℕ}
    (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R) :
    (polyCoendWedge R S n).comp (polyMapLeft f) =
      (polyCoendWedge R S m).comp (polyMapRight f) := by
  apply Finsupp.lhom_ext'
  intro ψ
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, polyMapLeft, polyMapRight,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, polyCoendWedge, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
    AlgHom.comp_apply, polyJacobian]
  have h1 : ∀ i : Fin n,
      KaehlerDifferential.D R S (ψ (f (X i))) =
        ∑ j : Fin m, ψ (MvPolynomial.pderiv j (f (X i))) •
          KaehlerDifferential.D R S (ψ (X j)) :=
    fun i => D_eval_algHom ψ (f (X i))
  simp_rw [h1, Finset.smul_sum, map_sum, map_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul]

private noncomputable def evPair (a s : S) : MvPolynomial (Fin 2) R →ₐ[R] S :=
  MvPolynomial.aeval ![a, s]

private noncomputable def pairVec : Fin 2 → MvPolynomial (Fin 2) R :=
  ![X 1, 0]

private theorem polyCoendWedge_pair (a s : S) :
    polyCoendWedge R S 2 (Finsupp.single (evPair (R := R) a s) (pairVec (R := R))) =
      s • KaehlerDifferential.D R S a := by
  simp [polyCoendWedge, evPair, pairVec, Fin.sum_univ_two]

private theorem dinat_eval_single {M : Type} [AddCommGroup M] [Module R M]
    (κ : ∀ n : ℕ, PolyProfunctor R S n n →ₗ[R] M)
    (hκ : ∀ {n m : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R),
      (κ n).comp (polyMapLeft f) = (κ m).comp (polyMapRight f))
    {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] S) (i₀ : Fin n) (p : MvPolynomial (Fin n) R) :
    κ 2 (Finsupp.single (evPair (φ (X i₀)) (φ p)) pairVec) =
      κ n (Finsupp.single φ (Pi.single i₀ p)) := by
  let h : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin n) R := MvPolynomial.aeval ![X i₀, p]
  have hcomp : φ.comp h = evPair (φ (X i₀)) (φ p) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [h, evPair]
  have hjac : polyJacobian h pairVec = Pi.single i₀ p := by
    funext j
    simp [polyJacobian, pairVec, h, Fin.sum_univ_two, MvPolynomial.pderiv_X, Pi.single_apply,
      eq_comm]
  have hd := congrArg (fun L => L (Finsupp.single φ pairVec)) (hκ h)
  simp only [LinearMap.comp_apply, polyMapLeft, polyMapRight, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single] at hd
  rw [hcomp, hjac] at hd
  exact hd

private theorem polyCoendWedge_universal (M : Type) [AddCommGroup M] [Module R M]
    (κ : ∀ n : ℕ, PolyProfunctor R S n n →ₗ[R] M)
    (hκ : ∀ {n m : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R),
      (κ n).comp (polyMapLeft f) = (κ m).comp (polyMapRight f)) :
    ∃! u : KaehlerDifferential R S →ₗ[R] M,
      ∀ n : ℕ, u.comp (polyCoendWedge R S n) = κ n := by
  let F : S → S → M := fun s a => κ 2 (Finsupp.single (evPair a s) pairVec)
  have hF_add_left : ∀ s₁ s₂ a : S, F (s₁ + s₂) a = F s₁ a + F s₂ a := by
    intro s₁ s₂ a
    let φ : MvPolynomial (Fin 3) R →ₐ[R] S := MvPolynomial.aeval ![a, s₁, s₂]
    have h0 : φ (X 0) = a := by simp [φ]
    have h1 : φ (X 1) = s₁ := by simp [φ]
    have h2 : φ (X 2) = s₂ := by simp [φ]
    have h12 : φ (X 1 + X 2) = s₁ + s₂ := by simp [φ]
    have e1 := dinat_eval_single κ hκ φ 0 (X 1 + X 2)
    have e2 := dinat_eval_single κ hκ φ 0 (X 1)
    have e3 := dinat_eval_single κ hκ φ 0 (X 2)
    rw [h0, h12] at e1
    rw [h0, h1] at e2
    rw [h0, h2] at e3
    change κ 2 (Finsupp.single (evPair a (s₁ + s₂)) pairVec) =
      κ 2 (Finsupp.single (evPair a s₁) pairVec) + κ 2 (Finsupp.single (evPair a s₂) pairVec)
    rw [e1, e2, e3, ← map_add, ← Finsupp.single_add, Pi.single_add]
  have hF_smul_left : ∀ (r : R) (s a : S), F (r • s) a = r • F s a := by
    intro r s a
    let φ : MvPolynomial (Fin 2) R →ₐ[R] S := evPair a s
    have h0 : φ (X 0) = a := by simp [φ, evPair]
    have h1 : φ (X 1) = s := by simp [φ, evPair]
    have hr : φ (r • X 1) = r • s := by simp [φ, evPair]
    have e1 := dinat_eval_single κ hκ φ 0 (r • X 1)
    have e2 := dinat_eval_single κ hκ φ 0 (X 1)
    rw [h0, hr] at e1
    rw [h0, h1] at e2
    change κ 2 (Finsupp.single (evPair a (r • s)) pairVec) =
      r • κ 2 (Finsupp.single (evPair a s) pairVec)
    rw [e1, e2, ← map_smul]
    congr 1
    rw [Finsupp.smul_single]
    congr 1
    funext j
    simp [Pi.single_apply]
  have hF_add_right : ∀ s a b : S, F s (a + b) = F s a + F s b := by
    intro s a b
    let φ : MvPolynomial (Fin 3) R →ₐ[R] S := MvPolynomial.aeval ![a, b, s]
    let f : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
      MvPolynomial.aeval ![X 0 + X 1, X 2]
    have hcomp : φ.comp f = evPair (a + b) s := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [φ, f, evPair]
    have hjac : polyJacobian f pairVec =
        Pi.single (0 : Fin 3) (X 2) + Pi.single (1 : Fin 3) (X 2) := by
      funext j
      fin_cases j <;> simp [polyJacobian, pairVec, f, Fin.sum_univ_two, MvPolynomial.pderiv_X,
        Pi.single_apply]
    have hd := congrArg (fun L => L (Finsupp.single φ pairVec)) (hκ f)
    simp only [LinearMap.comp_apply, polyMapLeft, polyMapRight, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single] at hd
    rw [hcomp, hjac, Finsupp.single_add, map_add] at hd
    have e1 := dinat_eval_single κ hκ φ 0 (X 2)
    have e2 := dinat_eval_single κ hκ φ 1 (X 2)
    simp only [φ, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at e1 e2
    change κ 2 (Finsupp.single (evPair (a + b) s) pairVec) =
      κ 2 (Finsupp.single (evPair a s) pairVec) + κ 2 (Finsupp.single (evPair b s) pairVec)
    rw [hd, ← e1, ← e2]
  have hF_mul_right : ∀ s a b : S, F s (a * b) = F (s * a) b + F (s * b) a := by
    intro s a b
    let φ : MvPolynomial (Fin 3) R →ₐ[R] S := MvPolynomial.aeval ![a, b, s]
    let f : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
      MvPolynomial.aeval ![X 0 * X 1, X 2]
    have hcomp : φ.comp f = evPair (a * b) s := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [φ, f, evPair]
    have hjac : polyJacobian f pairVec =
        Pi.single (0 : Fin 3) (X 2 * X 1) + Pi.single (1 : Fin 3) (X 2 * X 0) := by
      funext j
      fin_cases j
      · simp [polyJacobian, pairVec, f, Fin.sum_univ_two, Derivation.leibniz,
          MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul]
      · simp [polyJacobian, pairVec, f, Fin.sum_univ_two, Derivation.leibniz,
          MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul]
      · simp [polyJacobian, pairVec, f, Fin.sum_univ_two, Derivation.leibniz,
          MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul]
    have hd := congrArg (fun L => L (Finsupp.single φ pairVec)) (hκ f)
    simp only [LinearMap.comp_apply, polyMapLeft, polyMapRight, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single] at hd
    rw [hcomp, hjac, Finsupp.single_add, map_add] at hd
    have e1 := dinat_eval_single κ hκ φ 0 (X 2 * X 1)
    have e2 := dinat_eval_single κ hκ φ 1 (X 2 * X 0)
    simp only [φ, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at e1 e2
    change κ 2 (Finsupp.single (evPair (a * b) s) pairVec) =
      κ 2 (Finsupp.single (evPair b (s * a)) pairVec) +
      κ 2 (Finsupp.single (evPair a (s * b)) pairVec)
    rw [hd, ← e1, ← e2, add_comm]
  have hF_alg : ∀ (s : S) (r : R), F s (algebraMap R S r) = 0 := by
    intro s r
    let φ : MvPolynomial (Fin 1) R →ₐ[R] S := MvPolynomial.aeval ![s]
    let f : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 1) R :=
      MvPolynomial.aeval ![C r, X 0]
    have hcomp : φ.comp f = evPair (algebraMap R S r) s := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [φ, f, evPair]
    have hjac : polyJacobian f pairVec = 0 := by
      funext j
      simp [polyJacobian, pairVec, f, Fin.sum_univ_two]
    have hd := congrArg (fun L => L (Finsupp.single φ pairVec)) (hκ f)
    simp only [LinearMap.comp_apply, polyMapLeft, polyMapRight, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single] at hd
    rw [hcomp, hjac, Finsupp.single_zero, map_zero] at hd
    exact hd
  let g : (S →₀ S) →ₗ[R] M :=
    Finsupp.lsum R fun a =>
      { toFun := fun s => F s a
        map_add' := fun s₁ s₂ => hF_add_left s₁ s₂ a
        map_smul' := fun r s => hF_smul_left r s a }
  have hg_rel' : (coeqRel R S).restrictScalars R ≤ LinearMap.ker g := by
    have hall : ∀ y ∈ coeqRel R S, ∀ t : S, g (t • y) = 0 := by
      intro y hy
      refine Submodule.span_induction ?_
        (fun t => by rw [smul_zero, map_zero])
        (fun u v _ _ hu hv t => by rw [smul_add, map_add, hu t, hv t, add_zero])
        (fun s u _ hu t => by rw [smul_comm, ← mul_smul]; exact hu (s * t)) hy
      rintro z ((⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) | ⟨r, rfl⟩) t
      · simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub, g,
          Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hF_add_right t a b]
        abel
      · simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub, g,
          Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hF_mul_right t a b]
        abel
      · simp only [Finsupp.smul_single, smul_eq_mul, mul_one, g,
          Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
        exact hF_alg t r
    intro x hx
    simpa [one_smul] using hall x hx 1
  let gbar : coeqKaehler R S →ₗ[R] M :=
    Submodule.liftQ ((coeqRel R S).restrictScalars R) g hg_rel'
  let u : KaehlerDifferential R S →ₗ[R] M :=
    gbar.comp ((coeqEquiv R S).symm.toLinearMap.restrictScalars R)
  have hu_smul_D : ∀ s a : S, u (s • KaehlerDifferential.D R S a) = F s a := by
    intro s a
    have hsymm : (coeqEquiv R S).symm (s • KaehlerDifferential.D R S a) =
        Submodule.Quotient.mk (Finsupp.single a s) := by
      apply (coeqEquiv R S).injective
      rw [LinearEquiv.apply_symm_apply]
      have hsingle : Finsupp.single a s = s • Finsupp.single a (1 : S) := by
        simp [Finsupp.smul_single]
      rw [hsingle, Submodule.Quotient.mk_smul, map_smul]
      simp [coeqEquiv, coeqToKaehler, coeqToKaehlerRaw]
    change gbar ((coeqEquiv R S).symm (s • KaehlerDifferential.D R S a)) = F s a
    rw [hsymm]
    change g (Finsupp.single a s) = F s a
    simp only [g, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨u, ?_, ?_⟩
  · intro n
    apply Finsupp.lhom_ext'
    intro φ
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, polyCoendWedge, Finsupp.lsum_single,
      LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    have hv : v = ∑ i : Fin n, Pi.single i (v i) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hfv : Finsupp.single φ v = ∑ i : Fin n, Finsupp.single φ (Pi.single i (v i)) := by
      conv_lhs => rw [hv]
      exact Finsupp.single_finsetSum Finset.univ (fun i : Fin n => Pi.single i (v i)) φ
    rw [hfv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu_smul_D]
    exact dinat_eval_single κ hκ φ i (v i)
  · intro u' hu'
    have hEq : u'.comp ((coeqEquiv R S).toLinearMap.restrictScalars R) =
        u.comp ((coeqEquiv R S).toLinearMap.restrictScalars R) := by
      apply Submodule.linearMap_qext ((coeqRel R S).restrictScalars R)
      apply Finsupp.lhom_ext'
      intro a
      apply LinearMap.ext
      intro s
      have hsingle : Finsupp.single a s = s • Finsupp.single a (1 : S) := by
        simp [Finsupp.smul_single]
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      have hmk : (Submodule.Quotient.mk (Finsupp.single a s) : coeqKaehler R S) =
          s • Submodule.Quotient.mk (Finsupp.single a (1 : S)) := by
        rw [hsingle, Submodule.Quotient.mk_smul]
      change u' ((coeqEquiv R S) (Submodule.Quotient.mk (Finsupp.single a s))) =
        u ((coeqEquiv R S) (Submodule.Quotient.mk (Finsupp.single a s)))
      rw [hmk, map_smul]
      have hD : (coeqEquiv R S) (Submodule.Quotient.mk (Finsupp.single a (1 : S))) =
          KaehlerDifferential.D R S a := by
        simp [coeqEquiv, coeqToKaehler, coeqToKaehlerRaw]
      rw [hD, hu_smul_D, ← polyCoendWedge_pair (R := R) a s]
      have h2 := congrArg (fun L => L (Finsupp.single (evPair a s) pairVec)) (hu' 2)
      exact h2
    apply LinearMap.ext
    intro ω
    have hω := congrArg (fun L => L ((coeqEquiv R S).symm ω)) hEq
    simpa using hω

end PolyProfunctorCoend

section DerEnd

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def kaehlerToEnd : KaehlerDifferential R S →ₗ[S] DerNatTrans R S where
  toFun ω :=
    { app := fun _ _ _ _ _ D => D.liftKaehlerDifferential ω
      naturality := fun {M N} _ _ _ _ _ _ _ _ f D => by
        have hcomp : (f.compDer D).liftKaehlerDifferential =
            f.comp D.liftKaehlerDifferential := by
          apply Derivation.liftKaehlerDifferential_unique
          ext a
          simp
        exact congrArg (fun L => L ω) hcomp }
  map_add' ω₁ ω₂ := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext
    funext M _ _ _ _ D
    exact map_add _ _ _
  map_smul' s ω := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext
    funext M _ _ _ _ D
    exact map_smul _ _ _

private noncomputable def endToKaehler : DerNatTrans R S →ₗ[S] KaehlerDifferential R S where
  toFun η := η.app (KaehlerDifferential R S) (KaehlerDifferential.D R S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def endEquiv : KaehlerDifferential R S ≃ₗ[S] DerNatTrans R S :=
  LinearEquiv.ofLinearMap (kaehlerToEnd R S) (endToKaehler R S)
    (by
      apply LinearMap.ext
      intro η
      have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
        cases x; cases y; cases h; rfl
      apply hext
      funext M _ _ _ _ D
      change D.liftKaehlerDifferential
          (η.app (KaehlerDifferential R S) (KaehlerDifferential.D R S)) = η.app M D
      have hnat := η.naturality D.liftKaehlerDifferential (KaehlerDifferential.D R S)
      rw [← hnat, D.liftKaehlerDifferential_comp])
    (by
      apply LinearMap.ext
      intro ω
      change (KaehlerDifferential.D R S).liftKaehlerDifferential ω = ω
      rw [Derivation.liftKaehlerDifferential_D]
      rfl)

end DerEnd

end OMA.P_mo_360845

theorem OMA.solution : type_of% @OMA.S_mo_360845.main := by
  intro R S _ _ _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨OMA.P_mo_360845.coeqEquiv R S, fun a => ?_⟩
    simp [OMA.P_mo_360845.coeqEquiv, OMA.P_mo_360845.coeqToKaehler,
      OMA.P_mo_360845.coeqToKaehlerRaw]
  · refine ⟨OMA.P_mo_360845.polyMapLeft_id,
      fun f g => OMA.P_mo_360845.polyMapLeft_comp f g,
      OMA.P_mo_360845.polyMapRight_id,
      fun f g => OMA.P_mo_360845.polyMapRight_comp f g,
      fun f g => OMA.P_mo_360845.polyMapLeft_comp_polyMapRight f g,
      fun f => OMA.P_mo_360845.polyCoendWedge_dinatural f,
      fun M _ _ κ hκ => OMA.P_mo_360845.polyCoendWedge_universal M κ hκ⟩
  · refine ⟨OMA.P_mo_360845.endEquiv R S, fun ω M _ _ _ _ D => rfl⟩
