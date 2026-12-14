import OMAStatements.S_mo_211153

/-
Crux. For every commutative integrally closed domain S, every commutative
S-algebra A, every pair of domain S-algebras B and D torsion-free over S with
B finite over S, every surjective S-algebra map p : A → B and every S-algebra
map q : A → D, every s : A with q(s) = 0 and p(s) ≠ 0, every z : A ⊗[S] B,
and every δ : B, suppose that for every a : A one has
(a ⊗ 1) z = (1 ⊗ p(a)) z and that multiplication of (p ⊗ id)(z) gives δ.
Then there exists w : A such that p(w) = δ and q(w) = 0.
-/

open scoped TensorProduct
open Module
open Algebra.TensorProduct (includeLeft includeRight)

private noncomputable def contract {S A B : Type*} [CommRing S] [CommRing A]
    [CommRing B] [Algebra S A] [Algebra S B] (t : B →ₗ[S] S) :
    A ⊗[S] B →ₗ[S] A :=
  (TensorProduct.rid S A).toLinearMap ∘ₗ t.lTensor A

@[simp] private theorem contract_tmul {S A B : Type*} [CommRing S] [CommRing A]
    [CommRing B] [Algebra S A] [Algebra S B] (t : B →ₗ[S] S) (x : A) (y : B) :
    contract t (x ⊗ₜ[S] y) = t y • x := by
  simp [contract]

-- On a balanced tensor the field trace agrees with multiplication.
private theorem trace_contraction {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (z : L ⊗[K] L)
    (hz : ∀ a : L, includeLeft (S := K) a * z = includeRight a * z) :
    contract (Algebra.trace K L) z = Algebra.TensorProduct.lmul' K z := by
  classical
  let b := Module.finBasis K L
  let c := fun i => contract (A := L) (b.coord i)
  have h₁ (w : L ⊗[K] L) :
      contract (Algebra.trace K L) w = ∑ i, c i (includeRight (b i) * w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' =>
      simp only [contract_tmul, c, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Finset.sum_smul]
      congr 1
      funext i
      rw [Algebra.leftMulMatrix_apply]
      simp [Module.Basis.coord_apply, LinearMap.toMatrix_apply, mul_comm]
    | add x y hx hy => simp [mul_add, hx, hy, Finset.sum_add_distrib]
  have h₂ (w : L ⊗[K] L) :
      Algebra.TensorProduct.lmul' K w = ∑ i, c i (includeLeft (S := K) (b i) * w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' =>
      simp only [Algebra.TensorProduct.lmul'_apply_tmul, c,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, contract_tmul, mul_comm a a', ← smul_mul_assoc, ← Finset.sum_mul,
        Module.Basis.coord_apply, Module.Basis.sum_repr]
    | add x y hx hy => simp [mul_add, hx, hy, Finset.sum_add_distrib]
  rw [h₁, h₂]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i) (hz (b i)).symm

private noncomputable def tensorIntoField {S K A B L M : Type*}
    [CommRing S] [Field K] [Algebra S K] [CommRing A] [CommRing B]
    [Field L] [Field M] [Algebra S A] [Algebra S B] [Algebra K L] [Algebra K M]
    [Algebra S L] [Algebra S M] [IsScalarTower S K L] [IsScalarTower S K M]
    (a : A →ₐ[S] L) (b : B →ₐ[S] M) : A ⊗[S] B →ₐ[S] L ⊗[K] M :=
  (Algebra.TensorProduct.mapOfCompatibleSMul K S S L M).comp
    (Algebra.TensorProduct.map a b)

@[simp] private theorem tensorIntoField_tmul {S K A B L M : Type*}
    [CommRing S] [Field K] [Algebra S K] [CommRing A] [CommRing B]
    [Field L] [Field M] [Algebra S A] [Algebra S B] [Algebra K L] [Algebra K M]
    [Algebra S L] [Algebra S M] [IsScalarTower S K L] [IsScalarTower S K M]
    (a : A →ₐ[S] L) (b : B →ₐ[S] M) (x : A) (y : B) :
    tensorIntoField (K := K) a b (x ⊗ₜ[S] y) = a x ⊗ₜ[K] b y := rfl

private theorem contract_tensorIntoField {S K A B L M : Type*}
    [CommRing S] [Field K] [Algebra S K] [CommRing A] [CommRing B]
    [Field L] [Field M] [Algebra S A] [Algebra S B] [Algebra K L] [Algebra K M]
    [Algebra S L] [Algebra S M] [IsScalarTower S K L] [IsScalarTower S K M]
    (a : A →ₐ[S] L) (b : B →ₐ[S] M)
    (t : B →ₗ[S] S) (t' : M →ₗ[K] K)
    (ht : ∀ y, algebraMap S K (t y) = t' (b y)) (z : A ⊗[S] B) :
    a (contract t z) = contract t' (tensorIntoField a b z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.smul_def, ← ht, ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp [hx, hy]

private theorem fraction_finite {S B : Type*} [CommRing S] [IsDomain S]
    [CommRing B] [IsDomain B] [Algebra S B] [Module.IsTorsionFree S B] [Module.Finite S B] :
    letI : Algebra (FractionRing S) (FractionRing B) := FractionRing.liftAlgebra S _
    FiniteDimensional (FractionRing S) (FractionRing B) := by
  letI : Algebra (FractionRing S) (FractionRing B) := FractionRing.liftAlgebra S _
  letI := FractionRing.isScalarTower_liftAlgebra S (FractionRing B)
  have hle : Algebra.algebraMapSubmonoid B (nonZeroDivisors S) ≤ nonZeroDivisors B :=
    map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective S B) le_rfl
  have hdvd : ∀ b ∈ nonZeroDivisors B,
      ∃ s ∈ Algebra.algebraMapSubmonoid B (nonZeroDivisors S), b ∣ s := by
    intro b hb
    obtain ⟨c, s, hs, he⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul S (1 : B)
      (nonZeroDivisors.coe_ne_zero ⟨b, hb⟩)
    exact ⟨algebraMap S B s, ⟨s, mem_nonZeroDivisors_of_ne_zero hs, rfl⟩,
      c, by simpa [Algebra.smul_def, mul_comm] using he⟩
  letI : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors S))
      (FractionRing B) := (IsLocalization.iff_of_le_of_exists_dvd _ _ hle hdvd).mpr inferInstance
  exact Module.Finite.of_isLocalization S B (nonZeroDivisors S)

private theorem trace_split {S A B D : Type*} [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [CommRing A] [CommRing B] [CommRing D]
    [IsDomain B] [IsDomain D] [Algebra S A] [Algebra S B] [Algebra S D]
    [Module.IsTorsionFree S B] [Module.IsTorsionFree S D] [Module.Finite S B]
    (p : A →ₐ[S] B) (q₀ : A →ₐ[S] D) (hp : Function.Surjective p)
    (s : A) (hsQ : q₀ s = 0) (hsP : p s ≠ 0)
    (z : A ⊗[S] B) (δ : B)
    (hz : ∀ a : A, includeLeft (S := S) a * z = includeRight (p a) * z)
    (hδ : Algebra.TensorProduct.lmul' S
      (Algebra.TensorProduct.map p (AlgHom.id S B) z) = δ) :
    ∃ w : A, p w = δ ∧ q₀ w = 0 := by
  let K := FractionRing S
  let L := FractionRing B
  let M := FractionRing D
  letI : Algebra K L := FractionRing.liftAlgebra S L
  letI : Algebra K M := FractionRing.liftAlgebra S M
  letI : IsScalarTower S K L := FractionRing.isScalarTower_liftAlgebra S L
  letI : IsScalarTower S K M := FractionRing.isScalarTower_liftAlgebra S M
  letI : FiniteDimensional K L := fraction_finite (S := S) (B := B)
  let b : B →ₐ[S] L := IsScalarTower.toAlgHom S B L
  let a : A →ₐ[S] L := b.comp p
  let q : A →ₐ[S] M := (IsScalarTower.toAlgHom S D M).comp q₀
  let liftTrace : B →ₗ[S] K := (Algebra.trace K L).restrictScalars S ∘ₗ b.toLinearMap
  have hint (x : B) : IsIntegral S (liftTrace x) :=
    Algebra.isIntegral_trace ((Algebra.IsIntegral.isIntegral (R := S) x).map b)
  let t : B →ₗ[S] S :=
    (IsIntegralClosure.equiv S (integralClosure S K) K S).toLinearMap.comp
      (liftTrace.codRestrict (Subalgebra.toSubmodule (integralClosure S K)) hint)
  have ht (x : B) : algebraMap S K (t x) = Algebra.trace K L (b x) :=
    IsIntegralClosure.algebraMap_equiv S (integralClosure S K) K S _
  let u : L ⊗[K] L := tensorIntoField a b z
  let v : M ⊗[K] L := tensorIntoField q b z
  have hb (x : B) : includeLeft (S := K) (b x) * u = includeRight (b x) * u := by
    obtain ⟨y, rfl⟩ := hp x
    have hy := congrArg (tensorIntoField (K := K) a b) (hz y)
    simpa only [map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, tensorIntoField_tmul, map_one, a, AlgHom.comp_apply] using hy
  have hu (x : L) : includeLeft (S := K) x * u = includeRight x * u := by
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective B x
    change includeLeft (S := K) (b c / b d) * u = includeRight (b c / b d) * u
    let fl : L →ₐ[K] L ⊗[K] L := includeLeft
    let fr : L →ₐ[K] L ⊗[K] L := includeRight
    have hd' : b d ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero ⟨d, hd⟩ (IsFractionRing.injective B L (by simpa [b] using h))
    have hunit : IsUnit (fl (b d) * fr (b d)) :=
      ((IsUnit.mk0 _ hd').map fl).mul ((IsUnit.mk0 _ hd').map fr)
    apply hunit.mul_right_inj.mp
    change fl (b d) * fr (b d) * (fl (b c / b d) * u) =
      fl (b d) * fr (b d) * (fr (b c / b d) * u)
    calc
      _ = fl (b c) * (fr (b d) * u) := by
        rw [show fl (b d) * fr (b d) * (fl (b c / b d) * u) =
          (fl (b d) * fl (b c / b d)) * (fr (b d) * u) by ring,
          ← map_mul, mul_div_cancel₀ _ hd']
      _ = fr (b c) * (fl (b d) * u) := by
        rw [← hb d, ← mul_assoc, mul_comm (fl (b c)), mul_assoc, hb c]
        ring
      _ = _ := by
        rw [show fl (b d) * fr (b d) * (fr (b c / b d) * u) =
          (fr (b d) * fr (b c / b d)) * (fl (b d) * u) by ring,
          ← map_mul, mul_div_cancel₀ _ hd']
  have hv : v = 0 := by
    have h := congrArg (tensorIntoField (K := K) q b) (hz s)
    have hqs : q s = 0 := by
      change algebraMap D M (q₀ s) = 0
      rw [hsQ, map_zero]
    have hps : b (p s) ≠ 0 := fun he =>
      hsP (IsFractionRing.injective B L (by simpa [b] using he))
    simp only [map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, tensorIntoField_tmul, map_one,
      hqs, TensorProduct.zero_tmul, zero_mul] at h
    have hi := (IsUnit.mk0 _ hps).map
      (includeRight (R := K) (A := M) (B := L))
    exact hi.mul_right_eq_zero.mp h.symm
  have hm (w : A ⊗[S] B) :
      Algebra.TensorProduct.lmul' K (tensorIntoField (K := K) a b w) =
        b (Algebra.TensorProduct.lmul' S
          (Algebra.TensorProduct.map p (AlgHom.id S B) w)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [a]
    | add x y hx hy => simp [hx, hy]
  let w : A := contract t z
  refine ⟨w, ?_, ?_⟩
  · apply IsFractionRing.injective B L
    change a w = b δ
    rw [contract_tensorIntoField a b t (Algebra.trace K L) ht z,
      trace_contraction u hu, hm, hδ]
  · apply IsFractionRing.injective D M
    change q w = algebraMap D M 0
    rw [contract_tensorIntoField q b t (Algebra.trace K L) ht z,
      show tensorIntoField (K := K) q b z = 0 from hv, map_zero, map_zero]

open MvPolynomial Matrix

-- Divided differences restrict to partial derivatives on the diagonal.
private theorem polynomial_difference {k T U σ : Type*} [CommRing k] [CommRing T]
    [CommRing U] [Fintype σ] [DecidableEq σ]
    (a b : MvPolynomial σ k →+* T) (μ : T →+* U)
    (hc : ∀ c : k, a (C c) = b (C c)) (h : μ.comp a = μ.comp b) (p : MvPolynomial σ k) :
    ∃ v : σ → T, a p - b p = ∑ j, v j * (a (X j) - b (X j)) ∧
      ∀ j, μ (v j) = μ (a (pderiv j p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, ?_⟩
    · simp [hc]
    · simp
  | add p q hp hq =>
    obtain ⟨v, hv, hμv⟩ := hp
    obtain ⟨w, hw, hμw⟩ := hq
    refine ⟨v + w, ?_, ?_⟩
    · simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hv, ← hw]
      abel
    · intro j
      simp [hμv, hμw]
  | mul_X p i hp =>
    obtain ⟨v, hv, hμv⟩ := hp
    refine ⟨fun j => v j * a (X i) + if i = j then b p else 0, ?_, ?_⟩
    · simp only [map_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [show (∑ j, v j * a (X i) * (a (X j) - b (X j))) =
        (∑ j, v j * (a (X j) - b (X j))) * a (X i) by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring), ← hv]
      ring
    · intro j
      have hp' : μ (a p) = μ (b p) := DFunLike.congr_fun h p
      by_cases hij : i = j
      · subst j
        simp [MvPolynomial.pderiv_mul, hμv, hp', add_comm, mul_comm]
      · simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, hij, Ne.symm hij, hμv, mul_comm]

open MvPolynomial

private theorem integral_dim_le {R B : Type*} [CommRing R] [CommRing B]
    (f : R →+* B) (hf : f.IsIntegral) : ringKrullDim B ≤ ringKrullDim R := by
  letI : Algebra R B := f.toAlgebra
  letI : Algebra.IsIntegral R B := ⟨hf⟩
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
    (fun a _ h => @Ideal.IsIntegral.comap_lt_comap R _ B _ _ _ _ _ a.isPrime h)

private theorem integral_dim_eq {R B : Type*} [CommRing R] [CommRing B]
    (f : R →+* B) (hf : f.IsIntegral) (hi : Function.Injective f) :
    ringKrullDim B = ringKrullDim R := by
  refine le_antisymm (integral_dim_le f hf) ?_
  letI : Algebra R B := f.toAlgebra
  letI : Algebra.IsIntegral R B := ⟨hf⟩
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum B)
  unfold Order.krullDim
  apply iSup_le
  intro l
  obtain ⟨P, hP⟩ := hf.comap_surjective hi l.head
  haveI : P.asIdeal.LiesOver l.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hP).symm⟩
  obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  calc
    (l.length : WithBot ℕ∞) = (L.length : WithBot ℕ∞) := by rw [hL]
    _ ≤ _ := le_iSup (fun L : LTSeries (PrimeSpectrum B) => (L.length : WithBot ℕ∞)) L

private theorem dim_mv {k : Type*} [Field k] (d : ℕ) :
    ringKrullDim (MvPolynomial (Fin d) k) = d := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin]

private theorem integral_inj_of_dim {k B : Type*} [Field k] [CommRing B] {d : ℕ}
    (f : MvPolynomial (Fin d) k →+* B) (hf : f.IsIntegral) (hd : ringKrullDim B = d) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra hn
  let J : Ideal (MvPolynomial (Fin d) k) := Ideal.span {x}
  have hJ : J ≤ RingHom.ker f := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  let f' := Ideal.Quotient.lift J f hJ
  have hfac : f'.comp (Ideal.Quotient.mk J) = f := rfl
  have hfi := RingHom.IsIntegral.tower_top (Ideal.Quotient.mk J) f' (hfac.symm ▸ hf)
  have h := (add_le_add_left (integral_dim_le f' hfi) 1).trans
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hn))
  rw [hd, dim_mv] at h
  exact (not_le_of_gt (show (d : WithBot ℕ∞) < (d : WithBot ℕ∞) + 1 by exact_mod_cast Nat.lt_succ_self d)) h

private theorem normalization {k : Type*} [Field k] {n d : ℕ}
    (P Q : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] [Q.IsPrime]
    (hP : ringKrullDim (MvPolynomial (Fin n) k ⧸ P) = d)
    (hQ : ringKrullDim (MvPolynomial (Fin n) k ⧸ Q) = d) :
    d ≤ n ∧ ∃ y : Fin d → MvPolynomial (Fin n) k,
      ((Ideal.Quotient.mkₐ k (P ⊓ Q)).comp (aeval y)).IsIntegral := by
  classical
  have hnt : P ⊓ Q ≠ ⊤ := fun h =>
    Ideal.IsPrime.ne_top' (top_le_iff.mp (h ▸ (inf_le_left : P ⊓ Q ≤ P)))
  obtain ⟨s, hs, g, hgi, hgf⟩ := exists_integral_inj_algHom_of_quotient (P ⊓ Q) hnt
  let p := Ideal.Quotient.factorₐ k (inf_le_left : P ⊓ Q ≤ P)
  let q := Ideal.Quotient.factorₐ k (inf_le_right : P ⊓ Q ≤ Q)
  have hp : p.IsIntegral := RingHom.isIntegral_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_left)
  have hq : q.IsIntegral := RingHom.isIntegral_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_right)
  have hbranch : Function.Injective (p.comp g) ∨ Function.Injective (q.comp g) := by
    by_contra! h
    have ⟨a, ha⟩ := not_forall.mp (fun h' => h.1 ((injective_iff_map_eq_zero _).mpr h'))
    have ⟨b, hb⟩ := not_forall.mp (fun h' => h.2 ((injective_iff_map_eq_zero _).mpr h'))
    have ha' : p (g a) = 0 ∧ a ≠ 0 := _root_.not_imp.mp ha
    have hb' : q (g b) = 0 ∧ b ≠ 0 := _root_.not_imp.mp hb
    have hzero : g (a*b) = 0 := by
      obtain ⟨a', ea⟩ := Ideal.Quotient.mk_surjective (g a)
      obtain ⟨b', eb⟩ := Ideal.Quotient.mk_surjective (g b)
      have haP : a' ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [p, ← ea] using ha'.1)
      have hbQ : b' ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [q, ← eb] using hb'.1)
      rw [map_mul, ← ea, ← eb, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ⟨P.mul_mem_right b' haP, Q.mul_mem_left a' hbQ⟩
    exact mul_ne_zero ha'.2 hb'.2 (hgi (hzero.trans (map_zero g).symm))
  have he : (s : WithBot ℕ∞) = d := by
    rcases hbranch with h | h
    · have he := integral_dim_eq (p.comp g).toRingHom (RingHom.IsIntegral.trans g.toRingHom p.toRingHom hgf hp) h
      rwa [hP, dim_mv, eq_comm] at he
    · have he := integral_dim_eq (q.comp g).toRingHom (RingHom.IsIntegral.trans g.toRingHom q.toRingHom hgf hq) h
      rwa [hQ, dim_mv, eq_comm] at he
  have he' : s = d := by exact_mod_cast he
  subst s
  choose y hy using fun i => Ideal.Quotient.mk_surjective (g (X i))
  refine ⟨hs, y, ?_⟩
  have eg : (Ideal.Quotient.mkₐ k (P ⊓ Q)).comp (aeval y) = g := by
    ext i
    simpa using hy i
  rwa [eg]

private theorem trace_jacobian {k S A B D σ ι : Type*} [CommRing k]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [CommRing A] [CommRing B] [CommRing D] [IsDomain B] [IsDomain D]
    [Algebra S A] [Algebra S B] [Algebra S D]
    [Module.IsTorsionFree S B] [Module.IsTorsionFree S D] [Module.Finite S B]
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (a₀ : MvPolynomial σ k →+* A) (ha₀ : Function.Surjective a₀)
    (p : A →ₐ[S] B) (hp : Function.Surjective p) (q : A →ₐ[S] D)
    (s : A) (hsP : p s ≠ 0) (hsQ : q s = 0)
    (f : ι → MvPolynomial σ k) (e : ι ≃ σ)
    (hconst : ∀ c : k, includeLeft (R := S) (S := S) (a₀ (C c)) = includeRight (R := S) (A := A) (p (a₀ (C c))))
    (hf : ∀ i, includeLeft (R := S) (S := S) (a₀ (f i)) = includeRight (R := S) (A := A) (p (a₀ (f i)))) :
    ∃ w : A, p w = p (a₀ (Matrix.of fun i j => pderiv (e j) (f i)).det) ∧ q w = 0 := by
  classical
  let T := A ⊗[S] B
  let l : A →ₐ[S] T := includeLeft
  let r : B →ₐ[S] T := includeRight
  let μ₀ : T →ₐ[S] B := (Algebra.TensorProduct.lmul' S).comp
    (Algebra.TensorProduct.map p (AlgHom.id S B))
  let a : MvPolynomial σ k →+* T := l.toRingHom.comp a₀
  let b : MvPolynomial σ k →+* T := (r.comp p).toRingHom.comp a₀
  let μ := μ₀.toRingHom
  have hμa (u : MvPolynomial σ k) : μ (a u) = p (a₀ u) := by
    change Algebra.TensorProduct.lmul' S
      (Algebra.TensorProduct.map p (AlgHom.id S B) (a₀ u ⊗ₜ[S] (1 : B))) = _
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    simp
  have hμb (u : MvPolynomial σ k) : μ (b u) = p (a₀ u) := by
    change Algebra.TensorProduct.lmul' S
      (Algebra.TensorProduct.map p (AlgHom.id S B) ((1 : A) ⊗ₜ[S] p (a₀ u))) = _
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    simp
  have heq : μ.comp a = μ.comp b := RingHom.ext fun x => (hμa x).trans (hμb x).symm
  choose v hv hμv using fun i => polynomial_difference a b μ hconst heq (f i)
  let V : Matrix ι ι T := Matrix.of fun i j => v i (e j)
  let x : ι → T := fun j => a (X (e j)) - b (X (e j))
  have hV : V *ᵥ x = 0 := by
    funext i
    change (∑ j, v i (e j) * (a (X (e j)) - b (X (e j)))) = 0
    calc
      _ = ∑ j, v i j * (a (X j) - b (X j)) :=
        e.sum_comp (fun j => v i j * (a (X j) - b (X j)))
      _ = _ := (hv i).symm.trans (sub_eq_zero.mpr (hf i))
  have hx (j : ι) : V.det * x j = 0 := by
    have he : V.adjugate *ᵥ (V *ᵥ x) = 0 := by rw [hV, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    exact congrFun he j
  have hbalance (u : MvPolynomial σ k) : a u * V.det = b u * V.det := by
    induction u using MvPolynomial.induction_on with
    | C c =>
      exact congrArg (· * V.det) (hconst c)
    | add u w hu hw => simp only [map_add, add_mul, hu, hw]
    | mul_X u i hu =>
      have hxi : a (X i) * V.det = b (X i) * V.det := by
        have he := hx (e.symm i)
        simp only [x, Equiv.apply_symm_apply, mul_sub, sub_eq_zero] at he
        simpa only [mul_comm V.det] using he
      simp only [map_mul, mul_assoc, hxi]
      rw [← mul_assoc, mul_comm (a u), mul_assoc, hu]
      ring
  let J : Matrix ι ι (MvPolynomial σ k) :=
    Matrix.of fun i j => pderiv (e j) (f i)
  have hdiag : μ₀ V.det = p (a₀ J.det) := by
    change μ V.det = (p.toRingHom.comp a₀) J.det
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    exact (hμv i (e j)).trans (hμa _)
  exact trace_split p q hp s hsQ hsP V.det (p (a₀ J.det))
    (fun a' => by
      obtain ⟨u, rfl⟩ := ha₀ a'
      exact hbalance u) hdiag

private abbrev AffinePolynomialRing (k : Type*) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

set_option maxHeartbeats 400000 in
private theorem normalized_det {k ι : Type*} [Field k] {n d : ℕ}
    [Fintype ι] [DecidableEq ι]
    (P Q : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] [Q.IsPrime]
    (hP : ringKrullDim (MvPolynomial (Fin n) k ⧸ P) = d)
    (hQ : ringKrullDim (MvPolynomial (Fin n) k ⧸ Q) = d)
    (s : MvPolynomial (Fin n) k) (hsP : s ∉ P) (hsQ : s ∈ Q)
    (f : ι → MvPolynomial (Fin n) k) (hf : ∀ i, f i ∈ P ⊓ Q)
    (y : Fin d → MvPolynomial (Fin n) k)
    (hy : ((Ideal.Quotient.mkₐ k (P ⊓ Q)).comp (aeval y)).IsIntegral)
    (e : ι ⊕ Fin d ≃ Fin n) :
    (Matrix.of fun (i j : ι ⊕ Fin d) =>
      pderiv (e j) (Sum.elim f y i)).det ∈ P ⊔ Q := by
  classical
  let a₀ : (AffinePolynomialRing k n) →ₐ[k] (AffinePolynomialRing k n ⧸ (P ⊓ Q)) := Ideal.Quotient.mkₐ k (P ⊓ Q)
  let p₀ : (AffinePolynomialRing k n ⧸ (P ⊓ Q)) →ₐ[k] (AffinePolynomialRing k n ⧸ P) := Ideal.Quotient.factorₐ k inf_le_left
  let q₀ : (AffinePolynomialRing k n ⧸ (P ⊓ Q)) →ₐ[k] (AffinePolynomialRing k n ⧸ Q) := Ideal.Quotient.factorₐ k inf_le_right
  let g : (AffinePolynomialRing k d) →ₐ[k] (AffinePolynomialRing k n ⧸ (P ⊓ Q)) := a₀.comp (aeval y)
  let gB : (AffinePolynomialRing k d) →ₐ[k] (AffinePolynomialRing k n ⧸ P) := p₀.comp g
  let gD : (AffinePolynomialRing k d) →ₐ[k] (AffinePolynomialRing k n ⧸ Q) := q₀.comp g
  have hp₀ : Function.Surjective p₀ := Ideal.Quotient.factor_surjective inf_le_left
  have hq₀ : Function.Surjective q₀ := Ideal.Quotient.factor_surjective inf_le_right
  have hgB : gB.toRingHom.IsIntegral := RingHom.IsIntegral.trans _ _
    hy (RingHom.isIntegral_of_surjective p₀.toRingHom hp₀)
  have hgD : gD.toRingHom.IsIntegral := RingHom.IsIntegral.trans _ _
    hy (RingHom.isIntegral_of_surjective q₀.toRingHom hq₀)
  letI : Algebra (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ (P ⊓ Q)) := g.toRingHom.toAlgebra
  letI : Algebra (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ P) := gB.toRingHom.toAlgebra
  letI : Algebra (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ Q) := gD.toRingHom.toAlgebra
  letI : Module (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ (P ⊓ Q)) := Algebra.toModule
  letI : Module (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ P) := Algebra.toModule
  letI : Module (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ Q) := Algebra.toModule
  letI : Module.IsTorsionFree (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ P) := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (integral_inj_of_dim gB.toRingHom hgB hP)
  letI : Module.IsTorsionFree (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (integral_inj_of_dim gD.toRingHom hgD hQ)
  have hft : (algebraMap k (AffinePolynomialRing k n ⧸ P)).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have hcomp : algebraMap k (AffinePolynomialRing k n ⧸ P) = gB.toRingHom.comp (algebraMap k (AffinePolynomialRing k d)) :=
    RingHom.ext fun x => (gB.commutes x).symm
  have hgBft : gB.toRingHom.FiniteType := RingHom.FiniteType.of_comp_finiteType (hcomp ▸ hft)
  letI : Module.Finite (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ P) :=
    RingHom.finite_algebraMap.mp (hgB.to_finite hgBft)
  let p : (AffinePolynomialRing k n ⧸ (P ⊓ Q)) →ₐ[(AffinePolynomialRing k d)] (AffinePolynomialRing k n ⧸ P) := ⟨p₀.toRingHom, fun _ => rfl⟩
  let q : (AffinePolynomialRing k n ⧸ (P ⊓ Q)) →ₐ[(AffinePolynomialRing k d)] (AffinePolynomialRing k n ⧸ Q) := ⟨q₀.toRingHom, fun _ => rfl⟩
  have hps : p (a₀ s) ≠ 0 := fun h => hsP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hqs : q (a₀ s) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsQ
  let l : (AffinePolynomialRing k n ⧸ (P ⊓ Q)) →ₐ[AffinePolynomialRing k d]
      ((AffinePolynomialRing k n ⧸ (P ⊓ Q)) ⊗[AffinePolynomialRing k d] (AffinePolynomialRing k n ⧸ P)) := includeLeft
  let r : (AffinePolynomialRing k n ⧸ P) →ₐ[AffinePolynomialRing k d]
      ((AffinePolynomialRing k n ⧸ (P ⊓ Q)) ⊗[AffinePolynomialRing k d] (AffinePolynomialRing k n ⧸ P)) := includeRight
  have hbase (x : AffinePolynomialRing k d) :
      l (algebraMap (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ (P ⊓ Q)) x) =
        r (p (algebraMap (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ (P ⊓ Q)) x)) := by
    rw [p.commutes, l.commutes, r.commutes]
  have hconst (c : k) : l (a₀ (C c)) = r (p (a₀ (C c))) := by
    have he : algebraMap (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ (P ⊓ Q)) (C c) = a₀ (C c) := by
      change g (C c) = a₀ (C c)
      simp [g]
    rw [← he]
    exact hbase (C c)
  have hrows (i : ι ⊕ Fin d) :
      l (a₀ (Sum.elim f y i)) = r (p (a₀ (Sum.elim f y i))) := by
    cases i with
    | inl i =>
      have hz : a₀ (f i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hf i)
      change l (a₀ (f i)) = r (p (a₀ (f i)))
      simp [hz]
    | inr i =>
      change l (a₀ (y i)) = r (p (a₀ (y i)))
      have he : algebraMap (AffinePolynomialRing k d) (AffinePolynomialRing k n ⧸ (P ⊓ Q)) (X i) = a₀ (y i) := by
        change g (X i) = a₀ (y i)
        simp [g]
      rw [← he]
      exact hbase (X i)
  let J : Matrix (ι ⊕ Fin d) (ι ⊕ Fin d) (AffinePolynomialRing k n) :=
    Matrix.of fun i j => pderiv (e j) (Sum.elim f y i)
  obtain ⟨w, hwP, hwQ⟩ :=
    trace_jacobian a₀.toRingHom Ideal.Quotient.mk_surjective p hp₀ q
      (a₀ s) hps hqs (Sum.elim f y) e hconst hrows
  obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
  have hwQ' : w' ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hwQ
  have hdiff : J.det - w' ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mk P (J.det - w') = 0
    have he : Ideal.Quotient.mk P w' = Ideal.Quotient.mk P J.det := hwP
    rw [map_sub, he, sub_self]
  exact sub_add_cancel J.det w' ▸ Ideal.add_mem _ ((le_sup_left : P ≤ P ⊔ Q) hdiff) ((le_sup_right : Q ≤ P ⊔ Q) hwQ')

open MvPolynomial
open scoped Polynomial

-- A sufficiently high power preserves integrality after replacing one parameter.
private theorem perturb {k B ι : Type*} [Field k] [CommRing B] [Nontrivial B]
    [Algebra k B] [DecidableEq ι] (y : ι → B) (hy : (aeval (R := k) y).IsIntegral)
    (j : ι) (x : B) : ∃ N : ℕ, ∀ c : k, c ≠ 0 →
      (aeval (R := k) (Function.update y j (x + c • y j ^ N))).IsIntegral := by
  classical
  let S := MvPolynomial ι k
  let g : S →ₐ[k] B := aeval y
  let D := Algebra.adjoin k (y '' {i | i ≠ j})
  let dy (i : ι) (hi : i ≠ j) : D := ⟨y i, Algebra.subset_adjoin ⟨i, hi, rfl⟩⟩
  let a : S →ₐ[k] D[X] :=
    aeval fun i => if hi : i = j then Polynomial.X else Polynomial.C (dy i hi)
  obtain ⟨P, hmonic, hPx⟩ := hy x
  let p (i : ℕ) : D[X] := a (P.coeff i)
  let m := P.natDegree
  let N := (Finset.range m).sup (fun i => (p i).natDegree) + 1
  have hN : 0 < N := Nat.zero_lt_succ _
  have hdegree (i : ℕ) (hi : i < m) : (p i).natDegree < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_range.mpr hi))
  refine ⟨N, fun c hc => ?_⟩
  let z := x + c • y j ^ N
  let y' := Function.update y j z
  let g' : S →ₐ[k] B := aeval y'
  let E := g'.range
  have hz : z ∈ E := by
    refine ⟨X j, ?_⟩
    change aeval y' (X j) = z
    rw [aeval_X]
    exact Function.update_self j z y
  have hDE : D ≤ E := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨X i, ?_⟩
    change aeval y' (X i) = y i
    rw [aeval_X]
    exact Function.update_of_ne hi _ _
  let ιDE : D →ₐ[k] E := Subalgebra.inclusion hDE
  let zE : E := ⟨z, hz⟩
  let cE : E := algebraMap k E c
  have hunit : IsUnit (-cE) := ((IsUnit.mk0 c hc).map (algebraMap k E)).neg
  let U : E[X] := Polynomial.C zE + Polynomial.C (-cE) * Polynomial.X ^ N
  have hlt : (Polynomial.C zE).degree < (Polynomial.C (-cE) * Polynomial.X ^ N).degree := by
    apply lt_of_le_of_lt Polynomial.degree_C_le
    rw [Polynomial.degree_C_mul_X_pow _ hunit.ne_zero]
    exact_mod_cast hN
  have hlU : U.leadingCoeff = -cE := by
    rw [Polynomial.leadingCoeff_add_of_degree_lt hlt, Polynomial.leadingCoeff_C_mul_X_pow]
  have hnU : U.natDegree = N := by
    exact (Polynomial.natDegree_add_eq_right_of_degree_lt hlt).trans
      (Polynomial.natDegree_C_mul_X_pow N _ hunit.ne_zero)
  let L : E[X] := U ^ m
  have hL : IsUnit L.leadingCoeff := by
    rw [Polynomial.leadingCoeff_pow' (by rw [hlU]; exact (hunit.pow m).ne_zero), hlU]
    exact hunit.pow m
  have hnL : L.natDegree = m * N := by
    rw [Polynomial.natDegree_pow' (by rw [hlU]; exact (hunit.pow m).ne_zero), hnU]
  let term (i : ℕ) := (p i).map ιDE.toRingHom * U ^ i
  let V := ∑ i ∈ Finset.range m, term i
  have hV : V.degree < L.degree := by
    apply (Polynomial.degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (Ne.bot_lt (Polynomial.degree_ne_bot.mpr
      (Polynomial.leadingCoeff_ne_zero.mp hL.ne_zero)))).mpr
    intro i hi
    have hx : (term i).natDegree ≤ (p i).natDegree + i * N := by
      apply Polynomial.natDegree_mul_le.trans
      exact Nat.add_le_add Polynomial.natDegree_map_le (by
        simpa [hnU, mul_comm] using (Polynomial.natDegree_pow_le (p := U) (n := i)))
    apply Polynomial.degree_lt_degree
    rw [hnL]
    have hi' := Finset.mem_range.mp hi
    have h1 := hdegree i hi'
    have h2 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hi')
    rw [Nat.succ_mul] at h2
    omega
  have hLV : IsUnit (V + L).leadingCoeff := by
    rwa [Polynomial.leadingCoeff_add_of_degree_lt hV]
  let ev : E[X] →ₐ[E] B := Polynomial.aeval (y j)
  have heU : ev U = x := by
    change ev (Polynomial.C zE + Polynomial.C (-cE) * Polynomial.X ^ N) = x
    simp [ev, zE, cE, z, Algebra.smul_def]
  let eD : D[X] →ₐ[k] B :=
    (ev.restrictScalars k).comp (Polynomial.mapAlgHom ιDE)
  have ea : eD.comp a = g := by
    ext i
    by_cases hi : i = j
    · subst i
      simp [a, eD, ev, g]
    · simp [a, eD, ev, g, hi, dy, ιDE]
  have het (i : ℕ) : ev (term i) = g (P.coeff i) * x ^ i := by
    change ev ((p i).map ιDE.toRingHom * U ^ i) = _
    rw [map_mul, map_pow, heU]
    exact congrArg (fun b => b * x ^ i) (DFunLike.congr_fun ea (P.coeff i))
  have heq : ev (V + L) = 0 := by
    change ev (V + U ^ m) = _
    simp only [V, map_add, map_sum, map_pow, heU, het]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hPx
    simpa [m, hmonic.coeff_natDegree, g] using hPx
  have hj : IsIntegral E (y j) := by
    refine ⟨hLV.unit⁻¹.val • (V + L),
      Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hLV, ?_⟩
    change ev _ = 0
    rw [map_smul, heq, smul_zero]
  let C := integralClosure E B
  have hyi (i : ι) : y i ∈ C := by
    by_cases hi : i = j
    · subst i
      exact hj
    · exact (algebraMap E B).isIntegralElem_map (x := ιDE (dy i hi))
  let u : S →ₐ[k] C := aeval fun i => ⟨y i, hyi i⟩
  let v : C →ₐ[k] B := C.val.restrictScalars k
  have huv : v.comp u = g := by ext i; simp [g, u, v]
  have hv : v.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top u.toRingHom v.toRingHom
    change (v.comp u).IsIntegral
    rw [huv]
    exact hy
  letI : Algebra.IsIntegral C B := ⟨hv⟩
  letI : Algebra.IsIntegral E B := Algebra.IsIntegral.trans C
  let gf : S →ₐ[k] E := g'.codRestrict E (fun x => ⟨x, rfl⟩)
  have hgf : Function.Surjective gf := by
    rintro ⟨b, x, rfl⟩
    exact ⟨x, rfl⟩
  exact RingHom.IsIntegral.trans gf.toRingHom (algebraMap E B)
    (RingHom.isIntegral_of_surjective _ hgf) Algebra.IsIntegral.isIntegral

private theorem minor_mem {k : Type*} [Field k] [Infinite k] {n d : ℕ}
    (P Q : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] [Q.IsPrime]
    (hP : ringKrullDim (MvPolynomial (Fin n) k ⧸ P) = d)
    (hQ : ringKrullDim (MvPolynomial (Fin n) k ⧸ Q) = d)
    (s : MvPolynomial (Fin n) k) (hsP : s ∉ P) (hsQ : s ∈ Q)
    (f : Fin (n - d) → MvPolynomial (Fin n) k) (hf : ∀ i, f i ∈ P ⊓ Q)
    (cols : Fin (n - d) ↪ Fin n) :
    (Matrix.of fun i j => pderiv (cols j) (f i)).det ∈ P ⊔ Q := by
  classical
  obtain ⟨hdn, y₀, hy₀⟩ := normalization P Q hP hQ
  letI : Nontrivial (MvPolynomial (Fin n) k ⧸ (P ⊓ Q)) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h =>
      Ideal.IsPrime.ne_top' (top_le_iff.mp (h ▸ (inf_le_left : P ⊓ Q ≤ P))))
  let R := MvPolynomial (Fin n) k
  let π := Ideal.Quotient.mkₐ k (P ⊓ Q)
  let H (y : Fin d → R) : Prop := (π.comp (aeval y)).IsIntegral
  have hH (y : Fin d → R) : π.comp (aeval y) = aeval (π ∘ y) := by
    ext i
    simp
  let c := Set.range cols
  have hcd : Fintype.card (↥cᶜ) = d := by
    rw [Fintype.card_compl_set]
    change Fintype.card (Fin n) - Fintype.card (Set.range cols) = d
    rw [Fintype.card_range cols, Fintype.card_fin, Fintype.card_fin, Nat.sub_sub_self hdn]
  let e : Fin (n - d) ⊕ Fin d ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective cols cols.injective)
      (Fintype.equivFinOfCardEq hcd).symm).trans (Equiv.Set.sumCompl c)
  have he (i : Fin (n - d)) : e (Sum.inl i) = cols i := rfl
  let u : Fin d → R := fun i => X (e (Sum.inr i))
  let J (y : Fin d → R) : Matrix (Fin (n - d) ⊕ Fin d) (Fin (n - d) ⊕ Fin d) R :=
    Matrix.of fun i j => pderiv (e j) (Sum.elim f y i)
  let replaceRows (t : Finset (Fin d)) (y : Fin d → R) :=
    fun i => if i ∈ t then u i else y i
  -- Every chosen set of rows can be replaced, uniformly in the normalization.
  have all (t : Finset (Fin d)) : ∀ y, H y → (J (replaceRows t y)).det ∈ P ⊔ Q := by
    induction t using Finset.induction_on with
    | empty =>
      intro y hy
      simpa [J, replaceRows] using normalized_det P Q hP hQ s hsP hsQ f hf y hy e
    | @insert j t hj ih =>
      intro y hy
      have hy' : (aeval (R := k) (π ∘ y)).IsIntegral := by
        rw [← hH]
        exact hy
      obtain ⟨N, hN⟩ := perturb (π ∘ y) hy' j (π (u j))
      let y' (a : k) := Function.update y j (u j + a • y j ^ N)
      have hy'' (a : k) (ha : a ≠ 0) : H (y' a) := by
        change (π.comp (aeval (y' a))).IsIntegral
        rw [hH]
        have h : π ∘ y' a = Function.update (π ∘ y) j (π (u j) + a • (π (y j)) ^ N) := by
          funext i
          by_cases hi : i = j
          · subst i
            simp [y']
          · simp [y', Function.update_of_ne hi]
        rw [h]
        exact hN a ha
      let M := J (replaceRows t y)
      let row₀ : Fin (n - d) ⊕ Fin d → R := fun l => pderiv (e l) (u j)
      let row₁ : Fin (n - d) ⊕ Fin d → R := fun l => pderiv (e l) (y j ^ N)
      have hrow (a : k) :
          J (replaceRows t (y' a)) = M.updateRow (Sum.inr j) (row₀ + C (σ := Fin n) a • row₁) := by
        apply Matrix.ext
        intro i l
        cases i with
        | inl i => simp [M, J, Matrix.updateRow_apply]
        | inr i =>
          by_cases hi : i = j
          · subst i
            simp [J, replaceRows, hj, y', Matrix.updateRow_apply, row₀, row₁,
              MvPolynomial.smul_eq_C_mul]
          · simpa [J, M, replaceRows, hi, Matrix.updateRow_apply, y', Function.update_of_ne]
      have hrow₀ : J (replaceRows (insert j t) y) = M.updateRow (Sum.inr j) row₀ := by
        apply Matrix.ext
        intro i l
        cases i with
        | inl i => simp [M, J, Matrix.updateRow_apply]
        | inr i =>
          by_cases hi : i = j
          · subst i
            simp [J, replaceRows, Matrix.updateRow_apply, row₀]
          · simp [J, M, replaceRows, hi, Matrix.updateRow_apply]
      let D₀ := (M.updateRow (Sum.inr j) row₀).det
      let D₁ := (M.updateRow (Sum.inr j) row₁).det
      have hm (a : k) (ha : a ≠ 0) : D₀ + a • D₁ ∈ P ⊔ Q := by
        have hh := ih (y' a) (hy'' a ha)
        rwa [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
          ← MvPolynomial.smul_eq_C_mul] at hh
      obtain ⟨a, ha⟩ := ({0, 1} : Finset k).exists_notMem
      have ha₀ : a ≠ 0 := fun h => ha (by simp [h])
      have ha₁ : a ≠ 1 := fun h => ha (by simp [h])
      have hdif := (P ⊔ Q).sub_mem (hm a ha₀) (hm 1 one_ne_zero)
      have hmul : (a - 1) • D₁ ∈ P ⊔ Q := by
        simpa only [add_sub_add_left_eq_sub, sub_smul] using hdif
      have hD₁ : D₁ ∈ P ⊔ Q := by
        have ht := (P ⊔ Q).smul_of_tower_mem (a - 1)⁻¹ hmul
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ha₁), one_smul] at ht
      have hD₀ := (P ⊔ Q).sub_mem (hm 1 one_ne_zero)
        ((P ⊔ Q).smul_of_tower_mem (1 : k) hD₁)
      rw [hrow₀]
      simpa only [add_sub_cancel_right] using hD₀
  have hU : (J u).det ∈ P ⊔ Q := by
    simpa [replaceRows] using all Finset.univ y₀ hy₀
  let L : Matrix (Fin (n-d)) (Fin (n-d)) R := Matrix.of fun i j => pderiv (cols j) (f i)
  let T : Matrix (Fin (n-d)) (Fin d) R := Matrix.of fun i j => pderiv (e (Sum.inr j)) (f i)
  have hblock : J u = Matrix.fromBlocks L T 0 1 := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    · simp [J, L, he]
    · simp [J, T]
    · change pderiv (e (Sum.inl _)) (X (e (Sum.inr _))) = 0
      exact pderiv_X_of_ne (fun h => Sum.inr_ne_inl (e.injective h))
    · rename_i i j
      by_cases h : i = j
      · subst j
        simp [J, u, Matrix.one_apply]
      · simp [J, u, pderiv_X_of_ne (fun hh => h (Sum.inr.inj (e.injective hh))),
          Matrix.one_apply, h]
  rwa [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hU

theorem OMA.solution : type_of% @OMA.S_mo_211153.main := by
  classical
  intro k _ _ n d m P Q f hP hQ hne hdP hdQ hgen
  letI := hP
  letI := hQ
  apply sup_le (inf_le_left.trans le_sup_left)
  apply Ideal.span_le.mpr
  rintro _ ⟨rows, cols, rfl⟩
  have hf (i : Fin (n - d)) : f (rows i) ∈ P ⊓ Q :=
    hgen ▸ Ideal.subset_span (Set.mem_range_self (rows i))
  by_cases h : Q ≤ P
  · have h' : ¬ P ≤ Q := fun hpq => hne (le_antisymm hpq h)
    obtain ⟨s, hsP, hsQ⟩ := SetLike.not_le_iff_exists.mp h'
    rw [sup_comm]
    exact minor_mem Q P hdQ hdP s hsQ hsP (fun i => f (rows i))
      (fun i => inf_comm P Q ▸ hf i) cols
  · obtain ⟨s, hsQ, hsP⟩ := SetLike.not_le_iff_exists.mp h
    exact minor_mem P Q hdP hdQ s hsP hsQ (fun i => f (rows i)) hf cols
