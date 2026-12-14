import OMAStatements.S_mo_364939

namespace OMA.Mo364939
open TensorProduct MvPolynomial RingTheory.Sequence Set Filter
open scoped Pointwise

lemma nonfg {R : Type} [CommRing R] {x y t : R}
    (ht : ¬ IsUnit t) (htr : ∀ a : R, t * a = 0 → a = 0)
    (hx : ∀ a : R, a * x = 0 → a = 0)
    (hxy : ∀ a b : R, a * x + b * y = 0 → t ∣ a ∧ t ∣ b) :
    ¬ (∀ I : Ideal R, I.FG → Module.FinitePresentation R I) := by
  classical
  intro H
  let f : R × R →ₗ[R] R := LinearMap.coprod (LinearMap.mulRight R x) (LinearMap.mulRight R y)
  let I : Ideal R := LinearMap.range f
  have hi : I.FG := Submodule.fg_range f
  have : Module.FinitePresentation R I := H I hi
  have hfg : (LinearMap.ker f).FG := by
    rw [← LinearMap.ker_rangeRestrict]
    exact Module.FinitePresentation.fg_ker f.rangeRestrict f.surjective_rangeRestrict
  let T : Ideal R := Ideal.span {t}
  have hh : LinearMap.ker f ≤ T • LinearMap.ker f := by
    rintro ⟨a,b⟩ hab
    have he : a*x + b*y = 0 := hab
    obtain ⟨⟨a', rfl⟩,⟨b', rfl⟩⟩ := hxy a b he
    have hk : (a', b') ∈ LinearMap.ker f := by
      change a'*x+b'*y = 0
      apply htr
      linear_combination he
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton t)) hk
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul T _ hfg hh
  have hz := hr0 (-y,x) (by change (-y)*x+x*y = 0; ring)
  have hrz : r*x=0 := congrArg Prod.snd hz
  have hre := hx r hrz
  rw [hre, zero_sub] at hr
  have hm : (1 : R) ∈ T := by simpa using T.neg_mem hr
  exact ht (isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp hm))

lemma padic_uncountable (p : ℕ) [hp : Fact p.Prime] : ¬ Countable (PadicInt p) := by
  classical
  intro hc
  have hnp : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpow : Tendsto (fun n : ℕ => (p : PadicInt p)^n) atTop (nhds 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ hnp
  have hd (x : PadicInt p) : Dense ({x}ᶜ : Set (PadicInt p)) := by
    rw [Metric.dense_iff]
    intro y ε hε
    by_cases h : y = x
    · subst y
      have hl : Tendsto (fun n : ℕ => x + (p : PadicInt p)^n) atTop (nhds x) := by
        simpa using (tendsto_const_nhds (x := x)).add hpow
      obtain ⟨n, hn⟩ := (hl.eventually (Metric.ball_mem_nhds x hε)).exists
      exact ⟨x + (p : PadicInt p)^n, hn, by simp [hp.out.ne_zero]⟩
    · exact ⟨y, by simpa using hε, by simpa using h⟩
  have hD := dense_iInter_of_isOpen (f := fun x : PadicInt p => ({x}ᶜ : Set (PadicInt p)))
    (fun _ => isClosed_singleton.isOpen_compl) hd
  obtain ⟨x, hx⟩ := hD.nonempty
  exact (mem_iInter.mp hx x) (mem_singleton x)

set_option maxHeartbeats 1000000 in
lemma independent_pair (p : ℕ) [Fact p.Prime] : ∃ v : Option Unit → PadicInt p,
    AlgebraicIndependent ℚ (fun i => algebraMap (PadicInt p) (Padic p) (v i)) := by
  classical
  have aux (F : Type) [CommRing F] [IsDomain F] [Algebra F (Padic p)]
      [Module.IsTorsionFree F (Padic p)] [Countable F] :
      ∃ u : PadicInt p, Transcendental F (algebraMap (PadicInt p) (Padic p) u) := by
    by_contra! h
    let f : PadicInt p → {x : Padic p // IsAlgebraic F x} := fun u => ⟨_, not_not.mp (h u)⟩
    have : Countable {x : Padic p // IsAlgebraic F x} := Algebraic.countable F (Padic p)
    have hi : Function.Injective f := by
      intro a b e
      apply IsFractionRing.injective (PadicInt p) (Padic p)
      exact congrArg (fun z : {x : Padic p // IsAlgebraic F x} => z.val) e
    exact padic_uncountable p hi.countable
  obtain ⟨u, hu⟩ := aux ℚ
  let x : Unit → Padic p := fun _ => algebraMap (PadicInt p) (Padic p) u
  have hx : AlgebraicIndependent ℚ x := algebraicIndependent_unique_type_iff.mpr hu
  let F := Algebra.adjoin ℚ (Set.range x)
  have : Countable (Polynomial ℚ) := Cardinal.mk_le_aleph0_iff.mp (le_trans Polynomial.cardinalMk_le_max
    (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
  have : Countable (MvPolynomial Unit ℚ) := (MvPolynomial.uniqueAlgEquiv ℚ Unit).injective.countable
  have : Countable F := hx.aevalEquiv.symm.injective.countable
  obtain ⟨w, hw⟩ := aux F
  refine ⟨fun i => i.elim w (fun _ => u), ?_⟩
  have he : (fun i : Option Unit => algebraMap (PadicInt p) (Padic p) (i.elim w fun _ => u)) =
      (fun i => i.elim (algebraMap (PadicInt p) (Padic p) w) x) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact (hx.option_iff_transcendental _).mpr hw

lemma reg_criterion {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (x : R) :
    IsSMulRegular M x ↔ ∀ a : M, x • a = 0 → a = 0 := by
  constructor
  · intro h a ha
    exact h (by simpa using ha : x • a = x • (0 : M))
  · intro h a b hab
    change x • a = x • b at hab
    exact sub_eq_zero.mp (h (a-b) (by rw [smul_sub, hab, sub_self]))

lemma pair_weak {R : Type} [CommRing R] (x y : R) :
    IsWeaklyRegular R [x,y] ↔
      (∀ a : R, x * a = 0 → a = 0) ∧ (∀ a : R, x ∣ y*a → x ∣ a) := by
  have H (a : R) : (Submodule.Quotient.mk a : QuotSMulTop x R) = 0 ↔ x ∣ a := by
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, smul_eq_mul]
    exact exists_congr (fun _ => eq_comm)
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff, reg_criterion, reg_criterion]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h a ha
    apply (H a).mp
    apply h
    rw [← Submodule.Quotient.mk_smul]
    exact (H _).mpr ha
  · intro h a
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    intro ha
    rw [← Submodule.Quotient.mk_smul] at ha
    exact (H a).mpr (h a ((H _).mp ha))

lemma poly_pair (K : Type) [Field K] (c d : K) :
    IsWeaklyRegular (MvPolynomial (Option Unit) K)
      [X none - C c, X (some ()) - C d] := by
  let e := optionEquivLeft K Unit
  have he : e (X none - C c) = Polynomial.X - Polynomial.C (C c) := by simp [e]
  have he' : e (X (some ()) - C d) = Polynomial.C (X () - C d) := by simp [e]
  have hprime : Prime (e (X none - C c)) := he ▸ Polynomial.prime_X_sub_C (C c)
  apply (pair_weak _ _).mpr
  constructor
  · intro a ha
    have hm := congrArg e ha
    rw [map_mul, map_zero] at hm
    exact e.map_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_left hprime.ne_zero)
  · intro a ha
    have hmap := map_dvd e ha
    rw [map_mul] at hmap
    rcases hprime.dvd_mul.mp hmap with h | h
    · rw [he, he'] at h
      have hz := map_dvd (Polynomial.evalRingHom (C c)) h
      simp at hz
      have hz' := congrArg (MvPolynomial.eval (fun _ : Unit => d+1)) hz
      simp at hz'
    · simpa using map_dvd e.symm h

set_option maxHeartbeats 1000000 in
lemma field_pair (K : Type) [Field K] [Algebra ℚ K] (v : Option Unit → K)
    (hv : AlgebraicIndependent ℚ v) : IsWeaklyRegular (K ⊗[ℚ] K)
      [1 ⊗ₜ[ℚ] v none - v none ⊗ₜ[ℚ] 1,
       1 ⊗ₜ[ℚ] v (some ()) - v (some ()) ⊗ₜ[ℚ] 1] := by
  let P := MvPolynomial (Option Unit) ℚ
  let f : P →ₐ[ℚ] K := MvPolynomial.aeval v
  have hfi : Function.Injective f.toRingHom := hv
  letI : Algebra P K := f.toRingHom.toAlgebra
  let F := FractionRing P
  letI : Algebra F K := (IsFractionRing.lift hfi : F →+* K).toAlgebra
  have : IsScalarTower P F K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := F) hfi x).symm
  have : Module.Flat P K := Module.Flat.trans P F K
  have hf : f.toRingHom.Flat := (RingHom.flat_algebraMap_iff (R := P) (S := K)).mpr inferInstance
  let e := MvPolynomial.algebraTensorAlgEquiv ℚ K (σ := Option Unit)
  let G := (Algebra.TensorProduct.map (AlgHom.id ℚ K) f).toRingHom.comp e.symm.toRingEquiv.toRingHom
  have hG : G.Flat := (RingHom.Flat.of_bijective e.symm.bijective).comp
    ((RingHom.Flat.id K).tensorProductMap hf)
  letI : Algebra (MvPolynomial (Option Unit) K) (K ⊗[ℚ] K) := G.toAlgebra
  have : Module.Flat (MvPolynomial (Option Unit) K) (K ⊗[ℚ] K) := RingHom.flat_algebraMap_iff.mp hG
  have he (c : K) : e.symm (C c) = c ⊗ₜ[ℚ] (1 : P) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change algebraMap K (MvPolynomial (Option Unit) K) c = e (algebraMap K (K ⊗[ℚ] P) c)
    exact (e.commutes c).symm
  have hX (i : Option Unit) : G (X i - C (v i)) = 1 ⊗ₜ[ℚ] v i - v i ⊗ₜ[ℚ] 1 := by
    change (Algebra.TensorProduct.map (AlgHom.id ℚ K) f) (e.symm (X i - C (v i))) = _
    rw [map_sub, he, show e.symm (X i) = 1 ⊗ₜ[ℚ] X i from MvPolynomial.algebraTensorAlgEquiv_symm_X ℚ K i]
    have hXi : f (X i) = v i := MvPolynomial.aeval_X v i
    simp only [map_sub, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hXi, map_one]
  have h := (poly_pair K (v none) (v (some ()))).of_flat (S := K ⊗[ℚ] K)
  change IsWeaklyRegular _ (List.map G _) at h
  simpa only [List.map_cons, List.map_nil, hX] using h

variable (p : ℕ) [hp : Fact p.Prime]
abbrev A := PadicInt p
abbrev K := Padic p
abbrev R := A p ⊗[ℤ] A p
abbrev S := K p ⊗[ℚ] K p

noncomputable def incl : R p →+* S p :=
  ((Algebra.TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (K p) (K p)).symm.toRingEquiv.toRingHom).comp
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℤ (A p) (K p))
      (IsScalarTower.toAlgHom ℤ (A p) (K p))).toRingHom

@[simp] lemma incl_tmul (x y : A p) : incl p (x ⊗ₜ[ℤ] y) =
    (algebraMap (A p) (K p) x) ⊗ₜ[ℚ] (algebraMap (A p) (K p) y) := by
  simp only [incl, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.map_tmul]
  apply (Algebra.TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (K p) (K p)).injective
  simp [Algebra.TensorProduct.equivOfCompatibleSMul]

lemma incl_injective : Function.Injective (incl p) := by
  refine (Algebra.TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (K p) (K p)).symm.injective.comp ?_
  let f := IsScalarTower.toAlgHom ℤ (A p) (K p)
  change Function.Injective (Algebra.TensorProduct.map f f)
  change Function.Injective (TensorProduct.map f.toLinearMap f.toLinearMap)
  have h' : Function.Injective f.toLinearMap := IsFractionRing.injective (A p) (K p)
  let hA := TensorProduct.isTensorProduct ℤ (A p) (A p)
  let hK := TensorProduct.isTensorProduct ℤ (K p) (K p)
  have hh := hA.map_injective_of_flat_right_left hK f.toLinearMap f.toLinearMap h' h'
  have he : hA.map hK f.toLinearMap f.toLinearMap = TensorProduct.map f.toLinearMap f.toLinearMap := by
    ext a b
    change hA.map hK f.toLinearMap f.toLinearMap (a ⊗ₜ[ℤ] b) = _
    exact (IsTensorProduct.map_eq hA hK f.toLinearMap f.toLinearMap a b).trans
      (TensorProduct.map_tmul _ _ _ _).symm
  rwa [he] at hh

noncomputable def mu : R p →+* A p := (Algebra.TensorProduct.lmul' ℤ (S := A p)).toRingHom
noncomputable def Mu : S p →+* K p := (Algebra.TensorProduct.lmul' ℚ (S := K p)).toRingHom

lemma mu_compat (r : R p) : Mu p (incl p r) = algebraMap (A p) (K p) (mu p r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Mu, mu]
  | add x y hx hy => simp [hx, hy]

lemma ker_dvd (r : R p) (hr : mu p r = 0) : (p : R p) ∣ r := by
  let l : A p →+* R p := (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := A p) (B := A p)).toRingHom
  let j : A p →+* R p := (Algebra.TensorProduct.includeRight (R := ℤ) (A := A p) (B := A p)).toRingHom
  let T : Ideal (R p) := Ideal.span {(p : R p)}
  have hpT : (p : R p) ∈ T := Ideal.subset_span (Set.mem_singleton _)
  have h (r : R p) : r - l (mu p r) ∈ T := by
    induction r using TensorProduct.induction_on with
    | zero => simpa only [map_zero, sub_zero] using T.zero_mem
    | add x y hx hy =>
      simp only [map_add]
      convert T.add_mem hx hy using 1
      ring
    | tmul a b =>
      have hb := PadicInt.toZMod_spec b
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ZMod.cast_eq_val] at hb
      obtain ⟨c, hc⟩ := hb
      let n : ℕ := (PadicInt.toZMod b).val
      have hb' : b = (n : A p) + (p : A p)*c := sub_eq_iff_eq_add'.mp hc
      have ht : a ⊗ₜ[ℤ] b = l a * j b := by
        change _ = (a ⊗ₜ[ℤ] (1 : A p)) * ((1 : A p) ⊗ₜ[ℤ] b)
        simp
      have hm : mu p (a ⊗ₜ[ℤ] b) = a*b := Algebra.TensorProduct.lmul'_apply_tmul a b
      have hlj : j b - l b = (p : R p) * (j c - l c) := by
        rw [hb']
        simp only [map_add, map_mul, map_natCast]
        ring
      have he : a ⊗ₜ[ℤ] b - l (mu p (a ⊗ₜ[ℤ] b)) = l a * (j b - l b) := by
        rw [hm, ht, map_mul, mul_sub]
      rw [he, hlj, ← mul_assoc, mul_comm (l a), mul_assoc]
      exact T.mul_mem_right _ hpT
  exact Ideal.mem_span_singleton.mp (by simpa only [hr, map_zero, sub_zero] using h r : r ∈ T)

noncomputable def diff (u : A p) : R p := 1 ⊗ₜ[ℤ] u - u ⊗ₜ[ℤ] 1

lemma mu_diff (u : A p) : mu p (diff p u) = 0 := by simp [mu, diff]

lemma syzygy {S : Type} [CommRing S] {x y a b : S}
    (h : IsWeaklyRegular S [x,y]) (he : a*x + b*y = 0) :
    ∃ c : S, a = -(y*c) ∧ b = x*c := by
  obtain ⟨hx, hy⟩ := (pair_weak x y).mp h
  have hd : x ∣ y*b := ⟨-a, by linear_combination he⟩
  obtain ⟨c, rfl⟩ := hy b hd
  exact ⟨c, eq_neg_of_add_eq_zero_left (hx (a + y*c) (by linear_combination he)), rfl⟩

set_option maxHeartbeats 1000000 in
lemma not_coherent : ¬ (∀ I : Ideal (R p), I.FG → Module.FinitePresentation (R p) I) := by
  obtain ⟨v, hv⟩ := independent_pair p
  let x := diff p (v none)
  let y := diff p (v (some ()))
  have h : IsWeaklyRegular (S p) [incl p x, incl p y] := by
    simpa [x, y, diff] using field_pair (K p) (fun i => algebraMap (A p) (K p) (v i)) hv
  have hpi : IsUnit (incl p (p : R p)) := by
    rw [map_natCast]
    have hp0 : (p : K p) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    simpa using (isUnit_iff_ne_zero.mpr hp0).map (algebraMap (K p) (S p))
  apply nonfg (x := x) (y := y) (t := (p : R p))
  · intro hunit
    exact PadicInt.p_nonunit (by simpa using hunit.map (mu p))
  · intro a ha
    apply incl_injective p
    rw [map_zero]
    apply hpi.mul_left_cancel
    simpa using congrArg (incl p) ha
  · intro a ha
    apply incl_injective p
    rw [map_zero]
    apply ((pair_weak _ _).mp h).1
    simpa [mul_comm] using congrArg (incl p) ha
  · intro a b he
    obtain ⟨c, hc, hd⟩ := syzygy h (by simpa using congrArg (incl p) he)
    have hz (u : A p) : Mu p (incl p (diff p u)) = 0 := by rw [mu_compat, mu_diff, map_zero]
    constructor
    · apply ker_dvd p
      apply IsFractionRing.injective (A p) (K p)
      rw [← mu_compat, map_zero, hc, map_neg, map_mul, show Mu p (incl p y) = 0 from hz _, zero_mul, neg_zero]
    · apply ker_dvd p
      apply IsFractionRing.injective (A p) (K p)
      rw [← mu_compat, map_zero, hd, map_mul, show Mu p (incl p x) = 0 from hz _, zero_mul]

end OMA.Mo364939

open OMA.Mo364939 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364939.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_coherent 2 (h 2)
