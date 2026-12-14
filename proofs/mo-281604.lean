import OMAStatements.S_mo_281604

/-
Crux

  ∀ {k : Type u} [Field k] [LinearOrder k] [IsStrictOrderedRing k],
    Terminal (coneVariety (k := k))

Here coneVariety is the spectrum of the polynomial ring in four variables
over k modulo the sum of their squares. Normality is proved below.
The resolution is the blowup of the vertex. In each chart with
x = (t, tu, tv, tw), the exceptional equation is t = 0. The coefficient
of the pulled-back residue form on the open where w is invertible picks
up one factor of t.
-/

open scoped BigOperators
open MvPolynomial

universe u

variable {k : Type u} [Field k] [LinearOrder k] [IsStrictOrderedRing k]

/- A rational point on a smooth integral variety over an ordered field forces
any four regular functions with vanishing sum of squares to vanish on an
affine neighborhood. First prove the divisibility statement for polynomials
by induction on the order of vanishing. -/
private theorem sum_four_sq_zero {σ : Type*} (a : Fin 4 → MvPolynomial σ k)
    (h : ∑ i, a i ^ 2 = 0) (i : Fin 4) : a i = 0 := by
  apply MvPolynomial.funext
  intro x
  have h' := congrArg (MvPolynomial.eval x) h
  rw [map_sum] at h'
  simp only [map_pow, map_zero] at h'
  have hn (j : Fin 4) : 0 ≤ (MvPolynomial.eval x (a j)) ^ 2 := sq_nonneg _
  have hi := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  rw [h'] at hi
  have := le_antisymm hi (hn i)
  simpa using this

private theorem X_pow_dvd_of_sum_four_sq {σ : Type*}
    (a : Fin 4 → Polynomial (MvPolynomial σ k)) (n : ℕ)
    (h : Polynomial.X ^ (2 * n) ∣ ∑ i, a i ^ 2) (i : Fin 4) :
    Polynomial.X ^ n ∣ a i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have h0 : Polynomial.X ^ (2 * n) ∣ ∑ i, a i ^ 2 :=
      (pow_dvd_pow _ (by omega : 2 * n ≤ 2 * (n + 1))).trans h
    choose b hb using fun j : Fin 4 => ih h0 j
    have he : ∑ j, a j ^ 2 = Polynomial.X ^ (2 * n) * ∑ j, b j ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hb j, mul_pow, ← pow_mul, Nat.mul_comm n 2]
    rw [he, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add] at h
    have h' : Polynomial.X ^ 2 ∣ ∑ j, b j ^ 2 :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp h
    have hc : (∑ j, b j ^ 2).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.X_pow_dvd_iff.mp h' 0 (by decide)
    change Polynomial.evalRingHom 0 (∑ j, b j ^ 2) = 0 at hc
    rw [map_sum] at hc
    simp only [map_pow] at hc
    have hzero := sum_four_sq_zero _ hc i
    change (b i).eval 0 = 0 at hzero
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hzero
    have hi : Polynomial.X ∣ b i := Polynomial.X_dvd_iff.mpr hzero
    obtain ⟨c, hc⟩ := hi
    refine ⟨c, ?_⟩
    rw [hb i, hc, pow_succ, mul_assoc]

private noncomputable def scale {σ : Type*} :
    MvPolynomial σ k →+* Polynomial (MvPolynomial σ k) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)

private theorem scale_monomial {σ : Type*} (d : σ →₀ ℕ) (c : k) :
    scale (MvPolynomial.monomial d c) =
      Polynomial.monomial (Finsupp.degree d) (MvPolynomial.monomial d c) := by
  classical
  rw [scale, MvPolynomial.eval₂Hom_monomial]
  simp only [RingHom.comp_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    ← map_pow, ← map_prod, ← mul_assoc, ← map_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.monomial_eq]
  rfl

private theorem scale_coeff {σ : Type*} (f : MvPolynomial σ k) (n : ℕ) :
    (scale f).coeff n = MvPolynomial.homogeneousComponent n f := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [scale_monomial, Polynomial.coeff_monomial]
  rw [MvPolynomial.homogeneousComponent_apply, ← Finset.sum_filter]

private theorem monomial_mem_var_pow {σ : Type*} (d : σ →₀ ℕ) (c : k) (n : ℕ)
    (h : n ≤ Finsupp.degree d) :
    MvPolynomial.monomial d c ∈ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k))) ^ n := by
  classical
  let J := Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k))
  have hJ (i : σ) : MvPolynomial.X i ∈ J := Ideal.subset_span ⟨i, rfl⟩
  have hp (s : Finset σ) : (∏ i ∈ s, MvPolynomial.X i ^ d i) ∈ J ^ (∑ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hJ i) _) ih
  rw [MvPolynomial.monomial_eq]
  exact (Ideal.pow_le_pow_right h) (Ideal.mul_mem_left _ _ (hp d.support))

private theorem scale_dvd_imp_var_pow {σ : Type*} (f : MvPolynomial σ k) (n : ℕ)
    (h : Polynomial.X ^ n ∣ scale f) :
    f ∈ (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k))) ^ n := by
  classical
  let J := Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k))
  rw [← MvPolynomial.sum_homogeneousComponent f]
  apply Ideal.sum_mem
  intro m hm
  by_cases hmn : m < n
  · rw [← scale_coeff, Polynomial.X_pow_dvd_iff.mp h _ hmn]
    exact Ideal.zero_mem _
  · rw [MvPolynomial.homogeneousComponent_apply]
    apply Ideal.sum_mem
    intro d hd
    exact monomial_mem_var_pow _ _ _ (le_of_not_gt hmn |>.trans (Finset.mem_filter.mp hd).2.symm.le)

/- Center a polynomial presentation at the given point. Formal smoothness
lifts the functions modulo the 2n-th power of the defining ideal. Scaling
all variables by one parameter then puts each function in the n-th power
of the ideal of the point. Krull intersection gives the conclusion. -/
private theorem smooth_real_sum_four_sq {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Algebra.FormallySmooth k A]
    (ε : A →ₐ[k] k) (a : Fin 4 → A) (ha : ∑ i, a i ^ 2 = 0)
    (i : Fin 4) : a i = 0 := by
  classical
  obtain ⟨σ, _, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType k A)
  let P := MvPolynomial σ k
  let b (j : σ) := ε (φ (MvPolynomial.X j))
  let ψ : P →ₐ[k] A := MvPolynomial.aeval
    (fun j => φ (MvPolynomial.X j) - algebraMap k A (b j))
  let τ : P →ₐ[k] P := MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (b j))
  have hψτ : ψ.comp τ = φ := by
    apply MvPolynomial.algHom_ext
    intro j
    change ψ (τ (MvPolynomial.X j)) = φ (MvPolynomial.X j)
    rw [show τ (MvPolynomial.X j) = MvPolynomial.X j + MvPolynomial.C (b j) from aeval_X _ _]
    rw [map_add, show ψ (MvPolynomial.X j) = _ from aeval_X _ _,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_add_cancel]
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨z, rfl⟩ := hφ y
    exact ⟨τ z, AlgHom.congr_fun hψτ z⟩
  let I := RingHom.ker ψ
  let J := Ideal.span (Set.range (MvPolynomial.X : σ → P))
  let M := RingHom.ker ε
  have hε (j : σ) : ε (ψ (MvPolynomial.X j)) = 0 := by
    rw [show ψ (MvPolynomial.X j) = _ from aeval_X _ _, map_sub, AlgHom.commutes]
    exact sub_self _
  have hC : (Polynomial.evalRingHom 0).comp scale =
      MvPolynomial.C.comp (ε.comp ψ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (scale (MvPolynomial.C c)).eval 0 = MvPolynomial.C (ε (ψ (MvPolynomial.C c)))
      rw [scale, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.eval_C]
      have hεc : ε (ψ (MvPolynomial.C c)) = c := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
        exact Algebra.algebraMap_self_apply c
      rw [hεc]
    · intro j
      change (scale (MvPolynomial.X j)).eval 0 = MvPolynomial.C (ε (ψ (MvPolynomial.X j)))
      rw [hε, map_zero, scale, MvPolynomial.eval₂Hom_X',
        Polynomial.eval_mul, Polynomial.eval_X, mul_zero]
  have hIJ : I ≤ J := by
    intro f hf
    change ψ f = 0 at hf
    have hzero : (scale f).eval 0 = 0 := by
      have eq := DFunLike.congr_fun hC f
      simpa [hf] using eq
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hzero
    have hd : Polynomial.X ∣ scale f := Polynomial.X_dvd_iff.mpr hzero
    have hd' : Polynomial.X ^ 1 ∣ scale f := by simpa only [pow_one] using hd
    simpa only [pow_one] using scale_dvd_imp_var_pow f 1 hd'
  have hJM : J.map ψ ≤ M := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hε j
  have hJscale : J.map scale ≤ Ideal.span {Polynomial.X} := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change scale (MvPolynomial.X j) ∈ Ideal.span {Polynomial.X}
    rw [scale, MvPolynomial.eval₂Hom_X', Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  have hm (n : ℕ) : a i ∈ M ^ n := by
    by_cases hn : n = 0
    · simp [hn]
    let N := 2 * n
    let L := I ^ N
    have hLI : L ≤ I := Ideal.pow_le_self (by dsimp [N]; omega)
    let q : (P ⧸ L) →ₐ[k] A := Ideal.Quotient.liftₐ L ψ
      (fun f hf => show ψ f = 0 from hLI hf)
    let π := Ideal.Quotient.mkₐ k L
    have hq (f : P) : q (π f) = ψ f := rfl
    have hqsurj : Function.Surjective q := by
      intro y
      obtain ⟨z, rfl⟩ := hψ y
      exact ⟨π z, hq z⟩
    have hqker : RingHom.ker q = I.map π := by
      ext y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective k L y
      refine ⟨fun hy => Ideal.mem_map_of_mem π ?_, ?_⟩
      · change ψ z = 0
        exact (hq z).symm.trans hy
      · intro hy
        obtain ⟨w, hw, he⟩ := (Ideal.mem_map_iff_of_surjective π
          (Ideal.Quotient.mkₐ_surjective k L)).mp hy
        rw [← he]
        exact (hq w).trans hw
    have hnil : IsNilpotent (RingHom.ker q.toRingHom) := by
      refine ⟨N, ?_⟩
      change RingHom.ker q ^ N = ⊥
      rw [hqker, ← Ideal.map_pow,
        Ideal.map_eq_bot_iff_le_ker]
      intro f hf
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
    let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k A) q hqsurj hnil
    have hl (y : A) : q (l y) = y :=
      AlgHom.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective
        (AlgHom.id k A) q hqsurj hnil) y
    choose F hF using fun j : Fin 4 => Ideal.Quotient.mkₐ_surjective k L (l (a j))
    have hsum : (∑ j, F j ^ 2) ∈ L := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π (∑ j, F j ^ 2) = 0
      calc
        π (∑ j, F j ^ 2) = ∑ j, π (F j) ^ 2 := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => map_pow π (F j) 2
        _ = ∑ j, l (a j ^ 2) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show π (F j) = l (a j) from hF j, map_pow]
        _ = 0 := by rw [← map_sum, ha, map_zero]
    have hIJ' : I ^ N ≤ J ^ N := by gcongr
    have hs := Ideal.mem_map_of_mem scale
      (hIJ' hsum)
    rw [Ideal.map_pow] at hs
    have hJscale' := pow_le_pow_left' hJscale N
    have hs' := hJscale' hs
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs'
    have hs'' : Polynomial.X ^ (2 * n) ∣ ∑ j, (scale (F j)) ^ 2 := by
      simpa only [map_sum, map_pow] using hs'
    have hi := scale_dvd_imp_var_pow (F i) n (X_pow_dvd_of_sum_four_sq _ _ hs'' i)
    have him := Ideal.mem_map_of_mem ψ hi
    rw [Ideal.map_pow] at him
    have hei : ψ (F i) = a i := by rw [← hq, hF, hl]
    rw [hei] at him
    exact (show (J.map ψ) ^ n ≤ M ^ n by gcongr) him
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hh : a i ∈ ⨅ n, M ^ n := Ideal.mem_iInf.mpr hm
  rw [Ideal.iInf_pow_eq_bot_of_isDomain M (RingHom.ker_ne_top ε)] at hh
  exact hh

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_281604

private theorem birational_generic {X Z : Scheme} [IsIntegral X] [IsIntegral Z]
    {g : Z ⟶ X} (hg : Birational g) :
    g (genericPoint Z) = genericPoint X := by
  obtain ⟨V, hV, v, hv, hvg⟩ := hg
  letI : Nonempty V := hV
  letI : IsOpenImmersion v := hv
  letI : IsOpenImmersion (v ≫ g) := hvg
  letI : IsIntegral V := isIntegral_of_isOpenImmersion v
  rw [← genericPoint_eq_of_isOpenImmersion v]
  exact genericPoint_eq_of_isOpenImmersion (v ≫ g)

/- Pull the four coordinates back to an affine neighborhood of a proposed
rational point on the smooth model. Dominance makes this pullback injective. -/
private theorem affine_cone_no_smooth_lift (X Z : Variety k) (g : Z.carrier ⟶ X.carrier)
    [IsAffine X.carrier] (hg : Birational g) (hsm : Smooth Z.toSpec)
    (a : Fin 4 → Γ(X.carrier, ⊤)) (ha : ∑ i, a i ^ 2 = 0)
    (i : Fin 4) (hi : a i ≠ 0) (pt : Spec (CommRingCat.of k) ⟶ Z.carrier)
    (hpt : pt ≫ Z.toSpec = 𝟙 _) : False := by
  let t := genericPoint (Spec (CommRingCat.of k))
  obtain ⟨U, hU, ht, _⟩ := exists_isAffineOpen_mem_and_subset
    (show pt t ∈ (⊤ : Z.carrier.Opens) from trivial)
  letI : Nonempty U := ⟨⟨pt t, ht⟩⟩
  letI : IsAffine (↑U : Scheme) := IsAffine.of_isIso hU.isoSpec.hom
  let pU : Spec (CommRingCat.of k) ⟶ (↑U : Scheme) :=
    IsOpenImmersion.lift U.ι pt (by
      rintro _ ⟨q, rfl⟩
      have hqt : q = t := Subsingleton.elim _ _
      subst q
      exact ⟨⟨pt t, ht⟩, rfl⟩)
  have hpU : pU ≫ U.ι = pt := IsOpenImmersion.lift_fac _ _ _
  let v := U.ι ≫ Z.toSpec
  have hp : pU ≫ v = 𝟙 _ := by rw [← Category.assoc, hpU, hpt]
  letI : Smooth Z.toSpec := hsm
  have hv : Smooth v := inferInstance
  have hvs : v.appTop.hom.Smooth := HasRingHomProperty.iff_of_isAffine.mp hv
  let A := Γ((↑U : Scheme), ⊤)
  let R := CommRingCat.of k
  let b : R ⟶ A := (Scheme.ΓSpecIso R).inv ≫ v.appTop
  let c : A ⟶ R := pU.appTop ≫ (Scheme.ΓSpecIso R).hom
  have hbc : b ≫ c = 𝟙 _ := by
    dsimp [b, c]
    rw [← Category.assoc, Category.assoc (Scheme.ΓSpecIso R).inv,
      ← Scheme.Hom.comp_appTop, hp, Scheme.Hom.id_appTop,
      Category.comp_id, Iso.inv_hom_id]
  letI : Algebra k A := b.hom.toAlgebra
  have hb : b.hom.Smooth := by
    rw [show b.hom = v.appTop.hom.comp (Scheme.ΓSpecIso R).inv.hom from rfl]
    exact RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)) hvs
  letI : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp hb
  let ε : A →ₐ[k] k :=
    { c.hom with
      commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hbc) r }
  letI : IsIntegral (↑U : Scheme) := isIntegral_of_isOpenImmersion U.ι
  let F := U.ι ≫ g
  have hgen : F (genericPoint (↑U : Scheme)) = genericPoint X.carrier := by
    change g (U.ι (genericPoint (↑U : Scheme))) = _
    rw [genericPoint_eq_of_isOpenImmersion U.ι, birational_generic hg]
  have hf : IsDominant F := by
    rw [isDominant_iff, DenseRange]
    have hsub : {genericPoint X.carrier} ⊆ Set.range F :=
      Set.singleton_subset_iff.mpr ⟨_, hgen⟩
    have hd := closure_mono hsub
    rw [IsGenericPoint.def (genericPoint_spec X.carrier)] at hd
    exact fun x => hd (Set.mem_univ x)
  letI : IsDominant F := hf
  letI : IsSchemeTheoreticallyDominant F := IsSchemeTheoreticallyDominant.of_isDominant F
  letI : QuasiCompact F := inferInstance
  have hinj : Function.Injective F.appTop.hom := F.app_injective ⊤
  let a' (j : Fin 4) : A := F.appTop.hom (a j)
  have hsum : ∑ j, a' j ^ 2 = 0 := by
    simp only [a', ← map_pow, ← map_sum, ha, map_zero]
  have hz := smooth_real_sum_four_sq ε a' hsum i
  exact hi (hinj (hz.trans (map_zero F.appTop.hom).symm))

private theorem birational_point {W T : Variety k}
    [IsIso W.toSpec] (s : T.carrier ⟶ W.carrier) (hs : Birational s) :
    ∃ pt : Spec (CommRingCat.of k) ⟶ T.carrier, pt ≫ s ≫ W.toSpec = 𝟙 _ := by
  obtain ⟨U, hU, u, hu, hus⟩ := hs
  letI : IsOpenImmersion ((u ≫ s) ≫ W.toSpec) := by
    letI : IsOpenImmersion (u ≫ s) := hus
    infer_instance
  let f := (u ≫ s) ≫ W.toSpec
  let v := IsOpenImmersion.lift f (𝟙 (Spec (CommRingCat.of k))) (by
    intro y _
    obtain ⟨x⟩ := hU
    exact ⟨x, Subsingleton.elim _ _⟩)
  have hv : v ≫ f = 𝟙 _ := by
    dsimp [v]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨v ≫ u, ?_⟩
  simpa only [f, Category.assoc] using hv

private noncomputable def quadPolynomial {B : Type*} [CommRing B] (q : B) : Polynomial B :=
  Polynomial.X ^ 2 + Polynomial.C q

private theorem quad_monic {B : Type*} [CommRing B] [Nontrivial B] (q : B) :
    (quadPolynomial q).Monic := by
  unfold quadPolynomial
  apply (Polynomial.monic_X_pow 2).add_of_left
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_C_le.trans_lt (by decide)

private theorem quad_degree {B : Type*} [CommRing B] [Nontrivial B] (q : B) :
    (quadPolynomial q).natDegree = 2 := by
  unfold quadPolynomial
  have hlt : (Polynomial.C q).natDegree < ((Polynomial.X : Polynomial B) ^ 2).natDegree := by simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem quad_irreducible {σ : Type*} (b : Fin 3 → MvPolynomial σ k)
    (hb : ∃ i, b i ≠ 0) :
    Irreducible (quadPolynomial (∑ i, b i ^ 2)) := by
  classical
  let B := MvPolynomial σ k
  let K := FractionRing B
  let c : B := ∑ i, b i ^ 2
  apply ((quad_monic c).irreducible_iff_irreducible_map_fraction_map (K := K)).mpr
  have hmap : (quadPolynomial c).map (algebraMap B K) = quadPolynomial (algebraMap B K c) := by
    simp [quadPolynomial]
  rw [hmap]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [quad_degree]
    decide
  · intro x hx
    change (quadPolynomial (algebraMap B K c)).eval x = 0 at hx
    rw [quadPolynomial, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hx
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective B x
    have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hden : algebraMap B K d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hd'
    have hu := congrArg (fun y : K => y * (algebraMap B K d) ^ 2) hx
    change (_ + _) * _ = 0 * _ at hu
    rw [zero_mul, add_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hden)] at hu
    have hz : a ^ 2 + c * d ^ 2 = 0 := by
      apply (IsFractionRing.injective B K)
      simpa only [map_add, map_pow, map_mul, map_zero] using hu
    let w : Fin 4 → B := Fin.lastCases a (fun i => b i * d)
    have hw : ∑ i, w i ^ 2 = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, mul_pow, ← Finset.sum_mul]
      change c * d ^ 2 + a ^ 2 = 0
      rwa [add_comm]
    obtain ⟨j, hj⟩ := hb
    have hzero := sum_four_sq_zero w hw j.castSucc
    exact (mul_ne_zero hj hd') (by simpa [w] using hzero)

/- The cone ring is a quadratic extension of a polynomial ring in three
variables. The vertex is the point where all four coordinates vanish. -/
private abbrev ConeBase (k : Type u) [Field k] := MvPolynomial (Fin 3) k
private noncomputable def coneEquation : Polynomial (ConeBase k) :=
  quadPolynomial (∑ i : Fin 3, MvPolynomial.X i ^ 2)
private abbrev ConeRing (k : Type u) [Field k] := AdjoinRoot (coneEquation (k := k))

private theorem coneRing_domain : IsDomain (ConeRing k) := by
  apply AdjoinRoot.isDomain_of_prime
  exact (quad_irreducible MvPolynomial.X ⟨0, MvPolynomial.X_ne_zero 0⟩).prime

private noncomputable def coneCoordinates : Fin 4 → ConeRing k :=
  Fin.lastCases (AdjoinRoot.root coneEquation)
    (fun j => algebraMap (ConeBase k) (ConeRing k) (MvPolynomial.X j))

private theorem coneCoordinates_relation : ∑ i, coneCoordinates (k := k) i ^ 2 = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [coneCoordinates, Fin.lastCases_castSucc, Fin.lastCases_last, ← map_pow, ← map_sum]
  rw [add_comm]
  have h := AdjoinRoot.eval₂_root (coneEquation (k := k))
  change Polynomial.eval₂ _ _ (quadPolynomial (∑ i : Fin 3, (MvPolynomial.X i : ConeBase k) ^ 2)) = 0 at h
  rw [quadPolynomial] at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  exact h

private theorem coneCoordinates_nonzero : coneCoordinates (k := k) (Fin.last 3) ≠ 0 := by
  change AdjoinRoot.mk coneEquation Polynomial.X ≠ 0
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (quad_monic _) Polynomial.X_ne_zero
    (by change (Polynomial.X : Polynomial (ConeBase k)).natDegree < (quadPolynomial
            (∑ i : Fin 3, (MvPolynomial.X i : ConeBase k) ^ 2)).natDegree
        rw [Polynomial.natDegree_X, quad_degree]
        decide)

private noncomputable def coneVertex : ConeRing k →+* k :=
  AdjoinRoot.lift (MvPolynomial.eval 0) 0 (by
    change Polynomial.eval₂ _ _ (quadPolynomial _) = _
    unfold quadPolynomial
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp [map_sum])

private theorem coneVertex_surjective : Function.Surjective (coneVertex (k := k)) := by
  intro r
  refine ⟨algebraMap (ConeBase k) (ConeRing k) (MvPolynomial.C r), ?_⟩
  change coneVertex (AdjoinRoot.of coneEquation (MvPolynomial.C r)) = r
  simp [coneVertex]

private noncomputable def affineVariety (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : Variety k where
  carrier := Spec (CommRingCat.of A)
  toSpec := Spec.map (CommRingCat.ofHom (algebraMap k A))
  integral := inferInstance
  finiteType := HasRingHomProperty.Spec_iff.mpr (by
    exact RingHom.finiteType_algebraMap.mpr inferInstance)
  quasiCompact := inferInstance
  separated := inferInstance

private theorem coneRing_finiteType : Algebra.FiniteType k (ConeRing k) := by
  apply Algebra.FiniteType.trans (S := ConeBase k) inferInstance
  exact Algebra.FiniteType.of_surjective (AdjoinRoot.mkₐ (coneEquation (k := k)))
    AdjoinRoot.mk_surjective

private noncomputable def coneVariety : Variety k := by
  letI : IsDomain (ConeRing k) := coneRing_domain
  letI : Algebra.FiniteType k (ConeRing k) := coneRing_finiteType
  exact affineVariety (ConeRing k)

private noncomputable def fieldPoint : Variety k where
  carrier := Spec (CommRingCat.of k)
  toSpec := 𝟙 _
  integral := inferInstance
  finiteType := inferInstance
  quasiCompact := inferInstance
  separated := inferInstance

private theorem fieldPoint_normal : Normal (fieldPoint (k := k)) := by
  intro x
  have hx : x = genericPoint (fieldPoint (k := k)).carrier := by
    exact @Subsingleton.elim (Spec (CommRingCat.of k)) inferInstance x
      (genericPoint (fieldPoint (k := k)).carrier)
  rw [hx]
  change IsIntegrallyClosed (fieldPoint (k := k)).carrier.functionField
  infer_instance

private noncomputable def vertexImmersion :
    (fieldPoint (k := k)).carrier ⟶ (coneVariety (k := k)).carrier :=
  Spec.map (CommRingCat.ofHom (coneVertex (k := k)))

private theorem vertexImmersion_closed : IsClosedImmersion (vertexImmersion (k := k)) :=
  IsClosedImmersion.spec_of_surjective _ coneVertex_surjective

private theorem vertexImmersion_overBase :
    OverBase (fieldPoint (k := k)) coneVariety vertexImmersion := by
  change Spec.map (CommRingCat.ofHom coneVertex) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (ConeRing k))) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext r
  change coneVertex (algebraMap k (ConeRing k) r) = r
  rw [IsScalarTower.algebraMap_apply k (ConeBase k) (ConeRing k)]
  change coneVertex (AdjoinRoot.of coneEquation (MvPolynomial.C r)) = r
  simp [coneVertex]

private theorem quad_one_irreducible : Irreducible (quadPolynomial (1 : k)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [quad_degree]
    decide
  · intro x hx
    change (quadPolynomial (1 : k)).eval x = 0 at hx
    simp only [quadPolynomial, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hx
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one)) hx

private abbrev ConeLineField (k : Type u) [Field k] := AdjoinRoot (quadPolynomial (1 : k))

private noncomputable def coneLineCoordinate (j : Fin 3) : Polynomial (ConeLineField k) :=
  if j = 0 then Polynomial.X else 0

private noncomputable def coneLineBaseMap : ConeBase k →+* Polynomial (ConeLineField k) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k (ConeLineField k))) coneLineCoordinate

private noncomputable def coneLineRoot : Polynomial (ConeLineField k) :=
  Polynomial.C (AdjoinRoot.root (quadPolynomial (1 : k))) * Polynomial.X

private noncomputable def coneLine : ConeRing k →+* Polynomial (ConeLineField k) :=
  AdjoinRoot.lift coneLineBaseMap coneLineRoot (by
    have h := AdjoinRoot.eval₂_root (quadPolynomial (1 : k))
    change Polynomial.eval₂ (AdjoinRoot.of (quadPolynomial (1 : k)))
      (AdjoinRoot.root (quadPolynomial (1 : k))) (Polynomial.X ^ 2 + Polynomial.C 1) = 0 at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, Polynomial.eval₂_C, map_one] at h
    have hsum : ∑ j : Fin 3, (coneLineCoordinate (k := k) j) ^ 2 = Polynomial.X ^ 2 := by
      simp [Fin.sum_univ_three, coneLineCoordinate]
    change Polynomial.eval₂ (coneLineBaseMap (k := k)) coneLineRoot
      (Polynomial.X ^ 2 + Polynomial.C (∑ j : Fin 3, (MvPolynomial.X j : ConeBase k) ^ 2)) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_sum]
    have hx (j : Fin 3) : coneLineBaseMap (k := k) (MvPolynomial.X j) = coneLineCoordinate j := by
      simp [coneLineBaseMap]
    simp only [map_pow, hx, hsum, coneLineRoot, mul_pow]
    calc
      _ = (Polynomial.C (AdjoinRoot.root (quadPolynomial (1 : k))) ^ 2 + 1) *
          (Polynomial.X : Polynomial (ConeLineField k)) ^ 2 := by rw [add_mul, one_mul]
      _ = 0 := by
        rw [← map_pow, ← map_one Polynomial.C, ← map_add, h, map_zero, zero_mul])

private theorem coneLine_at_zero :
    (Polynomial.evalRingHom (0 : ConeLineField k)).comp coneLine =
      (algebraMap k (ConeLineField k)).comp coneVertex := by
  apply AdjoinRoot.ringHom_ext
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [coneLine, coneLineBaseMap, coneVertex]
    · intro j
      simp only [RingHom.comp_apply, coneLine, AdjoinRoot.lift_of, coneLineBaseMap,
        MvPolynomial.eval₂Hom_X, coneVertex, MvPolynomial.eval_X, Pi.zero_apply, map_zero]
      by_cases hj : j = 0 <;> simp [coneLineCoordinate, hj]
  · simp [coneLine, coneLineRoot, coneVertex]

private theorem coneCoordinate_base_nonzero (j : Fin 3) :
    AdjoinRoot.of (coneEquation (k := k)) (MvPolynomial.X j) ≠ 0 := by
  change AdjoinRoot.mk coneEquation (Polynomial.C (MvPolynomial.X j)) ≠ 0
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (quad_monic _)
    (Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero j))
  change (Polynomial.C (MvPolynomial.X j : ConeBase k)).natDegree <
    (quadPolynomial (∑ i : Fin 3, (MvPolynomial.X i : ConeBase k) ^ 2)).natDegree
  rw [Polynomial.natDegree_C, quad_degree]
  decide

private theorem coneVertex_height : CodimensionAtLeastTwo
    (vertexImmersion (k := k) (genericPoint (fieldPoint (k := k)).carrier)) := by
  letI : IsDomain (ConeRing k) := coneRing_domain
  letI : Fact (Irreducible (quadPolynomial (1 : k))) := ⟨quad_one_irreducible⟩
  let P : Ideal (ConeRing k) := RingHom.ker (coneLine (k := k))
  let Q : Ideal (ConeRing k) := RingHom.ker (coneVertex (k := k))
  letI : P.IsPrime := RingHom.ker_isPrime _
  letI : Q.IsPrime := RingHom.ker_isPrime _
  have hP : (⊥ : Ideal (ConeRing k)) < P := by
    apply bot_lt_iff_ne_bot.mpr
    intro h
    have hx : AdjoinRoot.of (coneEquation (k := k)) (MvPolynomial.X 1) ∈ P := by
      change coneLine (AdjoinRoot.of (coneEquation (k := k)) (MvPolynomial.X 1)) = 0
      simp [coneLine, coneLineBaseMap, coneLineCoordinate]
    rw [h, Ideal.mem_bot] at hx
    exact coneCoordinate_base_nonzero 1 hx
  have hPQ : P < Q := by
    apply lt_of_le_not_ge
    · intro x hx
      change coneLine (k := k) x = 0 at hx
      change coneVertex (k := k) x = 0
      apply (algebraMap k (ConeLineField k)).injective
      have h := DFunLike.congr_fun (coneLine_at_zero (k := k)) x
      simpa only [RingHom.comp_apply, hx, map_zero] using h.symm
    · intro h
      have hx : AdjoinRoot.of (coneEquation (k := k)) (MvPolynomial.X 0) ∈ Q := by
        change coneVertex (AdjoinRoot.of (coneEquation (k := k)) (MvPolynomial.X 0)) = 0
        simp [coneVertex]
      have hh := h hx
      change coneLine (AdjoinRoot.of (coneEquation (k := k)) (MvPolynomial.X 0)) = 0 at hh
      simpa [coneLine, coneLineBaseMap, coneLineCoordinate] using hh
  let x : Spec (CommRingCat.of (ConeRing k)) :=
    vertexImmersion (k := k) (genericPoint (fieldPoint (k := k)).carrier)
  have hx : x.asIdeal = Q := by
    change Ideal.comap coneVertex (genericPoint (fieldPoint (k := k)).carrier).asIdeal = Q
    have hh : (genericPoint (fieldPoint (k := k)).carrier).asIdeal = ⊥ := by
      have he : genericPoint (fieldPoint (k := k)).carrier =
          (⊥ : PrimeSpectrum k) :=
        @Subsingleton.elim (Spec (CommRingCat.of k)) inferInstance _ _
      rw [he]
      rfl
    rw [hh]
    rfl
  change 1 < ringKrullDim ((Spec (CommRingCat.of (ConeRing k))).presheaf.stalk x)
  letI : x.asIdeal.IsPrime := (show PrimeSpectrum (ConeRing k) from x).isPrime
  have hdim : ringKrullDim ((Spec (CommRingCat.of (ConeRing k))).presheaf.stalk x) =
      (Q.height : WithBot ℕ∞) := by
    calc
      _ = ringKrullDim (Localization.AtPrime x.asIdeal) :=
        (Spec.stalkIso (CommRingCat.of (ConeRing k)) x).commRingCatIsoToRingEquiv.ringKrullDim
      _ = (x.asIdeal.height : WithBot ℕ∞) :=
        IsLocalization.AtPrime.ringKrullDim_eq_height _ _
      _ = _ := congrArg (fun I : Ideal (ConeRing k) => (I.height : WithBot ℕ∞)) hx
  rw [hdim]
  have h1 : 1 ≤ P.height := by
    simpa only [Ideal.height_bot, zero_add] using Ideal.height_add_one_le_of_lt_of_isPrime hP
  have h2 : (2 : ℕ∞) ≤ Q.height :=
    (add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hPQ)
  exact WithBot.coe_lt_coe.mpr ((by decide : (1 : ℕ∞) < 2).trans_le h2)

/- One affine chart of the blowup suffices for the given birational model.
Its coordinates satisfy 1 + u² + v² + w² = 0, and the exceptional divisor
is the zero section of the affine line over this quadric. -/
private abbrev QuadBase (k : Type u) [Field k] := MvPolynomial (Fin 2) k

private noncomputable def quadChartConstant : QuadBase k :=
  1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

private noncomputable def quadChartEquation : Polynomial (QuadBase k) :=
  quadPolynomial quadChartConstant

private abbrev QuadChart (k : Type u) [Field k] := AdjoinRoot (quadChartEquation (k := k))

private theorem quadChart_irreducible : Irreducible (quadChartEquation (k := k)) := by
  let b : Fin 3 → QuadBase k := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  have hb : ∑ j, b j ^ 2 = quadChartConstant := by
    simp [Fin.sum_univ_three, b, quadChartConstant, add_assoc]
  change Irreducible (quadPolynomial (quadChartConstant (k := k)))
  rw [← hb]
  exact quad_irreducible b ⟨0, by simp [b]⟩

private theorem quadChart_domain : IsDomain (QuadChart k) :=
  AdjoinRoot.isDomain_of_prime quadChart_irreducible.prime

private noncomputable def quadChartCoordinates : Fin 3 → QuadChart k :=
  Fin.lastCases (AdjoinRoot.root quadChartEquation)
    (fun j => AdjoinRoot.of quadChartEquation (MvPolynomial.X j))

private theorem quadChart_relation : 1 + ∑ j, (quadChartCoordinates (k := k) j) ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (quadChartEquation (k := k))
  change Polynomial.eval₂ (AdjoinRoot.of quadChartEquation) (AdjoinRoot.root quadChartEquation)
    (Polynomial.X ^ 2 + Polynomial.C (quadChartConstant (k := k))) = 0 at h
  rw [Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  simp only [quadChartConstant, map_add, map_pow, map_one] at h
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
  simp only [quadChartCoordinates, Fin.lastCases_castSucc, Fin.lastCases_last]
  linear_combination h

private noncomputable def chartMapBase : ConeBase k →+* Polynomial (QuadChart k) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k (QuadChart k)))
    (fun j => Polynomial.X * Polynomial.C (quadChartCoordinates j))

private noncomputable def chartMap : ConeRing k →+* Polynomial (QuadChart k) :=
  AdjoinRoot.lift chartMapBase Polynomial.X (by
    change Polynomial.eval₂ chartMapBase Polynomial.X
      (Polynomial.X ^ 2 + Polynomial.C (∑ j : Fin 3, (MvPolynomial.X j : ConeBase k) ^ 2)) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hx (j : Fin 3) : chartMapBase (k := k) (MvPolynomial.X j) =
        Polynomial.X * Polynomial.C (quadChartCoordinates j) := by simp [chartMapBase]
    rw [map_sum]
    simp only [map_pow chartMapBase, hx, mul_pow]
    rw [← Finset.mul_sum]
    simp only [← map_pow, ← map_sum]
    calc
      _ = Polynomial.X ^ 2 * Polynomial.C (1 + ∑ j, quadChartCoordinates j ^ 2) := by
        rw [map_add, map_one, mul_add, mul_one]
      _ = 0 := by rw [quadChart_relation, map_zero, mul_zero])

private theorem chartMap_root : chartMap (AdjoinRoot.root (coneEquation (k := k))) = Polynomial.X :=
  AdjoinRoot.lift_root _

private theorem chartMap_base_X (j : Fin 3) :
    chartMap (AdjoinRoot.of (coneEquation (k := k)) (MvPolynomial.X j)) =
      Polynomial.X * Polynomial.C (quadChartCoordinates j) := by
  simp [chartMap, chartMapBase]

private theorem chartMap_at_zero :
    (Polynomial.evalRingHom (0 : QuadChart k)).comp chartMap =
      (algebraMap k (QuadChart k)).comp coneVertex := by
  apply AdjoinRoot.ringHom_ext
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [chartMap, chartMapBase, coneVertex]
    · intro j
      simp [chartMap_base_X, coneVertex]
  · simp [chartMap_root, coneVertex]

private abbrev ConeAway (k : Type u) [Field k] :=
  Localization.Away (AdjoinRoot.root (coneEquation (k := k)))

private abbrev ChartAway (k : Type u) [Field k] :=
  Localization.Away (Polynomial.X : Polynomial (QuadChart k))

private noncomputable def coneDirection (j : Fin 3) : ConeAway k :=
  algebraMap (ConeRing k) (ConeAway k) (AdjoinRoot.of coneEquation (MvPolynomial.X j)) *
    IsLocalization.Away.invSelf (S := ConeAway k) (AdjoinRoot.root (coneEquation (k := k)))

private theorem coneDirection_cancel (j : Fin 3) :
    algebraMap (ConeRing k) (ConeAway k) (AdjoinRoot.root coneEquation) *
      coneDirection j = algebraMap (ConeRing k) (ConeAway k)
        (AdjoinRoot.of coneEquation (MvPolynomial.X j)) := by
  dsimp [coneDirection]
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

private theorem coneDirection_relation : 1 + ∑ j, (coneDirection (k := k) j) ^ 2 = 0 := by
  let η := algebraMap (ConeRing k) (ConeAway k)
  let t := AdjoinRoot.root (coneEquation (k := k))
  have ht : IsUnit (η t) := IsLocalization.Away.algebraMap_isUnit t
  apply (IsUnit.mul_left_injective (ht.pow 2) :
    Function.Injective (fun y : ConeAway k => y * (η t) ^ 2))
  change (1 + ∑ j, coneDirection j ^ 2) * η t ^ 2 = 0 * η t ^ 2
  rw [add_mul, one_mul, zero_mul, Finset.sum_mul]
  calc
    _ = η t ^ 2 + ∑ j : Fin 3, η (AdjoinRoot.of coneEquation (MvPolynomial.X j)) ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_pow, mul_comm, coneDirection_cancel]
    _ = 0 := by
      have h := coneCoordinates_relation (k := k)
      rw [Fin.sum_univ_castSucc] at h
      simp only [coneCoordinates, Fin.lastCases_castSucc, Fin.lastCases_last] at h
      rw [add_comm] at h
      change t ^ 2 + ∑ j : Fin 3, AdjoinRoot.of coneEquation (MvPolynomial.X j) ^ 2 = 0 at h
      simpa only [map_add, map_pow, map_sum, map_zero] using congrArg η h

private noncomputable def directionsBaseMap : QuadBase k →+* ConeAway k :=
  MvPolynomial.eval₂Hom (algebraMap k (ConeAway k)) (fun j => coneDirection j.castSucc)

private noncomputable def directionsMap : QuadChart k →+* ConeAway k :=
  AdjoinRoot.lift directionsBaseMap (coneDirection (Fin.last 2)) (by
    change Polynomial.eval₂ directionsBaseMap (coneDirection (Fin.last 2))
      (Polynomial.X ^ 2 + Polynomial.C (quadChartConstant (k := k))) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have h := coneDirection_relation (k := k)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_two] at h
    have hx (j : Fin 2) : directionsBaseMap (k := k) (MvPolynomial.X j) = coneDirection j.castSucc := by
      simp [directionsBaseMap]
    simp only [quadChartConstant, map_add, map_one, map_pow, hx]
    linear_combination h)

private theorem directionsMap_coordinate (j : Fin 3) :
    directionsMap (quadChartCoordinates (k := k) j) = coneDirection j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [show quadChartCoordinates (k := k) (Fin.last 2) = AdjoinRoot.root quadChartEquation from
        Fin.lastCases_last ..]
    exact AdjoinRoot.lift_root _
  · rw [show quadChartCoordinates (k := k) i.castSucc = AdjoinRoot.of quadChartEquation (MvPolynomial.X i) from
        Fin.lastCases_castSucc ..]
    simp [directionsMap, directionsBaseMap]

private noncomputable def chartBack : Polynomial (QuadChart k) →+* ConeAway k :=
  Polynomial.eval₂RingHom directionsMap (algebraMap (ConeRing k) (ConeAway k)
    (AdjoinRoot.root coneEquation))

private theorem chartBack_C (z : QuadChart k) : chartBack (Polynomial.C z) = directionsMap z :=
  Polynomial.eval₂_C _ _

private theorem chartBack_X : chartBack (Polynomial.X : Polynomial (QuadChart k)) =
    algebraMap (ConeRing k) (ConeAway k) (AdjoinRoot.root coneEquation) :=
  Polynomial.eval₂_X _ _

private theorem chartBack_comp : chartBack.comp (chartMap (k := k)) =
    algebraMap (ConeRing k) (ConeAway k) := by
  apply AdjoinRoot.ringHom_ext
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, chartMap, AdjoinRoot.lift_of, chartMapBase,
        MvPolynomial.eval₂Hom_C, chartBack_C, RingHom.comp_apply]
      change directionsMap (AdjoinRoot.of quadChartEquation (MvPolynomial.C r)) = _
      simp only [directionsMap, AdjoinRoot.lift_of, directionsBaseMap, MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply, chartMap_base_X, map_mul]
      rw [chartBack_X, chartBack_C, directionsMap_coordinate, coneDirection_cancel]
      rfl
  · simp only [RingHom.comp_apply, chartMap_root, chartBack_X]

private noncomputable def localizedChartMap : ConeAway k →+* ChartAway k :=
  IsLocalization.Away.lift (AdjoinRoot.root coneEquation)
    (g := (algebraMap (Polynomial (QuadChart k)) (ChartAway k)).comp chartMap)
    (by simpa only [RingHom.comp_apply, chartMap_root] using
      IsLocalization.Away.algebraMap_isUnit (S := ChartAway k) Polynomial.X)

private noncomputable def localizedChartBack : ChartAway k →+* ConeAway k :=
  IsLocalization.Away.lift Polynomial.X (g := chartBack)
    (by rw [chartBack_X]; exact IsLocalization.Away.algebraMap_isUnit _)

private theorem localizedChartMap_comp : localizedChartMap.comp (algebraMap (ConeRing k) (ConeAway k)) =
    (algebraMap (Polynomial (QuadChart k)) (ChartAway k)).comp chartMap :=
  IsLocalization.Away.lift_comp _ _

private theorem localizedChartBack_comp : localizedChartBack.comp
    (algebraMap (Polynomial (QuadChart k)) (ChartAway k)) = chartBack :=
  IsLocalization.Away.lift_comp _ _

private theorem localizedChartBack_left : localizedChartBack.comp (localizedChartMap (k := k)) =
    RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (AdjoinRoot.root (coneEquation (k := k))))
  rw [RingHom.comp_assoc, localizedChartMap_comp, ← RingHom.comp_assoc,
    localizedChartBack_comp, chartBack_comp, RingHom.id_comp]

set_option maxHeartbeats 400000 in
private theorem localizedChartMap_direction (j : Fin 3) :
    localizedChartMap (coneDirection (k := k) j) =
      algebraMap (Polynomial (QuadChart k)) (ChartAway k) (Polynomial.C (quadChartCoordinates j)) := by
  let ψ := algebraMap (Polynomial (QuadChart k)) (ChartAway k)
  have ht : IsUnit (ψ Polynomial.X) := IsLocalization.Away.algebraMap_isUnit _
  apply (IsUnit.mul_left_injective ht : Function.Injective (fun y => y * ψ Polynomial.X))
  have h (x : ConeRing k) : localizedChartMap (algebraMap (ConeRing k) (ConeAway k) x) =
      ψ (chartMap x) := DFunLike.congr_fun localizedChartMap_comp x
  have hx := congrArg (localizedChartMap (k := k)) (coneDirection_cancel (k := k) j)
  simpa only [map_mul, h, chartMap_root, chartMap_base_X, mul_comm] using hx

private theorem localizedChartBack_right : localizedChartMap.comp (localizedChartBack (k := k)) =
    RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (QuadChart k)))
  rw [RingHom.comp_assoc, localizedChartBack_comp, RingHom.id_comp]
  apply Polynomial.ringHom_ext
  · have h : localizedChartMap.comp directionsMap =
        (algebraMap (Polynomial (QuadChart k)) (ChartAway k)).comp Polynomial.C := by
      apply AdjoinRoot.ringHom_ext
      · apply MvPolynomial.ringHom_ext
        · intro r
          change localizedChartMap (directionsMap (AdjoinRoot.of quadChartEquation (MvPolynomial.C r))) = _
          simp only [directionsMap, AdjoinRoot.lift_of, directionsBaseMap, MvPolynomial.eval₂Hom_C]
          have hr := DFunLike.congr_fun localizedChartMap_comp (algebraMap k (ConeRing k) r)
          change localizedChartMap (algebraMap k (ConeAway k) r) =
            algebraMap (Polynomial (QuadChart k)) (ChartAway k)
              (chartMap (AdjoinRoot.of coneEquation (MvPolynomial.C r))) at hr
          change localizedChartMap (algebraMap k (ConeAway k) r) =
            algebraMap (Polynomial (QuadChart k)) (ChartAway k) (Polynomial.C (algebraMap k (QuadChart k) r))
          simpa only [RingHom.comp_apply, chartMap, AdjoinRoot.lift_of, chartMapBase,
            MvPolynomial.eval₂Hom_C] using hr
        · intro j
          have hc : quadChartCoordinates (k := k) j.castSucc =
              AdjoinRoot.of quadChartEquation (MvPolynomial.X j) := Fin.lastCases_castSucc ..
          simpa only [RingHom.comp_apply, hc] using
            (show localizedChartMap (directionsMap (quadChartCoordinates (k := k) j.castSucc)) =
              algebraMap (Polynomial (QuadChart k)) (ChartAway k) (Polynomial.C (quadChartCoordinates j.castSucc)) by
              rw [directionsMap_coordinate, localizedChartMap_direction])
      · change localizedChartMap (directionsMap (quadChartCoordinates (k := k) (Fin.last 2))) =
          algebraMap (Polynomial (QuadChart k)) (ChartAway k) (Polynomial.C (quadChartCoordinates (Fin.last 2)))
        rw [directionsMap_coordinate, localizedChartMap_direction]
    intro x
    simpa only [RingHom.comp_apply, chartBack_C] using DFunLike.congr_fun h x
  · change localizedChartMap (chartBack Polynomial.X) = _
    rw [chartBack_X]
    change (localizedChartMap.comp (algebraMap (ConeRing k) (ConeAway k)))
      (AdjoinRoot.root coneEquation) = _
    rw [localizedChartMap_comp, RingHom.comp_apply, chartMap_root]

private noncomputable def chartAwayEquiv : ConeAway k ≃+* ChartAway k :=
  RingEquiv.ofRingHom localizedChartMap localizedChartBack localizedChartBack_right localizedChartBack_left

private theorem quadChart_finiteType : Algebra.FiniteType k (QuadChart k) := by
  apply Algebra.FiniteType.trans (S := QuadBase k) inferInstance
  exact Algebra.FiniteType.of_surjective (AdjoinRoot.mkₐ (quadChartEquation (k := k)))
    AdjoinRoot.mk_surjective

private noncomputable def quadChartLift {B : Type u} [CommRing B] [Algebra k B]
    (v : Fin 3 → B) (hv : 1 + ∑ j, v j ^ 2 = 0) : QuadChart k →ₐ[k] B := by
  let g : QuadBase k →+* B := MvPolynomial.eval₂Hom (algebraMap k B) (v ·.castSucc)
  have h (j : Fin 2) : g (MvPolynomial.X j) = v j.castSucc := by simp [g]
  let φ := AdjoinRoot.lift (f := quadChartEquation (k := k)) g (v (Fin.last 2)) (by
    change Polynomial.eval₂ g (v (Fin.last 2)) (Polynomial.X ^ 2 + Polynomial.C quadChartConstant) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_two] at hv
    simp only [quadChartConstant, map_add, map_one, map_pow, h]
    linear_combination hv)
  exact ⟨φ, fun a => by
    change φ (AdjoinRoot.of quadChartEquation (MvPolynomial.C a)) = _
    simp [φ, g]⟩

private theorem quadChartLift_coordinates {B : Type u} [CommRing B] [Algebra k B]
    (v : Fin 3 → B) (hv : 1 + ∑ j, v j ^ 2 = 0) (j : Fin 3) :
    quadChartLift (k := k) v hv (quadChartCoordinates j) = v j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [show quadChartCoordinates (k := k) (Fin.last 2) = AdjoinRoot.root quadChartEquation from
        Fin.lastCases_last ..]
    simp [quadChartLift]
  · simp [quadChartLift, quadChartCoordinates]

private theorem quadChart_algHom_ext {B : Type u} [CommRing B] [Algebra k B]
    (f g : QuadChart k →ₐ[k] B) (h : ∀ j, f (quadChartCoordinates j) = g (quadChartCoordinates j)) :
    f = g := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply MvPolynomial.ringHom_ext
    · intro a
      change f (algebraMap k _ a) = g (algebraMap k _ a)
      rw [AlgHom.commutes, AlgHom.commutes]
    · intro j
      change f (AdjoinRoot.of quadChartEquation (MvPolynomial.X j)) =
        g (AdjoinRoot.of quadChartEquation (MvPolynomial.X j))
      simpa only [quadChartCoordinates, Fin.lastCases_castSucc] using h j.castSucc
  · change f (AdjoinRoot.root quadChartEquation) = g (AdjoinRoot.root quadChartEquation)
    simpa only [quadChartCoordinates, Fin.lastCases_last] using h (Fin.last 2)

private theorem quadChart_formallySmooth : Algebra.FormallySmooth k (QuadChart k) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI f
  let φ := Ideal.Quotient.mkₐ k I
  choose v hv using fun j : Fin 3 =>
    Ideal.Quotient.mk_surjective (I := I) (f (quadChartCoordinates j))
  have hv' (j : Fin 3) : φ (v j) = f (quadChartCoordinates j) := hv j
  let d := 1 + ∑ j, v j ^ 2
  have hφd : φ d = 0 := by
    simp only [d, map_add, map_one, map_sum, map_pow, hv']
    simpa only [map_add, map_one, map_sum, map_pow, map_zero] using congrArg f quadChart_relation
  have hd : d ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hφd
  have hd2 : d ^ 2 = 0 := Ideal.mem_bot.mp (hI ▸ Ideal.pow_mem_pow hd 2)
  let a := algebraMap k B (2 : k)⁻¹
  have ha : 2 * a = 1 := by
    dsimp only [a]
    rw [← map_ofNat (algebraMap k B) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hfactor : (1 + a * d) ^ 2 = 1 + d := by
    calc
      _ = 1 + (2 * a) * d + a ^ 2 * d ^ 2 := by ring
      _ = _ := by rw [ha, hd2, mul_zero, add_zero, one_mul]
  let w (j : Fin 3) := (1 + a * d) * v j
  have hw : 1 + ∑ j, w j ^ 2 = 0 := by
    simp only [w, mul_pow, hfactor, ← Finset.mul_sum]
    calc
      _ = 1 + (1 + d) * (d - 1) := by
        have h : d - 1 = ∑ j, v j ^ 2 := by simp [d]
        rw [h]
      _ = d ^ 2 := by ring
      _ = 0 := hd2
  refine ⟨quadChartLift w hw, quadChart_algHom_ext _ _ (fun j => ?_)⟩
  change φ (quadChartLift w hw (quadChartCoordinates j)) = _
  rw [quadChartLift_coordinates]
  simpa only [w, map_mul, map_add, map_one, hφd, mul_zero, add_zero, one_mul] using hv' j

private theorem quadChart_polynomial_smooth : Algebra.Smooth k (Polynomial (QuadChart k)) := by
  letI : Algebra.FiniteType k (QuadChart k) := quadChart_finiteType
  letI : Algebra.FormallySmooth k (QuadChart k) := quadChart_formallySmooth
  letI : Algebra.Smooth k (QuadChart k) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  letI : Algebra.Smooth (QuadChart k) (Polynomial (QuadChart k)) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k (QuadChart k) (Polynomial (QuadChart k))

private noncomputable def coneExceptionalChart : Variety k := by
  letI : IsDomain (QuadChart k) := quadChart_domain
  letI : Algebra.FiniteType k (QuadChart k) := quadChart_finiteType
  exact affineVariety (Polynomial (QuadChart k))

private noncomputable def coneExceptionalDivisor : Variety k := by
  letI : IsDomain (QuadChart k) := quadChart_domain
  letI : Algebra.FiniteType k (QuadChart k) := quadChart_finiteType
  exact affineVariety (QuadChart k)

private noncomputable def coneChartMorphism :
    (coneExceptionalChart (k := k)).carrier ⟶ (coneVariety (k := k)).carrier :=
  Spec.map (CommRingCat.ofHom chartMap)

private noncomputable def coneExceptionalImmersion :
    (coneExceptionalDivisor (k := k)).carrier ⟶ (coneExceptionalChart (k := k)).carrier :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

private theorem coneChart_overBase : OverBase (coneExceptionalChart (k := k)) coneVariety coneChartMorphism := by
  change Spec.map (CommRingCat.ofHom chartMap) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (ConeRing k))) =
    Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial (QuadChart k))))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change chartMap (AdjoinRoot.of coneEquation (MvPolynomial.C r)) =
    Polynomial.C (algebraMap k (QuadChart k) r)
  simp [chartMap, chartMapBase]

private theorem coneChart_birational : Birational (coneChartMorphism (k := k)) := by
  letI : IsDomain (QuadChart k) := quadChart_domain
  letI : IsDomain (ChartAway k) := Localization.Away.isDomain Polynomial.X_ne_zero
  let U := Spec (CommRingCat.of (ChartAway k))
  let ι : U ⟶ (coneExceptionalChart (k := k)).carrier :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (QuadChart k)) (ChartAway k)))
  have hι : IsOpenImmersion ι := IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial (QuadChart k))
  have hbc : ι ≫ coneChartMorphism =
      Spec.map (CommRingCat.ofHom (chartAwayEquiv (k := k)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ConeRing k) (ConeAway k))) := by
    change ι ≫ Spec.map (CommRingCat.ofHom chartMap) = _
    dsimp only [ι]
    calc
      _ = Spec.map (CommRingCat.ofHom chartMap ≫
          CommRingCat.ofHom (algebraMap (Polynomial (QuadChart k)) (ChartAway k))) :=
        (Spec.map_comp _ _).symm
      _ = Spec.map (CommRingCat.ofHom (algebraMap (ConeRing k) (ConeAway k)) ≫
          CommRingCat.ofHom (chartAwayEquiv (k := k)).toRingHom) :=
        congrArg Spec.map (CommRingCat.hom_ext localizedChartMap_comp.symm)
      _ = _ := Spec.map_comp _ _
  refine ⟨U, ⟨(⊥ : PrimeSpectrum (ChartAway k))⟩, ι, hι, ?_⟩
  rw [hbc]
  letI : IsIso (CommRingCat.ofHom (chartAwayEquiv (k := k)).toRingHom) :=
    (chartAwayEquiv (k := k)).toCommRingCatIso.isIso_hom
  have hright : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (ConeRing k) (ConeAway k)))) :=
    IsOpenImmersion.of_isLocalization (AdjoinRoot.root (coneEquation (k := k)))
  have hleft : IsOpenImmersion (Spec.map (CommRingCat.ofHom (chartAwayEquiv (k := k)).toRingHom)) :=
    IsOpenImmersion.of_isIso _
  exact @IsOpenImmersion.comp _ _ _ _ _ hleft hright

private theorem coneExceptional_prime : PrimeDivisor (coneExceptionalDivisor (k := k))
    coneExceptionalChart coneExceptionalImmersion := by
  letI : IsDomain (QuadChart k) := quadChart_domain
  letI : Algebra.FiniteType k (QuadChart k) := quadChart_finiteType
  let ε := Polynomial.evalRingHom (0 : QuadChart k)
  letI : IsNoetherianRing (Polynomial (QuadChart k)) :=
    Algebra.FiniteType.isNoetherianRing k _
  refine ⟨?_, IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ε) (fun z => ⟨Polynomial.C z, by simp [ε]⟩), ?_⟩
  · change Spec.map (CommRingCat.ofHom ε) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial (QuadChart k)))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (QuadChart k)))
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact Polynomial.eval_C
  · let y := coneExceptionalImmersion (genericPoint (coneExceptionalDivisor (k := k)).carrier)
    change ringKrullDim ((Spec (CommRingCat.of (Polynomial (QuadChart k)))).presheaf.stalk y) = 1
    letI : y.asIdeal.IsPrime := (show PrimeSpectrum (Polynomial (QuadChart k)) from y).isPrime
    have h : y.asIdeal = Ideal.span {Polynomial.X} := by
      change Ideal.comap ε (genericPoint (Spec (CommRingCat.of (QuadChart k)))).asIdeal = _
      simp [genericPoint_eq_bot_of_affine, ← RingHom.ker_eq_comap_bot, ε, Polynomial.ker_evalRingHom]
    have hheight : y.asIdeal.height = 1 := by
      rw [h]
      apply Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
      exact Polynomial.not_isUnit_X
    calc
      _ = ringKrullDim (Localization.AtPrime y.asIdeal) :=
        (Spec.stalkIso (CommRingCat.of (Polynomial (QuadChart k))) y).commRingCatIsoToRingEquiv.ringKrullDim
      _ = (y.asIdeal.height : WithBot ℕ∞) := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
      _ = _ := by simp [hheight]

private theorem coneExceptional_factors :
    coneExceptionalImmersion (k := k) ≫ coneChartMorphism =
      (coneExceptionalDivisor (k := k)).toSpec ≫ vertexImmersion := by
  change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : QuadChart k))) ≫
    Spec.map (CommRingCat.ofHom chartMap) =
    Spec.map (CommRingCat.ofHom (algebraMap k (QuadChart k))) ≫ Spec.map (CommRingCat.ofHom coneVertex)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext chartMap_at_zero

private theorem quad_root_sq {B : Type u} [CommRing B] (q : B) :
    AdjoinRoot.root (quadPolynomial q) ^ 2 = -(algebraMap B _ q) := by
  change AdjoinRoot.root (quadPolynomial q) ^ 2 = -AdjoinRoot.of (quadPolynomial q) q
  have h := AdjoinRoot.eval₂_root (quadPolynomial q)
  change Polynomial.eval₂ (AdjoinRoot.of (quadPolynomial q)) (AdjoinRoot.root (quadPolynomial q))
    (Polynomial.X ^ 2 + Polynomial.C q) = 0 at h
  simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, eq_neg_iff_add_eq_zero] using h

private theorem quad_span {B : Type u} [CommRing B] [Nontrivial B] (q : B)
    (z : AdjoinRoot (quadPolynomial q)) :
    ∃ a b : B, z = algebraMap B _ a + algebraMap B _ b * AdjoinRoot.root (quadPolynomial q) := by
  let P := AdjoinRoot.powerBasis' (quad_monic q)
  have hd : P.dim = 2 := quad_degree q
  let b := P.basis.reindex (finCongr hd)
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  have h := b.sum_repr z
  rw [Fin.sum_univ_two] at h
  have hidx (i : Fin 2) : b i = AdjoinRoot.root (quadPolynomial q) ^ i.val := by
    dsimp only [b]
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    simp [P]
  simpa [hidx, Algebra.smul_def] using h.symm

private theorem quad_linear_independent {B : Type u} [CommRing B] [Nontrivial B]
    (q a b : B) (h : algebraMap B _ a + algebraMap B _ b * AdjoinRoot.root (quadPolynomial q) = 0) :
    a = 0 ∧ b = 0 := by
  let P := AdjoinRoot.powerBasis' (quad_monic q)
  have hd : P.dim = 2 := quad_degree q
  let basis := P.basis.reindex (finCongr hd)
  have hidx (i : Fin 2) : basis i = AdjoinRoot.root (quadPolynomial q) ^ i.val := by
    dsimp only [basis]
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    simp [P]
  have he : algebraMap B _ a + algebraMap B _ b * AdjoinRoot.root (quadPolynomial q) =
      a • basis 0 + b • basis 1 := by simp [hidx, Algebra.smul_def]
  rw [he] at h
  have h0 := congrArg (fun x => basis.repr x 0) h
  have h1 := congrArg (fun x => basis.repr x 1) h
  exact ⟨by simpa using h0, by simpa using h1⟩

private theorem integral_div_of_squarefree {B : Type u} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] {q : B} (hq : Squarefree q) (b : FractionRing B)
    (hb : IsIntegral B (algebraMap B (FractionRing B) q * b ^ 2)) :
    ∃ c : B, algebraMap B (FractionRing B) c = b := by
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb
  let a := IsFractionRing.num B b
  let d : B := IsFractionRing.den B b
  let η := algebraMap B (FractionRing B)
  have hfrac : η a / η d = b := IsFractionRing.mk'_num_den' B b
  have hd' : η d ≠ 0 := (map_ne_zero_iff η (IsFractionRing.injective B _)).mpr
    (nonZeroDivisors.ne_zero (IsFractionRing.den B b).2)
  have hh : c * d ^ 2 = q * a ^ 2 := by
    apply IsFractionRing.injective B (FractionRing B)
    change η (c * d ^ 2) = η (q * a ^ 2)
    rw [map_mul, map_pow, hc, ← hfrac, div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hd'), map_mul, map_pow]
  have hdiv : d * d ∣ q * (a * a) := ⟨c, by simpa [pow_two, mul_comm, mul_left_comm] using hh.symm⟩
  have had : d ∣ a * a := hq.dvd_of_squarefree_of_mul_dvd_mul_right hdiv
  have hr : IsRelPrime (a ^ 2) d := (IsFractionRing.num_den_reduced B b).pow_left
  have hu := hr.symm.isUnit_of_dvd (show d ∣ a ^ 2 by simpa [pow_two] using had)
  refine ⟨a * (↑hu.unit⁻¹ : B), ?_⟩
  rw [← hfrac, map_mul, div_eq_mul_inv]
  congr 1
  apply (mul_left_injective₀ hd' : Function.Injective (fun x => x * η d))
  change η (↑hu.unit⁻¹ : B) * η d = (η d)⁻¹ * η d
  rw [inv_mul_cancel₀ hd', ← map_mul, hu.val_inv_mul, map_one]

private theorem quad_integrallyClosed {B : Type u} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] {q : B} (hq : Squarefree q) (h2 : IsUnit (2 : B))
    (hi : Irreducible (quadPolynomial q)) : IsIntegrallyClosed (AdjoinRoot (quadPolynomial q)) := by
  let F := FractionRing B
  let Q := AdjoinRoot (quadPolynomial q)
  let d := algebraMap B F q
  let L := AdjoinRoot (quadPolynomial d)
  have hm : (quadPolynomial q).map (algebraMap B F) = quadPolynomial d := by simp [quadPolynomial, d]
  letI : Fact (Irreducible (quadPolynomial d)) := ⟨hm ▸
    ((quad_monic q).irreducible_iff_irreducible_map_fraction_map (K := F)).mp hi⟩
  let r := AdjoinRoot.root (quadPolynomial d)
  let η := algebraMap F L
  have hr : r ^ 2 = -(η d) := quad_root_sq d
  let ψ : Q →+* L := AdjoinRoot.lift (algebraMap B L) r (by
    change Polynomial.eval₂ (algebraMap B L) r (Polynomial.X ^ 2 + Polynomial.C q) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      hr, IsScalarTower.algebraMap_apply B F L, neg_add_cancel])
  have hψ (b : B) : ψ (algebraMap B Q b) = algebraMap B L b := AdjoinRoot.lift_of _
  have hψr : ψ (AdjoinRoot.root (quadPolynomial q)) = r := AdjoinRoot.lift_root _
  letI : Algebra Q L := ψ.toAlgebra
  letI : IsScalarTower B Q L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun b => (hψ b).symm)
  have hψinj : Function.Injective ψ := by
    intro x y he
    have hz : ψ (x - y) = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨a, b, hab⟩ := quad_span q (x - y)
    rw [hab, map_add, map_mul, hψ, hψ, hψr, IsScalarTower.algebraMap_apply B F L a,
      IsScalarTower.algebraMap_apply B F L b] at hz
    obtain ⟨ha, hb⟩ := quad_linear_independent d _ _ hz
    have hzero (c : B) (hc : algebraMap B F c = 0) : c = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective B F)).mp hc
    apply sub_eq_zero.mp
    simp [hab, hzero _ ha, hzero _ hb]
  letI : FaithfulSMul Q L := (faithfulSMul_iff_algebraMap_injective Q L).mpr hψinj
  suffices h : IsIntegrallyClosedIn Q L from
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn Q L
  refine ⟨hψinj, ?_⟩
  intro z
  constructor
  · intro hz
    letI : Module.Finite B Q := Module.Finite.of_basis (AdjoinRoot.powerBasis' (quad_monic q)).basis
    letI : Algebra.IsIntegral B Q := Algebra.IsIntegral.of_finite B Q
    have hzB : IsIntegral B z := isIntegral_trans (A := Q) z hz
    obtain ⟨a, b, rfl⟩ := quad_span d z
    change IsIntegral B (η a + η b * r) at hzB
    let σ : L →ₐ[F] L := AdjoinRoot.liftAlgHom _ (Algebra.ofId F L) (-r) (by
      change Polynomial.eval₂ η (-r) (Polynomial.X ^ 2 + Polynomial.C d) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        neg_sq, hr, neg_add_cancel])
    have hσr : σ r = -r := AdjoinRoot.liftAlgHom_root ..
    have hneg : IsIntegral B (σ (η a + η b * r)) := hzB.map (σ.restrictScalars B)
    simp only [map_add, map_mul, η, AlgHom.commutes, hσr] at hneg
    rw [mul_neg] at hneg
    have ha2 := hzB.add hneg
    have hsum : (η a + η b * r) + (η a + -(η b * r)) = η (2 * a) := by
      simp only [map_mul, map_ofNat]; ring
    rw [hsum] at ha2
    have ha2' := ha2.tower_bot η.injective
    have htwo : algebraMap B F (↑h2.unit⁻¹ : B) * ((2 : F) * a) = a := by
      rw [← mul_assoc, ← map_ofNat (algebraMap B F) 2, ← map_mul,
        h2.val_inv_mul, map_one, one_mul]
    have haB : IsIntegral B a := by
      rw [← htwo]
      exact isIntegral_algebraMap.mul ha2'
    have hai : IsIntegral B (η a) := haB.map ((Algebra.ofId F L).restrictScalars B)
    have hs := (hzB.sub hai).pow 2
    have hb2 : (η a + η b * r - η a) ^ 2 = -η (d * b ^ 2) := by
      rw [add_sub_cancel_left, mul_pow, hr, mul_neg, map_mul, map_pow, mul_comm (η b ^ 2)]
    change IsIntegral B ((η a + η b * r - η a) ^ 2) at hs
    rw [hb2] at hs
    have hbB : IsIntegral B (d * b ^ 2) := by
      apply IsIntegral.tower_bot η.injective
      simpa using hs.neg
    obtain ⟨A, hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp haB
    obtain ⟨B', hB'⟩ := integral_div_of_squarefree hq b hbB
    refine ⟨algebraMap B Q A + algebraMap B Q B' * AdjoinRoot.root (quadPolynomial q), ?_⟩
    change ψ _ = _
    rw [map_add, map_mul, hψ, hψ, hψr, IsScalarTower.algebraMap_apply B F L A,
      IsScalarTower.algebraMap_apply B F L B', hA, hB']
  · rintro ⟨z, rfl⟩
    exact isIntegral_algebraMap

private theorem sum_squares_squarefree {σ : Type*} [Fintype σ] [DecidableEq σ]
    {k : Type u} [Field k] [CharZero k] (i j : σ) (hij : i ≠ j) (c : k) :
    Squarefree (MvPolynomial.C c + ∑ l : σ, (MvPolynomial.X l : MvPolynomial σ k) ^ 2) := by
  intro d hd
  let q : MvPolynomial σ k := MvPolynomial.C c + ∑ l : σ, MvPolynomial.X l ^ 2
  obtain ⟨e, he⟩ := hd
  change q = (d * d) * e at he
  have hdD (l : σ) : d ∣ MvPolynomial.pderiv l q := by
    rw [he, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    exact ⟨(2 * MvPolynomial.pderiv l d) * e + d * MvPolynomial.pderiv l e, by ring⟩
  have hD (l : σ) : MvPolynomial.pderiv l q = 2 * MvPolynomial.X l := by
    dsimp only [q]
    rw [map_add, MvPolynomial.pderiv_C, zero_add, map_sum, Finset.sum_eq_single l]
    · simp [MvPolynomial.pderiv_pow]
    · intro l' _ hl; simp [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hl]
    · simp
  have hu : IsUnit (2 : MvPolynomial σ k) := by
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : k) ≠ 0)).map
      (MvPolynomial.C : k →+* MvPolynomial σ k))
  have hXd (l : σ) : d ∣ (MvPolynomial.X l : MvPolynomial σ k) := by
    apply hu.dvd_mul_left.mp
    rw [← hD l]
    exact hdD l
  obtain ⟨a, ha⟩ := hXd i
  rcases (MvPolynomial.X_prime (R := k) (i := i)).irreducible.isUnit_or_isUnit ha with hd | ha'
  · exact hd
  · have hx : (MvPolynomial.X i : MvPolynomial σ k) ∣ d * a := by rw [← ha]
    exact (hij (MvPolynomial.X_dvd_X.mp ((ha'.dvd_mul_right.mp hx).trans (hXd j)))).elim

private theorem coneRing_integrallyClosed : IsIntegrallyClosed (ConeRing k) := by
  apply quad_integrallyClosed
  · simpa using sum_squares_squarefree (k := k) (0 : Fin 3) 1 (by decide) 0
  · simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : k) ≠ 0)).map
      (MvPolynomial.C : k →+* ConeBase k))
  · exact quad_irreducible MvPolynomial.X ⟨0, MvPolynomial.X_ne_zero 0⟩

private theorem quadChart_integrallyClosed : IsIntegrallyClosed (QuadChart k) := by
  apply quad_integrallyClosed
  · simpa [quadChartConstant, Fin.sum_univ_two, add_assoc] using
      sum_squares_squarefree (k := k) (0 : Fin 2) 1 (by decide) 1
  · simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : k) ≠ 0)).map
      (MvPolynomial.C : k →+* QuadBase k))
  · exact quadChart_irreducible

private theorem affineVariety_normal (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [IsIntegrallyClosed A] : Normal (affineVariety A : Variety k) := by
  intro x
  change IsIntegrallyClosed ((Spec (CommRingCat.of A)).presheaf.stalk x)
  letI : x.asIdeal.IsPrime := (show PrimeSpectrum A from x).isPrime
  letI : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ _ x.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso (CommRingCat.of A) x).commRingCatIsoToRingEquiv.symm

private theorem coneVariety_normal : Normal (coneVariety (k := k)) := by
  letI := coneRing_domain (k := k)
  letI := coneRing_integrallyClosed (k := k)
  letI := coneRing_finiteType (k := k)
  exact affineVariety_normal (ConeRing k)

private theorem coneExceptional_normal : Normal (coneExceptionalChart (k := k)) := by
  letI := quadChart_domain (k := k)
  letI := quadChart_finiteType (k := k)
  letI := quadChart_integrallyClosed (k := k)
  exact affineVariety_normal (Polynomial (QuadChart k))

/- For the resolution in the terminality test we need the entire blowup.
Use Proj of the Rees algebra and identify its basic opens using the
degree-one generators of the ideal. -/
section ReesModel

open Polynomial
open scoped DirectSum

variable {R : Type u} [CommRing R] (I : Ideal R)

private def reesDegree (n : ℕ) : Submodule R (reesAlgebra I) where
  carrier := {p | ∃ a : R, (p : R[X]) = monomial n a}
  zero_mem' := ⟨0, (monomial_zero_right n).symm⟩
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by change (p : R[X]) + (q : R[X]) = _; rw [ha, hb, map_add]⟩
  smul_mem' := by
    rintro c p ⟨a, ha⟩
    exact ⟨c * a, by change c • (p : R[X]) = _; rw [ha, Polynomial.smul_monomial, smul_eq_mul]⟩

private instance reesGradedMonoid : SetLike.GradedMonoid (reesDegree I) where
  one_mem := ⟨1, by rw [monomial_zero_left, Polynomial.C_1]; rfl⟩
  mul_mem := by
    rintro n m p q ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by change (p : R[X]) * (q : R[X]) = _; rw [ha, hb, monomial_mul_monomial]⟩

private noncomputable def reesSlice (p : reesAlgebra I) (n : ℕ) : reesDegree I n :=
  ⟨⟨monomial n ((p : R[X]).coeff n), reesAlgebra.monomial_mem.mpr (p.2 n)⟩, ⟨_, rfl⟩⟩

private theorem reesDegree_coeff_ne {n m : ℕ} (p : reesDegree I n) (h : n ≠ m) :
    ((p.1 : R[X]).coeff m) = 0 := by
  obtain ⟨a, ha⟩ := p.2
  rw [ha, Polynomial.coeff_monomial, if_neg h]

private theorem reesDegree_coeff_injective (n : ℕ) :
    Function.Injective (fun p : reesDegree I n => (p.1 : R[X]).coeff n) := by
  intro p q hpq
  obtain ⟨a, ha⟩ := p.2
  obtain ⟨b, hb⟩ := q.2
  have hab : a = b := by simpa [ha, hb] using hpq
  exact Subtype.ext (Subtype.ext (ha.trans (by rw [hab, ← hb])))

private theorem reesDegree_isInternal : DirectSum.IsInternal (reesDegree I) := by
  let S := DirectSum.coeAddMonoidHom (reesDegree I)
  have hproj (x : ⨁ n, reesDegree I n) (n : ℕ) :
      ((S x : reesAlgebra I) : R[X]).coeff n = ((x n).1 : R[X]).coeff n := by
    induction x using DirectSum.induction_on with
    | zero => simp [S]
    | of m p =>
      rw [show S (DirectSum.of _ m p) = p.1 from DirectSum.coeAddMonoidHom_of _ _ _]
      by_cases h : m = n
      · subst m; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), reesDegree_coeff_ne I p h]
        exact (Polynomial.coeff_zero _).symm
    | add p q hp hq => simpa only [map_add, Subalgebra.coe_add, Polynomial.coeff_add, DirectSum.add_apply,
        Submodule.coe_add] using congrArg₂ (· + ·) hp hq
  constructor
  · intro p q h
    apply DFinsupp.ext
    intro n
    apply reesDegree_coeff_injective I n
    change ((p n).1 : R[X]).coeff n = ((q n).1 : R[X]).coeff n
    change S p = S q at h
    rw [← hproj, ← hproj, h]
  · intro p
    refine ⟨∑ n ∈ (p : R[X]).support, DirectSum.of _ n (reesSlice I p n), ?_⟩
    apply Subtype.ext
    change (reesAlgebra I).val (S (∑ n ∈ (p : R[X]).support,
      DirectSum.of _ n (reesSlice I p n))) = (p : R[X])
    simp only [S, map_sum, DirectSum.coeAddMonoidHom_of, reesSlice]
    exact (p : R[X]).as_sum_support.symm

private noncomputable instance reesGradedRing : GradedRing (reesDegree I) :=
  (reesDegree_isInternal I).gradedAlgebra

private noncomputable def reesZeroEquiv : R ≃+* reesDegree I 0 := by
  let ι : R →+* reesDegree I 0 :=
    RingHom.codRestrict (algebraMap R (reesAlgebra I)) (SetLike.GradeZero.subring (reesDegree I))
      (fun r => ⟨r, (monomial_zero_left (a := r)).symm⟩)
  apply RingEquiv.ofBijective ι
  constructor
  · intro a b h
    exact C_injective (congrArg (fun p : reesDegree I 0 => (p.1 : R[X])) h)
  · rintro ⟨p, a, ha⟩
    exact ⟨a, Subtype.ext (Subtype.ext (monomial_zero_left.symm.trans ha.symm))⟩

private theorem rees_finiteType [IsNoetherianRing R] :
    Algebra.FiniteType (reesDegree I 0) (reesAlgebra I) := by
  letI : IsScalarTower R (reesDegree I 0) (reesAlgebra I) :=
    inferInstanceAs (IsScalarTower R (SetLike.GradeZero.subalgebra (reesDegree I)) (reesAlgebra I))
  exact Algebra.FiniteType.of_restrictScalars_finiteType R (reesDegree I 0) (reesAlgebra I)

private noncomputable def reesProjToSpec : Proj (reesDegree I) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (reesDegree I) ≫ Spec.map (reesZeroEquiv I).toCommRingCatIso.hom

private theorem reesProjToSpec_proper [IsNoetherianRing R] : IsProper (reesProjToSpec I) := by
  letI := rees_finiteType I
  unfold reesProjToSpec
  infer_instance

private noncomputable def reesDegreeOne {x : R} (hx : x ∈ I) : reesAlgebra I :=
  ⟨monomial 1 x, reesAlgebra.monomial_mem.mpr (by simpa only [pow_one] using hx)⟩

private theorem reesDegreeOne_mem {x : R} (hx : x ∈ I) :
    reesDegreeOne I hx ∈ reesDegree I 1 := ⟨x, rfl⟩

private noncomputable def reesEvalOne : reesAlgebra I →+* R :=
  (evalRingHom 1).comp (reesAlgebra I).val.toRingHom

private theorem reesEvalOne_monomial {n : ℕ} {x : R} (hx : x ∈ I ^ n) :
    reesEvalOne I ⟨monomial n x, reesAlgebra.monomial_mem.mpr hx⟩ = x := by
  change eval 1 (monomial n x) = x
  simp

private theorem reesEvalOne_degreeOne {x : R} (hx : x ∈ I) :
    reesEvalOne I (reesDegreeOne I hx) = x := reesEvalOne_monomial I (by simpa only [pow_one] using hx)

private abbrev ReesChart {x : R} (hx : x ∈ I) :=
  HomogeneousLocalization.Away (reesDegree I) (reesDegreeOne I hx)

private noncomputable def reesChartToAway {x : R} (hx : x ∈ I) : ReesChart I hx →+* Localization.Away x :=
  (IsLocalization.map (Localization.Away x) (reesEvalOne I)
    (M := Submonoid.powers (reesDegreeOne I hx)) (T := Submonoid.powers x)
    (fun _ ⟨n, hn⟩ => ⟨n, by rw [← hn, map_pow, reesEvalOne_degreeOne]⟩)).comp
    (algebraMap (ReesChart I hx) (Localization.Away (reesDegreeOne I hx)))

private theorem reesChartToAway_mk {x : R} (hx : x ∈ I) (n : ℕ) (a : reesAlgebra I)
    (ha : a ∈ reesDegree I (n • (1 : ℕ))) :
    reesChartToAway I hx (HomogeneousLocalization.Away.mk (reesDegree I)
      (reesDegreeOne_mem I hx) n a ha) =
      IsLocalization.mk' (M := Submonoid.powers x) (Localization.Away x)
        (reesEvalOne I a) ⟨x ^ n, n, rfl⟩ := by
  simp only [reesChartToAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  change reesEvalOne I (reesDegreeOne I hx ^ n) = x ^ n
  exact (map_pow (reesEvalOne I) (reesDegreeOne I hx) n).trans
    (congrArg (fun y : R => y ^ n) (reesEvalOne_degreeOne I hx))

private theorem reesChartToAway_injective [IsDomain R] {x : R} (hx : x ∈ I) (hx0 : x ≠ 0) :
    Function.Injective (reesChartToAway I hx) := by
  suffices H : ∀ z, reesChartToAway I hx z = 0 → z = 0 by
    intro a b h
    exact sub_eq_zero.mp (H (a - b)
      ((map_sub (reesChartToAway I hx) a b).trans (sub_eq_zero.mpr h)))
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (reesDegree I)
    (reesDegreeOne_mem I hx) z
  rw [reesChartToAway_mk I hx, IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hz
  have he : reesEvalOne I a = 0 := (mul_eq_zero.mp hm).resolve_left (pow_ne_zero m hx0)
  obtain ⟨b, hb⟩ := ha
  have hn : n • (1 : ℕ) = n := by exact nsmul_one n
  have hc : (a : R[X]) = monomial n b :=
    hb.trans (congrArg (fun d : ℕ => monomial d b) hn)
  change eval 1 (a : R[X]) = 0 at he
  have hb0 : b = 0 := by simpa [hc] using he
  have ha0 : a = 0 := Subtype.ext (by simpa [hb0] using hc)
  subst a
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.Away.mk (reesDegree I)
    (reesDegreeOne_mem I hx) n 0 (zero_mem _)).val = (0 : ReesChart I hx).val
  simp [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']

private noncomputable def reesBaseToChart {x : R} (hx : x ∈ I) : R →+* ReesChart I hx :=
  (HomogeneousLocalization.fromZeroRingHom (reesDegree I) _).comp (reesZeroEquiv I).toRingHom

private theorem reesChartToAway_base {x : R} (hx : x ∈ I) (a : R) :
    reesChartToAway I hx (reesBaseToChart I hx a) = algebraMap R (Localization.Away x) a := by
  have ha : algebraMap R (reesAlgebra I) a ∈ reesDegree I (0 • (1 : ℕ)) :=
    ⟨a, (monomial_zero_left (a := a)).symm⟩
  change reesChartToAway I hx
    (HomogeneousLocalization.Away.mk (reesDegree I) (reesDegreeOne_mem I hx) 0
      (algebraMap R (reesAlgebra I) a) ha) = _
  refine (reesChartToAway_mk I hx 0 _ ha).trans ?_
  change IsLocalization.mk' (M := Submonoid.powers x) (Localization.Away x)
    (reesEvalOne I (algebraMap R (reesAlgebra I) a)) ⟨x ^ 0, 0, rfl⟩ = _
  rw [show (⟨x ^ 0, 0, rfl⟩ : Submonoid.powers x) = 1 from Subtype.ext (pow_zero x),
    IsLocalization.mk'_one]
  congr 1
  exact eval_C

private theorem reesChart_away [IsDomain R] {x : R} (hx : x ∈ I) (hx0 : x ≠ 0) :
    letI := (reesChartToAway I hx).toAlgebra
    IsLocalization.Away (reesBaseToChart I hx x) (Localization.Away x) := by
  letI := (reesChartToAway I hx).toAlgebra
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · change IsUnit (reesChartToAway I hx (reesBaseToChart I hx x))
    rw [reesChartToAway_base]
    exact IsLocalization.map_units _ (⟨x, 1, pow_one x⟩ : Submonoid.powers x)
  · intro z
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, he⟩ := IsLocalization.surj (Submonoid.powers x) z
    refine ⟨n, reesBaseToChart I hx a, ?_⟩
    change z * reesChartToAway I hx (reesBaseToChart I hx x) ^ n =
      reesChartToAway I hx (reesBaseToChart I hx a)
    simpa only [reesChartToAway_base, ← map_pow] using he
  · intro a b he
    exact ⟨0, by simp [reesChartToAway_injective I hx hx0 he]⟩

private theorem reesProjToSpec_birational [IsDomain R] {x : R} (hx : x ∈ I) (hx0 : x ≠ 0) :
    OMA.S_mo_281604.Birational (reesProjToSpec I) := by
  let U := Spec (CommRingCat.of (Localization.Away x))
  let i := Proj.awayι (reesDegree I) _ (reesDegreeOne_mem I hx) (Nat.zero_lt_succ 0)
  let j : U ⟶ Spec (CommRingCat.of (ReesChart I hx)) :=
    Spec.map (CommRingCat.ofHom (reesChartToAway I hx))
  letI : IsDomain (Localization.Away x) := Localization.Away.isDomain hx0
  letI := (reesChartToAway I hx).toAlgebra
  letI := reesChart_away I hx hx0
  letI : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (reesBaseToChart I hx x)
  refine ⟨U, ⟨(⊥ : PrimeSpectrum (Localization.Away x))⟩, j ≫ i, inferInstance, ?_⟩
  have h : (j ≫ i) ≫ reesProjToSpec I =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away x))) := by
    unfold reesProjToSpec
    rw [Category.assoc, ← Category.assoc i, Proj.awayι_toSpecZero]
    dsimp only [j]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact reesChartToAway_base I hx
  rw [h]
  exact IsOpenImmersion.of_isLocalization x

private theorem reesChartToAway_fraction {x : R} (hx : x ∈ I) (n : ℕ) (a : R)
    (ha : a ∈ I ^ n) :
    reesChartToAway I hx (HomogeneousLocalization.Away.mk (reesDegree I)
      (reesDegreeOne_mem I hx) n
      ⟨monomial n a, reesAlgebra.monomial_mem.mpr ha⟩
      (by rw [show n • (1 : ℕ) = n from nsmul_one n]; exact ⟨a, rfl⟩)) =
      algebraMap R (Localization.Away x) a * (IsLocalization.Away.invSelf x) ^ n := by
  rw [reesChartToAway_mk, reesEvalOne_monomial I ha, IsLocalization.mk'_eq_iff_eq_mul]
  change _ = (_ * _) * algebraMap R (Localization.Away x) (x ^ n)
  rw [map_pow, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf x),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private noncomputable def reesChartRatio {x : R} (hx : x ∈ I) {a : R} (ha : a ∈ I) :
    ReesChart I hx :=
  HomogeneousLocalization.Away.mk (reesDegree I) (reesDegreeOne_mem I hx) 1
    (reesDegreeOne I ha) (by simpa only [one_nsmul] using reesDegreeOne_mem I ha)

private theorem reesChartToAway_ratio {x : R} (hx : x ∈ I) {a : R} (ha : a ∈ I) :
    reesChartToAway I hx (reesChartRatio I hx ha) =
      algebraMap R (Localization.Away x) a * IsLocalization.Away.invSelf x := by
  rw [reesChartRatio, reesChartToAway_mk, reesEvalOne_degreeOne, IsLocalization.mk'_eq_iff_eq_mul]
  change _ = (_ * _) * algebraMap R (Localization.Away x) (x ^ 1)
  rw [pow_one, mul_assoc, mul_comm (IsLocalization.Away.invSelf x),
    IsLocalization.Away.mul_invSelf, mul_one]

private theorem reesChartRatio_sum_sq [IsDomain R] {x : R} (hx : x ∈ I) (hx0 : x ≠ 0)
    {n : ℕ} (a : Fin n → R) (ha : ∀ j, a j ∈ I) (h : ∑ j, a j ^ 2 = 0) :
    ∑ j, reesChartRatio I hx (ha j) ^ 2 = 0 := by
  let φ := reesChartToAway I hx
  let ι := algebraMap R (Localization.Away x)
  let δ : Localization.Away x := IsLocalization.Away.invSelf x
  apply reesChartToAway_injective I hx hx0
  calc
    φ (∑ j, reesChartRatio I hx (ha j) ^ 2) =
        ∑ j, φ (reesChartRatio I hx (ha j) ^ 2) :=
      map_sum φ (fun j => reesChartRatio I hx (ha j) ^ 2) Finset.univ
    _ = ∑ j, ι (a j ^ 2) * δ ^ 2 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_pow, show φ (reesChartRatio I hx (ha j)) = ι (a j) * δ
        from reesChartToAway_ratio I hx (ha j), mul_pow, map_pow]
    _ = (∑ j, ι (a j ^ 2)) * δ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [← map_sum ι (fun j => a j ^ 2) Finset.univ, h, map_zero, zero_mul]
    _ = φ 0 := (map_zero φ).symm

private theorem reesChartToAway_mem {S : Set R} (hI : I = Ideal.span S) {x : R} (hx : x ∈ I)
    (B : Subring (Localization.Away x))
    (hbase : ∀ a, algebraMap R (Localization.Away x) a ∈ B)
    (hratio : ∀ a ∈ S, algebraMap R (Localization.Away x) a * IsLocalization.Away.invSelf x ∈ B)
    (z : ReesChart I hx) : reesChartToAway I hx z ∈ B := by
  let ι := algebraMap R (Localization.Away x)
  let t : Localization.Away x := IsLocalization.Away.invSelf x
  have hone (a : R) (ha : a ∈ I) : ι a * t ∈ B := by
    rw [hI] at ha
    refine Submodule.span_induction (p := fun a _ => ι a * t ∈ B) hratio ?_ ?_ ?_ ha
    · simp
    · intro a b _ _ ha hb
      rw [map_add, add_mul]
      exact B.add_mem ha hb
    · intro a b _ hb
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact B.mul_mem (hbase a) hb
  have hpow (n : ℕ) (a : R) (ha : a ∈ I ^ n) : ι a * t ^ n ∈ B := by
    induction n generalizing a with
    | zero => simpa only [pow_zero, mul_one] using hbase a
    | succ n ih =>
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [map_mul, pow_succ, mul_mul_mul_comm]
        exact B.mul_mem (ih a ha) (hone b hb)
      · rw [map_add, add_mul]
        exact B.add_mem ha hb
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (reesDegree I)
    (reesDegreeOne_mem I hx) z
  obtain ⟨b, hb⟩ := ha
  rw [nsmul_one] at hb
  have hbI : b ∈ I ^ n := (reesAlgebra.monomial_mem (I := I)).mp (hb ▸ a.2)
  have he : a = ⟨monomial n b, reesAlgebra.monomial_mem.mpr hbI⟩ := Subtype.ext hb
  subst a
  rw [reesChartToAway_fraction I hx n b hbI]
  exact hpow n b hbI

private theorem reesIdeal_degreeOne_cover {S : Set R} (hI : I = Ideal.span S)
    (y : ProjectiveSpectrum (reesDegree I)) :
    ∃ (a : R) (ha : a ∈ S),
      reesDegreeOne I (show a ∈ I by rw [hI]; exact Ideal.subset_span ha) ∉
        y.asHomogeneousIdeal.toIdeal := by
  classical
  by_contra! h
  let P := y.asHomogeneousIdeal.toIdeal
  have hmono (n : ℕ) (a : R) (ha : a ∈ I ^ (n + 1)) :
      (⟨monomial (n + 1) a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) ∈ P := by
    have hone (b : R) (hb : b ∈ I) : reesDegreeOne I hb ∈ P := by
      have hb' := hb
      rw [hI] at hb'
      refine Submodule.span_induction
        (p := fun b hb' => reesDegreeOne I (hI ▸ hb') ∈ P) h ?_ ?_ ?_ hb'
      · convert P.zero_mem using 1
        exact Subtype.ext (monomial_zero_right 1)
      · intro b c hb hc hB hC
        convert P.add_mem hB hC using 1
        exact Subtype.ext (map_add (Polynomial.monomial 1) b c)
      · intro r b hb hB
        have H := P.mul_mem_left (algebraMap R (reesAlgebra I) r) hB
        convert H using 1
        apply Subtype.ext
        change Polynomial.monomial 1 (r * b) = Polynomial.C r * Polynomial.monomial 1 b
        rw [Polynomial.C_mul_monomial]
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on' (C := fun a ha =>
      (⟨monomial (n + 1) a, reesAlgebra.monomial_mem.mpr ((pow_succ I n).symm ▸ ha)⟩ :
        reesAlgebra I) ∈ P) ?_ ?_ ha
    · intro a ha b hb
      have H := P.mul_mem_left (⟨monomial n a, reesAlgebra.monomial_mem.mpr ha⟩ :
        reesAlgebra I) (hone b hb)
      convert H using 1
      exact Subtype.ext (monomial_mul_monomial n 1 a b).symm
    · intro a ha b hb hA hB
      convert P.add_mem hA hB using 1
      exact Subtype.ext (map_add (Polynomial.monomial (n + 1)) a b)
  apply y.not_irrelevant_le
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro n hn a hdeg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨b, hb⟩ := hdeg
  have hbI : b ∈ I ^ (m + 1) := (reesAlgebra.monomial_mem (I := I)).mp (hb ▸ a.2)
  have he : a = ⟨monomial (m + 1) b, reesAlgebra.monomial_mem.mpr hbI⟩ := Subtype.ext hb
  rw [he]
  exact hmono m b hbI

set_option maxHeartbeats 800000 in
private theorem reesProj_integral [IsDomain R] {x : R} (hx : x ∈ I) (hx0 : x ≠ 0) :
    IsIntegral (Proj (reesDegree I)) := by
  have hpos : ∃ a : reesAlgebra I, a ∈ reesDegree I 1 ∧ a ≠ 0 := by
    let a : reesAlgebra I := ⟨monomial 1 x, reesAlgebra.monomial_mem.mpr (by simpa using hx)⟩
    refine ⟨a, ⟨x, rfl⟩, ?_⟩
    intro h
    apply hx0
    have h' := congrArg (fun a : reesAlgebra I => (a : R[X]).coeff 1) h
    simpa [a] using h'
  obtain ⟨a, ha, ha0⟩ := hpos
  let η : ProjectiveSpectrum (reesDegree I) := ⟨⊥, Ideal.isPrime_bot, fun h => ha0 (by
    have h' := h (HomogeneousIdeal.mem_irrelevant_of_mem (reesDegree I) (by decide) ha)
    exact Ideal.mem_bot.mp h')⟩
  have hη : IsGenericPoint η Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact (ProjectiveSpectrum.le_iff_mem_closure (reesDegree I) η y).mp
      ((ProjectiveSpectrum.as_ideal_le_as_ideal (reesDegree I) η y).mp bot_le)
  have hirr : IrreducibleSpace (Proj (reesDegree I)) :=
    (irreducibleSpace_def _).mpr hη.isIrreducible
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨hirr, ?_⟩
  letI (y : Proj (reesDegree I)) : _root_.IsReduced ((Proj (reesDegree I)).presheaf.stalk y) := by
    let P := y.asHomogeneousIdeal.toIdeal
    letI : P.IsPrime := y.isPrime
    let A := HomogeneousLocalization.AtPrime (reesDegree I) P
    let B := Localization.AtPrime P
    haveI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B P.primeCompl_le_nonZeroDivisors
    let f : ((Proj (reesDegree I)).presheaf.stalk y) →+* A := (Proj.stalkIso (reesDegree I) y).hom.hom
    exact isReduced_of_injective ((algebraMap A B).comp f)
      ((HomogeneousLocalization.val_injective _).comp
        (Proj.stalkIso (reesDegree I) y).commRingCatIsoToRingEquiv.injective)
  exact isReduced_of_isReduced_stalk _

end ReesModel

private noncomputable def coneBlowupIdeal : Ideal (ConeRing k) :=
  Ideal.span (Set.range (coneCoordinates (k := k)))

private theorem coneBlowupIdeal_root_mem :
    coneCoordinates (k := k) (Fin.last 3) ∈ coneBlowupIdeal :=
  Ideal.subset_span (Set.mem_range_self _)

section ConeCharts

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneLift {B : Type u} [CommRing B] [Algebra k B]
    (v : Fin 4 → B) (hv : ∑ j, v j ^ 2 = 0) : ConeRing k →ₐ[k] B := by
  let g : ConeBase k →+* B := MvPolynomial.eval₂Hom (algebraMap k B) (v ·.castSucc)
  have h (j : Fin 3) : g (MvPolynomial.X j) = v j.castSucc := by simp [g]
  let φ := AdjoinRoot.lift (f := coneEquation (k := k)) g (v (Fin.last 3)) (by
    change Polynomial.eval₂ g (v (Fin.last 3)) (Polynomial.X ^ 2 +
      Polynomial.C (∑ j : Fin 3, MvPolynomial.X j ^ 2)) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [Fin.sum_univ_castSucc] at hv
    simpa only [map_sum, map_pow, h, add_comm] using hv)
  exact ⟨φ, fun a => by
    change φ (AdjoinRoot.of coneEquation (MvPolynomial.C a)) = _
    simp [φ, g]⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneLift_coordinates {B : Type u} [CommRing B] [Algebra k B]
    (v : Fin 4 → B) (hv : ∑ j, v j ^ 2 = 0) (j : Fin 4) :
    coneLift (k := k) v hv (coneCoordinates j) = v j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [show coneCoordinates (k := k) (Fin.last 3) = AdjoinRoot.root coneEquation from
        Fin.lastCases_last ..]
    simp [coneLift]
  · simp [coneLift, coneCoordinates]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneRing_hom_ext {B : Type u} [CommRing B]
    (f g : ConeRing k →+* B)
    (hk : ∀ a : k, f (algebraMap k (ConeRing k) a) = g (algebraMap k (ConeRing k) a))
    (hc : ∀ j, f (coneCoordinates j) = g (coneCoordinates j)) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply MvPolynomial.ringHom_ext
    · exact hk
    · intro j
      change f (algebraMap (ConeBase k) (ConeRing k) (MvPolynomial.X j)) =
        g (algebraMap (ConeBase k) (ConeRing k) (MvPolynomial.X j))
      simpa only [coneCoordinates, Fin.lastCases_castSucc] using hc j.castSucc
  · simpa only [coneCoordinates, Fin.lastCases_last] using hc (Fin.last 3)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneBlowupIdeal_mem (i : Fin 4) :
    coneCoordinates (k := k) i ∈ coneBlowupIdeal :=
  Ideal.subset_span (Set.mem_range_self _)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private abbrev ConeReesChart (i : Fin 4) :=
  ReesChart (coneBlowupIdeal (k := k)) (coneBlowupIdeal_mem i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private abbrev ConeAwayAt (i : Fin 4) := Localization.Away (coneCoordinates (k := k) i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneReesToAway (i : Fin 4) : ConeReesChart (k := k) i →+* ConeAwayAt (k := k) i :=
  reesChartToAway _ (coneBlowupIdeal_mem i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneReesBase (i : Fin 4) : ConeRing k →+* ConeReesChart (k := k) i :=
  reesBaseToChart _ (coneBlowupIdeal_mem i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneReesRatio (i j : Fin 4) : ConeReesChart (k := k) i :=
  reesChartRatio _ (coneBlowupIdeal_mem i) (coneBlowupIdeal_mem j)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def chartMapAt (i : Fin 4) : ConeRing k →ₐ[k] Polynomial (QuadChart k) := by
  let v : Fin 4 → Polynomial (QuadChart k) :=
    i.insertNth Polynomial.X (fun j => Polynomial.X * Polynomial.C (quadChartCoordinates j))
  refine coneLift v ?_
  rw [Fin.sum_univ_succAbove _ i]
  simp only [v, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_pow, ← Finset.mul_sum,
    ← map_pow, ← map_sum]
  calc
    _ = Polynomial.X ^ 2 * Polynomial.C (1 + ∑ j, quadChartCoordinates (k := k) j ^ 2) := by
      rw [map_add, map_one, mul_add, mul_one]
    _ = 0 := by rw [quadChart_relation, map_zero, mul_zero]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartMapAt_self (i : Fin 4) :
    chartMapAt i (coneCoordinates (k := k) i) = Polynomial.X := by
  rw [chartMapAt, coneLift_coordinates, Fin.insertNth_apply_same]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartMapAt_succAbove (i : Fin 4) (j : Fin 3) :
    chartMapAt i (coneCoordinates (k := k) (i.succAbove j)) =
      Polynomial.X * Polynomial.C (quadChartCoordinates j) := by
  rw [chartMapAt, coneLift_coordinates, Fin.insertNth_apply_succAbove]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneCoordinate_ne_zero (i : Fin 4) : coneCoordinates (k := k) i ≠ 0 := by
  letI : IsDomain (QuadChart k) := quadChart_domain
  intro h
  have H := congrArg (chartMapAt (k := k) i) h
  rw [chartMapAt_self, map_zero] at H
  exact Polynomial.X_ne_zero H

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneReesToAway_injective (i : Fin 4) :
    Function.Injective (coneReesToAway (k := k) i) := by
  letI : IsDomain (ConeRing k) := coneRing_domain
  exact reesChartToAway_injective _ _ (coneCoordinate_ne_zero i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneReesToAway_base (i : Fin 4) (a : ConeRing k) :
    coneReesToAway i (coneReesBase i a) = algebraMap (ConeRing k) (ConeAwayAt (k := k) i) a :=
  reesChartToAway_base _ _ a

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneReesToAway_ratio (i j : Fin 4) :
    coneReesToAway (k := k) i (coneReesRatio i j) =
      algebraMap (ConeRing k) (ConeAwayAt (k := k) i) (coneCoordinates j) *
        IsLocalization.Away.invSelf (coneCoordinates (k := k) i) :=
  reesChartToAway_ratio _ _ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneReesRatio_self (i : Fin 4) : coneReesRatio (k := k) i i = 1 := by
  apply coneReesToAway_injective i
  rw [map_one, coneReesToAway_ratio, IsLocalization.Away.mul_invSelf]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneReesRatio_relation (i : Fin 4) :
    1 + ∑ j : Fin 3, coneReesRatio (k := k) i (i.succAbove j) ^ 2 = 0 := by
  letI : IsDomain (ConeRing k) := coneRing_domain
  have hs : (∑ j, coneReesRatio (k := k) i j ^ 2) = 0 :=
    reesChartRatio_sum_sq (coneBlowupIdeal (k := k)) (coneBlowupIdeal_mem i) (coneCoordinate_ne_zero i)
      (coneCoordinates (k := k)) coneBlowupIdeal_mem coneCoordinates_relation
  have h1 : coneReesRatio (k := k) i i ^ 2 = 1 :=
    (congrArg (fun t : ConeReesChart (k := k) i => t ^ 2) (coneReesRatio_self i)).trans
      (one_pow (M := ConeReesChart (k := k) i) 2)
  rwa [Fin.sum_univ_succAbove _ i, h1] at hs

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneReesAlgebra (i : Fin 4) : Algebra k (ConeReesChart (k := k) i) :=
  ((coneReesBase (k := k) i).comp (algebraMap k (ConeRing k))).toAlgebra

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def chartToConeRees (i : Fin 4) :
    Polynomial (QuadChart k) →+* ConeReesChart (k := k) i := by
  letI := coneReesAlgebra (k := k) i
  let F : QuadChart k →ₐ[k] ConeReesChart (k := k) i :=
    quadChartLift (fun j => coneReesRatio (k := k) i (i.succAbove j)) (coneReesRatio_relation (k := k) i)
  exact Polynomial.eval₂RingHom F.toRingHom (coneReesBase (k := k) i (coneCoordinates (k := k) i))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartToConeRees_X (i : Fin 4) :
    chartToConeRees (k := k) i Polynomial.X = coneReesBase i (coneCoordinates i) := by
  simp [chartToConeRees]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartToConeRees_coordinate (i : Fin 4) (j : Fin 3) :
    chartToConeRees (k := k) i (Polynomial.C (quadChartCoordinates j)) =
      coneReesRatio i (i.succAbove j) := by
  letI := coneReesAlgebra (k := k) i
  change Polynomial.eval₂ _ _ (Polynomial.C _) = _
  rw [Polynomial.eval₂_C]
  exact quadChartLift_coordinates _ _ j

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartToConeRees_scalar (i : Fin 4) (a : k) :
    chartToConeRees (k := k) i (algebraMap k (Polynomial (QuadChart k)) a) =
      coneReesBase i (algebraMap k (ConeRing k) a) := by
  letI := coneReesAlgebra (k := k) i
  change Polynomial.eval₂ _ _ (Polynomial.C (algebraMap k (QuadChart k) a)) = _
  rw [Polynomial.eval₂_C]
  exact (quadChartLift _ _).commutes a

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartToConeRees_comp (i : Fin 4) :
    (chartToConeRees (k := k) i).comp (chartMapAt i).toRingHom = coneReesBase i := by
  apply coneRing_hom_ext
  · intro a
    change chartToConeRees i (chartMapAt (k := k) i (algebraMap k (ConeRing k) a)) = _
    rw [AlgHom.commutes, chartToConeRees_scalar]
  · refine (Fin.forall_iff_succAbove (P := fun j =>
      chartToConeRees (k := k) i (chartMapAt i (coneCoordinates j)) =
        coneReesBase i (coneCoordinates j)) i).mpr ?_
    constructor
    · rw [chartMapAt_self, chartToConeRees_X]
    · intro j
      apply coneReesToAway_injective i
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, chartMapAt_succAbove,
        map_mul, chartToConeRees_X, chartToConeRees_coordinate, coneReesToAway_base,
        coneReesToAway_ratio]
      rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartToConeRees_surjective (i : Fin 4) :
    Function.Surjective (chartToConeRees (k := k) i) := by
  intro z
  let φ := (coneReesToAway (k := k) i).comp (chartToConeRees i)
  have hbase (a : ConeRing k) : algebraMap (ConeRing k) (ConeAwayAt (k := k) i) a ∈ φ.range := by
    refine ⟨chartMapAt i a, ?_⟩
    change coneReesToAway i (((chartToConeRees i).comp (chartMapAt i).toRingHom) a) = _
    rw [chartToConeRees_comp, coneReesToAway_base]
  have hratio (a : ConeRing k) (ha : a ∈ Set.range (coneCoordinates (k := k))) :
      algebraMap (ConeRing k) (ConeAwayAt (k := k) i) a *
        IsLocalization.Away.invSelf (coneCoordinates (k := k) i) ∈ φ.range := by
    obtain ⟨j, rfl⟩ := ha
    refine (Fin.forall_iff_succAbove (P := fun j =>
      algebraMap (ConeRing k) (ConeAwayAt (k := k) i) (coneCoordinates j) *
        IsLocalization.Away.invSelf (coneCoordinates (k := k) i) ∈ φ.range) i).mpr ?_ j
    constructor
    · rw [IsLocalization.Away.mul_invSelf]
      exact φ.range.one_mem
    · intro j
      refine ⟨Polynomial.C (quadChartCoordinates j), ?_⟩
      change coneReesToAway i (chartToConeRees i (Polynomial.C (quadChartCoordinates j))) = _
      rw [chartToConeRees_coordinate, coneReesToAway_ratio]
  obtain ⟨w, hw⟩ := reesChartToAway_mem _ rfl (coneBlowupIdeal_mem i) φ.range hbase hratio z
  exact ⟨w, coneReesToAway_injective i hw⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneAwayToChartAway (i : Fin 4) : ConeAwayAt (k := k) i →+* ChartAway k :=
  IsLocalization.map (ChartAway k) (chartMapAt (k := k) i).toRingHom
    (M := Submonoid.powers (coneCoordinates (k := k) i))
    (T := Submonoid.powers (Polynomial.X : Polynomial (QuadChart k)))
    (fun _ ⟨n, hn⟩ => ⟨n, by
      rw [← hn, map_pow]
      change _ = chartMapAt (k := k) i (coneCoordinates i) ^ n
      rw [chartMapAt_self]⟩)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneAwayToChartAway_base (i : Fin 4) (a : ConeRing k) :
    coneAwayToChartAway i (algebraMap (ConeRing k) (ConeAwayAt (k := k) i) a) =
      algebraMap (Polynomial (QuadChart k)) (ChartAway k) (chartMapAt i a) :=
  IsLocalization.map_eq _ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneAwayToChartAway_invSelf (i : Fin 4) :
    coneAwayToChartAway (k := k) i (IsLocalization.Away.invSelf (coneCoordinates (k := k) i)) =
      IsLocalization.Away.invSelf (Polynomial.X : Polynomial (QuadChart k)) := by
  simp only [coneAwayToChartAway, IsLocalization.Away.invSelf, IsLocalization.map_mk', map_one]
  congr 1
  exact Subtype.ext (chartMapAt_self i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartToConeRees_injective (i : Fin 4) :
    Function.Injective (chartToConeRees (k := k) i) := by
  letI : IsDomain (QuadChart k) := quadChart_domain
  let F := (coneAwayToChartAway (k := k) i).comp <|
    (coneReesToAway i).comp (chartToConeRees i)
  let G := algebraMap (Polynomial (QuadChart k)) (ChartAway k)
  have hcoord (j : Fin 3) : F (Polynomial.C (quadChartCoordinates j)) =
      G (Polynomial.C (quadChartCoordinates j)) := by
    simp only [F, RingHom.comp_apply, chartToConeRees_coordinate, coneReesToAway_ratio, map_mul,
      coneAwayToChartAway_base, coneAwayToChartAway_invSelf, chartMapAt_succAbove]
    rw [mul_right_comm, IsLocalization.Away.mul_invSelf, one_mul]
  have hC : F.comp Polynomial.C = G.comp Polynomial.C := by
    apply AdjoinRoot.ringHom_ext
    · apply MvPolynomial.ringHom_ext
      · intro a
        change coneAwayToChartAway i
          (coneReesToAway i (chartToConeRees i (algebraMap k (Polynomial (QuadChart k)) a))) =
            G (algebraMap k (Polynomial (QuadChart k)) a)
        rw [chartToConeRees_scalar, coneReesToAway_base, coneAwayToChartAway_base, AlgHom.commutes]
      · intro j
        simpa only [RingHom.comp_apply, quadChartCoordinates, Fin.lastCases_castSucc] using hcoord j.castSucc
    · simpa only [RingHom.comp_apply, quadChartCoordinates, Fin.lastCases_last] using hcoord (Fin.last 2)
  have hF : F = G := by
    apply Polynomial.ringHom_ext (fun a => DFunLike.congr_fun hC a)
    · simp only [F, RingHom.comp_apply, chartToConeRees_X, coneReesToAway_base,
        coneAwayToChartAway_base, chartMapAt_self, G]
  have hG : Function.Injective G :=
    IsLocalization.injective (ChartAway k) (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  intro a b hab
  apply hG
  rw [← hF]
  change coneAwayToChartAway i (coneReesToAway i (chartToConeRees i a)) =
    coneAwayToChartAway i (coneReesToAway i (chartToConeRees i b))
  rw [hab]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def chartToConeReesEquiv (i : Fin 4) :
    Polynomial (QuadChart k) ≃+* ConeReesChart (k := k) i :=
  RingEquiv.ofBijective (chartToConeRees (k := k) i)
    ⟨chartToConeRees_injective (k := k) i, chartToConeRees_surjective (k := k) i⟩

end ConeCharts

private noncomputable def coneBlowup : Variety k := by
  letI : IsDomain (ConeRing k) := coneRing_domain
  letI : Algebra.FiniteType k (ConeRing k) := coneRing_finiteType
  letI : IsNoetherianRing (ConeRing k) := Algebra.FiniteType.isNoetherianRing k _
  let r : Proj (reesDegree (coneBlowupIdeal (k := k))) ⟶
      (coneVariety (k := k)).carrier := reesProjToSpec coneBlowupIdeal
  haveI : IsProper r := reesProjToSpec_proper _
  let X := coneVariety (k := k)
  letI : LocallyOfFiniteType X.toSpec := X.finiteType
  letI : QuasiCompact X.toSpec := X.quasiCompact
  letI : IsSeparated X.toSpec := X.separated
  exact ⟨_, r ≫ X.toSpec,
    reesProj_integral _ coneBlowupIdeal_root_mem coneCoordinates_nonzero,
    inferInstance, inferInstance, inferInstance⟩

private noncomputable def coneBlowupMorphism :
    (coneBlowup (k := k)).carrier ⟶ (coneVariety (k := k)).carrier :=
  reesProjToSpec _

private theorem coneBlowup_overBase : OverBase (coneBlowup (k := k)) coneVariety
    coneBlowupMorphism := rfl

private theorem coneBlowup_proper : IsProper (coneBlowupMorphism (k := k)) := by
  letI : Algebra.FiniteType k (ConeRing k) := coneRing_finiteType
  letI : IsNoetherianRing (ConeRing k) := Algebra.FiniteType.isNoetherianRing k _
  exact reesProjToSpec_proper _

section ConeResolution

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneBlowupChartOpen (i : Fin 4) :
    (coneBlowup (k := k)).carrier.Opens :=
  Proj.basicOpen (reesDegree coneBlowupIdeal) (reesDegreeOne _ (coneBlowupIdeal_mem i))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneBlowupChartIso (i : Fin 4) :
    (↑(coneBlowupChartOpen (k := k) i) : Scheme) ≅ Spec (CommRingCat.of (ConeReesChart (k := k) i)) :=
  Proj.basicOpenIsoSpec (reesDegree coneBlowupIdeal) _ (reesDegreeOne_mem _ (coneBlowupIdeal_mem i))
    (Nat.zero_lt_succ 0)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def coneBlowupChartι (i : Fin 4) :
    Spec (CommRingCat.of (ConeReesChart (k := k) i)) ⟶ (coneBlowup (k := k)).carrier :=
  Proj.awayι (reesDegree coneBlowupIdeal) _ (reesDegreeOne_mem _ (coneBlowupIdeal_mem i)) (Nat.zero_lt_succ 0)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneBlowupChartι_comp (i : Fin 4) :
    coneBlowupChartι (k := k) i ≫ coneBlowupMorphism =
      Spec.map (CommRingCat.ofHom (coneReesBase (k := k) i)) := by
  change Proj.awayι (reesDegree (coneBlowupIdeal (k := k))) _
    (reesDegreeOne_mem _ (coneBlowupIdeal_mem i)) (Nat.zero_lt_succ 0) ≫ reesProjToSpec _ = _
  rw [reesProjToSpec, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneBlowup_birational : Birational (coneBlowupMorphism (k := k)) := by
  letI : IsDomain (ConeRing k) := coneRing_domain
  exact reesProjToSpec_birational _ coneBlowupIdeal_root_mem coneCoordinates_nonzero

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneBlowupChartOpen_cover :
    (⨆ i : Fin 4, coneBlowupChartOpen (k := k) i) = ⊤ := by
  apply le_antisymm le_top
  intro z _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  obtain ⟨a, ⟨i, rfl⟩, hi⟩ := reesIdeal_degreeOne_cover (coneBlowupIdeal (k := k))
    (S := Set.range (coneCoordinates (k := k))) rfl z
  exact ⟨i, (Proj.mem_basicOpen _ _ _).mpr hi⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneBlowupChartι_smooth (i : Fin 4) :
    Smooth (coneBlowupChartι (k := k) i ≫ (coneBlowup (k := k)).toSpec) := by
  letI := coneReesAlgebra (k := k) i
  letI : Algebra.Smooth k (Polynomial (QuadChart k)) := quadChart_polynomial_smooth
  let e : Polynomial (QuadChart k) ≃ₐ[k] ConeReesChart (k := k) i :=
    { chartToConeReesEquiv (k := k) i with
      commutes' := fun a => by
        change chartToConeRees (k := k) i (algebraMap k (Polynomial (QuadChart k)) a) =
          coneReesBase i (algebraMap k (ConeRing k) a)
        exact chartToConeRees_scalar (k := k) i a }
  letI : Algebra.Smooth k (ConeReesChart (k := k) i) := Algebra.Smooth.of_equiv e
  have h : coneBlowupChartι (k := k) i ≫ (coneBlowup (k := k)).toSpec =
      Spec.map (CommRingCat.ofHom (algebraMap k (ConeReesChart (k := k) i))) := by
    calc
      _ = (coneBlowupChartι (k := k) i ≫ coneBlowupMorphism) ≫ (coneVariety (k := k)).toSpec :=
        (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom (coneReesBase (k := k) i)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (ConeRing k))) := by
        rw [coneBlowupChartι_comp]
        rfl
      _ = _ := (Spec.map_comp _ _).symm
  rw [h]
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneBlowup_smooth : Smooth (coneBlowup (k := k)).toSpec := by
  haveI : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) (coneBlowupChartOpen (k := k))
    coneBlowupChartOpen_cover ?_
  intro i
  haveI := coneBlowupChartι_smooth (k := k) i
  have h : (coneBlowupChartOpen (k := k) i).ι ≫ (coneBlowup (k := k)).toSpec =
      (coneBlowupChartIso (k := k) i).hom ≫
        (coneBlowupChartι (k := k) i ≫ (coneBlowup (k := k)).toSpec) := by
    change _ = (coneBlowupChartIso (k := k) i).hom ≫
      ((coneBlowupChartIso (k := k) i).inv ≫ (coneBlowupChartOpen (k := k) i).ι) ≫ _
    simp
  rw [h]
  infer_instance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneBlowup_resolution :
    Resolution (coneVariety (k := k)) coneBlowup coneBlowupMorphism :=
  ⟨coneBlowup_overBase, coneBlowup_birational, coneBlowup_proper, coneBlowup_smooth⟩

end ConeResolution

section ConeDifferentials

variable {K : Type u} [Field K] [Algebra k K]

set_option maxHeartbeats 800000 in
private theorem cone_differential_relation [CharZero K] (ι : ConeRing k →ₐ[k] K) :
    ∑ i, (ι (coneCoordinates i)) •
      KaehlerDifferential.D k K (ι (coneCoordinates i)) = 0 := by
  let D := KaehlerDifferential.D k K
  have h := congrArg (D ∘ ι) (coneCoordinates_relation (k := k))
  simp only [Function.comp_apply, map_sum, map_pow, map_zero] at h
  have h' : (2 : K) • (∑ i, (ι (coneCoordinates i)) • D (ι (coneCoordinates i))) = 0 := by
    have he (i : Fin 4) : D (ι (coneCoordinates i) ^ 2) =
        (2 : K) • ((ι (coneCoordinates i)) • D (ι (coneCoordinates i))) := by
      rw [pow_two, Derivation.leibniz, two_smul]
    simpa only [D, he, Finset.smul_sum] using h
  exact (smul_eq_zero.mp h').resolve_left two_ne_zero

set_option maxHeartbeats 800000 in
private noncomputable def derivativeSubalgebra {A : Type u} [CommRing A] [Algebra k A]
    (ι : A →ₐ[k] K) {n : ℕ} (v : Fin n → KaehlerDifferential k K) : Subalgebra k A where
  carrier := { a | ∃ c : Fin n → A, KaehlerDifferential.D k K (ι a) = ∑ j, ι (c j) • v j }
  zero_mem' := ⟨fun _ => 0, by simp⟩
  one_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨fun j => c j + d j, ?_⟩
    simp only [map_add, hc, hd, add_smul, Finset.sum_add_distrib]
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨fun j => a * d j + b * c j, ?_⟩
    simp only [map_mul, Derivation.leibniz, hc, hd, map_add, add_smul, Finset.smul_sum,
      smul_smul, Finset.sum_add_distrib]
  algebraMap_mem' := fun a => ⟨fun _ => 0, by simp⟩

set_option maxHeartbeats 800000 in
private theorem derivativeSubalgebra_div {A : Type u} [CommRing A] [Algebra k A]
    (ι : A →ₐ[k] K) {n : ℕ} (v : Fin n → KaehlerDifferential k K) {a b : A} (s : Aˣ)
    (ha : a ∈ derivativeSubalgebra ι v) (hs : (s : A) ∈ derivativeSubalgebra ι v)
    (h : b * s = a) : b ∈ derivativeSubalgebra ι v := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hs
  let D := KaehlerDifferential.D k K
  refine ⟨fun j => (↑s⁻¹ : A) * (c j - b * d j), ?_⟩
  have h' := congrArg (D ∘ ι) h
  simp only [Function.comp_apply, map_mul, Derivation.leibniz] at h'
  change ι b • KaehlerDifferential.D k K (ι (s : A)) +
    ι (s : A) • D (ι b) = KaehlerDifferential.D k K (ι a) at h'
  rw [hc, hd] at h'
  have h'' : ι (↑s : A) • D (ι b) =
      (∑ j, ι (c j) • v j) - ι b • ∑ j, ι (d j) • v j := by
    exact eq_sub_of_add_eq (by rwa [add_comm])
  calc
    D (ι b) = ι (↑s⁻¹ : A) • (ι (↑s : A) • D (ι b)) := by
      rw [smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]
    _ = _ := by
      rw [h'']
      simp only [smul_sub, Finset.smul_sum, map_mul, map_sub, mul_sub, sub_smul,
        Finset.sum_sub_distrib, smul_smul, mul_assoc]

set_option maxHeartbeats 800000 in
private theorem derivativeSubalgebra_of_localization {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k B] [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (ι : B →ₐ[k] K) {n : ℕ} (v : Fin n → KaehlerDifferential k K)
    (h : ∀ a, algebraMap A B a ∈ derivativeSubalgebra ι v) (b : B) :
    b ∈ derivativeSubalgebra ι v := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M b
  obtain ⟨u, hu⟩ := IsLocalization.map_units B s
  exact derivativeSubalgebra_div ι v u (h a) (hu.symm ▸ h (s : A)) (hu.symm ▸ hs)

set_option maxHeartbeats 800000 in
private theorem cone_eval_mem_derivativeSubalgebra {A : Type u} [CommRing A] [Algebra k A]
    (f : ConeRing k →ₐ[k] A) (ι : A →ₐ[k] K) {n : ℕ}
    (v : Fin n → KaehlerDifferential k K)
    (h : ∀ j, f (coneCoordinates j) ∈ derivativeSubalgebra ι v) (a : ConeRing k) :
    f a ∈ derivativeSubalgebra ι v := by
  let B := derivativeSubalgebra ι v
  let z (j : Fin 4) : B := ⟨f (coneCoordinates j), h j⟩
  have hz : ∑ j, z j ^ 2 = 0 := by
    apply Subtype.ext
    change (B.val (∑ j, z j ^ 2)) = B.val 0
    simp only [map_sum, map_pow, map_zero]
    have h' := congrArg f (coneCoordinates_relation (k := k))
    simp only [map_sum, map_pow, map_zero] at h'
    exact h'
  let g : ConeRing k →ₐ[k] B := coneLift (k := k) z hz
  have hg : B.val.toRingHom.comp g.toRingHom = f.toRingHom :=
    coneRing_hom_ext _ _ (fun a => by simp) (fun j => by
      change B.val (g (coneCoordinates j)) = f (coneCoordinates j)
      rw [show g (coneCoordinates j) = z j from coneLift_coordinates z hz j]
      rfl)
  have hga : f a = B.val (g a) := (DFunLike.congr_fun hg a).symm
  rw [hga]
  exact (g a).property

set_option maxHeartbeats 800000 in
private theorem chart_eval_mem_derivativeSubalgebra {A : Type u} [CommRing A] [Algebra k A]
    (f : Polynomial (QuadChart k) →ₐ[k] A) (ι : A →ₐ[k] K) {n : ℕ}
    (v : Fin n → KaehlerDifferential k K) (ht : f Polynomial.X ∈ derivativeSubalgebra ι v)
    (h : ∀ j, f (Polynomial.C (quadChartCoordinates j)) ∈ derivativeSubalgebra ι v)
    (a : Polynomial (QuadChart k)) : f a ∈ derivativeSubalgebra ι v := by
  let B := derivativeSubalgebra ι v
  let z (j : Fin 3) : B := ⟨f (Polynomial.C (quadChartCoordinates j)), h j⟩
  have hz : 1 + ∑ j, z j ^ 2 = 0 := by
    apply Subtype.ext
    change (B.val (1 + ∑ j, z j ^ 2)) = B.val 0
    simp only [map_add, map_one, map_sum, map_pow, map_zero]
    have h' := congrArg (fun a => f (Polynomial.C a)) (quadChart_relation (k := k))
    simp only [map_add, map_one, map_sum, map_pow, map_zero] at h'
    exact h'
  let g : QuadChart k →ₐ[k] B := quadChartLift (k := k) z hz
  let φ := Polynomial.eval₂RingHom g.toRingHom (⟨f Polynomial.X, ht⟩ : B)
  let h₁ : QuadChart k →ₐ[k] A :=
    ⟨f.toRingHom.comp Polynomial.C, fun a => f.commutes a⟩
  have hh : B.val.comp g = h₁ :=
    quadChart_algHom_ext _ _ (fun j => by
      change B.val (g (quadChartCoordinates j)) = f (Polynomial.C (quadChartCoordinates j))
      rw [show g (quadChartCoordinates j) = z j from quadChartLift_coordinates z hz j]
      rfl)
  have hφ : B.val.toRingHom.comp φ = f.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change B.val (Polynomial.eval₂ g.toRingHom _ (Polynomial.C a)) = _
      rw [Polynomial.eval₂_C]
      exact DFunLike.congr_fun hh a
    · change B.val (Polynomial.eval₂ g.toRingHom _ Polynomial.X) = _
      rw [Polynomial.eval₂_X]
      rfl
  have hφa : f a = B.val (φ a) := (DFunLike.congr_fun hφ a).symm
  rw [hφa]
  exact (φ a).property

end ConeDifferentials

section GenericStalk

private theorem birational_generic_stalk_isIso {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] {r : Y ⟶ X} (hr : Birational r) :
    IsIso (r.stalkMap (genericPoint Y)) := by
  obtain ⟨U, hU, i, hi, hir⟩ := hr
  letI := hU
  letI := hi
  letI := hir
  haveI : IsIntegral U := isIntegral_of_isOpenImmersion i
  have hiso : IsIso ((i ≫ r).stalkMap (genericPoint U)) := inferInstance
  haveI : IsIso (i.stalkMap (genericPoint U)) := inferInstance
  haveI : IsIso (r.stalkMap (i (genericPoint U)) ≫ i.stalkMap (genericPoint U)) := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact hiso
  have H := IsIso.of_isIso_comp_right (r.stalkMap (i (genericPoint U))) (i.stalkMap (genericPoint U))
  rwa [genericPoint_eq_of_isOpenImmersion i] at H

private noncomputable def birational_functionFields {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] {r : Y ⟶ X} (hr : Birational r) :
    Y.functionField ≃+* X.functionField := by
  letI := birational_generic_stalk_isIso hr
  let f : X.presheaf.stalk (r (genericPoint Y)) ≅ X.functionField :=
    eqToIso (congrArg X.presheaf.stalk (birational_generic hr))
  exact ((asIso (r.stalkMap (genericPoint Y))).symm ≪≫ f).commRingCatIsoToRingEquiv

private theorem birational_functionFields_stalk {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] {r : Y ⟶ X} (hr : Birational r)
    (a : X.presheaf.stalk (r (genericPoint Y))) :
    birational_functionFields hr ((r.stalkMap (genericPoint Y)).hom a) = algebraMap _ X.functionField a := by
  letI := birational_generic_stalk_isIso hr
  let f : X.presheaf.stalk (r (genericPoint Y)) ≅ X.functionField :=
    eqToIso (congrArg X.presheaf.stalk (birational_generic hr))
  have h1 : birational_functionFields hr ((r.stalkMap (genericPoint Y)).hom a) = f.hom a := by
    change (((r.stalkMap (genericPoint Y)) ≫ (asIso (r.stalkMap (genericPoint Y))).inv ≫ f.hom).hom a) = _
    simp
  rw [h1]
  have H (x : X) (hx : x = genericPoint X) (a : X.presheaf.stalk x) :
      (eqToIso (congrArg X.presheaf.stalk hx)).hom a = algebraMap _ X.functionField a := by
    subst x
    change a = (X.presheaf.stalkSpecializes _).hom a
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  exact H _ (birational_generic hr) a

end GenericStalk

section ConeStalk

private noncomputable def specStalkMap {A : Type u} [CommRing A] (q : PrimeSpectrum A) :
    A →+* (Spec (CommRingCat.of A)).presheaf.stalk q :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    (Spec (CommRingCat.of A)).presheaf.germ ⊤ q (by trivial)).hom

private theorem specStalkMap_eq {A : Type u} [CommRing A] (q : PrimeSpectrum A) :
    specStalkMap q = (Spec.stalkIso (CommRingCat.of A) q).inv.hom.comp
      (algebraMap A (Localization.AtPrime q.asIdeal)) := by
  exact congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (x := q)).symm

private theorem specStalkMap_naturality {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (q : PrimeSpectrum B) (a : A) :
    ((Spec.map (CommRingCat.ofHom f)).stalkMap q).hom
      (specStalkMap (PrimeSpectrum.comap f q) a) = specStalkMap q (f a) := by
  change (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    (Spec (CommRingCat.of A)).presheaf.germ ⊤ _ _ ≫
    (Spec.map (CommRingCat.ofHom f)).stalkMap q).hom a) = _
  erw [Scheme.Hom.germ_stalkMap]
  change (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    (Spec.map (CommRingCat.ofHom f)).appTop ≫
    (Spec (CommRingCat.of B)).presheaf.germ ⊤ q _).hom a) = _
  erw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

private theorem specStalkMap_specializes {A : Type u} [CommRing A] (q p : PrimeSpectrum A)
    (h : q ⤳ p) (a : A) :
    ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes h).hom (specStalkMap p a) =
      specStalkMap q a := by
  change (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    (Spec (CommRingCat.of A)).presheaf.germ ⊤ p _ ≫
    (Spec (CommRingCat.of A)).presheaf.stalkSpecializes h).hom a) = _
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  rfl

private noncomputable def coneFunctionFieldAlgebra :
    Algebra (ConeRing k) (coneVariety (k := k)).carrier.functionField :=
  (specStalkMap (genericPoint (coneVariety (k := k)).carrier)).toAlgebra

private theorem coneFunctionFieldScalarTower :
    letI := functionFieldAlgebra (coneVariety (k := k))
    letI := coneFunctionFieldAlgebra (k := k)
    IsScalarTower k (ConeRing k) (coneVariety (k := k)).carrier.functionField := by
  letI := functionFieldAlgebra (coneVariety (k := k))
  letI := coneFunctionFieldAlgebra (k := k)
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap k (ConeRing k)))).appTop ≫
    _).hom = _
  erw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

private theorem coneFunctionField_isFractionRing :
    letI := coneFunctionFieldAlgebra (k := k)
    IsFractionRing (ConeRing k) (coneVariety (k := k)).carrier.functionField := by
  letI := coneFunctionFieldAlgebra (k := k)
  letI := coneRing_domain (k := k)
  let X := (coneVariety (k := k)).carrier
  let q : PrimeSpectrum (ConeRing k) := genericPoint X
  let e := (Spec.stalkIso (CommRingCat.of (ConeRing k)) q).symm.commRingCatIsoToRingEquiv
  have hp : q.asIdeal = ⊥ := by
    change (genericPoint (Spec (CommRingCat.of (ConeRing k)))).asIdeal = ⊥
    rw [genericPoint_eq_bot_of_affine]
    rfl
  have hloc : IsFractionRing (ConeRing k) (Localization.AtPrime q.asIdeal) := by
    change IsLocalization (nonZeroDivisors (ConeRing k)) (Localization.AtPrime q.asIdeal)
    have he : q.asIdeal.primeCompl = nonZeroDivisors (ConeRing k) := by
      ext a
      change (a ∉ q.asIdeal) ↔ a ∈ nonZeroDivisors (ConeRing k)
      rw [hp, ← Ideal.primeCompl_bot]
      rfl
    rw [← he]
    infer_instance
  let ea : Localization.AtPrime q.asIdeal ≃ₐ[ConeRing k] X.functionField :=
    { e with
      commutes' := fun a => DFunLike.congr_fun (specStalkMap_eq q).symm a }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (ConeRing k)) ea

end ConeStalk

/- The differentials of the first three coordinates give a basis over the
function field. Derivations from square-zero extensions prove independence.
Normalize the determinant so its value on this basis is the last coordinate. -/
section ConeVolume

variable {K : Type u} [Field K] [Algebra k K] [CharZero K]
variable [Algebra (ConeRing k) K] [IsScalarTower k (ConeRing k) K]
variable [IsFractionRing (ConeRing k) K]

set_option maxHeartbeats 800000 in
private noncomputable def coneFieldMap : ConeRing k →ₐ[k] K :=
  IsScalarTower.toAlgHom k (ConeRing k) K

set_option maxHeartbeats 800000 in
private theorem coneFieldMap_ne_zero (i : Fin 4) :
    coneFieldMap (k := k) (K := K) (coneCoordinates i) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (ConeRing k) K)).mpr (coneCoordinate_ne_zero i)

set_option maxHeartbeats 800000 in
private noncomputable def coneCoordinatesD (i : Fin 4) : KaehlerDifferential k K :=
  KaehlerDifferential.D k K (coneFieldMap (k := k) (K := K) (coneCoordinates i))

set_option maxHeartbeats 800000 in
private theorem coneCoordinatesD_last :
    coneCoordinatesD (k := k) (K := K) (Fin.last 3) =
      ∑ j : Fin 3, (-(coneFieldMap (k := k) (K := K) (coneCoordinates j.castSucc)) /
        coneFieldMap (k := k) (K := K) (coneCoordinates (Fin.last 3))) •
          coneCoordinatesD (k := k) (K := K) j.castSucc := by
  let x (j : Fin 4) := coneFieldMap (k := k) (K := K) (coneCoordinates j)
  let v (j : Fin 4) := coneCoordinatesD (k := k) (K := K) j
  have h := cone_differential_relation (coneFieldMap (k := k) (K := K))
  change ∑ j, x j • v j = 0 at h
  rw [Fin.sum_univ_castSucc] at h
  have hh : x (Fin.last 3) • v (Fin.last 3) = -(∑ j : Fin 3, x j.castSucc • v j.castSucc) :=
    eq_neg_of_add_eq_zero_right h
  have hx : x (Fin.last 3) ≠ 0 := coneFieldMap_ne_zero (Fin.last 3)
  change v (Fin.last 3) = ∑ j : Fin 3, (-x j.castSucc / x (Fin.last 3)) • v j.castSucc
  calc
    _ = (x (Fin.last 3))⁻¹ • (x (Fin.last 3) • v (Fin.last 3)) := by
      rw [smul_smul, inv_mul_cancel₀ hx, one_smul]
    _ = _ := by
      rw [hh, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_smul, ← neg_smul, div_eq_mul_inv, mul_comm, neg_mul]

set_option maxHeartbeats 800000 in
private theorem coneCoordinatesD_span :
    Submodule.span K (Set.range (fun j : Fin 3 => coneCoordinatesD (k := k) (K := K) j.castSucc)) = ⊤ := by
  let v (j : Fin 3) := coneCoordinatesD (k := k) (K := K) j.castSucc
  let A := derivativeSubalgebra (AlgHom.id k K) v
  have hgen (j : Fin 4) : coneFieldMap (k := k) (K := K) (coneCoordinates j) ∈ A := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · show coneFieldMap (k := k) (K := K) (coneCoordinates (Fin.last 3)) ∈
          derivativeSubalgebra (AlgHom.id k K) v
      change ∃ c : Fin 3 → K, coneCoordinatesD (k := k) (K := K) (Fin.last 3) =
        ∑ j, c j • v j
      exact ⟨_, coneCoordinatesD_last⟩
    · show coneFieldMap (k := k) (K := K) (coneCoordinates i.castSucc) ∈
          derivativeSubalgebra (AlgHom.id k K) v
      change ∃ c : Fin 3 → K, v i = ∑ j, c j • v j
      exact ⟨fun j => if j = i then 1 else 0, by simp⟩
  have hA (b : K) : b ∈ A :=
    derivativeSubalgebra_of_localization (nonZeroDivisors (ConeRing k)) (AlgHom.id k K) v
      (fun a => cone_eval_mem_derivativeSubalgebra coneFieldMap (AlgHom.id k K) v hgen a) b
  refine top_unique ?_
  rw [← KaehlerDifferential.span_range_derivation k K, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := hA a
  exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c, hc.symm⟩

set_option maxHeartbeats 800000 in
private theorem sqZero_isUnit {z : TrivSqZeroExt K K} (hz : z.fst ≠ 0) : IsUnit z := by
  let y : TrivSqZeroExt K K := ⟨z.fst⁻¹, -(z.snd / z.fst ^ 2)⟩
  have h : z * y = 1 := by
    ext
    · exact mul_inv_cancel₀ hz
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one]
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      change z.fst * (-(z.snd / z.fst ^ 2)) + z.snd * z.fst⁻¹ = 0
      field_simp
      <;> ring
  exact ⟨⟨z, y, h, by rwa [mul_comm]⟩, rfl⟩

set_option maxHeartbeats 800000 in
private noncomputable def coneCoordinateLiftValues (i : Fin 3) (j : Fin 4) : TrivSqZeroExt K K :=
  let x (l : Fin 4) := coneFieldMap (k := k) (K := K) (coneCoordinates l)
  ⟨x j, Fin.lastCases (-x i.castSucc) (fun l => if l = i then x (Fin.last 3) else 0) j⟩

set_option maxHeartbeats 800000 in
private theorem coneCoordinateLiftValues_relation (i : Fin 3) :
    ∑ j, (coneCoordinateLiftValues (k := k) (K := K) i j) ^ 2 = 0 := by
  let x (j : Fin 4) := coneFieldMap (k := k) (K := K) (coneCoordinates j)
  let c : Fin 4 → K := Fin.lastCases (-x i.castSucc) (fun j => if j = i then x (Fin.last 3) else 0)
  let v := coneCoordinateLiftValues (k := k) (K := K) i
  change ∑ j, v j ^ 2 = 0
  have hx : ∑ j, x j ^ 2 = 0 := by
    have h := congrArg (coneFieldMap (k := k) (K := K)) coneCoordinates_relation
    simpa only [map_sum, map_pow, map_zero] using h
  have hc : ∑ j, x j * c j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_neg]
    ring
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_zero, ← hx]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [pow_two, TrivSqZeroExt.fst_mul, pow_two]
      rfl)
  · rw [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero]
    have he (j : Fin 4) : (v j ^ 2).snd = x j * c j + x j * c j := by
      rw [pow_two, TrivSqZeroExt.snd_mul]
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact congrArg (x j * c j + ·) (mul_comm _ _)
    simp only [he, Finset.sum_add_distrib, hc, add_zero]

set_option maxHeartbeats 800000 in
private noncomputable def coneCoordinateLift (i : Fin 3) : ConeRing k →ₐ[k] TrivSqZeroExt K K :=
  coneLift (coneCoordinateLiftValues (k := k) (K := K) i) (coneCoordinateLiftValues_relation i)

set_option maxHeartbeats 800000 in
private theorem coneCoordinateLift_apply (i : Fin 3) (j : Fin 4) :
    coneCoordinateLift (k := k) (K := K) i (coneCoordinates j) =
      coneCoordinateLiftValues (k := k) (K := K) i j :=
  coneLift_coordinates (k := k) (B := TrivSqZeroExt K K)
    (coneCoordinateLiftValues i) (coneCoordinateLiftValues_relation i) j

set_option maxHeartbeats 800000 in
private theorem coneCoordinateLift_fst (i : Fin 3) :
    (TrivSqZeroExt.fstHom k K K).comp (coneCoordinateLift (k := k) (K := K) i) =
      coneFieldMap (k := k) (K := K) := by
  apply AlgHom.coe_ringHom_injective
  apply coneRing_hom_ext
  · intro a
    change ((TrivSqZeroExt.fstHom k K K).comp (coneCoordinateLift i)) (algebraMap k _ a) =
      coneFieldMap (k := k) (K := K) (algebraMap k _ a)
    rw [AlgHom.commutes, AlgHom.commutes]
  · intro j
    change (coneCoordinateLift (k := k) (K := K) i (coneCoordinates j)).fst = _
    rw [coneCoordinateLift_apply]
    rfl

set_option maxHeartbeats 800000 in
private noncomputable def coneFieldLift (i : Fin 3) : K →ₐ[k] TrivSqZeroExt K K := by
  letI : IsDomain (ConeRing k) := coneRing_domain
  exact IsLocalization.liftAlgHom (M := nonZeroDivisors (ConeRing k)) (f := coneCoordinateLift i) (fun a => by
    apply sqZero_isUnit
    change ((TrivSqZeroExt.fstHom k K K).comp (coneCoordinateLift i)) (a : ConeRing k) ≠ 0
    rw [coneCoordinateLift_fst]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (ConeRing k) K)).mpr (nonZeroDivisors.ne_zero a.2))

set_option maxHeartbeats 800000 in
private theorem coneFieldLift_base (i : Fin 3) (a : ConeRing k) :
    coneFieldLift (k := k) (K := K) i (algebraMap (ConeRing k) K a) = coneCoordinateLift i a := by
  rw [coneFieldLift, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

set_option maxHeartbeats 800000 in
private theorem coneFieldLift_fst (i : Fin 3) (a : K) :
    (coneFieldLift (k := k) (K := K) i a).fst = a := by
  have h : (TrivSqZeroExt.fstHom k K K).comp (coneFieldLift i) = AlgHom.id k K := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (ConeRing k))
    apply AlgHom.ext
    intro b
    change (coneFieldLift (k := k) (K := K) i (algebraMap (ConeRing k) K b)).fst = _
    rw [coneFieldLift_base]
    exact DFunLike.congr_fun (coneCoordinateLift_fst (k := k) (K := K) i) b
  exact DFunLike.congr_fun h a

set_option maxHeartbeats 800000 in
private noncomputable def coneDualDerivation (i : Fin 3) : Derivation k K K where
  toLinearMap :=
    { toFun := fun a => (coneFieldLift i a).snd
      map_add' := fun a b => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun a b => by
        rw [map_smul]
        rfl }
  map_one_eq_zero' := by simp
  leibniz' := fun a b => by
    change (coneFieldLift i (a * b)).snd = a • (coneFieldLift i b).snd + b • (coneFieldLift i a).snd
    simp only [map_mul, TrivSqZeroExt.snd_mul, coneFieldLift_fst, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [mul_comm ((coneFieldLift i a).snd) b]

set_option maxHeartbeats 800000 in
private theorem coneDualDerivation_apply (i j : Fin 3) :
    (coneDualDerivation (k := k) (K := K) i).liftKaehlerDifferential (coneCoordinatesD j.castSucc) =
      if j = i then coneFieldMap (k := k) (K := K) (coneCoordinates (Fin.last 3)) else 0 := by
  rw [coneCoordinatesD, Derivation.liftKaehlerDifferential_comp_D]
  change (coneFieldLift i (algebraMap (ConeRing k) K (coneCoordinates j.castSucc))).snd = _
  rw [coneFieldLift_base]
  rw [coneCoordinateLift_apply]
  simp only [coneCoordinateLiftValues, Fin.lastCases_castSucc]
  rfl

set_option maxHeartbeats 800000 in
private theorem coneCoordinatesD_independent :
    LinearIndependent K (fun j : Fin 3 => coneCoordinatesD (k := k) (K := K) j.castSucc) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := congrArg (coneDualDerivation (k := k) (K := K) i).liftKaehlerDifferential hc
  simp only [map_sum, map_smul, coneDualDerivation_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (coneFieldMap_ne_zero (Fin.last 3))

set_option maxHeartbeats 800000 in
private noncomputable def coneDifferentialBasis :
    Module.Basis (Fin 3) K (KaehlerDifferential k K) :=
  Module.Basis.mk coneCoordinatesD_independent coneCoordinatesD_span.ge

set_option maxHeartbeats 800000 in
private theorem coneDifferential_finrank : Module.finrank K (KaehlerDifferential k K) = 3 := by
  rw [Module.finrank_eq_card_basis (coneDifferentialBasis (k := k) (K := K)), Fintype.card_fin]

set_option maxHeartbeats 800000 in
private noncomputable def coneResidue : AlternatingMap K (KaehlerDifferential k K) K (Fin 3) :=
  coneFieldMap (k := k) (K := K) (coneCoordinates (Fin.last 3)) •
    (coneDifferentialBasis (k := k) (K := K)).det

set_option maxHeartbeats 800000 in
private theorem coneResidue_eval :
    coneResidue (k := k) (K := K) (fun j : Fin 3 => coneCoordinatesD (k := k) (K := K) j.castSucc) =
      coneFieldMap (k := k) (K := K) (coneCoordinates (Fin.last 3)) := by
  have hb : (⇑(coneDifferentialBasis (k := k) (K := K))) =
      (fun j : Fin 3 => coneCoordinatesD j.castSucc) := Module.Basis.coe_mk _ _
  simp only [coneResidue, ← hb, AlternatingMap.smul_apply, Module.Basis.det_self,
    smul_eq_mul, mul_one]

end ConeVolume

section LocalDifferential

variable {K : Type u} [Field K] [Algebra k K] [CharZero K]
variable {A : Type u} [CommRing A] [Algebra k A]

private theorem differential_sum_sq_relation {n : ℕ}
    (f : A →ₐ[k] K) (x : Fin n → A) (c : k)
    (h : algebraMap k A c + ∑ j, x j ^ 2 = 0) :
    ∑ j, f (x j) • KaehlerDifferential.D k K (f (x j)) = 0 := by
  let D := KaehlerDifferential.D k K
  have h' := congrArg (D ∘ f) h
  simp only [Function.comp_apply, map_add, map_sum, map_pow, AlgHom.commutes, map_zero,
    Derivation.map_algebraMap, zero_add] at h'
  have he (j : Fin n) : D (f (x j) ^ 2) = (2 : K) • (f (x j) • D (f (x j))) := by
    rw [pow_two, Derivation.leibniz, two_smul]
  change (∑ j, D (f (x j) ^ 2)) = 0 at h'
  simp only [he, ← Finset.smul_sum] at h'
  exact (smul_eq_zero.mp h').resolve_left two_ne_zero

private theorem solve_differential_sum {n : ℕ} (f : A →ₐ[k] K) (x : Fin (n + 1) → A)
    (j : Fin (n + 1)) (u : Aˣ) (hu : (u : A) = x j)
    (h : ∑ i, f (x i) • KaehlerDifferential.D k K (f (x i)) = 0) :
    KaehlerDifferential.D k K (f (x j)) =
      ∑ i : Fin n, f (-(↑u⁻¹ : A) * x (j.succAbove i)) •
        KaehlerDifferential.D k K (f (x (j.succAbove i))) := by
  let D := KaehlerDifferential.D k K
  rw [Fin.sum_univ_succAbove _ j, ← hu] at h
  have h' : f (↑u : A) • D (f (↑u : A)) =
      -(∑ i : Fin n, f (x (j.succAbove i)) • D (f (x (j.succAbove i)))) :=
    eq_neg_of_add_eq_zero_left h
  change D (f (x j)) = _
  calc
    D (f (x j)) = f (↑u⁻¹ : A) • (f (↑u : A) • D (f (↑u : A))) := by
      rw [← hu, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]
    _ = _ := by
      rw [h', smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_neg, smul_smul, neg_mul, neg_smul]

private theorem canonicalGenerator_transport {B : Type u} [CommRing B]
    (F : A ≃+* B) (ι : B →+* K) {n : ℕ}
    (ω : AlternatingMap K (KaehlerDifferential k K) K (Fin n)) (b : K) :
    CanonicalGenerator (ι.comp F.toRingHom) ω b → CanonicalGenerator ι ω b := by
  rintro ⟨hb, ⟨t, ht⟩, h⟩
  refine ⟨hb, ⟨F ∘ t, ht⟩, ?_⟩
  intro v
  obtain ⟨a, ha⟩ := h (F.symm ∘ v)
  refine ⟨F a, ?_⟩
  change ω (fun j => KaehlerDifferential.D k K (ι (F (F.symm (v j))))) = ι (F a) * b at ha
  simp only [RingEquiv.apply_symm_apply] at ha
  exact ha

end LocalDifferential

section ExceptionalStalk

set_option maxHeartbeats 800000 in
private theorem codimensionOne_of_openImmersion {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (x : A) : CodimensionOne x ↔ CodimensionOne (f x) := by
  unfold CodimensionOne
  rw [← (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.ringKrullDim]

set_option maxHeartbeats 800000 in
private theorem coneBlowupChartι_open (i : Fin 4) :
    IsOpenImmersion (coneBlowupChartι (k := k) i) := by
  change IsOpenImmersion ((coneBlowupChartIso (k := k) i).inv ≫ (coneBlowupChartOpen (k := k) i).ι)
  infer_instance

set_option maxHeartbeats 800000 in
private theorem coneBlowupChartι_cover (z : (coneBlowup (k := k)).carrier) :
    ∃ (i : Fin 4) (q : PrimeSpectrum (ConeReesChart (k := k) i)), coneBlowupChartι i q = z := by
  obtain ⟨i, hz⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show z ∈ ⨆ i : Fin 4, coneBlowupChartOpen (k := k) i from
      coneBlowupChartOpen_cover (k := k) ▸ trivial)
  haveI := coneBlowupChartι_open (k := k) i
  have h : (coneBlowupChartι (k := k) i).opensRange = coneBlowupChartOpen i := by
    unfold coneBlowupChartι coneBlowupChartOpen
    exact Proj.opensRange_awayι _ _ _ _
  rw [← h] at hz
  obtain ⟨q, hq⟩ := hz
  exact ⟨i, q, hq⟩

set_option maxHeartbeats 800000 in
private theorem coneBlowupChart_exceptional (i : Fin 4) (q : PrimeSpectrum (ConeReesChart (k := k) i))
    (h₁ : CodimensionOne (coneBlowupChartι (k := k) i q))
    (h₂ : CodimensionAtLeastTwo (coneBlowupMorphism (coneBlowupChartι (k := k) i q))) :
    coneReesBase i (coneCoordinates (k := k) i) ∈ q.asIdeal := by
  letI : IsDomain (ConeRing k) := coneRing_domain
  let t := coneReesBase i (coneCoordinates (k := k) i)
  letI : Algebra (ConeReesChart (k := k) i) (ConeAwayAt (k := k) i) :=
    (coneReesToAway (k := k) i).toAlgebra
  letI : IsLocalization.Away t (ConeAwayAt (k := k) i) :=
    reesChart_away _ (coneBlowupIdeal_mem i) (coneCoordinate_ne_zero i)
  let j : Spec (CommRingCat.of (ConeAwayAt (k := k) i)) ⟶
      Spec (CommRingCat.of (ConeReesChart (k := k) i)) :=
    Spec.map (CommRingCat.ofHom (coneReesToAway (k := k) i))
  haveI : IsOpenImmersion j := IsOpenImmersion.of_isLocalization t
  haveI := coneBlowupChartι_open (k := k) i
  by_contra ht
  have hq : q ∈ Set.range j := by
    change q ∈ Set.range (PrimeSpectrum.comap (algebraMap
      (ConeReesChart (k := k) i) (ConeAwayAt (k := k) i)))
    rw [PrimeSpectrum.localization_away_comap_range (ConeAwayAt (k := k) i) t]
    exact ht
  obtain ⟨a, ha⟩ := hq
  have hcomp : (j ≫ coneBlowupChartι (k := k) i) ≫ coneBlowupMorphism =
      Spec.map (CommRingCat.ofHom (algebraMap (ConeRing k) (ConeAwayAt (k := k) i))) := by
    rw [Category.assoc, coneBlowupChartι_comp]
    dsimp only [j]
    erw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (coneReesToAway_base (k := k) i)
  haveI : IsOpenImmersion ((j ≫ coneBlowupChartι (k := k) i) ≫ coneBlowupMorphism) := by
    rw [hcomp]
    exact IsOpenImmersion.of_isLocalization (coneCoordinates (k := k) i)
  have ha' : CodimensionOne a := (codimensionOne_of_openImmersion (j ≫ coneBlowupChartι i) a).mpr (by
    change CodimensionOne (coneBlowupChartι (k := k) i (j a))
    rwa [ha])
  have hh := (codimensionOne_of_openImmersion ((j ≫ coneBlowupChartι (k := k) i) ≫
    coneBlowupMorphism) a).mp ha'
  change CodimensionOne (coneBlowupMorphism (coneBlowupChartι (k := k) i (j a))) at hh
  rw [ha] at hh
  exact (not_lt_of_ge hh.le) h₂

set_option maxHeartbeats 800000 in
private theorem coneVertex_coordinates (i : Fin 4) : coneVertex (coneCoordinates (k := k) i) = 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change coneVertex (k := k) (AdjoinRoot.root (coneEquation (k := k))) = 0
    simp [coneVertex]
  · simp only [coneCoordinates, Fin.lastCases_castSucc]
    change coneVertex (k := k) (AdjoinRoot.of (coneEquation (k := k)) (MvPolynomial.X j)) = 0
    simp [coneVertex]

set_option maxHeartbeats 800000 in
private theorem coneBlowupIdeal_eq_ker : coneBlowupIdeal (k := k) = RingHom.ker coneVertex := by
  let I := coneBlowupIdeal (k := k)
  let φ := Ideal.Quotient.mk I
  let ψ := (algebraMap k (ConeRing k ⧸ I)).comp (coneVertex (k := k))
  have hφ : φ = ψ := by
    apply coneRing_hom_ext
    · intro a
      change φ (algebraMap k (ConeRing k) a) = algebraMap k (ConeRing k ⧸ I) (coneVertex
        (algebraMap k (ConeRing k) a))
      have h : coneVertex (algebraMap k (ConeRing k) a) = a := by
        change coneVertex (AdjoinRoot.of coneEquation (MvPolynomial.C a)) = a
        simp [coneVertex]
      rw [h]
      rfl
    · intro j
      change φ (coneCoordinates j) = algebraMap k (ConeRing k ⧸ I) (coneVertex (coneCoordinates j))
      rw [coneVertex_coordinates, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (coneBlowupIdeal_mem j)
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact coneVertex_coordinates j
  · intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ a = 0
    rw [hφ, RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]

set_option maxHeartbeats 800000 in
private theorem cone_codimensionOne_coordinate (q : (coneVariety (k := k)).carrier)
    (hq : CodimensionOne q) : ∃ i, coneCoordinates (k := k) i ∉ q.asIdeal := by
  by_contra! h
  have hp : coneBlowupIdeal (k := k) ≤ q.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h j
  have hmax : (coneBlowupIdeal (k := k)).IsMaximal := by
    rw [coneBlowupIdeal_eq_ker]
    exact RingHom.ker_isMaximal_of_surjective _ coneVertex_surjective
  have H := hmax.eq_of_le q.isPrime.ne_top hp
  have he : q = vertexImmersion (genericPoint (fieldPoint (k := k)).carrier) := by
    apply PrimeSpectrum.ext
    rw [← H, coneBlowupIdeal_eq_ker]
    change RingHom.ker (coneVertex (k := k)) =
      Ideal.comap coneVertex (genericPoint (fieldPoint (k := k)).carrier).asIdeal
    change RingHom.ker (coneVertex (k := k)) =
      Ideal.comap coneVertex (genericPoint (Spec (CommRingCat.of k))).asIdeal
    rw [genericPoint_eq_bot_of_affine]
    rfl
  rw [he] at hq
  exact (not_lt_of_ge hq.le) coneVertex_height

end ExceptionalStalk

variable {K M : Type u} [Field K] [AddCommGroup M] [Module K M]

private theorem update_vec_one (a b c d : M) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by
  ext j
  fin_cases j <;> simp [Function.update]

private theorem update_vec_two (a b c d : M) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by
  ext j
  fin_cases j <;> simp [Function.update]

private theorem residue_chart_scaling (ω : AlternatingMap K M K (Fin 3))
    (dt du dv : M) (t u v : K) :
    ω ![dt, t • du + u • dt, t • dv + v • dt] = t ^ 2 * ω ![dt, du, dv] := by
  have add₁ (a b c d : M) : ω ![a, b + c, d] = ω ![a, b, d] + ω ![a, c, d] := by
    simpa only [update_vec_one] using ω.map_update_add ![a, b, d] 1 b c
  have add₂ (a b c d : M) : ω ![a, b, c + d] = ω ![a, b, c] + ω ![a, b, d] := by
    simpa only [update_vec_two] using ω.map_update_add ![a, b, c] 2 c d
  have smul₁ (a b c : M) (r : K) : ω ![a, r • b, c] = r * ω ![a, b, c] := by
    simpa only [update_vec_one, smul_eq_mul] using ω.map_update_smul ![a, b, c] 1 r b
  have smul₂ (a b c : M) (r : K) : ω ![a, b, r • c] = r * ω ![a, b, c] := by
    simpa only [update_vec_two, smul_eq_mul] using ω.map_update_smul ![a, b, c] 2 r c
  have zero₁ (a b : M) : ω ![a, a, b] = 0 :=
    ω.map_eq_zero_of_eq ![a, a, b] (i := 0) (j := 1) rfl (by decide)
  have zero₂ (a b : M) : ω ![a, b, a] = 0 :=
    ω.map_eq_zero_of_eq ![a, b, a] (i := 0) (j := 2) rfl (by decide)
  rw [add₁, add₂, smul₁, smul₂, smul₂, zero₂, smul₁, zero₁]
  ring

private theorem residue_eval_replace (ω : AlternatingMap K M K (Fin 3))
    (v : Fin 3 → M) (z : M) (x : Fin 3 → K) (r : K) (hr : r ≠ 0)
    (hω : ω v = r) (hrv : r • z + ∑ j, x j • v j = 0) (i : Fin 3) :
    ω (Function.update v i z) = -x i := by
  let L : M →ₗ[K] K := ω.toMultilinearMap.toLinearMap v i
  have hL (w : M) : L w = ω (Function.update v i w) := rfl
  have he : L (v i) = r := by rw [hL, Function.update_eq_self, hω]
  have hz (j : Fin 3) (hj : j ≠ i) : L (v j) = 0 := by
    rw [hL]
    refine ω.map_eq_zero_of_eq _ (i := i) (j := j) ?_ hj.symm
    rw [Function.update_self, Function.update_of_ne hj]
  have hsum : ∑ j, x j • L (v j) = x i * r := by
    rw [Finset.sum_eq_single i]
    · rw [he, smul_eq_mul]
    · intro j _ hj
      rw [hz j hj, smul_zero]
    · simp
  have h := congrArg L hrv
  rw [map_add, map_zero, map_smul, map_sum] at h
  simp only [map_smul] at h
  rw [hsum, hL z, smul_eq_mul] at h
  apply mul_left_cancel₀ hr
  linear_combination h

section ResidueOrder

variable {K M : Type u} [Field K] [AddCommGroup M] [Module K M]

private theorem alternating_complement_reindex {n : ℕ}
    (ω : AlternatingMap K M K (Fin n)) (v : Fin (n + 1) → M)
    (f g : Fin n → Fin (n + 1)) (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : Set.range f ⊆ Set.range g) :
    ω (v ∘ f) = ω (v ∘ g) ∨ ω (v ∘ f) = -ω (v ∘ g) := by
  classical
  choose p hp using fun j => hfg (Set.mem_range_self j)
  have hinj : Function.Injective p := fun a b hab =>
    hf ((hp a).symm.trans (congrArg g hab |>.trans (hp b)))
  let e := Equiv.ofBijective p ⟨hinj, Finite.surjective_of_injective hinj⟩
  have h : v ∘ f = (v ∘ g) ∘ e := by
    funext j
    exact congrArg v (hp j).symm
  rw [h, ω.map_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs
  · left
    rw [hs, one_smul]
  · right
    rw [hs]
    change (-1 : ℤ) • ω (v ∘ g) = -ω (v ∘ g)
    simp

private theorem residue_eval_complement (ω : AlternatingMap K M K (Fin 3))
    (v : Fin 4 → M) (x : Fin 4 → K) (i : Fin 4)
    (hx : x (Fin.last 3) ≠ 0)
    (hω : ω (fun j : Fin 3 => v j.castSucc) = x (Fin.last 3))
    (hv : ∑ j, x j • v j = 0) :
    ω (v ∘ i.succAbove) = x i ∨ ω (v ∘ i.succAbove) = -x i := by
  classical
  refine Fin.lastCases ?_ (fun j => ?_) i
  · left
    simpa only [Function.comp_def, Fin.succAbove_last] using hω
  · let f : Fin 3 → Fin 4 := Function.update Fin.castSucc j (Fin.last 3)
    have hf : Function.Injective f := by
      intro a b hab
      by_cases ha : a = j <;> by_cases hb : b = j
      · exact ha.trans hb.symm
      · change Function.update Fin.castSucc j (Fin.last 3) a =
          Function.update Fin.castSucc j (Fin.last 3) b at hab
        rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact (Fin.castSucc_ne_last b hab.symm).elim
      · change Function.update Fin.castSucc j (Fin.last 3) a =
          Function.update Fin.castSucc j (Fin.last 3) b at hab
        rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact (Fin.castSucc_ne_last a hab).elim
      · exact Fin.castSucc_injective _ (by simpa [f, ha, hb] using hab)
    have hfg : Set.range (Fin.succAbove j.castSucc) ⊆ Set.range f := by
      rintro a ⟨b, hb⟩
      have ha : a ≠ j.castSucc := hb ▸ Fin.succAbove_ne _ b
      revert ha
      refine Fin.lastCases ?_ (fun c hc => ?_) a
      · intro _
        exact ⟨j, Function.update_self _ _ _⟩
      · have hc' : c ≠ j := fun h => hc (congrArg Fin.castSucc h)
        exact ⟨c, Function.update_of_ne hc' _ _⟩
    have hform : v ∘ f = Function.update (fun b : Fin 3 => v b.castSucc) j (v (Fin.last 3)) := by
      funext b
      by_cases hb : b = j <;> simp [f, hb]
    have hr : ω (v ∘ f) = -x j.castSucc := by
      rw [hform]
      apply residue_eval_replace _ _ _ _ _ hx hω _ j
      rw [Fin.sum_univ_castSucc (fun l => x l • v l)] at hv
      simpa only [add_comm] using hv
    rcases alternating_complement_reindex ω v _ _ Fin.succAbove_right_injective hf hfg with h | h
    · exact Or.inr (h.trans hr)
    · exact Or.inl (by rw [h, hr, neg_neg])

end ResidueOrder

section FinalStalk

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def localSpecEquiv {A : Type u} [CommRing A] (q : PrimeSpectrum A) :
    Localization.AtPrime q.asIdeal ≃+* (Spec (CommRingCat.of A)).presheaf.stalk q :=
  (Spec.stalkIso (CommRingCat.of A) q).symm.commRingCatIsoToRingEquiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem localSpecEquiv_base {A : Type u} [CommRing A] (q : PrimeSpectrum A) (a : A) :
    localSpecEquiv q (algebraMap A (Localization.AtPrime q.asIdeal) a) = specStalkMap q a :=
  (DFunLike.congr_fun (specStalkMap_eq q) a).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem birational_functionFields_at {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] {r : Y ⟶ X} (hr : Birational r) (z : Y)
    (a : X.presheaf.stalk (r z)) :
    birational_functionFields hr (algebraMap (Y.presheaf.stalk z) Y.functionField
      ((r.stalkMap z).hom a)) = algebraMap (X.presheaf.stalk (r z)) X.functionField a := by
  have H := Scheme.Hom.stalkSpecializes_stalkMap r (genericPoint Y) z
    (genericPoint_specializes z)
  have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H) a
  change ((r.stalkMap (genericPoint Y)).hom
      ((X.presheaf.stalkSpecializes _).hom a)) =
    algebraMap (Y.presheaf.stalk z) Y.functionField ((r.stalkMap z).hom a) at he
  rw [← he, birational_functionFields_stalk]
  have hcomp (y : X) (hy : y = genericPoint X) (h : y ⤳ r z) :
      algebraMap (X.presheaf.stalk y) X.functionField ((X.presheaf.stalkSpecializes h).hom a) =
        algebraMap (X.presheaf.stalk (r z)) X.functionField a := by
    subst y
    change ((X.presheaf.stalkSpecializes h ≫
      X.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint X))).hom a) = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
    rfl
  exact hcomp _ (birational_generic hr) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def conePolynomialChart (i : Fin 4) :
    Spec (CommRingCat.of (Polynomial (QuadChart k))) ⟶ (coneBlowup (k := k)).carrier :=
  Spec.map (CommRingCat.ofHom (chartToConeReesEquiv (k := k) i).symm.toRingHom) ≫
    coneBlowupChartι i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem conePolynomialChart_open (i : Fin 4) :
    IsOpenImmersion (conePolynomialChart (k := k) i) := by
  letI := coneBlowupChartι_open (k := k) i
  let F : CommRingCat.of (ConeReesChart (k := k) i) ≅ CommRingCat.of (Polynomial (QuadChart k)) :=
    RingEquiv.toCommRingCatIso (R := ConeReesChart (k := k) i) (S := Polynomial (QuadChart k))
      (chartToConeReesEquiv (k := k) i).symm
  let f : CommRingCat.of (ConeReesChart (k := k) i) ⟶ CommRingCat.of (Polynomial (QuadChart k)) :=
    CommRingCat.ofHom (chartToConeReesEquiv (k := k) i).symm.toRingHom
  letI : IsIso f := by
    change IsIso F.hom
    infer_instance
  change IsOpenImmersion (Spec.map f ≫ coneBlowupChartι i)
  infer_instance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem conePolynomialChart_comp (i : Fin 4) :
    conePolynomialChart (k := k) i ≫ coneBlowupMorphism =
      Spec.map (CommRingCat.ofHom (chartMapAt (k := k) i).toRingHom) := by
  rw [conePolynomialChart, Category.assoc, coneBlowupChartι_comp]
  erw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (chartToConeReesEquiv (k := k) i).symm (coneReesBase i a) = chartMapAt i a
  apply (chartToConeReesEquiv (k := k) i).injective
  rw [RingEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (chartToConeRees_comp (k := k) i) a).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem conePolynomialChart_cover (z : (coneBlowup (k := k)).carrier) :
    ∃ (i : Fin 4) (q : PrimeSpectrum (Polynomial (QuadChart k))), conePolynomialChart i q = z := by
  obtain ⟨i, p, hp⟩ := coneBlowupChartι_cover z
  let q := PrimeSpectrum.comap (chartToConeReesEquiv (k := k) i).toRingHom p
  refine ⟨i, q, ?_⟩
  change coneBlowupChartι (k := k) i (PrimeSpectrum.comap
    (chartToConeReesEquiv (k := k) i).symm.toRingHom q) = z
  rw [← hp]
  congr 1
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro a
  change (chartToConeReesEquiv (k := k) i) ((chartToConeReesEquiv (k := k) i).symm a) ∈
    p.asIdeal ↔ a ∈ p.asIdeal
  rw [RingEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def openStalkIso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (x : X) :
    Y.presheaf.stalk (j x) ≅ X.presheaf.stalk x :=
  asIso (j.stalkMap x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def openChartStalkEquiv {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (q : PrimeSpectrum A) :
    Localization.AtPrime q.asIdeal ≃+* Y.presheaf.stalk (j q) :=
  (localSpecEquiv q).trans (openStalkIso j q).symm.commRingCatIsoToRingEquiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem openChartStalkEquiv_naturality {A B : Type u} [CommRing A] [CommRing B]
    {Y : Scheme.{u}} (j : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j]
    (r : Y ⟶ Spec (CommRingCat.of A)) (f : A →+* B)
    (h : j ≫ r = Spec.map (CommRingCat.ofHom f))
    (q : PrimeSpectrum B) (a : A) :
    openChartStalkEquiv j q (algebraMap B (Localization.AtPrime q.asIdeal) (f a)) =
      (r.stalkMap (j q)).hom (specStalkMap (r (j q)) a) := by
  apply (openStalkIso j q).commRingCatIsoToRingEquiv.injective
  rw [openChartStalkEquiv, RingEquiv.trans_apply, localSpecEquiv_base]
  change ((openStalkIso j q).inv ≫ (openStalkIso j q).hom).hom
    (specStalkMap q (f a)) = ((r.stalkMap (j q)) ≫ j.stalkMap q).hom
      (specStalkMap (r (j q)) a)
  rw [Iso.inv_hom_id]
  erw [← Scheme.Hom.stalkMap_comp]
  have hs (s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A))
      (hs : s = Spec.map (CommRingCat.ofHom f)) :
      (s.stalkMap q).hom (specStalkMap (s q) a) = specStalkMap q (f a) := by
    subst s
    exact specStalkMap_naturality f q a
  exact (hs (j ≫ r) h).symm

end FinalStalk

section CanonicalFinal

variable {K : Type u} [Field K] [Algebra k K] [CharZero K]
variable {A : Type u} [CommRing A] [Algebra k A]

set_option maxHeartbeats 800000 in
private theorem derivativeSubalgebra_generator {n : ℕ} (ι : A →ₐ[k] K) (t : Fin n → A)
    (j : Fin n) :
    t j ∈ derivativeSubalgebra ι (fun l => KaehlerDifferential.D k K (ι (t l))) := by
  classical
  refine ⟨fun l => if l = j then 1 else 0, ?_⟩
  simp only [apply_ite ι, map_one, map_zero, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 800000 in
private theorem derivativeSubalgebra_missing {n : ℕ} (ι : A →ₐ[k] K) (x : Fin (n + 1) → A)
    (j : Fin (n + 1)) (hj : IsUnit (x j))
    (h : ∑ i, ι (x i) • KaehlerDifferential.D k K (ι (x i)) = 0) (l : Fin (n + 1)) :
    x l ∈ derivativeSubalgebra ι (fun i => KaehlerDifferential.D k K (ι (x (j.succAbove i)))) := by
  by_cases hl : l = j
  · subst l
    obtain ⟨a, ha⟩ := hj
    exact ⟨_, solve_differential_sum ι x j a ha h⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
    exact derivativeSubalgebra_generator ι (x ∘ j.succAbove) i

set_option maxHeartbeats 800000 in
private theorem derivativeSubalgebra_chart_missing (ι : A →ₐ[k] K) (t : A) (x : Fin 3 → A)
    (j : Fin 3) (hj : IsUnit (x j))
    (h : ∑ i, ι (x i) • KaehlerDifferential.D k K (ι (x i)) = 0) (l : Fin 3) :
    x l ∈ derivativeSubalgebra ι
      (fun i => KaehlerDifferential.D k K (ι (Fin.cons (α := fun _ => A) t (x ∘ j.succAbove) i))) := by
  have H := derivativeSubalgebra_missing ι x j hj h l
  obtain ⟨c, hc⟩ := H
  exact ⟨Fin.cons (α := fun _ => A) 0 c, by simpa [Fin.sum_univ_succ, Function.comp_def] using hc⟩

set_option maxHeartbeats 800000 in
private theorem canonical_of_derivativeSubalgebra {n : ℕ}
    (ι : A →ₐ[k] K) (ω : AlternatingMap K (KaehlerDifferential k K) K (Fin n))
    (t : Fin n → A) (h : ∀ a, a ∈ derivativeSubalgebra ι (fun j => KaehlerDifferential.D k K (ι (t j))))
    (hb : ω (fun j => KaehlerDifferential.D k K (ι (t j))) ≠ 0) :
    CanonicalGenerator ι.toRingHom ω (ω (fun j => KaehlerDifferential.D k K (ι (t j)))) := by
  classical
  refine ⟨hb, ⟨t, rfl⟩, ?_⟩
  intro s
  let v (j : Fin n) := KaehlerDifferential.D k K (ι (t j))
  choose c hc using fun j : Fin n => h (s j)
  have hv : (fun j => KaehlerDifferential.D k K (ι (s j))) =
      fun j => ∑ l, ι (c j l) • v l := funext hc
  have H (p : Fin n → Fin n) :
      ∃ a : A, ω (fun j => ι (c j (p j)) • v (p j)) = ι a * ω v := by
    rw [ω.map_smul_univ, smul_eq_mul, ← map_prod]
    by_cases hp : Function.Injective p
    · let e := Equiv.ofBijective p ⟨hp, Finite.surjective_of_injective hp⟩
      change ∃ a : A, ι (∏ j, c j (p j)) * ω (v ∘ e) = ι a * ω v
      rw [ω.map_perm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he
      · exact ⟨_, by rw [he, one_smul]⟩
      · refine ⟨-(∏ j, c j (p j)), ?_⟩
        rw [he, map_neg, neg_mul]
        change ι (∏ j, c j (p j)) * ((-1 : ℤ) • ω v) = -(ι (∏ j, c j (p j)) * ω v)
        simp
    · change ∃ a : A, ι (∏ j, c j (p j)) * ω (v ∘ p) = ι a * ω v
      rw [ω.map_eq_zero_of_not_injective (v ∘ p) (fun hv' => hp (Function.Injective.of_comp hv'))]
      exact ⟨0, by simp⟩
  choose a ha using H
  refine ⟨∑ p ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin n))), a p, ?_⟩
  change ω (fun j => KaehlerDifferential.D k K (ι (s j))) = ι _ * ω v
  rw [hv]
  change ω.toMultilinearMap (fun j => ∑ l, ι (c j l) • v l) = _
  rw [MultilinearMap.map_sum_finset]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  exact ha p

end CanonicalFinal

/- Omitting a unit coordinate gives a local generator on the cone. In a
blowup chart omit a unit direction coordinate y and keep the parameter t.
Alternation cancels the terms with repeated dt, so the new generator b
satisfies t b = ±y. Thus 1 is a multiple of b by an element of the
exceptional ideal. -/
section LocalResidues

variable {K : Type u} [Field K] [Algebra k K] [CharZero K]
variable [Algebra (ConeRing k) K] [IsScalarTower k (ConeRing k) K]
variable [IsFractionRing (ConeRing k) K]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneResidue_complement (i : Fin 4) :
    coneResidue (k := k) (K := K) (coneCoordinatesD (k := k) (K := K) ∘ i.succAbove) =
      coneFieldMap (k := k) (K := K) (coneCoordinates i) ∨
    coneResidue (k := k) (K := K) (coneCoordinatesD (k := k) (K := K) ∘ i.succAbove) =
      -coneFieldMap (k := k) (K := K) (coneCoordinates i) :=
  residue_eval_complement (coneResidue (k := k) (K := K))
    (coneCoordinatesD (k := k) (K := K))
    (fun l => coneFieldMap (k := k) (K := K) (coneCoordinates l))
    i (coneFieldMap_ne_zero (Fin.last 3)) coneResidue_eval (cone_differential_relation coneFieldMap)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneBaseResidue (q : PrimeSpectrum (ConeRing k)) (i : Fin 4)
    (hi : coneCoordinates (k := k) i ∉ q.asIdeal)
    {A : Type u} [CommRing A] [Algebra (ConeRing k) A]
    [IsLocalization.AtPrime A q.asIdeal]
    (g : A →+* K)
    (hg : ∀ a, g (algebraMap (ConeRing k) _ a) = coneFieldMap (k := k) (K := K) a) :
    ∃ (b : K) (a : A),
      CanonicalGenerator (k := k) g coneResidue b ∧ IsUnit a ∧ 1 = g a * b := by
  letI : Algebra k A :=
    ((algebraMap (ConeRing k) A).comp (algebraMap k (ConeRing k))).toAlgebra
  letI : IsScalarTower k (ConeRing k) A := by
    apply IsScalarTower.of_algebraMap_eq'
    rfl
  let ι : A →ₐ[k] K := ⟨g, fun a => by
    exact (hg (algebraMap k (ConeRing k) a)).trans
      ((coneFieldMap (k := k) (K := K)).commutes a)⟩
  have hι (a : ConeRing k) : ι (algebraMap (ConeRing k) A a) =
      coneFieldMap (k := k) (K := K) a := hg a
  change ∃ (b : K) (a : A), CanonicalGenerator (k := k) ι.toRingHom coneResidue b ∧
    IsUnit a ∧ 1 = ι a * b
  let f := IsScalarTower.toAlgHom k (ConeRing k) A
  let x (j : Fin 4) := f (coneCoordinates j)
  let v (j : Fin 3) := KaehlerDifferential.D k K (ι (x (i.succAbove j)))
  let b := coneResidue v
  have he : ι.comp f = coneFieldMap (k := k) (K := K) := AlgHom.ext hι
  have hunit : IsUnit (x i) :=
    IsLocalization.map_units (M := q.asIdeal.primeCompl) A ⟨_, hi⟩
  have hrel : ∑ j, ι (x j) • KaehlerDifferential.D k K (ι (x j)) = 0 := by
    have h := cone_differential_relation (ι.comp f)
    exact h
  have hv : v = coneCoordinatesD (k := k) (K := K) ∘ i.succAbove := by
    funext j
    exact congrArg (KaehlerDifferential.D k K) (DFunLike.congr_fun he _)
  obtain ⟨u, hu⟩ := hunit
  have H : b = ι (u : A) ∨ b = -ι (u : A) := by
    rw [hu]
    change coneResidue v = ι (x i) ∨ coneResidue v = -ι (x i)
    have hi' : ι (x i) = coneFieldMap (coneCoordinates i) := hι _
    rw [hv, hi']
    exact coneResidue_complement (k := k) (K := K) i
  have hb : b ≠ 0 := by
    have hn := (Units.isUnit (u.map ι.toMonoidHom)).ne_zero
    rcases H with h | h <;> rw [h]
    · exact hn
    · exact neg_ne_zero.mpr hn
  have hcan : CanonicalGenerator ι.toRingHom coneResidue b :=
    canonical_of_derivativeSubalgebra ι coneResidue (x ∘ i.succAbove)
      (derivativeSubalgebra_of_localization q.asIdeal.primeCompl ι v
        (cone_eval_mem_derivativeSubalgebra f ι v
          (derivativeSubalgebra_missing ι x i ⟨u, hu⟩ hrel))) hb
  rcases H with h | h
  · refine ⟨b, ↑u⁻¹, hcan, Units.isUnit _, ?_⟩
    rw [h, ← map_mul, Units.inv_mul, map_one]
  · refine ⟨b, ↑(-u⁻¹), hcan, Units.isUnit _, ?_⟩
    change 1 = ι (-(↑u⁻¹ : A)) * b
    rw [h, map_neg, neg_mul_neg, ← map_mul, Units.inv_mul, map_one]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chart_indices_complement (i : Fin 4) (j : Fin 3) :
    ∃ (f : Fin 3 → Fin 4), f 0 = i ∧
      (∀ l : Fin 2, f l.succ = i.succAbove (j.succAbove l)) ∧
      Function.Injective f ∧ Set.range f ⊆ Set.range (i.succAbove j).succAbove := by
  let f : Fin 3 → Fin 4 := Fin.cons i (i.succAbove ∘ j.succAbove)
  have hf : Function.Injective f := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases (fun _ => rfl) (fun b' h => ?_) b
      exact ((Fin.succAbove_ne i (j.succAbove b')) h.symm).elim
    · refine Fin.cases (fun h => ?_) (fun b' h => ?_) b
      · exact ((Fin.succAbove_ne i (j.succAbove a')) h).elim
      · exact congrArg Fin.succ (Fin.succAbove_right_injective (Fin.succAbove_right_injective h))
  refine ⟨f, rfl, fun l => rfl, hf, ?_⟩
  rintro _ ⟨l, rfl⟩
  rw [Fin.range_succAbove]
  change f l ≠ i.succAbove j
  refine Fin.cases (Fin.succAbove_ne i j).symm (fun l' h => ?_) l
  exact (Fin.succAbove_ne j l') (Fin.succAbove_right_injective h)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coneChartResidue (i : Fin 4) (q : PrimeSpectrum (Polynomial (QuadChart k)))
    (hq : (Polynomial.X : Polynomial (QuadChart k)) ∈ q.asIdeal)
    {A : Type u} [CommRing A] [Algebra (Polynomial (QuadChart k)) A]
    [IsLocalization.AtPrime A q.asIdeal]
    [IsLocalRing A] (g : A →+* K)
    (hg : ∀ a, g (algebraMap (Polynomial (QuadChart k)) _ (chartMapAt i a)) =
      coneFieldMap (k := k) (K := K) a) :
    ∃ (b : K) (a : A),
      CanonicalGenerator (k := k) g coneResidue b ∧
      a ∈ IsLocalRing.maximalIdeal A ∧ 1 = g a * b := by
  letI : Algebra k A :=
    ((algebraMap (Polynomial (QuadChart k)) A).comp (algebraMap k (Polynomial (QuadChart k)))).toAlgebra
  letI : IsScalarTower k (Polynomial (QuadChart k)) A := by
    apply IsScalarTower.of_algebraMap_eq'
    rfl
  let ι : A →ₐ[k] K := ⟨g, fun a => by
    have h := hg (algebraMap k (ConeRing k) a)
    rw [(chartMapAt (k := k) i).commutes] at h
    exact h.trans ((coneFieldMap (k := k) (K := K)).commutes a)⟩
  have hι (a : ConeRing k) :
      ι (algebraMap (Polynomial (QuadChart k)) A (chartMapAt i a)) =
        coneFieldMap (k := k) (K := K) a := hg a
  change ∃ (b : K) (a : A), CanonicalGenerator (k := k) ι.toRingHom coneResidue b ∧
    a ∈ IsLocalRing.maximalIdeal A ∧ 1 = ι a * b
  let f := IsScalarTower.toAlgHom k (Polynomial (QuadChart k)) A
  let t : A := f Polynomial.X
  let x (j : Fin 3) : A := f (Polynomial.C (quadChartCoordinates j))
  have hrel : algebraMap k A 1 + ∑ j, x j ^ 2 = 0 := by
    have hh := congrArg (f.toRingHom.comp Polynomial.C) (quadChart_relation (k := k))
    have h' : (1 : A) + ∑ j, (f.toRingHom (Polynomial.C (quadChartCoordinates j))) ^ 2 = 0 := by
      simpa only [map_add, map_sum, map_pow, map_one, map_zero, RingHom.comp_apply] using hh
    rw [map_one]
    exact h'
  have hx : ∃ j, Polynomial.C (quadChartCoordinates (k := k) j) ∉ q.asIdeal := by
    by_contra! hh
    have hz : 1 + ∑ j, Polynomial.C (quadChartCoordinates (k := k) j) ^ 2 = 0 := by
      have he := congrArg Polynomial.C (quadChart_relation (k := k))
      simpa only [map_add, map_sum, map_pow, map_one, map_zero] using he
    have hm : (∑ j, Polynomial.C (quadChartCoordinates (k := k) j) ^ 2) ∈ q.asIdeal :=
      Ideal.sum_mem _ (fun j _ => Ideal.pow_mem_of_mem _ (hh j) 2 (by decide))
    have hn : (∑ j, Polynomial.C (quadChartCoordinates (k := k) j) ^ 2) = -1 :=
      eq_neg_of_add_eq_zero_right hz
    rw [hn, Ideal.neg_mem_iff] at hm
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
  obtain ⟨j, hj⟩ := hx
  have hunit : IsUnit (x j) := IsLocalization.map_units (M := q.asIdeal.primeCompl) A ⟨_, hj⟩
  let w : Fin 3 → A := Fin.cons (α := fun _ => A) t (x ∘ j.succAbove)
  let D := KaehlerDifferential.D k K
  let v : Fin 3 → KaehlerDifferential k K := fun l => D (ι (w l))
  let b := coneResidue v
  have ht : ι t = coneFieldMap (k := k) (K := K) (coneCoordinates i) := by
    have h := hι (coneCoordinates i)
    rw [chartMapAt_self] at h
    exact h
  have htx (l : Fin 3) : ι t * ι (x l) =
      coneFieldMap (k := k) (K := K) (coneCoordinates (i.succAbove l)) := by
    have h := hι (coneCoordinates (i.succAbove l))
    rw [chartMapAt_succAbove, map_mul, map_mul] at h
    exact h
  have htn : ι t ≠ 0 := by
    rw [ht]
    exact coneFieldMap_ne_zero i
  have hsc : (ι t)^2 * b = ι t * ι (x j) ∨ (ι t)^2 * b = -(ι t * ι (x j)) := by
    obtain ⟨p, hp₀, hpS, hp, hp'⟩ := chart_indices_complement i j
    let F := coneCoordinatesD (k := k) (K := K)
    let ω := coneResidue (k := k) (K := K)
    have hh := alternating_complement_reindex ω F p (i.succAbove j).succAbove
      hp Fin.succAbove_right_injective hp'
    have h₀ : F (p 0) = D (ι t) := by
      rw [hp₀, ht]
      rfl
    have hS (l : Fin 2) : F (p l.succ) =
        ι t • D (ι (x (j.succAbove l))) + ι (x (j.succAbove l)) • D (ι t) := by
      rw [hpS]
      change D (coneFieldMap (coneCoordinates (i.succAbove (j.succAbove l)))) = _
      rw [← htx, Derivation.leibniz]
    have hv : v = ![D (ι t), D (ι (x (j.succAbove 0))), D (ι (x (j.succAbove 1)))] := by
      funext l
      fin_cases l <;> rfl
    have hF : F ∘ p = ![D (ι t),
        ι t • D (ι (x (j.succAbove 0))) + ι (x (j.succAbove 0)) • D (ι t),
        ι t • D (ι (x (j.succAbove 1))) + ι (x (j.succAbove 1)) • D (ι t)] := by
      funext l
      fin_cases l
      · exact h₀
      · exact hS 0
      · exact hS 1
    have hb' : ω (F ∘ p) = (ι t)^2 * b := by
      rw [hF, residue_chart_scaling]
      exact congrArg ((ι t)^2 * ·) (congrArg ω hv.symm)
    have hc := coneResidue_complement (k := k) (K := K) (i.succAbove j)
    change ω (F ∘ (i.succAbove j).succAbove) = coneFieldMap (coneCoordinates (i.succAbove j)) ∨
      ω (F ∘ (i.succAbove j).succAbove) = -coneFieldMap (coneCoordinates (i.succAbove j)) at hc
    rw [← htx] at hc
    rw [hb'] at hh
    rcases hh with hh | hh <;> rcases hc with hc | hc
    · exact Or.inl (hh.trans hc)
    · exact Or.inr (hh.trans hc)
    · exact Or.inr (hh.trans (congrArg Neg.neg hc))
    · exact Or.inl (by rw [hh, hc, neg_neg])
  have H : ι t * b = ι (x j) ∨ ι t * b = -ι (x j) := by
    rcases hsc with h | h
    · left
      apply mul_left_cancel₀ htn
      rwa [← mul_assoc, ← pow_two]
    · right
      apply mul_left_cancel₀ htn
      rw [← mul_assoc, ← pow_two, mul_neg]
      exact h
  obtain ⟨u, hu⟩ := hunit
  have hb : b ≠ 0 := by
    have hn : ι (x j) ≠ 0 := by
      rw [← hu]
      exact (Units.isUnit (u.map ι.toMonoidHom)).ne_zero
    intro h
    rcases H with ht' | ht' <;> simp [h, hn, Ne.symm hn] at ht'
  have hcan : CanonicalGenerator ι.toRingHom coneResidue b :=
    canonical_of_derivativeSubalgebra ι coneResidue w
      (derivativeSubalgebra_of_localization q.asIdeal.primeCompl ι v
        (chart_eval_mem_derivativeSubalgebra f ι v (derivativeSubalgebra_generator ι w 0)
          (derivativeSubalgebra_chart_missing ι t x j ⟨u, hu⟩
            (differential_sum_sq_relation ι x 1 hrel)))) hb
  have hm : t ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal A]
    exact Ideal.mem_map_of_mem _ hq
  have ha : t * (↑u⁻¹ : A) ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalRing.maximalIdeal A).mul_mem_right _ hm
  have he : ι (↑u⁻¹ : A) * ι (x j) = 1 := by
    rw [← hu, ← map_mul, Units.inv_mul, map_one]
  rcases H with h | h
  · refine ⟨b, t * ↑u⁻¹, hcan, ha, ?_⟩
    rw [map_mul, mul_comm (ι t), mul_assoc, h, he]
  · refine ⟨b, -(t * ↑u⁻¹), hcan, (IsLocalRing.maximalIdeal A).neg_mem ha, ?_⟩
    rw [map_neg, map_mul, mul_comm (ι t), neg_mul, mul_assoc, h, mul_neg, neg_neg, he]

end LocalResidues

private theorem maximalIdeal_transport {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (F : A ≃+* B) {a : A}
    (ha : a ∈ IsLocalRing.maximalIdeal A) : F a ∈ IsLocalRing.maximalIdeal B := by
  apply (IsLocalRing.mem_maximalIdeal _).mpr
  intro h
  apply (IsLocalRing.mem_maximalIdeal a).mp ha
  have hu := h.map F.symm.toRingHom
  change IsUnit (F.symm (F a)) at hu
  simpa only [RingEquiv.symm_apply_apply] using hu

section TerminalFinal

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem coneSpec_generic (q : (coneVariety (k := k)).carrier) (a : ConeRing k) :
    algebraMap ((coneVariety (k := k)).carrier.presheaf.stalk q)
      (coneVariety (k := k)).carrier.functionField (specStalkMap q a) =
    specStalkMap (genericPoint (coneVariety (k := k)).carrier) a := by
  exact specStalkMap_specializes _ _ (genericPoint_specializes q) a

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem conePolynomialChart_exceptional (i : Fin 4)
    (q : PrimeSpectrum (Polynomial (QuadChart k)))
    (h₁ : CodimensionOne (conePolynomialChart (k := k) i q))
    (h₂ : CodimensionAtLeastTwo (coneBlowupMorphism (conePolynomialChart (k := k) i q))) :
    (Polynomial.X : Polynomial (QuadChart k)) ∈ q.asIdeal := by
  let a : ConeReesChart (k := k) i →+* Polynomial (QuadChart k) :=
    (chartToConeReesEquiv (k := k) i).symm.toRingHom
  let p := PrimeSpectrum.comap a q
  have h := coneBlowupChart_exceptional (k := k) i p h₁ h₂
  change a (coneReesBase i (coneCoordinates i)) ∈ q.asIdeal at h
  have he : a (coneReesBase i (coneCoordinates i)) = Polynomial.X := by
    apply (chartToConeReesEquiv (k := k) i).injective
    change _ = chartToConeRees i Polynomial.X
    rw [show (chartToConeReesEquiv (k := k) i) (a (coneReesBase i (coneCoordinates i))) =
      coneReesBase i (coneCoordinates i) from RingEquiv.apply_symm_apply _ _,
      chartToConeRees_X]
  rwa [he] at h

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem real_cone_terminal : Terminal (coneVariety (k := k)) := by
  let X := coneVariety (k := k)
  let Y := coneBlowup (k := k)
  let r := coneBlowupMorphism (k := k)
  let K := X.carrier.functionField
  letI : Algebra k K := functionFieldAlgebra X
  letI : Algebra (ConeRing k) K := coneFunctionFieldAlgebra (k := k)
  letI : IsScalarTower k (ConeRing k) K := coneFunctionFieldScalarTower (k := k)
  letI : IsFractionRing (ConeRing k) K := coneFunctionField_isFractionRing (k := k)
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let e := birational_functionFields (coneBlowup_birational (k := k))
  let ω := coneResidue (k := k) (K := K)
  have hrank : Module.finrank K (KaehlerDifferential k K) = 3 :=
    coneDifferential_finrank (k := k) (K := K)
  change Normal X ∧ ∃ (Y' : Variety k) (r' : Y'.carrier ⟶ X.carrier)
    (e' : Y'.carrier.functionField ≃+* K)
    (ω' : AlternatingMap K (KaehlerDifferential k K) K (Fin (Module.finrank K (KaehlerDifferential k K))))
    (m : ℕ), _
  rw [hrank]
  refine ⟨coneVariety_normal, Y, r, e, ω, 1, coneBlowup_resolution, ?_, by decide,
    birational_functionFields_stalk _, ?_⟩
  · intro h
    have hh := coneResidue_eval (k := k) (K := K)
    change ω _ = _ at hh
    rw [h, AlternatingMap.zero_apply] at hh
    exact coneFieldMap_ne_zero (k := k) (K := K) (Fin.last 3) hh.symm
  · intro x
    refine ⟨⊤, 1, trivial, one_ne_zero, ?_, ?_⟩
    · intro q₀ _ hq
      let q : PrimeSpectrum (ConeRing k) := q₀
      obtain ⟨i, hi⟩ := cone_codimensionOne_coordinate q hq
      let A := Localization.AtPrime q.asIdeal
      let F := localSpecEquiv q
      let ι : X.carrier.presheaf.stalk q →+* K := algebraMap _ K
      let g := ι.comp F.toRingHom
      have hg (a : ConeRing k) : g (algebraMap (ConeRing k) A a) =
          coneFieldMap (k := k) (K := K) a := by
        change ι (localSpecEquiv q (algebraMap (ConeRing k) A a)) = _
        erw [localSpecEquiv_base]
        exact coneSpec_generic q a
      obtain ⟨b, a, hb, ha, he⟩ := coneBaseResidue q i hi g hg
      change 1 = ι (F a) * b at he
      exact ⟨b, F a, canonicalGenerator_transport F ι ω b hb, ha.map F.toRingHom, by
        rw [pow_one]
        exact he⟩
    · intro z _ hz hz'
      obtain ⟨i, q, rfl⟩ := conePolynomialChart_cover z
      let j := conePolynomialChart (k := k) i
      letI : IsOpenImmersion j := conePolynomialChart_open (k := k) i
      let A := Localization.AtPrime q.asIdeal
      let F := openChartStalkEquiv j q
      let ι : Y.carrier.presheaf.stalk (j q) →+* K :=
        e.toRingHom.comp (algebraMap _ Y.carrier.functionField)
      let g := ι.comp F.toRingHom
      have hg (a : ConeRing k) :
          g (algebraMap (Polynomial (QuadChart k)) A (chartMapAt i a)) =
            coneFieldMap (k := k) (K := K) a := by
        change ι (openChartStalkEquiv j q
          (algebraMap (Polynomial (QuadChart k)) (Localization.AtPrime q.asIdeal)
            ((chartMapAt (k := k) i).toRingHom a))) = _
        erw [openChartStalkEquiv_naturality j r (chartMapAt (k := k) i).toRingHom
          (conePolynomialChart_comp (k := k) i)]
        exact (birational_functionFields_at (coneBlowup_birational (k := k)) (j q) _).trans
          (coneSpec_generic (r (j q)) a)
      obtain ⟨b, a, hb, ha, he⟩ := coneChartResidue i q
        (conePolynomialChart_exceptional i q hz hz') g hg
      change 1 = ι (F a) * b at he
      exact ⟨b, F a, canonicalGenerator_transport F ι ω b hb, maximalIdeal_transport F ha, by
        rw [pow_one]
        exact he⟩

end TerminalFinal

/- Take the full blowup for terminality and the one affine chart for the
given divisor. Any proposed birational section over the vertex would
yield a rational point on the smooth source of a resolution. -/
private theorem real_cone_model :
    let X := coneVariety (k := k)
    let i := vertexImmersion (k := k)
    ∃ (Y E : Variety k) (f : Y.carrier ⟶ X.carrier) (e : E.carrier ⟶ Y.carrier),
      Terminal X ∧ Normal Y ∧ OverBase Y X f ∧ Birational f ∧ PrimeDivisor E Y e ∧
      e ≫ f = E.toSpec ≫ i := by
  exact ⟨coneExceptionalChart, coneExceptionalDivisor, coneChartMorphism,
    coneExceptionalImmersion, real_cone_terminal, coneExceptional_normal, coneChart_overBase,
    coneChart_birational, coneExceptional_prime, coneExceptional_factors⟩

private theorem ulift_strict_order : IsStrictOrderedRing (ULift.{u} ℝ) where
  add_le_add_left a b h c := by
    change a.down + c.down ≤ b.down + c.down
    exact add_le_add_left (show a.down ≤ b.down from h) c.down
  le_of_add_le_add_left a b c h := by
    change b.down ≤ c.down
    exact le_of_add_le_add_left (show a.down + b.down ≤ a.down + c.down from h)
  zero_le_one := show (0 : ℝ) ≤ 1 from zero_le_one
  exists_pair_ne := ⟨0, 1, fun h => (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg ULift.down h)⟩
  mul_lt_mul_of_pos_left a ha b c h := by
    change a.down * b.down < a.down * c.down
    exact mul_lt_mul_of_pos_left (show b.down < c.down from h) (show 0 < a.down from ha)
  mul_lt_mul_of_pos_right a ha b c h := by
    change b.down * a.down < c.down * a.down
    exact mul_lt_mul_of_pos_right (show b.down < c.down from h) (show 0 < a.down from ha)

/- The obstruction applies to every smooth birational model of the cone.
Only the composite from the proposed section to that model is needed. -/
set_option maxHeartbeats 800000 in
private theorem cone_no_birational_section (Z T : Variety k)
    (g : Z.carrier ⟶ (coneVariety (k := k)).carrier)
    (j : T.carrier ⟶ Z.carrier) (s : T.carrier ⟶ (fieldPoint (k := k)).carrier)
    (hg : Resolution coneVariety Z g) (hs : Birational s)
    (hcomm : j ≫ g = s ≫ vertexImmersion) : False := by
  let X := coneVariety (k := k)
  let W := fieldPoint (k := k)
  let i := vertexImmersion (k := k)
  letI : IsAffine X.carrier := by dsimp [X, coneVariety, affineVariety]; infer_instance
  letI : IsIso W.toSpec := by dsimp [W, fieldPoint]; infer_instance
  have hi : OverBase W X i := vertexImmersion_overBase
  change j ≫ g = s ≫ i at hcomm
  obtain ⟨pt, hpt⟩ := birational_point s hs
  have hibase : i ≫ X.toSpec = W.toSpec := hi
  have hZ : (pt ≫ j) ≫ Z.toSpec = 𝟙 _ := by
    calc
      _ = pt ≫ (j ≫ g) ≫ X.toSpec := by rw [← hg.1]; simp only [Category.assoc, X]
      _ = pt ≫ s ≫ W.toSpec := by rw [hcomm]; simp only [Category.assoc, hibase]
      _ = _ := hpt
  let ι := (Scheme.ΓSpecIso (CommRingCat.of (ConeRing k))).inv
  let a (j : Fin 4) : Γ(X.carrier, ⊤) := ι.hom (coneCoordinates j)
  have ha : ∑ j, a j ^ 2 = 0 := by
    change (∑ j : Fin 4, ι.hom (coneCoordinates (k := k) j) ^ 2) = 0
    calc
      _ = ι.hom (∑ j, coneCoordinates (k := k) j ^ 2) := by rw [map_sum]; simp only [map_pow]
      _ = _ := by rw [coneCoordinates_relation, map_zero]
  have ha' : a (Fin.last 3) ≠ 0 :=
    (map_ne_zero_iff ι.hom (ConcreteCategory.bijective_of_isIso ι).1).2 coneCoordinates_nonzero
  exact affine_cone_no_smooth_lift X Z g hg.2.1 hg.2.2.2 a ha _ ha' _ hZ

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281604.main) := by
  intro h
  let k := ULift.{_} ℝ
  letI : CharZero k := ⟨fun a b hab => Nat.cast_injective (R := ℝ) (congrArg ULift.down hab)⟩
  have h₀ := @h k _ _
  letI : IsStrictOrderedRing k := by
    exact ulift_strict_order
  let X := coneVariety (k := k)
  let W := fieldPoint (k := k)
  let i := vertexImmersion (k := k)
  obtain ⟨Y, E, f, e, ht, hY, hf, hbf, he, hcomp⟩ := real_cone_model (k := k)
  have hp : Function.Surjective E.toSpec := fun x =>
    ⟨genericPoint E.carrier, Subsingleton.elim _ x⟩
  have hi : OverBase W X i := vertexImmersion_overBase
  obtain ⟨Z, E', T, g, e', j', s, hg, _, _, _, _, hs, hcomm⟩ :=
    h₀ X Y W E f e i E.toSpec ht hY fieldPoint_normal hf hbf he hi
      vertexImmersion_closed coneVertex_height hp hcomp
  exact cone_no_birational_section Z T g (j' ≫ e') s hg hs (by rwa [Category.assoc])
