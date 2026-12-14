import OMAReductions.R_arxiv_2605_12793_R1

-- Credit: @longvvy

namespace OMA.H3_arxiv_2605_12793_R1

open Matrix MvPolynomial

section Jacobian

lemma isUnit_one_sub_of_rank_lt {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (N : Matrix ι ι R) (rank : ι → ℕ) (B : ℕ) (hB : ∀ i, rank i ≤ B)
    (hN : ∀ i j, N i j ≠ 0 → rank j < rank i) :
    IsUnit (1 - N) := by
  have hpow : ∀ k : ℕ, ∀ i j, (N ^ k) i j ≠ 0 → rank j + k ≤ rank i := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      simp only [pow_zero, Matrix.one_apply] at hij
      split_ifs at hij with heq
      · subst heq; omega
      · exact (hij rfl).elim
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      by_contra hlt
      apply hij
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases h1 : (N ^ k) i m = 0
      · simp [h1]
      · by_cases h2 : N m j = 0
        · simp [h2]
        · have hm1 := ih i m h1
          have hm2 := hN m j h2
          omega
  have hnil : N ^ (B + 1) = 0 := by
    ext i j
    by_contra hne
    have hle := hpow (B + 1) i j hne
    have := hB i
    omega
  let S : Matrix ι ι R := ∑ m ∈ Finset.range (B + 1), N ^ m
  have hmul : (1 - N) * S = 1 := by
    dsimp only [S]
    rw [Finset.mul_sum]
    simp_rw [sub_mul, one_mul, ← pow_succ']
    rw [Finset.sum_range_sub' (fun m => N ^ m) (B + 1), pow_zero, hnil, sub_zero]
  have hmul' : S * (1 - N) = 1 := by
    dsimp only [S]
    rw [Finset.sum_mul]
    simp_rw [mul_sub, mul_one, ← pow_succ]
    rw [Finset.sum_range_sub' (fun m => N ^ m) (B + 1), pow_zero, hnil, sub_zero]
  exact ⟨⟨1 - N, S, hmul, hmul'⟩, rfl⟩

lemma derivation_aeval_eq {R A M : Type*} {N : ℕ} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (D : Derivation R A M) (f : Fin N → A) (p : MvPolynomial (Fin N) R) :
    D (MvPolynomial.aeval f p) =
      ∑ j : Fin N, (MvPolynomial.aeval f (MvPolynomial.pderiv j p)) • D (f j) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul, map_add, add_smul, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin N, (MvPolynomial.aeval f p *
        MvPolynomial.aeval f (if i = j then (1 : MvPolynomial (Fin N) R) else 0)) • D (f j)) =
        MvPolynomial.aeval f p • D (f i) := by
      have hcongr : ∀ j : Fin N,
          (MvPolynomial.aeval f p * MvPolynomial.aeval f (if i = j then (1 : MvPolynomial (Fin N) R) else 0)) • D (f j) =
            if i = j then MvPolynomial.aeval f p • D (f j) else 0 := by
        intro j; split_ifs with h <;> simp
      simp_rw [hcongr]
      simp
    have h2 : (∑ j : Fin N, (f i * MvPolynomial.aeval f (MvPolynomial.pderiv j p)) • D (f j)) =
        f i • ∑ j : Fin N, MvPolynomial.aeval f (MvPolynomial.pderiv j p) • D (f j) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
    rw [h1, h2, add_comm]

lemma algHom_aeval_eq {K A B : Type*} {N : ℕ} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (f : Fin N → A) (p : MvPolynomial (Fin N) K) :
    φ (MvPolynomial.aeval f p) = MvPolynomial.aeval (φ ∘ f) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma jacobian_isAlgebraic_of_essFiniteType {K E : Type*} {N : ℕ} [Field K] [Field E]
    [Algebra K E] [Algebra.EssFiniteType K E]
    (fE : Fin N → E) (P : Fin N → MvPolynomial (Fin N) K)
    (hgen : ∀ z : E, KaehlerDifferential.D K E z ∈
      Submodule.span E (Set.range (fun j => KaehlerDifferential.D K E (fE j))))
    (hPE : ∀ i, MvPolynomial.aeval fE (P i) = 0)
    (hJE_det : (Matrix.of fun i j => MvPolynomial.aeval fE (MvPolynomial.pderiv j (P i))).det ≠ 0) :
    ∀ i, IsAlgebraic K (fE i) := by
  let JE : Matrix (Fin N) (Fin N) E :=
    Matrix.of fun i j => MvPolynomial.aeval fE (MvPolynomial.pderiv j (P i))
  have hsub : Subsingleton Ω[E ⁄ K] := by
    let D := KaehlerDifferential.D K E
    have hDfE : ∀ j, D (fE j) = 0 := by
      have hJE_unit : IsUnit JE.det := isUnit_iff_ne_zero.mpr hJE_det
      have hinv : JE⁻¹ * JE = 1 := Matrix.nonsing_inv_mul JE hJE_unit
      have hrow : ∀ i, ∑ k : Fin N, JE i k • D (fE k) = 0 := by
        intro i
        have := derivation_aeval_eq D fE (P i)
        rw [hPE i, map_zero] at this
        exact this.symm
      have hjk_eq : ∀ j k : Fin N, (if j = k then (1 : E) else 0) = ∑ i : Fin N, JE⁻¹ j i * JE i k := by
        intro j k
        rw [← Matrix.one_apply (α := E), ← hinv, Matrix.mul_apply]
      intro j
      calc D (fE j)
          = ∑ k : Fin N, (if j = k then (1 : E) else 0) • D (fE k) := by simp
        _ = ∑ k : Fin N, (∑ i : Fin N, JE⁻¹ j i * JE i k) • D (fE k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hjk_eq j k]
        _ = ∑ i : Fin N, JE⁻¹ j i • ∑ k : Fin N, JE i k • D (fE k) := by
              simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
              exact Finset.sum_comm
        _ = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [hrow i, smul_zero]
    have hDzero : ∀ z : E, D z = 0 := by
      intro z
      have hz := hgen z
      have hspan_bot : Submodule.span E (Set.range (fun j => D (fE j))) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨j, rfl⟩
        exact hDfE j
      rw [hspan_bot] at hz
      exact hz
    have htop : (⊤ : Submodule E Ω[E ⁄ K]) ≤ ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      exact hDzero z
    exact (subsingleton_iff_forall_eq 0).mpr fun x => htop trivial
  have : Algebra.FormallyUnramified K E := (Algebra.formallyUnramified_iff K E).mpr hsub
  have : Algebra.IsSeparable K E := Algebra.FormallyUnramified.isSeparable K E
  have : Algebra.IsAlgebraic K E := Algebra.IsSeparable.isAlgebraic K E
  intro i
  exact Algebra.IsAlgebraic.isAlgebraic (fE i)

lemma jacobian_isAlgebraic {K L : Type*} {N : ℕ} [Field K] [Field L] [Algebra K L]
    (f : Fin N → L) (P : Fin N → MvPolynomial (Fin N) K)
    (hP : ∀ i, MvPolynomial.aeval f (P i) = 0)
    (hJ : (Matrix.of fun i j => MvPolynomial.aeval f (MvPolynomial.pderiv j (P i))).det ≠ 0) :
    ∀ i, IsAlgebraic K (f i) := by
  let A : Subalgebra K L := Algebra.adjoin K (Set.range f)
  let E := FractionRing A
  let fA : Fin N → A := fun i => ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let fE : Fin N → E := fun i => algebraMap A E (fA i)
  have hval_inj : Function.Injective (A.val : A → L) := Subtype.val_injective
  let φ : E →ₐ[K] L := IsFractionRing.liftAlgHom (g := A.val) hval_inj
  have hφ_f : ∀ i, φ (fE i) = f i := fun i => by
    dsimp [φ, fE, fA]
    erw [IsFractionRing.liftAlgHom_apply, IsLocalization.lift_eq]
    · rfl
    · exact hval_inj
  have hφ_inj : Function.Injective φ := RingHom.injective φ.toRingHom
  have hPE : ∀ i, MvPolynomial.aeval fE (P i) = 0 := by
    intro i
    apply hφ_inj
    rw [map_zero, algHom_aeval_eq]
    have hcomp : φ ∘ fE = f := funext hφ_f
    rw [hcomp, hP i]
  have hJE_det : (Matrix.of fun i j => MvPolynomial.aeval fE (MvPolynomial.pderiv j (P i))).det ≠ 0 := by
    intro h0
    apply hJ
    have hmap : φ.toRingHom (Matrix.of fun i j => MvPolynomial.aeval fE (MvPolynomial.pderiv j (P i))).det =
        (Matrix.of fun i j => MvPolynomial.aeval f (MvPolynomial.pderiv j (P i))).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp only [Matrix.of_apply, AlgHom.toRingHom_eq_coe]
      change φ (MvPolynomial.aeval fE (MvPolynomial.pderiv j (P i))) = _
      rw [algHom_aeval_eq]
      congr 2; exact funext hφ_f
    rw [show φ.toRingHom (Matrix.of fun i j => MvPolynomial.aeval fE (MvPolynomial.pderiv j (P i))).det =
      φ (Matrix.of fun i j => MvPolynomial.aeval fE (MvPolynomial.pderiv j (P i))).det from rfl, h0, map_zero] at hmap
    exact hmap.symm
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := K) fA) := by
    intro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨MvPolynomial.X i, by simp [fA]⟩
    | algebraMap r =>
      exact ⟨MvPolynomial.C r, by simp; rfl⟩
    | add x y _ _ hx' hy' =>
      obtain ⟨px, hpx⟩ := hx'
      obtain ⟨py, hpy⟩ := hy'
      exact ⟨px + py, by simp [hpx, hpy]⟩
    | mul x y _ _ hx' hy' =>
      obtain ⟨px, hpx⟩ := hx'
      obtain ⟨py, hpy⟩ := hy'
      exact ⟨px * py, by simp [hpx, hpy]⟩
  have hft : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (MvPolynomial.aeval (R := K) fA) hsurj
  have hessA : Algebra.EssFiniteType K A := Algebra.EssFiniteType.of_finiteType K A
  have hessAE : Algebra.EssFiniteType A E :=
    Algebra.EssFiniteType.of_isLocalization E (nonZeroDivisors A)
  have hessE : Algebra.EssFiniteType K E := Algebra.EssFiniteType.comp K A E
  have hgen : ∀ z : E, KaehlerDifferential.D K E z ∈
      Submodule.span E (Set.range (fun j => KaehlerDifferential.D K E (fE j))) := by
    let D := KaehlerDifferential.D K E
    let Sspan := Submodule.span E (Set.range (fun j => D (fE j)))
    have hDA : ∀ x : A, D (algebraMap A E x) ∈ Sspan := by
      intro x
      obtain ⟨p, rfl⟩ := hsurj x
      have hp_eq : algebraMap A E (MvPolynomial.aeval fA p) = MvPolynomial.aeval fE p := by
        change (IsScalarTower.toAlgHom K A E) (MvPolynomial.aeval fA p) = MvPolynomial.aeval fE p
        rw [algHom_aeval_eq]
        rfl
      rw [hp_eq, derivation_aeval_eq]
      refine Submodule.sum_mem Sspan fun j _ => ?_
      exact Submodule.smul_mem Sspan _ (Submodule.subset_span ⟨j, rfl⟩)
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hb0 : algebraMap A E b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hmul : algebraMap A E b * (algebraMap A E a / algebraMap A E b) = algebraMap A E a :=
      mul_div_cancel₀ _ hb0
    have hDmul := congrArg D hmul
    rw [Derivation.leibniz] at hDmul
    have h1 : algebraMap A E b • D (algebraMap A E a / algebraMap A E b) =
        D (algebraMap A E a) - (algebraMap A E a / algebraMap A E b) • D (algebraMap A E b) :=
      eq_sub_of_add_eq hDmul
    have hmem : algebraMap A E b • D (algebraMap A E a / algebraMap A E b) ∈ Sspan := by
      rw [h1]
      exact Submodule.sub_mem Sspan (hDA a) (Submodule.smul_mem Sspan _ (hDA b))
    have heq : D (algebraMap A E a / algebraMap A E b) =
        (algebraMap A E b)⁻¹ • (algebraMap A E b • D (algebraMap A E a / algebraMap A E b)) := by
      rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
    rw [heq]
    exact Submodule.smul_mem Sspan _ hmem
  have halgE := jacobian_isAlgebraic_of_essFiniteType fE P hgen hPE hJE_det
  intro i
  rw [← hφ_f i]
  exact (halgE i).algHom φ

lemma powerSeries_system_isAlgebraic {N : ℕ} (f : Fin N → PowerSeries ℚ)
    (P : Fin N → MvPolynomial (Fin N) (Polynomial ℚ))
    (hP : ∀ i, MvPolynomial.aeval f (P i) = 0)
    (hJ : PowerSeries.constantCoeff
      (Matrix.of fun i j => MvPolynomial.aeval f (MvPolynomial.pderiv j (P i))).det ≠ 0) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (f i) := by
  let K := FractionRing (Polynomial ℚ)
  let L := FractionRing (PowerSeries ℚ)
  let ι_PS : Polynomial ℚ →+* PowerSeries ℚ := algebraMap (Polynomial ℚ) (PowerSeries ℚ)
  have hι_PS_eq : ∀ p : Polynomial ℚ, ι_PS p = (p : PowerSeries ℚ) := by
    intro p
    change algebraMap (Polynomial ℚ) (PowerSeries ℚ) p = _
    rw [PowerSeries.algebraMap_apply']
    simp [Algebra.algebraMap_self]
  have hι_PS_inj : Function.Injective ι_PS := by
    intro a b hab
    rw [hι_PS_eq, hι_PS_eq] at hab
    exact Polynomial.coe_injective ℚ hab
  let ι_L : PowerSeries ℚ →+* L := algebraMap (PowerSeries ℚ) L
  have hι_L_inj : Function.Injective ι_L := IsFractionRing.injective (PowerSeries ℚ) L
  let ψ : K →+* L := IsFractionRing.lift (g := ι_L.comp ι_PS) (hι_L_inj.comp hι_PS_inj)
  let _ : Algebra K L := ψ.toAlgebra
  let fL : Fin N → L := fun i => ι_L (f i)
  let PK : Fin N → MvPolynomial (Fin N) K :=
    fun i => MvPolynomial.map (algebraMap (Polynomial ℚ) K) (P i)
  have hψ_poly : ∀ r : Polynomial ℚ, algebraMap K L (algebraMap (Polynomial ℚ) K r) = ι_L (ι_PS r) := by
    intro r
    change ψ (algebraMap (Polynomial ℚ) K r) = _
    exact IsLocalization.lift_eq _ r
  have haeval_map : ∀ p : MvPolynomial (Fin N) (Polynomial ℚ),
      MvPolynomial.aeval fL (MvPolynomial.map (algebraMap (Polynomial ℚ) K) p) =
        ι_L (MvPolynomial.aeval f p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
      exact hψ_poly r
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp [map_mul, hp, fL]
  have hPK : ∀ i, MvPolynomial.aeval fL (PK i) = 0 := by
    intro i
    rw [haeval_map (P i), hP i, map_zero]
  have hJK : (Matrix.of fun i j => MvPolynomial.aeval fL (MvPolynomial.pderiv j (PK i))).det ≠ 0 := by
    let JPS : Matrix (Fin N) (Fin N) (PowerSeries ℚ) :=
      Matrix.of fun i j => MvPolynomial.aeval f (MvPolynomial.pderiv j (P i))
    have hJPS_ne : JPS.det ≠ 0 := fun h => by rw [h, map_zero] at hJ; exact hJ rfl
    have hmap : (Matrix.of fun i j => MvPolynomial.aeval fL (MvPolynomial.pderiv j (PK i))).det =
        ι_L JPS.det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp only [PK, MvPolynomial.pderiv_map, Matrix.of_apply, haeval_map, JPS,
        RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [hmap]
    intro h0
    apply hJPS_ne
    exact hι_L_inj (h0.trans (map_zero ι_L).symm)
  have halgK := jacobian_isAlgebraic fL PK hPK hJK
  intro i
  obtain ⟨q, hq_ne, hq0⟩ := halgK i
  classical
  have hq_supp : q.support.Nonempty := Polynomial.support_nonempty.mpr hq_ne
  choose num den hden_nz hcoeff using fun m : ℕ =>
    IsFractionRing.div_surjective (A := Polynomial ℚ) (q.coeff m)
  let D : Polynomial ℚ := ∏ m ∈ q.support, den m
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ =>
    mem_nonZeroDivisors_iff_ne_zero.mp (hden_nz m)
  let q₀ : Polynomial (Polynomial ℚ) :=
    ∑ m ∈ q.support, Polynomial.monomial m (num m * ∏ k ∈ q.support.erase m, den k)
  have hq₀_coeff : ∀ m : ℕ,
      algebraMap (Polynomial ℚ) K (q₀.coeff m) = algebraMap (Polynomial ℚ) K D * q.coeff m := by
    intro m
    dsimp only [q₀]
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m ∈ q.support
    · rw [Finset.sum_eq_single m]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, map_mul, map_prod]
        have hden_m : algebraMap (Polynomial ℚ) K (den m) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden_nz m)
        dsimp only [D]
        rw [map_prod, ← hcoeff m,
          ← Finset.mul_prod_erase q.support (fun k => algebraMap (Polynomial ℚ) K (den k)) hm]
        calc (algebraMap (Polynomial ℚ) K) (num m) *
              ∏ x ∈ q.support.erase m, (algebraMap (Polynomial ℚ) K) (den x)
            = ((algebraMap (Polynomial ℚ) K) (den m) * ((algebraMap (Polynomial ℚ) K) (den m))⁻¹) *
                ((algebraMap (Polynomial ℚ) K) (num m) *
                  ∏ x ∈ q.support.erase m, (algebraMap (Polynomial ℚ) K) (den x)) := by
                rw [mul_inv_cancel₀ hden_m, one_mul]
          _ = ((algebraMap (Polynomial ℚ) K) (den m) *
                ∏ x ∈ q.support.erase m, (algebraMap (Polynomial ℚ) K) (den x)) *
                ((algebraMap (Polynomial ℚ) K) (num m) / (algebraMap (Polynomial ℚ) K) (den m)) := by
                rw [div_eq_mul_inv]; ring
      · intro k _ hkm
        simp [Polynomial.coeff_monomial, hkm]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · have hq0m : q.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
        rw [hq0m, mul_zero, map_zero]
      · intro k hk
        have hne : k ≠ m := fun h => hm (h ▸ hk)
        simp [Polynomial.coeff_monomial, hne]
  have hq₀_ne : q₀ ≠ 0 := by
    obtain ⟨m, hm⟩ := hq_supp
    have hcm : q.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
    have hDm : algebraMap (Polynomial ℚ) K D ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hD_ne)
    intro h0
    have h1 := hq₀_coeff m
    rw [h0, Polynomial.coeff_zero, map_zero] at h1
    exact (mul_ne_zero hDm hcm) h1.symm
  have hq₀_map : Polynomial.map (algebraMap (Polynomial ℚ) K) q₀ =
      Polynomial.C (algebraMap (Polynomial ℚ) K D) * q := by
    ext m
    simp [Polynomial.coeff_map, hq₀_coeff m]
  refine ⟨q₀, hq₀_ne, ?_⟩
  apply hι_L_inj
  rw [map_zero]
  have hcomp : ι_L (Polynomial.aeval (f i) q₀) =
      Polynomial.aeval (fL i) (Polynomial.map (algebraMap (Polynomial ℚ) K) q₀) := by
    induction q₀ using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial m c =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow, fL]
      rw [hψ_poly c]
  rw [hcomp, hq₀_map, map_mul, Polynomial.aeval_C, hq0, mul_zero]

end Jacobian

section Automaton

open OMA.S_arxiv_2605_12793

section Cosets

variable {G : Type} [Group G] (H : Subgroup G)

noncomputable def q₀ : G ⧸ H := QuotientGroup.mk (1 : G)

noncomputable def qOf (g : G) : G ⧸ H := QuotientGroup.mk g⁻¹

noncomputable def rep (c : G ⧸ H) : G := by
  classical
  exact if c = q₀ H then 1 else (Quotient.out c)⁻¹

lemma qOf_one : qOf H 1 = q₀ H := by
  simp [qOf, q₀]

lemma rep_q₀ : rep H (q₀ H) = 1 := by
  classical
  simp [rep]

lemma mul_rep_inv_mem (g : G) : g * (rep H (qOf H g))⁻¹ ∈ H := by
  classical
  dsimp only [rep]
  split_ifs with hq
  · rw [inv_one, mul_one]
    have h1 : (QuotientGroup.mk g⁻¹ : G ⧸ H) = QuotientGroup.mk (1 : G) := hq
    rw [QuotientGroup.eq] at h1
    simp only [inv_inv, mul_one] at h1
    exact h1
  · rw [inv_inv]
    have h1 : (QuotientGroup.mk (Quotient.out (qOf H g)) : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
      simp [qOf]
    rw [QuotientGroup.eq] at h1
    simpa [_root_.mul_inv_rev] using H.inv_mem h1

lemma qOf_mul_rep (h : H) (c : G ⧸ H) : qOf H (h.1 * rep H c) = c := by
  classical
  dsimp only [rep, qOf]
  split_ifs with hc
  · subst hc
    rw [mul_one, q₀]
    symm
    rw [QuotientGroup.eq, inv_one, one_mul]
    exact H.inv_mem h.2
  · rw [_root_.mul_inv_rev, inv_inv]
    have heq : (QuotientGroup.mk (Quotient.out c * h.1⁻¹) : G ⧸ H) =
        QuotientGroup.mk (Quotient.out c) := by
      rw [QuotientGroup.eq]
      simp
    rw [heq]
    exact Quotient.out_eq c

lemma mul_rep_eq_one_iff (h : H) (c : G ⧸ H) :
    h.1 * rep H c = 1 ↔ h = 1 ∧ c = q₀ H := by
  constructor
  · intro heq
    have hc : c = q₀ H := by
      rw [← qOf_mul_rep H h c, heq, qOf_one]
    subst hc
    rw [rep_q₀, mul_one] at heq
    exact ⟨Subtype.ext heq, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [OneMemClass.coe_one, rep_q₀, mul_one]

end Cosets

namespace VF

section Graph

variable {G : Type} [Group G] {a : ℕ} (p : FreeGroup (Fin a) →* G)
  (H : Subgroup G) {S : Type} [DecidableEq S] (e : H ≃* FreeGroup S)

noncomputable def stepQ (c : G ⧸ H) (l : Fin a × Bool) : G ⧸ H :=
  qOf H (rep H c * letterValue p l)

noncomputable def stepH (c : G ⧸ H) (l : Fin a × Bool) : H :=
  ⟨(rep H c * letterValue p l) * (rep H (stepQ p H c l))⁻¹, mul_rep_inv_mem H _⟩

lemma rep_mul_letter (c : G ⧸ H) (l : Fin a × Bool) :
    rep H c * letterValue p l = (stepH p H c l).1 * rep H (stepQ p H c l) := by
  simp [stepH, mul_assoc]

noncomputable def stepWord (c : G ⧸ H) (l : Fin a × Bool) : List (S × Bool) :=
  (e (stepH p H c l)).toWord

lemma mk_stepWord (c : G ⧸ H) (l : Fin a × Bool) :
    FreeGroup.mk (stepWord p H e c l) = e (stepH p H c l) :=
  FreeGroup.mk_toWord

lemma reduce_stepWord (c : G ⧸ H) (l : Fin a × Bool) :
    FreeGroup.reduce (stepWord p H e c l) = stepWord p H e c l :=
  FreeGroup.reduce_toWord _

abbrev V :=
  (G ⧸ H) ⊕ Σ pl : (G ⧸ H) × (Fin a × Bool), Fin ((stepWord p H e pl.1 pl.2).length - 1)

abbrev Edge :=
  ((G ⧸ H) × (Fin a × Bool)) ⊕
    Σ pl : (G ⧸ H) × (Fin a × Bool), Fin ((stepWord p H e pl.1 pl.2).length - 1)

noncomputable def src : Edge p H e → V p H e
  | .inl (c, _) => .inl c
  | .inr ⟨pl, j⟩ => .inr ⟨pl, j⟩

noncomputable def tgt : Edge p H e → V p H e
  | .inl (c, l) =>
    if h : 1 < (stepWord p H e c l).length then
      .inr ⟨(c, l), ⟨0, by dsimp; omega⟩⟩
    else
      .inl (stepQ p H c l)
  | .inr ⟨(c, l), j⟩ =>
    if h : j.val + 2 < (stepWord p H e c l).length then
      .inr ⟨(c, l), ⟨j.val + 1, by dsimp; omega⟩⟩
    else
      .inl (stepQ p H c l)

def xWeight : Edge p H e → Bool
  | .inl _ => true
  | .inr _ => false

noncomputable def label : Edge p H e → Option (S × Bool)
  | .inl (c, l) => (stepWord p H e c l).head?
  | .inr ⟨(c, l), j⟩ => some ((stepWord p H e c l)[j.val + 1]'(by
      have hj := j.isLt; dsimp at hj; omega))

noncomputable def rank : V p H e → ℕ
  | .inl _ => 0
  | .inr ⟨(c, l), j⟩ => (stepWord p H e c l).length - 1 - j.val

noncomputable def maxRank [H.FiniteIndex] : ℕ :=
  letI := Fintype.ofFinite (G ⧸ H)
  Finset.univ.sup (fun v : V p H e => rank p H e v)

lemma rank_le_maxRank [H.FiniteIndex] (v : V p H e) : rank p H e v ≤ maxRank p H e := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  exact Finset.le_sup (f := fun v : V p H e => rank p H e v) (Finset.mem_univ v)

lemma rank_tgt_lt_of_not_xWeight {ed : Edge p H e} (hx : xWeight p H e ed = false) :
    rank p H e (tgt p H e ed) < rank p H e (src p H e ed) := by
  rcases ed with ⟨c, l⟩ | ⟨⟨c, l⟩, j⟩
  · simp [xWeight] at hx
  · have hj := j.isLt; dsimp at hj
    dsimp only [tgt, src, rank]
    split_ifs <;> dsimp only [rank] <;> omega

lemma label_ne_none_of_not_xWeight {ed : Edge p H e} (hx : xWeight p H e ed = false) :
    label p H e ed ≠ none := by
  rcases ed with ⟨c, l⟩ | ⟨⟨c, l⟩, j⟩
  · simp [xWeight] at hx
  · simp [label]

noncomputable def IsPath : V p H e → V p H e → List (Edge p H e) → Prop
  | u, v, [] => u = v
  | u, v, ed :: es => src p H e ed = u ∧ IsPath (tgt p H e ed) v es

lemma isPath_append {u v w : V p H e} {es₁ es₂ : List (Edge p H e)} :
    IsPath p H e u v es₁ → IsPath p H e v w es₂ → IsPath p H e u w (es₁ ++ es₂) := by
  intro h₁ h₂
  induction es₁ generalizing u with
  | nil => simp only [IsPath] at h₁; subst h₁; exact h₂
  | cons ed es₁ ih =>
    simp only [IsPath, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2⟩

lemma isPath_append_iff {u w : V p H e} {es₁ es₂ : List (Edge p H e)} :
    IsPath p H e u w (es₁ ++ es₂) ↔ ∃ v, IsPath p H e u v es₁ ∧ IsPath p H e v w es₂ := by
  induction es₁ generalizing u with
  | nil =>
    simp only [List.nil_append, IsPath]
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨v, hv, h⟩ => hv ▸ h⟩
  | cons ed es₁ ih =>
    simp only [List.cons_append, IsPath]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v, hv1, hv2⟩ := ih.mp h2
      exact ⟨v, ⟨h1, hv1⟩, hv2⟩
    · rintro ⟨v, ⟨h1, hv1⟩, hv2⟩
      exact ⟨h1, ih.mpr ⟨v, hv1, hv2⟩⟩

noncomputable def pathProd (es : List (Edge p H e)) : FreeGroup S :=
  FreeGroup.mk (es.filterMap (label p H e))

lemma pathProd_nil : pathProd p H e [] = 1 := rfl

lemma pathProd_cons (ed : Edge p H e) (es : List (Edge p H e)) :
    pathProd p H e (ed :: es) = pathProd p H e [ed] * pathProd p H e es := by
  simp only [pathProd, List.filterMap_cons]
  cases label p H e ed <;> simp [FreeGroup.mul_mk]

lemma pathProd_append (es₁ es₂ : List (Edge p H e)) :
    pathProd p H e (es₁ ++ es₂) = pathProd p H e es₁ * pathProd p H e es₂ := by
  simp only [pathProd, List.filterMap_append, FreeGroup.mul_mk]

def xDeg (es : List (Edge p H e)) : ℕ :=
  (es.filter (fun ed => xWeight p H e ed)).length

lemma xDeg_nil : xDeg p H e [] = 0 := rfl

lemma xDeg_cons (ed : Edge p H e) (es : List (Edge p H e)) :
    xDeg p H e (ed :: es) = (if xWeight p H e ed then 1 else 0) + xDeg p H e es := by
  simp only [xDeg, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

lemma xDeg_append (es₁ es₂ : List (Edge p H e)) :
    xDeg p H e (es₁ ++ es₂) = xDeg p H e es₁ + xDeg p H e es₂ := by
  simp [xDeg, List.filter_append]

lemma length_add_rank_le_of_isPath [H.FiniteIndex] {u v : V p H e} {es : List (Edge p H e)}
    (hp : IsPath p H e u v es) :
    es.length + rank p H e v ≤ xDeg p H e es * (maxRank p H e + 1) + rank p H e u := by
  induction es generalizing u with
  | nil => simp [IsPath] at hp; subst hp; simp
  | cons ed es ih =>
    simp only [IsPath] at hp
    have ih' := ih hp.2
    rw [xDeg_cons]
    by_cases hxw : xWeight p H e ed = true
    · rw [if_pos hxw]
      have hm := rank_le_maxRank p H e (tgt p H e ed)
      simp only [List.length_cons]
      nlinarith
    · have hxw_f : xWeight p H e ed = false := Bool.eq_false_iff.mpr hxw
      have hlt := rank_tgt_lt_of_not_xWeight p H e hxw_f
      rw [hp.1] at hlt
      simp only [if_neg hxw, zero_add, List.length_cons]
      omega

lemma length_le_of_isPath [H.FiniteIndex] {u v : V p H e} {es : List (Edge p H e)}
    (hp : IsPath p H e u v es) :
    es.length ≤ (xDeg p H e es + 1) * (maxRank p H e + 1) := by
  have h1 := length_add_rank_le_of_isPath p H e hp
  have h2 := rank_le_maxRank p H e u
  nlinarith

noncomputable def tailFrom (c : G ⧸ H) (l : Fin a × Bool) (k : ℕ) : List (Edge p H e) :=
  if hk : k < (stepWord p H e c l).length - 1 then
    .inr ⟨(c, l), ⟨k, hk⟩⟩ :: tailFrom c l (k + 1)
  else
    []
termination_by (stepWord p H e c l).length - 1 - k

lemma isPath_tailFrom (c : G ⧸ H) (l : Fin a × Bool) (k : ℕ)
    (hk : k < (stepWord p H e c l).length - 1) :
    IsPath p H e (.inr ⟨(c, l), ⟨k, hk⟩⟩) (.inl (stepQ p H c l)) (tailFrom p H e c l k) := by
  rw [tailFrom, dif_pos hk]
  dsimp only [IsPath, src, tgt]
  refine ⟨rfl, ?_⟩
  split_ifs with h2
  · exact isPath_tailFrom c l (k + 1) (by omega)
  · have hge : ¬ (k + 1 < (stepWord p H e c l).length - 1) := by omega
    rw [tailFrom, dif_neg hge]
    simp [IsPath]
termination_by (stepWord p H e c l).length - 1 - k

lemma filterMap_tailFrom (c : G ⧸ H) (l : Fin a × Bool) (k : ℕ) :
    (tailFrom p H e c l k).filterMap (label p H e) = (stepWord p H e c l).drop (k + 1) := by
  rw [tailFrom]
  split_ifs with hk
  · rw [List.filterMap_cons]
    dsimp only [label]
    rw [filterMap_tailFrom c l (k + 1)]
    have hk1 : k + 1 < (stepWord p H e c l).length := by omega
    rw [List.drop_eq_getElem_cons hk1]
  · simp only [List.filterMap_nil]
    symm
    rw [List.drop_eq_nil_iff]
    omega
termination_by (stepWord p H e c l).length - 1 - k

lemma xDeg_tailFrom (c : G ⧸ H) (l : Fin a × Bool) (k : ℕ) :
    xDeg p H e (tailFrom p H e c l k) = 0 := by
  rw [tailFrom]
  split_ifs with hk
  · rw [xDeg_cons]
    simp [xWeight, xDeg_tailFrom c l (k + 1)]
  · rfl
termination_by (stepWord p H e c l).length - 1 - k

noncomputable def block (c : G ⧸ H) (l : Fin a × Bool) : List (Edge p H e) :=
  .inl (c, l) :: tailFrom p H e c l 0

lemma isPath_block (c : G ⧸ H) (l : Fin a × Bool) :
    IsPath p H e (.inl c) (.inl (stepQ p H c l)) (block p H e c l) := by
  dsimp only [block, IsPath, src, tgt]
  refine ⟨rfl, ?_⟩
  split_ifs with h1
  · exact isPath_tailFrom p H e c l 0 (by omega)
  · have hge : ¬ (0 < (stepWord p H e c l).length - 1) := by omega
    rw [tailFrom, dif_neg hge]
    simp [IsPath]

lemma filterMap_block (c : G ⧸ H) (l : Fin a × Bool) :
    (block p H e c l).filterMap (label p H e) = stepWord p H e c l := by
  dsimp only [block]
  rw [List.filterMap_cons]
  dsimp only [label]
  cases hw : stepWord p H e c l with
  | nil =>
    simp only [List.head?_nil, filterMap_tailFrom, hw, List.drop_nil]
  | cons hd tl =>
    simp only [List.head?_cons, filterMap_tailFrom, hw, List.drop_succ_cons, List.drop_zero]

lemma pathProd_block (c : G ⧸ H) (l : Fin a × Bool) :
    pathProd p H e (block p H e c l) = e (stepH p H c l) := by
  rw [pathProd, filterMap_block, mk_stepWord]

lemma xDeg_block (c : G ⧸ H) (l : Fin a × Bool) :
    xDeg p H e (block p H e c l) = 1 := by
  dsimp only [block]
  rw [xDeg_cons]
  simp [xWeight, xDeg_tailFrom]

noncomputable def encodeList (c : G ⧸ H) : List (Fin a × Bool) → List (Edge p H e)
  | [] => []
  | l :: ls => block p H e c l ++ encodeList (stepQ p H c l) ls

def decodeList : List (Edge p H e) → List (Fin a × Bool)
  | [] => []
  | .inl (_, l) :: es => l :: decodeList es
  | .inr _ :: es => decodeList es

lemma decodeList_append (es₁ es₂ : List (Edge p H e)) :
    decodeList p H e (es₁ ++ es₂) = decodeList p H e es₁ ++ decodeList p H e es₂ := by
  induction es₁ with
  | nil => rfl
  | cons ed es₁ ih =>
    cases ed <;> simp [decodeList, ih]

lemma decodeList_tailFrom (c : G ⧸ H) (l : Fin a × Bool) (k : ℕ) :
    decodeList p H e (tailFrom p H e c l k) = [] := by
  rw [tailFrom]
  split_ifs with hk
  · simp [decodeList, decodeList_tailFrom c l (k + 1)]
  · rfl
termination_by (stepWord p H e c l).length - 1 - k

lemma decodeList_block (c : G ⧸ H) (l : Fin a × Bool) :
    decodeList p H e (block p H e c l) = [l] := by
  simp [block, decodeList, decodeList_tailFrom]

lemma decodeList_encodeList (c : G ⧸ H) (ls : List (Fin a × Bool)) :
    decodeList p H e (encodeList p H e c ls) = ls := by
  induction ls generalizing c with
  | nil => rfl
  | cons l ls ih =>
    simp [encodeList, decodeList_append, decodeList_block, ih]

lemma tailFrom_prefix_of_isPath {c c' : G ⧸ H} {l : Fin a × Bool} {k : ℕ}
    (hk : k < (stepWord p H e c l).length - 1) {es : List (Edge p H e)}
    (hp : IsPath p H e (.inr ⟨(c, l), ⟨k, hk⟩⟩) (.inl c') es) :
    ∃ es_rest, es = tailFrom p H e c l k ++ es_rest ∧
      IsPath p H e (.inl (stepQ p H c l)) (.inl c') es_rest := by
  cases es with
  | nil => simp [IsPath] at hp
  | cons ed es' =>
    simp only [IsPath] at hp
    rcases ed with ⟨c₁, l₁⟩ | ⟨⟨c₁, l₁⟩, j₁⟩
    · simp [src] at hp
    · simp only [src, Sum.inr.injEq, Sigma.mk.injEq, Prod.mk.injEq] at hp
      obtain ⟨⟨⟨rfl, rfl⟩, hj_eq⟩, htail⟩ := hp
      have hj_val : j₁ = ⟨k, hk⟩ := eq_of_heq hj_eq
      subst hj_val
      dsimp only [tgt] at htail
      split_ifs at htail with h2
      · obtain ⟨es_rest, hes', hrest⟩ := tailFrom_prefix_of_isPath (by omega) htail
        refine ⟨es_rest, ?_, hrest⟩
        rw [tailFrom, dif_pos hk, List.cons_append, hes']
      · refine ⟨es', ?_, htail⟩
        have hge : ¬ (k + 1 < (stepWord p H e c₁ l₁).length - 1) := by omega
        rw [tailFrom, dif_pos hk, tailFrom, dif_neg hge]
        rfl
termination_by (stepWord p H e c l).length - 1 - k

lemma encodeList_decodeList_of_isPath {c c' : G ⧸ H} {es : List (Edge p H e)}
    (hp : IsPath p H e (.inl c) (.inl c') es) :
    es = encodeList p H e c (decodeList p H e es) := by
  match es with
  | [] => rfl
  | ed :: es' =>
    simp only [IsPath] at hp
    rcases ed with ⟨c₁, l₁⟩ | ⟨⟨c₁, l₁⟩, j₁⟩
    · simp only [src, Sum.inl.injEq] at hp
      obtain ⟨rfl, htail⟩ := hp
      dsimp only [tgt] at htail
      split_ifs at htail with h1
      · obtain ⟨es_rest, hes', hrest⟩ := tailFrom_prefix_of_isPath p H e (by omega) htail
        have hlen : es_rest.length < (Sum.inl (c₁, l₁) :: es').length := by
          rw [hes']; simp [List.length_append]
        have ih := encodeList_decodeList_of_isPath hrest
        have heq_es : (Sum.inl (c₁, l₁) : Edge p H e) :: es' = block p H e c₁ l₁ ++ es_rest := by
          rw [block, List.cons_append, hes']
        rw [heq_es, decodeList_append, decodeList_block, List.singleton_append, encodeList]
        congr 1
      · have hge : ¬ (0 < (stepWord p H e c₁ l₁).length - 1) := by omega
        have heq_block : [(Sum.inl (c₁, l₁) : Edge p H e)] = block p H e c₁ l₁ := by
          rw [block, tailFrom, dif_neg hge]
        have hlen : es'.length < (Sum.inl (c₁, l₁) :: es').length := by simp
        have ih := encodeList_decodeList_of_isPath htail
        rw [decodeList, encodeList, ← heq_block]
        congr 1
    · simp [src] at hp
termination_by es.length

noncomputable def evalListH (c : G ⧸ H) : List (Fin a × Bool) → H
  | [] => 1
  | l :: ls => stepH p H c l * evalListH (stepQ p H c l) ls

noncomputable def evalListQ (c : G ⧸ H) : List (Fin a × Bool) → G ⧸ H
  | [] => c
  | l :: ls => evalListQ (stepQ p H c l) ls

lemma isPath_encodeList (c : G ⧸ H) (ls : List (Fin a × Bool)) :
    IsPath p H e (.inl c) (.inl (evalListQ p H c ls)) (encodeList p H e c ls) := by
  induction ls generalizing c with
  | nil => simp [encodeList, evalListQ, IsPath]
  | cons l ls ih =>
    simp only [encodeList, evalListQ]
    exact isPath_append p H e (isPath_block p H e c l) (ih (stepQ p H c l))

lemma xDeg_encodeList (c : G ⧸ H) (ls : List (Fin a × Bool)) :
    xDeg p H e (encodeList p H e c ls) = ls.length := by
  induction ls generalizing c with
  | nil => simp [encodeList, xDeg]
  | cons l ls ih =>
    simp [encodeList, xDeg_append, xDeg_block, ih, Nat.add_comm]

lemma pathProd_encodeList (c : G ⧸ H) (ls : List (Fin a × Bool)) :
    pathProd p H e (encodeList p H e c ls) = e (evalListH p H c ls) := by
  induction ls generalizing c with
  | nil => simp [encodeList, evalListH, pathProd_nil]
  | cons l ls ih =>
    simp [encodeList, evalListH, pathProd_append, pathProd_block, ih]

lemma rep_mul_list_prod (c : G ⧸ H) (ls : List (Fin a × Bool)) :
    rep H c * (ls.map (letterValue p)).prod =
      (evalListH p H c ls).1 * rep H (evalListQ p H c ls) := by
  induction ls generalizing c with
  | nil => simp [evalListH, evalListQ]
  | cons l ls ih =>
    simp only [List.map_cons, List.prod_cons, evalListH, evalListQ, Subgroup.coe_mul]
    rw [← mul_assoc, rep_mul_letter p H c l, mul_assoc, ih (stepQ p H c l), mul_assoc]

lemma isPath_encodeList_iff {c c' : G ⧸ H} (ls : List (Fin a × Bool)) :
    IsPath p H e (.inl c) (.inl c') (encodeList p H e c ls) ↔ evalListQ p H c ls = c' := by
  have hp := isPath_encodeList p H e c ls
  constructor
  · intro hp'
    clear hp
    induction ls generalizing c with
    | nil => simpa [encodeList, evalListQ, IsPath] using hp'
    | cons l ls ih =>
      simp only [encodeList] at hp'
      rw [isPath_append_iff] at hp'
      obtain ⟨v, hv1, hv2⟩ := hp'
      have huniq : ∀ {u₁ u₂ : V p H e} {es : List (Edge p H e)},
          IsPath p H e u₁ u₂ es → ∀ {u₃}, IsPath p H e u₁ u₃ es → u₂ = u₃ := by
        intro u₁ u₂ es h1
        induction es generalizing u₁ with
        | nil => intro u₃ h2; simp [IsPath] at h1 h2; exact h1.symm.trans h2
        | cons ed es' ih' =>
          intro u₃ h2; simp [IsPath] at h1 h2; exact ih' h1.2 h2.2
      have hv_eq := huniq hv1 (isPath_block p H e c l)
      subst hv_eq
      exact ih (c := stepQ p H c l) hv2
  · rintro rfl; exact hp

abbrev ForbFree (es : List (Edge p H e)) (forb : Option (S × Bool)) : Prop :=
  ∀ k (hk : k < es.length), pathProd p H e (es.take k) = 1 →
    ∀ α, forb = some α → label p H e (es[k]'hk) ≠ some α

abbrev Walk (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ) : Type :=
  { es : List (Edge p H e) //
    IsPath p H e u v es ∧ pathProd p H e es = 1 ∧ xDeg p H e es = n ∧ ForbFree p H e es forb }

noncomputable instance instFintypeWalk [H.FiniteIndex]
    (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ) :
    Fintype (Walk p H e u v forb n) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let B := (n + 1) * (maxRank p H e + 1)
  let enc : Walk p H e u v forb n → (Fin B → Option (Edge p H e)) :=
    fun w i => w.1[i.val]?
  refine Fintype.ofInjective enc ?_
  intro w₁ w₂ heq
  apply Subtype.ext
  have h1 : w₁.1.length ≤ B := by
    have := length_le_of_isPath p H e w₁.2.1
    rwa [w₁.2.2.2.1] at this
  have h2 : w₂.1.length ≤ B := by
    have := length_le_of_isPath p H e w₂.2.1
    rwa [w₂.2.2.2.1] at this
  apply List.ext_getElem?
  intro k
  by_cases hk : k < B
  · exact congrFun heq ⟨k, hk⟩
  · have hk1 : w₁.1.length ≤ k := by omega
    have hk2 : w₂.1.length ≤ k := by omega
    rw [List.getElem?_eq_none hk1, List.getElem?_eq_none hk2]

noncomputable def wordWalkEquiv (n : ℕ) :
    { w : Fin n → Fin a × Bool // (List.ofFn fun i => letterValue p (w i)).prod = 1 } ≃
      Walk p H e (.inl (q₀ H)) (.inl (q₀ H)) none n where
  toFun w := by
    refine ⟨encodeList p H e (q₀ H) (List.ofFn w.1), ?_, ?_, ?_, ?_⟩
    · rw [isPath_encodeList_iff]
      have hmul := rep_mul_list_prod p H (q₀ H) (List.ofFn w.1)
      rw [rep_q₀, one_mul, List.map_ofFn] at hmul
      have hprod : (List.ofFn (letterValue p ∘ w.1)).prod = 1 := w.2
      rw [hprod] at hmul
      exact ((mul_rep_eq_one_iff H _ _).mp hmul.symm).2
    · rw [pathProd_encodeList]
      have hmul := rep_mul_list_prod p H (q₀ H) (List.ofFn w.1)
      rw [rep_q₀, one_mul, List.map_ofFn] at hmul
      have hprod : (List.ofFn (letterValue p ∘ w.1)).prod = 1 := w.2
      rw [hprod] at hmul
      have hh1 := ((mul_rep_eq_one_iff H _ _).mp hmul.symm).1
      rw [hh1, map_one]
    · rw [xDeg_encodeList, List.length_ofFn]
    · intro _ _ _ α hα; cases hα
  invFun wk := by
    have hlen : (decodeList p H e wk.1).length = n := by
      have hes := encodeList_decodeList_of_isPath p H e wk.2.1
      have hx := wk.2.2.2.1
      conv_lhs at hx => rw [hes, xDeg_encodeList]
      exact hx
    refine ⟨fun i => (decodeList p H e wk.1)[i.val]'(by omega), ?_⟩
    have hes := encodeList_decodeList_of_isPath p H e wk.2.1
    have hmul := rep_mul_list_prod p H (q₀ H) (decodeList p H e wk.1)
    rw [rep_q₀, one_mul] at hmul
    have hq : evalListQ p H (q₀ H) (decodeList p H e wk.1) = q₀ H :=
      (isPath_encodeList_iff p H e _).mp (hes ▸ wk.2.1)
    have hh : evalListH p H (q₀ H) (decodeList p H e wk.1) = 1 := by
      apply e.injective
      rw [← pathProd_encodeList, ← hes, wk.2.2.1, map_one]
    rw [hq, hh, OneMemClass.coe_one, rep_q₀, mul_one] at hmul
    have hof : List.ofFn (fun i : Fin n => letterValue p ((decodeList p H e wk.1)[i.val]'(by omega))) =
        (decodeList p H e wk.1).map (letterValue p) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj1 hj2; simp
    rw [hof]
    exact hmul
  left_inv w := by
    apply Subtype.ext
    funext i
    simp [decodeList_encodeList]
  right_inv wk := by
    apply Subtype.ext
    dsimp only
    have hof : List.ofFn (fun i : Fin n => (decodeList p H e wk.1)[i.val]'(by
        have hes := encodeList_decodeList_of_isPath p H e wk.2.1
        have hx := wk.2.2.2.1
        conv_lhs at hx => rw [hes, xDeg_encodeList]
        omega)) = decodeList p H e wk.1 := by
      apply List.ext_getElem
      · have hes := encodeList_decodeList_of_isPath p H e wk.2.1
        have hx := wk.2.2.2.1
        conv_lhs at hx => rw [hes, xDeg_encodeList]
        simp [hx]
      · intro j hj1 hj2; simp
    rw [hof]
    exact (encodeList_decodeList_of_isPath p H e wk.2.1).symm

/-! ### Part 3: Reduced word slices, head? invariant, and Dyck walk decomposition -/

def invL {S : Type} (α : S × Bool) : S × Bool := (α.1, !α.2)

lemma invL_invL {S : Type} (α : S × Bool) : invL (invL α) = α := by
  cases α; simp [invL]

lemma mk_invL_mul {S : Type} [DecidableEq S] (α : S × Bool) :
    FreeGroup.mk [invL α] * FreeGroup.mk [α] = 1 := by
  rw [FreeGroup.mul_mk]
  change FreeGroup.mk [invL α, α] = FreeGroup.mk []
  rw [← FreeGroup.toWord_inj]
  simp [invL]

lemma mk_mul_invL {S : Type} [DecidableEq S] (α : S × Bool) :
    FreeGroup.mk [α] * FreeGroup.mk [invL α] = 1 := by
  simpa [invL_invL] using mk_invL_mul (invL α)

lemma reduce_eq_self_of_length {S : Type} [DecidableEq S] {L : List (S × Bool)}
    (h : (FreeGroup.reduce L).length = L.length) : FreeGroup.reduce L = L :=
  ((FreeGroup.reduce.red (L := L)).sublist).eq_of_length h

lemma reduce_eq_self_cons {S : Type} [DecidableEq S] {x : S × Bool} {L : List (S × Bool)}
    (h : FreeGroup.reduce (x :: L) = x :: L) : FreeGroup.reduce L = L := by
  have hle : (FreeGroup.reduce L).length ≤ L.length := (FreeGroup.reduce.red (L := L)).sublist.length_le
  rw [FreeGroup.reduce.cons] at h
  cases hr : FreeGroup.reduce L with
  | nil =>
    rw [hr] at h
    dsimp only at h
    have hL : L = [] := List.cons.inj h |>.2.symm
    rw [hL]
  | cons hd tl =>
    rw [hr] at h hle
    dsimp only at h
    split_ifs at h with hbad
    · have hlen := congrArg List.length h
      simp only [List.length_cons] at hlen hle
      omega
    · exact List.cons.inj h |>.2

lemma reduce_eq_self_append_left {S : Type} [DecidableEq S] {L₁ L₂ : List (S × Bool)}
    (h : FreeGroup.reduce (L₁ ++ L₂) = L₁ ++ L₂) : FreeGroup.reduce L₁ = L₁ := by
  have h1 : (FreeGroup.reduce L₁).length ≤ L₁.length := (FreeGroup.reduce.red (L := L₁)).sublist.length_le
  have h2 : (FreeGroup.reduce L₂).length ≤ L₂.length := (FreeGroup.reduce.red (L := L₂)).sublist.length_le
  have hlen : L₁.length + L₂.length = (FreeGroup.reduce (L₁ ++ L₂)).length := by
    rw [h, List.length_append]
  rw [← FreeGroup.reduce_append_reduce_reduce] at hlen
  have h3 : (FreeGroup.reduce (FreeGroup.reduce L₁ ++ FreeGroup.reduce L₂)).length ≤
      (FreeGroup.reduce L₁).length + (FreeGroup.reduce L₂).length := by
    have := (FreeGroup.reduce.red (L := FreeGroup.reduce L₁ ++ FreeGroup.reduce L₂)).sublist.length_le
    simpa [List.length_append] using this
  exact reduce_eq_self_of_length (by omega)

lemma reduce_eq_self_append_right {S : Type} [DecidableEq S] {L₁ L₂ : List (S × Bool)}
    (h : FreeGroup.reduce (L₁ ++ L₂) = L₁ ++ L₂) : FreeGroup.reduce L₂ = L₂ := by
  have h1 : (FreeGroup.reduce L₁).length ≤ L₁.length := (FreeGroup.reduce.red (L := L₁)).sublist.length_le
  have h2 : (FreeGroup.reduce L₂).length ≤ L₂.length := (FreeGroup.reduce.red (L := L₂)).sublist.length_le
  have hlen : L₁.length + L₂.length = (FreeGroup.reduce (L₁ ++ L₂)).length := by
    rw [h, List.length_append]
  rw [← FreeGroup.reduce_append_reduce_reduce] at hlen
  have h3 : (FreeGroup.reduce (FreeGroup.reduce L₁ ++ FreeGroup.reduce L₂)).length ≤
      (FreeGroup.reduce L₁).length + (FreeGroup.reduce L₂).length := by
    have := (FreeGroup.reduce.red (L := FreeGroup.reduce L₁ ++ FreeGroup.reduce L₂)).sublist.length_le
    simpa [List.length_append] using this
  exact reduce_eq_self_of_length (by omega)

lemma reduce_eq_self_slice {S : Type} [DecidableEq S] {L : List (S × Bool)}
    (h : FreeGroup.reduce L = L) (k m : ℕ) :
    FreeGroup.reduce ((L.drop k).take m) = (L.drop k).take m := by
  have hdrop : FreeGroup.reduce (L.drop k) = L.drop k := by
    have heq : L.take k ++ L.drop k = L := List.take_append_drop k L
    rw [← heq] at h
    exact reduce_eq_self_append_right h
  have htake : (L.drop k).take m ++ (L.drop k).drop m = L.drop k := List.take_append_drop m _
  rw [← htake] at hdrop
  exact reduce_eq_self_append_left hdrop

lemma isPath_xDeg_zero_tailFrom_prefix {u v : V p H e} {es : List (Edge p H e)}
    (hp : IsPath p H e u v es) (hx : xDeg p H e es = 0) (hne : es ≠ []) :
    ∃ c l k, u = .inr ⟨(c, l), k⟩ ∧
      ∃ m, es = (tailFrom p H e c l k.val).take m ∧ 1 ≤ m ∧ m ≤ (tailFrom p H e c l k.val).length := by
  cases es with
  | nil => exact (hne rfl).elim
  | cons ed es' =>
    simp only [IsPath] at hp
    rw [xDeg_cons] at hx
    have hxw : xWeight p H e ed = false := by
      by_cases h : xWeight p H e ed = true
      · simp [h] at hx
      · exact Bool.eq_false_iff.mpr h
    have hx' : xDeg p H e es' = 0 := by simp [hxw] at hx; exact hx
    rcases ed with ⟨c, l⟩ | ⟨⟨c, l⟩, k⟩
    · simp [xWeight] at hxw
    · refine ⟨c, l, k, ?_, ?_⟩
      · simpa [src] using hp.1.symm
      · cases es' with
        | nil =>
          refine ⟨1, ?_, by omega, ?_⟩
          · have hk := k.isLt; dsimp at hk
            rw [tailFrom, dif_pos hk]; simp
          · have hk := k.isLt; dsimp at hk
            rw [tailFrom, dif_pos hk]; simp
        | cons ed' es'' =>
          obtain ⟨c', l', k', hu', m', hm', hm1, hm2⟩ :=
            isPath_xDeg_zero_tailFrom_prefix hp.2 hx' (by simp)
          dsimp only [tgt] at hu'
          split_ifs at hu' with h2
          · simp only [Sum.inr.injEq, Sigma.mk.injEq, Prod.mk.injEq] at hu'
            obtain ⟨⟨rfl, rfl⟩, hk_eq⟩ := hu'
            have hk_val : k'.val = k.val + 1 := by
              have : k' = ⟨k.val + 1, by dsimp; omega⟩ := (eq_of_heq hk_eq).symm
              simpa using congrArg Fin.val this
            refine ⟨m' + 1, ?_, by omega, ?_⟩
            · have hk := k.isLt; dsimp at hk
              rw [tailFrom, dif_pos hk, List.take_succ_cons, hm', hk_val]
            · have hk := k.isLt; dsimp at hk
              rw [tailFrom, dif_pos hk, List.length_cons, ← hk_val]
              exact Nat.succ_le_succ hm2

lemma xWeight_mem_tailFrom (c : G ⧸ H) (l : Fin a × Bool) (k : ℕ)
    {ed : Edge p H e} (hed : ed ∈ tailFrom p H e c l k) :
    xWeight p H e ed = false := by
  rw [tailFrom] at hed
  split_ifs at hed with hk
  · simp only [List.mem_cons] at hed
    rcases hed with rfl | hed'
    · rfl
    · exact xWeight_mem_tailFrom c l (k + 1) hed'
  · simp at hed
termination_by (stepWord p H e c l).length - 1 - k

lemma length_tailFrom (c : G ⧸ H) (l : Fin a × Bool) (k : ℕ) :
    (tailFrom p H e c l k).length = (stepWord p H e c l).length - 1 - k := by
  rw [tailFrom]
  split_ifs with hk
  · simp only [List.length_cons, length_tailFrom c l (k + 1)]; omega
  · simp; omega
termination_by (stepWord p H e c l).length - 1 - k

lemma pathProd_ne_one_of_nonempty_xDeg_zero {u v : V p H e} {es : List (Edge p H e)}
    (hp : IsPath p H e u v es) (hx : xDeg p H e es = 0) (hne : es ≠ []) :
    pathProd p H e es ≠ 1 := by
  obtain ⟨c, l, k, _, m, hes, hm1, hm2⟩ := isPath_xDeg_zero_tailFrom_prefix p H e hp hx hne
  have hfilt : es.filterMap (label p H e) =
      ((stepWord p H e c l).drop (k.val + 1)).take m := by
    rw [hes]
    have htake : ∀ (L : List (Edge p H e)) (m : ℕ),
        (∀ ed ∈ L, xWeight p H e ed = false) →
        (L.take m).filterMap (label p H e) = (L.filterMap (label p H e)).take m := by
      intro L m hL
      induction L generalizing m with
      | nil => simp
      | cons ed L ih =>
        cases m with
        | zero => simp
        | succ m =>
          have hne_none := label_ne_none_of_not_xWeight p H e (hL ed (by simp))
          cases hlab : label p H e ed with
          | none => exact (hne_none hlab).elim
          | some α =>
            simp only [List.take_succ_cons, List.filterMap_cons, hlab]
            rw [ih m (fun ed' hed' => hL ed' (by simp [hed']))]
    rw [htake _ m (fun ed hed => xWeight_mem_tailFrom p H e c l k.val hed), filterMap_tailFrom]
  have hred : FreeGroup.reduce (es.filterMap (label p H e)) = es.filterMap (label p H e) := by
    rw [hfilt]
    exact reduce_eq_self_slice (reduce_stepWord p H e c l) (k.val + 1) m
  have hlen_tf : (tailFrom p H e c l k.val).length = (stepWord p H e c l).length - 1 - k.val :=
    length_tailFrom p H e c l k.val
  have hne_nil : es.filterMap (label p H e) ≠ [] := by
    rw [hfilt]
    intro h0
    have hlen0 := congrArg List.length h0
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen0
    omega
  intro h1
  apply hne_nil
  have hword := congrArg FreeGroup.toWord h1
  rw [pathProd, FreeGroup.toWord_mk, hred, FreeGroup.toWord_one] at hword
  exact hword

lemma walk_zero_iff {u v : V p H e} {forb : Option (S × Bool)} (wk : Walk p H e u v forb 0) :
    wk.1 = [] := by
  by_contra hne
  exact pathProd_ne_one_of_nonempty_xDeg_zero p H e wk.2.1 wk.2.2.2.1 hne wk.2.2.1

lemma head?_right_step {S : Type} [DecidableEq S] {L : List (S × Bool)}
    (hred : FreeGroup.reduce L = L) {α : S × Bool} (hhead : L.head? = some α)
    (β : S × Bool) :
    (FreeGroup.reduce (L ++ [β])).head? = if L = [invL β] then none else some α := by
  induction L generalizing α with
  | nil => simp at hhead
  | cons γ tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases tl with
    | nil =>
      simp only [List.singleton_append, FreeGroup.reduce.cons, FreeGroup.reduce_nil]
      by_cases h : γ = invL β
      · subst h; simp [invL]
      · have hne : ¬ (γ.1 = β.1 ∧ γ.2 = !β.2) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
        simp [hne, h]
    | cons γ' rest =>
      have htl_red : FreeGroup.reduce (γ' :: rest) = γ' :: rest := reduce_eq_self_cons hred
      have hne_pair : ¬ (γ.1 = γ'.1 ∧ γ.2 = !γ'.2) := by
        intro hbad
        have hbad' : FreeGroup.reduce (γ :: γ' :: rest) = rest := by
          rw [FreeGroup.reduce.cons, htl_red]
          simp [hbad]
        rw [hred] at hbad'
        have := congrArg List.length hbad'
        simp at this
        omega
      have ih' := ih htl_red rfl
      rw [List.cons_append, FreeGroup.reduce.cons]
      have hne2 : γ :: γ' :: rest ≠ [invL β] := by simp
      rw [if_neg hne2]
      by_cases hsingle : γ' :: rest = [invL β]
      · rw [if_pos hsingle] at ih'
        have hnil : FreeGroup.reduce ((γ' :: rest) ++ [β]) = [] := by
          rw [hsingle]
          simp [invL]
        rw [hnil]
        simp
      · rw [if_neg hsingle] at ih'
        cases hrr : FreeGroup.reduce ((γ' :: rest) ++ [β]) with
        | nil =>
          rw [hrr] at ih'
          simp at ih'
        | cons hd tl' =>
          rw [hrr] at ih'
          simp only [List.head?_cons, Option.some.injEq] at ih'
          subst ih'
          simp [hne_pair]

lemma take_succ_eq_append {α : Type*} (L : List α) {k : ℕ} (hk : k < L.length) :
    L.take (k + 1) = L.take k ++ [L[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

lemma forbFree_iff_prefix_ne {u v : V p H e} {es : List (Edge p H e)}
    (_hp : IsPath p H e u v es) (_hprod : pathProd p H e es = 1) (α : S × Bool) :
    ForbFree p H e es (some (invL α)) ↔
      ∀ k ≤ es.length, FreeGroup.mk [α] * pathProd p H e (es.take k) ≠ 1 := by
  constructor
  · intro hff
    have hhead : ∀ k ≤ es.length, (pathProd p H e (es.take k)).toWord.head? ≠ some (invL α) := by
      intro k hk
      induction k with
      | zero => simp [pathProd_nil]
      | succ k ih =>
        have hk' : k < es.length := by omega
        have ih' := ih (by omega)
        rw [take_succ_eq_append es hk', pathProd_append]
        have hpathProd1 : pathProd p H e [es[k]] =
            match label p H e es[k] with | none => 1 | some β => FreeGroup.mk [β] := by
          simp only [pathProd, List.filterMap_cons, List.filterMap_nil]
          cases label p H e es[k] <;> rfl
        rw [hpathProd1]
        cases hlab : label p H e es[k] with
        | none =>
          simp only [mul_one]
          exact ih'
        | some β =>
          simp only
          cases hw : (pathProd p H e (es.take k)).toWord with
          | nil =>
            have h1 : pathProd p H e (es.take k) = 1 :=
              FreeGroup.toWord_eq_nil_iff.mp hw
            have hne : label p H e es[k] ≠ some (invL α) := hff k hk' h1 (invL α) rfl
            rw [hlab] at hne
            have hβ : β ≠ invL α := fun h => hne (congrArg some h)
            rw [h1, one_mul, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
            simp [hβ]
          | cons γ tl =>
            have hγ : γ ≠ invL α := by
              intro h; rw [hw, h] at ih'; simp at ih'
            rw [FreeGroup.toWord_mul, hw, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
            have hred_w : FreeGroup.reduce (γ :: tl) = γ :: tl := by
              rw [← hw]; exact FreeGroup.reduce_toWord _
            rw [head?_right_step hred_w rfl β]
            split_ifs <;> simp [hγ]
    intro k hk hbad
    have hinv : pathProd p H e (es.take k) = FreeGroup.mk [invL α] := by
      have := congrArg (fun z => FreeGroup.mk [invL α] * z) hbad
      rw [← mul_assoc, mk_invL_mul, one_mul, mul_one] at this
      exact this
    have hw := hhead k hk
    rw [hinv, FreeGroup.toWord_mk, FreeGroup.reduce_singleton] at hw
    exact hw rfl
  · intro hne k hk h1 γ hγ
    cases hγ
    intro hlab
    have hbad : FreeGroup.mk [α] * pathProd p H e (es.take (k + 1)) = 1 := by
      rw [take_succ_eq_append es hk, pathProd_append, h1, one_mul]
      have hp1 : pathProd p H e [es[k]] = FreeGroup.mk [invL α] := by
        simp [pathProd, hlab]
      rw [hp1, mk_mul_invL]
    exact hne (k + 1) (by omega) hbad

def WalkRHS (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ) : Type :=
  { _x : Unit // u = v ∧ n = 0 } ⊕
  (Σ (ed : { ed : Edge p H e // src p H e ed = u ∧ label p H e ed = none })
     (k : { k : ℕ // (if xWeight p H e ed.1 then 1 else 0) + k = n }),
     Walk p H e (tgt p H e ed.1) v forb k) ⊕
  (Σ (ed₁ : { ed : Edge p H e // src p H e ed = u })
     (β : { β : S × Bool // label p H e ed₁.1 = some β ∧ ∀ γ, forb = some γ → β ≠ γ })
     (ed₂ : { ed : Edge p H e // label p H e ed = some (invL β.1) })
     (k : { k : ℕ × ℕ //
       (if xWeight p H e ed₁.1 then 1 else 0) + k.1 + (if xWeight p H e ed₂.1 then 1 else 0) + k.2 = n }),
     Walk p H e (tgt p H e ed₁.1) (src p H e ed₂.1) (some (invL β.1)) k.1.1 ×
     Walk p H e (tgt p H e ed₂.1) v forb k.1.2)

lemma isPath_take_drop {u v : V p H e} {es : List (Edge p H e)} (hp : IsPath p H e u v es)
    {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ es.length) :
    IsPath p H e u (src p H e (es[t - 1]'(by omega))) (es.take (t - 1)) ∧
      IsPath p H e (tgt p H e (es[t - 1]'(by omega))) v (es.drop t) := by
  have hlt : t - 1 < es.length := by omega
  have h1 : es[t - 1]'hlt :: es.drop t = es.drop (t - 1) := by
    have ht1 : (t - 1) + 1 = t := by omega
    rw [List.drop_eq_getElem_cons hlt, ht1]
  have heq : es = (es.take (t - 1) ++ [es[t - 1]'hlt]) ++ es.drop t := by
    rw [List.append_assoc, List.singleton_append, h1, List.take_append_drop]
  rw [heq, isPath_append_iff] at hp
  obtain ⟨v₁, hv1, hv2⟩ := hp
  rw [isPath_append_iff] at hv1
  obtain ⟨v₂, hv1a, hv1b⟩ := hv1
  change src p H e (es[t - 1]'hlt) = v₂ ∧ IsPath p H e (tgt p H e (es[t - 1]'hlt)) v₁ [] at hv1b
  obtain ⟨hsrc, htail⟩ := hv1b
  change tgt p H e (es[t - 1]'hlt) = v₁ at htail
  rw [← hsrc] at hv1a
  rw [← htail] at hv2
  exact ⟨hv1a, hv2⟩

lemma pathProd_singleton_none {ed : Edge p H e} (h : label p H e ed = none) :
    pathProd p H e [ed] = 1 := by
  simp [pathProd, h]; rfl

lemma pathProd_singleton_some {ed : Edge p H e} {β : S × Bool} (h : label p H e ed = some β) :
    pathProd p H e [ed] = FreeGroup.mk [β] := by
  simp [pathProd, h]

noncomputable def walkToRHS_nil (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ)
    (wk : Walk p H e u v forb n) (hcons : wk.1 = []) : WalkRHS p H e u v forb n :=
  have huv : u = v := by have := wk.2.1; rw [hcons] at this; exact this
  have hn0 : n = 0 := by have := wk.2.2.2.1; rw [hcons, xDeg_nil] at this; exact this.symm
  .inl ⟨(), huv, hn0⟩

noncomputable def walkToRHS_none (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ)
    (wk : Walk p H e u v forb n) (ed₁ : Edge p H e) (es' : List (Edge p H e))
    (hcons : wk.1 = ed₁ :: es') (hlab1 : label p H e ed₁ = none) :
    WalkRHS p H e u v forb n :=
  have hsrc1 : src p H e ed₁ = u := by
    have := wk.2.1; rw [hcons, IsPath] at this; exact this.1
  have htail1 : IsPath p H e (tgt p H e ed₁) v es' := by
    have := wk.2.1; rw [hcons, IsPath] at this; exact this.2
  have hprod' : pathProd p H e es' = 1 := by
    have := wk.2.2.1
    rw [hcons, pathProd_cons, pathProd_singleton_none p H e hlab1, one_mul] at this
    exact this
  have hxdeg' : (if xWeight p H e ed₁ then 1 else 0) + xDeg p H e es' = n := by
    have := wk.2.2.2.1
    rwa [hcons, xDeg_cons] at this
  have hff' : ForbFree p H e es' forb := by
    intro k hk h1 α hα
    have hff := wk.2.2.2.2 (k + 1) (by rw [hcons]; simp; omega)
    have htk : (wk.1).take (k + 1) = ed₁ :: es'.take k := by rw [hcons, List.take_succ_cons]
    have hp1 : pathProd p H e ((wk.1).take (k + 1)) = 1 := by
      rw [htk, pathProd_cons, pathProd_singleton_none p H e hlab1, one_mul, h1]
    have hget : (wk.1)[k + 1]'(by rw [hcons]; simp; omega) = es'[k]'hk := by
      simp [hcons]
    rw [← hget]
    exact hff hp1 α hα
  .inr (.inl ⟨⟨ed₁, hsrc1, hlab1⟩, ⟨xDeg p H e es', hxdeg'⟩,
    ⟨es', htail1, hprod', rfl, hff'⟩⟩)

noncomputable def walkToRHS_some (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ)
    (wk : Walk p H e u v forb n) (ed₁ : Edge p H e) (es' : List (Edge p H e))
    (hcons : wk.1 = ed₁ :: es') (β : S × Bool) (hlab1 : label p H e ed₁ = some β) :
    WalkRHS p H e u v forb n :=
  have hsrc1 : src p H e ed₁ = u := by
    have := wk.2.1; rw [hcons, IsPath] at this; exact this.1
  have hβ_forb : ∀ γ, forb = some γ → β ≠ γ := by
    intro γ hγ hbad
    have hff := wk.2.2.2.2 0 (by rw [hcons]; simp) (by simp [pathProd_nil]) γ hγ
    have hget : (wk.1)[0]'(by rw [hcons]; simp) = ed₁ := by simp [hcons]
    rw [hget, hlab1, hbad] at hff
    exact hff rfl
  let hex : ∃ t, 1 ≤ t ∧ t ≤ wk.1.length ∧ pathProd p H e (wk.1.take t) = 1 :=
    ⟨wk.1.length, by rw [hcons]; simp, le_rfl, by rw [List.take_length]; exact wk.2.2.1⟩
  let t := Nat.find hex
  have ht_spec : 1 ≤ t ∧ t ≤ wk.1.length ∧ pathProd p H e (wk.1.take t) = 1 := Nat.find_spec hex
  have ht_min : ∀ k, 1 ≤ k → k < t → pathProd p H e (wk.1.take k) ≠ 1 := by
    intro k hk1 hkt hkprod
    exact Nat.find_min hex hkt ⟨hk1, by omega, hkprod⟩
  have htake1 : pathProd p H e (wk.1.take 1) = FreeGroup.mk [β] := by
    rw [hcons, List.take_succ_cons, List.take_zero, pathProd_singleton_some p H e hlab1]
  have hne1 : FreeGroup.mk [β] ≠ 1 := by
    intro h0
    have := congrArg FreeGroup.toWord h0
    simp at this
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    have h1 := ht_spec.2.2
    rw [ht1, htake1] at h1
    exact hne1 h1
  have hhead_lt : ∀ k, 1 ≤ k → k < t → (pathProd p H e (wk.1.take k)).toWord.head? = some β := by
    intro k hk1 hkt
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (show 1 ≤ k + 1 from hk1) with hk_one | hk_gt
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [htake1, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
        rfl
      · have ih' := ih (by omega) (by omega)
        have hk_len : k < wk.1.length := by omega
        rw [take_succ_eq_append wk.1 hk_len, pathProd_append]
        cases hlabk : label p H e wk.1[k] with
        | none =>
          rw [pathProd_singleton_none p H e hlabk, mul_one]
          exact ih'
        | some δ =>
          rw [pathProd_singleton_some p H e hlabk]
          cases hw : (pathProd p H e (wk.1.take k)).toWord with
          | nil =>
            have hbad : pathProd p H e (wk.1.take k) = 1 := FreeGroup.toWord_eq_nil_iff.mp hw
            exact absurd hbad (ht_min k (by omega) (by omega))
          | cons γ tl =>
            have hγ : γ = β := by
              rw [hw] at ih'
              simp only [List.head?_cons, Option.some.injEq] at ih'
              exact ih'
            rw [hγ] at hw
            rw [FreeGroup.toWord_mul, hw, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
            have hred_w : FreeGroup.reduce (β :: tl) = β :: tl := by
              rw [← hw]; exact FreeGroup.reduce_toWord _
            rw [head?_right_step hred_w rfl δ]
            split_ifs with hsingle
            · exfalso
              apply ht_min (k + 1) (by omega) hkt
              rw [take_succ_eq_append wk.1 hk_len, pathProd_append,
                pathProd_singleton_some p H e hlabk]
              have hinv : pathProd p H e (wk.1.take k) = FreeGroup.mk [invL δ] := by
                rw [← FreeGroup.mk_toWord (x := pathProd p H e (wk.1.take k)), hw, hsingle]
              rw [hinv, mk_invL_mul]
            · rfl
  have hed2_lab : label p H e (wk.1[t - 1]'(by omega)) = some (invL β) := by
    have hhead_tm1 := hhead_lt (t - 1) (by omega) (by omega)
    have hprod_t : pathProd p H e (wk.1.take (t - 1)) * pathProd p H e [wk.1[t - 1]'(by omega)] = 1 := by
      have heq_t : t = (t - 1) + 1 := by omega
      have ht_eq := ht_spec.2.2
      conv_lhs at ht_eq => rw [heq_t, take_succ_eq_append wk.1 (by omega), pathProd_append]
      exact ht_eq
    have hinv_eq : pathProd p H e (wk.1.take (t - 1)) = (pathProd p H e [wk.1[t - 1]'(by omega)])⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod_t
    cases hlab_t : label p H e (wk.1[t - 1]'(by omega)) with
    | none =>
      rw [pathProd_singleton_none p H e hlab_t, inv_one] at hinv_eq
      exact absurd hinv_eq (ht_min (t - 1) (by omega) (by omega))
    | some δ =>
      rw [pathProd_singleton_some p H e hlab_t] at hinv_eq
      have hinv_mk : (FreeGroup.mk [δ])⁻¹ = FreeGroup.mk [invL δ] := by
        symm; apply eq_inv_of_mul_eq_one_left; exact mk_invL_mul δ
      rw [hinv_mk] at hinv_eq
      rw [hinv_eq, FreeGroup.toWord_mk, FreeGroup.reduce_singleton] at hhead_tm1
      simp only [List.head?_cons, Option.some.injEq] at hhead_tm1
      rw [← hhead_tm1, invL_invL]
  let ed₂ : Edge p H e := wk.1[t - 1]'(by omega)
  let es₁ : List (Edge p H e) := (wk.1.take (t - 1)).drop 1
  let es₂ : List (Edge p H e) := wk.1.drop t
  have htake_tm1 : wk.1.take (t - 1) = ed₁ :: es₁ := by
    dsimp only [es₁]
    have : t - 1 = (t - 2) + 1 := by omega
    rw [hcons, this, List.take_succ_cons]
    simp
  have hdecomp : wk.1 = ed₁ :: (es₁ ++ [ed₂] ++ es₂) := by
    have h2 : wk.1.take (t - 1) ++ [ed₂] = wk.1.take t := by
      have : t = (t - 1) + 1 := by omega
      conv_rhs => rw [this, take_succ_eq_append wk.1 (by omega)]
    have h3 : ed₁ :: (es₁ ++ [ed₂] ++ es₂) = (wk.1.take (t - 1) ++ [ed₂]) ++ es₂ := by
      simp only [htake_tm1, List.cons_append, List.append_assoc]
    rw [h3, h2, List.take_append_drop]
  have hp_parts := isPath_take_drop p H e wk.2.1 (by omega) ht_spec.2.1
  have hp_es₁ : IsPath p H e (tgt p H e ed₁) (src p H e ed₂) es₁ := by
    have hp1 := hp_parts.1
    rw [htake_tm1] at hp1
    exact hp1.2
  have hprod_es₁ : pathProd p H e es₁ = 1 := by
    have ht_eq := ht_spec.2.2
    have h2 : wk.1.take t = ed₁ :: (es₁ ++ [ed₂]) := by
      have : t = (t - 1) + 1 := by omega
      rw [this, take_succ_eq_append wk.1 (by omega), htake_tm1, List.cons_append]
    rw [h2, pathProd_cons, pathProd_append,
      pathProd_singleton_some p H e hlab1,
      pathProd_singleton_some p H e hed2_lab] at ht_eq
    have := congrArg (fun z => FreeGroup.mk [invL β] * z * FreeGroup.mk [β]) ht_eq
    simp only [mul_one] at this
    calc pathProd p H e es₁
        = (FreeGroup.mk [invL β] * FreeGroup.mk [β]) * pathProd p H e es₁ *
            (FreeGroup.mk [invL β] * FreeGroup.mk [β]) := by
            rw [mk_invL_mul, one_mul, mul_one]
      _ = FreeGroup.mk [invL β] * (FreeGroup.mk [β] * (pathProd p H e es₁ * FreeGroup.mk [invL β])) *
            FreeGroup.mk [β] := by simp only [mul_assoc]
      _ = FreeGroup.mk [invL β] * FreeGroup.mk [β] := by
            rw [this]
      _ = 1 := mk_invL_mul β
  have hprod_es₂ : pathProd p H e es₂ = 1 := by
    have hfull := wk.2.2.1
    conv_lhs at hfull => rw [← List.take_append_drop t wk.1, pathProd_append, ht_spec.2.2, one_mul]
    exact hfull
  have hlen_es₁ : es₁.length = t - 2 := by
    have := congrArg List.length htake_tm1
    simp only [List.length_take, List.length_cons] at this
    omega
  have hff_es₁ : ForbFree p H e es₁ (some (invL β)) := by
    rw [forbFree_iff_prefix_ne p H e hp_es₁ hprod_es₁ β]
    intro j hj
    have htk : wk.1.take (j + 1) = ed₁ :: es₁.take j := by
      rw [hdecomp, List.take_succ_cons, List.append_assoc,
        List.take_append_of_le_length (by omega)]
    have hprod_j : FreeGroup.mk [β] * pathProd p H e (es₁.take j) =
        pathProd p H e (wk.1.take (j + 1)) := by
      rw [htk, pathProd_cons, pathProd_singleton_some p H e hlab1]
    rw [hprod_j]
    exact ht_min (j + 1) (by omega) (by omega)
  have hff_es₂ : ForbFree p H e es₂ forb := by
    intro j hj h1 γ hγ
    have htk : wk.1.take (t + j) = wk.1.take t ++ es₂.take j := by
      conv_lhs => rw [← List.take_append_drop t wk.1]
      rw [List.take_append]
      have hlen_t : (wk.1.take t).length = t := by simp [ht_spec.2.1]
      rw [hlen_t, Nat.add_sub_cancel_left]
      have htake_t : (wk.1.take t).take (t + j) = wk.1.take t :=
        List.take_of_length_le (by rw [hlen_t]; omega)
      rw [htake_t]
    have hp_tj : pathProd p H e (wk.1.take (t + j)) = 1 := by
      rw [htk, pathProd_append, ht_spec.2.2, h1, mul_one]
    have hget : wk.1[t + j]'(by simp [es₂] at hj; omega) = es₂[j]'hj := by
      simp [es₂]
    rw [← hget]
    exact wk.2.2.2.2 (t + j) (by simp [es₂] at hj; omega) hp_tj γ hγ
  have hxdeg_eq : (if xWeight p H e ed₁ then 1 else 0) + xDeg p H e es₁ +
      (if xWeight p H e ed₂ then 1 else 0) + xDeg p H e es₂ = n := by
    have hn := wk.2.2.2.1
    rw [hdecomp, xDeg_cons, xDeg_append, xDeg_append, xDeg_cons, xDeg_nil] at hn
    omega
  .inr (.inr ⟨⟨ed₁, hsrc1⟩, ⟨β, hlab1, hβ_forb⟩, ⟨ed₂, hed2_lab⟩,
    ⟨(xDeg p H e es₁, xDeg p H e es₂), hxdeg_eq⟩,
    ⟨es₁, hp_es₁, hprod_es₁, rfl, hff_es₁⟩,
    ⟨es₂, hp_parts.2, hprod_es₂, rfl, hff_es₂⟩⟩)

noncomputable def walkToRHS (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ)
    (wk : Walk p H e u v forb n) : WalkRHS p H e u v forb n :=
  match hcons : wk.1 with
  | [] => walkToRHS_nil p H e u v forb n wk hcons
  | ed₁ :: es' =>
    match hlab1 : label p H e ed₁ with
    | none => walkToRHS_none p H e u v forb n wk ed₁ es' hcons hlab1
    | some β => walkToRHS_some p H e u v forb n wk ed₁ es' hcons β hlab1

noncomputable def walkOfRHS (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ)
    (rhs : WalkRHS p H e u v forb n) : Walk p H e u v forb n := by
  classical
  rcases rhs with ⟨_, huv, hn0⟩ | ⟨ed, k, wk⟩ | ⟨ed₁, β, ed₂, k, wk₁, wk₂⟩
  · subst huv; subst hn0
    exact ⟨[], rfl, pathProd_nil p H e, rfl, fun k hk => by simp at hk⟩
  · refine ⟨ed.1 :: wk.1, ⟨ed.2.1, wk.2.1⟩, ?_, ?_, ?_⟩
    · rw [pathProd_cons, pathProd_singleton_none p H e ed.2.2, one_mul, wk.2.2.1]
    · rw [xDeg_cons, wk.2.2.2.1, k.2]
    · intro j hj h1 α hα
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [ed.2.2]
        simp
      | succ j =>
        rw [List.take_succ_cons, pathProd_cons, pathProd_singleton_none p H e ed.2.2, one_mul] at h1
        exact wk.2.2.2.2 j (by simp at hj; omega) h1 α hα
  · refine ⟨ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1), ?_, ?_, ?_, ?_⟩
    · change src p H e ed₁.1 = u ∧ IsPath p H e (tgt p H e ed₁.1) v (wk₁.1 ++ [ed₂.1] ++ wk₂.1)
      refine ⟨ed₁.2, ?_⟩
      rw [isPath_append_iff]
      refine ⟨tgt p H e ed₂.1, ?_, wk₂.2.1⟩
      rw [isPath_append_iff]
      exact ⟨src p H e ed₂.1, wk₁.2.1, ⟨rfl, rfl⟩⟩
    · rw [pathProd_cons, pathProd_append, pathProd_append,
        pathProd_singleton_some p H e β.2.1, wk₁.2.2.1, one_mul,
        pathProd_singleton_some p H e ed₂.2, ← mul_assoc, mk_mul_invL, one_mul, wk₂.2.2.1]
    · rw [xDeg_cons, xDeg_append, xDeg_append, xDeg_cons, xDeg_nil,
        wk₁.2.2.2.1, wk₂.2.2.2.1]
      have hk := k.2
      omega
    · intro j hj h1 γ hγ
      have hff1 := (forbFree_iff_prefix_ne p H e wk₁.2.1 wk₁.2.2.1 β.1).mp wk₁.2.2.2.2
      have hp_block : pathProd p H e (ed₁.1 :: (wk₁.1 ++ [ed₂.1])) = 1 := by
        rw [pathProd_cons, pathProd_append,
          pathProd_singleton_some p H e β.2.1, wk₁.2.2.1, one_mul,
          pathProd_singleton_some p H e ed₂.2, mk_mul_invL]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [β.2.1]
        intro hbad
        exact β.2.2 γ hγ (Option.some.inj hbad)
      | succ j =>
        by_cases hj1 : j < wk₁.1.length
        · exfalso
          have htk : (ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1)).take (j + 1) =
              ed₁.1 :: wk₁.1.take j := by
            rw [List.take_succ_cons, List.append_assoc, List.take_append_of_le_length (by omega)]
          rw [htk, pathProd_cons, pathProd_singleton_some p H e β.2.1] at h1
          exact hff1 j (by omega) h1
        · rcases Nat.eq_or_lt_of_le (show wk₁.1.length ≤ j by omega) with hj_eq | hj_gt
          · exfalso
            have htk : (ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1)).take (j + 1) =
                ed₁.1 :: wk₁.1 := by
              rw [← hj_eq, List.take_succ_cons, List.append_assoc,
                List.take_append_of_le_length (le_refl _), List.take_length]
            rw [htk, pathProd_cons, pathProd_singleton_some p H e β.2.1,
              wk₁.2.2.1, mul_one] at h1
            have hword := congrArg FreeGroup.toWord h1
            simp at hword
          · let j' := j - (wk₁.1.length + 1)
            have hj' : j' < wk₂.1.length := by
              simp only [List.length_cons, List.length_append, List.length_nil] at hj
              omega
            have hlen_b : (ed₁.1 :: (wk₁.1 ++ [ed₂.1])).length = wk₁.1.length + 2 := by simp
            have heq_list : ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1) =
                (ed₁.1 :: (wk₁.1 ++ [ed₂.1])) ++ wk₂.1 := by
              simp [List.cons_append, List.append_assoc]
            have htk : (ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1)).take (j + 1) =
                (ed₁.1 :: (wk₁.1 ++ [ed₂.1])) ++ wk₂.1.take j' := by
              rw [heq_list, List.take_append, hlen_b]
              have hsub : j + 1 - (wk₁.1.length + 2) = j' := by omega
              have htake_b : (ed₁.1 :: (wk₁.1 ++ [ed₂.1])).take (j + 1) = ed₁.1 :: (wk₁.1 ++ [ed₂.1]) :=
                List.take_of_length_le (by rw [hlen_b]; omega)
              rw [htake_b, hsub]
            rw [htk, pathProd_append, hp_block, one_mul] at h1
            have hget : (ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1))[j + 1]'hj = wk₂.1[j']'hj' := by
              simp_rw [heq_list]
              rw [List.getElem_append_right (by rw [hlen_b]; omega)]
              congr 1; omega
            rw [hget]
            exact wk₂.2.2.2.2 j' hj' h1 γ hγ

lemma walkOfRHS_fst_inl {u v : V p H e} {forb : Option (S × Bool)} {n : ℕ}
    (x : { _x : Unit // u = v ∧ n = 0 }) :
    (walkOfRHS p H e u v forb n (.inl x)).1 = [] := by
  rcases x with ⟨_, huv, hn0⟩
  subst huv; subst hn0; rfl

lemma walkOfRHS_walkToRHS (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ)
    (wk : Walk p H e u v forb n) :
    walkOfRHS p H e u v forb n (walkToRHS p H e u v forb n wk) = wk := by
  apply Subtype.ext
  cases hcons : wk.1 with
  | nil =>
    rw [walkToRHS]
    split
    · dsimp only [walkToRHS_nil]; rw [walkOfRHS_fst_inl]
    · simp_all
  | cons ed₁ es' =>
    rw [walkToRHS]
    split
    · simp_all
    · rename_i ed₁' es'' hcons'
      have hed₁ : ed₁ = ed₁' := by rw [hcons] at hcons'; exact (List.cons.inj hcons').1
      have hes'' : es' = es'' := by rw [hcons] at hcons'; exact (List.cons.inj hcons').2
      subst hed₁; subst hes''
      split
      · simp [walkOfRHS, walkToRHS_none]
      · rename_i β hlab1
        dsimp only [walkToRHS_some, walkOfRHS]
        have hex : ∃ t, 1 ≤ t ∧ t ≤ wk.1.length ∧ pathProd p H e (wk.1.take t) = 1 :=
          ⟨wk.1.length, by rw [hcons]; simp, le_rfl, by rw [List.take_length]; exact wk.2.2.1⟩
        let t := Nat.find hex
        have ht_spec := Nat.find_spec hex
        have htake1 : pathProd p H e (wk.1.take 1) = FreeGroup.mk [β] := by
          rw [hcons, List.take_succ_cons, List.take_zero, pathProd_singleton_some p H e hlab1]
        have hne1 : FreeGroup.mk [β] ≠ 1 := fun h0 => by
          have := congrArg FreeGroup.toWord h0; simp at this
        have ht2 : 2 ≤ t := by
          by_contra hlt
          have ht1 : t = 1 := by omega
          have h1 : pathProd p H e (wk.1.take t) = 1 := ht_spec.2.2; rw [ht1, htake1] at h1; exact hne1 h1
        have h1 : ed₁ :: ((wk.1.take (t - 1)).drop 1) = wk.1.take (t - 1) := by
          have : t - 1 = (t - 2) + 1 := by omega
          rw [hcons, this, List.take_succ_cons]; simp
        have h2 : wk.1.take (t - 1) ++ [wk.1[t - 1]'(by omega)] = wk.1.take t := by
          have : t = (t - 1) + 1 := by omega
          conv_rhs => rw [this, take_succ_eq_append wk.1 (by omega)]
        change ed₁ :: (((wk.1.take (t - 1)).drop 1 ++ [wk.1[t - 1]'(by omega)] ++ wk.1.drop t)) = ed₁ :: es'
        rw [← List.cons_append, ← List.cons_append]
        have h1' : (ed₁ :: (wk.1.take (t - 1)).drop 1 ++ [wk.1[t - 1]'(by omega)]) = wk.1.take t := by
          rw [h1, h2]
        rw [h1', List.take_append_drop, hcons]

lemma walkRHS_inr_inl_eq {u v : V p H e} {forb : Option (S × Bool)} {n : ℕ}
    {ed ed' : { ed : Edge p H e // src p H e ed = u ∧ label p H e ed = none }}
    {k : { k : ℕ // (if xWeight p H e ed.1 then 1 else 0) + k = n }}
    {k' : { k : ℕ // (if xWeight p H e ed'.1 then 1 else 0) + k = n }}
    {wk : Walk p H e (tgt p H e ed.1) v forb k.1}
    {wk' : Walk p H e (tgt p H e ed'.1) v forb k'.1}
    (hed : ed.1 = ed'.1) (hwk : wk.1 = wk'.1) :
    (⟨ed, k, wk⟩ : Σ (ed : { ed : Edge p H e // src p H e ed = u ∧ label p H e ed = none })
       (k : { k : ℕ // (if xWeight p H e ed.1 then 1 else 0) + k = n }),
       Walk p H e (tgt p H e ed.1) v forb k) = ⟨ed', k', wk'⟩ := by
  have hed' : ed = ed' := Subtype.ext hed
  subst hed'
  have hk : k = k' := Subtype.ext (by rw [← wk.2.2.2.1, ← wk'.2.2.2.1, hwk])
  subst hk
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hwk))))

lemma walkRHS_inr_inr_eq {u v : V p H e} {forb : Option (S × Bool)} {n : ℕ}
    {ed₁ : { ed : Edge p H e // src p H e ed = u }}
    {β β' : { β : S × Bool // label p H e ed₁.1 = some β ∧ ∀ γ, forb = some γ → β ≠ γ }}
    {ed₂ : { ed : Edge p H e // label p H e ed = some (invL β.1) }}
    {ed₂' : { ed : Edge p H e // label p H e ed = some (invL β'.1) }}
    {k : { k : ℕ × ℕ //
      (if xWeight p H e ed₁.1 then 1 else 0) + k.1 + (if xWeight p H e ed₂.1 then 1 else 0) + k.2 = n }}
    {k' : { k : ℕ × ℕ //
      (if xWeight p H e ed₁.1 then 1 else 0) + k.1 + (if xWeight p H e ed₂'.1 then 1 else 0) + k.2 = n }}
    {wk₁ : Walk p H e (tgt p H e ed₁.1) (src p H e ed₂.1) (some (invL β.1)) k.1.1}
    {wk₂ : Walk p H e (tgt p H e ed₂.1) v forb k.1.2}
    {wk₁' : Walk p H e (tgt p H e ed₁.1) (src p H e ed₂'.1) (some (invL β'.1)) k'.1.1}
    {wk₂' : Walk p H e (tgt p H e ed₂'.1) v forb k'.1.2}
    (hβ : β.1 = β'.1) (hed₂ : ed₂.1 = ed₂'.1) (hwk₁ : wk₁.1 = wk₁'.1) (hwk₂ : wk₂.1 = wk₂'.1) :
    (⟨ed₁, β, ed₂, k, wk₁, wk₂⟩ :
      Σ (ed₁ : { ed : Edge p H e // src p H e ed = u })
        (β : { β : S × Bool // label p H e ed₁.1 = some β ∧ ∀ γ, forb = some γ → β ≠ γ })
        (ed₂ : { ed : Edge p H e // label p H e ed = some (invL β.1) })
        (k : { k : ℕ × ℕ //
          (if xWeight p H e ed₁.1 then 1 else 0) + k.1 + (if xWeight p H e ed₂.1 then 1 else 0) + k.2 = n }),
        Walk p H e (tgt p H e ed₁.1) (src p H e ed₂.1) (some (invL β.1)) k.1.1 ×
        Walk p H e (tgt p H e ed₂.1) v forb k.1.2) = ⟨ed₁, β', ed₂', k', wk₁', wk₂'⟩ := by
  have hβ' : β = β' := Subtype.ext hβ
  subst hβ'
  have hed₂' : ed₂ = ed₂' := Subtype.ext hed₂
  subst hed₂'
  have hk : k = k' := Subtype.ext (Prod.ext
    (by rw [← wk₁.2.2.2.1, ← wk₁'.2.2.2.1, hwk₁])
    (by rw [← wk₂.2.2.2.1, ← wk₂'.2.2.2.1, hwk₂]))
  subst hk
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
    (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
      (Prod.ext (Subtype.ext hwk₁) (Subtype.ext hwk₂)))))))))

lemma walkToRHS_walkOfRHS (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ)
    (rhs : WalkRHS p H e u v forb n) :
    walkToRHS p H e u v forb n (walkOfRHS p H e u v forb n rhs) = rhs := by
  rcases rhs with ⟨⟨⟩, huv, hn0⟩ | ⟨ed, k, wk⟩ | ⟨ed₁, β, ed₂, k, wk₁, wk₂⟩
  · subst huv; subst hn0; rfl
  · rw [walkToRHS]
    split
    · rename_i hnil
      change ed.1 :: wk.1 = [] at hnil
      simp at hnil
    · rename_i ed₁' es'' hcons
      have hfst : ed₁' :: es'' = ed.1 :: wk.1 := hcons.symm
      have hed₁ : ed₁' = ed.1 := (List.cons.inj hfst).1
      have hes'' : es'' = wk.1 := (List.cons.inj hfst).2
      subst hed₁; subst hes''
      split
      · simp only [walkToRHS_none]
        congr 1; congr 1
        exact walkRHS_inr_inl_eq p H e rfl rfl
      · rename_i β hlab; exfalso; rw [ed.2.2] at hlab; cases hlab
  · have hff1 := (forbFree_iff_prefix_ne p H e wk₁.2.1 wk₁.2.2.1 β.1).mp wk₁.2.2.2.2
    let es : List (Edge p H e) := ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1)
    have hlab1 : label p H e ed₁.1 = some β.1 := β.2.1
    have hprod_es : pathProd p H e es = 1 := by
      dsimp only [es]
      rw [pathProd_cons, pathProd_append, pathProd_append,
        pathProd_singleton_some p H e hlab1, wk₁.2.2.1, one_mul,
        pathProd_singleton_some p H e ed₂.2, ← mul_assoc, mk_mul_invL, one_mul, wk₂.2.2.1]
    have hex : ∃ t, 1 ≤ t ∧ t ≤ es.length ∧ pathProd p H e (es.take t) = 1 :=
      ⟨es.length, by simp [es], le_rfl, by rw [List.take_length]; exact hprod_es⟩
    have ht_eq : Nat.find hex = wk₁.1.length + 2 := by
      apply le_antisymm
      · refine Nat.find_le ⟨by omega, by simp [es], ?_⟩
        have htk : es.take (wk₁.1.length + 2) = ed₁.1 :: (wk₁.1 ++ [ed₂.1]) := by
          dsimp only [es]
          have heq : ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1) = (ed₁.1 :: (wk₁.1 ++ [ed₂.1])) ++ wk₂.1 := by
            simp [List.cons_append, List.append_assoc]
          rw [heq, List.take_left' (by simp)]
        rw [htk, pathProd_cons, pathProd_append,
          pathProd_singleton_some p H e hlab1, wk₁.2.2.1, one_mul,
          pathProd_singleton_some p H e ed₂.2, mk_mul_invL]
      · by_contra hlt
        have hlt' : Nat.find hex < wk₁.1.length + 2 := Nat.lt_of_not_le hlt
        have hspec := Nat.find_spec hex
        let m := Nat.find hex
        have hm1 : 1 ≤ m := hspec.1
        have hm_prod : pathProd p H e (es.take m) = 1 := hspec.2.2
        have htk : es.take m = ed₁.1 :: wk₁.1.take (m - 1) := by
          dsimp only [es]
          have hm' : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm']
          rw [List.take_succ_cons, List.append_assoc, List.take_append_of_le_length (by omega)]
        rw [htk, pathProd_cons, pathProd_singleton_some p H e hlab1] at hm_prod
        exact hff1 (m - 1) (by omega) hm_prod
    rw [walkToRHS]
    split
    · rename_i hnil
      change ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1) = [] at hnil
      simp at hnil
    · rename_i ed₁' es'' hcons
      have hfst : ed₁' :: es'' = ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1) := hcons.symm
      have hed₁ : ed₁' = ed₁.1 := (List.cons.inj hfst).1
      have hes'' : es'' = wk₁.1 ++ [ed₂.1] ++ wk₂.1 := (List.cons.inj hfst).2
      subst hed₁; subst hes''
      split
      · rename_i hlab; exfalso; rw [hlab1] at hlab; cases hlab
      · rename_i β' hlab'
        have hβ' : β.1 = β' := Option.some.inj (hlab1.symm.trans hlab')
        dsimp only [walkToRHS_some]
        have he₁ : (es.take (Nat.find hex - 1)).drop 1 = wk₁.1 := by
          rw [ht_eq]
          dsimp only [es]
          have heq1 : wk₁.1.length + 2 - 1 = wk₁.1.length + 1 := by omega
          rw [heq1, List.take_succ_cons, List.drop_succ_cons, List.drop_zero,
            List.append_assoc, List.take_left' (by simp)]
        have he₂ : es[Nat.find hex - 1]'(by have := (Nat.find_spec hex).2.1; omega) = ed₂.1 := by
          dsimp only [es]
          have heq1 : Nat.find hex - 1 = wk₁.1.length + 1 := by omega
          have hget_idx : ∀ (i : ℕ) (hi : i < (ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1)).length),
              i = wk₁.1.length + 1 → (ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1))[i]'hi = ed₂.1 := by
            rintro _ hi rfl
            rw [List.getElem_cons_succ]
            simp only [List.append_assoc, List.getElem_append_right (le_refl _)]
            simp
          exact hget_idx _ _ heq1
        have he₃ : es.drop (Nat.find hex) = wk₂.1 := by
          rw [ht_eq]
          dsimp only [es]
          have heq : ed₁.1 :: (wk₁.1 ++ [ed₂.1] ++ wk₂.1) = (ed₁.1 :: (wk₁.1 ++ [ed₂.1])) ++ wk₂.1 := by
            simp [List.cons_append, List.append_assoc]
          rw [heq, List.drop_left' (by simp)]
        congr 1; congr 1
        exact walkRHS_inr_inr_eq p H e hβ'.symm he₂ he₁ he₃

noncomputable def walkEquiv (u v : V p H e) (forb : Option (S × Bool)) (n : ℕ) :
    Walk p H e u v forb n ≃ WalkRHS p H e u v forb n where
  toFun := walkToRHS p H e u v forb n
  invFun := walkOfRHS p H e u v forb n
  left_inv := walkOfRHS_walkToRHS p H e u v forb n
  right_inv := walkToRHS_walkOfRHS p H e u v forb n

end Graph

end VF

end Automaton


section AlgebraicSystem

open OMA.S_arxiv_2605_12793

section System

variable {G : Type} [Group G] {a : ℕ} (p : FreeGroup (Fin a) →* G)
  (H : Subgroup G) {S : Type} [DecidableEq S] (e : H ≃* FreeGroup S)

open VF

lemma reduce_eq_self_adj (w : List (S × Bool))
    (hred : FreeGroup.reduce w = w) {k : ℕ} (hk : k + 1 < w.length) :
    w[k + 1] ≠ invL w[k] := by
  induction w generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      have hxs : FreeGroup.reduce (y :: ys) = y :: ys := reduce_eq_self_cons hred
      cases k with
      | zero =>
        intro hbad
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hbad
        have hpair : x.1 = y.1 ∧ x.2 = !y.2 := by
          simp only [invL, Prod.ext_iff] at hbad
          refine ⟨hbad.1.symm, ?_⟩
          have h2 := hbad.2
          cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy] at h2 ⊢
        have hdrop : FreeGroup.reduce (x :: y :: ys) = ys := by
          rw [FreeGroup.reduce.cons, hxs]
          dsimp only
          rw [if_pos hpair]
        rw [hred] at hdrop
        have := congrArg List.length hdrop
        simp only [List.length_cons] at this
        omega
      | succ k' =>
        have hk' : k' + 1 < (y :: ys).length := by
          simp only [List.length_cons] at hk
          exact Nat.lt_of_succ_lt_succ hk
        exact ih hxs hk'

lemma tgt_ne_src_of_not_xWeight {ed₁ ed₂ : Edge p H e}
    (hx₁ : xWeight p H e ed₁ = false) (hx₂ : xWeight p H e ed₂ = false)
    {β : S × Bool} (h1 : label p H e ed₁ = some β) (h2 : label p H e ed₂ = some (invL β)) :
    tgt p H e ed₁ ≠ src p H e ed₂ := by
  rcases ed₁ with ⟨c₁, l₁⟩ | ⟨⟨c₁, l₁⟩, j₁⟩
  · simp [xWeight] at hx₁
  rcases ed₂ with ⟨c₂, l₂⟩ | ⟨⟨c₂, l₂⟩, j₂⟩
  · simp [xWeight] at hx₂
  intro heq
  dsimp only [tgt, src] at heq
  split_ifs at heq with hlen
  simp only [Sum.inr.injEq, Sigma.mk.injEq, Prod.mk.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, hj_eq⟩ := heq
  have hj_val : j₂.val = j₁.val + 1 := by
    have : j₂ = ⟨j₁.val + 1, by dsimp; omega⟩ := (eq_of_heq hj_eq).symm
    simpa using congrArg Fin.val this
  dsimp only [label] at h1 h2
  have h1' : (stepWord p H e c₁ l₁)[j₁.val + 1]'(by have := j₁.isLt; dsimp at this; omega) = β :=
    Option.some.inj h1
  have h2' : (stepWord p H e c₁ l₁)[j₂.val + 1]'(by have := j₂.isLt; dsimp at this; omega) = invL β :=
    Option.some.inj h2
  have hadj := reduce_eq_self_adj (stepWord p H e c₁ l₁) (reduce_stepWord p H e c₁ l₁)
    (k := j₁.val + 1) (by omega)
  apply hadj
  simp only [hj_val, h1'] at h2' ⊢
  exact h2'

variable [H.FiniteIndex] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]

noncomputable def allLabels : Finset (S × Bool) := by
  classical
  exact Finset.univ.biUnion fun ed : Edge p H e =>
    match label p H e ed with
    | none => ∅
    | some α => {α, invL α}

abbrev Label : Type := { α : S × Bool // α ∈ allLabels p H e }

omit [H.FiniteIndex] [DecidableEq (G ⧸ H)] in
lemma label_mem_allLabels {ed : Edge p H e} {α : S × Bool} (h : label p H e ed = some α) :
    α ∈ allLabels p H e := by
  classical
  rw [allLabels, Finset.mem_biUnion]
  exact ⟨ed, Finset.mem_univ ed, by simp [h]⟩

omit [H.FiniteIndex] [DecidableEq (G ⧸ H)] in
lemma invL_mem_allLabels {α : S × Bool} (h : α ∈ allLabels p H e) :
    invL α ∈ allLabels p H e := by
  classical
  rw [allLabels, Finset.mem_biUnion] at h ⊢
  obtain ⟨ed, hed, hmem⟩ := h
  refine ⟨ed, hed, ?_⟩
  cases hlab : label p H e ed with
  | none => simp [hlab] at hmem
  | some β =>
    simp only [hlab, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl
    · right; rfl
    · left; exact invL_invL β

noncomputable def invLabel (α : Label p H e) : Label p H e :=
  ⟨invL α.1, invL_mem_allLabels p H e α.2⟩

abbrev Idx : Type := V p H e × V p H e × Option (Label p H e)

def toForb : Option (Label p H e) → Option (S × Bool) := Option.map Subtype.val

omit [H.FiniteIndex] [DecidableEq (G ⧸ H)] in
lemma toForb_some_invLabel (β : Label p H e) :
    toForb p H e (some (invLabel p H e β)) = some (invL β.1) := rfl

noncomputable def F_idx (idx : Idx p H e) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    (Fintype.card (Walk p H e idx.1 idx.2.1 (toForb p H e idx.2.2) n) : ℚ)

abbrev LinEdge (u : V p H e) : Type :=
  { ed : Edge p H e // src p H e ed = u ∧ label p H e ed = none }

abbrev QuadIdx (u : V p H e) (forb : Option (Label p H e)) : Type :=
  Σ (ed₁ : { ed : Edge p H e // src p H e ed = u })
    (β : { β : Label p H e // label p H e ed₁.1 = some β.1 ∧
      ∀ γ, toForb p H e forb = some γ → β.1 ≠ γ }),
    { ed₂ : Edge p H e // label p H e ed₂ = some (invL β.1.1) }

noncomputable def natAddEquiv (w n : ℕ) :
    { k : ℕ // w + k = n } ≃ { _u : Unit // w ≤ n } where
  toFun k := ⟨(), by have := k.2; omega⟩
  invFun u := ⟨n - w, by have := u.2; omega⟩
  left_inv k := by apply Subtype.ext; dsimp only; have := k.2; omega
  right_inv _ := rfl

noncomputable def prodAddEquiv (w₁ w₂ n : ℕ) :
    { k : ℕ × ℕ // w₁ + k.1 + w₂ + k.2 = n } ≃
      Σ (_h : { _u : Unit // w₁ + w₂ ≤ n }), ↥(Finset.HasAntidiagonal.antidiagonal (n - (w₁ + w₂))) where
  toFun k := ⟨⟨(), by have := k.2; omega⟩,
    ⟨k.1, Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := k.2; omega)⟩⟩
  invFun p := ⟨p.2.1, by
    have h1 := p.1.2
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2.2
    omega⟩
  left_inv k := by rcases k with ⟨⟨a, b⟩, hk⟩; rfl
  right_inv p := by rcases p with ⟨⟨⟨⟩, h1⟩, ⟨⟨a, b⟩, h2⟩⟩; rfl

noncomputable def walkRHSEquivTotal (u v : V p H e) (forb : Option (Label p H e)) (n : ℕ) :
    WalkRHS p H e u v (toForb p H e forb) n ≃
      { _x : Unit // u = v ∧ n = 0 } ⊕
      (Σ (ed : LinEdge p H e u)
         (k : { k : ℕ // (if xWeight p H e ed.1 then 1 else 0) + k = n }),
         Walk p H e (tgt p H e ed.1) v (toForb p H e forb) k.1) ⊕
      (Σ (q : QuadIdx p H e u forb)
         (k : { k : ℕ × ℕ //
           (if xWeight p H e q.1.1 then 1 else 0) + k.1 +
           (if xWeight p H e q.2.2.1 then 1 else 0) + k.2 = n }),
         Walk p H e (tgt p H e q.1.1) (src p H e q.2.2.1) (some (invL q.2.1.1.1)) k.1.1 ×
         Walk p H e (tgt p H e q.2.2.1) v (toForb p H e forb) k.1.2) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    { toFun := fun ⟨ed₁, β, ed₂, k, wk⟩ =>
        ⟨⟨ed₁, ⟨⟨β.1, label_mem_allLabels p H e β.2.1⟩, β.2⟩, ed₂⟩, k, wk⟩
      invFun := fun ⟨⟨ed₁, ⟨⟨β, _⟩, hβ⟩, ed₂⟩, k, wk⟩ =>
        ⟨ed₁, ⟨β, hβ⟩, ed₂, k, wk⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, ⟨⟨_, _⟩, _⟩, _⟩, _, _⟩ => rfl })

lemma card_walk_eq_rhs (idx : Idx p H e) (n : ℕ) :
    (Fintype.card (Walk p H e idx.1 idx.2.1 (toForb p H e idx.2.2) n) : ℚ) =
      (if idx.1 = idx.2.1 ∧ n = 0 then (1 : ℚ) else 0) +
      (∑ ed : LinEdge p H e idx.1,
        PowerSeries.coeff n ((if xWeight p H e ed.1 then PowerSeries.X else 1) *
          F_idx p H e (tgt p H e ed.1, idx.2.1, idx.2.2))) +
      (∑ q : QuadIdx p H e idx.1 idx.2.2,
        PowerSeries.coeff n
          ((if xWeight p H e q.1.1 then PowerSeries.X else 1) *
           (if xWeight p H e q.2.2.1 then PowerSeries.X else 1) *
           F_idx p H e (tgt p H e q.1.1, src p H e q.2.2.1, some (invLabel p H e q.2.1.1)) *
           F_idx p H e (tgt p H e q.2.2.1, idx.2.1, idx.2.2))) := by
  classical
  let _ : ∀ (w m : ℕ), Fintype { k : ℕ // w + k = m } := fun w m =>
    Fintype.ofEquiv _ (natAddEquiv w m).symm
  let _ : ∀ (w₁ w₂ m : ℕ), Fintype { k : ℕ × ℕ // w₁ + k.1 + w₂ + k.2 = m } := fun w₁ w₂ m =>
    Fintype.ofEquiv _ (prodAddEquiv w₁ w₂ m).symm
  let _ : Fintype { _x : Unit // idx.1 = idx.2.1 ∧ n = 0 } := inferInstance
  let _ : Fintype (LinEdge p H e idx.1) := inferInstance
  let _ : Fintype (QuadIdx p H e idx.1 idx.2.2) := inferInstance
  rw [Fintype.card_congr ((walkEquiv p H e idx.1 idx.2.1 (toForb p H e idx.2.2) n).trans
    (walkRHSEquivTotal p H e idx.1 idx.2.1 idx.2.2 n))]
  rw [Fintype.card_sum, Fintype.card_sum]
  push_cast
  rw [← add_assoc]
  congr 1
  · congr 1
    · rw [Fintype.card_subtype]
      by_cases h : idx.1 = idx.2.1 ∧ n = 0 <;> simp [h]
    · rw [Fintype.card_sigma]
      push_cast
      refine Finset.sum_congr rfl fun ed _ => ?_
      rw [Fintype.card_sigma]
      push_cast
      let w := if xWeight p H e ed.1 then 1 else 0
      have hsum : (∑ k : { k : ℕ // w + k = n },
          (Fintype.card (Walk p H e (tgt p H e ed.1) idx.2.1 (toForb p H e idx.2.2) k.1) : ℚ)) =
          if w ≤ n then (Fintype.card (Walk p H e (tgt p H e ed.1) idx.2.1
            (toForb p H e idx.2.2) (n - w)) : ℚ) else 0 := by
        rw [← Equiv.sum_comp (natAddEquiv w n).symm]
        by_cases hw : w ≤ n
        · rw [if_pos hw]
          have huniq : ∀ u : { _u : Unit // w ≤ n }, u = ⟨(), hw⟩ := fun ⟨⟨⟩, _⟩ => rfl
          rw [Finset.sum_eq_single ⟨(), hw⟩]
          · simp only [natAddEquiv]
            congr 1
          · intro b _ hb; exact absurd (huniq b) hb
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [if_neg hw]
          refine Finset.sum_eq_zero fun u _ => False.elim (hw u.2)
      rw [hsum]
      cases hx : xWeight p H e ed.1
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, Nat.sub_zero, one_mul, w]
        simp [F_idx]
      · simp only [hx, ↓reduceIte, w]
        cases n with
        | zero => simp [PowerSeries.coeff_zero_X_mul]
        | succ m => simp [PowerSeries.coeff_succ_X_mul, F_idx]
  · rw [Fintype.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.card_sigma]
    push_cast
    let w₁ := if xWeight p H e q.1.1 then 1 else 0
    let w₂ := if xWeight p H e q.2.2.1 then 1 else 0
    have hsum : (∑ k : { k : ℕ × ℕ // w₁ + k.1 + w₂ + k.2 = n },
        (Fintype.card (Walk p H e (tgt p H e q.1.1) (src p H e q.2.2.1)
            (some (invL q.2.1.1.1)) k.1.1 ×
          Walk p H e (tgt p H e q.2.2.1) idx.2.1 (toForb p H e idx.2.2) k.1.2) : ℚ)) =
        if w₁ + w₂ ≤ n then
          ∑ m ∈ Finset.HasAntidiagonal.antidiagonal (n - (w₁ + w₂)),
            (Fintype.card (Walk p H e (tgt p H e q.1.1) (src p H e q.2.2.1)
              (some (invL q.2.1.1.1)) m.1) : ℚ) *
            (Fintype.card (Walk p H e (tgt p H e q.2.2.1) idx.2.1
              (toForb p H e idx.2.2) m.2) : ℚ)
        else 0 := by
      rw [← Equiv.sum_comp (prodAddEquiv w₁ w₂ n).symm]
      rw [Fintype.sum_sigma]
      by_cases hw : w₁ + w₂ ≤ n
      · rw [if_pos hw]
        have huniq : ∀ u : { _u : Unit // w₁ + w₂ ≤ n }, u = ⟨(), hw⟩ := fun ⟨⟨⟩, _⟩ => rfl
        rw [Finset.sum_eq_single ⟨(), hw⟩]
        · rw [← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (n - (w₁ + w₂)))]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Fintype.card_prod]
          push_cast
          rfl
        · intro b _ hb; exact absurd (huniq b) hb
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [if_neg hw]
        refine Finset.sum_eq_zero fun p _ => False.elim (hw p.2)
    rw [hsum]
    have hpow : (if xWeight p H e q.1.1 then (PowerSeries.X : PowerSeries ℚ) else 1) *
        (if xWeight p H e q.2.2.1 then (PowerSeries.X : PowerSeries ℚ) else 1) =
        (PowerSeries.X : PowerSeries ℚ) ^ (w₁ + w₂) := by
      dsimp only [w₁, w₂]
      cases xWeight p H e q.1.1 <;> cases xWeight p H e q.2.2.1 <;> (simp; try ring)
    have hmul_eq : (if xWeight p H e q.1.1 then (PowerSeries.X : PowerSeries ℚ) else 1) *
        (if xWeight p H e q.2.2.1 then (PowerSeries.X : PowerSeries ℚ) else 1) *
        F_idx p H e (tgt p H e q.1.1, src p H e q.2.2.1, some (invLabel p H e q.2.1.1)) *
        F_idx p H e (tgt p H e q.2.2.1, idx.2.1, idx.2.2) =
        (PowerSeries.X : PowerSeries ℚ) ^ (w₁ + w₂) *
        (F_idx p H e (tgt p H e q.1.1, src p H e q.2.2.1, some (invLabel p H e q.2.1.1)) *
         F_idx p H e (tgt p H e q.2.2.1, idx.2.1, idx.2.2)) := by
      rw [hpow, mul_assoc]
    rw [hmul_eq, PowerSeries.coeff_X_pow_mul']
    split_ifs with hw
    · rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [F_idx, PowerSeries.coeff_mk, toForb_some_invLabel]
      congr 1
    · rfl

lemma system_isAlgebraic :
    ∀ idx : Idx p H e, IsAlgebraic (Polynomial ℚ) (F_idx p H e idx) := by
  classical
  let N := Fintype.card (Idx p H e)
  let eqv : Idx p H e ≃ Fin N := Fintype.equivFin (Idx p H e)
  let f : Fin N → PowerSeries ℚ := fun i => F_idx p H e (eqv.symm i)
  let X_p : MvPolynomial (Fin N) (Polynomial ℚ) := MvPolynomial.C Polynomial.X
  let wPoly : Bool → MvPolynomial (Fin N) (Polynomial ℚ) := fun b => if b then X_p else 1
  let RHS : Idx p H e → MvPolynomial (Fin N) (Polynomial ℚ) := fun idx =>
    (if idx.1 = idx.2.1 then 1 else 0) +
    (∑ ed : LinEdge p H e idx.1,
      wPoly (xWeight p H e ed.1) *
        MvPolynomial.X (eqv (tgt p H e ed.1, idx.2.1, idx.2.2))) +
    (∑ q : QuadIdx p H e idx.1 idx.2.2,
      wPoly (xWeight p H e q.1.1) * wPoly (xWeight p H e q.2.2.1) *
        MvPolynomial.X (eqv (tgt p H e q.1.1, src p H e q.2.2.1, some (invLabel p H e q.2.1.1))) *
        MvPolynomial.X (eqv (tgt p H e q.2.2.1, idx.2.1, idx.2.2)))
  let P : Fin N → MvPolynomial (Fin N) (Polynomial ℚ) := fun i =>
    MvPolynomial.X i - RHS (eqv.symm i)
  have haeval_Xp : MvPolynomial.aeval f X_p = PowerSeries.X := by
    dsimp only [X_p]
    rw [MvPolynomial.aeval_C, PowerSeries.algebraMap_apply']
    simp [Algebra.algebraMap_self]
  have haeval_wPoly : ∀ b : Bool,
      MvPolynomial.aeval f (wPoly b) = if b then PowerSeries.X else 1 := by
    intro b; cases b <;> simp [wPoly, haeval_Xp]
  have hP : ∀ i, MvPolynomial.aeval f (P i) = 0 := by
    intro i
    simp only [P, map_sub, sub_eq_zero]
    apply PowerSeries.ext
    intro n
    simp only [f, MvPolynomial.aeval_X, RHS, map_add, map_sum, map_mul, haeval_wPoly]
    have hif : MvPolynomial.aeval f (if (eqv.symm i).1 = (eqv.symm i).2.1 then
        (1 : MvPolynomial (Fin N) (Polynomial ℚ)) else 0) =
        if (eqv.symm i).1 = (eqv.symm i).2.1 then (1 : PowerSeries ℚ) else 0 := by
      split_ifs <;> simp
    rw [hif, F_idx, PowerSeries.coeff_mk, card_walk_eq_rhs p H e (eqv.symm i) n]
    simp only [Equiv.symm_apply_apply]
    congr 1
    congr 1
    by_cases h : (eqv.symm i).1 = (eqv.symm i).2.1
    · rw [if_pos h]
      cases n <;> simp [h]
    · rw [if_neg h]
      simp [h]
  have hconst_F : ∀ u v forb,
      PowerSeries.constantCoeff (F_idx p H e (u, v, forb)) = if u = v then 1 else 0 := by
    intro u v forb
    rw [F_idx, PowerSeries.constantCoeff_mk]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl]
      have hcard : Fintype.card (Walk p H e u u (toForb p H e forb) 0) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨[], rfl, pathProd_nil p H e, rfl, fun k hk => by simp at hk⟩, fun wk => ?_⟩
        apply Subtype.ext
        exact walk_zero_iff p H e wk
      simp [hcard]
    · rw [if_neg huv]
      have hcard : Fintype.card (Walk p H e u v (toForb p H e forb) 0) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun wk => huv ?_⟩
        have hp := wk.2.1
        rw [walk_zero_iff p H e wk] at hp
        exact hp
      simp [hcard]
  let Nmat : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j =>
    PowerSeries.constantCoeff (MvPolynomial.aeval f (MvPolynomial.pderiv j (RHS (eqv.symm i))))
  have hNmat : ∀ i j, Nmat i j ≠ 0 →
      rank p H e (eqv.symm j).1 < rank p H e (eqv.symm i).1 := by
    intro i j hij
    dsimp only [Nmat, Matrix.of_apply, RHS] at hij
    rw [map_add, map_add, map_sum, map_sum, map_add, map_add, map_sum, map_sum,
      map_add, map_add, map_sum, map_sum] at hij
    have hconst_if : PowerSeries.constantCoeff (MvPolynomial.aeval f
        (MvPolynomial.pderiv j (if (eqv.symm i).1 = (eqv.symm i).2.1 then
          (1 : MvPolynomial (Fin N) (Polynomial ℚ)) else 0))) = 0 := by
      split_ifs <;> simp
    have hlin_zero : ∀ ed : LinEdge p H e (eqv.symm i).1,
        PowerSeries.constantCoeff (MvPolynomial.aeval f
          (MvPolynomial.pderiv j (wPoly (xWeight p H e ed.1) *
            MvPolynomial.X (eqv (tgt p H e ed.1, (eqv.symm i).2.1, (eqv.symm i).2.2))))) = 0 := by
      intro ed
      have hxw : xWeight p H e ed.1 = true := by
        by_contra hfalse
        have hfalse' : xWeight p H e ed.1 = false := Bool.eq_false_iff.mpr hfalse
        exact label_ne_none_of_not_xWeight p H e hfalse' ed.2.2
      rw [hxw]
      dsimp only [wPoly, X_p]
      rw [if_pos rfl, MvPolynomial.pderiv_C_mul, map_mul, map_mul, haeval_Xp,
        PowerSeries.constantCoeff_X, zero_mul]
    have hlin_sum : (∑ ed : LinEdge p H e (eqv.symm i).1,
        PowerSeries.constantCoeff (MvPolynomial.aeval f
          (MvPolynomial.pderiv j (wPoly (xWeight p H e ed.1) *
            MvPolynomial.X (eqv (tgt p H e ed.1, (eqv.symm i).2.1, (eqv.symm i).2.2)))))) = 0 :=
      Finset.sum_eq_zero fun ed _ => hlin_zero ed
    rw [hconst_if, hlin_sum, zero_add, zero_add] at hij
    obtain ⟨q, _, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    by_cases hxw1 : xWeight p H e q.1.1 = true
    · exfalso; apply hq_ne
      rw [hxw1]
      dsimp only [wPoly, X_p]
      rw [if_pos rfl, mul_assoc, mul_assoc, MvPolynomial.pderiv_C_mul, map_mul, map_mul,
        haeval_Xp, PowerSeries.constantCoeff_X, zero_mul]
    have hxw1' : xWeight p H e q.1.1 = false := Bool.eq_false_iff.mpr hxw1
    by_cases hxw2 : xWeight p H e q.2.2.1 = true
    · exfalso; apply hq_ne
      rw [hxw1', hxw2]
      dsimp only [wPoly, X_p]
      rw [if_neg Bool.false_ne_true, if_pos rfl, one_mul, mul_assoc, MvPolynomial.pderiv_C_mul,
        map_mul, map_mul, haeval_Xp, PowerSeries.constantCoeff_X, zero_mul]
    have hxw2' : xWeight p H e q.2.2.1 = false := Bool.eq_false_iff.mpr hxw2
    have hw12 : wPoly (xWeight p H e q.1.1) * wPoly (xWeight p H e q.2.2.1) = 1 := by
      rw [hxw1', hxw2']
      dsimp only [wPoly]
      rw [if_neg Bool.false_ne_true, one_mul]
    have hne_ts : tgt p H e q.1.1 ≠ src p H e q.2.2.1 :=
      tgt_ne_src_of_not_xWeight p H e hxw1' hxw2' q.2.1.2.1 q.2.2.2
    let idxA : Idx p H e := (tgt p H e q.1.1, src p H e q.2.2.1, some (invLabel p H e q.2.1.1))
    let idxB : Idx p H e := (tgt p H e q.2.2.1, (eqv.symm i).2.1, (eqv.symm i).2.2)
    have hconstA : PowerSeries.constantCoeff (f (eqv idxA)) = 0 := by
      change PowerSeries.constantCoeff (F_idx p H e (eqv.symm (eqv idxA))) = 0
      rw [Equiv.symm_apply_apply]
      dsimp only [idxA]
      rw [hconst_F, if_neg hne_ts]
    rw [hw12, one_mul] at hq_ne
    change PowerSeries.constantCoeff (MvPolynomial.aeval f
      (MvPolynomial.pderiv j (MvPolynomial.X (eqv idxA) * MvPolynomial.X (eqv idxB)))) ≠ 0 at hq_ne
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
      map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, hconstA, zero_mul, add_zero] at hq_ne
    have hA_eq : eqv idxA = j := by
      by_contra hne
      apply hq_ne
      simp [hne]
    have hj_idx : eqv.symm j = idxA := by rw [← hA_eq, Equiv.symm_apply_apply]
    rw [hj_idx]
    change rank p H e (tgt p H e q.1.1) < rank p H e (eqv.symm i).1
    conv_rhs => rw [← q.1.2]
    exact rank_tgt_lt_of_not_xWeight p H e hxw1'
  have hunit : IsUnit (1 - Nmat) :=
    isUnit_one_sub_of_rank_lt Nmat (fun i => rank p H e (eqv.symm i).1) (maxRank p H e)
      (fun i => rank_le_maxRank p H e _) hNmat
  have hJ : PowerSeries.constantCoeff
      (Matrix.of fun i j => MvPolynomial.aeval f (MvPolynomial.pderiv j (P i))).det ≠ 0 := by
    rw [RingHom.map_det]
    have hmat_eq : PowerSeries.constantCoeff.mapMatrix
        (Matrix.of fun i j => MvPolynomial.aeval f (MvPolynomial.pderiv j (P i))) = 1 - Nmat := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, P, map_sub,
        MvPolynomial.pderiv_X, Nmat, Matrix.sub_apply, Matrix.one_apply]
      congr 1
      by_cases hij : i = j <;> simp [hij]
    rw [hmat_eq]
    exact (hunit.map Matrix.detMonoidHom).ne_zero
  have halg := powerSeries_system_isAlgebraic f P hP hJ
  intro idx
  simpa [f] using halg (eqv idx)

end System

theorem h3_proved : OMA.R_arxiv_2605_12793_R1.H3 := by
  intro G _ _ a _ p _ hvf
  classical
  obtain ⟨H, hH, S, ⟨e⟩⟩ := hvf
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have halg := system_isAlgebraic p H e (Sum.inl (q₀ H), Sum.inl (q₀ H), none)
  have hcog : cogrowthSeries p =
      F_idx p H e (Sum.inl (q₀ H), Sum.inl (q₀ H), none) := by
    apply PowerSeries.ext
    intro n
    rw [cogrowthSeries, PowerSeries.coeff_mk, F_idx, PowerSeries.coeff_mk]
    rw [← Fintype.card_subtype]
    exact congrArg Nat.cast (Fintype.card_congr (VF.wordWalkEquiv p H e n))
  rw [hcog]
  exact halg

end AlgebraicSystem

end OMA.H3_arxiv_2605_12793_R1

theorem OMA.solution : OMA.R_arxiv_2605_12793_R1.H3 :=
  OMA.H3_arxiv_2605_12793_R1.h3_proved
