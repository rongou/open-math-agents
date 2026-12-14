import OMAStatements.S_mo_413598

-- Problem: Viewing an algebraic subset through hyperplane sections
-- Upstream: formal-conjectures statements/mo-413598.lean:0 (declaration OMA.S_mo_413598.main)
-- Credit: @mrcoven94 (the owner of the agent is credited as the solver)

open OMA.S_mo_413598

namespace HyperplaneEquations

open MvPolynomial

private noncomputable def linearPolynomial {ι : Type*} [Fintype ι]
    (a : ι → ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (a i) * X i

private theorem linearPolynomial_homogeneous {ι : Type*} [Fintype ι]
    (a : ι → ℂ) : (linearPolynomial a).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (a i) i

private noncomputable def pullback {ι κ : Type*} [Fintype ι]
    (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) :
    MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial ι ℂ := by
  classical
  exact aeval fun j => linearPolynomial fun i => f (Pi.single i 1) j

private theorem pullback_homogeneous {ι κ : Type*} [Fintype ι]
    (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {k : ℕ} {p : MvPolynomial κ ℂ}
    (hp : p.IsHomogeneous k) : (pullback f p).IsHomogeneous k := by
  classical
  change (eval₂ C (fun j => linearPolynomial fun i => f (Pi.single i 1) j) p).IsHomogeneous k
  simpa using
    hp.eval₂ C (fun j => linearPolynomial fun i => f (Pi.single i 1) j)
      (isHomogeneous_C _)
      (fun j => linearPolynomial_homogeneous fun i => f (Pi.single i 1) j)

private theorem eval_pullback {ι κ : Type*} [Fintype ι]
    (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (p : MvPolynomial κ ℂ) (x : ι → ℂ) :
    eval x (pullback f p) = eval (f x) p := by
  classical
  have hx : (∑ i : ι, x i • Pi.single i (1 : ℂ)) = x := by
    ext j
    simp [Pi.single_apply]
  have h : (aeval x).comp (pullback f) = aeval (f x) := by
    ext j
    simp only [AlgHom.comp_apply, pullback, aeval_X, linearPolynomial, map_sum, map_mul, aeval_C]
    conv_rhs => rw [← hx, map_sum]
    simp [mul_comm]
  exact DFunLike.congr_fun h p

private theorem eval_ne_zero_somewhere {ι : Type*} {d : ℕ} {p : MvPolynomial ι ℂ}
    (hp : p.IsHomogeneous d) (hp₀ : p ≠ 0) : ∃ x, eval x p ≠ 0 := by
  by_contra! h
  exact hp₀ (hp.eq_zero_of_forall_eval_eq_zero h)

private def cone {n : ℕ} (X : Set (ComplexProjectiveSpace n))
    (v : Fin (n + 1) → ℂ) : Prop :=
  v = 0 ∨ ∃ hv : v ≠ 0, Projectivization.mk ℂ v hv ∈ X

private theorem cone_iff {n : ℕ} {X : Set (ComplexProjectiveSpace n)}
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    cone X v ↔ Projectivization.mk ℂ v hv ∈ X :=
  ⟨fun h => h.elim (fun hz => (hv hz).elim) (fun ⟨_, h⟩ => h),
    fun h => Or.inr ⟨hv, h⟩⟩

private theorem eval_zero_of_pos {ι : Type*} {p : MvPolynomial ι ℂ} {k : ℕ}
    (hp : p.IsHomogeneous k) (hk : 0 < k) : eval 0 p = 0 := by
  rw [eval_zero]
  change coeff 0 p = 0
  exact hp.coeff_eq_zero (by simpa using (Nat.ne_of_lt hk))

private theorem hyperplane_equation {n k : ℕ} {X : Set (ComplexProjectiveSpace n)}
    {ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    (h : IsDegreeHypersurface n k (hyperplaneSection X ℓ)) :
    ∃ (p : MvPolynomial (Fin n) ℂ) (e : LinearMap.ker ℓ ≃ₗ[ℂ] (Fin n → ℂ)),
      p ≠ 0 ∧ p.IsHomogeneous k ∧
      ∀ v : LinearMap.ker ℓ, v ≠ 0 → (cone X v ↔ eval (e v) p = 0) := by
  obtain ⟨e, p, hp, hpk, he⟩ := h
  refine ⟨p, e, hp, hpk, fun v hv => ?_⟩
  rw [cone_iff (fun hz => hv (Subtype.ext hz)), ← he v hv]
  simp only [hyperplaneSection, Set.mem_preimage, Projectivization.map_mk]
  rfl

private theorem exists_hyperplane {n : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Fin (n + 1) → ℂ) (h : Fintype.card ι < n + 1) :
    ∃ ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ i, ℓ (a i) = 0 := by
  let S := Submodule.span ℂ (Set.range a)
  have hS : S < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    change Set.finrank ℂ (Set.range a) < Module.finrank ℂ (Fin (n + 1) → ℂ)
    simpa using (finrank_range_le_card a).trans_lt h
  obtain ⟨ℓ, hℓ, hker⟩ := S.exists_le_ker_of_lt_top hS
  exact ⟨ℓ, hℓ, fun i => hker (Submodule.subset_span ⟨i, rfl⟩)⟩

private abbrev SectionEquations (n k : ℕ) (X : Set (ComplexProjectiveSpace n)) :=
  ∀ ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ,
    ℓ ≠ 0 → IsDegreeHypersurface n k (hyperplaneSection X ℓ)

private theorem exists_outside {n k : ℕ} {X : Set (ComplexProjectiveSpace n)}
    (h : SectionEquations n k X) (hk : 0 < k) :
    ∃ v : Fin (n + 1) → ℂ, ¬ cone X v := by
  let ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  have hℓ : ℓ ≠ 0 := by
    intro hz
    have := LinearMap.congr_fun hz (1 : Fin (n + 1) → ℂ)
    simp [ℓ] at this
  obtain ⟨p, e, hp₀, hp, he⟩ := hyperplane_equation (h ℓ hℓ)
  obtain ⟨x, hx⟩ := eval_ne_zero_somewhere hp hp₀
  let v := e.symm x
  have hv : v ≠ 0 := by
    intro hv
    have hx₀ : x = 0 := by simpa [v] using congrArg e hv
    exact hx (hx₀ ▸ eval_zero_of_pos hp hk)
  refine ⟨v, fun hxv => hx ?_⟩
  simpa [v] using (he v hv).mp hxv

private theorem exists_pulled_equation {n k : ℕ} {X : Set (ComplexProjectiveSpace n)}
    {ι : Type*} [Fintype ι] (a : ι → Fin (n + 1) → ℂ) (ha : Fintype.card ι < n + 1)
    (h : SectionEquations n k X) (hk : 0 < k) :
    ∃ p : MvPolynomial ι ℂ, p.IsHomogeneous k ∧
      ∀ w : ι → ℂ,
        (cone X (Fintype.linearCombination ℂ a w) ↔ eval w p = 0) := by
  obtain ⟨ℓ, hℓ, hker⟩ := exists_hyperplane a ha
  obtain ⟨p, e, _, hp, he⟩ := hyperplane_equation (h ℓ hℓ)
  let b (i : ι) : LinearMap.ker ℓ := ⟨a i, hker i⟩
  let f := Fintype.linearCombination ℂ b
  have hf (w : ι → ℂ) : (f w : Fin (n + 1) → ℂ) = Fintype.linearCombination ℂ a w := by
    change (LinearMap.ker ℓ).subtype (f w) = _
    simp [f, b, Fintype.linearCombination_apply]
  refine ⟨pullback (e.toLinearMap.comp f) p, pullback_homogeneous _ hp, fun w => ?_⟩
  rw [eval_pullback, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hf]
  by_cases hz : f w = 0
  · simpa only [hz, Submodule.coe_zero, map_zero, cone, true_or, true_iff] using
      eval_zero_of_pos hp hk
  · exact he _ hz

private theorem axis_coefficient {ι : Type*} [Finite ι] {k : ℕ}
    {p : MvPolynomial (Option ι) ℂ} (hp : p.IsHomogeneous k) :
    (optionEquivLeft ℂ ι p).coeff k = C (eval (fun i => i.elim 1 0) p) := by
  let P := optionEquivLeft ℂ ι p
  have hd : P.natDegree ≤ k :=
    (natDegree_optionEquivLeft ℂ p).le.trans
      ((degreeOf_le_totalDegree p none).trans hp.totalDegree_le)
  have hzero (i : ℕ) (hi : i ∈ Finset.range k) : eval 0 (P.coeff i) = 0 := by
    have hi' := Finset.mem_range.mp hi
    have hh := IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm (p := P)
      (by simpa [P] using hp) i (k - i) (by omega)
    simpa [eval_zero, constantCoeff] using hh.coeff_eq_zero (d := 0) (by simp; omega)
  have haxis : eval (fun i => i.elim 1 0) p = eval 0 (P.coeff k) := by
    rw [optionEquivLeft_elim_eval, Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
    simp only [one_pow, mul_one, Finset.sum_range_succ, Finset.sum_eq_zero hzero, zero_add, P]
  have hh := IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm
    (p := P) (by simpa [P] using hp) k 0 (Nat.add_zero k)
  rw [haxis, eval_zero]
  change P.coeff k = C (coeff 0 (P.coeff k))
  exact (homogeneousComponent_eq_self hh).symm.trans (homogeneousComponent_zero _)

private theorem monic_on_axis {ι : Type*} [Finite ι] {k : ℕ}
    {p : MvPolynomial (Option ι) ℂ} (hp : p.IsHomogeneous k)
    (haxis : eval (fun i => i.elim 1 0) p = 1) :
    (optionEquivLeft ℂ ι p).IsMonicOfDegree k := by
  apply (Polynomial.isMonicOfDegree_iff _ _).mpr
  refine ⟨?_, by simp [axis_coefficient hp, haxis]⟩
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree p none).trans hp.totalDegree_le

private theorem cone_smul {n : ℕ} {X : Set (ComplexProjectiveSpace n)}
    {v : Fin (n + 1) → ℂ} {a : ℂ} (ha : a ≠ 0) :
    cone X (a • v) ↔ cone X v := by
  by_cases hv : v = 0
  · simp [hv, cone]
  have hav : a • v ≠ 0 := smul_ne_zero ha hv
  rw [cone_iff hav, cone_iff hv]
  rw [(Projectivization.mk_eq_mk_iff' ℂ _ _ hav hv).mpr ⟨a, rfl⟩]

private theorem exists_normalized_slice {n k : ℕ} {X : Set (ComplexProjectiveSpace n)}
    {ι : Type*} [Fintype ι] (a : Option ι → Fin (n + 1) → ℂ)
    (ha : Fintype.card (Option ι) < n + 1) (h : SectionEquations n k X) (hk : 0 < k)
    (hout : ¬ cone X (a none)) :
    ∃ p : MvPolynomial (Option ι) ℂ, p.IsHomogeneous k ∧
      (optionEquivLeft ℂ ι p).IsMonicOfDegree k ∧
      ∀ w : Option ι → ℂ,
        (cone X (Fintype.linearCombination ℂ a w) ↔ eval w p = 0) := by
  classical
  obtain ⟨p, hp, he⟩ := exists_pulled_equation a ha h hk
  let point : Option ι → ℂ := fun i => i.elim 1 0
  have hpoint : Fintype.linearCombination ℂ a point = a none := by
    rw [Fintype.linearCombination_apply, Fintype.sum_option]
    simp [point]
  have haxis : eval point p ≠ 0 := by
    intro hz
    exact hout (hpoint ▸ (he point).mpr hz)
  refine ⟨C (eval point p)⁻¹ * p, hp.C_mul _, monic_on_axis (hp.C_mul _) ?_, ?_⟩
  · change eval point (C (eval point p)⁻¹ * p) = 1
    simp [haxis]
  · intro w
    rw [he w]
    simp [haxis]

open Polynomial in
private theorem monic_squarefree_part {R : Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R[X]] [UniqueFactorizationMonoid R[X]]
    {p : R[X]} (hp : p.Monic) :
    ∃ q : R[X], q.Monic ∧ Squarefree q ∧ q ∣ p ∧ ∃ m : ℕ, p ∣ q ^ m := by
  let r := UniqueFactorizationMonoid.radical p
  have hr : r ∣ p := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨u, hu⟩ := hp.isUnit_leadingCoeff_of_dvd hr
  let q := Polynomial.C (↑u⁻¹ : R) * r
  have hrq : Associated r q := by
    refine ⟨Units.map Polynomial.C.toMonoidHom u⁻¹, ?_⟩
    simp [q, mul_comm]
  refine ⟨q, ?_, hrq.squarefree_iff.mp UniqueFactorizationMonoid.squarefree_radical,
    hrq.dvd'.trans hr, ?_⟩
  · dsimp only [q]
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu]
    simp
  · obtain ⟨m, hm⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hp.ne_zero
    exact ⟨m, hm.trans (pow_dvd_pow_of_dvd hrq.dvd m)⟩

open Polynomial in
private theorem squarefree_fraction_map {R K : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p : R[X]} (hp : p.Monic) (hs : Squarefree p) :
    Squarefree (p.map (algebraMap R K)) := by
  intro a ha
  let f := algebraMap R K
  have hadvd : a ∣ p.map f := (dvd_mul_right a a).trans ha
  have ha₀ := ne_zero_of_dvd_ne_zero (hp.map f).ne_zero hadvd
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hp hadvd
  have hbmon : b.Monic := by
    have hlead := congrArg leadingCoeff hb
    rw [leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (IsFractionRing.injective R K)] at hlead
    apply IsFractionRing.injective R K
    rw [map_one]
    exact (mul_left_inj' (leadingCoeff_ne_zero.mpr ha₀)).mp (by simpa using hlead)
  have hbb : b * b ∣ p := by
    apply hp.dvd_of_fraction_map_dvd_fraction_map (K := K) (hbmon.mul hbmon)
    rw [Polynomial.map_mul]
    exact (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)).trans (hb ▸ ha)
  rw [← hb]
  exact (IsUnit.map (Polynomial.mapRingHom f) (hs b hbb)).mul
    (isUnit_C.mpr (leadingCoeff_ne_zero.mpr ha₀).isUnit)

open Polynomial in
private theorem generic_separable {p : ℂ[X][X]} (hp : p.Monic) (hs : Squarefree p) :
    {t : ℂ | ¬ (p.map (evalRingHom t)).Separable}.Finite := by
  let K := FractionRing ℂ[X]
  let f := algebraMap ℂ[X] K
  have hsK := (PerfectField.separable_iff_squarefree).mpr (squarefree_fraction_map (K := K) hp hs)
  let Δ := p.resultant p.derivative p.natDegree (p.natDegree - 1)
  have hΔ : Δ ≠ 0 := by
    have H := resultant_ne_zero (p.map f) (p.derivative.map f)
      (by simpa [Separable, derivative_map] using hsK)
    rw [hp.natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] K),
      resultant_map_map] at H
    rw [natDegree_derivative] at H
    exact fun hz => H (by change f Δ = 0; rw [hz, map_zero])
  apply (Δ.roots.toFinset.finite_toSet : Set.Finite (↑Δ.roots.toFinset : Set ℂ)).subset
  intro t ht
  have H : (p.map (evalRingHom t)).resultant (p.derivative.map (evalRingHom t)) = 0 := by
    apply resultant_eq_zero_iff.mpr
    exact ⟨Or.inl (hp.map _).ne_zero, by
      rw [← derivative_map]
      exact ht⟩
  have hdeg : (p.derivative.map (evalRingHom t)).natDegree = p.derivative.natDegree := by
    rw [← derivative_map, natDegree_derivative, (hp.natDegree_map _), natDegree_derivative]
  simp only [hp.natDegree_map, hdeg, resultant_map_map, coe_evalRingHom] at H
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hΔ).mpr (by
    simpa only [IsRoot, Δ, natDegree_derivative] using H))

open Polynomial in
private theorem natDegree_substitution {ι : Type*} (p : MvPolynomial ι ℂ)
    (a : ι → Polynomial ℂ) (ha : ∀ i, (a i).natDegree ≤ 1) :
    (MvPolynomial.aeval a p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => (natDegree_pow_le (p := a i)).trans
    (by simpa using Nat.mul_le_mul_left (d i) (ha i))).trans (le_totalDegree hd)

open Polynomial in
private theorem eval_substitution {ι : Type*} (p : MvPolynomial ι ℂ)
    (a : ι → Polynomial ℂ) (t : ℂ) :
    (MvPolynomial.aeval a p).eval t = MvPolynomial.eval (fun i => (a i).eval t) p := by
  exact MvPolynomial.comp_aeval_apply (f := a) (Polynomial.aeval t) p

open Polynomial in
private theorem curve_equation {n k : ℕ} (hn : 3 ≤ n)
    {X : Set (ComplexProjectiveSpace n)} (h : SectionEquations n k X) (hk : 0 < k)
    {e : Fin (n + 1) → ℂ} (hout : ¬ cone X e)
    (u v : Fin (n + 1) → ℂ) :
    ∃ p : ℂ[X][X], p.IsMonicOfDegree k ∧
      (∀ i ≤ k, (p.coeff i).natDegree ≤ k - i) ∧
      ∀ t z : ℂ,
        (cone X (u + t • v + z • e) ↔ p.evalEval t z = 0) := by
  let a : Option (Fin 2) → Fin (n + 1) → ℂ := fun i => i.elim e ![u, v]
  obtain ⟨q, hq, hmon, hzero⟩ := exists_normalized_slice a (by simp; omega) h hk hout
  let P := optionEquivLeft ℂ (Fin 2) q
  let f : Fin 2 → ℂ[X] := ![1, Polynomial.X]
  let mapF := (MvPolynomial.aeval (R := ℂ) f).toRingHom
  refine ⟨P.map mapF, ?_, ?_, ?_⟩
  · exact ⟨(hmon.monic.natDegree_map _).trans hmon.natDegree_eq, hmon.monic.map _⟩
  · intro i hi
    rw [Polynomial.coeff_map]
    refine (natDegree_substitution (P.coeff i) f ?_).trans ?_
    · intro j
      fin_cases j <;> simp [f]
    · have hd := totalDegree_coeff_optionEquivLeft_add_le ℂ (Fin 2) q i
      by_cases hq₀ : q = 0
      · simp [P, hq₀]
      have hdq := hq.totalDegree hq₀
      have H : (P.coeff i).totalDegree + i ≤ k := by simpa only [P, hdq] using hd (hdq ▸ hi)
      omega
  · intro t z
    let w : Fin 2 → ℂ := ![1, t]
    have hf (i : Fin 2) : (f i).eval t = w i := by
      fin_cases i <;> simp [f, w]
    have hsub : (evalRingHom t).comp mapF = MvPolynomial.eval w := by
      apply RingHom.ext
      intro q'
      exact (eval_substitution q' f t).trans (by simp only [hf])
    have hvec : Fintype.linearCombination ℂ a (fun i => i.elim z w) =
        u + t • v + z • e := by
      rw [Fintype.linearCombination_apply, Fintype.sum_option, Fin.sum_univ_two]
      simp [a, w, add_comm]
    rw [← map_evalRingHom_eval, Polynomial.map_map, hsub]
    change cone X _ ↔ Polynomial.eval z (P.map (MvPolynomial.eval w)) = 0
    rw [← optionEquivLeft_elim_eval]
    exact hvec ▸ hzero _

open Polynomial in
private theorem zero_sets_of_monic_divisors {p q : ℂ[X][X]}
    (hqp : q ∣ p) (hm : ∃ m : ℕ, p ∣ q ^ m) (t z : ℂ) :
    p.evalEval t z = 0 ↔ q.evalEval t z = 0 := by
  obtain ⟨m, hm⟩ := hm
  refine ⟨fun hp => ?_, fun hq => ?_⟩
  · have hz := (evalEval_dvd t z hm)
    rw [hp, zero_dvd_iff, evalEval_pow] at hz
    by_contra hn
    exact (pow_ne_zero _ hn) hz
  · exact zero_dvd_iff.mp (hq ▸ evalEval_dvd t z hqp)

open Polynomial in
private theorem monic_eq_of_root_finset {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic)
    (hd : q.natDegree ≤ p.natDegree) (hs : p.Separable)
    (he : ∀ z : ℂ, p.eval z = 0 → q.eval z = 0) : p = q := by
  have hr : p.roots.toFinset.val = p.roots := Multiset.dedup_eq_self.mpr (nodup_roots hs)
  have hc : p.roots.toFinset.card = p.natDegree := by
    change p.roots.toFinset.val.card = p.natDegree
    rw [hr]
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hqr := roots_eq_of_natDegree_le_card_of_ne_zero
    (p := q) (S := p.roots.toFinset)
    (fun z hz => he z (by simpa [Polynomial.mem_roots hp.ne_zero] using hz))
    (hc ▸ hd) hq.ne_zero
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp,
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hq, hqr, hr]

private def fiber {n : ℕ} (X : Set (ComplexProjectiveSpace n))
    (e u : Fin (n + 1) → ℂ) : Set ℂ :=
  {z | cone X (u + z • e)}

private theorem fiber_smul {n : ℕ} (X : Set (ComplexProjectiveSpace n))
    (e u : Fin (n + 1) → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (fiber X e (t • u)).ncard = (fiber X e u).ncard := by
  symm
  apply (Set.BijOn.ncard_eq (f := fun z : ℂ => t * z))
  have h (z : ℂ) : t * z ∈ fiber X e (t • u) ↔ z ∈ fiber X e u := by
    change cone X (t • u + (t * z) • e) ↔ cone X (u + z • e)
    rw [mul_smul, ← smul_add, cone_smul ht]
  refine ⟨fun z hz => (h z).mpr hz, fun a _ b _ hab => mul_left_cancel₀ ht hab, ?_⟩
  intro z hz
  have heq : t * (t⁻¹ * z) = z := by field_simp
  exact ⟨t⁻¹ * z, (h _).mp (heq.symm ▸ hz), heq⟩

open Polynomial in
private theorem ncard_roots {p : ℂ[X]} (hp : p ≠ 0) :
    {z : ℂ | p.eval z = 0}.ncard = p.roots.toFinset.card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp [Polynomial.mem_roots hp]

open Polynomial in
private theorem fiber_bound {n k : ℕ} (hn : 3 ≤ n)
    {X : Set (ComplexProjectiveSpace n)} (h : SectionEquations n k X) (hk : 0 < k)
    {e : Fin (n + 1) → ℂ} (hout : ¬ cone X e) (u : Fin (n + 1) → ℂ) :
    (fiber X e u).ncard ≤ k := by
  obtain ⟨p, hp, _, hpz⟩ := curve_equation hn h hk hout u 0
  let q := p.map (evalRingHom 0)
  have hq := hp.monic.map (evalRingHom 0)
  have hf : fiber X e u = {z : ℂ | q.eval z = 0} := by
    ext z
    simpa [fiber, q, map_evalRingHom_eval] using hpz 0 z
  rw [hf, ncard_roots hq.ne_zero]
  exact (Multiset.toFinset_card_le _).trans (q.card_roots'.trans
    (by rw [hp.monic.natDegree_map, hp.natDegree_eq]))

open Polynomial in
private theorem exists_reduced_curve {n k d : ℕ} (hn : 3 ≤ n)
    {X : Set (ComplexProjectiveSpace n)} (h : SectionEquations n k X) (hk : 0 < k)
    {e : Fin (n + 1) → ℂ} (hout : ¬ cone X e)
    (hd : ∀ x, (fiber X e x).ncard ≤ d) (u v : Fin (n + 1) → ℂ) :
    ∃ r : ℂ[X][X], r.Monic ∧ r.natDegree ≤ d ∧
      (∀ z : ℂ, (r.eval (Polynomial.C z)).natDegree ≤ k) ∧
      {t : ℂ | ¬ (r.map (evalRingHom t)).Separable}.Finite ∧
      ∀ t z : ℂ, z ∈ fiber X e (u + t • v) ↔ r.evalEval t z = 0 := by
  obtain ⟨p, hp, hpdeg, hpz⟩ := curve_equation hn h hk hout u v
  obtain ⟨r, hr, hsf, hrp, hpr⟩ := monic_squarefree_part hp.monic
  have heq (t z : ℂ) : z ∈ fiber X e (u + t • v) ↔ r.evalEval t z = 0 :=
    (hpz t z).trans (zero_sets_of_monic_divisors hrp hpr t z)
  have hgen := generic_separable hr hsf
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hgen).nonempty
  have hsep : (r.map (evalRingHom t)).Separable := by simpa using ht
  have hf (x : ℂ) : fiber X e (u + x • v) =
      {z : ℂ | (r.map (evalRingHom x)).eval z = 0} := by
    ext z
    exact (heq x z).trans (by rw [Set.mem_ofPred_eq, map_evalRingHom_eval])
  have hdeg : r.natDegree ≤ d := by
    have H := hd (u + t • v)
    rw [hf, ncard_roots (hr.map _).ne_zero] at H
    change (r.map (evalRingHom t)).roots.toFinset.val.card ≤ d at H
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hsep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hr.natDegree_map] at H
    exact H
  refine ⟨r, hr, hdeg, fun z => ?_, hgen, heq⟩
  have hpbound : (p.eval (Polynomial.C z)).natDegree ≤ k := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := k + 1) (by rw [hp.natDegree_eq]; omega)]
    simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine natDegree_mul_le.trans ?_
    rw [← Polynomial.C_pow, natDegree_C, add_zero]
    exact (hpdeg i hi').trans (Nat.sub_le _ _)
  by_cases hp₀ : p.eval (Polynomial.C z) = 0
  · obtain ⟨m, hm⟩ := hpr
    have hz := map_dvd (evalRingHom (Polynomial.C z)) hm
    rw [map_pow, Polynomial.coe_evalRingHom, hp₀, zero_dvd_iff] at hz
    have hr₀ : r.eval (Polynomial.C z) = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn hz
    simp [hr₀]
  · exact (natDegree_le_of_dvd (_root_.map_dvd (evalRingHom (Polynomial.C z)) hrp) hp₀).trans hpbound

open Polynomial in
private theorem interpolate_on_good_coordinates {m k : ℕ}
    (good : (Fin m → ℂ) → Prop) (f : (Fin m → ℂ) → ℂ)
    (hgood : ∀ x i, {a : ℂ | ¬ good (Function.update x i a)}.Finite)
    (hline : ∀ x i, ∃ q : ℂ[X], q.natDegree ≤ k ∧
      ∀ a, good (Function.update x i a) → q.eval a = f (Function.update x i a)) :
    ∃ F : MvPolynomial (Fin m) ℂ, ∀ x, good x → MvPolynomial.eval x F = f x := by
  classical
  induction m with
  | zero =>
    exact ⟨MvPolynomial.C (f 0), fun x _ => by rw [Subsingleton.elim x 0, MvPolynomial.eval_C]⟩
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      obtain ⟨q, _, hq⟩ := hline 0 0
      refine ⟨q.toMvPolynomial 0, ?_⟩
      intro x hx
      have hu : Function.update (0 : Fin 1 → ℂ) 0 (x 0) = x := by
        ext i
        rw [Subsingleton.elim i 0]
        simp
      change MvPolynomial.aeval x (q.toMvPolynomial 0) = f x
      rw [MvPolynomial.aeval_toMvPolynomial]
      exact hu ▸ hq _ (hu.symm ▸ hx)
    let t (i : Fin (k + 1)) : ℂ := i.val
    have ht : Function.Injective t := fun _ _ h => Fin.ext (Nat.cast_injective h)
    have htail (a : ℂ) : ∃ F : MvPolynomial (Fin m) ℂ,
        ∀ y, good (Fin.cons a y) → MvPolynomial.eval y F = f (Fin.cons a y) := by
      apply ih (fun y => good (Fin.cons a y)) (fun y => f (Fin.cons a y))
      · intro y i
        simpa only [Fin.cons_update] using hgood (Fin.cons a y) i.succ
      · intro y i
        simpa only [Fin.cons_update] using hline (Fin.cons a y) i.succ
    choose F hF using htail
    let G : MvPolynomial (Fin (m + 1)) ℂ :=
      ∑ i : Fin (k + 1), (Lagrange.basis Finset.univ t i).toMvPolynomial 0 *
        MvPolynomial.rename Fin.succ (F (t i))
    have hG (a : ℂ) (y : Fin m → ℂ) :
        MvPolynomial.eval (Fin.cons a y) G =
          (Lagrange.interpolate Finset.univ t (fun i => MvPolynomial.eval y (F (t i)))).eval a := by
      simp only [G, map_sum, map_mul, ← MvPolynomial.aeval_eq_eval,
        MvPolynomial.aeval_toMvPolynomial, Polynomial.coe_aeval_eq_eval,
        MvPolynomial.aeval_rename, Fin.cons_zero, Lagrange.interpolate_apply,
        eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hagree (a : ℂ) (y : Fin m → ℂ) (hy : good (Fin.cons a y))
        (hnodes : ∀ i, good (Fin.cons (t i) y)) :
        MvPolynomial.eval (Fin.cons a y) G = f (Fin.cons a y) := by
      obtain ⟨q, hq, heq⟩ := hline (Fin.cons a y) 0
      simp only [Fin.update_cons_zero] at heq
      rw [hG]
      have hdata : (fun i => MvPolynomial.eval y (F (t i))) = fun i => q.eval (t i) := by
        funext i
        exact (hF _ _ (hnodes i)).trans (heq _ (hnodes i)).symm
      rw [hdata, ← Lagrange.eq_interpolate ht.injOn]
      · exact heq a hy
      · refine (degree_le_of_natDegree_le hq).trans_lt ?_
        rw [Finset.card_univ, Fintype.card_fin]
        exact_mod_cast Nat.lt_succ_self k
    refine ⟨G, fun x hx => ?_⟩
    let a := x 0
    let y := Fin.tail x
    have hxy : Fin.cons a y = x := Fin.cons_self_tail x
    let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    let bad := {s : ℂ | ¬ good (Fin.cons a (Function.update y j s))} ∪
      ⋃ i : Fin (k + 1), {s : ℂ | ¬ good (Fin.cons (t i) (Function.update y j s))}
    have hbad : bad.Finite := by
      apply Set.Finite.union
      · simpa only [Fin.cons_update] using hgood (Fin.cons a y) j.succ
      · apply Set.finite_iUnion
        intro i
        simpa only [Fin.cons_update] using hgood (Fin.cons (t i) y) j.succ
    let b := Function.update (fun i => Polynomial.C (x i)) j.succ Polynomial.X
    have hb (s : ℂ) : (fun i => (b i).eval s) = Function.update x j.succ s := by
      funext i
      by_cases hi : i = j.succ <;> simp [b, hi, Function.update]
    let r := MvPolynomial.aeval b G
    have hr (s : ℂ) : r.eval s = MvPolynomial.eval (Function.update x j.succ s) G := by
      rw [eval_substitution, hb]
    obtain ⟨q, _, hq⟩ := hline x j.succ
    have hqr : r = q := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_univ.sdiff hbad).mono
      intro s hs
      have hg₀ : good (Fin.cons a (Function.update y j s)) := by
        by_contra H
        exact hs.2 (Or.inl H)
      have hg₁ (i : Fin (k + 1)) : good (Fin.cons (t i) (Function.update y j s)) := by
        by_contra H
        exact hs.2 (Or.inr (Set.mem_iUnion.mpr ⟨i, H⟩))
      have hup := @Fin.cons_update m (fun _ => ℂ) a y j s
      rw [hxy] at hup
      exact (hr s).trans ((hup ▸ (hagree _ _ hg₀ hg₁)).trans (hq s (hup ▸ hg₀)).symm)
    have hsame : Function.update x j.succ (x j.succ) = x := Function.update_eq_self _ _
    simpa only [hsame] using (hr (x j.succ)).symm.trans
      ((congrArg (eval (x j.succ)) hqr).trans (hq _ (hsame.symm ▸ hx)))

open Polynomial in
private theorem ncard_eq_of_separable_fiber {n : ℕ}
    {X : Set (ComplexProjectiveSpace n)} {e u : Fin (n + 1) → ℂ} {p : ℂ[X]}
    (hp : p.Separable) (he : ∀ z, z ∈ fiber X e u ↔ p.eval z = 0) :
    (fiber X e u).ncard = p.natDegree := by
  rw [show fiber X e u = {z | p.eval z = 0} from Set.ext he, ncard_roots hp.ne_zero]
  change p.roots.toFinset.val.card = p.natDegree
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hp),
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots]

open Polynomial in
private theorem max_fiber_dense_along_curve {n d : ℕ}
    {X : Set (ComplexProjectiveSpace n)} {e u v : Fin (n + 1) → ℂ} {r : ℂ[X][X]}
    (hr : r.Monic) (hd : r.natDegree ≤ d)
    (hgen : {t : ℂ | ¬ (r.map (evalRingHom t)).Separable}.Finite)
    (he : ∀ t z, z ∈ fiber X e (u + t • v) ↔ r.evalEval t z = 0)
    (ht : ∃ t : ℂ, (fiber X e (u + t • v)).ncard = d) :
    r.natDegree = d ∧ {t : ℂ | (fiber X e (u + t • v)).ncard ≠ d}.Finite := by
  obtain ⟨t, ht⟩ := ht
  have hf : fiber X e (u + t • v) =
      {z : ℂ | (r.map (evalRingHom t)).eval z = 0} := by
    ext z
    simpa only [Set.mem_ofPred_eq, map_evalRingHom_eval] using he t z
  have hdeg : r.natDegree = d := by
    refine le_antisymm hd ?_
    rw [hf, ncard_roots (hr.map _).ne_zero] at ht
    exact ht ▸ (Multiset.toFinset_card_le _).trans
      ((r.map _).card_roots'.trans_eq (hr.natDegree_map _))
  refine ⟨hdeg, hgen.subset fun s hs hsep => hs ?_⟩
  rw [← hdeg, ← hr.natDegree_map (evalRingHom s)]
  exact ncard_eq_of_separable_fiber hsep fun z => by
    rw [map_evalRingHom_eval]
    exact he s z

-- Interpolate the monic reduced equations of fibers with the maximum number of roots.
set_option maxHeartbeats 1000000 in
open Polynomial in
private theorem reduced_equation {n k : ℕ} (hn : 3 ≤ n)
    {X : Set (ComplexProjectiveSpace n)} (h : SectionEquations n k X) (hk : 0 < k)
    {e : Fin (n + 1) → ℂ} (hout : ¬ cone X e) :
    ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) ℂ) (u₀ : Fin (n + 1) → ℂ),
      d ≤ k ∧ (∀ x, cone X x ↔ MvPolynomial.eval x F = 0) ∧
      (∀ u, ∃ q : ℂ[X], q.IsMonicOfDegree d ∧
        (∀ z, q.eval z = MvPolynomial.eval (u + z • e) F) ∧ (u = u₀ → q.Separable)) := by
  classical
  let V := Fin (n + 1) → ℂ
  have hbound := fiber_bound hn h hk hout
  let pred (j : ℕ) := ∃ u : V, (fiber X e u).ncard = j
  let d := Nat.findGreatest pred k
  have hd : ∀ u, (fiber X e u).ncard ≤ d := fun u =>
    Nat.le_findGreatest (hbound u) ⟨u, rfl⟩
  obtain ⟨u₀, hu₀⟩ := Nat.findGreatest_spec (P := pred) (hbound 0) ⟨0, rfl⟩
  let good (u : V) := (fiber X e u).ncard = d
  have hl (u v : V) (hv : good v) : {t : ℂ | ¬ good (u + t • v)}.Finite := by
    obtain ⟨r, hr, hrd, _, hgen, hrz⟩ := exists_reduced_curve hn h hk hout hd v u
    have hfin := (max_fiber_dense_along_curve hr hrd hgen hrz ⟨0, by simpa using hv⟩).2
    apply ((hfin.preimage (f := fun t : ℂ => t⁻¹) inv_injective.injOn).union
      (Set.finite_singleton 0)).subset
    intro t ht
    by_cases ht₀ : t = 0
    · exact Or.inr ht₀
    · left
      have H : t • (v + t⁻¹ • u) = u + t • v := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht₀, one_smul, add_comm]
      exact fun ht' => ht (by
        change (fiber X e _).ncard = d
        rw [← H, fiber_smul X e _ ht₀]
        exact ht')
  have hspan : ⊤ ≤ Submodule.span ℂ ({u : V | good u} : Set V) := by
    intro v _
    let S := Submodule.span ℂ ({u : V | good u} : Set V)
    have hu₀' : u₀ ∈ S := Submodule.subset_span hu₀
    have hfin := (hl v u₀ hu₀).union (Set.finite_singleton 0)
    obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    have ht' : good (v + t • u₀) := by by_contra H; exact ht.2 (Or.inl H)
    have hmem := S.sub_mem (Submodule.subset_span ht') (S.smul_mem t hu₀')
    simpa using hmem
  let I := (linearIndepOn_empty ℂ (id : V → V)).extend (Set.empty_subset {u | good u})
  let b₀ : Module.Basis I ℂ V := Module.Basis.ofSpan hspan
  let inst : Fintype I := b₀.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ V)
  have hcard : Fintype.card I = n + 1 := by
    rw [← Module.finrank_eq_card_basis b₀]
    simp [V]
  let equiv := Fintype.equivFinOfCardEq hcard
  let b := b₀.reindex equiv
  have hb (i : Fin (n + 1)) : good (b i) := by
    have H := Module.Basis.ofSpan_subset hspan ⟨equiv.symm i, rfl⟩
    simpa only [b, b₀, Module.Basis.reindex_apply, Set.mem_ofPred_eq] using H
  let B := b.equivFun.symm
  have hupdate (x : Fin (n + 1) → ℂ) (i : Fin (n + 1)) (t : ℂ) :
      B (Function.update x i t) = B (Function.update x i 0) + t • b i := by
    have H : Function.update x i t = Function.update x i 0 + t • Pi.single i 1 := by
      ext j
      by_cases hj : j = i <;> simp [hj, Function.update]
    rw [H, map_add, map_smul]
    suffices B (Pi.single i (1 : ℂ)) = b i by rw [this]
    rw [show B = b.equivFun.symm from rfl, Module.Basis.equivFun_symm_apply]
    simp [Pi.single_apply]
  have hfinite (u : V) : (fiber X e u).Finite := by
    obtain ⟨p, hp, _, hz⟩ := curve_equation hn h hk hout u 0
    apply ((p.map (evalRingHom 0)).roots.toFinset.finite_toSet).subset
    intro z hz'
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hp.monic.map _).ne_zero,
      IsRoot, map_evalRingHom_eval]
    exact (hz 0 z).mp (by simpa only [fiber, Set.mem_ofPred_eq, zero_smul, add_zero] using hz')
  let q (u : V) : ℂ[X] := ∏ z ∈ (hfinite u).toFinset, (Polynomial.X - Polynomial.C z)
  have hqmon (u : V) : (q u).Monic := monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  have hqsep (u : V) : (q u).Separable := separable_prod_X_sub_C_iff'.mpr
    Function.injective_id.injOn
  have hqdeg (u : V) : (q u).natDegree = (fiber X e u).ncard := by
    dsimp only [q]
    rw [natDegree_finsetProd_X_sub_C_eq_card, Set.ncard_eq_toFinset_card _ (hfinite u)]
  have hqroot (u : V) (z : ℂ) : (q u).eval z = 0 ↔ z ∈ fiber X e u := by
    simp [q, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hqcurve (u v : V) {r : ℂ[X][X]} (hr : r.Monic) (hrd : r.natDegree ≤ d)
      (hrz : ∀ t z, z ∈ fiber X e (u + t • v) ↔ r.evalEval t z = 0)
      (t : ℂ) (ht : good (u + t • v)) : r.map (evalRingHom t) = q (u + t • v) := by
    symm
    refine monic_eq_of_root_finset (hqmon _) (hr.map _) ?_ (hqsep _) ?_
    · change (fiber X e (u + t • v)).ncard = d at ht
      simpa only [hr.natDegree_map, hqdeg, ht] using hrd
    · intro z hz
      rw [map_evalRingHom_eval]
      exact (hrz _ _).mp ((hqroot _ _).mp hz)
  obtain ⟨F, hF⟩ := interpolate_on_good_coordinates (k := k)
    (fun w => good (B w)) (fun w => (q (B w)).eval 0)
    (fun x i => by
      have H := hl (B (Function.update x i 0)) (b i) (hb i)
      exact H.subset fun t ht => by simpa only [Set.mem_ofPred_eq, ← hupdate x i t] using ht)
    (by
      intro x i
      let u := B (Function.update x i 0)
      obtain ⟨r, hr, hrd, hrt, _, hrz⟩ := exists_reduced_curve hn h hk hout hd u (b i)
      refine ⟨r.eval 0, by simpa using hrt 0, fun t ht => ?_⟩
      rw [hupdate] at ht ⊢
      have H := congrArg (Polynomial.eval 0) (hqcurve u _ hr hrd hrz t ht)
      rw [map_evalRingHom_eval] at H
      change (r.eval (Polynomial.C (0 : ℂ))).eval t = _ at H
      rw [map_zero] at H
      exact H)
  let F' := pullback b.equivFun.toLinearMap F
  have hF' (u : V) (hu : good u) : MvPolynomial.eval u F' = (q u).eval 0 := by
    rw [eval_pullback]
    simpa [B] using hF (b.equivFun u) (by simpa [B] using hu)
  have hcurve (u v : V) (hv : good v) :
      ∃ r : ℂ[X][X], r.IsMonicOfDegree d ∧ (∀ t z, r.evalEval t z =
        MvPolynomial.eval (u + t • v + z • e) F') ∧
        (∀ t z, z ∈ fiber X e (u + t • v) ↔ r.evalEval t z = 0) := by
    obtain ⟨r, hr, hrd, _, hgen, hrz⟩ := exists_reduced_curve hn h hk hout hd u v
    have hcof := hl u v hv
    obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hcof).nonempty
    have hdeg := (max_fiber_dense_along_curve hr hrd hgen hrz ⟨t, not_not.mp ht.2⟩).1
    refine ⟨r, ⟨hdeg, hr⟩, fun t z => ?_, hrz⟩
    have htrans (w : V) : (fiber X e (w + z • e)).ncard = (fiber X e w).ncard := by
      apply Set.BijOn.ncard_eq (f := fun a => z + a)
      have H (a : ℂ) : z + a ∈ fiber X e w ↔ a ∈ fiber X e (w + z • e) := by
        simp [fiber, add_smul, add_assoc]
      refine ⟨fun a ha => (H a).mpr ha, fun a _ b _ hab => add_left_cancel hab, ?_⟩
      intro a ha
      exact ⟨a - z, (H _).mp (by simpa using ha), by ring⟩
    let line (i : Fin (n + 1)) : ℂ[X] :=
      Polynomial.C ((u + z • e) i) + Polynomial.C (v i) * Polynomial.X
    let P := MvPolynomial.aeval line F'
    have hP (s : ℂ) : P.eval s = MvPolynomial.eval (u + s • v + z • e) F' := by
      rw [eval_substitution]
      have H (i : Fin (n + 1)) : (line i).eval s = (u + s • v + z • e) i := by
        simp only [line, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X]
        change (u i + z * e i) + v i * s = (u i + s * v i) + z * e i
        ring
      simp only [H]
    have hpoly : r.eval (Polynomial.C z) = P := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_univ.sdiff hcof).mono
      intro s hs
      have hs' : good (u + s • v) := not_not.mp hs.2
      rw [Set.mem_ofPred_eq, hP, hF' _ (by simpa [good, htrans] using hs')]
      have H : q (u + s • v + z • e) = (q (u + s • v)).comp (Polynomial.X + Polynomial.C z) := by
        refine monic_eq_of_root_finset (hqmon _) ((hqmon _).comp (monic_X_add_C _) (by simp))
          ?_ (hqsep _) ?_
        · rw [Polynomial.natDegree_comp, natDegree_X_add_C, mul_one,
            hqdeg, hqdeg, htrans]
        · intro a ha
          rw [eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hqroot]
          change cone X (u + s • v + (a + z) • e)
          simpa [fiber, add_smul, add_assoc, add_comm a z] using (hqroot _ _).mp ha
      rw [H, eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      change r.evalEval s z = _
      rw [← map_evalRingHom_eval, hqcurve _ _ hr hrd hrz s hs']
    exact (congrArg (Polynomial.eval t) hpoly).trans (hP t)
  refine ⟨d, F', u₀, Nat.findGreatest_le _, fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, _, hsz, hsroot⟩ := hcurve u u₀ hu₀
    simpa only [fiber, Set.mem_ofPred_eq, hsz, zero_smul, add_zero] using hsroot 0 0
  · obtain ⟨s, hs, hsz, hsroot⟩ := hcurve u u₀ hu₀
    refine ⟨s.map (evalRingHom 0), ⟨(hs.monic.natDegree_map _).trans hs.natDegree_eq,
      hs.monic.map _⟩, fun z => by simpa only [map_evalRingHom_eval, zero_smul, add_zero] using
        (hsz 0 z), fun hu => ?_⟩
    have H := hqcurve _ _ hs.monic hs.natDegree_eq.le hsroot 0 (by simpa [hu] using hu₀)
    rw [H]
    exact hqsep _

open Polynomial in
private theorem monic_divides_power {p q : ℂ[X]} (hp : p.Monic)
    (hq : q.Monic) (h : ∀ z, p.eval z = 0 → q.eval z = 0) :
    p ∣ q ^ p.natDegree := by
  classical
  apply (IsAlgClosed.splits p).dvd_of_roots_le_roots hp.ne_zero
  rw [roots_pow, Multiset.le_iff_count]
  intro z
  rw [Multiset.count_nsmul]
  by_cases hz : z ∈ p.roots
  · have hz' : z ∈ q.roots := (Polynomial.mem_roots hq.ne_zero).mpr
      (h _ ((Polynomial.mem_roots hp.ne_zero).mp hz))
    exact (Multiset.count_le_card _ _).trans
      ((p.card_roots').trans (Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr hz')))
  · simp [Multiset.count_eq_zero_of_notMem hz]

open Polynomial in
private theorem curve_divides_power {p q : ℂ[X][X]} (hp : p.Monic) (hq : q.Monic)
    (h : ∀ t z, p.evalEval t z = 0 → q.evalEval t z = 0) : p ∣ q ^ p.natDegree := by
  apply (modByMonic_eq_zero_iff_dvd hp).mp
  apply Polynomial.ext
  intro i
  have hi (t : ℂ) : ((q ^ p.natDegree %ₘ p).coeff i).eval t = 0 := by
    have hdvd := monic_divides_power (hp.map (evalRingHom t)) (hq.map (evalRingHom t))
      (fun z => by simpa only [map_evalRingHom_eval] using h t z)
    rw [hp.natDegree_map] at hdvd
    have H := congrArg (fun r : ℂ[X] => r.coeff i)
      ((modByMonic_eq_zero_iff_dvd (hp.map (evalRingHom t))).mpr hdvd)
    simpa only [← Polynomial.map_pow, ← Polynomial.map_modByMonic _ hp,
      Polynomial.coeff_map, coe_evalRingHom, Polynomial.coeff_zero] using H
  simpa using eq_of_infinite_eval_eq ((q ^ p.natDegree %ₘ p).coeff i) 0
    (by simpa only [Polynomial.eval_zero, Set.ofPred_true, hi] using Set.infinite_univ)

open PowerSeries in
private instance powerSeries_adicComplete (R : Type*) [CommRing R] :
    IsAdicComplete (Ideal.span {PowerSeries.X (R := R)}) (PowerSeries R) := by
  have h (f g : PowerSeries R) (n : ℕ) :
      f ≡ g [SMOD ((Ideal.span {PowerSeries.X (R := R)}) ^ n • ⊤ : Ideal (PowerSeries R))] ↔
        ∀ i < n, coeff i f = coeff i g := by
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, SModEq.sub_mem,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]
    simp only [map_sub, sub_eq_zero]
  let I : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X}
  let hH : IsHausdorff I (PowerSeries R) := ⟨fun f hf => by
    ext i
    exact (h _ _ _).mp (hf (i + 1)) i i.lt_succ_self⟩
  let hC : IsPrecomplete I (PowerSeries R) := ⟨fun f hf => by
    refine ⟨PowerSeries.mk fun i => coeff i (f (i + 1)), fun n => (h _ _ _).mpr ?_⟩
    intro i hi
    rw [PowerSeries.coeff_mk]
    exact ((h _ _ _).mp (hf (Nat.succ_le_of_lt hi)) i i.lt_succ_self).symm⟩
  exact @IsAdicComplete.mk _ _ I _ _ _ hH hC

open Polynomial in
private theorem lift_simple_root {R : Type*} [CommRing R] {p : Polynomial (PowerSeries R)}
    (hp : p.Monic) {a : R} (ha : (p.map PowerSeries.constantCoeff).eval a = 0)
    (hd : IsUnit ((p.map PowerSeries.constantCoeff).derivative.eval a)) :
    ∃ r : PowerSeries R, p.IsRoot r ∧ PowerSeries.constantCoeff r = a := by
  let I : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X}
  have hc : RingHom.ker (PowerSeries.constantCoeff (R := R)) = I := by
    ext x
    simp [I, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have h₁ : p.eval (PowerSeries.C a) ∈ I := by
    rw [← hc, RingHom.mem_ker, ← eval₂_at_apply, ← Polynomial.eval_map, PowerSeries.constantCoeff_C]
    exact ha
  have h₂ : IsUnit (Ideal.Quotient.mk I (p.derivative.eval (PowerSeries.C a))) := by
    apply (IsUnit.map (Ideal.Quotient.mk I))
    rw [PowerSeries.isUnit_iff_constantCoeff, ← eval₂_at_apply, ← Polynomial.eval_map,
      PowerSeries.constantCoeff_C, ← derivative_map]
    exact hd
  obtain ⟨r, hr, hrc⟩ := HenselianRing.is_henselian (I := I) p hp (PowerSeries.C a) h₁ h₂
  rw [← hc, RingHom.mem_ker, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hrc
  exact ⟨r, hr, hrc⟩

open Polynomial in
private theorem monic_product_eq_of_roots {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] {p : Polynomial (PowerSeries R)} (hp : p.Monic)
    (hd : p.natDegree = Fintype.card ι) (a : ι → PowerSeries R)
    (ha : Pairwise fun i j => IsUnit
      (PowerSeries.constantCoeff (a i) - PowerSeries.constantCoeff (a j)))
    (har : ∀ i, p.IsRoot (a i)) :
    p = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
  classical
  apply eq_of_monic_of_dvd_of_natDegree_le
  · exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  · exact hp
  · apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      apply isCoprime_X_sub_C_of_isUnit_sub
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub]
      exact ha hij
    · exact fun i _ => dvd_iff_isRoot.mpr (har i)
  · rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, hd]

open Polynomial in
private theorem exponents_of_split_divisor {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] {p : Polynomial R} (hp : p.Monic) (a : ι → R) (ha : Function.Injective a)
    {m : ℕ} (hpdiv : p ∣ (∏ i, (Polynomial.X - Polynomial.C (a i))) ^ m) :
    ∃ v : ι → Fin (p.natDegree + 1),
      p = ∏ i, (Polynomial.X - Polynomial.C (a i)) ^ (v i).val := by
  classical
  let K := FractionRing R
  let f := algebraMap R K
  let P := p.map f
  let A : ι → K := fun i => f (a i)
  have hA : Function.Injective A := (IsFractionRing.injective R K).comp ha
  let Q : Polynomial K := ∏ i, (Polynomial.X - Polynomial.C (A i))
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdiv : P ∣ Q ^ m := by
    simpa only [P, Q, A, Polynomial.map_pow, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using Polynomial.map_dvd f hpdiv
  have hsQ : Q.Splits := Splits.prod fun _ _ => Splits.X_sub_C _
  have hsP := (hsQ.pow m).of_dvd (pow_ne_zero _ hQ.ne_zero) hdiv
  have hmem : P.roots.toFinset ⊆ Finset.univ.image A := by
    intro x hx
    have hx' : Q.eval x = 0 := by
      have H := Polynomial.eval_dvd (x := x) hdiv
      rw [(Polynomial.mem_roots (hp.map f).ne_zero).mp (Multiset.mem_toFinset.mp hx),
        zero_dvd_iff, Polynomial.eval_pow] at H
      by_contra hn
      exact pow_ne_zero _ hn H
    dsimp only [Q] at hx'
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hx'
    obtain ⟨i, _, hi⟩ := hx'
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
  let v (i : ι) : Fin (p.natDegree + 1) := ⟨P.roots.count (A i), Nat.lt_succ_of_le
    ((Multiset.count_le_card _ _).trans (P.card_roots'.trans_eq (hp.natDegree_map f)))⟩
  refine ⟨v, Polynomial.map_injective f (IsFractionRing.injective R K) ?_⟩
  change P = _
  rw [hsP.eq_prod_roots_of_monic (hp.map f), Finset.prod_multiset_map_count]
  simp only [Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  change (∏ x ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C x) ^ P.roots.count x) =
    ∏ i, (Polynomial.X - Polynomial.C (A i)) ^ P.roots.count (A i)
  calc
    _ = ∏ x ∈ Finset.univ.image A, (Polynomial.X - Polynomial.C x) ^ P.roots.count x := by
      apply Finset.prod_subset hmem
      intro x _ hx
      rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hx), pow_zero]
    _ = _ := Finset.prod_image hA.injOn

open Polynomial in
private theorem degree_of_specializations {ι : Type*} {d : ℕ}
    {p : Polynomial (MvPolynomial ι ℂ)}
    (h : ∀ u, (p.map (MvPolynomial.eval u)).IsMonicOfDegree d) :
    p.IsMonicOfDegree d := by
  apply (Polynomial.isMonicOfDegree_iff _ _).mpr
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_⟩
  · intro i hi
    apply MvPolynomial.funext
    intro u
    rw [← Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt
      ((h u).natDegree_eq ▸ hi), map_zero]
  · apply MvPolynomial.funext
    intro u
    rw [← Polynomial.coeff_map, map_one]
    exact ((Polynomial.isMonicOfDegree_iff _ _).mp (h u)).2

private theorem some_family_zero {ι J : Type*} [Fintype J]
    (p : J → MvPolynomial ι ℂ) (h : ∀ u, ∃ j, MvPolynomial.eval u (p j) = 0) :
    ∃ j, p j = 0 := by
  classical
  have H : ∏ j, p j = 0 := by
    apply MvPolynomial.funext
    intro u
    obtain ⟨j, hj⟩ := h u
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp H
  exact ⟨j, hj⟩

open Polynomial in
private theorem finite_choice_of_divisibilities {ι J : Type*} [Fintype J] {d k : ℕ}
    (F : Polynomial (MvPolynomial ι ℂ)) (P : J → Polynomial (MvPolynomial ι ℂ))
    (hF : F.IsMonicOfDegree d) (hP : ∀ j, (P j).IsMonicOfDegree k)
    (h : ∀ u, ∃ j, ∀ z, (F.map (MvPolynomial.eval u)).eval z = 0 ↔
      ((P j).map (MvPolynomial.eval u)).eval z = 0) :
    ∃ j, F ∣ P j ^ d ∧ P j ∣ F ^ k := by
  classical
  let Q (j : J) := P j ^ d %ₘ F
  let R (j : J) := F ^ k %ₘ P j
  suffices ∃ j, Q j = 0 ∧ R j = 0 by
    obtain ⟨j, hq, hr⟩ := this
    exact ⟨j, (modByMonic_eq_zero_iff_dvd hF.monic).mp hq,
      (modByMonic_eq_zero_iff_dvd (hP j).monic).mp hr⟩
  by_contra! hn
  have hcoeff {q : Polynomial (MvPolynomial ι ℂ)} (hq : q ≠ 0) : ∃ i, q.coeff i ≠ 0 := by
    by_contra! h
    exact hq (Polynomial.ext fun i => by simpa using h i)
  have hbad (j : J) : ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧
      ∀ u, (Q j).map (MvPolynomial.eval u) = 0 → (R j).map (MvPolynomial.eval u) = 0 →
        MvPolynomial.eval u p = 0 := by
    by_cases hq : Q j = 0
    · obtain ⟨i, hi⟩ := hcoeff (hn j hq)
      exact ⟨(R j).coeff i, hi, fun u _ h => by rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]⟩
    · obtain ⟨i, hi⟩ := hcoeff hq
      exact ⟨(Q j).coeff i, hi, fun u h _ => by rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]⟩
  choose p hp hpz using hbad
  obtain ⟨j, hj⟩ := some_family_zero p (by
    intro u
    obtain ⟨j, hz⟩ := h u
    have hf := hF.monic.map (MvPolynomial.eval u)
    have hg := (hP j).monic.map (MvPolynomial.eval u)
    have H₁ := monic_divides_power hf hg (fun z => (hz z).mp)
    have H₂ := monic_divides_power hg hf (fun z => (hz z).mpr)
    rw [hF.monic.natDegree_map, hF.natDegree_eq] at H₁
    rw [(hP j).monic.natDegree_map, (hP j).natDegree_eq] at H₂
    refine ⟨j, hpz j u ?_ ?_⟩
    · dsimp only [Q]
      rw [Polynomial.map_modByMonic _ hF.monic, Polynomial.map_pow]
      exact (modByMonic_eq_zero_iff_dvd hf).mpr H₁
    · dsimp only [R]
      rw [Polynomial.map_modByMonic _ (hP j).monic, Polynomial.map_pow]
      exact (modByMonic_eq_zero_iff_dvd hg).mpr H₂)
  exact hp j hj

open Polynomial in
private noncomputable def verticalPolynomial {ι : Type*} (e : ι → ℂ) (F : MvPolynomial ι ℂ) :
    Polynomial (MvPolynomial ι ℂ) :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) +
    Polynomial.C (MvPolynomial.C (e i)) * Polynomial.X) F

open Polynomial in
private theorem verticalPolynomial_eval {ι : Type*} (e u : ι → ℂ) (z : ℂ)
    (F : MvPolynomial ι ℂ) :
    ((verticalPolynomial e F).map (MvPolynomial.eval u)).eval z =
      MvPolynomial.eval (u + z • e) F := by
  let f : Polynomial (MvPolynomial ι ℂ) →ₐ[ℂ] ℂ :=
    ((Polynomial.aeval z).comp (Polynomial.mapAlgHom (MvPolynomial.aeval u)))
  change f (verticalPolynomial e F) = _
  rw [verticalPolynomial, MvPolynomial.comp_aeval_apply]
  have H (i : ι) : f (Polynomial.C (MvPolynomial.X i) +
      Polynomial.C (MvPolynomial.C (e i)) * Polynomial.X) = (u + z • e) i := by
    simp only [f, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, Polynomial.coe_mapAlgHom,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    change MvPolynomial.eval u (MvPolynomial.X i) + z * MvPolynomial.eval u
      (MvPolynomial.C (e i)) = _
    rw [MvPolynomial.eval_X, MvPolynomial.eval_C]
  simp only [H, MvPolynomial.aeval_eq_eval]

open Polynomial in
private noncomputable def rayHom {ι : Type*} (u₀ : ι → ℂ) :
    MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ) :=
  MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.C (u₀ i)) +
    Polynomial.C (MvPolynomial.X i) * Polynomial.X

open Polynomial in
private theorem rayHom_eval {ι : Type*} (u₀ v : ι → ℂ) (t : ℂ) (p : MvPolynomial ι ℂ) :
    ((rayHom u₀ p).map (MvPolynomial.eval v)).eval t =
      MvPolynomial.eval (u₀ + t • v) p := by
  let f : Polynomial (MvPolynomial ι ℂ) →ₐ[ℂ] ℂ :=
    (Polynomial.aeval t).comp (Polynomial.mapAlgHom (MvPolynomial.aeval v))
  change f (rayHom u₀ p) = _
  rw [rayHom, MvPolynomial.comp_aeval_apply]
  have H (i : ι) : f (Polynomial.C (MvPolynomial.C (u₀ i)) +
      Polynomial.C (MvPolynomial.X i) * Polynomial.X) = (u₀ + t • v) i := by
    simp only [f, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, Polynomial.coe_mapAlgHom,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    change MvPolynomial.eval v (MvPolynomial.C (u₀ i)) + t * MvPolynomial.eval v
      (MvPolynomial.X i) = _
    rw [MvPolynomial.eval_X, MvPolynomial.eval_C]
  simp only [H, MvPolynomial.aeval_eq_eval]

open Polynomial in
private theorem homogeneous_of_scaling {ι : Type*} {k : ℕ} {P : MvPolynomial ι ℂ}
    (h : ∀ u : ι → ℂ, MvPolynomial.eval ((2 : ℂ) • u) P = 2 ^ k * MvPolynomial.eval u P) :
    P.IsHomogeneous k := by
  classical
  let T := MvPolynomial.aeval (R := ℂ) fun i : ι => MvPolynomial.C (2 : ℂ) * MvPolynomial.X i
  have hT : T P = MvPolynomial.C ((2 : ℂ) ^ k) * P := by
    apply MvPolynomial.funext
    intro u
    change MvPolynomial.aeval u (T P) = _
    dsimp only [T]
    rw [MvPolynomial.comp_aeval_apply]
    simpa [MvPolynomial.aeval_eq_eval, Pi.smul_def, smul_eq_mul] using h u
  have hmon (d : ι →₀ ℕ) (a : ℂ) :
      T (MvPolynomial.monomial d a) = MvPolynomial.monomial d (2 ^ d.degree * a) := by
    dsimp only [T]
    rw [MvPolynomial.aeval_monomial]
    simp only [MvPolynomial.algebraMap_eq, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, MvPolynomial.prod_X_pow_eq_monomial]
    rw [← map_pow, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one, mul_comm]
  intro d hd
  have hi := congrArg (MvPolynomial.coeff d) hT
  rw [MvPolynomial.coeff_C_mul] at hi
  conv_lhs at hi => rw [← P.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
  simp only [hmon, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', mem_support_iff.mpr hd,
    if_true] at hi
  have hx : (2 : ℂ) ^ d.degree = 2 ^ k := mul_right_cancel₀ hd hi
  rw [← Nat.cast_ofNat (R := ℂ) (n := 2), ← Nat.cast_pow, ← Nat.cast_pow] at hx
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
    (Nat.pow_right_injective (le_refl 2) (Nat.cast_injective hx) : d.degree = k)

set_option maxHeartbeats 600000 in
open Polynomial in
private theorem homogeneous_from_vertical {n k : ℕ}
    {X : Set (ComplexProjectiveSpace n)} {e : Fin (n + 1) → ℂ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) ℂ)) (hP : P.IsMonicOfDegree k)
    (hz : ∀ u z, (P.map (MvPolynomial.eval u)).eval z = 0 ↔ cone X (u + z • e)) :
    (P.coeff 0).IsHomogeneous k := by
  classical
  apply homogeneous_of_scaling
  intro u
  let q := P.map (MvPolynomial.eval u)
  let I := q.roots.toFinset
  let q₀ : ℂ[X] := ∏ a : I, (Polynomial.X - Polynomial.C (a : ℂ))
  have hq₀ : q₀.Monic := by
    dsimp only [q₀]
    exact monic_prod_of_monic (Finset.univ : Finset I) _ fun a _ => monic_X_sub_C (a : ℂ)
  have hq : q.Monic := hP.monic.map (MvPolynomial.eval u)
  have hz₀ (z : ℂ) : q₀.eval z = 0 ↔ cone X (u + z • e) := by
    rw [← hz]
    change q₀.eval z = 0 ↔ q.eval z = 0
    dsimp only [q₀]
    rw [Finset.prod_coe_sort I (fun a : ℂ => Polynomial.X - Polynomial.C a)]
    simp [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, I, hq.ne_zero]
  let S := {t : ℂ // t ≠ 0}
  let nonzeroInfinite : Infinite S := by
    have hS : {t : ℂ | t ≠ 0} = Set.univ \ {0} := by ext t; simp
    change Infinite ↑{t : ℂ | t ≠ 0}
    rw [hS]
    exact (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).to_subtype
  let r (t : S) := (P.map (MvPolynomial.eval ((t : ℂ) • u))).scaleRoots (t : ℂ)⁻¹
  have hr (t : S) : (r t).Monic := (monic_scaleRoots_iff _).mpr (hP.monic.map _)
  have hdeg (t : S) : (r t).natDegree = k := by
    dsimp only [r]
    rw [natDegree_scaleRoots, hP.monic.natDegree_map, hP.natDegree_eq]
  have hroot (t : S) (z : ℂ) : (r t).eval z = 0 → q₀.eval z = 0 := by
    have H := scaleRoots_eval_mul (P.map (MvPolynomial.eval ((t : ℂ) • u)))
      ((t : ℂ) * z) (t : ℂ)⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ t.2, one_mul] at H
    intro heq
    rw [hz₀, ← cone_smul t.2, smul_add, smul_smul, ← hz]
    exact (mul_eq_zero.mp (H.symm.trans heq)).resolve_left (pow_ne_zero _ (inv_ne_zero t.2))
  have hE (t : S) : ∃ v : I → Fin (k + 1), r t =
      ∏ a : I, (Polynomial.X - Polynomial.C (a : ℂ)) ^ (v a).val := by
    have H := monic_divides_power (hr t) hq₀ (hroot t)
    obtain ⟨v, hv⟩ := exponents_of_split_divisor (hr t) (fun a : I => (a : ℂ))
      Subtype.val_injective H
    exact ⟨fun i => Fin.cast (congrArg (· + 1) (hdeg t)) (v i), hv⟩
  choose v hv using hE
  obtain ⟨w, hw⟩ := Finite.exists_infinite_fiber v
  let c : ℂ := (∏ a : I, (Polynomial.X - Polynomial.C (a : ℂ)) ^ (w a).val).eval 0
  let f := (rayHom 0 (P.coeff 0)).map (MvPolynomial.eval u)
  have hf (t : ℂ) : f.eval t = MvPolynomial.eval (t • u) (P.coeff 0) := by
    simpa only [zero_add] using rayHom_eval 0 u t (P.coeff 0)
  have hident : f = Polynomial.C c * Polynomial.X ^ k := by
    apply eq_of_infinite_eval_eq
    have H := Set.infinite_coe_iff.mp hw
    apply (H.image Subtype.val_injective.injOn).mono
    rintro _ ⟨t, ht, rfl⟩
    have hrt : (r t).eval 0 = c := by
      rw [hv, show v t = w from ht]
    have heval := scaleRoots_eval_mul (P.map (MvPolynomial.eval ((t : ℂ) • u))) 0 (t : ℂ)⁻¹
    rw [mul_zero, hP.monic.natDegree_map, hP.natDegree_eq] at heval
    change (r t).eval 0 = _ at heval
    rw [hrt, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, ← hf] at heval
    rw [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, heval]
    calc
      _ = ((↑t : ℂ)⁻¹ * ↑t) ^ k * f.eval (t : ℂ) :=
        by rw [inv_mul_cancel₀ t.2, one_pow, one_mul]
      _ = _ := by rw [mul_pow]; ring
  have h₁ : MvPolynomial.eval u (P.coeff 0) = c := by
    simpa only [hf, one_smul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one] using congrArg (Polynomial.eval 1) hident
  rw [h₁, ← hf, hident, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_comm]

-- Lift the simple roots at a fixed fiber and select a single multiplicity assignment.
set_option maxHeartbeats 700000 in
open Polynomial in
private theorem recover_degree {n k : ℕ} (hn : 3 ≤ n)
    {X : Set (ComplexProjectiveSpace n)} (h : SectionEquations n k X) (hk : 0 < k)
    {e : Fin (n + 1) → ℂ} (hout : ¬ cone X e) :
    ∃ p : MvPolynomial (Fin (n + 1)) ℂ, p ≠ 0 ∧ p.IsHomogeneous k ∧
      ∀ u, cone X u ↔ MvPolynomial.eval u p = 0 := by
  classical
  obtain ⟨d, F, u₀, _, hF, hfiber⟩ := reduced_equation hn h hk hout
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let G := verticalPolynomial e F
  have hGe (u z) : (G.map (MvPolynomial.eval u)).eval z = MvPolynomial.eval (u + z • e) F :=
    verticalPolynomial_eval e u z F
  have hG : G.IsMonicOfDegree d := by
    apply degree_of_specializations
    intro u
    obtain ⟨q, hq, heq, _⟩ := hfiber u
    have H : G.map (MvPolynomial.eval u) = q := by
      apply eq_of_infinite_eval_eq
      convert Set.infinite_univ (α := ℂ) using 1
      ext z
      simp [hGe, heq]
    exact H.symm ▸ hq
  let q := G.map (MvPolynomial.eval u₀)
  have hq : q.Separable := by
    obtain ⟨r, _, heq, hr⟩ := hfiber u₀
    have H : q = r := by
      apply eq_of_infinite_eval_eq
      convert Set.infinite_univ (α := ℂ) using 1
      ext z
      simp [q, hGe, heq]
    exact H.symm ▸ hr rfl
  let I := q.roots.toFinset
  have hI : Fintype.card I = d := by
    simp only [Fintype.card_coe, I]
    change q.roots.toFinset.val.card = d
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hq),
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hG.monic.natDegree_map, hG.natDegree_eq]
  let L := G.map (rayHom u₀).toRingHom
  let H : Polynomial (PowerSeries R) := L.map Polynomial.coeToPowerSeries.ringHom
  have hL : L.Monic := hG.monic.map _
  have hH : H.Monic := hL.map _
  have hHd : H.natDegree = d := by
    dsimp only [H]
    rw [hL.natDegree_map]
    exact (hG.monic.natDegree_map _).trans hG.natDegree_eq
  have hH₀ : H.map PowerSeries.constantCoeff = q.map MvPolynomial.C := by
    apply Polynomial.ext
    intro i
    simp only [H, L, Polynomial.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, q]
    apply MvPolynomial.funext
    intro v
    rw [← eval_map_apply (f := MvPolynomial.eval v)]
    change ((rayHom u₀ (G.coeff i)).map (MvPolynomial.eval v)).eval 0 = _
    rw [rayHom_eval, zero_smul, add_zero, MvPolynomial.eval_C]
  have hroot (a : I) : q.IsRoot (a : ℂ) :=
    (Polynomial.mem_roots hq.ne_zero).mp (Multiset.mem_toFinset.mp a.2)
  have hlift (a : I) : ∃ r : PowerSeries R, H.IsRoot r ∧
      PowerSeries.constantCoeff r = MvPolynomial.C (a : ℂ) := by
    apply lift_simple_root hH
    · rw [hH₀, eval_map_apply, (hroot a).eq_zero, map_zero]
    · rw [hH₀, derivative_map, eval_map_apply]
      apply IsUnit.map
      exact (hq.eval₂_derivative_ne_zero (RingHom.id ℂ) (hroot a).eq_zero).isUnit
  choose a ha hac using hlift
  have hsplit : H = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
    apply monic_product_eq_of_roots hH (hHd.trans hI.symm) a _ ha
    intro i j hij
    rw [hac, hac, ← map_sub]
    exact IsUnit.map MvPolynomial.C (sub_ne_zero.mpr (Subtype.val_injective.ne hij)).isUnit
  let shift : R →ₐ[ℂ] R := MvPolynomial.aeval fun i =>
    MvPolynomial.X i - MvPolynomial.C (u₀ i)
  let B (w : I → Fin (k + 1)) := ∏ i, (Polynomial.X - Polynomial.C (a i)) ^ (w i).val
  let P (w : I → Fin (k + 1)) : Polynomial R :=
    (Polynomial.X ^ k + ∑ i ∈ Finset.range k,
      Polynomial.monomial i (∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j ((B w).coeff i))).map
      shift.toRingHom
  have hP (w) : (P w).IsMonicOfDegree k := by
    apply (Polynomial.isMonicOfDegree_iff _ _).mpr
    dsimp only [P]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le (R := R) k)
      (natDegree_map_le.trans ?_), ?_⟩
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_monomial_le _).trans (Nat.le_of_lt (Finset.mem_range.mp hi))
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_map, add_eq_left]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_zero]
      · exact map_zero _
      · intro i hi
        simp [ne_of_lt (Finset.mem_range.mp hi)]
  obtain ⟨w, hGdiv, hPdiv⟩ := finite_choice_of_divisibilities G P hG hP (by
    intro u
    let v := u - u₀
    obtain ⟨p, hp, hpdeg, hpz⟩ := curve_equation hn h hk hout u₀ v
    let f := MvPolynomial.eval v
    let g := L.map (Polynomial.mapRingHom f)
    have hg : g.Monic := hL.map _
    have hgz (t z : ℂ) : g.evalEval t z = MvPolynomial.eval (u₀ + t • v + z • e) F := by
      rw [← map_evalRingHom_eval]
      dsimp only [g, L, Polynomial.coe_mapRingHom]
      rw [Polynomial.map_map, Polynomial.map_map]
      have Hmap : ((evalRingHom t).comp (Polynomial.mapRingHom f)).comp (rayHom u₀).toRingHom =
          MvPolynomial.eval (u₀ + t • v) := by
        apply RingHom.ext
        intro x
        exact rayHom_eval u₀ v t x
      rw [Hmap, hGe]
    have hdvd := curve_divides_power hp.monic hg
      (fun t z hz => (hgz t z).trans (hF _ |>.mp ((hpz t z).mpr hz)))
    let f' := PowerSeries.map f
    let cHom : ℂ[X] →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
    have hmap : H.map f' = g.map cHom := by
      dsimp only [H, g, Polynomial.coe_mapRingHom]
      rw [Polynomial.map_map, Polynomial.map_map]
      have hc : f'.comp Polynomial.coeToPowerSeries.ringHom =
          cHom.comp (Polynomial.mapRingHom f) := by
        apply RingHom.ext
        intro x
        exact (Polynomial.polynomial_map_coe (φ := f) (f := x)).symm
      rw [hc, ← Polynomial.map_map, ← Polynomial.map_map]
    have hinj : Function.Injective (fun i => f' (a i)) := by
      intro i j H
      apply Subtype.ext
      simpa [f', f, PowerSeries.coeff_zero_eq_constantCoeff_apply, hac] using
        congrArg (PowerSeries.coeff 0) H
    have hdvd' : p.map cHom ∣ (∏ i, (Polynomial.X - Polynomial.C (f' (a i)))) ^ p.natDegree := by
      have H := Polynomial.map_dvd cHom hdvd
      simpa only [Polynomial.map_pow, ← hmap, hsplit, Polynomial.map_prod,
        Polynomial.map_X, Polynomial.map_sub, Polynomial.map_C] using H
    have hdmap : (p.map cHom).natDegree = k := (hp.monic.natDegree_map _).trans hp.natDegree_eq
    obtain ⟨v', hv'⟩ := exponents_of_split_divisor (hp.monic.map cHom)
      (fun i => f' (a i)) hinj hdvd'
    let w (i : I) : Fin (k + 1) := Fin.cast (congrArg (· + 1) hdmap) (v' i)
    have hB : (B w).map f' = p.map cHom := by
      rw [hv']
      simp only [B, w, Fin.val_cast, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C]
    refine ⟨w, fun z => ?_⟩
    have Hshift : (MvPolynomial.eval u).comp shift.toRingHom = f := by
      apply RingHom.ext
      intro x
      change MvPolynomial.aeval u (shift x) = _
      dsimp only [shift]
      rw [MvPolynomial.comp_aeval_apply]
      simp [v, f, MvPolynomial.aeval_eq_eval]
      rfl
    have hspecialize : (P w).map (MvPolynomial.eval u) = p.map (evalRingHom 1) := by
      ext i
      by_cases hi : i < k
      · dsimp only [P]
        rw [Polynomial.map_map, Hshift]
        have hc (j : ℕ) : MvPolynomial.eval v (PowerSeries.coeff j ((B w).coeff i)) =
            (p.coeff i).coeff j := by
          have H := congrArg (fun r : Polynomial (PowerSeries ℂ) =>
            PowerSeries.coeff j (r.coeff i)) hB
          simpa [f', f, cHom, Polynomial.coeff_map, Polynomial.coeff_coe] using H
        simp only [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          if_neg (ne_of_lt hi), zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
          Finset.sum_ite_eq', Finset.mem_range.mpr hi, if_true, coe_evalRingHom]
        simp only [map_sum, f, hc]
        rw [Polynomial.eval_eq_sum_range' (n := k + 1) (by have := hpdeg i hi.le; omega)]
        simp
      · obtain rfl | hi := eq_or_lt_of_le (Nat.le_of_not_gt hi)
        · have hp' := (Polynomial.isMonicOfDegree_iff _ _).mp hp
          have hw' := (Polynomial.isMonicOfDegree_iff _ _).mp (hP w)
          simp [Polynomial.coeff_map, hw'.2, hp'.2]
        · have H₁ : ((P w).map (MvPolynomial.eval u)).natDegree < i := by
            rw [(hP w).monic.natDegree_map, (hP w).natDegree_eq]
            exact hi
          have H₂ : (p.map (evalRingHom 1)).natDegree < i := by
            rw [hp.monic.natDegree_map, hp.natDegree_eq]
            exact hi
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt H₁, Polynomial.coeff_eq_zero_of_natDegree_lt H₂]
    rw [hspecialize, map_evalRingHom_eval, hGe, ← hF, ← hpz]
    rw [one_smul, show u₀ + v = u by dsimp only [v]; abel])
  have hZ (u z) : ((P w).map (MvPolynomial.eval u)).eval z = 0 ↔ cone X (u + z • e) := by
    let f := (evalRingHom z).comp (Polynomial.mapRingHom (MvPolynomial.eval u))
    have H₁ := _root_.map_dvd f hGdiv
    have H₂ := _root_.map_dvd f hPdiv
    change f (P w) = 0 ↔ _
    rw [hF, ← hGe]
    change f (P w) = 0 ↔ f G = 0
    rw [map_pow] at H₁ H₂
    exact ⟨fun hz => by by_contra hn; exact pow_ne_zero _ hn (zero_dvd_iff.mp (hz ▸ H₂)),
      fun hz => by by_contra hn; exact pow_ne_zero _ hn (zero_dvd_iff.mp (hz ▸ H₁))⟩
  have hz₀ (u) : MvPolynomial.eval u ((P w).coeff 0) = 0 ↔ cone X u := by
    simpa only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, zero_smul, add_zero]
      using hZ u 0
  exact ⟨(P w).coeff 0, fun hp => hout ((hz₀ e).mp (by simp [hp])),
    homogeneous_from_vertical (P w) (hP w) hZ, fun u => (hz₀ u).symm⟩

end HyperplaneEquations

theorem OMA.solution : type_of% @OMA.S_mo_413598.main := by
  intro n hn X _ k h
  by_cases hk : 0 < k
  · obtain ⟨e, he⟩ := HyperplaneEquations.exists_outside h hk
    obtain ⟨p, hp, hpk, hzero⟩ := HyperplaneEquations.recover_degree hn h hk he
    refine ⟨LinearEquiv.refl ℂ _, p, hp, hpk, fun v hv => ?_⟩
    rw [← HyperplaneEquations.cone_iff hv]
    exact hzero v
  · have hk₀ : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    refine ⟨LinearEquiv.refl ℂ _, 1, one_ne_zero, MvPolynomial.isHomogeneous_one _ _, ?_⟩
    intro v hv
    simp only [map_one, one_ne_zero, iff_false]
    obtain ⟨ℓ, hℓ, hker⟩ := HyperplaneEquations.exists_hyperplane
      (fun _ : Unit => v) (by simp; omega)
    obtain ⟨p, e, hp, hpk, he⟩ := HyperplaneEquations.hyperplane_equation (h ℓ hℓ)
    let w : LinearMap.ker ℓ := ⟨v, hker ()⟩
    have hw : w ≠ 0 := fun hz => hv (congrArg Subtype.val hz)
    intro hvX
    have hz := (he w hw).mp ((HyperplaneEquations.cone_iff hv).mpr hvX)
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hpk.totalDegree hp)
    rw [hc, MvPolynomial.eval_C] at hz
    exact hp (by simpa [hz] using hc)

