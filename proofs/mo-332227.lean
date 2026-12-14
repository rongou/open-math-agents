import OMAStatements.S_mo_332227

namespace OMA.P_mo_332227

open OMA.S_mo_332227

/-! ### Part 1: Linear retractions and dual surjectivity without finite-type assumptions -/

private theorem part1_retract_and_dual {K A B : Type} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (T : A →ₗ[K] B) (hT : Function.Injective T) :
    (∃ R : B →ₗ[K] A, R.comp T = LinearMap.id) ∧
    Function.Surjective (fun α : B →ₗ[K] K => α.comp T) := by
  obtain ⟨R, hRT⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.mpr hT)
  refine ⟨⟨R, hRT⟩, ?_⟩
  intro β
  refine ⟨β.comp R, ?_⟩
  dsimp only
  rw [LinearMap.comp_assoc, hRT, LinearMap.comp_id]

/-! ### Part 2: Functoriality and weighted homogeneity of `symMap` -/

private lemma linearForm_zero {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ) :
    linearForm d (0 : J d →₀ K) = 0 := by
  simp [linearForm]

private lemma linearForm_single {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ)
    (j : J d) (c : K) :
    linearForm d (Finsupp.single j c) = MvPolynomial.C c * MvPolynomial.X ⟨d, j⟩ := by
  simp [linearForm]

private lemma linearForm_add {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ)
    (u v : J d →₀ K) :
    linearForm d (u + v) = linearForm d u + linearForm d v := by
  unfold linearForm
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

private lemma linearForm_smul {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ)
    (c : K) (v : J d →₀ K) :
    linearForm d (c • v) = MvPolynomial.C c * linearForm d v := by
  induction v using Finsupp.induction with
  | zero => simp [linearForm_zero]
  | single_add j b w _ _ ih =>
      rw [smul_add, linearForm_add, linearForm_add, mul_add, ih]
      congr 1
      rw [Finsupp.smul_single, linearForm_single, linearForm_single, smul_eq_mul,
        map_mul, mul_assoc]

private lemma symMap_linearForm {K : Type} [CommSemiring K] {I J : ℕ → Type}
    (g : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K)) (d : ℕ) (v : I d →₀ K) :
    symMap g (linearForm d v) = linearForm d (g d v) := by
  induction v using Finsupp.induction with
  | zero => simp [linearForm_zero]
  | single_add i c w _ _ ih =>
      rw [linearForm_add, map_add, map_add, linearForm_add, ih]
      congr 1
      rw [linearForm_single, map_mul, symMap, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change MvPolynomial.C c * linearForm d (g d (Finsupp.single i 1)) =
        linearForm d (g d (Finsupp.single i c))
      rw [← linearForm_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma symMap_comp {K : Type} [CommSemiring K] {I J L : ℕ → Type}
    (g : ∀ d : ℕ, (J d →₀ K) →ₗ[K] (L d →₀ K))
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K)) :
    (symMap g).comp (symMap f) = symMap (fun d => (g d).comp (f d)) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨d, i⟩
  simp only [AlgHom.comp_apply, symMap, MvPolynomial.aeval_X]
  exact symMap_linearForm g d (f d (Finsupp.single i 1))

private lemma symMap_id {K : Type} [CommSemiring K] {I : ℕ → Type} :
    symMap (fun d : ℕ => (LinearMap.id : (I d →₀ K) →ₗ[K] (I d →₀ K))) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨d, i⟩
  simp [symMap, linearForm_single]

private lemma isWeightedHomog_zero {K : Type} [CommSemiring K] {I : ℕ → Type} (n : ℕ) :
    IsWeightedHomog n (0 : MvPolynomial (Σ d : ℕ, I d) K) := by
  intro m hm
  simp at hm

private lemma isWeightedHomog_add {K : Type} [CommSemiring K] {I : ℕ → Type} {n : ℕ}
    {p q : MvPolynomial (Σ d : ℕ, I d) K}
    (hp : IsWeightedHomog n p) (hq : IsWeightedHomog n q) :
    IsWeightedHomog n (p + q) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hm
  by_cases hpm : MvPolynomial.coeff m p = 0
  · rw [hpm, zero_add] at hm
    exact hq m (MvPolynomial.mem_support_iff.mpr hm)
  · exact hp m (MvPolynomial.mem_support_iff.mpr hpm)

private lemma isWeightedHomog_sum {K α : Type} [CommSemiring K] {I : ℕ → Type} {n : ℕ}
    (s : Finset α) (f : α → MvPolynomial (Σ d : ℕ, I d) K)
    (hf : ∀ a ∈ s, IsWeightedHomog n (f a)) :
    IsWeightedHomog n (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact isWeightedHomog_zero n
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isWeightedHomog_add (hf a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma isWeightedHomog_C {K : Type} [CommSemiring K] {I : ℕ → Type} (c : K) :
    IsWeightedHomog 0 (MvPolynomial.C c : MvPolynomial (Σ d : ℕ, I d) K) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · subst h0; simp
  · exact (hm rfl).elim

private lemma isWeightedHomog_X {K : Type} [CommSemiring K] {I : ℕ → Type}
    (d : ℕ) (i : I d) :
    IsWeightedHomog d (MvPolynomial.X ⟨d, i⟩ : MvPolynomial (Σ d : ℕ, I d) K) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with h
  · rw [← h]
    simp
  · exact (hm rfl).elim

private lemma weight_add {I : ℕ → Type} (m₁ m₂ : (Σ d : ℕ, I d) →₀ ℕ) :
    ((m₁ + m₂).sum fun v e => e * v.1) =
      (m₁.sum fun v e => e * v.1) + (m₂.sum fun v e => e * v.1) :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

private lemma isWeightedHomog_mul {K : Type} [CommSemiring K] {I : ℕ → Type}
    {n₁ n₂ : ℕ} {p q : MvPolynomial (Σ d : ℕ, I d) K}
    (hp : IsWeightedHomog n₁ p) (hq : IsWeightedHomog n₂ q) :
    IsWeightedHomog (n₁ + n₂) (p * q) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hm12 : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
  have hp1 : MvPolynomial.coeff m₁ p ≠ 0 := left_ne_zero_of_mul hne
  have hq2 : MvPolynomial.coeff m₂ q ≠ 0 := right_ne_zero_of_mul hne
  rw [← hm12, weight_add, hp m₁ (MvPolynomial.mem_support_iff.mpr hp1),
    hq m₂ (MvPolynomial.mem_support_iff.mpr hq2)]

private lemma isWeightedHomog_pow {K : Type} [CommSemiring K] {I : ℕ → Type}
    {d : ℕ} {p : MvPolynomial (Σ d : ℕ, I d) K} (hp : IsWeightedHomog d p) :
    ∀ e : ℕ, IsWeightedHomog (e * d) (p ^ e)
  | 0 => by
      simpa using isWeightedHomog_C (I := I) (1 : K)
  | e + 1 => by
      rw [pow_succ, Nat.add_mul, one_mul]
      exact isWeightedHomog_mul (isWeightedHomog_pow hp e) hp

private lemma isWeightedHomog_linearForm {K : Type} [CommSemiring K] {J : ℕ → Type}
    (d : ℕ) (v : J d →₀ K) :
    IsWeightedHomog d (linearForm d v) := by
  induction v using Finsupp.induction with
  | zero =>
      rw [linearForm_zero]
      exact isWeightedHomog_zero d
  | single_add j c w _ _ ih =>
      rw [linearForm_add, linearForm_single]
      refine isWeightedHomog_add ?_ ih
      simpa using isWeightedHomog_mul (isWeightedHomog_C c) (isWeightedHomog_X d j)

private lemma isWeightedHomog_symMap_prod {K : Type} [CommSemiring K] {I J : ℕ → Type}
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K))
    (m : (Σ d : ℕ, I d) →₀ ℕ) :
    IsWeightedHomog (m.sum fun v e => e * v.1)
      (m.prod fun v e => (symMap f (MvPolynomial.X v)) ^ e) := by
  induction m using Finsupp.induction with
  | zero =>
      simp only [Finsupp.sum_zero_index, Finsupp.prod_zero_index]
      simpa using isWeightedHomog_C (I := J) (1 : K)
  | single_add v e m' hv he ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul]),
        Finsupp.sum_single_index (by simp),
        Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => by simp [pow_add]),
        Finsupp.prod_single_index (by simp)]
      refine isWeightedHomog_mul ?_ ih
      have hv_hom : IsWeightedHomog v.1 (symMap f (MvPolynomial.X v)) := by
        simpa [symMap] using isWeightedHomog_linearForm v.1 (f v.1 (Finsupp.single v.2 1))
      exact isWeightedHomog_pow hv_hom e

private lemma isWeightedHomog_symMap {K : Type} [CommSemiring K] {I J : ℕ → Type}
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K))
    {n : ℕ} {p : MvPolynomial (Σ d : ℕ, I d) K} (hp : IsWeightedHomog n p) :
    IsWeightedHomog n (symMap f p) := by
  rw [p.as_sum, map_sum]
  refine isWeightedHomog_sum p.support _ (fun m hm => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  have hdeg : (m.sum fun v e => e * v.1) = n := hp m hm
  have hC : IsWeightedHomog 0 (symMap f (MvPolynomial.C (MvPolynomial.coeff m p))) := by
    simpa [symMap] using isWeightedHomog_C (I := J) (MvPolynomial.coeff m p)
  have hP : IsWeightedHomog n (m.prod fun v e => symMap f (MvPolynomial.X v ^ e)) := by
    have h1 := isWeightedHomog_symMap_prod f m
    rw [hdeg] at h1
    simpa only [map_pow] using h1
  simpa using isWeightedHomog_mul hC hP

private theorem part2_symMap {K : Type} [Field K] {I J : ℕ → Type}
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K))
    (hf : ∀ d : ℕ, Function.Injective (f d)) :
    (∃ Ψ : MvPolynomial (Σ d : ℕ, J d) K →ₐ[K] MvPolynomial (Σ d : ℕ, I d) K,
      Ψ.comp (symMap f) = AlgHom.id K _) ∧
    Function.Injective (symMap f) ∧
    (∀ n : ℕ, ∃ Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n,
      (∀ p : weightedHomogSubmodule K I n, (Φ p).1 = symMap f p.1) ∧
      Function.Injective Φ ∧
      Function.Surjective (fun α : weightedHomogSubmodule K J n →ₗ[K] K => α.comp Φ)) := by
  have hret : ∀ d : ℕ, ∃ r : (J d →₀ K) →ₗ[K] (I d →₀ K), r.comp (f d) = LinearMap.id :=
    fun d => (part1_retract_and_dual (f d) (hf d)).1
  choose r hr using hret
  have hcomp : (symMap r).comp (symMap f) = AlgHom.id K _ := by
    rw [symMap_comp]
    have hfun : (fun d => (r d).comp (f d)) = (fun d => LinearMap.id) := funext hr
    rw [hfun, symMap_id]
  have hinj : Function.Injective (symMap f) := by
    intro p₁ p₂ h
    have h1 := AlgHom.congr_fun hcomp p₁
    have h2 := AlgHom.congr_fun hcomp p₂
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1 h2
    rw [← h1, ← h2, h]
  refine ⟨⟨symMap r, hcomp⟩, hinj, ?_⟩
  intro n
  let Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n :=
    { toFun := fun p => ⟨symMap f p.1, isWeightedHomog_symMap f p.2⟩
      map_add' := fun p q => Subtype.ext (map_add (symMap f) p.1 q.1)
      map_smul' := fun c p => Subtype.ext (by simp) }
  have hΦ_inj : Function.Injective Φ := by
    intro p q hpq
    apply Subtype.ext
    exact hinj (congrArg Subtype.val hpq)
  exact ⟨Φ, fun _ => rfl, hΦ_inj, (part1_retract_and_dual Φ hΦ_inj).2⟩

private theorem part3_bo_btop {K : Type} [Field K] {J : ℕ → Type}
    (f : ∀ d : ℕ, (BOIndex d →₀ K) →ₗ[K] (J d →₀ K))
    (hf : ∀ d : ℕ, Function.Injective (f d)) :
    ∀ n : ℕ, ∃ Φ : weightedHomogSubmodule K BOIndex n →ₗ[K] weightedHomogSubmodule K J n,
      (∀ p : weightedHomogSubmodule K BOIndex n, (Φ p).1 = symMap f p.1) ∧
      Function.Injective Φ ∧
      Function.Surjective (fun α : weightedHomogSubmodule K J n →ₗ[K] K => α.comp Φ) :=
  (part2_symMap f hf).2.2

end OMA.P_mo_332227

theorem OMA.solution : type_of% @OMA.S_mo_332227.main := by
  exact ⟨fun T hT => OMA.P_mo_332227.part1_retract_and_dual T hT,
    fun f hf => OMA.P_mo_332227.part2_symMap f hf,
    fun f hf => OMA.P_mo_332227.part3_bo_btop f hf⟩
