import OMAStatements.S_mo_191450

open Polynomial
open scoped BigOperators
namespace OMA.S_mo_191450

variable {n : ℕ} (ω : Fin n → ℂ)

noncomputable def interpCut (i : Fin n) : Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase i, (X - C (ω j))

noncomputable def interpStep (i : Fin n) : Polynomial ℂ :=
  (X - C (ω i)) * interpCut ω i ^ 2

lemma interpStep_degree (i : Fin n) : (interpStep ω i).natDegree ≤ 2 * n - 1 := by
  have hc : (interpCut ω i).natDegree = n - 1 := by
    rw [interpCut, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (ω j))]
    simp
  have h := natDegree_mul_le (p := X - C (ω i)) (q := interpCut ω i ^ 2)
  rw [natDegree_X_sub_C, natDegree_pow, hc] at h
  have hi := i.isLt
  unfold interpStep
  omega

lemma interpCut_zero {i j : Fin n} (h : j ≠ i) : (interpCut ω i).eval (ω j) = 0 := by
  rw [interpCut, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (by simp)

lemma interpCut_nonzero (hw : Function.Injective ω) (i : Fin n) :
    (interpCut ω i).eval (ω i) ≠ 0 := by
  rw [interpCut, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun h => (Finset.mem_erase.mp hj).1 (hw h.symm)

lemma interpStep_eval (i j : Fin n) : (interpStep ω i).eval (ω j) = 0 := by
  by_cases h : j = i
  · subst j
    simp [interpStep]
  · simp [interpStep, interpCut_zero ω h]

lemma interpStep_deriv (i j : Fin n) : (interpStep ω i).derivative.eval (ω j) =
    if i = j then (interpCut ω i).eval (ω i) ^ 2 else 0 := by
  by_cases h : i = j
  · subst j
    simp [interpStep, derivative_mul, derivative_sub]
  · simp [interpStep, derivative_mul, derivative_sub, pow_two, interpCut_zero ω (Ne.symm h), h]

lemma interp_deriv (hw : Function.Injective ω) (d : ℕ) (hd : 2 * n - 1 ≤ d)
    (y : Fin n → ℂ) : ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧
      (∀ i, p.eval (ω i) = 0) ∧ (∀ i, p.derivative.eval (ω i) = y i) := by
  classical
  let a : Fin n → ℂ := fun i => y i / (interpCut ω i).eval (ω i) ^ 2
  refine ⟨∑ i, C (a i) * interpStep ω i, ?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans ((interpStep_degree ω i).trans hd)
  · intro i
    simp [eval_finsetSum, interpStep_eval]
  · intro i
    simp only [map_sum, eval_finsetSum, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_mul, eval_C, interpStep_deriv]
    rw [Finset.sum_eq_single i]
    · simp only [a]
      exact div_mul_cancel₀ _ (pow_ne_zero _ (interpCut_nonzero ω hw i))
    · intro j _ hj
      simp [hj]
    · simp

noncomputable def interpConstr (d : ℕ) (η : Fin n → ℂ) :
    degreeLT ℂ (d + 1) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun i =>
    ((leval (ω i)).comp derivative - η i • leval (ω i)).comp (degreeLT ℂ (d + 1)).subtype

lemma interp_bound {d : ℕ} {p : Polynomial ℂ} :
    p ∈ degreeLT ℂ (d + 1) ↔ p.natDegree ≤ d := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

lemma interpConstr_apply (d : ℕ) (η : Fin n → ℂ) (p : degreeLT ℂ (d + 1)) (i : Fin n) :
    interpConstr ω d η p i = (p : Polynomial ℂ).derivative.eval (ω i) -
      η i * (p : Polynomial ℂ).eval (ω i) := rfl

noncomputable def interpKerEquiv (d : ℕ) (η : Fin n → ℂ) :
    LinearMap.ker (interpConstr ω d η) ≃ₗ[ℂ] Z n d ω η := by
  have hj (p : degreeLT ℂ (d + 1)) : p ∈ LinearMap.ker (interpConstr ω d η) ↔
      ∀ i, (p : Polynomial ℂ).derivative.eval (ω i) = η i * (p : Polynomial ℂ).eval (ω i) := by
    rw [LinearMap.mem_ker]
    constructor
    · intro hp i
      exact sub_eq_zero.mp (congrFun hp i)
    · intro hp
      funext i
      exact sub_eq_zero.mpr (hp i)
  refine { toFun := fun p => ⟨p.1.1, ⟨interp_bound.mp p.1.2, (hj p.1).mp p.2⟩⟩
           invFun := fun p => ⟨⟨p.1, interp_bound.mpr p.2.1⟩, (hj _).mpr p.2.2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }

end OMA.S_mo_191450

open OMA.S_mo_191450

theorem OMA.solution : type_of% @OMA.S_mo_191450.main := by
  intro n d ω η hw hd
  have hs : Function.Surjective (interpConstr ω d η) := by
    intro y
    obtain ⟨p, hp, hv, hj⟩ := interp_deriv ω hw d hd y
    refine ⟨⟨p, interp_bound.mpr hp⟩, ?_⟩
    funext i
    simp [interpConstr_apply, hv i, hj i]
  have hf := (interpConstr ω d η).finrank_range_add_finrank_ker
  have hh : Module.finrank ℂ (degreeLT ℂ (d + 1)) = d + 1 := by
    simpa using (degreeLTEquiv ℂ (d + 1)).finrank_eq
  have hn : Module.finrank ℂ (Fin n → ℂ) = n := by simp
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hn, (interpKerEquiv ω d η).finrank_eq, hh] at hf
  omega
