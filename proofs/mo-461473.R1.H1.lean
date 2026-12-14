import OMAReductions.R_mo_461473_R1

/- Credit: @bigdegenenergy. -/

open scoped BigOperators
open OMA.S_mo_461473 (evalOperators)

private lemma affine_coeff_sum {n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree ≤ 1)
    (f : (Fin n →₀ ℕ) → M) :
    (∑ d ∈ p.support, p.coeff d • f d) =
      p.coeff 0 • f 0 + ∑ i : Fin n, p.coeff (Finsupp.single i 1) • f (Finsupp.single i 1) := by
  classical
  let e : Fin n → (Fin n →₀ ℕ) := fun i => Finsupp.single i 1
  have he : Function.Injective e := fun _ _ h => (Finsupp.single_left_inj one_ne_zero).mp h
  have hne : (0 : Fin n →₀ ℕ) ∉ Finset.univ.image e := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hz := congrArg (fun d : Fin n →₀ ℕ => d i) hi
    simp [e] at hz
  have hsub : p.support ⊆ insert 0 (Finset.univ.image e) := by
    intro d hd
    have hle := (MvPolynomial.le_totalDegree hd).trans hp
    by_cases hz : d.sum (fun _ k => k) = 0
    · have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hz
      simp [hd0]
    · have ho : d.sum (fun _ k => k) = 1 := by omega
      obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp ho
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  calc
    (∑ d ∈ p.support, p.coeff d • f d) =
        ∑ d ∈ insert 0 (Finset.univ.image e), p.coeff d • f d := by
      apply Finset.sum_subset hsub
      intro d _ hd
      rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
    _ = _ := by
      rw [Finset.sum_insert hne, Finset.sum_image he.injOn]

private lemma list_powers_zero {n : ℕ} {M : Type*} [Monoid M] (T : Fin n → M) :
    (List.ofFn fun j => T j ^ (0 : Fin n →₀ ℕ) j).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  simp

private lemma list_powers_single {n : ℕ} {M : Type*} [Monoid M] (T : Fin n → M)
    (i : Fin n) : (List.ofFn fun j => T j ^ Finsupp.single i 1 j).prod = T i := by
  classical
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single i]
  · simp [List.count_finRange]
  · intro j hj _
    simp [Finsupp.single_eq_of_ne hj]

private lemma affine_eval_operators {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Fin n → H →L[ℂ] H)
    (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree ≤ 1) :
    evalOperators T p = p.coeff 0 • (1 : H →L[ℂ] H) +
      ∑ i : Fin n, p.coeff (Finsupp.single i 1) • T i := by
  unfold evalOperators
  rw [affine_coeff_sum p hp (fun d => (List.ofFn fun j => T j ^ d j).prod)]
  simp only [list_powers_zero, list_powers_single]

private lemma affine_eval_scalar {n : ℕ} (z : Fin n → ℂ)
    (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree ≤ 1) :
    p.eval z = p.coeff 0 + ∑ i : Fin n, p.coeff (Finsupp.single i 1) * z i := by
  rw [MvPolynomial.eval_eq']
  simp_rw [← List.prod_ofFn]
  change (∑ d ∈ p.support, p.coeff d • (List.ofFn fun j => z j ^ d j).prod) = _
  rw [affine_coeff_sum p hp (fun d => (List.ofFn fun j => z j ^ d j).prod)]
  simp only [list_powers_zero, list_powers_single, smul_eq_mul, mul_one]

private lemma affine_norm_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (a : Fin n → ℂ) (v : E) (w : Fin n → E) (hv : ‖v‖ ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖c • v + ∑ i, a i • w i‖ ≤ ‖c‖ + ∑ i, ‖a i‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [norm_smul] using mul_le_mul_of_nonneg_left hv (norm_nonneg c)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa [norm_smul] using mul_le_mul_of_nonneg_left (hw i) (norm_nonneg (a i))

private lemma exists_phase (c : ℂ) : ∃ v : ℂ, ‖v‖ = 1 ∧ c = v * (‖c‖ : ℂ) := by
  by_cases hc : c = 0
  · exact ⟨1, by simp, by simp [hc]⟩
  have hn : ‖c‖ ≠ 0 := by simpa using hc
  refine ⟨c / (‖c‖ : ℂ), ?_, ?_⟩
  · simp [Complex.norm_real, hn]
  · exact (div_mul_cancel₀ _ (by exact_mod_cast hn)).symm

-- Choose the phases so that the constant term and all variable terms align.
private lemma affine_attains {n : ℕ} (c : ℂ) (a : Fin n → ℂ) :
    ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ ‖c + ∑ i, a i * z i‖ = ‖c‖ + ∑ i, ‖a i‖ := by
  classical
  obtain ⟨v, hv, hc⟩ := exists_phase c
  choose w hw ha using fun i => exists_phase (a i)
  let z : Fin n → ℂ := fun i => v / w i
  have hterm (i : Fin n) : a i * z i = v * (‖a i‖ : ℂ) := by
    have hwi : w i ≠ 0 := by
      intro he
      simpa [he] using hw i
    calc
      a i * z i = w i * (‖a i‖ : ℂ) * (v / w i) := congrArg (· * z i) (ha i)
      _ = v * (‖a i‖ : ℂ) := by field_simp
  refine ⟨z, fun i => by simp [z, hv, hw], ?_⟩
  simp_rw [hterm]
  have hsum : c + ∑ i, v * (‖a i‖ : ℂ) = v * (↑(‖c‖ + ∑ i, ‖a i‖) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum, ← hc]
  rw [hsum, norm_mul, hv, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem OMA.solution : OMA.R_mo_461473_R1.H1 := by
  intro n H _ _ T hT p hp
  let c := p.coeff 0
  let a : Fin n → ℂ := fun i => p.coeff (Finsupp.single i 1)
  have hbd : BddAbove {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ r = ‖p.eval z‖} := by
    refine ⟨‖c‖ + ∑ i, ‖a i‖, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    rw [affine_eval_scalar z p hp]
    simpa [c, a, smul_eq_mul] using affine_norm_bound c a (1 : ℂ) z (by simp) hz
  obtain ⟨z, hz, heval⟩ := affine_attains c a
  have hmem : ‖c‖ + ∑ i, ‖a i‖ ∈
      {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ r = ‖p.eval z‖} := by
    refine ⟨z, hz, ?_⟩
    rw [affine_eval_scalar z p hp]
    exact heval.symm
  apply le_trans _ (le_csSup hbd hmem)
  rw [affine_eval_operators T p hp]
  exact affine_norm_bound c a 1 T (ContinuousLinearMap.norm_id_le) hT
