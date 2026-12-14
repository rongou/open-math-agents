import OMAStatements.S_mo_461473

/-
Credit: @bigdegenenergy.
For affine polynomials the triangle inequality bounds the operator norm by the
sum of the coefficient norms. The scalar polydisc attains that sum: choose the
phase of each variable so that its term points in the direction of the constant
term (or any common direction if the constant term is zero).
The complementary assumption concerns degree at least two. Its constant is
at least one, so it also works for the affine estimate.
-/

namespace OMA.R_mo_461473_R1

open scoped BigOperators
open OMA.S_mo_461473 (evalOperators)

universe u

/-- The contractive estimate for affine polynomials, without commutativity. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    ∀ T : Fin n → H →L[ℂ] H, (∀ i, ‖T i‖ ≤ 1) →
      ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ 1 →
        ‖evalOperators T p‖ ≤
          sSup {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ r = ‖p.eval z‖}

/-- Open remainder: the uniform estimate restricted to degree at least two. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∀ T : Fin n → H →L[ℂ] H, (∀ i, ‖T i‖ ≤ 1) →
        (∀ i j, Commute (T i) (T j)) →
          ∀ p : MvPolynomial (Fin n) ℂ, 2 ≤ p.totalDegree →
            ‖evalOperators T p‖ ≤ C *
              sSup {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ r = ‖p.eval z‖}

section AffineProof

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

private lemma affine_eval_operators {n : ℕ} {H : Type u}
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

private lemma affine_bound {n : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Fin n → H →L[ℂ] H)
    (hT : ∀ i, ‖T i‖ ≤ 1) (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree ≤ 1) :
    ‖evalOperators T p‖ ≤
      sSup {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ r = ‖p.eval z‖} := by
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

/-- The affine special case is unconditional. -/
theorem affine_case : H1 := by
  intro n H _ _ T hT p hp
  exact affine_bound T hT p hp

end AffineProof

private lemma eval_intertwines {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Fin n → E →L[ℂ] E) (T : Fin n → H →L[ℂ] H) (f : E →ₗᵢ[ℂ] H)
    (hf : ∀ i y, f (S i y) = T i (f y)) (p : MvPolynomial (Fin n) ℂ) (y : E) :
    f (evalOperators S p y) = evalOperators T p (f y) := by
  have hpow (i : Fin n) (m : ℕ) (z : E) : f ((S i ^ m) z) = (T i ^ m) (f z) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change f (S i ((S i ^ m) z)) = T i ((T i ^ m) (f z))
      rw [hf, ih]
  have hprod (d : Fin n →₀ ℕ) (l : List (Fin n)) (z : E) :
      f ((l.map fun i => S i ^ d i).prod z) = (l.map fun i => T i ^ d i).prod (f z) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      change f ((S i ^ d i) ((l.map fun j => S j ^ d j).prod z)) =
        (T i ^ d i) ((l.map fun j => T j ^ d j).prod (f z))
      rw [hpow, ih]
  simp only [evalOperators, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    map_sum, map_smul, List.ofFn_eq_map]
  exact Finset.sum_congr rfl fun d _ => congrArg (p.coeff d • ·) (hprod d _ y)

-- The closed span of the word orbit of one vector is separable and invariant.
-- It can be represented in Type, independently of the ambient Hilbert space's universe.
private lemma small_orbit_model {n : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Fin n → H →L[ℂ] H) (x : H) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E),
      ∃ (f : E →ₗᵢ[ℂ] H) (S : Fin n → E →L[ℂ] E) (y : E),
        f y = x ∧ ∀ i z, f (S i z) = T i (f z) := by
  classical
  let orbit : List (Fin n) → H := fun l => (l.map T).prod x
  let V : Submodule ℂ H := Submodule.span ℂ (Set.range orbit)
  let K : Submodule ℂ H := V.topologicalClosure
  have hx : x ∈ K := V.le_topologicalClosure (Submodule.subset_span ⟨[], rfl⟩)
  have hV (i : Fin n) : Set.MapsTo (T i) (V : Set H) (V : Set H) := by
    have hle : V ≤ V.comap (T i).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (i :: l))
    exact fun z hz => hle hz
  have hK (i : Fin n) : ∀ z ∈ K, T i z ∈ K := (hV i).closure (T i).continuous
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure V).completeSpace_coe
  have hsep : TopologicalSpace.IsSeparable (K : Set H) :=
    ((Set.countable_range orbit).isSeparable.span (R := ℂ)).closure
  letI : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  obtain ⟨g, hg⟩ := KuratowskiEmbedding.exists_isometric_embedding K
  letI : Small.{0} K := small_of_injective hg.injective
  let E : Type := Shrink.{0} K
  let e₀ : E ≃ₗ[ℂ] K := Shrink.linearEquiv ℂ K
  letI : InnerProductSpace ℂ E := InnerProductSpace.induced e₀
  let e : E ≃ₗᵢ[ℂ] K := ⟨e₀, fun _ => rfl⟩
  letI : CompleteSpace E := e.toIsometryEquiv.completeSpace
  let f : E →ₗᵢ[ℂ] H := K.subtypeₗᵢ.comp e.toLinearIsometry
  let S : Fin n → E →L[ℂ] E := fun i =>
    e.symm.toLinearIsometry.toContinuousLinearMap.comp
      (((T i).restrict (hK i)).comp e.toLinearIsometry.toContinuousLinearMap)
  refine ⟨E, inferInstance, inferInstance, inferInstance, f, S, e.symm ⟨x, hx⟩, ?_, ?_⟩
  · simp [f]
  · intro i z
    change ((e (e.symm ((T i).restrict (hK i) (e z)))) : H) = T i ((e z : K) : H)
    rw [e.apply_symm_apply]
    rfl

private lemma lift_bound {n : ℕ} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Fin n → H →L[ℂ] H) (hT : ∀ i, ‖T i‖ ≤ 1)
    (hcomm : ∀ i j, Commute (T i) (T j)) (p : MvPolynomial (Fin n) ℂ) (B : ℝ)
    (hsmall : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      ∀ S : Fin n → E →L[ℂ] E, (∀ i, ‖S i‖ ≤ 1) → (∀ i j, Commute (S i) (S j)) →
        ‖evalOperators S p‖ ≤ B) : ‖evalOperators T p‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans
    (hsmall ℂ (fun _ => 0) (by simp) (by simp))
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  obtain ⟨E, hE, hI, hC, f, S, y, hxy, hf⟩ := small_orbit_model T x
  have hS (i : Fin n) : ‖S i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [← f.norm_map (S i z), hf, ← f.norm_map z]
    calc
      ‖T i (f z)‖ ≤ ‖T i‖ * ‖f z‖ := (T i).le_opNorm _
      _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _)
  have hScomm (i j : Fin n) : Commute (S i) (S j) := by
    show S i * S j = S j * S i
    ext z : 1
    apply f.injective
    change f (S i (S j z)) = f (S j (S i z))
    simp only [hf]
    exact congrArg (fun A : H →L[ℂ] H => A (f z)) (hcomm i j).eq
  rw [← hxy, ← eval_intertwines S T f hf p y, f.norm_map, f.norm_map]
  exact ((evalOperators S p).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (hsmall E S hS hScomm) (norm_nonneg _))

theorem main : H1 → H2 → type_of% @OMA.S_mo_461473.main := by
  intro h1 h2 n hn
  obtain ⟨C, hC, hhigh⟩ := h2 n hn
  refine ⟨C, hC, ?_⟩
  intro H _ _ _ T hT hcomm p
  apply lift_bound T hT hcomm p
  intro E _ _ _ S hS hScomm
  by_cases hp : p.totalDegree ≤ 1
  · have ha := h1 n E S hS p hp
    exact ha.trans (le_mul_of_one_le_left ((norm_nonneg _).trans ha) hC)
  · exact hhigh E S hS hScomm p (by omega)

end OMA.R_mo_461473_R1
