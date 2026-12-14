import OMAStatements.S_oeis_a138549
import Mathlib
-- Credits: wE7 (Left to Solve team, 11 Dec 2026). Formalization of a known theorem: the moments of the t^2
-- coefficient of the characteristic polynomial of a Haar-random element of USp(6) (Kedlaya-Sutherland, arXiv 0803.4462,
-- Prop. 12; Weyl integration formula for USp(2g), Weyl / Katz-Sarnak). Proof route: Laplacian (Casimir) of USp(6) on
-- polynomial class functions + semicircle (Catalan) moment functional + triangularity; no Cayley transform.
namespace OMA.USp
open Matrix OMA.S_oeis_a138549

abbrev ι := Fin 3 ⊕ Fin 3
abbrev M6 := Matrix ι ι ℂ
noncomputable abbrev JJ : M6 := Matrix.J (Fin 3) ℂ

lemma unit_inv_coe (A : Matrix.unitaryGroup ι ℂ) : ((A⁻¹ : Matrix.unitaryGroup ι ℂ) : M6) = star (A : M6) := rfl

lemma inv_eq_star_of_unitary {A : M6} (hA : A ∈ Matrix.unitaryGroup ι ℂ) : A⁻¹ = star A :=
  Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hA)

lemma symp_inv_mem {A : M6} (hA : A ∈ Matrix.symplecticGroup (Fin 3) ℂ) :
    A⁻¹ ∈ Matrix.symplecticGroup (Fin 3) ℂ := by
  have h := (((⟨A, hA⟩ : Matrix.symplecticGroup (Fin 3) ℂ)⁻¹ : Matrix.symplecticGroup (Fin 3) ℂ)).2
  rwa [SymplecticGroup.coe_inv'] at h

/-- the unitary symplectic matrices, as a subgroup -/
def Ksub : Subgroup (Matrix.unitaryGroup ι ℂ) where
  carrier := {A | (A : M6) ∈ Matrix.symplecticGroup (Fin 3) ℂ}
  mul_mem' := fun {a b} ha hb => by
    show (a : M6) * (b : M6) ∈ Matrix.symplecticGroup (Fin 3) ℂ
    exact Submonoid.mul_mem _ ha hb
  one_mem' := by
    show (1 : M6) ∈ Matrix.symplecticGroup (Fin 3) ℂ
    exact Submonoid.one_mem _
  inv_mem' := fun {a} ha => by
    show star (a : M6) ∈ Matrix.symplecticGroup (Fin 3) ℂ
    rw [← inv_eq_star_of_unitary a.2]
    exact symp_inv_mem ha

lemma USp6_eq : USp6 = Ksub :=
  show Subgroup.closure (Ksub : Set (Matrix.unitaryGroup ι ℂ)) = Ksub from Subgroup.closure_eq Ksub

lemma mem_USp6 {A : Matrix.unitaryGroup ι ℂ} :
    A ∈ USp6 ↔ (A : M6) ∈ Matrix.symplecticGroup (Fin 3) ℂ := by
  rw [USp6_eq]; exact Iff.rfl

/-- the matrix of an element of `USp6` -/
abbrev mat (A : USp6) : M6 := ((A : Matrix.unitaryGroup ι ℂ) : M6)

lemma mat_mul (A B : USp6) : mat (A * B) = mat A * mat B := rfl

lemma mat_unitary (A : USp6) : mat A ∈ Matrix.unitaryGroup ι ℂ := (A : Matrix.unitaryGroup ι ℂ).2

lemma mat_symp (A : USp6) : mat A ∈ Matrix.symplecticGroup (Fin 3) ℂ := mem_USp6.mp A.2

/-! ### compactness -/

lemma isCompact_unitary : IsCompact (Matrix.unitaryGroup ι ℂ : Set M6) := by
  have hclosed : IsClosed (Matrix.unitaryGroup ι ℂ : Set M6) := by
    have heq : (Matrix.unitaryGroup ι ℂ : Set M6) = {U | U * star U = 1} := by
      ext U
      exact Matrix.mem_unitaryGroup_iff
    rw [heq]
    have hconj : Continuous (fun U : M6 => star U) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq (continuous_id.mul hconj) continuous_const
  have hbox : IsCompact
      (Set.univ.pi (fun _ : ι => Set.univ.pi (fun _ : ι => Metric.closedBall (0 : ℂ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset hclosed ?_
  intro (U : M6) hU i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

instance : CompactSpace (Matrix.unitaryGroup ι ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitary

lemma isClosed_symp : IsClosed {A : M6 | A ∈ Matrix.symplecticGroup (Fin 3) ℂ} := by
  have heq : {A : M6 | A ∈ Matrix.symplecticGroup (Fin 3) ℂ} = {A | A * JJ * Aᵀ = JJ} := by
    ext A; exact SymplecticGroup.mem_iff
  rw [heq]
  exact isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul
    continuous_id.matrix_transpose) continuous_const

lemma isClosed_USp6 : IsClosed (USp6 : Set (Matrix.unitaryGroup ι ℂ)) := by
  have : (USp6 : Set (Matrix.unitaryGroup ι ℂ)) =
      (fun A : Matrix.unitaryGroup ι ℂ => (A : M6)) ⁻¹' {A : M6 | A ∈ Matrix.symplecticGroup (Fin 3) ℂ} := by
    ext A; exact mem_USp6
  rw [this]
  exact isClosed_symp.preimage continuous_subtype_val

instance : CompactSpace USp6 :=
  isCompact_iff_compactSpace.mp isClosed_USp6.isCompact

lemma continuous_mat : Continuous mat :=
  continuous_subtype_val.comp continuous_subtype_val

/-- every continuous function of the matrix is bounded on `USp6` -/
lemma bounded_on (g : M6 → ℂ) (hg : Continuous g) : ∃ C, ∀ A : USp6, ‖g (mat A)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := USp6)).exists_bound_of_continuousOn
    (hg.comp continuous_mat).continuousOn
  exact ⟨C, fun A => hC A (Set.mem_univ _)⟩

/-! ### one-parameter subgroups `1 + sin s X + (1 - cos s) X²` -/

/-- the curve -/
noncomputable def ecurve (X : M6) (s : ℝ) : M6 :=
  1 + ((Real.sin s : ℝ) : ℂ) • X + ((1 - Real.cos s : ℝ) : ℂ) • (X * X)

lemma prodE (X : M6) (hX3 : X * X * X = -X) (a b c d : ℂ) :
    (1 + a • X + b • (X * X)) * (1 + c • X + d • (X * X)) =
      1 + (a + c - (a * d + b * c)) • X + (b + d + a * c - b * d) • (X * X) := by
  have h4 : X * X * (X * X) = -(X * X) := by
    rw [← mul_assoc, hX3, neg_mul]
  have h3' : X * (X * X) = -X := by rw [← mul_assoc, hX3]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [h3', hX3, h4]
  module

lemma star_ecurve (X : M6) (hXs : star X = -X) (s : ℝ) :
    star (ecurve X s) = 1 + (-((Real.sin s : ℝ) : ℂ)) • X + ((1 - Real.cos s : ℝ) : ℂ) • (X * X) := by
  simp only [ecurve, star_add, star_one, star_smul, star_mul, hXs, neg_mul_neg, Complex.star_def,
    Complex.conj_ofReal, neg_smul, smul_neg]

lemma ecurve_mul_star (X : M6) (hX3 : X * X * X = -X) (hXs : star X = -X) (s : ℝ) :
    ecurve X s * star (ecurve X s) = 1 := by
  rw [star_ecurve X hXs, ecurve, prodE X hX3]
  have h1 : ((Real.sin s : ℝ) : ℂ) + -((Real.sin s : ℝ) : ℂ) -
      (((Real.sin s : ℝ) : ℂ) * ((1 - Real.cos s : ℝ) : ℂ) +
        ((1 - Real.cos s : ℝ) : ℂ) * -((Real.sin s : ℝ) : ℂ)) = 0 := by ring
  have hc : ((1 - Real.cos s : ℝ) : ℂ) = 1 - ((Real.cos s : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  have hsc : ((Real.sin s : ℝ) : ℂ) ^ 2 + ((Real.cos s : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.sin_sq_add_cos_sq,
      Complex.ofReal_one]
  have h2 : ((1 - Real.cos s : ℝ) : ℂ) + ((1 - Real.cos s : ℝ) : ℂ) +
      ((Real.sin s : ℝ) : ℂ) * -((Real.sin s : ℝ) : ℂ) -
        ((1 - Real.cos s : ℝ) : ℂ) * ((1 - Real.cos s : ℝ) : ℂ) = 0 := by
    rw [hc]; linear_combination (-1 : ℂ) * hsc
  rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero]

lemma ecurve_unitary (X : M6) (hX3 : X * X * X = -X) (hXs : star X = -X) (s : ℝ) :
    ecurve X s ∈ Matrix.unitaryGroup ι ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (ecurve_mul_star X hX3 hXs s)

lemma ecurve_symp (X : M6) (hX3 : X * X * X = -X) (hXs : star X = -X) (hXt : Xᵀ = JJ * X * JJ)
    (s : ℝ) : ecurve X s ∈ Matrix.symplecticGroup (Fin 3) ℂ := by
  rw [SymplecticGroup.mem_iff]
  have hJ2 : JJ * JJ = -1 := J_squared (Fin 3) ℂ
  have hT : JJ * (ecurve X s)ᵀ = star (ecurve X s) * JJ := by
    rw [star_ecurve X hXs, ecurve]
    simp only [transpose_add, transpose_one, transpose_smul, transpose_mul, hXt]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hJ2]
    simp only [mul_assoc, hJ2]
    simp only [← mul_assoc, neg_mul, one_mul, mul_neg, neg_neg, smul_neg, neg_smul]
  rw [mul_assoc, hT, ← mul_assoc, ecurve_mul_star X hX3 hXs, one_mul]

/-- the curve as a path in `USp6` -/
noncomputable def ecurveG (X : M6) (hX3 : X * X * X = -X) (hXs : star X = -X)
    (hXt : Xᵀ = JJ * X * JJ) (s : ℝ) : USp6 :=
  ⟨⟨ecurve X s, ecurve_unitary X hX3 hXs s⟩, mem_USp6.mpr (ecurve_symp X hX3 hXs hXt s)⟩

lemma X_mul_ecurve (X : M6) (hX3 : X * X * X = -X) (s : ℝ) :
    X * ecurve X s = ((Real.cos s : ℝ) : ℂ) • X + ((Real.sin s : ℝ) : ℂ) • (X * X) := by
  simp only [ecurve, mul_add, mul_one, mul_smul_comm, ← mul_assoc, hX3, smul_neg]
  have : ((Real.cos s : ℝ) : ℂ) = 1 - ((1 - Real.cos s : ℝ) : ℂ) := by push_cast; ring
  rw [this, sub_smul, one_smul]
  abel

end OMA.USp

namespace OMA.USp
open MvPolynomial

/-! ### chain rules for polynomial substitutions -/

section Formal
variable {σ τ R : Type*} [CommRing R] [Fintype σ] [Fintype τ]

/-- first-order chain rule for `aeval` -/
lemma pderiv_aeval (φ : σ → MvPolynomial τ R) (F : MvPolynomial σ R) (j : τ) :
    pderiv j (aeval φ F) = ∑ s, aeval φ (pderiv s F) * pderiv j (φ s) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [map_add, map_add, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    have e : ∀ s, aeval φ (pderiv s (p * X i)) =
        (if i = s then aeval φ p else 0) + φ i * aeval φ (pderiv s p) := by
      intro s
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X]
      by_cases h : i = s
      · subst h; simp
      · simp [Pi.single_apply, Ne.symm h, h]
    simp only [e, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
    try ring

/-- the second-order operator `L H = Σ b_j ∂_j H + Σ c_jk ∂_j ∂_k H` -/
noncomputable def Lop (b : τ → MvPolynomial τ R) (c : τ → τ → MvPolynomial τ R)
    (H : MvPolynomial τ R) : MvPolynomial τ R :=
  ∑ j, b j * pderiv j H + ∑ j, ∑ k, c j k * pderiv j (pderiv k H)

/-- its carré du champ `Γ(F, G) = Σ c_jk ∂_j F ∂_k G` -/
noncomputable def Gop (c : τ → τ → MvPolynomial τ R) (F G : MvPolynomial τ R) : MvPolynomial τ R :=
  ∑ j, ∑ k, c j k * pderiv j F * pderiv k G

lemma sum4_swap {α : Type*} [AddCommMonoid α] (f : τ → τ → σ → σ → α) :
    ∑ j, ∑ k, ∑ s, ∑ t, f j k s t = ∑ s, ∑ t, ∑ j, ∑ k, f j k s t := by
  calc ∑ j, ∑ k, ∑ s, ∑ t, f j k s t = ∑ j, ∑ s, ∑ k, ∑ t, f j k s t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ j, ∑ k, ∑ t, f j k s t := Finset.sum_comm
    _ = ∑ s, ∑ j, ∑ t, ∑ k, f j k s t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ j, ∑ k, f j k s t := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum3_swap {α : Type*} [AddCommMonoid α] (f : τ → τ → σ → α) :
    ∑ j, ∑ k, ∑ s, f j k s = ∑ s, ∑ j, ∑ k, f j k s := by
  calc ∑ j, ∑ k, ∑ s, f j k s = ∑ j, ∑ s, ∑ k, f j k s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ j, ∑ k, f j k s := Finset.sum_comm

/-- second-order chain rule: if `L(φ s) = D Ψ(β s)` and `Γ(φ s, φ t) = D Ψ(γ s t)` then
`L(Ψ F) = D Ψ(L' F)` where `L'` has coefficients `β, γ`. -/
theorem Lop_aeval (b : τ → MvPolynomial τ R) (c : τ → τ → MvPolynomial τ R)
    (φ : σ → MvPolynomial τ R) (D : MvPolynomial τ R)
    (β : σ → MvPolynomial σ R) (γ : σ → σ → MvPolynomial σ R)
    (hβ : ∀ s, Lop b c (φ s) = D * aeval φ (β s))
    (hγ : ∀ s t, Gop c (φ s) (φ t) = D * aeval φ (γ s t)) (F : MvPolynomial σ R) :
    Lop b c (aeval φ F) = D * aeval φ (Lop β γ F) := by
  have h1 : ∀ j k, pderiv j (pderiv k (aeval φ F)) =
      ∑ s, ((∑ t, aeval φ (pderiv t (pderiv s F)) * pderiv j (φ t)) * pderiv k (φ s) +
        aeval φ (pderiv s F) * pderiv j (pderiv k (φ s))) := by
    intro j k
    rw [pderiv_aeval, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Derivation.leibniz, pderiv_aeval, smul_eq_mul, smul_eq_mul]
    ring
  have e1 : Lop b c (aeval φ F) =
      ∑ s, aeval φ (pderiv s F) * Lop b c (φ s) +
        ∑ s, ∑ t, aeval φ (pderiv t (pderiv s F)) * Gop c (φ t) (φ s) := by
    have T1 : ∑ j, b j * pderiv j (aeval φ F) =
        ∑ s, ∑ j, aeval φ (pderiv s F) * (b j * pderiv j (φ s)) := by
      simp only [pderiv_aeval, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have T23 : ∑ j, ∑ k, c j k * pderiv j (pderiv k (aeval φ F)) =
        ∑ s, ∑ j, ∑ k, aeval φ (pderiv s F) * (c j k * pderiv j (pderiv k (φ s))) +
        ∑ s, ∑ t, ∑ j, ∑ k, aeval φ (pderiv t (pderiv s F)) *
          (c j k * pderiv j (φ t) * pderiv k (φ s)) := by
      simp only [h1, Finset.mul_sum, Finset.sum_add_distrib, mul_add, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · rw [← sum3_swap]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      · rw [← sum4_swap]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [Lop, Gop, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [T1, T23]
    abel
  rw [e1]
  simp only [hβ, hγ]
  rw [Lop, map_add, map_sum, map_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul]; ring

end Formal

/-! ### analytic chain rule -/

lemma hasDerivAt_aeval {n : ℕ} (P : MvPolynomial (Fin n) ℚ) (u : ℝ → Fin n → ℂ) (u' : Fin n → ℂ)
    (s : ℝ) (hu : ∀ j, HasDerivAt (fun t => u t j) (u' j) s) :
    HasDerivAt (fun t => aeval (u t) P) (∑ j, aeval (u s) (pderiv j P) * u' j) s := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s ((algebraMap ℚ ℂ) a)
  | add p q hp hq =>
    have e : (fun t => aeval (u t) (p + q)) = fun t => aeval (u t) p + aeval (u t) q := by
      funext t; rw [map_add]
    rw [e]
    refine (hp.fun_add hq).congr_deriv ?_
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : (fun t => aeval (u t) (p * X i)) = fun t => aeval (u t) p * u t i := by
      funext t; rw [map_mul, aeval_X]
    rw [e]
    refine (hp.fun_mul (hu i)).congr_deriv ?_
    have e2 : ∀ j, aeval (u s) (pderiv j (p * X i)) =
        (if i = j then aeval (u s) p else 0) + u s i * aeval (u s) (pderiv j p) := by
      intro j
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X]
      by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_apply, Ne.symm h, h]
    simp only [e2, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    have h3 : ∑ j, u s i * aeval (u s) (pderiv j p) * u' j =
        (∑ j, aeval (u s) (pderiv j p) * u' j) * u s i := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3]; ring

lemma continuous_aeval {n : ℕ} (P : MvPolynomial (Fin n) ℚ) {Y : Type*} [TopologicalSpace Y]
    (u : Y → Fin n → ℂ) (hu : ∀ j, Continuous fun x => u x j) :
    Continuous fun x => aeval (u x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have e : (fun x => aeval (u x) (p + q)) = fun x => aeval (u x) p + aeval (u x) q := by
      funext x; rw [map_add]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : (fun x => aeval (u x) (p * X i)) = fun x => aeval (u x) p * u x i := by
      funext x; rw [map_mul, aeval_X]
    rw [e]; exact hp.mul (hu i)

end OMA.USp

namespace OMA.USp
open Matrix Polynomial

/-! ### `J`, inverses and traces of symplectic matrices -/

lemma JJ_sq : JJ * JJ = -1 := J_squared (Fin 3) ℂ

lemma JJ_t : JJᵀ = -JJ := J_transpose (Fin 3) ℂ

lemma JJ_mul_t : JJ * JJᵀ = 1 := by rw [JJ_t, mul_neg, JJ_sq, neg_neg]

lemma JJ_t_mul : JJᵀ * JJ = 1 := by rw [JJ_t, neg_mul, JJ_sq, neg_neg]

variable {A : M6}

lemma symp_eq (hA : A ∈ symplecticGroup (Fin 3) ℂ) : A * JJ * Aᵀ = JJ := SymplecticGroup.mem_iff.mp hA

lemma inv_symp (hA : A ∈ symplecticGroup (Fin 3) ℂ) : A⁻¹ = JJ * Aᵀ * JJᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← mul_assoc, ← mul_assoc, symp_eq hA, JJ_mul_t]

lemma conjJ_pow (M : M6) (k : ℕ) : (JJ * M * JJᵀ) ^ k = JJ * M ^ k * JJᵀ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, JJ_mul_t]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc JJ * M ^ k * JJᵀ * (JJ * M * JJᵀ) = JJ * M ^ k * (JJᵀ * JJ) * M * JJᵀ := by
          simp only [mul_assoc]
      _ = JJ * (M ^ k * M) * JJᵀ := by rw [JJ_t_mul, mul_one]; simp only [mul_assoc]

/-- `J (A^k)ᵀ Jᵀ = (A⁻¹)^k` -/
lemma conjJ_transpose_pow (hA : A ∈ symplecticGroup (Fin 3) ℂ) (k : ℕ) :
    JJ * (A ^ k)ᵀ * JJᵀ = A⁻¹ ^ k := by
  rw [inv_symp hA, conjJ_pow, transpose_pow]

lemma trace_conjJ (M : M6) : trace (JJ * M * JJᵀ) = trace M := by
  rw [trace_mul_comm, ← mul_assoc, JJ_t_mul, one_mul]

lemma trace_inv_pow (hA : A ∈ symplecticGroup (Fin 3) ℂ) (k : ℕ) :
    trace (A⁻¹ ^ k) = trace (A ^ k) := by
  rw [← conjJ_transpose_pow hA, trace_conjJ, trace_transpose]

/-! ### the characteristic polynomial of a symplectic matrix -/

lemma det_one (hA : A ∈ symplecticGroup (Fin 3) ℂ) : A.det = 1 := SymplecticGroup.det_eq_one hA

lemma charpoly_inv_eq (hA : A ∈ symplecticGroup (Fin 3) ℂ) : A⁻¹.charpoly = A.charpoly := by
  rw [inv_symp hA, mul_assoc, charpoly_mul_comm, mul_assoc, JJ_t_mul, mul_one, charpoly_transpose]

lemma charpoly_reverse (hA : A ∈ symplecticGroup (Fin 3) ℂ) : A.charpoly.reverse = A.charpoly := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [det_one hA]; exact isUnit_one)
  have h := charpoly_inv A hu
  rw [charpoly_inv_eq hA, det_one hA] at h
  rw [reverse_charpoly, h, Ring.inverse_one, map_one, mul_one, show Fintype.card ι = 6 from rfl]
  norm_num

lemma natDeg_charpoly : A.charpoly.natDegree = 6 := by
  rw [charpoly_natDegree_eq_dim]; rfl

lemma coeff_palin (hA : A ∈ symplecticGroup (Fin 3) ℂ) (k : ℕ) (hk : k ≤ 6) :
    A.charpoly.coeff k = A.charpoly.coeff (6 - k) := by
  conv_lhs => rw [← charpoly_reverse hA]
  rw [coeff_reverse, natDeg_charpoly, revAt_le hk]

lemma coeff6 : A.charpoly.coeff 6 = 1 := by
  have := (charpoly_monic A).coeff_natDegree
  rwa [natDeg_charpoly] at this

lemma coeff5 : A.charpoly.coeff 5 = -trace A := by
  have := trace_eq_neg_charpoly_coeff A
  have h6 : Fintype.card ι - 1 = 5 := rfl
  rw [h6] at this
  rw [this, neg_neg]

/-! #### the second coefficient: sum of `2 × 2` principal minors -/

lemma det2 (M : M6) (a b : ι) (hab : a ≠ b) :
    (M.submatrix (Subtype.val : ({a, b} : Finset ι) → ι) Subtype.val).det =
      M a a * M b b - M a b * M b a := by
  classical
  have hcard : Fintype.card ({a, b} : Finset ι) = 2 := by
    rw [Fintype.card_coe, Finset.card_pair hab]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply]
  have h0 : ((e 0 : ({a, b} : Finset ι)) : ι) = a ∨ ((e 0 : ({a, b} : Finset ι)) : ι) = b := by
    have := (e 0).2; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
  have h1 : ((e 1 : ({a, b} : Finset ι)) : ι) = a ∨ ((e 1 : ({a, b} : Finset ι)) : ι) = b := by
    have := (e 1).2; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
  have hne : ((e 0 : ({a, b} : Finset ι)) : ι) ≠ ((e 1 : ({a, b} : Finset ι)) : ι) := by
    intro h
    have := e.injective (Subtype.ext h)
    exact absurd this (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1]
  · rw [h0, h1]; ring
  · exact absurd (h0.trans h1.symm) hne

lemma maps_pairs : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
    ({p.1, p.2} : Finset ι) ∈ (Finset.univ : Finset ι).powersetCard 2 := by decide

lemma fiber_pairs : ∀ s ∈ (Finset.univ : Finset ι).powersetCard 2,
    ((Finset.univ : Finset ι).offDiag.filter (fun p => ({p.1, p.2} : Finset ι) = s)).card = 2 := by
  decide

lemma sum_pairs (f : Finset ι → ℂ) :
    ∑ p ∈ (Finset.univ : Finset ι).offDiag, f {p.1, p.2} =
      2 * ∑ s ∈ (Finset.univ : Finset ι).powersetCard 2, f s := by
  rw [← Finset.sum_fiberwise_of_maps_to maps_pairs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
    fiber_pairs s hs]
  simp

lemma coeff4 (M : M6) : M.charpoly.coeff 4 = (trace M ^ 2 - trace (M * M)) / 2 := by
  have h := charpoly_coeff_eq_sum_minors M 2 (by decide)
  have h4 : Fintype.card ι - 2 = 4 := rfl
  rw [h4] at h
  rw [h]
  have key : 2 * ∑ s ∈ (Finset.univ : Finset ι).powersetCard 2,
      (M.submatrix (Subtype.val : s → ι) Subtype.val).det = trace M ^ 2 - trace (M * M) := by
    rw [← sum_pairs (fun s => (M.submatrix (Subtype.val : s → ι) Subtype.val).det)]
    have e1 : ∑ p ∈ (Finset.univ : Finset ι).offDiag,
        (M.submatrix (Subtype.val : ({p.1, p.2} : Finset ι) → ι) Subtype.val).det =
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, (M p.1 p.1 * M p.2 p.2 - M p.1 p.2 * M p.2 p.1) :=
      Finset.sum_congr rfl fun p hp => det2 M p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    rw [e1]
    have hsplit := Finset.sum_union (Finset.disjoint_diag_offDiag (s := (Finset.univ : Finset ι)))
      (f := fun p : ι × ι => M p.1 p.1 * M p.2 p.2 - M p.1 p.2 * M p.2 p.1)
    rw [Finset.diag_union_offDiag] at hsplit
    have hdiag : ∑ p ∈ (Finset.univ : Finset ι).diag,
        (M p.1 p.1 * M p.2 p.2 - M p.1 p.2 * M p.2 p.1) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h := (Finset.mem_diag.mp hp).2
      rw [h]; ring
    rw [hdiag, zero_add] at hsplit
    rw [← hsplit, Finset.sum_product]
    simp only [trace, Matrix.diag, Matrix.mul_apply, sq, Finset.sum_mul_sum, Finset.sum_sub_distrib]
  rw [← key]; ring

/-! #### Cayley–Hamilton consequences: `tr A⁴, tr A⁵, tr A⁶` -/

/-- power sums `q k = tr (A^k)` -/
noncomputable abbrev q (A : M6) (k : ℕ) : ℂ := trace (A ^ k)

lemma CH_sum (A : M6) : ∑ k ∈ Finset.range 7, A.charpoly.coeff k • A ^ k = 0 := by
  have h := aeval_self_charpoly A
  rw [aeval_eq_sum_range, natDeg_charpoly] at h
  exact h

lemma CH_trace (hA : A ∈ symplecticGroup (Fin 3) ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range 7, A.charpoly.coeff k * trace (A⁻¹ ^ m * A ^ k) = 0 := by
  have h := congrArg (fun N => trace (A⁻¹ ^ m * N)) (CH_sum A)
  simp only [Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul, mul_zero,
    trace_zero] at h
  exact h

lemma trace_inv_pow_mul_pow (hA : A ∈ symplecticGroup (Fin 3) ℂ) (m k : ℕ) :
    trace (A⁻¹ ^ m * A ^ k) = q A (Int.natAbs ((k : ℤ) - m)) := by
  have hu : IsUnit A.det := by rw [det_one hA]; exact isUnit_one
  let u : (M6)ˣ := ⟨A, A⁻¹, Matrix.mul_nonsing_inv A hu, Matrix.nonsing_inv_mul A hu⟩
  have hinv : ((u⁻¹ : (M6)ˣ) : M6) = A⁻¹ := rfl
  have hval : ((u : (M6)ˣ) : M6) = A := rfl
  rcases le_total m k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : u⁻¹ ^ m * u ^ (m + d) = u ^ d := by rw [pow_add, inv_pow, inv_mul_cancel_left]
    have hc := congrArg Units.val h1
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hinv, hval] at hc
    have e : ((m + d : ℕ) : ℤ) - (m : ℤ) = (d : ℤ) := by push_cast; ring
    rw [hc, e]; simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : u⁻¹ ^ (k + d) * u ^ k = u⁻¹ ^ d := by group
    have hc := congrArg Units.val h1
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hinv, hval] at hc
    have e : (k : ℤ) - ((k + d : ℕ) : ℤ) = -(d : ℤ) := by push_cast; ring
    rw [hc, e, trace_inv_pow hA]; simp

lemma q_zero (A : M6) : q A 0 = 6 := by simp [q]

/-- the power sums `tr A⁴, tr A⁵, tr A⁶` of a symplectic matrix in terms of `tr A, tr A², tr A³` -/
lemma rel_q (hA : A ∈ symplecticGroup (Fin 3) ℂ) :
    q A 4 = (q A 1) ^ 4 / 6 - (q A 1) ^ 2 * q A 2 - 2 * (q A 1) ^ 2 + 4 * q A 1 * q A 3 / 3 +
        (q A 2) ^ 2 / 2 + 2 * q A 2 ∧
    q A 5 = (q A 1) ^ 5 / 6 - 5 * (q A 1) ^ 3 * q A 2 / 6 - 5 * (q A 1) ^ 3 / 2 +
        5 * (q A 1) ^ 2 * q A 3 / 6 + 5 * q A 1 * q A 2 / 2 + 5 * q A 1 + 5 * q A 2 * q A 3 / 6 ∧
    q A 6 = (q A 1) ^ 6 / 12 - (q A 1) ^ 4 * q A 2 / 4 - 3 * (q A 1) ^ 4 / 2 +
        (q A 1) ^ 3 * q A 3 / 3 - 3 * (q A 1) ^ 2 * (q A 2) ^ 2 / 4 + 6 * (q A 1) ^ 2 +
        q A 1 * q A 2 * q A 3 + (q A 2) ^ 3 / 4 + 3 * (q A 2) ^ 2 / 2 + (q A 3) ^ 2 / 3 - 6 := by
  have c0 : A.charpoly.coeff 0 = 1 := by rw [coeff_palin hA 0 (by norm_num)]; exact coeff6
  have c1 : A.charpoly.coeff 1 = -q A 1 := by
    rw [coeff_palin hA 1 (by norm_num)]; simp [q, coeff5]
  have c2 : A.charpoly.coeff 2 = (q A 1 ^ 2 - q A 2) / 2 := by
    rw [coeff_palin hA 2 (by norm_num)]; simp [q, coeff4, sq]
  have c4 : A.charpoly.coeff 4 = (q A 1 ^ 2 - q A 2) / 2 := by simp [q, coeff4, sq]
  have c5 : A.charpoly.coeff 5 = -q A 1 := by simp [q, coeff5]
  have c6 : A.charpoly.coeff 6 = 1 := coeff6
  have T := trace_inv_pow_mul_pow hA
  have E : ∀ m : ℕ, ∑ k ∈ Finset.range 7, A.charpoly.coeff k * q A (Int.natAbs ((k : ℤ) - m)) = 0 :=
    fun m => by rw [← CH_trace hA m]; exact Finset.sum_congr rfl fun k _ => by rw [T]
  have E3 := E 3
  have E2 := E 2
  have E1 := E 1
  have E0 := E 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at E3 E2 E1 E0
  norm_num at E3 E2 E1 E0
  rw [c0, c1, c2, c4, c5, c6, q_zero] at E3 E2 E1 E0
  refine ⟨?_, ?_, ?_⟩
  · linear_combination E2 - (q A 1 / 6) * E3
  · linear_combination E1 + q A 1 * E2 + (-(q A 1) ^ 2 / 6 - q A 2 / 6) * E3
  · linear_combination E0 + q A 1 * E1 + ((q A 1) ^ 2 + q A 2) / 2 * E2 -
      ((q A 1) ^ 3 + 3 * q A 1 * q A 2 + 2 * q A 3) / 12 * E3

end OMA.USp

namespace OMA.USp
open Matrix MeasureTheory OMA.S_oeis_a138549

/-! ### Haar measure: integrals of derivatives along one-parameter subgroups vanish -/

section Haar
variable [MeasurableSpace USp6] [BorelSpace USp6] (μ : Measure USp6)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

lemma integrable_of_cont (g : M6 → ℂ) (hg : Continuous g) :
    Integrable (fun A : USp6 => g (mat A)) μ :=
  (hg.comp continuous_mat).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma haar_deriv (E : ℝ → USp6) (g0 g1 : M6 → ℂ) (hg0 : Continuous g0) (hg1 : Continuous g1)
    (hd : ∀ A : USp6, ∀ s : ℝ,
      HasDerivAt (fun t => g0 (mat (E t) * mat A)) (g1 (mat (E s) * mat A)) s) :
    ∫ A, g1 (mat A) ∂μ = 0 := by
  have hconst : ∀ t, ∫ A, g0 (mat (E t) * mat A) ∂μ = ∫ A, g0 (mat A) ∂μ := fun t =>
    integral_mul_left_eq_self (fun A => g0 (mat A)) (E t)
  obtain ⟨C, hC⟩ := bounded_on g1 hg1
  have hcont : ∀ (g : M6 → ℂ), Continuous g → ∀ t,
      Continuous (fun A : USp6 => g (mat (E t) * mat A)) := fun g hg t =>
    hg.comp (continuous_const.mul continuous_mat)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t A => g0 (mat (E t) * mat A)) (F' := fun t A => g1 (mat (E t) * mat A))
    (bound := fun _ => C) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun t => (hcont g0 hg0 t).aestronglyMeasurable)
    ((hcont g0 hg0 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont g1 hg1 0).aestronglyMeasurable
    (ae_of_all _ fun A t _ => hC (E t * A))
    (integrable_const C)
    (ae_of_all _ fun A t _ => hd A t)
  have h2 : HasDerivAt (fun t => ∫ A, g0 (mat (E t) * mat A) ∂μ) 0 0 := by
    simp_rw [hconst]; exact hasDerivAt_const _ _
  have h3 := key.2.unique h2
  have h4 : ∫ A, g1 (mat (E 0) * mat A) ∂μ = ∫ A, g1 (mat A) ∂μ :=
    integral_mul_left_eq_self (fun A => g1 (mat A)) (E 0)
  rw [← h4]; exact h3

end Haar

/-! ### derivatives along `B s = ecurve X s * A` (operator norm on matrices) -/

section Deriv
open scoped Matrix.Norms.Operator

noncomputable def traceCLM : M6 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℝ ℂ)

lemma hasDerivAt_trace {f : ℝ → M6} {f' : M6} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun t => trace (f t)) (trace f') s :=
  traceCLM.hasFDerivAt.comp_hasDerivAt s h

lemma hasDerivAt_ecurve (X : M6) (hX3 : X * X * X = -X) (s : ℝ) :
    HasDerivAt (ecurve X) (X * ecurve X s) s := by
  rw [X_mul_ecurve X hX3 s]
  have h1 : HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) ((Real.cos s : ℝ) : ℂ) s :=
    (Real.hasDerivAt_sin s).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => ((1 - Real.cos t : ℝ) : ℂ)) ((Real.sin s : ℝ) : ℂ) s := by
    have := ((Real.hasDerivAt_cos s).const_sub 1).ofReal_comp
    simpa using this
  have h3 := ((h1.smul_const X).fun_add (h2.smul_const (X * X))).const_add (1 : M6)
  have e : ecurve X = fun t => 1 + (((Real.sin t : ℝ) : ℂ) • X + ((1 - Real.cos t : ℝ) : ℂ) • (X * X)) := by
    funext t; simp only [ecurve, add_assoc]
  rw [e]
  exact h3

/-- the moving matrix `B s = ecurve X s * A` -/
lemma hasDerivAt_B (X A : M6) (hX3 : X * X * X = -X) (s : ℝ) :
    HasDerivAt (fun t => ecurve X t * A) (X * (ecurve X s * A)) s := by
  rw [← mul_assoc]; exact (hasDerivAt_ecurve X hX3 s).mul_const A

variable {B : ℝ → M6} {X : M6} {s : ℝ}

lemma d_p1 (h : HasDerivAt B (X * B s) s) :
    HasDerivAt (fun t => trace (B t)) (trace (X * B s)) s := hasDerivAt_trace h

lemma d_p2 (h : HasDerivAt B (X * B s) s) :
    HasDerivAt (fun t => trace (B t * B t)) (2 * trace (X * (B s * B s))) s := by
  refine (hasDerivAt_trace (h.fun_mul h)).congr_deriv ?_
  rw [trace_add, mul_assoc, trace_mul_comm (B s) (X * B s), mul_assoc]
  ring

lemma d_p3 (h : HasDerivAt B (X * B s) s) :
    HasDerivAt (fun t => trace (B t * B t * B t)) (3 * trace (X * (B s * B s * B s))) s := by
  refine (hasDerivAt_trace ((h.fun_mul h).fun_mul h)).congr_deriv ?_
  simp only [add_mul, mul_add, trace_add]
  have e1 : trace (X * B s * B s * B s) = trace (X * (B s * B s * B s)) := by
    simp only [mul_assoc]
  have e2 : trace (B s * (X * B s) * B s) = trace (X * (B s * B s * B s)) := by
    calc trace (B s * (X * B s) * B s) = trace (B s * (B s * (X * B s))) := by rw [trace_mul_comm]
      _ = trace ((B s * B s) * (X * B s)) := by rw [mul_assoc]
      _ = trace ((X * B s) * (B s * B s)) := trace_mul_comm _ _
      _ = trace (X * (B s * B s * B s)) := by simp only [mul_assoc]
  have e3 : trace (B s * B s * (X * B s)) = trace (X * (B s * B s * B s)) := by
    rw [trace_mul_comm]; simp only [mul_assoc]
  rw [e1, e2, e3]; ring

lemma d_q1 (h : HasDerivAt B (X * B s) s) :
    HasDerivAt (fun t => trace (X * B t)) (trace (X * (X * B s))) s :=
  (hasDerivAt_trace ((hasDerivAt_const s X).fun_mul h)).congr_deriv (by simp)

lemma d_q2 (h : HasDerivAt B (X * B s) s) :
    HasDerivAt (fun t => trace (X * (B t * B t)))
      (trace (X * (X * (B s * B s))) + trace (X * (B s * (X * B s)))) s := by
  refine (hasDerivAt_trace ((hasDerivAt_const s X).fun_mul (h.fun_mul h))).congr_deriv ?_
  simp only [zero_mul, zero_add, mul_add, trace_add, mul_assoc]

lemma d_q3 (h : HasDerivAt B (X * B s) s) :
    HasDerivAt (fun t => trace (X * (B t * B t * B t)))
      (trace (X * (X * (B s * B s * B s))) + trace (X * (B s * (X * (B s * B s)))) +
        trace (X * (B s * B s * (X * B s)))) s := by
  refine (hasDerivAt_trace ((hasDerivAt_const s X).fun_mul ((h.fun_mul h).fun_mul h))).congr_deriv ?_
  simp only [zero_mul, zero_add, mul_add, add_mul, trace_add, mul_assoc]

end Deriv

end OMA.USp

namespace OMA.USp
open Matrix

/-! ### The 21 basis matrices of `sp(6) ∩ u(6)`, first over the Gaussian integers (decidable) -/

abbrev M3g := Matrix (Fin 3) (Fin 3) GaussianInt
abbrev M6g := Matrix ι ι GaussianInt

/-- the Gaussian integer `i` -/
def gI : GaussianInt := ⟨0, 1⟩

/-- elementary `3 × 3` matrix -/
def e3 (a b : Fin 3) : M3g := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

/-- block matrix `[[P, Q], [-Q̄, P̄]]` -/
def blkG (P Q : M3g) : M6g := Matrix.fromBlocks P Q (-(Q.map star)) (P.map star)

/-- the `(P, Q)` blocks of the 21 basis elements -/
def bPQ : Fin 21 → M3g × M3g := ![
  (gI • e3 0 0, 0), (gI • e3 1 1, 0), (gI • e3 2 2, 0),
  (e3 0 1 - e3 1 0, 0), (gI • (e3 0 1 + e3 1 0), 0),
  (e3 0 2 - e3 2 0, 0), (gI • (e3 0 2 + e3 2 0), 0),
  (e3 1 2 - e3 2 1, 0), (gI • (e3 1 2 + e3 2 1), 0),
  (0, e3 0 0), (0, gI • e3 0 0), (0, e3 1 1), (0, gI • e3 1 1), (0, e3 2 2), (0, gI • e3 2 2),
  (0, e3 0 1 + e3 1 0), (0, gI • (e3 0 1 + e3 1 0)),
  (0, e3 0 2 + e3 2 0), (0, gI • (e3 0 2 + e3 2 0)),
  (0, e3 1 2 + e3 2 1), (0, gI • (e3 1 2 + e3 2 1))]

/-- twice the Casimir weights -/
def bw2 : Fin 21 → ℤ := ![2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]

/-- the basis element over `ℤ[i]` -/
def bXg (i : Fin 21) : M6g := blkG (bPQ i).1 (bPQ i).2

theorem bXg_cube : ∀ i : Fin 21, bXg i * bXg i * bXg i = -bXg i := by decide +kernel

theorem bXg_star : ∀ i : Fin 21, (bXg i)ᴴ = -bXg i := by decide +kernel

theorem bXg_transpose : ∀ i : Fin 21,
    (bXg i)ᵀ = Matrix.J (Fin 3) GaussianInt * bXg i * Matrix.J (Fin 3) GaussianInt := by
  decide +kernel

theorem bXg_tensor : ∀ a b c d : ι,
    ∑ i : Fin 21, ((bw2 i : GaussianInt) * bXg i a b * bXg i c d) =
      2 * (Matrix.J (Fin 3) GaussianInt a c * Matrix.J (Fin 3) GaussianInt b d -
        if a = d ∧ b = c then 1 else 0) := by
  decide +kernel

end OMA.USp

namespace OMA.USp
open Matrix MvPolynomial MeasureTheory

/-! ### the 21 basis matrices over `ℂ` -/

/-- basis element -/
noncomputable def bX (i : Fin 21) : M6 := (bXg i).map GaussianInt.toComplex

/-- Casimir weight -/
noncomputable def bw (i : Fin 21) : ℂ := (bw2 i : ℂ) / 2

lemma bX_cube (i : Fin 21) : bX i * bX i * bX i = -bX i := by
  rw [bX, ← Matrix.map_mul, ← Matrix.map_mul, bXg_cube i,
    Matrix.map_neg _ (fun a => map_neg GaussianInt.toComplex a)]

lemma bX_star (i : Fin 21) : star (bX i) = -bX i := by
  rw [Matrix.star_eq_conjTranspose, bX, ← Matrix.conjTranspose_map _
    (fun x => GaussianInt.toComplex_star x), bXg_star i,
    Matrix.map_neg _ (fun a => map_neg GaussianInt.toComplex a)]

lemma bX_t (i : Fin 21) : (bX i)ᵀ = JJ * bX i * JJ := by
  rw [bX, ← Matrix.transpose_map, bXg_transpose i, Matrix.map_mul, Matrix.map_mul, Matrix.map_J]

lemma bX_tensor (a b c d : ι) :
    ∑ i : Fin 21, bw i * bX i a b * bX i c d = JJ a c * JJ b d - if a = d ∧ b = c then 1 else 0 := by
  have h := congrArg GaussianInt.toComplex (bXg_tensor a b c d)
  simp only [map_sum, map_mul, map_sub, map_intCast, map_ofNat] at h
  have hJ : ∀ x y : ι, GaussianInt.toComplex (Matrix.J (Fin 3) GaussianInt x y) = JJ x y := by
    intro x y
    have := congrFun (congrFun (Matrix.map_J (l := Fin 3) (R := GaussianInt)
      GaussianInt.toComplex) x) y
    simpa using this
  have hite : GaussianInt.toComplex (if a = d ∧ b = c then 1 else 0) =
      if a = d ∧ b = c then 1 else 0 := by split_ifs <;> simp
  rw [hJ, hJ, hite] at h
  simp only [bw, bX, Matrix.map_apply]
  rw [← mul_right_inj' (two_ne_zero (α := ℂ)), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- Casimir identity, matrix form -/
lemma cas_M (M : M6) :
    ∑ i : Fin 21, bw i • (bX i * M * bX i) = JJ * Mᵀ * JJ - trace M • (1 : M6) := by
  ext a d
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.transpose_apply, trace, Matrix.diag]
  have lhs : ∑ i : Fin 21, bw i * ∑ c, (∑ b, bX i a b * M b c) * bX i c d =
      ∑ b, ∑ c, (∑ i : Fin 21, bw i * bX i a b * bX i c d) * M b c := by
    calc ∑ i : Fin 21, bw i * ∑ c, (∑ b, bX i a b * M b c) * bX i c d =
          ∑ i : Fin 21, ∑ c, ∑ b, bw i * bX i a b * bX i c d * M b c := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ c, ∑ i : Fin 21, ∑ b, bw i * bX i a b * bX i c d * M b c := Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ i : Fin 21, bw i * bX i a b * bX i c d * M b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b, ∑ c, ∑ i : Fin 21, bw i * bX i a b * bX i c d * M b c := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
  rw [lhs]
  simp only [bX_tensor, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  · by_cases had : a = d
    · subst had
      simp only [true_and, ite_true, mul_one]
      exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_ite_eq]; simp
    · simp [had]

/-- Casimir identity, trace form -/
lemma cas_T (M : M6) :
    ∑ i : Fin 21, (bw i * trace (bX i * M)) • bX i = JJᵀ * Mᵀ * JJ - M := by
  ext c d
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, trace, Matrix.diag]
  have lhs : ∑ i : Fin 21, bw i * ∑ a, ∑ b, bX i a b * M b a * bX i c d =
      ∑ a, ∑ b, (∑ i : Fin 21, bw i * bX i a b * bX i c d) * M b a := by
    calc ∑ i : Fin 21, bw i * ∑ a, ∑ b, bX i a b * M b a * bX i c d =
          ∑ i : Fin 21, ∑ a, ∑ b, bw i * bX i a b * bX i c d * M b a := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ i : Fin 21, ∑ b, bw i * bX i a b * bX i c d * M b a := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i : Fin 21, bw i * bX i a b * bX i c d * M b a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
  have e0 : ∑ i : Fin 21, bw i * (∑ a, ∑ b, bX i a b * M b a) * bX i c d =
      ∑ i : Fin 21, bw i * ∑ a, ∑ b, bX i a b * M b a * bX i c d := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e0, lhs]
  simp only [bX_tensor, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_eq_single d (fun a _ had => by simp [had]) (by simp)]
    rw [Finset.sum_eq_single c (fun b _ hbc => by simp [hbc]) (by simp)]
    simp

lemma cas_tr1 (M N : M6) :
    ∑ i : Fin 21, bw i * trace (bX i * M * bX i * N) = trace (JJ * Mᵀ * JJ * N) - trace M * trace N := by
  have h := congrArg (fun K => trace (K * N)) (cas_M M)
  simp only [Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul, smul_eq_mul, sub_mul,
    trace_sub, one_mul] at h
  exact h

lemma cas_tr2 (M N : M6) :
    ∑ i : Fin 21, bw i * (trace (bX i * M) * trace (bX i * N)) =
      trace (JJᵀ * Mᵀ * JJ * N) - trace (M * N) := by
  have h := congrArg (fun K => trace (K * N)) (cas_T M)
  simp only [Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul, smul_eq_mul, sub_mul,
    trace_sub] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by ring

end OMA.USp

namespace OMA.USp
open Matrix MvPolynomial MeasureTheory OMA.S_oeis_a138549

/-! ### power sums, their first and second variations along `X` -/

/-- `(tr B, tr B², tr B³)` -/
noncomputable def pv (B : M6) : Fin 3 → ℂ := ![trace B, trace (B * B), trace (B * B * B)]

/-- first variation -/
noncomputable def qv (X B : M6) : Fin 3 → ℂ :=
  ![trace (X * B), 2 * trace (X * (B * B)), 3 * trace (X * (B * B * B))]

/-- second variation -/
noncomputable def rv (X B : M6) : Fin 3 → ℂ :=
  ![trace (X * (X * B)),
    2 * (trace (X * (X * (B * B))) + trace (X * (B * (X * B)))),
    3 * (trace (X * (X * (B * B * B))) + trace (X * (B * (X * (B * B)))) +
      trace (X * (B * B * (X * B))))]

lemma cmul {f g : M6 → M6} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun B => f B * g B := hf.mul hg

lemma ctr {f : M6 → M6} (hf : Continuous f) : Continuous fun B => trace (f B) := hf.matrix_trace

lemma cid : Continuous fun B : M6 => B := continuous_id

lemma cconst (X : M6) : Continuous fun _ : M6 => X := continuous_const

lemma cont_pv (j : Fin 3) : Continuous fun B : M6 => pv B j := by
  match j with
  | 0 => exact ctr cid
  | 1 => exact ctr (cmul cid cid)
  | 2 => exact ctr (cmul (cmul cid cid) cid)

lemma cont_qv (X : M6) (j : Fin 3) : Continuous fun B : M6 => qv X B j := by
  match j with
  | 0 => exact ctr (cmul (cconst X) cid)
  | 1 => exact continuous_const.mul (ctr (cmul (cconst X) (cmul cid cid)))
  | 2 => exact continuous_const.mul (ctr (cmul (cconst X) (cmul (cmul cid cid) cid)))

lemma cont_rv (X : M6) (j : Fin 3) : Continuous fun B : M6 => rv X B j := by
  match j with
  | 0 => exact ctr (cmul (cconst X) (cmul (cconst X) cid))
  | 1 =>
    exact continuous_const.mul ((ctr (cmul (cconst X) (cmul (cconst X) (cmul cid cid)))).add
      (ctr (cmul (cconst X) (cmul cid (cmul (cconst X) cid)))))
  | 2 =>
    exact continuous_const.mul (((ctr (cmul (cconst X) (cmul (cconst X) (cmul (cmul cid cid) cid)))).add
      (ctr (cmul (cconst X) (cmul cid (cmul (cconst X) (cmul cid cid)))))).add
      (ctr (cmul (cconst X) (cmul (cmul cid cid) (cmul (cconst X) cid)))))

section curve
variable (X A : M6) (hX3 : X * X * X = -X) (s : ℝ)
include hX3

lemma hpv : ∀ j, HasDerivAt (fun t => pv (ecurve X t * A) j) (qv X (ecurve X s * A) j) s := by
  have hB := hasDerivAt_B X A hX3 s
  intro j
  match j with
  | 0 => exact d_p1 hB
  | 1 => exact d_p2 hB
  | 2 => exact d_p3 hB

lemma hqv : ∀ j, HasDerivAt (fun t => qv X (ecurve X t * A) j) (rv X (ecurve X s * A) j) s := by
  have hB := hasDerivAt_B X A hX3 s
  intro j
  match j with
  | 0 => exact d_q1 hB
  | 1 => exact (d_q2 hB).const_mul 2
  | 2 => exact (d_q3 hB).const_mul 3

end curve

/-- the polynomial, its first and second variations -/
noncomputable def g0 (F : MvPolynomial (Fin 3) ℚ) (B : M6) : ℂ := aeval (pv B) F

noncomputable def g1 (F : MvPolynomial (Fin 3) ℚ) (X B : M6) : ℂ :=
  ∑ j, aeval (pv B) (pderiv j F) * qv X B j

noncomputable def g2 (F : MvPolynomial (Fin 3) ℚ) (X B : M6) : ℂ :=
  ∑ j, ((∑ k, aeval (pv B) (pderiv k (pderiv j F)) * qv X B k) * qv X B j +
    aeval (pv B) (pderiv j F) * rv X B j)

lemma cont_g1 (F : MvPolynomial (Fin 3) ℚ) (X : M6) : Continuous (g1 F X) :=
  continuous_finsetSum _ fun j _ => (continuous_aeval _ _ cont_pv).mul (cont_qv X j)

lemma cont_g2 (F : MvPolynomial (Fin 3) ℚ) (X : M6) : Continuous (g2 F X) :=
  continuous_finsetSum _ fun j _ =>
    ((continuous_finsetSum _ fun k _ => (continuous_aeval _ _ cont_pv).mul (cont_qv X k)).mul
      (cont_qv X j)).add ((continuous_aeval _ _ cont_pv).mul (cont_rv X j))

lemma hg1 (F : MvPolynomial (Fin 3) ℚ) (X A : M6) (hX3 : X * X * X = -X) (s : ℝ) :
    HasDerivAt (fun t => g1 F X (ecurve X t * A)) (g2 F X (ecurve X s * A)) s := by
  unfold g1 g2
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact (hasDerivAt_aeval (pderiv j F) _ _ s (hpv X A hX3 s)).mul (hqv X A hX3 s j)

section Haar
variable [MeasurableSpace USp6] [BorelSpace USp6] (μ : Measure USp6)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

lemma int_g2 (F : MvPolynomial (Fin 3) ℚ) (i : Fin 21) : ∫ A, g2 F (bX i) (mat A) ∂μ = 0 :=
  haar_deriv μ (ecurveG (bX i) (bX_cube i) (bX_star i) (bX_t i)) (g1 F (bX i)) (g2 F (bX i))
    (cont_g1 F _) (cont_g2 F _) (fun A s => hg1 F (bX i) (mat A) (bX_cube i) s)

end Haar

/-! ### the Casimir sums at a symplectic matrix -/

/-- polynomials for `tr A^n` (`n ≤ 6`) in terms of `tr A, tr A², tr A³` -/
noncomputable def Qp : ℕ → MvPolynomial (Fin 3) ℚ
  | 0 => 6
  | 1 => X 0
  | 2 => X 1
  | 3 => X 2
  | 4 => C (1 / 6) * X 0 ^ 4 - X 0 ^ 2 * X 1 - 2 * X 0 ^ 2 + C (4 / 3) * X 0 * X 2 +
      C (1 / 2) * X 1 ^ 2 + 2 * X 1
  | 5 => C (1 / 6) * X 0 ^ 5 - C (5 / 6) * X 0 ^ 3 * X 1 - C (5 / 2) * X 0 ^ 3 +
      C (5 / 6) * X 0 ^ 2 * X 2 + C (5 / 2) * X 0 * X 1 + 5 * X 0 + C (5 / 6) * X 1 * X 2
  | 6 => C (1 / 12) * X 0 ^ 6 - C (1 / 4) * X 0 ^ 4 * X 1 - C (3 / 2) * X 0 ^ 4 +
      C (1 / 3) * X 0 ^ 3 * X 2 - C (3 / 4) * X 0 ^ 2 * X 1 ^ 2 + 6 * X 0 ^ 2 +
      X 0 * X 1 * X 2 + C (1 / 4) * X 1 ^ 3 + C (3 / 2) * X 1 ^ 2 + C (1 / 3) * X 2 ^ 2 - 6
  | _ => 0

/-- `Γ(p_{k+1}, p_{j+1})` -/
noncomputable def Gp (k j : Fin 3) : MvPolynomial (Fin 3) ℚ :=
  C ((((k : ℕ) : ℚ) + 1) * (((j : ℕ) : ℚ) + 1)) *
    (Qp (Int.natAbs (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ))) - Qp ((k : ℕ) + (j : ℕ) + 2))

/-- `Ω p_{j+1}` -/
noncomputable def Op (j : Fin 3) : MvPolynomial (Fin 3) ℚ :=
  -C (((j : ℕ) : ℚ) + 1) * ∑ m ∈ Finset.range ((j : ℕ) + 1),
    (Qp m * Qp ((j : ℕ) + 1 - m) + Qp (Int.natAbs (2 * (m : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ))))

variable {A : M6}

lemma pv_q (A : M6) : pv A = ![q A 1, q A 2, q A 3] := by
  funext j
  match j with
  | 0 => simp [pv, q]
  | 1 => simp [pv, q, sq]
  | 2 => simp [pv, q, pow_succ, sq]

lemma aeval_Qp (hA : A ∈ symplecticGroup (Fin 3) ℂ) (n : ℕ) (hn : n ≤ 6) :
    aeval (pv A) (Qp n) = q A n := by
  obtain ⟨h4, h5, h6⟩ := rel_q hA
  rw [pv_q]
  interval_cases n
  · simp [Qp, q_zero]
  · simp [Qp]
  · simp [Qp]
  · simp [Qp]
  · simp [Qp, h4]; push_cast; ring
  · simp [Qp, h5]; push_cast; ring
  · simp [Qp, h6]; push_cast; ring

lemma qv_eq (X B : M6) (k : Fin 3) : qv X B k = (((k : ℕ) : ℂ) + 1) * trace (X * B ^ ((k : ℕ) + 1)) := by
  match k with
  | 0 =>
    show trace (X * B) = (((0 : ℕ) : ℂ) + 1) * trace (X * B ^ (0 + 1))
    rw [Nat.cast_zero, zero_add, one_mul, zero_add, pow_one]
  | 1 =>
    show 2 * trace (X * (B * B)) = (((1 : ℕ) : ℂ) + 1) * trace (X * B ^ (1 + 1))
    rw [show B ^ (1 + 1) = B * B from sq B, Nat.cast_one]; norm_num
  | 2 =>
    show 3 * trace (X * (B * B * B)) = (((2 : ℕ) : ℂ) + 1) * trace (X * B ^ (2 + 1))
    rw [show B ^ (2 + 1) = B * B * B by rw [pow_succ, sq]]; norm_num

lemma rv_eq (X B : M6) (j : Fin 3) : rv X B j =
    (((j : ℕ) : ℂ) + 1) * ∑ m ∈ Finset.range ((j : ℕ) + 1), trace (X * B ^ m * X * B ^ ((j : ℕ) + 1 - m)) := by
  match j with
  | 0 =>
    show trace (X * (X * B)) = (((0 : ℕ) : ℂ) + 1) * ∑ m ∈ Finset.range (0 + 1),
      trace (X * B ^ m * X * B ^ (0 + 1 - m))
    simp [mul_assoc]
  | 1 =>
    show 2 * (trace (X * (X * (B * B))) + trace (X * (B * (X * B)))) =
      (((1 : ℕ) : ℂ) + 1) * ∑ m ∈ Finset.range (1 + 1), trace (X * B ^ m * X * B ^ (1 + 1 - m))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_one]
    norm_num [sq, mul_assoc]
  | 2 =>
    show 3 * (trace (X * (X * (B * B * B))) + trace (X * (B * (X * (B * B)))) +
      trace (X * (B * B * (X * B)))) =
      (((2 : ℕ) : ℂ) + 1) * ∑ m ∈ Finset.range (2 + 1), trace (X * B ^ m * X * B ^ (2 + 1 - m))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [pow_succ, sq, mul_assoc]

lemma JtJ (M : M6) : JJᵀ * M * JJ = JJ * M * JJᵀ := by
  rw [JJ_t]; simp

lemma JJJ (M : M6) : JJ * M * JJ = -(JJ * M * JJᵀ) := by
  rw [JJ_t]; simp

lemma S1gen (hA : A ∈ symplecticGroup (Fin 3) ℂ) (a b : ℕ) :
    ∑ i : Fin 21, bw i * (trace (bX i * A ^ a) * trace (bX i * A ^ b)) =
      q A (Int.natAbs ((b : ℤ) - a)) - q A (a + b) := by
  rw [cas_tr2, JtJ, conjJ_transpose_pow hA, trace_inv_pow_mul_pow hA, ← pow_add]

lemma S2gen (hA : A ∈ symplecticGroup (Fin 3) ℂ) (a b : ℕ) :
    ∑ i : Fin 21, bw i * trace (bX i * A ^ a * bX i * A ^ b) =
      -q A (Int.natAbs ((b : ℤ) - a)) - q A a * q A b := by
  rw [cas_tr1, JJJ, conjJ_transpose_pow hA, neg_mul, trace_neg, trace_inv_pow_mul_pow hA]

lemma natAbs_le6 (a b : ℕ) (ha : a ≤ 6) (hb : b ≤ 6) : Int.natAbs ((a : ℤ) - b) ≤ 6 := by
  rcases Int.natAbs_eq ((a : ℤ) - b) with h | h <;> omega

lemma S1 (hA : A ∈ symplecticGroup (Fin 3) ℂ) (k j : Fin 3) :
    ∑ i : Fin 21, bw i * (qv (bX i) A k * qv (bX i) A j) = aeval (pv A) (Gp k j) := by
  simp only [qv_eq]
  have e : ∀ i : Fin 21, bw i * ((((k : ℕ) : ℂ) + 1) * trace (bX i * A ^ ((k : ℕ) + 1)) *
      ((((j : ℕ) : ℂ) + 1) * trace (bX i * A ^ ((j : ℕ) + 1)))) =
      ((((k : ℕ) : ℂ) + 1) * (((j : ℕ) : ℂ) + 1)) *
        (bw i * (trace (bX i * A ^ ((k : ℕ) + 1)) * trace (bX i * A ^ ((j : ℕ) + 1)))) :=
    fun i => by ring
  have hk := k.2
  have hj := j.2
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, S1gen hA, Gp, map_mul, map_sub,
    aeval_C, aeval_Qp hA _ (natAbs_le6 _ _ (by omega) (by omega)), aeval_Qp hA _ (by omega)]
  have hc : (algebraMap ℚ ℂ) ((((k : ℕ) : ℚ) + 1) * (((j : ℕ) : ℚ) + 1)) =
      (((k : ℕ) : ℂ) + 1) * (((j : ℕ) : ℂ) + 1) := by
    simp
  rw [hc]
  congr 2
  · congr 2; push_cast; ring
  · congr 1; ring

lemma S2 (hA : A ∈ symplecticGroup (Fin 3) ℂ) (j : Fin 3) :
    ∑ i : Fin 21, bw i * rv (bX i) A j = aeval (pv A) (Op j) := by
  simp only [rv_eq]
  have e : ∀ i : Fin 21, bw i * ((((j : ℕ) : ℂ) + 1) * ∑ m ∈ Finset.range ((j : ℕ) + 1),
      trace (bX i * A ^ m * bX i * A ^ ((j : ℕ) + 1 - m))) =
      (((j : ℕ) : ℂ) + 1) * ∑ m ∈ Finset.range ((j : ℕ) + 1),
        bw i * trace (bX i * A ^ m * bX i * A ^ ((j : ℕ) + 1 - m)) :=
    fun i => by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; ring_nf
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, Finset.sum_comm]
  have hj : (j : ℕ) < 3 := j.2
  calc (((j : ℕ) : ℂ) + 1) * ∑ m ∈ Finset.range ((j : ℕ) + 1), ∑ i : Fin 21,
        bw i * trace (bX i * A ^ m * bX i * A ^ ((j : ℕ) + 1 - m)) =
      (((j : ℕ) : ℂ) + 1) * ∑ m ∈ Finset.range ((j : ℕ) + 1),
        (-q A (Int.natAbs ((((j : ℕ) + 1 - m : ℕ) : ℤ) - m)) - q A m * q A ((j : ℕ) + 1 - m)) := by
        congr 1; exact Finset.sum_congr rfl fun m _ => S2gen hA m _
    _ = aeval (pv A) (Op j) := by
        simp only [Op, map_mul, map_neg, aeval_C, map_sum, map_add]
        rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
        simp only [map_natCast, map_one]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have habs : Int.natAbs ((((j : ℕ) + 1 - m : ℕ) : ℤ) - m) =
            Int.natAbs (2 * (m : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ)) := by
          rw [← Int.natAbs_neg]; congr 1; push_cast [Nat.cast_sub (by omega : m ≤ (j : ℕ) + 1)]; ring
        have b1 : Int.natAbs (2 * (m : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ)) ≤ 6 := by
          rcases Int.natAbs_eq (2 * (m : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ)) with h | h <;> omega
        rw [habs, aeval_Qp hA m (by omega), aeval_Qp hA _ (by omega), aeval_Qp hA _ b1]
        ring

end OMA.USp

namespace OMA.USp
open MvPolynomial

/-! ### the semicircle side: Catalan moment functional on `ℚ[x₀, x₁, x₂]` -/

/-- semicircle moments `∫ x^k dσ` (Catalan numbers at even `k`) -/
noncomputable def mom : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | k + 2 => 4 * (k + 1) / (k + 4) * mom k

lemma mom_rec (k : ℕ) : 4 * ((k : ℚ) + 1) * mom k = ((k : ℚ) + 4) * mom (k + 2) := by
  rw [show mom (k + 2) = 4 * (k + 1) / (k + 4) * mom k from rfl]
  field_simp

/-- weight of a monomial -/
noncomputable def wm (α : Fin 3 →₀ ℕ) : ℚ := ∏ i, mom (α i)

/-- the moment functional -/
noncomputable def Lam (P : MvPolynomial (Fin 3) ℚ) : ℚ :=
  Finsupp.linearCombination ℚ wm (AddMonoidAlgebra.coeff P)

lemma Lam_add (P Q : MvPolynomial (Fin 3) ℚ) : Lam (P + Q) = Lam P + Lam Q := by
  unfold Lam; rw [AddMonoidAlgebra.coeff_add, map_add]

lemma Lam_monomial (α : Fin 3 →₀ ℕ) (c : ℚ) : Lam (monomial α c) = c * wm α := by
  unfold Lam
  rw [show AddMonoidAlgebra.coeff (monomial α c : MvPolynomial (Fin 3) ℚ) = Finsupp.single α c from rfl,
    Finsupp.linearCombination_single, smul_eq_mul]

lemma Lam_zero : Lam 0 = 0 := by
  unfold Lam; rw [AddMonoidAlgebra.coeff_zero, map_zero]

lemma Lam_smul (r : ℚ) (P : MvPolynomial (Fin 3) ℚ) : Lam (r • P) = r * Lam P := by
  unfold Lam; rw [AddMonoidAlgebra.coeff_smul, map_smul, smul_eq_mul]

lemma Lam_neg (P : MvPolynomial (Fin 3) ℚ) : Lam (-P) = -Lam P := by
  have := Lam_smul (-1) P; simpa using this

lemma Lam_sub (P Q : MvPolynomial (Fin 3) ℚ) : Lam (P - Q) = Lam P - Lam Q := by
  rw [sub_eq_add_neg, Lam_add, Lam_neg, sub_eq_add_neg]

lemma Lam_sum {ι' : Type*} (s : Finset ι') (f : ι' → MvPolynomial (Fin 3) ℚ) :
    Lam (∑ i ∈ s, f i) = ∑ i ∈ s, Lam (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lam_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Lam_add, ih]

lemma X_eq_mon (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℚ) = monomial (Finsupp.single i 1) 1 := rfl

lemma pderiv_ofNat (i : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : MvPolynomial (Fin 3) ℚ) = 0 := by
  rw [← map_ofNat C n]; exact pderiv_C

lemma Lam_C_mul (c : ℚ) (P : MvPolynomial (Fin 3) ℚ) : Lam (C c * P) = c * Lam P := by
  rw [C_mul', Lam_smul]

lemma Lam_ofNat_mul (n : ℕ) [n.AtLeastTwo] (P : MvPolynomial (Fin 3) ℚ) :
    Lam ((OfNat.ofNat n : MvPolynomial (Fin 3) ℚ) * P) = (OfNat.ofNat n : ℚ) * Lam P := by
  rw [← map_ofNat C n, C_mul', Lam_smul]

lemma wm_split (β : Fin 3 →₀ ℕ) (j : Fin 3) :
    wm β = mom (β j) * ∏ i ∈ Finset.univ.erase j, mom (β i) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

lemma prod_erase_congr {β α : Fin 3 →₀ ℕ} {j : Fin 3} (h : ∀ i, i ≠ j → β i = α i) :
    ∏ i ∈ Finset.univ.erase j, mom (β i) = ∏ i ∈ Finset.univ.erase j, mom (α i) :=
  Finset.prod_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

/-- integration by parts for the semicircle law, in each variable -/
lemma Lam_ibp (j : Fin 3) (H : MvPolynomial (Fin 3) ℚ) :
    Lam ((4 - X j ^ 2) * pderiv j H - 3 * X j * H) = 0 := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, mul_add, add_sub_add_comm, Lam_add, hp, hq, add_zero]
  | monomial α c =>
    rw [pderiv_monomial]
    have hx2 : X j ^ 2 * monomial (α - Finsupp.single j 1) (c * α j) =
        monomial (Finsupp.single j 2 + (α - Finsupp.single j 1)) (c * α j) := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul]
    have hx1 : X j * monomial α c = monomial (Finsupp.single j 1 + α) c := by
      rw [X_eq_mon, monomial_mul, one_mul]
    rw [sub_mul, Lam_sub, Lam_sub, hx2, mul_assoc, hx1, Lam_ofNat_mul, Lam_ofNat_mul,
      Lam_monomial, Lam_monomial, Lam_monomial]
    set P := ∏ i ∈ Finset.univ.erase j, mom (α i)
    have off : ∀ (β : Fin 3 →₀ ℕ), (∀ i, i ≠ j → β i = α i) → wm β = mom (β j) * P :=
      fun β h => by rw [wm_split β j, prod_erase_congr h]
    have hA : wm (α - Finsupp.single j 1) = mom (α j - 1) * P := by
      rw [off]
      · simp
      · intro i hi; simp [Finsupp.single_apply, Ne.symm hi]
    have hB : wm (Finsupp.single j 2 + (α - Finsupp.single j 1)) = mom (2 + (α j - 1)) * P := by
      rw [off]
      · simp
      · intro i hi; simp [Finsupp.single_apply, Ne.symm hi]
    have hC : wm (Finsupp.single j 1 + α) = mom (1 + α j) * P := by
      rw [off]
      · simp
      · intro i hi; simp [Finsupp.single_apply, Ne.symm hi]
    rw [hA, hB, hC]
    rcases Nat.eq_zero_or_pos (α j) with h0 | hpos
    · rw [h0]; simp [mom]
    · obtain ⟨k, hk⟩ : ∃ k, α j = k + 1 := ⟨α j - 1, by omega⟩
      rw [hk, show k + 1 - 1 = k by omega, show 2 + k = k + 2 by omega,
        show 1 + (k + 1) = k + 2 by omega]
      have r := mom_rec k
      push_cast
      linear_combination (c * P) * r

/-! ### the radial operator in the `a`-variables (`a₁ = tr`, `a₂`, `a₃` = elementary symmetric) -/

/-- leading coefficients of `W` -/
def cW : Fin 3 → ℚ := ![7, 12, 15]

/-- lower part of `W` -/
noncomputable def Wr : Fin 3 → MvPolynomial (Fin 3) ℚ := ![0, C 12, C 8 * X 0]

/-- leading coefficients of `G` -/
def cG : Fin 3 → Fin 3 → ℚ := ![![1, 1, 1], ![1, 2, 2], ![1, 2, 3]]

/-- lower part of `G` -/
noncomputable def Gr : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![![C 2 * X 1 + C 6, C 5 * X 0 + C 3 * X 2, C 8 * X 1],
    ![C 5 * X 0 + C 3 * X 2, C 4 * X 0 ^ 2 + C 2 * X 0 * X 2 + C 4 * X 1 + C 6, C 6 * X 0 * X 1 + C 10 * X 0],
    ![C 8 * X 1, C 6 * X 0 * X 1 + C 10 * X 0, C 8 * X 0 ^ 2 + C 4 * X 1 ^ 2 + C 12]]

/-- `W_s = Ω a_s` -/
noncomputable def Wa (s : Fin 3) : MvPolynomial (Fin 3) ℚ := -C (cW s) * X s + Wr s

/-- `G_st = Γ(a_s, a_t)` -/
noncomputable def Ga (s t : Fin 3) : MvPolynomial (Fin 3) ℚ := -C (cG s t) * X s * X t + Gr s t

/-! ### the `x`-side (eigenvalue coordinates `x_j = 2 cos θ_j`) -/

/-- `a(x) = (e₁, 3 + e₂, e₃ + 2 e₁)` -/
noncomputable def Ax : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![X 0 + X 1 + X 2, C 3 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2,
    X 0 * X 1 * X 2 + C 2 * (X 0 + X 1 + X 2)]

/-- Vandermonde -/
noncomputable def Dl : MvPolynomial (Fin 3) ℚ := (X 1 - X 0) * (X 2 - X 0) * (X 2 - X 1)

/-- Vandermonde squared -/
noncomputable def D2 : MvPolynomial (Fin 3) ℚ := Dl ^ 2

noncomputable def bx (j : Fin 3) : MvPolynomial (Fin 3) ℚ :=
  (4 - X j ^ 2) * pderiv j D2 - 3 * X j * D2

noncomputable def cx (j k : Fin 3) : MvPolynomial (Fin 3) ℚ :=
  if j = k then D2 * (4 - X j ^ 2) else 0

lemma hbetax (s : Fin 3) : Lop bx cx (Ax s) = D2 * aeval Ax (Wa s) := by
  apply MvPolynomial.funext; intro x
  fin_cases s <;>
  simp [Lop, Fin.sum_univ_three, Ax, Wa, Wr, cW, bx, cx, D2, Dl, Derivation.leibniz,
      Derivation.leibniz_pow, pderiv_X, Pi.single_apply, smul_eq_mul, nsmul_eq_mul, pderiv_ofNat] <;>
  ring

lemma hgammax (s t : Fin 3) : Gop cx (Ax s) (Ax t) = D2 * aeval Ax (Ga s t) := by
  apply MvPolynomial.funext; intro x
  fin_cases s <;> fin_cases t <;>
  simp [Gop, Fin.sum_univ_three, Ax, Ga, Gr, cG, cx, D2, Dl, Derivation.leibniz, pderiv_X, smul_eq_mul, nsmul_eq_mul, pderiv_ofNat,
      Pi.single_apply] <;>
  ring

lemma Lop_x (H : MvPolynomial (Fin 3) ℚ) :
    Lop bx cx H = ∑ j, ((4 - X j ^ 2) * pderiv j (D2 * pderiv j H) - 3 * X j * (D2 * pderiv j H)) := by
  simp only [Lop, cx, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bx, Derivation.leibniz, smul_eq_mul]
  ring

/-- the semicircle functional on `a`-polynomials -/
noncomputable def Jf (F : MvPolynomial (Fin 3) ℚ) : ℚ := Lam (D2 * aeval Ax F) / 6

lemma Jf_Lop (F : MvPolynomial (Fin 3) ℚ) : Jf (Lop Wa Ga F) = 0 := by
  have h := Lop_aeval bx cx Ax D2 Wa Ga hbetax hgammax F
  rw [Jf, ← h, Lop_x, Lam_sum, Finset.sum_eq_zero (fun j _ => Lam_ibp j _), zero_div]

end OMA.USp

namespace OMA.USp
open MvPolynomial

/-! ### triangularity of the radial operator: weights `3, 5, 6` (dominance order) -/

/-- weights of `a₁, a₂, a₃` -/
def wv : Fin 3 → ℕ := ![3, 5, 6]

/-- weight of a monomial -/
def wt (β : Fin 3 →₀ ℕ) : ℕ := ∑ i, wv i * β i

lemma wt_add (β γ : Fin 3 →₀ ℕ) : wt (β + γ) = wt β + wt γ := by
  simp [wt, mul_add, Finset.sum_add_distrib]

lemma wt_single (i : Fin 3) (n : ℕ) : wt (Finsupp.single i n) = wv i * n := by
  simp [wt, Finsupp.single_apply]

lemma wt_zero : wt 0 = 0 := by simp [wt]

/-- all monomials have weight `≤ n` -/
def Le (n : ℕ) (P : MvPolynomial (Fin 3) ℚ) : Prop := ∀ β ∈ P.support, wt β ≤ n

/-- all monomials have weight `< n` -/
def Lt (n : ℕ) (P : MvPolynomial (Fin 3) ℚ) : Prop := ∀ β ∈ P.support, wt β < n

lemma Le_C (c : ℚ) : Le 0 (C c) := by
  intro β hβ
  rw [mem_support_iff, coeff_C] at hβ
  split_ifs at hβ with h
  · rw [← h, wt_zero]
  · exact absurd rfl hβ

lemma Le_X (i : Fin 3) : Le (wv i) (X i) := by
  intro β hβ
  rw [mem_support_iff, coeff_X'] at hβ
  split_ifs at hβ with h
  · rw [← h, wt_single, mul_one]
  · exact absurd rfl hβ

lemma Le_add {n : ℕ} {P Q : MvPolynomial (Fin 3) ℚ} (hP : Le n P) (hQ : Le n Q) : Le n (P + Q) := by
  classical
  intro β hβ
  rcases Finset.mem_union.mp (support_add hβ) with h | h
  · exact hP β h
  · exact hQ β h

lemma Le_mul {a b : ℕ} {P Q : MvPolynomial (Fin 3) ℚ} (hP : Le a P) (hQ : Le b Q) :
    Le (a + b) (P * Q) := by
  classical
  intro β hβ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hβ)
  rw [wt_add]; exact Nat.add_le_add (hP x hx) (hQ y hy)

lemma Le_mono {a b : ℕ} {P : MvPolynomial (Fin 3) ℚ} (h : a ≤ b) (hP : Le a P) : Le b P :=
  fun β hβ => (hP β hβ).trans h

lemma Lt_of_Le {a n : ℕ} {P : MvPolynomial (Fin 3) ℚ} (hP : Le a P) (h : a < n) : Lt n P :=
  fun β hβ => (hP β hβ).trans_lt h

lemma Lt_zero (n : ℕ) : Lt n 0 := by intro β hβ; simp at hβ

lemma Lt_add {n : ℕ} {P Q : MvPolynomial (Fin 3) ℚ} (hP : Lt n P) (hQ : Lt n Q) : Lt n (P + Q) := by
  classical
  intro β hβ
  rcases Finset.mem_union.mp (support_add hβ) with h | h
  · exact hP β h
  · exact hQ β h

lemma Lt_sum {ι' : Type*} (s : Finset ι') (f : ι' → MvPolynomial (Fin 3) ℚ) {n : ℕ}
    (h : ∀ i ∈ s, Lt n (f i)) : Lt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lt_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Lt_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Lt_mul {a b : ℕ} {P Q : MvPolynomial (Fin 3) ℚ} (hP : Lt a P) (hQ : Le b Q) :
    Lt (a + b) (P * Q) := by
  classical
  intro β hβ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hβ)
  rw [wt_add]; exact Nat.add_lt_add_of_lt_of_le (hP x hx) (hQ y hy)

lemma Le_monomial (β : Fin 3 →₀ ℕ) (c : ℚ) : Le (wt β) (monomial β c) := by
  classical
  intro γ hγ
  rw [mem_support_iff, coeff_monomial] at hγ
  split_ifs at hγ with h
  · rw [h]
  · exact absurd rfl hγ

lemma wt_tsub (α : Fin 3 →₀ ℕ) (s : Fin 3) (h : 1 ≤ α s) :
    wt (α - Finsupp.single s 1) = wt α - wv s := by
  have hle : Finsupp.single s 1 ≤ α := by rw [Finsupp.single_le_iff]; exact h
  have e : α = (α - Finsupp.single s 1) + Finsupp.single s 1 := (tsub_add_cancel_of_le hle).symm
  conv_rhs => rw [e]
  rw [wt_add, wt_single, mul_one, Nat.add_sub_cancel]

lemma le_wt (α : Fin 3 →₀ ℕ) (s : Fin 3) (h : 1 ≤ α s) : wv s ≤ wt α := by
  have hle : Finsupp.single s 1 ≤ α := by rw [Finsupp.single_le_iff]; exact h
  have e : α = (α - Finsupp.single s 1) + Finsupp.single s 1 := (tsub_add_cancel_of_le hle).symm
  rw [e, wt_add, wt_single, mul_one]; omega

/-- first derivative of a monomial -/
lemma pd1 (α : Fin 3 →₀ ℕ) (s : Fin 3) :
    pderiv s (monomial α (1 : ℚ)) = monomial (α - Finsupp.single s 1) (α s : ℚ) := by
  rw [pderiv_monomial, one_mul]

lemma pd2 (α : Fin 3 →₀ ℕ) (s t : Fin 3) :
    pderiv s (pderiv t (monomial α (1 : ℚ))) =
      monomial (α - Finsupp.single t 1 - Finsupp.single s 1)
        ((α t : ℚ) * (((α - Finsupp.single t 1 : Fin 3 →₀ ℕ) s : ℕ) : ℚ)) := by
  rw [pd1, pderiv_monomial]

/-! #### Euler identities -/

lemma euler1 (α : Fin 3 →₀ ℕ) (s : Fin 3) :
    X s * pderiv s (monomial α (1 : ℚ)) = (α s : ℚ) • monomial α 1 := by
  rw [pd1, X_eq_mon, monomial_mul, one_mul, smul_monomial, smul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos (α s) with h | h
  · simp [h]
  · have hle : Finsupp.single s 1 ≤ α := by rw [Finsupp.single_le_iff]; exact h
    rw [add_tsub_cancel_of_le hle]

lemma euler2 (α : Fin 3 →₀ ℕ) (s t : Fin 3) :
    X s * X t * pderiv s (pderiv t (monomial α (1 : ℚ))) =
      ((α t : ℚ) * (((α - Finsupp.single t 1 : Fin 3 →₀ ℕ) s : ℕ) : ℚ)) • monomial α 1 := by
  have h1 : pderiv t (monomial α (1 : ℚ)) = (α t : ℚ) • monomial (α - Finsupp.single t 1) 1 := by
    rw [pd1, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, Derivation.map_smul, mul_smul_comm,
    show X s * X t * pderiv s (monomial (α - Finsupp.single t 1) (1 : ℚ)) =
      X t * (X s * pderiv s (monomial (α - Finsupp.single t 1) 1)) by ring,
    euler1, mul_smul_comm, smul_smul]
  rcases Nat.eq_zero_or_pos (α t) with h | h
  · simp [h]
  · congr 1
    have hle : Finsupp.single t 1 ≤ α := by rw [Finsupp.single_le_iff]; exact h
    rw [X_eq_mon, monomial_mul, one_mul, add_tsub_cancel_of_le hle]

/-! #### the decomposition `Ω (a^α) = -c(α) a^α + (lower)` -/

/-- the eigenvalue `c(α) = |λ|² + 2⟨λ, ρ⟩` -/
noncomputable def cc (α : Fin 3 →₀ ℕ) : ℚ :=
  ∑ s, cW s * α s + ∑ s, ∑ t, cG s t * ((α t : ℚ) * (((α - Finsupp.single t 1 : Fin 3 →₀ ℕ) s : ℕ) : ℚ))

/-- the lower part -/
noncomputable def Rm (α : Fin 3 →₀ ℕ) : MvPolynomial (Fin 3) ℚ :=
  ∑ s, Wr s * pderiv s (monomial α 1) + ∑ s, ∑ t, Gr s t * pderiv s (pderiv t (monomial α 1))

lemma Lop_mon (α : Fin 3 →₀ ℕ) :
    Lop Wa Ga (monomial α 1) = -(cc α) • monomial α 1 + Rm α := by
  have h1 : ∀ s, Wa s * pderiv s (monomial α (1 : ℚ)) =
      -(cW s * α s) • monomial α 1 + Wr s * pderiv s (monomial α 1) := by
    intro s
    rw [Wa, add_mul, mul_assoc, euler1, neg_mul, C_mul', smul_smul, neg_smul]
  have h2 : ∀ s t, Ga s t * pderiv s (pderiv t (monomial α (1 : ℚ))) =
      -(cG s t * ((α t : ℚ) * (((α - Finsupp.single t 1 : Fin 3 →₀ ℕ) s : ℕ) : ℚ))) • monomial α 1 +
        Gr s t * pderiv s (pderiv t (monomial α 1)) := by
    intro s t
    rw [Ga, add_mul, show -C (cG s t) * X s * X t * pderiv s (pderiv t (monomial α (1 : ℚ))) =
      -C (cG s t) * (X s * X t * pderiv s (pderiv t (monomial α (1 : ℚ)))) by ring,
      euler2, neg_mul, C_mul', smul_smul, neg_smul]
  simp only [Lop, h1, h2, Finset.sum_add_distrib, Rm, cc]
  simp only [← Finset.sum_smul, Finset.sum_neg_distrib]
  rw [neg_add, add_smul]
  abel

lemma hWr : ∀ s, Lt (wv s) (Wr s) := by
  intro s
  match s with
  | 0 => exact Lt_zero _
  | 1 => exact Lt_of_Le (Le_C 12) (by decide)
  | 2 => exact Lt_of_Le (a := 3) (Le_mono (by decide) (Le_mul (Le_C 8) (Le_X 0))) (by decide)

lemma Le_pow2 {a : ℕ} {P : MvPolynomial (Fin 3) ℚ} (h : Le a P) : Le (a + a) (P ^ 2) := by
  rw [sq]; exact Le_mul h h

lemma LeCX (c : ℚ) (i : Fin 3) (n : ℕ) (h : wv i ≤ n) : Le n (C c * X i) :=
  Le_mono (by simpa using h) (Le_mul (Le_C c) (Le_X i))

lemma LeCXX (c : ℚ) (i j : Fin 3) (n : ℕ) (h : wv i + wv j ≤ n) : Le n (C c * X i * X j) :=
  Le_mono (by simpa using h) (Le_mul (Le_mul (Le_C c) (Le_X i)) (Le_X j))

lemma LeCX2 (c : ℚ) (i : Fin 3) (n : ℕ) (h : wv i + wv i ≤ n) : Le n (C c * X i ^ 2) :=
  Le_mono (by simpa using h) (Le_mul (Le_C c) (Le_pow2 (Le_X i)))

lemma LeC (c : ℚ) (n : ℕ) : Le n (C c) := Le_mono (Nat.zero_le n) (Le_C c)

lemma hGr : ∀ s t, Lt (wv s + wv t) (Gr s t) := by
  intro s t
  match s, t with
  | 0, 0 =>
    exact Lt_of_Le (a := 5) (Le_add (LeCX 2 1 5 (by decide)) (LeC 6 5)) (by decide)
  | 0, 1 =>
    exact Lt_of_Le (a := 6) (Le_add (LeCX 5 0 6 (by decide)) (LeCX 3 2 6 (by decide))) (by decide)
  | 0, 2 => exact Lt_of_Le (a := 5) (LeCX 8 1 5 (by decide)) (by decide)
  | 1, 0 =>
    exact Lt_of_Le (a := 6) (Le_add (LeCX 5 0 6 (by decide)) (LeCX 3 2 6 (by decide))) (by decide)
  | 1, 1 =>
    exact Lt_of_Le (a := 9) (Le_add (Le_add (Le_add (LeCX2 4 0 9 (by decide))
      (LeCXX 2 0 2 9 (by decide))) (LeCX 4 1 9 (by decide))) (LeC 6 9)) (by decide)
  | 1, 2 =>
    exact Lt_of_Le (a := 8) (Le_add (LeCXX 6 0 1 8 (by decide)) (LeCX 10 0 8 (by decide)))
      (by decide)
  | 2, 0 => exact Lt_of_Le (a := 5) (LeCX 8 1 5 (by decide)) (by decide)
  | 2, 1 =>
    exact Lt_of_Le (a := 8) (Le_add (LeCXX 6 0 1 8 (by decide)) (LeCX 10 0 8 (by decide)))
      (by decide)
  | 2, 2 =>
    exact Lt_of_Le (a := 10) (Le_add (Le_add (LeCX2 8 0 10 (by decide))
      (LeCX2 4 1 10 (by decide))) (LeC 12 10)) (by decide)

lemma Rm_Lt (α : Fin 3 →₀ ℕ) : Lt (wt α) (Rm α) := by
  refine Lt_add (Lt_sum _ _ fun s _ => ?_) (Lt_sum _ _ fun s _ => Lt_sum _ _ fun t _ => ?_)
  · rw [pd1]
    by_cases h : α s = 0
    · simp [h, Lt_zero]
    · have h1 : 1 ≤ α s := Nat.one_le_iff_ne_zero.mpr h
      have := Lt_mul (hWr s) (Le_monomial (α - Finsupp.single s 1) (α s : ℚ))
      rwa [wt_tsub α s h1, Nat.add_sub_cancel' (le_wt α s h1)] at this
  · rw [pd2]
    by_cases ht : α t = 0
    · simp [ht, Lt_zero]
    by_cases hs : (α - Finsupp.single t 1 : Fin 3 →₀ ℕ) s = 0
    · simp [hs, Lt_zero]
    have ht1 : 1 ≤ α t := Nat.one_le_iff_ne_zero.mpr ht
    have hs1 : 1 ≤ (α - Finsupp.single t 1 : Fin 3 →₀ ℕ) s := Nat.one_le_iff_ne_zero.mpr hs
    have hLt := Lt_mul (hGr s t) (Le_monomial (α - Finsupp.single t 1 - Finsupp.single s 1)
      ((α t : ℚ) * (((α - Finsupp.single t 1 : Fin 3 →₀ ℕ) s : ℕ) : ℚ)))
    have e1 := wt_tsub _ s hs1
    have e2 := wt_tsub α t ht1
    have l1 := le_wt _ s hs1
    have l2 := le_wt α t ht1
    rw [e1, e2] at hLt
    rw [e2] at l1
    have heq : wv s + wv t + (wt α - wv t - wv s) = wt α := by omega
    rw [heq] at hLt
    exact hLt

lemma cc_pos (α : Fin 3 →₀ ℕ) (h : α ≠ 0) : 0 < cc α := by
  have hG : 0 ≤ ∑ s, ∑ t, cG s t * ((α t : ℚ) * (((α - Finsupp.single t 1 : Fin 3 →₀ ℕ) s : ℕ) : ℚ)) := by
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => ?_
    have h0 : 0 ≤ cG s t := by fin_cases s <;> fin_cases t <;> simp [cG]
    exact mul_nonneg h0 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hW : 0 < ∑ s, cW s * α s := by
    obtain ⟨s, hs⟩ : ∃ s, α s ≠ 0 := by
      by_contra hc; exact h (Finsupp.ext fun s => by by_contra hs; exact hc ⟨s, hs⟩)
    refine Finset.sum_pos' (fun i _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩
    · have h0 : 0 ≤ cW i := by fin_cases i <;> simp [cW]
      exact mul_nonneg h0 (Nat.cast_nonneg _)
    · have h0 : 0 < cW s := by fin_cases s <;> simp [cW]
      have h1 : (0 : ℚ) < α s := by exact_mod_cast Nat.pos_of_ne_zero hs
      exact mul_pos h0 h1
  unfold cc; linarith

/-- **uniqueness**: a `ℚ`-linear functional vanishing on `1` and on the image of the radial operator
vanishes identically -/
theorem uniq (Δ : MvPolynomial (Fin 3) ℚ → ℂ) (hadd : ∀ P Q, Δ (P + Q) = Δ P + Δ Q)
    (hsmul : ∀ (r : ℚ) P, Δ (r • P) = r * Δ P) (h1 : Δ 1 = 0)
    (hL : ∀ F, Δ (Lop Wa Ga F) = 0) : ∀ F, Δ F = 0 := by
  have hz : Δ 0 = 0 := by
    have := hadd 0 0; simp only [add_zero] at this; linear_combination -this
  have hsum : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 3) ℚ),
      Δ (∑ i ∈ s, f i) = ∑ i ∈ s, Δ (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have hmon : ∀ n, ∀ α : Fin 3 →₀ ℕ, wt α = n → Δ (monomial α 1) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro α hα
      have hlow : ∀ P, Lt n P → Δ P = 0 := by
        intro P hP
        rw [P.as_sum, hsum]
        refine Finset.sum_eq_zero fun β hβ => ?_
        rw [show monomial β (coeff β P) = (coeff β P) • monomial β (1 : ℚ) by
          rw [smul_monomial, smul_eq_mul, mul_one], hsmul, ih (wt β) (hP β hβ) β rfl, mul_zero]
      by_cases h0 : α = 0
      · subst h0; rw [← C_apply, C_1]; exact h1
      · have e := hL (monomial α 1)
        rw [Lop_mon, hadd, hsmul, hlow (Rm α) (hα ▸ Rm_Lt α), add_zero] at e
        have hc : ((-(cc α) : ℚ) : ℂ) ≠ 0 := by
          have := (cc_pos α h0).ne'
          exact_mod_cast neg_ne_zero.mpr this
        exact (mul_eq_zero.mp e).resolve_left hc
  intro F
  induction F using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [show monomial α c = c • monomial α (1 : ℚ) by rw [smul_monomial, smul_eq_mul, mul_one], hsmul,
      hmon _ α rfl, mul_zero]
  | add p q hp hq => rw [hadd, hp, hq, add_zero]

end OMA.USp

namespace OMA.USp
open MvPolynomial

/-! ### exact evaluation of the semicircle functional on `a₂ⁿ` -/

/-- Catalan numbers `C_0, …, C_25` -/
def catL : List ℕ := [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796, 58786, 208012, 742900,
  2674440, 9694845, 35357670, 129644790, 477638700, 1767263190, 6564120420, 24466267020,
  91482563640, 343059613650, 1289904147324, 4861946401452]

/-- semicircle moments, computable -/
def catZ (k : ℕ) : ℕ := if k % 2 = 0 then catL.getD (k / 2) 0 else 0

lemma catL_rec : ∀ n < 25, (n + 2) * catL.getD (n + 1) 0 = (4 * n + 2) * catL.getD n 0 := by
  decide +kernel

lemma mom_eq : ∀ k, k ≤ 50 → mom k = (catZ k : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k, ih, hk with
    | 0, _, _ => simp [mom, catZ, catL]
    | 1, _, _ => simp [mom, catZ]
    | j + 2, ih, hk =>
      have h := mom_rec j
      rw [ih j (by omega) (by omega)] at h
      have h4 : ((j : ℚ) + 4) ≠ 0 := by positivity
      rcases Nat.even_or_odd j with ⟨n, hn⟩ | ⟨n, hn⟩
      · subst hn
        have hr := catL_rec n (by omega)
        have e1 : catZ (n + n + 2) = catL.getD (n + 1) 0 := by
          simp only [catZ]; rw [if_pos (by omega)]; congr 1; omega
        have e2 : catZ (n + n) = catL.getD n 0 := by
          simp only [catZ]; rw [if_pos (by omega)]; congr 1; omega
        rw [e2] at h
        rw [e1]
        have hr' : ((n : ℚ) + 2) * (catL.getD (n + 1) 0 : ℚ) = (4 * n + 2) * (catL.getD n 0 : ℚ) := by
          exact_mod_cast hr
        apply mul_left_cancel₀ h4
        rw [← h]
        push_cast
        linear_combination (-2 : ℚ) * hr'
      · subst hn
        have e1 : catZ (2 * n + 1 + 2) = 0 := by simp only [catZ]; rw [if_neg (by omega)]
        have e2 : catZ (2 * n + 1) = 0 := by simp only [catZ]; rw [if_neg (by omega)]
        rw [e2] at h
        rw [e1]
        have h0 : (((2 * n + 1 : ℕ) : ℚ) + 4) * mom (2 * n + 1 + 2) = 0 := by rw [← h]; simp
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (by positivity)
        · rw [h]; simp

/-- monomial `x₀^a x₁^b x₂^c` -/
noncomputable def mono (a b c : ℕ) : MvPolynomial (Fin 3) ℚ := X 0 ^ a * X 1 ^ b * X 2 ^ c

lemma Lam_mono (a b c : ℕ) : Lam (mono a b c) = mom a * mom b * mom c := by
  have e : mono a b c = monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) 1 := by
    simp only [mono, X_pow_eq_monomial, monomial_mul, one_mul]
  rw [e, Lam_monomial, one_mul, wm, Fin.prod_univ_three]
  simp [Finsupp.single_apply]

/-- `Λ(Δ² x^(A,B,C))` -/
noncomputable def phiQ (A B C : ℕ) : ℚ :=
  mom A * mom (B + 2) * mom (C + 4) - 2 * (mom A * mom (B + 3) * mom (C + 3)) +
  mom A * mom (B + 4) * mom (C + 2) - 2 * (mom (A + 1) * mom (B + 1) * mom (C + 4)) +
  2 * (mom (A + 1) * mom (B + 2) * mom (C + 3)) + 2 * (mom (A + 1) * mom (B + 3) * mom (C + 2)) -
  2 * (mom (A + 1) * mom (B + 4) * mom (C + 1)) + mom (A + 2) * mom B * mom (C + 4) +
  2 * (mom (A + 2) * mom (B + 1) * mom (C + 3)) - 6 * (mom (A + 2) * mom (B + 2) * mom (C + 2)) +
  2 * (mom (A + 2) * mom (B + 3) * mom (C + 1)) + mom (A + 2) * mom (B + 4) * mom C -
  2 * (mom (A + 3) * mom B * mom (C + 3)) + 2 * (mom (A + 3) * mom (B + 1) * mom (C + 2)) +
  2 * (mom (A + 3) * mom (B + 2) * mom (C + 1)) - 2 * (mom (A + 3) * mom (B + 3) * mom C) +
  mom (A + 4) * mom B * mom (C + 2) - 2 * (mom (A + 4) * mom (B + 1) * mom (C + 1)) +
  mom (A + 4) * mom (B + 2) * mom C

lemma Lam_D2_mono (A B C : ℕ) : Lam (D2 * mono A B C) = phiQ A B C := by
  have e : D2 * mono A B C =
      mono A (B + 2) (C + 4) - 2 * mono A (B + 3) (C + 3) + mono A (B + 4) (C + 2) -
      2 * mono (A + 1) (B + 1) (C + 4) + 2 * mono (A + 1) (B + 2) (C + 3) +
      2 * mono (A + 1) (B + 3) (C + 2) - 2 * mono (A + 1) (B + 4) (C + 1) +
      mono (A + 2) B (C + 4) + 2 * mono (A + 2) (B + 1) (C + 3) - 6 * mono (A + 2) (B + 2) (C + 2) +
      2 * mono (A + 2) (B + 3) (C + 1) + mono (A + 2) (B + 4) C - 2 * mono (A + 3) B (C + 3) +
      2 * mono (A + 3) (B + 1) (C + 2) + 2 * mono (A + 3) (B + 2) (C + 1) -
      2 * mono (A + 3) (B + 3) C + mono (A + 4) B (C + 2) - 2 * mono (A + 4) (B + 1) (C + 1) +
      mono (A + 4) (B + 2) C := by
    simp only [D2, Dl, mono]; ring
  have h2 : (2 : MvPolynomial (Fin 3) ℚ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
  have h6 : (6 : MvPolynomial (Fin 3) ℚ) = MvPolynomial.C 6 := (map_ofNat MvPolynomial.C 6).symm
  rw [e, h2, h6]
  simp only [Lam_add, Lam_sub, Lam_C_mul, Lam_mono, phiQ]

/-- `e₂ = x₀x₁ + x₀x₂ + x₁x₂` -/
noncomputable def e2x : MvPolynomial (Fin 3) ℚ := X 0 * X 1 + X 0 * X 2 + X 1 * X 2

lemma e2_pow (d : ℕ) : e2x ^ d = ∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (m + 1),
    ((d.choose m * m.choose k : ℕ) : MvPolynomial (Fin 3) ℚ) * mono m (k + (d - m)) (m - k + (d - m)) := by
  rw [e2x, add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [add_pow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  simp only [mono]
  push_cast
  ring

lemma Lam_D2_e2 (d : ℕ) : Lam (D2 * e2x ^ d) = ∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (m + 1),
    ((d.choose m * m.choose k : ℕ) : ℚ) * phiQ m (k + (d - m)) (m - k + (d - m)) := by
  rw [e2_pow, Finset.mul_sum, Lam_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Lam_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, ← map_natCast (C : ℚ →+* MvPolynomial (Fin 3) ℚ), C_mul', Lam_smul, Lam_D2_mono]

lemma Jf_a2_pow (n : ℕ) : Jf (X 1 ^ n) = (∑ d ∈ Finset.range (n + 1),
    ((3 : ℚ) ^ (n - d) * (n.choose d : ℚ)) * Lam (D2 * e2x ^ d)) / 6 := by
  rw [Jf, map_pow, aeval_X]
  have e : Ax 1 = e2x + C 3 := by
    show C 3 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 + C 3
    ring
  rw [e, add_pow, Finset.mul_sum, Lam_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show D2 * (e2x ^ d * C 3 ^ (n - d) * (n.choose d : MvPolynomial (Fin 3) ℚ)) =
      C ((3 : ℚ) ^ (n - d) * (n.choose d : ℚ)) * (D2 * e2x ^ d) by
    rw [map_mul, map_pow, map_natCast]; ring, C_mul', Lam_smul]

/-! #### kernel evaluation -/

/-- `Λ(Δ² x^(A,B,C))`, computable -/
def phiZ (A B C : ℕ) : ℤ :=
  (catZ A * catZ (B + 2) * catZ (C + 4) : ℕ) - 2 * (catZ A * catZ (B + 3) * catZ (C + 3) : ℕ) +
  (catZ A * catZ (B + 4) * catZ (C + 2) : ℕ) - 2 * (catZ (A + 1) * catZ (B + 1) * catZ (C + 4) : ℕ) +
  2 * (catZ (A + 1) * catZ (B + 2) * catZ (C + 3) : ℕ) +
  2 * (catZ (A + 1) * catZ (B + 3) * catZ (C + 2) : ℕ) -
  2 * (catZ (A + 1) * catZ (B + 4) * catZ (C + 1) : ℕ) + (catZ (A + 2) * catZ B * catZ (C + 4) : ℕ) +
  2 * (catZ (A + 2) * catZ (B + 1) * catZ (C + 3) : ℕ) -
  6 * (catZ (A + 2) * catZ (B + 2) * catZ (C + 2) : ℕ) +
  2 * (catZ (A + 2) * catZ (B + 3) * catZ (C + 1) : ℕ) + (catZ (A + 2) * catZ (B + 4) * catZ C : ℕ) -
  2 * (catZ (A + 3) * catZ B * catZ (C + 3) : ℕ) + 2 * (catZ (A + 3) * catZ (B + 1) * catZ (C + 2) : ℕ) +
  2 * (catZ (A + 3) * catZ (B + 2) * catZ (C + 1) : ℕ) - 2 * (catZ (A + 3) * catZ (B + 3) * catZ C : ℕ) +
  (catZ (A + 4) * catZ B * catZ (C + 2) : ℕ) - 2 * (catZ (A + 4) * catZ (B + 1) * catZ (C + 1) : ℕ) +
  (catZ (A + 4) * catZ (B + 2) * catZ C : ℕ)

lemma phiQ_eq (A B C : ℕ) (hA : A ≤ 46) (hB : B ≤ 46) (hC : C ≤ 46) :
    phiQ A B C = (phiZ A B C : ℚ) := by
  simp (disch := omega) only [phiQ, phiZ, mom_eq]
  push_cast
  ring

/-- binomial coefficients by factorials (fast in the kernel) -/
def chooseF (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

lemma chooseF_eq {n k : ℕ} (h : k ≤ n) : chooseF n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

/-- `Λ(Δ² e₂^d)`, computable -/
def EZ (d : ℕ) : ℤ := ∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (m + 1),
  ((chooseF d m * chooseF m k : ℕ) : ℤ) * phiZ m (k + (d - m)) (m - k + (d - m))

/-- the 23 values `Λ(Δ² e₂^d)`, `d ≤ 22` -/
def EL : List ℤ := [6, -12, 30, -78, 222, -636, 1962, -5880, 19488, -58176, 215028, -569646,
  2772990, -3945084, 49162542, 72257328, 1435698264, 7073785680, 63942499296, 440897015520,
  3544027886880, 27241149090240, 219076548722400]

theorem EZ_val : ∀ d < 23, EZ d = EL.getD d 0 := by decide +kernel

lemma Lam_D2_e2_val (d : ℕ) (hd : d < 23) : Lam (D2 * e2x ^ d) = (EL.getD d 0 : ℚ) := by
  rw [← EZ_val d hd, Lam_D2_e2, EZ]
  push_cast
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
  have hm' : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [chooseF_eq hm', chooseF_eq hk', phiQ_eq _ _ _ (by omega) (by omega) (by omega)]

/-- the final integer identity -/
theorem final_sums : ∀ n < 23, ∑ d ∈ Finset.range (n + 1),
    (3 : ℤ) ^ (n - d) * (chooseF n d : ℤ) * EL.getD d 0 = 6 * (OMA.S_oeis_a138549.terms.getD n 0 : ℤ) := by
  decide +kernel

theorem Jf_a2 (n : ℕ) (hn : n < 23) :
    Jf (X 1 ^ n) = (OMA.S_oeis_a138549.terms.getD n 0 : ℚ) := by
  rw [Jf_a2_pow]
  have h := final_sums n hn
  have h' : (∑ d ∈ Finset.range (n + 1), (3 : ℚ) ^ (n - d) * (chooseF n d : ℚ) * (EL.getD d 0 : ℚ)) =
      6 * (OMA.S_oeis_a138549.terms.getD n 0 : ℚ) := by exact_mod_cast h
  rw [← mul_div_cancel_left₀ ((OMA.S_oeis_a138549.terms.getD n 0 : ℚ)) (by norm_num : (6 : ℚ) ≠ 0),
    ← h']
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  rw [Lam_D2_e2_val d (by omega), chooseF_eq hd']

lemma Jf_one : Jf 1 = 1 := by
  have := Jf_a2 0 (by norm_num)
  rw [pow_zero] at this
  rw [this]; simp [OMA.S_oeis_a138549.terms]

end OMA.USp

namespace OMA.USp
open Matrix MvPolynomial MeasureTheory OMA.S_oeis_a138549

/-! ### from power sums to the `a`-variables (Newton) -/

/-- `a₁ = p₁, a₂ = (p₁² - p₂)/2, a₃ = (p₁³ - 3 p₁ p₂ + 2 p₃)/6` -/
noncomputable def ap : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![X 0, (1 / 2 : ℚ) • (X 0 ^ 2 - X 1), (1 / 6 : ℚ) • (X 0 ^ 3 - (3 : ℚ) • (X 0 * X 1) + (2 : ℚ) • X 2)]

set_option maxHeartbeats 4000000 in
lemma hbetap (s : Fin 3) : Lop Op Gp (ap s) = 1 * aeval ap (Wa s) := by
  apply MvPolynomial.funext; intro x
  fin_cases s <;>
  simp [Lop, Op, Gp, Qp, Fin.sum_univ_three, Finset.sum_range_succ, ap, Wa, Wr, cW,
      Derivation.leibniz, pow_succ, pow_zero, one_mul, pderiv_X, Pi.single_apply, smul_eq_mul, Derivation.map_smul,
      MvPolynomial.smul_eval] <;>
  ring

set_option maxHeartbeats 4000000 in
lemma hgammap (s t : Fin 3) : Gop Gp (ap s) (ap t) = 1 * aeval ap (Ga s t) := by
  apply MvPolynomial.funext; intro x
  fin_cases s <;> fin_cases t <;>
  simp [Gop, Gp, Qp, Fin.sum_univ_three, ap, Ga, Gr, cG,
      Derivation.leibniz, pow_succ, pow_zero, one_mul, pderiv_X, Pi.single_apply, smul_eq_mul, Derivation.map_smul,
      MvPolynomial.smul_eval] <;>
  ring

/-- the `a`-variables of a matrix -/
noncomputable def av (B : M6) : Fin 3 → ℂ := fun s => aeval (pv B) (ap s)

lemma aeval_ap (B : M6) (F : MvPolynomial (Fin 3) ℚ) :
    aeval (pv B) (aeval ap F) = aeval (av B) F := by
  show ((aeval (pv B)).comp (aeval ap)) F = _
  rw [MvPolynomial.comp_aeval]; rfl

section Haar
variable [MeasurableSpace USp6] [BorelSpace USp6] (μ : Measure USp6)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

lemma pointwise (F : MvPolynomial (Fin 3) ℚ) (A : M6) (hA : A ∈ symplecticGroup (Fin 3) ℂ) :
    ∑ i : Fin 21, bw i * g2 F (bX i) A = aeval (pv A) (Lop Op Gp F) := by
  have e : ∀ i : Fin 21, bw i * g2 F (bX i) A =
      ∑ j, ∑ k, aeval (pv A) (pderiv k (pderiv j F)) * (bw i * (qv (bX i) A k * qv (bX i) A j)) +
        ∑ j, aeval (pv A) (pderiv j F) * (bw i * rv (bX i) A j) := by
    intro i
    simp only [g2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  have P1 : ∑ i : Fin 21, ∑ j, ∑ k, aeval (pv A) (pderiv k (pderiv j F)) *
      (bw i * (qv (bX i) A k * qv (bX i) A j)) =
      ∑ j, ∑ k, aeval (pv A) (Gp j k) * aeval (pv A) (pderiv j (pderiv k F)) := by
    calc _ = ∑ j, ∑ k, aeval (pv A) (pderiv k (pderiv j F)) *
          ∑ i : Fin 21, bw i * (qv (bX i) A k * qv (bX i) A j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ j, ∑ k, aeval (pv A) (pderiv k (pderiv j F)) * aeval (pv A) (Gp k j) := by
          simp only [S1 hA]
      _ = ∑ k, ∑ j, aeval (pv A) (pderiv k (pderiv j F)) * aeval (pv A) (Gp k j) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have P2 : ∑ i : Fin 21, ∑ j, aeval (pv A) (pderiv j F) * (bw i * rv (bX i) A j) =
      ∑ j, aeval (pv A) (Op j) * aeval (pv A) (pderiv j F) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, S2 hA, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, P1, P2]
  simp only [Lop, map_add, map_sum, map_mul]
  ring

theorem int_Lop (F : MvPolynomial (Fin 3) ℚ) : ∫ A, aeval (pv (mat A)) (Lop Op Gp F) ∂μ = 0 := by
  have h : ∀ A : USp6, aeval (pv (mat A)) (Lop Op Gp F) = ∑ i : Fin 21, bw i * g2 F (bX i) (mat A) :=
    fun A => (pointwise F (mat A) (mat_symp A)).symm
  simp_rw [h]
  rw [integral_finset_sum _ (fun i _ => (integrable_of_cont μ _ (cont_g2 F (bX i))).const_mul (bw i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, int_g2 μ F i, mul_zero]

/-- **Haar side**: the integral of `Ω F` over `USp(6)` vanishes for every polynomial `F` in `a₁, a₂, a₃`. -/
theorem group_main (F : MvPolynomial (Fin 3) ℚ) :
    ∫ A, aeval (av (mat A)) (Lop Wa Ga F) ∂μ = 0 := by
  have h := Lop_aeval Op Gp ap 1 Wa Ga hbetap hgammap F
  have := int_Lop μ (aeval ap F)
  rw [h, one_mul] at this
  simpa only [aeval_ap] using this

end Haar

/-- the integrand of the statement is `a₂` -/
lemma coeff2_eq (A : M6) (hA : A ∈ symplecticGroup (Fin 3) ℂ) : A.charpoly.coeff 2 = av A 1 := by
  rw [coeff_palin hA 2 (by norm_num), show 6 - 2 = 4 by rfl, coeff4]
  simp [av, ap, pv, map_smul, Rat.smul_def]
  ring

end OMA.USp

namespace OMA.USp
open Matrix MvPolynomial MeasureTheory OMA.S_oeis_a138549

section Haar
variable [MeasurableSpace USp6] [BorelSpace USp6] (μ : Measure USp6)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- the Haar functional on `a`-polynomials -/
noncomputable def Ig (F : MvPolynomial (Fin 3) ℚ) : ℂ := ∫ A, aeval (av (mat A)) F ∂μ

lemma cont_av_aeval (F : MvPolynomial (Fin 3) ℚ) : Continuous fun B : M6 => aeval (av B) F :=
  continuous_aeval F av fun s => continuous_aeval (ap s) pv cont_pv

lemma int_av (F : MvPolynomial (Fin 3) ℚ) : Integrable (fun A : USp6 => aeval (av (mat A)) F) μ :=
  integrable_of_cont μ _ (cont_av_aeval F)

lemma Jf_add (P Q : MvPolynomial (Fin 3) ℚ) : Jf (P + Q) = Jf P + Jf Q := by
  simp only [Jf, map_add, mul_add, Lam_add, add_div]

lemma Jf_smul (r : ℚ) (P : MvPolynomial (Fin 3) ℚ) : Jf (r • P) = r * Jf P := by
  simp only [Jf, map_smul, mul_smul_comm, Lam_smul, mul_div_assoc]

/-- **Weyl integration formula for polynomial class functions of `USp(6)`** in the form
`∫ F(a(A)) dμ = (1/6) Λ(Δ(x)² F(a(x)))` (semicircle moments), for every polynomial `F`. -/
theorem I_eq_J (F : MvPolynomial (Fin 3) ℚ) : Ig μ F = (Jf F : ℂ) := by
  have h := uniq (fun F => Ig μ F - (Jf F : ℂ)) ?_ ?_ ?_ ?_ F
  · exact sub_eq_zero.mp h
  · intro P Q
    simp only [Ig, map_add]
    rw [integral_add (int_av μ P) (int_av μ Q), Jf_add]
    push_cast; ring
  · intro r P
    have hs : ∀ A : USp6, aeval (av (mat A)) (r • P) = (r : ℂ) * aeval (av (mat A)) P := by
      intro A; rw [map_smul, Rat.smul_def]
    simp only [Ig, hs, Jf_smul]
    rw [integral_const_mul]
    push_cast
    ring
  · simp only [Ig, map_one, integral_const, smul_eq_mul, mul_one, Jf_one]
    simp
  · intro F
    simp only [Ig, group_main μ F, Jf_Lop F]
    simp

/-- the statement, for each listed term -/
theorem moment (n : ℕ) (hn : n < 23) :
    ∫ A, ((mat A).charpoly.coeff 2) ^ n ∂μ = (terms.getD n 0 : ℂ) := by
  have e : ∀ A : USp6, ((mat A).charpoly.coeff 2) ^ n =
      aeval (av (mat A)) (X 1 ^ n : MvPolynomial (Fin 3) ℚ) := by
    intro A
    rw [coeff2_eq (mat A) (mat_symp A), map_pow, aeval_X]
  simp_rw [e]
  have := I_eq_J μ (X 1 ^ n : MvPolynomial (Fin 3) ℚ)
  rw [Ig] at this
  rw [this, Jf_a2 n hn]
  norm_cast

end Haar

end OMA.USp

theorem OMA.solution : type_of% @OMA.S_oeis_a138549.main := by
  intro _ _ μ _ _ n
  have hn : (n : ℕ) < 23 := n.2
  have := OMA.USp.moment μ n hn
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem n.2, Option.getD_some] at this
  rw [List.get_eq_getElem]
  exact this
