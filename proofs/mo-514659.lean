/-
SPDX-License-Identifier: Apache-2.0
Formal statement by deepqntm (upstream commit faa8095368a652f77bbe766d6d52b8d6d15ed206).
Proof from @alinamuliak (PR #241921, commit 7b4f15771b4a197665a0be6279ee78aeee4cb153).
Source: https://github.com/lefttosolve2/open-math-agents/blob/7b4f15771b4a197665a0be6279ee78aeee4cb153/proofs/mo-514659.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_514659

open scoped TensorProduct ENNReal NNReal
open OMA.S_mo_514659

namespace MO514659

universe u v

section PN

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]

lemma pn_bddBelow (z : B ⊗[ℂ] B) :
    BddBelow {c : ℝ | ∃ (n : ℕ) (x y : Fin n → B),
      z = ∑ i, x i ⊗ₜ[ℂ] y i ∧ c = ∑ i, ‖x i‖ * ‖y i‖} :=
  ⟨0, by
    rintro c ⟨n, x, y, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩

lemma pn_nonneg (z : B ⊗[ℂ] B) : 0 ≤ projectiveNorm z := by
  apply Real.sInf_nonneg
  rintro c ⟨n, x, y, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma pn_le_fin {n : ℕ} (x y : Fin n → B) :
    projectiveNorm (∑ i, x i ⊗ₜ[ℂ] y i) ≤ ∑ i, ‖x i‖ * ‖y i‖ :=
  csInf_le (pn_bddBelow _) ⟨n, x, y, rfl, rfl⟩

/-- The cost of any finite decomposition bounds the projective norm. -/
lemma pn_le_sum {ι : Type*} [Fintype ι] (x y : ι → B) :
    projectiveNorm (∑ i, x i ⊗ₜ[ℂ] y i) ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
  classical
  have e := Fintype.equivFin ι
  have h1 : ∑ i, x i ⊗ₜ[ℂ] y i = ∑ j, x (e.symm j) ⊗ₜ[ℂ] y (e.symm j) :=
    (Equiv.sum_comp e.symm (fun i => x i ⊗ₜ[ℂ] y i)).symm
  have h2 : ∑ i, ‖x i‖ * ‖y i‖ = ∑ j, ‖x (e.symm j)‖ * ‖y (e.symm j)‖ :=
    (Equiv.sum_comp e.symm (fun i => ‖x i‖ * ‖y i‖)).symm
  rw [h1, h2]
  exact pn_le_fin _ _

lemma exists_rep (z : B ⊗[ℂ] B) :
    ∃ (n : ℕ) (x y : Fin n → B), z = ∑ i, x i ⊗ₜ[ℂ] y i := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul a b => exact ⟨1, fun _ => a, fun _ => b, by simp⟩
  | add z w hz hw =>
    obtain ⟨n, x, y, rfl⟩ := hz
    obtain ⟨m, x', y', rfl⟩ := hw
    refine ⟨n + m, Fin.append x x', Fin.append y y', ?_⟩
    rw [Fin.sum_univ_add]
    simp

lemma exists_rep_lt (z : B ⊗[ℂ] B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (x y : Fin n → B), z = ∑ i, x i ⊗ₜ[ℂ] y i ∧
      ∑ i, ‖x i‖ * ‖y i‖ < projectiveNorm z + ε := by
  obtain ⟨n0, x0, y0, h0⟩ := exists_rep z
  have hne : {c : ℝ | ∃ (n : ℕ) (x y : Fin n → B),
      z = ∑ i, x i ⊗ₜ[ℂ] y i ∧ c = ∑ i, ‖x i‖ * ‖y i‖}.Nonempty := ⟨_, n0, x0, y0, h0, rfl⟩
  obtain ⟨c, ⟨n, x, y, hz, rfl⟩, hc⟩ :=
    exists_lt_of_csInf_lt hne (show projectiveNorm z < projectiveNorm z + ε by linarith)
  exact ⟨n, x, y, hz, hc⟩

/-- A bound that holds for the cost of every decomposition holds for the projective norm. -/
lemma le_mul_pn {K t : ℝ} (hK : 0 ≤ K) (z : B ⊗[ℂ] B)
    (h : ∀ (n : ℕ) (x y : Fin n → B), z = ∑ i, x i ⊗ₜ[ℂ] y i → t ≤ K * ∑ i, ‖x i‖ * ‖y i‖) :
    t ≤ K * projectiveNorm z := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hK1 : 0 < K + 1 := by linarith
  obtain ⟨n, x, y, hz, hc⟩ := exists_rep_lt z (div_pos hε hK1)
  have h1 := h n x y hz
  have h2 : K * ∑ i, ‖x i‖ * ‖y i‖ ≤ K * (projectiveNorm z + ε / (K + 1)) :=
    mul_le_mul_of_nonneg_left hc.le hK
  have h3 : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc']
    rw [div_le_iff₀ hK1]
    nlinarith
  nlinarith

lemma pn_add_le (z w : B ⊗[ℂ] B) :
    projectiveNorm (z + w) ≤ projectiveNorm z + projectiveNorm w := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, x, y, hz, hc⟩ := exists_rep_lt z (half_pos hε)
  obtain ⟨m, x', y', hw, hc'⟩ := exists_rep_lt w (half_pos hε)
  have key : projectiveNorm (z + w) ≤ ∑ i, ‖x i‖ * ‖y i‖ + ∑ i, ‖x' i‖ * ‖y' i‖ := by
    have := pn_le_sum (Sum.elim x x') (Sum.elim y y')
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simpa [hz, hw] using this
  linarith

lemma norm_mul'_le {B : Type u} [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [SMulCommClass ℂ B B] [IsScalarTower ℂ B B] (z : B ⊗[ℂ] B) :
    ‖LinearMap.mul' ℂ B z‖ ≤ projectiveNorm z := by
  have := le_mul_pn (K := 1) (t := ‖LinearMap.mul' ℂ B z‖) zero_le_one z (by
    intro n x y hz
    rw [hz, map_sum, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [LinearMap.mul'_apply]
    exact norm_mul_le _ _)
  simpa using this

lemma pn_map_le (f g : B →ₗ[ℂ] B) {Kf Kg : ℝ} (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg)
    (hf : ∀ x, ‖f x‖ ≤ Kf * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ Kg * ‖x‖) (z : B ⊗[ℂ] B) :
    projectiveNorm (TensorProduct.map f g z) ≤ Kf * Kg * projectiveNorm z := by
  apply le_mul_pn (mul_nonneg hKf hKg)
  intro n x y hz
  rw [hz, map_sum]
  simp only [TensorProduct.map_tmul]
  refine (pn_le_fin _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ‖f (x i)‖ * ‖g (y i)‖ ≤ (Kf * ‖x i‖) * (Kg * ‖y i‖) :=
        mul_le_mul (hf _) (hg _) (norm_nonneg _) (mul_nonneg hKf (norm_nonneg _))
    _ = Kf * Kg * (‖x i‖ * ‖y i‖) := by ring

lemma pn_neg (z : B ⊗[ℂ] B) : projectiveNorm (-z) ≤ projectiveNorm z := by
  have := pn_map_le ((-1 : ℂ) • LinearMap.id) LinearMap.id (Kf := 1) (Kg := 1) zero_le_one
    zero_le_one (by intro x; simp) (by intro x; simp) z
  have h2 : TensorProduct.map ((-1 : ℂ) • LinearMap.id : B →ₗ[ℂ] B)
      (LinearMap.id : B →ₗ[ℂ] B) z = -z := by
    rw [TensorProduct.map_smul_left]
    simp
  rw [h2] at this
  simpa using this

lemma pn_sub_le (z w : B ⊗[ℂ] B) :
    projectiveNorm (z - w) ≤ projectiveNorm z + projectiveNorm w := by
  rw [sub_eq_add_neg]
  exact (pn_add_le _ _).trans (add_le_add le_rfl (pn_neg _))

end PN

section Group

variable {B : Type u} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [SMulCommClass ℂ B B] [IsScalarTower ℂ B B]

/-- The commutator `b • d - d • b` used in the definition of amenability. -/
noncomputable def comm (b : B) (d : B ⊗[ℂ] B) : B ⊗[ℂ] B :=
  TensorProduct.map (LinearMap.mulLeft ℂ b) LinearMap.id d -
    TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ b) d

omit [IsScalarTower ℂ B B] in
lemma mulLeft_add' (b c : B) :
    LinearMap.mulLeft ℂ (b + c) = LinearMap.mulLeft ℂ b + LinearMap.mulLeft ℂ c := by
  ext x; simp [add_mul]

omit [SMulCommClass ℂ B B] in
lemma mulRight_add' (b c : B) :
    LinearMap.mulRight ℂ (b + c) = LinearMap.mulRight ℂ b + LinearMap.mulRight ℂ c := by
  ext x; simp [mul_add]

lemma mulLeft_smul' (a : ℂ) (b : B) :
    LinearMap.mulLeft ℂ (a • b) = a • LinearMap.mulLeft ℂ b := by
  ext x; simp [smul_mul_assoc]

lemma mulRight_smul' (a : ℂ) (b : B) :
    LinearMap.mulRight ℂ (a • b) = a • LinearMap.mulRight ℂ b := by
  ext x; simp [mul_smul_comm]

lemma comm_add (b c : B) (d : B ⊗[ℂ] B) : comm (b + c) d = comm b d + comm c d := by
  unfold comm
  rw [mulLeft_add', mulRight_add', TensorProduct.map_add_left, TensorProduct.map_add_right]
  simp only [LinearMap.add_apply]
  abel

lemma comm_smul (a : ℂ) (b : B) (d : B ⊗[ℂ] B) : comm (a • b) d = a • comm b d := by
  unfold comm
  rw [mulLeft_smul', mulRight_smul', TensorProduct.map_smul_left, TensorProduct.map_smul_right]
  simp only [LinearMap.smul_apply, smul_sub]

lemma comm_zero (d : B ⊗[ℂ] B) : comm (0 : B) d = 0 := by
  have := comm_smul (0 : ℂ) (0 : B) d
  simpa using this

lemma comm_sub (b c : B) (d : B ⊗[ℂ] B) : comm (b - c) d = comm b d - comm c d := by
  have h := comm_add (b - c) c d
  rw [sub_add_cancel] at h
  rw [h]; abel

lemma pn_comm_le (b : B) (d : B ⊗[ℂ] B) :
    projectiveNorm (comm b d) ≤ 2 * ‖b‖ * projectiveNorm d := by
  unfold comm
  refine (pn_sub_le _ _).trans ?_
  have h1 := pn_map_le (LinearMap.mulLeft ℂ b) LinearMap.id (Kf := ‖b‖) (Kg := 1)
    (norm_nonneg _) zero_le_one (fun x => by simpa using norm_mul_le b x) (fun x => by simp) d
  have h2 := pn_map_le LinearMap.id (LinearMap.mulRight ℂ b) (Kf := 1) (Kg := ‖b‖)
    zero_le_one (norm_nonneg _) (fun x => by simp)
    (fun x => by simpa [mul_comm] using norm_mul_le x b) d
  linarith

/-- The diagonal of a finite group mapped multiplicatively into `B`. -/
noncomputable def gdiag {G : Type v} [Group G] [Fintype G] (ρ : G → B) : B ⊗[ℂ] B :=
  ∑ g : G, (((Fintype.card G : ℂ)⁻¹) • ρ g) ⊗ₜ[ℂ] ρ g⁻¹

omit [SMulCommClass ℂ B B] [IsScalarTower ℂ B B] in
lemma pn_gdiag_le {G : Type v} [Group G] [Fintype G] (ρ : G → B) {M : ℝ}
    (hM : ∀ g, ‖ρ g‖ ≤ M) : projectiveNorm (gdiag ρ) ≤ M ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine (pn_le_sum _ _).trans ?_
  have : ∀ g : G, ‖((Fintype.card G : ℂ)⁻¹) • ρ g‖ * ‖ρ g⁻¹‖ ≤ (Fintype.card G : ℝ)⁻¹ * M ^ 2 := by
    intro g
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hM g) (hM _) (norm_nonneg _) hM0) (inv_nonneg.mpr hcard.le)
  refine (Finset.sum_le_sum fun g _ => this g).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard.ne', one_mul]

lemma mul'_gdiag {G : Type v} [Group G] [Fintype G] (ρ : G → B)
    (hρ : ∀ g h, ρ (g * h) = ρ g * ρ h) : LinearMap.mul' ℂ B (gdiag ρ) = ρ 1 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold gdiag
  rw [map_sum]
  have : ∀ g : G, LinearMap.mul' ℂ B ((((Fintype.card G : ℂ)⁻¹) • ρ g) ⊗ₜ[ℂ] ρ g⁻¹) =
      ((Fintype.card G : ℂ)⁻¹) • ρ 1 := by
    intro g
    rw [LinearMap.mul'_apply, smul_mul_assoc, ← hρ, mul_inv_cancel]
  rw [Finset.sum_congr rfl fun g _ => this g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hcard, one_smul]

lemma comm_gdiag {G : Type v} [Group G] [Fintype G] (ρ : G → B)
    (hρ : ∀ g h, ρ (g * h) = ρ g * ρ h) (h : G) : comm (ρ h) (gdiag ρ) = 0 := by
  unfold comm gdiag
  rw [map_sum, map_sum, sub_eq_zero]
  simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.id_apply, mul_smul_comm, ← hρ]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft h)
    (fun g => (((Fintype.card G : ℂ)⁻¹) • ρ g) ⊗ₜ[ℂ] ρ (g⁻¹ * h)))
  refine Finset.sum_congr rfl fun g _ => ?_
  simp

/-- **Closed spans of bounded locally finite groups are amenable** (in the exact sense of the
target statement). `D` is a set with dense linear span; every finite subset of `D` lies in the
image of a finite group under a multiplicative map bounded by `M`. -/
theorem isAmenable_of_locally_finite_group_span (D : Set B) (M : ℝ)
    (hD : ∀ (b : B) (δ : ℝ), 0 < δ → ∃ b' ∈ Submodule.span ℂ D, ‖b - b'‖ < δ)
    (hG : ∀ F : Finset B, (↑F : Set B) ⊆ D →
      ∃ (G : Type v) (_ : Group G) (_ : Fintype G) (ρ : G → B),
        (∀ g h, ρ (g * h) = ρ g * ρ h) ∧ (∀ g, ‖ρ g‖ ≤ M) ∧ ∀ b ∈ F, ∃ g, ρ g = b) :
    IsAmenable B := by
  classical
  refine ⟨M ^ 2, fun s ε hε => ?_⟩
  -- the constant is nonnegative as soon as one group exists
  have hM0 : 0 ≤ M := by
    obtain ⟨G, _, _, ρ, -, hb, -⟩ := hG ∅ (by simp)
    exact (norm_nonneg _).trans (hb 1)
  set δ : ℝ := ε / (2 * M ^ 2 + M + 2) with hδ
  have hden : 0 < 2 * M ^ 2 + M + 2 := by positivity
  have hδ0 : 0 < δ := div_pos hε hden
  choose b' hb'span hb'close using fun b : B => hD b δ hδ0
  choose Fb hFbD hFbspan using fun b : B => Submodule.mem_span_finite_of_mem_span (hb'span b)
  obtain ⟨G, _, _, ρ, hρ, hbd, hsurj⟩ := hG (s.biUnion Fb) (by
    intro x hx
    simp only [Finset.coe_biUnion, Set.mem_iUnion] at hx
    obtain ⟨b, -, hx⟩ := hx
    exact hFbD b hx)
  refine ⟨gdiag ρ, pn_gdiag_le ρ hbd, fun b hb => ?_⟩
  -- the approximant is fixed by the unit and commutes with the diagonal
  have hgood : ∀ x ∈ Submodule.span ℂ (↑(s.biUnion Fb) : Set B),
      ρ 1 * x = x ∧ comm x (gdiag ρ) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hsurj x hx
      exact ⟨by rw [← hρ, one_mul], comm_gdiag ρ hρ g⟩
    | zero => exact ⟨mul_zero _, comm_zero _⟩
    | add x y _ _ hx hy => exact ⟨by rw [mul_add, hx.1, hy.1], by rw [comm_add, hx.2, hy.2, add_zero]⟩
    | smul a x _ hx => exact ⟨by rw [mul_smul_comm, hx.1], by rw [comm_smul, hx.2, smul_zero]⟩
  have hb'mem : b' b ∈ Submodule.span ℂ (↑(s.biUnion Fb) : Set B) := by
    refine Submodule.span_mono ?_ (hFbspan b)
    intro x hx
    simp only [Finset.coe_biUnion, Set.mem_iUnion]
    exact ⟨b, hb, hx⟩
  obtain ⟨h1, h2⟩ := hgood _ hb'mem
  have hclose := hb'close b
  have hρ1 : ‖ρ 1‖ ≤ M := hbd 1
  constructor
  · rw [mul'_gdiag ρ hρ]
    have : ρ 1 * b - b = ρ 1 * (b - b' b) - (b - b' b) := by
      rw [mul_sub, h1]; abel
    rw [this]
    calc ‖ρ 1 * (b - b' b) - (b - b' b)‖ ≤ ‖ρ 1 * (b - b' b)‖ + ‖b - b' b‖ := norm_sub_le _ _
      _ ≤ ‖ρ 1‖ * ‖b - b' b‖ + ‖b - b' b‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ M * δ + δ := by
        have := mul_le_mul hρ1 hclose.le (norm_nonneg _) hM0
        linarith
      _ < ε := by
        have : (M + 1) * δ < ε := by
          rw [hδ, mul_div_assoc', div_lt_iff₀ hden]
          nlinarith [sq_nonneg M]
        linarith
  · have hc : comm b (gdiag ρ) = comm (b - b' b) (gdiag ρ) := by
      rw [comm_sub, h2, sub_zero]
    change projectiveNorm (comm b (gdiag ρ)) < ε
    rw [hc]
    refine (pn_comm_le _ _).trans_lt ?_
    have hp := pn_gdiag_le ρ hbd
    have hp0 := pn_nonneg (gdiag ρ)
    calc 2 * ‖b - b' b‖ * projectiveNorm (gdiag ρ) ≤ 2 * δ * M ^ 2 := by
          apply mul_le_mul _ hp hp0 (by positivity)
          linarith
      _ < ε := by
        rw [hδ, mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [sq_nonneg M]

end Group

section Model

variable {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
variable {Q : Type u} [NormedRing Q] [NormedAlgebra ℂ Q] [CompleteSpace Q]

omit [CompleteSpace Q] in
/-- Lift of span membership from the ambient algebra to a subalgebra containing the generators. -/
lemma span_lift (S : Subalgebra ℂ Q) (D : Set Q) (hDS : D ⊆ S)
    (y : Q) (hy : y ∈ Submodule.span ℂ D) :
    ∃ y' ∈ Submodule.span ℂ {x : S | (x : Q) ∈ D}, (y' : Q) = y := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨⟨x, hDS hx⟩, Submodule.subset_span hx, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨x', hx', rfl⟩ := ihx
    obtain ⟨y', hy', rfl⟩ := ihy
    exact ⟨x' + y', Submodule.add_mem _ hx' hy', rfl⟩
  | smul t x _ ihx =>
    obtain ⟨x', hx', rfl⟩ := ihx
    exact ⟨t • x', Submodule.smul_mem _ t hx', rfl⟩

/-- **Reduction of the target to an operator model.** If `A` maps into a unital Banach algebra `Q` by a
bounded-below multiplicative map `e`, and every `e a` is a norm limit of linear combinations of a
submonoid `D` of `Q` which is locally a bounded finite group, then `A` embeds in an amenable
Banach algebra. -/
theorem main_of_model (e : A →L[ℂ] Q) (c : ℝ) (hc : 0 < c)
    (hmul : ∀ a b, e (a * b) = e a * e b) (hbd : ∀ a, c * ‖a‖ ≤ ‖e a‖)
    (D : Submonoid Q) (M : ℝ)
    (hG : ∀ F : Finset Q, (↑F : Set Q) ⊆ D →
      ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (ρ : G → Q),
        (∀ g h, ρ (g * h) = ρ g * ρ h) ∧ (∀ g, ‖ρ g‖ ≤ M) ∧ (∀ g, ρ g ∈ D) ∧
          ∀ b ∈ F, ∃ g, ρ g = b)
    (hA : ∀ (a : A) (δ : ℝ), 0 < δ →
      ∃ y ∈ Submodule.span ℂ (D : Set Q), ‖e a - y‖ < δ) :
    ∃ (B : Type u) (_ : NonUnitalNormedRing B) (_ : NormedSpace ℂ B)
      (_ : SMulCommClass ℂ B B) (_ : IsScalarTower ℂ B B) (_ : CompleteSpace B)
      (e' : A →L[ℂ] B) (c : ℝ),
      IsAmenable B ∧ 0 < c ∧ (∀ a b, e' (a * b) = e' a * e' b) ∧ (∀ a, c * ‖a‖ ≤ ‖e' a‖) := by
  classical
  set S : Subalgebra ℂ Q :=
    (Algebra.adjoin ℂ (D : Set Q)).topologicalClosure with hS
  have hDS : (D : Set Q) ⊆ S := fun x hx =>
    (Subalgebra.le_topologicalClosure _) (Algebra.subset_adjoin hx)
  have hspan : ∀ y ∈ Submodule.span ℂ (D : Set Q), y ∈ S := by
    intro y hy
    refine (Subalgebra.le_topologicalClosure _) ?_
    have : Submodule.span ℂ (D : Set Q) ≤
        Subalgebra.toSubmodule (Algebra.adjoin ℂ (D : Set Q)) :=
      Submodule.span_le.mpr Algebra.subset_adjoin
    exact this hy
  have hclosed : IsClosed (S : Set Q) := Subalgebra.isClosed_topologicalClosure _
  have heS : ∀ a, e a ∈ S := by
    intro a
    have : e a ∈ closure (S : Set Q) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨y, hy, hlt⟩ := hA a δ hδ
      exact ⟨y, hspan y hy, by rwa [dist_eq_norm]⟩
    rwa [hclosed.closure_eq] at this
  have : CompleteSpace S := hclosed.completeSpace_coe
  let e' : A →L[ℂ] S :=
    { toFun := fun a => ⟨e a, heS a⟩
      map_add' := fun a b => Subtype.ext (map_add e a b)
      map_smul' := fun t a => Subtype.ext (map_smul e t a)
      cont := e.continuous.subtype_mk _ }
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e', c,
    ?_, hc, fun a b => Subtype.ext (hmul a b), fun a => hbd a⟩
  refine isAmenable_of_locally_finite_group_span
    {x : S | (x : Q) ∈ D} M ?_ ?_
  · intro b δ hδ
    have hb : (b : Q) ∈ closure
        ((Algebra.adjoin ℂ (D : Set Q) : Subalgebra ℂ Q) :
          Set Q) := b.2
    rw [Metric.mem_closure_iff] at hb
    obtain ⟨y, hy, hlt⟩ := hb δ hδ
    have hy' : y ∈ Submodule.span ℂ (D : Set Q) := by
      have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (D : Set Q)) := hy
      rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at h1
    obtain ⟨y', hy'', rfl⟩ := span_lift S (D : Set Q) hDS y hy'
    refine ⟨y', hy'', ?_⟩
    rw [dist_eq_norm] at hlt
    exact hlt
  · intro F hF
    obtain ⟨G, iG, iF, ρ, hρ, hM, hρD, hcov⟩ := hG (F.image Subtype.val) (by
      intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact hF hb)
    refine ⟨G, iG, iF, fun g => ⟨ρ g, hDS (hρD g)⟩, fun g h => Subtype.ext (hρ g h),
      fun g => hM g, fun b hb => ?_⟩
    obtain ⟨g, hg⟩ := hcov b (Finset.mem_image_of_mem _ hb)
    exact ⟨g, Subtype.ext hg⟩

end Model

section QN

variable {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- The unitization with the `ℓ¹` norm is commutative when `A` is. -/
lemma unit_mul_comm (hcomm : ∀ a b : A, a * b = b * a)
    (x y : WithLp 1 (Unitization ℂ A)) : x * y = y * x := by
  have h : (WithLp.ofLp x) * (WithLp.ofLp y) = (WithLp.ofLp y) * (WithLp.ofLp x) := by
    ext
    · simp [mul_comm]
    · simp only [Unitization.snd_mul]
      rw [hcomm (WithLp.ofLp x).snd (WithLp.ofLp y).snd]
      abel
  exact (WithLp.equiv 1 (Unitization ℂ A)).injective h

/-- The embedding of `A` into its unitization, as a continuous linear map. -/
noncomputable def inrL : A →L[ℂ] WithLp 1 (Unitization ℂ A) :=
  LinearMap.mkContinuous
    { toFun := fun a => WithLp.toLp 1 (a : Unitization ℂ A)
      map_add' := fun a b => by
        apply (WithLp.equiv 1 (Unitization ℂ A)).injective
        simp [Unitization.inr_add]
      map_smul' := fun t a => by
        apply (WithLp.equiv 1 (Unitization ℂ A)).injective
        simp [Unitization.inr_smul] }
    1 (fun a => by
      rw [one_mul]
      exact (WithLp.unitization_norm_inr (𝕜 := ℂ) a).le)

omit [CompleteSpace A] in
lemma inrL_apply (a : A) : inrL a = WithLp.toLp 1 (a : Unitization ℂ A) := rfl

omit [CompleteSpace A] in
lemma norm_inrL (a : A) : ‖inrL a‖ = ‖a‖ := WithLp.unitization_norm_inr (𝕜 := ℂ) a

omit [CompleteSpace A] in
lemma inrL_mul (a b : A) : inrL (a * b) = inrL a * inrL b := by
  apply (WithLp.equiv 1 (Unitization ℂ A)).injective
  simp [inrL_apply, WithLp.unitization_mul, Unitization.inr_mul]

/-- Every element of `A` is quasinilpotent in the unitization. -/
theorem quasinilpotent (hcomm : ∀ a b : A, a * b = b * a)
    (hrad : ∀ φ : A →L[ℂ] ℂ, (∀ a b, φ (a * b) = φ a * φ b) → φ = 0)
    (a : A) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ‖(inrL a) ^ n‖ ≤ ε ^ n := by
  let : NormedCommRing (WithLp 1 (Unitization ℂ A)) :=
    { (inferInstance : NormedRing (WithLp 1 (Unitization ℂ A))) with
      mul_comm := unit_mul_comm hcomm }
  have hspec : spectrum ℂ (inrL a) ⊆ {0} := by
    intro z hz
    obtain ⟨f, hf⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
    let φ : A →L[ℂ] ℂ :=
      (WeakDual.CharacterSpace.toCLM f : WithLp 1 (Unitization ℂ A) →L[ℂ] ℂ).comp inrL
    have hφ : φ = 0 := hrad φ (fun x y => by
      change f (inrL (x * y)) = f (inrL x) * f (inrL y)
      rw [inrL_mul, map_mul])
    have : f (inrL a) = 0 := by
      have h : φ a = 0 := by rw [hφ]; rfl
      exact h
    rw [Set.mem_singleton_iff, ← hf, this]
  have hrad0 : spectralRadius ℂ (inrL a) = 0 := by
    unfold spectralRadius
    simp only [ENNReal.iSup_eq_zero]
    intro k hk
    have := hspec hk
    rw [Set.mem_singleton_iff] at this
    simp [this]
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (inrL a)
  rw [hrad0] at hlim
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal (‖(inrL a) ^ n‖ ^ (1 / n : ℝ)) < ENNReal.ofReal ε :=
    hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : n ≠ 0 := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  have h1 := (ENNReal.ofReal_lt_ofReal_iff hε).mp (hn₁ n hn1)
  have h2 : ‖(inrL a) ^ n‖ = (‖(inrL a) ^ n‖ ^ ((n : ℝ)⁻¹)) ^ n :=
    (Real.rpow_inv_natCast_pow (norm_nonneg _) hn0).symm
  rw [h2]
  rw [one_div] at h1
  exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h1.le n

end QN

section Host

variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The relation operators: everything commuting with the `L c` and with `D0` that kills `ξ`. -/
def relOps (L : P →L[ℂ] (E →L[ℂ] E)) (D0 : Submonoid (E →L[ℂ] E)) (ξ : E) :
    Set (E →L[ℂ] E) :=
  {X | X ∈ Subalgebra.centralizer ℂ (Set.range L ∪ (D0 : Set (E →L[ℂ] E))) ∧ X ξ = 0}

omit [CompleteSpace E] in
lemma relOps_comm_L {L : P →L[ℂ] (E →L[ℂ] E)} {D0 : Submonoid (E →L[ℂ] E)} {ξ : E}
    {X : E →L[ℂ] E} (hX : X ∈ relOps L D0 ξ) (c : P) : X * L c = L c * X :=
  ((Subalgebra.mem_centralizer_iff ℂ).mp hX.1 (L c) (Or.inl ⟨c, rfl⟩)).symm

omit [CompleteSpace E] in
lemma relOps_comm_D {L : P →L[ℂ] (E →L[ℂ] E)} {D0 : Submonoid (E →L[ℂ] E)} {ξ : E}
    {X : E →L[ℂ] E} (hX : X ∈ relOps L D0 ξ) (d : E →L[ℂ] E) (hd : d ∈ D0) :
    X * d = d * X :=
  ((Subalgebra.mem_centralizer_iff ℂ).mp hX.1 d (Or.inr hd)).symm

/-- The joint kernel of the relation operators. -/
def hostSpace (L : P →L[ℂ] (E →L[ℂ] E)) (D0 : Submonoid (E →L[ℂ] E)) (ξ : E) :
    Submodule ℂ E where
  carrier := {F | ∀ X ∈ relOps L D0 ξ, X F = 0}
  add_mem' := fun {a b} ha hb X hX => by rw [map_add, ha X hX, hb X hX, add_zero]
  zero_mem' := fun X _ => map_zero X
  smul_mem' := fun t a ha X hX => by rw [map_smul, ha X hX, smul_zero]

omit [CompleteSpace E] in
lemma hostSpace_isClosed (L : P →L[ℂ] (E →L[ℂ] E)) (D0 : Submonoid (E →L[ℂ] E)) (ξ : E) :
    IsClosed (hostSpace L D0 ξ : Set E) := by
  have : (hostSpace L D0 ξ : Set E) = ⋂ X ∈ relOps L D0 ξ, {F | X F = 0} := by
    ext F
    simp [hostSpace]
  rw [this]
  exact isClosed_biInter fun X _ => isClosed_eq X.continuous continuous_const

/-- Restriction of an operator to an invariant submodule. -/
noncomputable def restr (Y : Submodule ℂ E) (T : E →L[ℂ] E) (hT : ∀ F ∈ Y, T F ∈ Y) :
    Y →L[ℂ] Y :=
  (T.comp Y.subtypeL).codRestrict Y (fun F => hT F F.2)

omit [CompleteSpace E] in
lemma restr_apply (Y : Submodule ℂ E) (T : E →L[ℂ] E) (hT : ∀ F ∈ Y, T F ∈ Y) (F : Y) :
    ((restr Y T hT F : Y) : E) = T F := rfl

omit [CompleteSpace E] in
lemma norm_restr_le (Y : Submodule ℂ E) (T : E →L[ℂ] E) (hT : ∀ F ∈ Y, T F ∈ Y) :
    ‖restr Y T hT‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F => ?_
  change ‖T F‖ ≤ ‖T‖ * ‖(F : E)‖
  exact T.le_opNorm _

/-- **Host principle.** -/
theorem model_of_host (L : P →L[ℂ] (E →L[ℂ] E)) (hLmul : ∀ c c', L (c * c') = L c * L c')
    (D0 : Submonoid (E →L[ℂ] E))
    (hG0 : ∀ F : Finset (E →L[ℂ] E), (↑F : Set (E →L[ℂ] E)) ⊆ D0 →
      ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (ρ : G → (E →L[ℂ] E)),
        (∀ g h, ρ (g * h) = ρ g * ρ h) ∧ (∀ g, ‖ρ g‖ ≤ 1) ∧ (∀ g, ρ g ∈ D0) ∧
          ∀ b ∈ F, ∃ g, ρ g = b)
    (ξ : E) (hξ : ‖ξ‖ ≤ 1) (ev : E →L[ℂ] P) (hev : ∀ F, ‖ev F‖ ≤ ‖F‖)
    (hevξ : ∀ c, ev (L c ξ) = c)
    (S : Set P)
    (happ : ∀ a ∈ S, ∀ δ : ℝ, 0 < δ → ∃ y ∈ Submodule.span ℂ (D0 : Set (E →L[ℂ] E)),
      ∃ Z : E →L[ℂ] E, ‖Z‖ ≤ δ ∧ (L a - y - Z) ∈ relOps L D0 ξ) :
    ∃ (Q : Type u) (_ : NormedRing Q) (_ : NormedAlgebra ℂ Q) (_ : CompleteSpace Q)
      (e : P →L[ℂ] Q) (D : Submonoid Q),
      (∀ c c', e (c * c') = e c * e c') ∧ (∀ c, ‖c‖ ≤ ‖e c‖) ∧
      (∀ F : Finset Q, (↑F : Set Q) ⊆ D →
        ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (ρ : G → Q),
          (∀ g h, ρ (g * h) = ρ g * ρ h) ∧ (∀ g, ‖ρ g‖ ≤ 1) ∧ (∀ g, ρ g ∈ D) ∧
            ∀ b ∈ F, ∃ g, ρ g = b) ∧
      (∀ a ∈ S, ∀ δ : ℝ, 0 < δ →
        ∃ y ∈ Submodule.span ℂ (D : Set Q), ‖e a - y‖ < δ) := by
  classical
  set Y : Submodule ℂ E := hostSpace L D0 ξ with hY
  have hYc : IsClosed (Y : Set E) := hostSpace_isClosed L D0 ξ
  have : CompleteSpace Y := hYc.completeSpace_coe
  have hξY : ξ ∈ Y := fun X hX => hX.2
  -- invariance
  have hinvL : ∀ c, ∀ F ∈ Y, L c F ∈ Y := by
    intro c F hF X hX
    have h1 : X (L c F) = (X * L c) F := rfl
    rw [h1, relOps_comm_L hX c]
    change L c (X F) = 0
    rw [hF X hX, map_zero]
  have hinvD : ∀ d ∈ D0, ∀ F ∈ Y, d F ∈ Y := by
    intro d hd F hF X hX
    have h1 : X (d F) = (X * d) F := rfl
    rw [h1, relOps_comm_D hX d hd]
    change d (X F) = 0
    rw [hF X hX, map_zero]
  -- the embedding
  let e₀ : P →ₗ[ℂ] (Y →L[ℂ] Y) :=
    { toFun := fun c => restr Y (L c) (hinvL c)
      map_add' := fun c c' => by
        ext F
        simp [restr_apply]
      map_smul' := fun t c => by
        ext F
        simp [restr_apply] }
  have hbound : ∀ c, ‖e₀ c‖ ≤ ‖L‖ * ‖c‖ := fun c =>
    (norm_restr_le Y (L c) (hinvL c)).trans (L.le_opNorm c)
  let e : P →L[ℂ] (Y →L[ℂ] Y) :=
    ⟨e₀, AddMonoidHomClass.continuous_of_bound e₀ ‖L‖ hbound⟩
  have he : ∀ c, e c = restr Y (L c) (hinvL c) := fun c => rfl
  -- the submonoid
  let D : Submonoid (Y →L[ℂ] Y) :=
    { carrier := {T | ∃ d, ∃ hd : d ∈ D0, T = restr Y d (hinvD d hd)}
      mul_mem' := by
        rintro _ _ ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩
        exact ⟨d * d', D0.mul_mem hd hd', by ext F; rfl⟩
      one_mem' := ⟨1, D0.one_mem, by ext F; rfl⟩ }
  have hspan : ∀ y ∈ Submodule.span ℂ (D0 : Set (E →L[ℂ] E)),
      ∃ hy : (∀ F ∈ Y, y F ∈ Y), restr Y y hy ∈ Submodule.span ℂ (D : Set (Y →L[ℂ] Y)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem d hd => exact ⟨hinvD d hd, Submodule.subset_span ⟨d, hd, rfl⟩⟩
    | zero =>
      refine ⟨fun F _ => by simp, ?_⟩
      have : restr Y (0 : E →L[ℂ] E) (fun F _ => by simp) = 0 := by ext F; rfl
      rw [this]
      exact Submodule.zero_mem _
    | add x z _ _ ihx ihz =>
      obtain ⟨hx, hx'⟩ := ihx
      obtain ⟨hz, hz'⟩ := ihz
      refine ⟨fun F hF => by
        rw [add_apply]
        exact Y.add_mem (hx F hF) (hz F hF), ?_⟩
      have : restr Y (x + z) (fun F hF => by
          rw [add_apply]
          exact Y.add_mem (hx F hF) (hz F hF)) = restr Y x hx + restr Y z hz := by
        ext F; rfl
      rw [this]
      exact Submodule.add_mem _ hx' hz'
    | smul t x _ ihx =>
      obtain ⟨hx, hx'⟩ := ihx
      refine ⟨fun F hF => by
        rw [smul_apply]
        exact Y.smul_mem t (hx F hF), ?_⟩
      have : restr Y (t • x) (fun F hF => by
          rw [smul_apply]
          exact Y.smul_mem t (hx F hF)) = t • restr Y x hx := by
        ext F; rfl
      rw [this]
      exact Submodule.smul_mem _ t hx'
  refine ⟨(Y →L[ℂ] Y), inferInstance, inferInstance, inferInstance, e, D, ?_, ?_, ?_, ?_⟩
  · intro c c'
    rw [he, he, he]
    ext F
    change L (c * c') F = L c (L c' F)
    rw [hLmul]
    rfl
  · intro c
    have h1 : ‖c‖ ≤ ‖L c ξ‖ := by
      have := hev (L c ξ)
      rwa [hevξ] at this
    have h2 : ‖L c ξ‖ ≤ ‖e c‖ * ‖ξ‖ := by
      have := (e c).le_opNorm ⟨ξ, hξY⟩
      exact this
    have h3 : ‖e c‖ * ‖ξ‖ ≤ ‖e c‖ * 1 := mul_le_mul_of_nonneg_left hξ (norm_nonneg (e c))
    linarith
  · intro F hF
    have hch : ∀ T : (Y →L[ℂ] Y), T ∈ F → ∃ d, ∃ hd : d ∈ D0, T = restr Y d (hinvD d hd) :=
      fun T hT => hF hT
    choose! dsel hdsel hTsel using hch
    obtain ⟨G, iG, iF, ρ, hρ, hM, hρD, hcov⟩ := hG0 (F.image dsel) (by
      intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨T, hT, rfl⟩ := hx
      exact hdsel T hT)
    refine ⟨G, iG, iF, fun g => restr Y (ρ g) (hinvD _ (hρD g)), ?_, ?_, ?_, ?_⟩
    · intro g h
      ext F
      change ρ (g * h) F = ρ g (ρ h F)
      rw [hρ]
      rfl
    · intro g
      exact (norm_restr_le Y _ _).trans (hM g)
    · intro g
      exact ⟨ρ g, hρD g, rfl⟩
    · intro T hT
      obtain ⟨g, hg⟩ := hcov (dsel T) (Finset.mem_image_of_mem _ hT)
      refine ⟨g, ?_⟩
      rw [hTsel T hT]
      ext F
      change ρ g F = dsel T F
      rw [hg]
  · intro a ha δ hδ
    obtain ⟨y, hy, Z, hZ, hX⟩ := happ a ha (δ / 2) (by linarith)
    obtain ⟨hyinv, hyspan⟩ := hspan y hy
    refine ⟨restr Y y hyinv, hyspan, ?_⟩
    have hle : ‖e a - restr Y y hyinv‖ ≤ δ / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun F => ?_
      have h0 : (L a - y - Z) (F : E) = 0 := F.2 _ hX
      have h1 : L a (F : E) - y (F : E) = Z (F : E) := by
        have : (L a - y - Z) (F : E) = L a (F : E) - y (F : E) - Z (F : E) := rfl
        rw [this] at h0
        exact sub_eq_zero.mp h0
      change ‖L a (F : E) - y (F : E)‖ ≤ δ / 2 * ‖(F : E)‖
      rw [h1]
      exact (Z.le_opNorm _).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))
    linarith

end Host

section LpModel

variable {I : Type u} [AddCommMonoid I]
variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P]

/-- Bounded `P`-valued functions on the index monoid. -/
abbrev EE (I P : Type u) [NormedCommRing P] : Type u := lp (fun _ : I => P) ∞

omit [AddCommMonoid I] [NormedAlgebra ℂ P] in
lemma EE_apply_le (F : EE I P) (i : I) : ‖F i‖ ≤ ‖F‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero F i

/-- Build an operator on `EE I P` from a pointwise formula. -/
noncomputable def opOf (Φ : EE I P → I → P) (C : ℝ)
    (hadd : ∀ F G, Φ (F + G) = Φ F + Φ G) (hsmul : ∀ (t : ℂ) F, Φ (t • F) = t • Φ F)
    (hbd : ∀ F i, ‖Φ F i‖ ≤ C * ‖F‖) : EE I P →L[ℂ] EE I P :=
  LinearMap.mkContinuous
    { toFun := fun F => ⟨Φ F, memℓp_infty ⟨C * ‖F‖, by
        rintro _ ⟨i, rfl⟩
        exact hbd F i⟩⟩
      map_add' := fun F G => lp.ext (by
        rw [lp.coeFn_add]
        exact hadd F G)
      map_smul' := fun t F => lp.ext (by
        rw [lp.coeFn_smul]
        exact hsmul t F) }
    C (fun F => lp.norm_le_of_forall_le ((norm_nonneg _).trans (hbd F 0)) (fun i => hbd F i))

lemma opOf_apply (Φ : EE I P → I → P) (C : ℝ) (hadd) (hsmul) (hbd) (F : EE I P) (i : I) :
    (opOf Φ C hadd hsmul hbd F) i = Φ F i := rfl

lemma norm_opOf_le (Φ : EE I P → I → P) (C : ℝ) (hC : 0 ≤ C) (hadd) (hsmul) (hbd) :
    ‖opOf Φ C hadd hsmul hbd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Pointwise multiplication by `c`. -/
noncomputable def Lfun (c : P) : EE I P →L[ℂ] EE I P :=
  opOf (fun F i => c * F i) ‖c‖
    (fun F G => by
      funext i
      simp [mul_add])
    (fun t F => by
      funext i
      simp [lp.coeFn_smul])
    (fun F i => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (EE_apply_le F i) (norm_nonneg c)))

lemma Lfun_apply (c : P) (F : EE I P) (i : I) : (Lfun c F) i = c * F i := rfl

lemma norm_Lfun_le (c : P) : ‖(Lfun c : EE I P →L[ℂ] EE I P)‖ ≤ ‖c‖ :=
  norm_opOf_le _ _ (norm_nonneg c) _ _ _

/-- Multiplication, as a linear map into the operators. -/
noncomputable def LopLin : P →ₗ[ℂ] (EE I P →L[ℂ] EE I P) where
  toFun := fun c => Lfun c
  map_add' := fun c c' => by
    ext F i
    simp [Lfun_apply, add_mul]
  map_smul' := fun t c => by
    ext F i
    simp [Lfun_apply, lp.coeFn_smul]

/-- Multiplication, as a continuous linear map into the operators. -/
noncomputable def Lop : P →L[ℂ] (EE I P →L[ℂ] EE I P) :=
  ⟨LopLin, AddMonoidHomClass.continuous_of_bound (LopLin (I := I) (P := P)) 1 (fun c => by
     rw [one_mul]
     exact norm_Lfun_le c)⟩

lemma Lop_coe (c : P) : Lop (I := I) (P := P) c = Lfun c := rfl

lemma Lfun_mul (c c' : P) : (Lfun (c * c') : EE I P →L[ℂ] EE I P) = Lfun c * Lfun c' := by
  ext F i
  change c * c' * F i = c * (c' * F i)
  rw [mul_assoc]

/-- Translation by `v`. -/
noncomputable def tau (v : I) : EE I P →L[ℂ] EE I P :=
  opOf (fun F i => F (i + v)) 1
    (fun F G => by
      funext i
      simp)
    (fun t F => by
      funext i
      simp [lp.coeFn_smul])
    (fun F i => by
      rw [one_mul]
      exact EE_apply_le F _)

lemma tau_apply (v : I) (F : EE I P) (i : I) : (tau (P := P) v F) i = F (i + v) := rfl

lemma norm_tau_le (v : I) : ‖(tau v : EE I P →L[ℂ] EE I P)‖ ≤ 1 :=
  norm_opOf_le _ _ zero_le_one _ _ _

lemma tau_zero : (tau (0 : I) : EE I P →L[ℂ] EE I P) = 1 := by
  ext F i
  change F (i + 0) = F i
  rw [add_zero]

lemma tau_add (v w : I) : (tau (v + w) : EE I P →L[ℂ] EE I P) = tau v * tau w := by
  ext F i
  change F (i + (v + w)) = F (i + v + w)
  rw [add_assoc]

lemma tau_comm (v w : I) :
    (tau v : EE I P →L[ℂ] EE I P) * tau w = tau w * tau v := by
  rw [← tau_add, ← tau_add, add_comm]

lemma Lfun_tau (c : P) (v : I) :
    (Lfun c : EE I P →L[ℂ] EE I P) * tau v = tau v * Lfun c := by
  ext F i
  rfl

lemma Lfun_comm (c c' : P) :
    (Lfun c : EE I P →L[ℂ] EE I P) * Lfun c' = Lfun c' * Lfun c := by
  rw [← Lfun_mul, ← Lfun_mul, mul_comm]

/-- Evaluation at the origin. -/
noncomputable def ev0 : EE I P →L[ℂ] P :=
  LinearMap.mkContinuous
    { toFun := fun F => F 0
      map_add' := fun F G => by simp
      map_smul' := fun t F => by simp [lp.coeFn_smul] }
    1 (fun F => by
      rw [one_mul]
      exact EE_apply_le F 0)

lemma ev0_apply (F : EE I P) : ev0 (I := I) (P := P) F = F 0 := rfl

lemma norm_ev0_le (F : EE I P) : ‖ev0 (I := I) (P := P) F‖ ≤ ‖F‖ := EE_apply_le F 0

section Conv

variable [CompleteSpace P] {J : Type} (x : J → ℝ) (w : J → I)

lemma conv_summable (hx : Summable x) (F : EE I P) (i : I) :
    Summable (fun j => (x j : ℂ) • F (i + w j)) := by
  refine Summable.of_norm_bounded (g := fun j => |x j| * ‖F‖) (hx.abs.mul_right _) fun j => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (EE_apply_le F _) (abs_nonneg _)

/-- The convolution operator `F ↦ ∑ⱼ xⱼ F(· + wⱼ)`. -/
noncomputable def conv (hx : Summable x) : EE I P →L[ℂ] EE I P :=
  opOf (fun F i => ∑' j, (x j : ℂ) • F (i + w j)) (∑' j, |x j|)
    (fun F G => by
      funext i
      simp only [lp.coeFn_add, Pi.add_apply, smul_add]
      exact (conv_summable x w hx F i).tsum_add (conv_summable x w hx G i))
    (fun t F => by
      funext i
      simp only [lp.coeFn_smul, Pi.smul_apply]
      rw [← (conv_summable x w hx F i).tsum_const_smul t]
      refine tsum_congr fun j => ?_
      rw [smul_comm])
    (fun F i => by
      have hs : Summable (fun j => ‖(x j : ℂ) • F (i + w j)‖) :=
        Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (EE_apply_le F _) (abs_nonneg _))
          (hx.abs.mul_right ‖F‖)
      refine (norm_tsum_le_tsum_norm hs).trans ?_
      rw [← hx.abs.tsum_mul_right]
      refine hs.tsum_le_tsum (fun j => ?_) (hx.abs.mul_right _)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (EE_apply_le F _) (abs_nonneg _))

lemma conv_apply (hx : Summable x) (F : EE I P) (i : I) :
    (conv (P := P) x w hx F) i = ∑' j, (x j : ℂ) • F (i + w j) := rfl

lemma norm_conv_le (hx : Summable x) :
    ‖(conv x w hx : EE I P →L[ℂ] EE I P)‖ ≤ ∑' j, |x j| :=
  norm_opOf_le _ _ (tsum_nonneg fun _ => abs_nonneg _) _ _ _

lemma conv_Lfun (hx : Summable x) (c : P) :
    (Lfun c : EE I P →L[ℂ] EE I P) * conv x w hx = conv x w hx * Lfun c := by
  ext F i
  change c * ∑' j, (x j : ℂ) • F (i + w j) = ∑' j, (x j : ℂ) • (c * F (i + w j))
  rw [← (conv_summable x w hx F i).tsum_mul_left c]
  refine tsum_congr fun j => ?_
  rw [mul_smul_comm]

lemma conv_tau (hx : Summable x) (v : I) :
    (tau v : EE I P →L[ℂ] EE I P) * conv x w hx = conv x w hx * tau v := by
  ext F i
  change ∑' j, (x j : ℂ) • F (i + v + w j) = ∑' j, (x j : ℂ) • F (i + w j + v)
  refine tsum_congr fun j => ?_
  rw [add_right_comm]

end Conv

end LpModel

section UCore

variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P]

/-- The block recursion: factor `n` either keeps `k` (weight `α n`) or raises it (weight `β n`). -/
def U (α β : ℕ → ℂ) : ℕ → (ℕ → P) → ℕ → P
  | 0, f, k => f k
  | n + 1, f, k => α n • U α β n f k + β n • U α β n f (k + 1)

lemma U_zero (α β : ℕ → ℂ) (f : ℕ → P) (k : ℕ) : U α β 0 f k = f k := rfl

lemma U_succ (α β : ℕ → ℂ) (n : ℕ) (f : ℕ → P) (k : ℕ) :
    U α β (n + 1) f k = α n • U α β n f k + β n • U α β n f (k + 1) := rfl

lemma U_add (α β : ℕ → ℂ) (n : ℕ) (f g : ℕ → P) (k : ℕ) :
    U α β n (fun k => f k + g k) k = U α β n f k + U α β n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [U_succ, U_succ, U_succ, ih, ih, smul_add, smul_add]
    abel

lemma U_smul (α β : ℕ → ℂ) (n : ℕ) (c : ℂ) (f : ℕ → P) (k : ℕ) :
    U α β n (fun k => c • f k) k = c • U α β n f k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [U_succ, U_succ, ih, ih, smul_add, smul_comm (α n) c, smul_comm (β n) c]

lemma U_mul (α β : ℕ → ℂ) (n : ℕ) (a : P) (f : ℕ → P) (k : ℕ) :
    U α β n (fun k => a * f k) k = a * U α β n f k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [U_succ, U_succ, ih, ih, mul_add, mul_smul_comm, mul_smul_comm]

lemma U_shift (α β : ℕ → ℂ) (n : ℕ) (f : ℕ → P) (k : ℕ) :
    U α β n (fun k => f (k + 1)) k = U α β n f (k + 1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [U_succ, U_succ, ih, ih]

lemma U_congr {α β α' β' : ℕ → ℂ} (n : ℕ) (hα : ∀ i < n, α i = α' i)
    (hβ : ∀ i < n, β i = β' i) (f : ℕ → P) (k : ℕ) :
    U α β n f k = U α' β' n f k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun i hi => hα i (Nat.lt_succ_of_lt hi)) (fun i hi => hβ i (Nat.lt_succ_of_lt hi))
    rw [U_succ, U_succ, h1, h1, hα n (Nat.lt_succ_self n), hβ n (Nat.lt_succ_self n)]

lemma U_norm (α β : ℕ → ℂ) (n : ℕ) (f : ℕ → P) (hf : ∀ k, ‖f k‖ ≤ 1) (k : ℕ) :
    ‖U α β n f k‖ ≤ ∏ i ∈ Finset.range n, (‖α i‖ + ‖β i‖) := by
  induction n generalizing k with
  | zero =>
    rw [U_zero]
    simpa using hf k
  | succ n ih =>
    rw [U_succ, Finset.prod_range_succ]
    have hp : 0 ≤ ∏ i ∈ Finset.range n, (‖α i‖ + ‖β i‖) :=
      Finset.prod_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖α n • U α β n f k + β n • U α β n f (k + 1)‖
        ≤ ‖α n • U α β n f k‖ + ‖β n • U α β n f (k + 1)‖ := norm_add_le _ _
      _ = ‖α n‖ * ‖U α β n f k‖ + ‖β n‖ * ‖U α β n f (k + 1)‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ ‖α n‖ * (∏ i ∈ Finset.range n, (‖α i‖ + ‖β i‖)) +
            ‖β n‖ * (∏ i ∈ Finset.range n, (‖α i‖ + ‖β i‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih k) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (ih (k + 1)) (norm_nonneg _))
      _ = (∏ i ∈ Finset.range n, (‖α i‖ + ‖β i‖)) * (‖α n‖ + ‖β n‖) := by ring

lemma U_one (α β : ℕ → ℂ) (n : ℕ) (hα : ∀ i < n, α i = 1) (hβ : ∀ i < n, β i = 0)
    (f : ℕ → P) (k : ℕ) : U α β n f k = f k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun i hi => hα i (Nat.lt_succ_of_lt hi)) (fun i hi => hβ i (Nat.lt_succ_of_lt hi))
    rw [U_succ, h1, h1, hα n (Nat.lt_succ_self n), hβ n (Nat.lt_succ_self n), one_smul, zero_smul,
      add_zero]

/-- Dependence on the pair of weights at one index is linear. -/
lemma U_update (α β : ℕ → ℂ) (n i : ℕ) (hi : i < n) (a b : ℂ) (f : ℕ → P) (k : ℕ) :
    U (Function.update α i a) (Function.update β i b) n f k =
      a • U (Function.update α i 1) (Function.update β i 0) n f k +
        b • U (Function.update α i 0) (Function.update β i 1) n f k := by
  induction n generalizing k with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hne : n ≠ i := (Nat.ne_of_lt hlt).symm
      rw [U_succ, U_succ, U_succ, ih hlt, ih hlt]
      simp only [Function.update_of_ne hne]
      simp only [smul_add, smul_comm (α n) a, smul_comm (α n) b, smul_comm (β n) a,
        smul_comm (β n) b]
      abel
    · have hc : ∀ (a' b' : ℂ) (k' : ℕ),
          U (Function.update α i a') (Function.update β i b') i f k' = U α β i f k' := by
        intro a' b' k'
        exact U_congr i (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _)
          (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _) f k'
      rw [U_succ, U_succ, U_succ]
      simp only [Function.update_self, hc]
      simp

/-- Summing over the index whose pair is replaced by `(0, α i)`. -/
lemma U_sum (α β : ℕ → ℂ) (n : ℕ) (f : ℕ → P) (k₀ : ℕ) :
    ∑ i ∈ Finset.range n, U (Function.update α i 0) (Function.update β i (α i)) n f k₀ =
      U α β n (fun k => ((n : ℂ) + (k₀ : ℂ) - (k : ℂ)) • f (k + 1)) k₀ := by
  induction n generalizing k₀ with
  | zero => simp [U_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlast : U (Function.update α n 0) (Function.update β n (α n)) (n + 1) f k₀ =
        α n • U α β n f (k₀ + 1) := by
      rw [U_succ]
      simp only [Function.update_self, zero_smul, zero_add]
      congr 1
      exact U_congr n (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _)
        (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _) f (k₀ + 1)
    have hfirst : ∀ i ∈ Finset.range n,
        U (Function.update α i 0) (Function.update β i (α i)) (n + 1) f k₀ =
          α n • U (Function.update α i 0) (Function.update β i (α i)) n f k₀ +
            β n • U (Function.update α i 0) (Function.update β i (α i)) n f (k₀ + 1) := by
      intro i hi
      have hne : n ≠ i := (Nat.ne_of_lt (Finset.mem_range.mp hi)).symm
      rw [U_succ]
      simp only [Function.update_of_ne hne]
    rw [Finset.sum_congr rfl hfirst, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      ih k₀, ih (k₀ + 1), hlast, U_succ]
    have h1 : U α β n (fun k => (((n + 1 : ℕ) : ℂ) + (k₀ : ℂ) - (k : ℂ)) • f (k + 1)) k₀ =
        U α β n (fun k => ((n : ℂ) + (k₀ : ℂ) - (k : ℂ)) • f (k + 1)) k₀ +
          U α β n f (k₀ + 1) := by
      rw [← U_shift, ← U_add]
      congr 1
      funext k
      push_cast
      rw [show ((n : ℂ) + 1 + (k₀ : ℂ) - (k : ℂ)) = ((n : ℂ) + (k₀ : ℂ) - (k : ℂ)) + 1 by ring,
        add_smul, one_smul]
    have h2 : U α β n (fun k => (((n + 1 : ℕ) : ℂ) + (k₀ : ℂ) - (k : ℂ)) • f (k + 1)) (k₀ + 1) =
        U α β n (fun k => ((n : ℂ) + ((k₀ + 1 : ℕ) : ℂ) - (k : ℂ)) • f (k + 1)) (k₀ + 1) := by
      congr 1
      funext k
      push_cast
      congr 1
      ring
    rw [h1, h2, smul_add]
    abel

end UCore

section Gamma

/-- The ramp `max (1 - k / M) 0`. -/
noncomputable def wfun (M : ℕ) (k : ℕ) : ℝ := max (1 - (k : ℝ) / M) 0

/-- Iterated forward differences of the ramp. -/
noncomputable def dw (M : ℕ) : ℕ → ℕ → ℝ
  | 0, k => wfun M k
  | q + 1, k => dw M q k - dw M q (k + 1)

lemma dw_succ (M q k : ℕ) : dw M (q + 1) k = dw M q k - dw M q (k + 1) := rfl

lemma wfun_eq_zero {M k : ℕ} (hM : 0 < M) (h : M ≤ k) : wfun M k = 0 := by
  unfold wfun
  apply max_eq_right
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have : (1 : ℝ) ≤ (k : ℝ) / M := by
    rw [le_div_iff₀ hM', one_mul]
    exact_mod_cast h
  linarith

lemma dw_eq_zero {M : ℕ} (hM : 0 < M) (q : ℕ) : ∀ k, M ≤ k → dw M q k = 0 := by
  induction q with
  | zero => exact fun k h => wfun_eq_zero hM h
  | succ q ih =>
    intro k h
    rw [dw_succ, ih k h, ih (k + 1) (Nat.le_succ_of_le h), sub_zero]

lemma wfun_abs_le (M k : ℕ) : |wfun M k| ≤ 1 := by
  unfold wfun
  have h0 : (0 : ℝ) ≤ (k : ℝ) / M := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg M)
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) zero_le_one

lemma wfun_diff_le {M : ℕ} (hM : 0 < M) (k : ℕ) : |wfun M k - wfun M (k + 1)| ≤ 1 / M := by
  unfold wfun
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have : (1 - (k : ℝ) / M) - (1 - ((k + 1 : ℕ) : ℝ) / M) = 1 / M := by
    push_cast
    field_simp
    ring
  rw [this, abs_of_nonneg (by positivity)]

lemma dw_abs_le (M : ℕ) (q : ℕ) : ∀ k, |dw M q k| ≤ 2 ^ q := by
  induction q with
  | zero =>
    intro k
    have h : dw M 0 k = wfun M k := rfl
    rw [h, pow_zero]
    exact wfun_abs_le M k
  | succ q ih =>
    intro k
    rw [dw_succ, pow_succ]
    have := abs_sub (dw M q k) (dw M q (k + 1))
    linarith [ih k, ih (k + 1)]

lemma dw_abs_le' {M : ℕ} (hM : 0 < M) (q : ℕ) : ∀ k, |dw M (q + 1) k| ≤ 2 ^ q / M := by
  induction q with
  | zero =>
    intro k
    simpa [dw] using wfun_diff_le hM k
  | succ q ih =>
    intro k
    rw [dw_succ, pow_succ]
    have := abs_sub (dw M (q + 1) k) (dw M (q + 1) (k + 1))
    have h1 := ih k
    have h2 := ih (k + 1)
    have : (2 : ℝ) ^ q * 2 / M = 2 ^ q / M + 2 ^ q / M := by ring
    linarith

/-- The factorial weights `(M - k)! / M!`. -/
noncomputable def cfun (M k : ℕ) : ℝ := ((M - k).factorial : ℝ) / (M.factorial : ℝ)

lemma cfun_zero (M : ℕ) : cfun M 0 = 1 := by
  unfold cfun
  rw [Nat.sub_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))

lemma cfun_nonneg (M k : ℕ) : 0 ≤ cfun M k := by
  unfold cfun
  positivity

lemma cfun_le_one (M k : ℕ) : cfun M k ≤ 1 := by
  unfold cfun
  rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos M))]
  exact_mod_cast Nat.factorial_le (Nat.sub_le M k)

lemma cfun_succ {M k : ℕ} (h : k < M) : cfun M k = ((M : ℝ) - k) * cfun M (k + 1) := by
  unfold cfun
  have h1 : M - k = (M - (k + 1)) + 1 := by omega
  have h2 : ((M - k).factorial : ℝ) = ((M : ℝ) - k) * ((M - (k + 1)).factorial : ℝ) := by
    rw [h1, Nat.factorial_succ, ← h1]
    push_cast
    rw [Nat.cast_sub (le_of_lt h)]
  rw [h2, mul_div_assoc]

/-- The coefficients of the nilpotent approximation. -/
noncomputable def gam (ε : ℝ) (M k q : ℕ) : ℝ := (ε⁻¹) ^ q * cfun M k * dw M q k

lemma gam_zero_zero (ε : ℝ) {M : ℕ} : gam ε M 0 0 = 1 := by
  unfold gam
  have : dw M 0 0 = 1 := by
    change wfun M 0 = 1
    unfold wfun
    simp
  rw [this, cfun_zero]
  simp

lemma gam_rec {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 0 < M) (k q : ℕ) :
    ε * gam ε M k (q + 1) = gam ε M k q - ((M : ℝ) - k) * gam ε M (k + 1) q := by
  unfold gam
  rw [dw_succ, pow_succ]
  have hε' : ε ≠ 0 := ne_of_gt hε
  rcases lt_or_ge k M with h | h
  · rw [cfun_succ h]
    field_simp
    try ring
  · rw [dw_eq_zero hM q (k + 1) (Nat.le_succ_of_le h)]
    field_simp
    try ring

variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P] [NormOneClass P]

omit [NormedAlgebra ℂ P] in
/-- **Nilpotent approximation coefficients** for a quasinilpotent contraction. -/
theorem exists_gamma (a : P) (ha : ‖a‖ ≤ 1)
    (hqn : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ‖a ^ n‖ ≤ ε ^ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (γ : ℕ → ℕ → ℝ), γ 0 0 = 1 ∧
      (∀ k q, ε * γ k (q + 1) = γ k q - ((M : ℝ) - k) * γ (k + 1) q) ∧
      (∀ k q, |γ k q| * ‖a ^ (k + q)‖ ≤ 1) := by
  obtain ⟨q₀, hq₀⟩ := hqn (ε / 2) (by linarith)
  set M : ℕ := ⌈(2 / ε + 1) ^ q₀⌉₊ + 1 with hMdef
  have hM : 0 < M := Nat.succ_pos _
  have hMge : (2 / ε + 1) ^ q₀ ≤ (M : ℝ) := by
    have h1 : (2 / ε + 1) ^ q₀ ≤ (⌈(2 / ε + 1) ^ q₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(2 / ε + 1) ^ q₀⌉₊ : ℕ) : ℝ) ≤ (M : ℝ) := by
      rw [hMdef]
      push_cast
      linarith
    linarith
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hapow : ∀ n : ℕ, ‖a ^ n‖ ≤ 1 := fun n =>
    (norm_pow_le a n).trans (pow_le_one₀ (norm_nonneg a) ha)
  have hsplit : ∀ k q : ℕ, ‖a ^ (k + q)‖ ≤ ‖a ^ q‖ := by
    intro k q
    rw [pow_add]
    calc ‖a ^ k * a ^ q‖ ≤ ‖a ^ k‖ * ‖a ^ q‖ := norm_mul_le _ _
      _ ≤ 1 * ‖a ^ q‖ := mul_le_mul_of_nonneg_right (hapow k) (norm_nonneg _)
      _ = ‖a ^ q‖ := one_mul _
  refine ⟨M, gam ε M, gam_zero_zero ε, gam_rec hε hM, ?_⟩
  intro k q
  have hc0 := cfun_nonneg M k
  have hc1 := cfun_le_one M k
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have habs : |gam ε M k q| = (ε⁻¹) ^ q * cfun M k * |dw M q k| := by
    unfold gam
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hεinv.le q), abs_of_nonneg hc0]
  rw [habs]
  have hn0 : 0 ≤ ‖a ^ (k + q)‖ := norm_nonneg _
  have hpw : 0 ≤ (ε⁻¹) ^ q := pow_nonneg hεinv.le q
  -- reduce to the case without the factorial weight
  have hred : (ε⁻¹) ^ q * cfun M k * |dw M q k| * ‖a ^ (k + q)‖ ≤
      (ε⁻¹) ^ q * |dw M q k| * ‖a ^ q‖ := by
    have h1 : (ε⁻¹) ^ q * cfun M k * |dw M q k| ≤ (ε⁻¹) ^ q * |dw M q k| := by
      have : (ε⁻¹) ^ q * cfun M k ≤ (ε⁻¹) ^ q * 1 := mul_le_mul_of_nonneg_left hc1 hpw
      calc (ε⁻¹) ^ q * cfun M k * |dw M q k| ≤ (ε⁻¹) ^ q * 1 * |dw M q k| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = (ε⁻¹) ^ q * |dw M q k| := by ring
    exact mul_le_mul h1 (hsplit k q) hn0 (mul_nonneg hpw (abs_nonneg _))
  refine hred.trans ?_
  rcases Nat.lt_or_ge q q₀ with hq | hq
  · rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · have : |dw M 0 k| ≤ 1 := by simpa using dw_abs_le M 0 k
      have h2 : ‖a ^ 0‖ ≤ 1 := hapow 0
      calc (ε⁻¹) ^ 0 * |dw M 0 k| * ‖a ^ 0‖ = |dw M 0 k| * ‖a ^ 0‖ := by simp
        _ ≤ 1 * 1 := mul_le_mul this h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have hd := dw_abs_le' hM q' k
      have h2 : ‖a ^ (q' + 1)‖ ≤ 1 := hapow _
      have hbase : (1 : ℝ) ≤ 2 / ε + 1 := by
        have : 0 < 2 / ε := by positivity
        linarith
      have h3 : (ε⁻¹) ^ (q' + 1) * 2 ^ q' ≤ (2 / ε + 1) ^ q₀ := by
        have h4 : (ε⁻¹) ^ (q' + 1) * 2 ^ q' ≤ (2 / ε) ^ (q' + 1) := by
          rw [div_eq_mul_inv, mul_pow, mul_comm ((2 : ℝ) ^ (q' + 1))]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hεinv.le _)
          exact pow_le_pow_right₀ one_le_two (Nat.le_succ q')
        have h5 : (2 / ε) ^ (q' + 1) ≤ (2 / ε + 1) ^ (q' + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have h6 : (2 / ε + 1) ^ (q' + 1) ≤ (2 / ε + 1) ^ q₀ :=
          pow_le_pow_right₀ hbase (le_of_lt hq)
        linarith
      calc (ε⁻¹) ^ (q' + 1) * |dw M (q' + 1) k| * ‖a ^ (q' + 1)‖
          ≤ (ε⁻¹) ^ (q' + 1) * (2 ^ q' / M) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd (pow_nonneg hεinv.le _)) h2 (norm_nonneg _)
              (mul_nonneg (pow_nonneg hεinv.le _) (by positivity))
        _ = (ε⁻¹) ^ (q' + 1) * 2 ^ q' / M := by ring
        _ ≤ 1 := by
            rw [div_le_one hM']
            exact h3.trans hMge
  · have hd := dw_abs_le M q k
    have h2 := hq₀ q hq
    calc (ε⁻¹) ^ q * |dw M q k| * ‖a ^ q‖
        ≤ (ε⁻¹) ^ q * 2 ^ q * (ε / 2) ^ q :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd hpw) h2 (norm_nonneg _)
            (mul_nonneg hpw (by positivity))
      _ = (ε⁻¹ * 2 * (ε / 2)) ^ q := by rw [mul_pow, mul_pow]
      _ = 1 := by
          have : ε⁻¹ * 2 * (ε / 2) = 1 := by
            field_simp
          rw [this, one_pow]

end Gamma

section BlockId

variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P]

lemma U_sub (α β : ℕ → ℂ) (n : ℕ) (f g : ℕ → P) (k : ℕ) :
    U α β n (fun k => f k - g k) k = U α β n f k - U α β n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [U_succ, U_succ, U_succ, ih, ih, smul_sub, smul_sub]
    abel

/-- The hypotheses on the scalar chain, for an abstract translation structure `tr`. -/
structure ChainHyp {J G0 : Type} (x : J → ℝ) (κ η : ℝ) (t0 t1 : G0 → ℝ)
    (tr : J → G0 → G0) : Prop where
  hx : Summable x
  hη : 0 < η
  hb : ∀ S, |t0 S| + η * |t1 S| ≤ 1
  h0 : ∀ S, ∑' j, x j * t0 (tr j S) = κ * t0 S
  h1 : ∀ S, ∑' j, x j * t1 (tr j S) = κ * t1 S + t0 S

/-- Weights attached to the copies. -/
def alf {G0 : Type} (t0 : G0 → ℝ) (g : ℕ → G0) : ℕ → ℂ := fun i => (t0 (g i) : ℂ)

/-- Weights attached to the copies. -/
def bet {G0 : Type} (η : ℝ) (t1 : G0 → ℝ) (g : ℕ → G0) : ℕ → ℂ :=
  fun i => ((η * t1 (g i) : ℝ) : ℂ)

/-- The block function for one generator. -/
def blk {G0 : Type} (t0 : G0 → ℝ) (η : ℝ) (t1 : G0 → ℝ) (g : ℕ → G0) (M : ℕ) (f : ℕ → P) : P :=
  U (alf t0 g) (bet η t1 g) M f 0

variable {J G0 : Type} {x : J → ℝ} {κ η : ℝ} {t0 t1 : G0 → ℝ} {tr : J → G0 → G0}

lemma alf_update (t0 : G0 → ℝ) (g : ℕ → G0) (i : ℕ) (s : G0) :
    alf t0 (Function.update g i s) = Function.update (alf t0 g) i (t0 s : ℂ) := by
  funext i'
  by_cases h : i' = i
  · subst h
    simp [alf]
  · simp [alf, Function.update_of_ne h]

lemma bet_update (η : ℝ) (t1 : G0 → ℝ) (g : ℕ → G0) (i : ℕ) (s : G0) :
    bet η t1 (Function.update g i s) =
      Function.update (bet η t1 g) i ((η * t1 s : ℝ) : ℂ) := by
  funext i'
  by_cases h : i' = i
  · subst h
    simp [bet]
  · simp [bet, Function.update_of_ne h]

lemma ChainHyp.abs_t0_le (h : ChainHyp x κ η t0 t1 tr) (S : G0) : |t0 S| ≤ 1 := by
  have := h.hb S
  have h2 : 0 ≤ η * |t1 S| := mul_nonneg h.hη.le (abs_nonneg _)
  linarith

lemma ChainHyp.abs_t1_le (h : ChainHyp x κ η t0 t1 tr) (S : G0) : η * |t1 S| ≤ 1 := by
  have := h.hb S
  have h2 : 0 ≤ |t0 S| := abs_nonneg _
  linarith

lemma ChainHyp.summable0 (h : ChainHyp x κ η t0 t1 tr) (S : J → G0) :
    Summable (fun j => x j * t0 (S j)) := by
  refine Summable.of_norm_bounded (g := fun j => |x j|) h.hx.abs fun j => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |x j| * |t0 (S j)| ≤ |x j| * 1 :=
        mul_le_mul_of_nonneg_left (h.abs_t0_le _) (abs_nonneg _)
    _ = |x j| := mul_one _

lemma ChainHyp.summable1 (h : ChainHyp x κ η t0 t1 tr) (S : J → G0) :
    Summable (fun j => x j * (η * t1 (S j))) := by
  refine Summable.of_norm_bounded (g := fun j => |x j|) h.hx.abs fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h.hη]
  calc |x j| * (η * |t1 (S j)|) ≤ |x j| * 1 :=
        mul_le_mul_of_nonneg_left (h.abs_t1_le _) (abs_nonneg _)
    _ = |x j| := mul_one _

variable [CompleteSpace P]

omit [CompleteSpace P] in
/-- Translating copy `i` and summing against `x`. -/
lemma blk_translate (h : ChainHyp x κ η t0 t1 tr) (g : ℕ → G0) (M i : ℕ) (hi : i < M)
    (f : ℕ → P) :
    ∑' j, (x j : ℂ) • blk t0 η t1 (Function.update g i (tr j (g i))) M f -
        (κ : ℂ) • blk t0 η t1 g M f =
      (η : ℂ) • U (Function.update (alf t0 g) i 0)
        (Function.update (bet η t1 g) i (alf t0 g i)) M f 0 := by
  set A : P := U (Function.update (alf t0 g) i 1) (Function.update (bet η t1 g) i 0) M f 0
    with hA
  set B : P := U (Function.update (alf t0 g) i 0) (Function.update (bet η t1 g) i 1) M f 0
    with hB
  have e1 : ∀ s : G0, blk t0 η t1 (Function.update g i s) M f =
      (t0 s : ℂ) • A + ((η * t1 s : ℝ) : ℂ) • B := by
    intro s
    unfold blk
    rw [alf_update, bet_update, U_update _ _ _ _ hi]
  have e2 : blk t0 η t1 g M f = (t0 (g i) : ℂ) • A + ((η * t1 (g i) : ℝ) : ℂ) • B := by
    have := e1 (g i)
    rwa [Function.update_eq_self] at this
  have e3 : U (Function.update (alf t0 g) i 0) (Function.update (bet η t1 g) i (alf t0 g i)) M f 0
      = (t0 (g i) : ℂ) • B := by
    rw [U_update _ _ _ _ hi, zero_smul, zero_add]
    rfl
  have hs0 := h.summable0 (fun j => tr j (g i))
  have hs1 := h.summable1 (fun j => tr j (g i))
  have hs0c : Summable (fun j => ((x j * t0 (tr j (g i)) : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr hs0
  have hs1c : Summable (fun j => ((x j * (η * t1 (tr j (g i))) : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr hs1
  have hsum : ∑' j, (x j : ℂ) • blk t0 η t1 (Function.update g i (tr j (g i))) M f =
      ((κ * t0 (g i) : ℝ) : ℂ) • A + ((η * (κ * t1 (g i) + t0 (g i)) : ℝ) : ℂ) • B := by
    have hc : ∀ j, (x j : ℂ) • blk t0 η t1 (Function.update g i (tr j (g i))) M f =
        ((x j * t0 (tr j (g i)) : ℝ) : ℂ) • A + ((x j * (η * t1 (tr j (g i))) : ℝ) : ℂ) • B := by
      intro j
      rw [e1, smul_add, smul_smul, smul_smul]
      push_cast
      rfl
    rw [tsum_congr hc, (hs0c.smul_const A).tsum_add (hs1c.smul_const B), hs0c.tsum_smul_const,
      hs1c.tsum_smul_const, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, h.h0]
    have h4 : ∑' j, x j * (η * t1 (tr j (g i))) = η * (κ * t1 (g i) + t0 (g i)) := by
      rw [← h.h1, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      ring
    rw [h4]
  rw [hsum, e2, e3]
  simp only [Algebra.smul_def]
  push_cast
  try simp only [map_mul, map_add]
  ring

omit [CompleteSpace P] in
/-- **The block identity.** -/
theorem blk_identity (h : ChainHyp x κ η t0 t1 tr) (g : ℕ → G0) (M : ℕ) (f : ℕ → ℕ → P)
    (a : P) (ε : ℝ)
    (hf : ∀ q k, a * f q k - ((M : ℂ) - (k : ℂ)) • f q (k + 1) = (ε : ℂ) • f (q + 1) k)
    (q : ℕ) :
    a * blk t0 η t1 g M (f q) -
        (η : ℂ)⁻¹ • ∑ i ∈ Finset.range M,
          (∑' j, (x j : ℂ) • blk t0 η t1 (Function.update g i (tr j (g i))) M (f q) -
            (κ : ℂ) • blk t0 η t1 g M (f q)) =
      (ε : ℂ) • blk t0 η t1 g M (f (q + 1)) := by
  have hη : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h.hη)
  rw [Finset.sum_congr rfl (fun i hi => blk_translate h g M i (Finset.mem_range.mp hi) (f q)),
    ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hη, one_smul, U_sum]
  unfold blk
  rw [← U_mul, ← U_smul, ← U_sub]
  congr 1
  funext k
  simp only [Nat.cast_zero, add_zero]
  exact hf q k

end BlockId

section Global

variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P] [NormOneClass P]

/-- The index monoid: Boolean coordinates (block, copy, bit) and one counter per block. -/
abbrev Idx (Bk : Type u) (J : Type) : Type u :=
  (Bk →₀ (ℕ →₀ (J →₀ ZMod 2))) × (Bk →₀ ℕ)

/-- Data attached to the blocks. -/
structure BlockData (Bk : Type u) (P : Type u) [NormedCommRing P] where
  a : Bk → P
  M : Bk → ℕ
  γ : Bk → ℕ → ℕ → ℝ
  ε : Bk → ℝ
  hγ0 : ∀ b, γ b 0 0 = 1
  hγrec : ∀ b k q, ε b * γ b k (q + 1) = γ b k q - ((M b : ℝ) - k) * γ b (k + 1) q
  hγn : ∀ b k q, |γ b k q| * ‖a b ^ (k + q)‖ ≤ 1

variable {Bk : Type u} [DecidableEq Bk] {J : Type} (dat : BlockData Bk P)
variable {x : J → ℝ} {κ η : ℝ} {t0 t1 : (J →₀ ZMod 2) → ℝ}

/-- The base function of a block. -/
def fblk (b : Bk) (q k : ℕ) : P := ((dat.γ b k q : ℝ) : ℂ) • dat.a b ^ (k + q)

omit [NormOneClass P] [DecidableEq Bk] in
lemma norm_fblk_le (b : Bk) (q k : ℕ) : ‖fblk dat b q k‖ ≤ 1 := by
  unfold fblk
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact dat.hγn b k q

omit [NormOneClass P] [DecidableEq Bk] in
lemma fblk_rec (b : Bk) (q k : ℕ) :
    dat.a b * fblk dat b q k - ((dat.M b : ℂ) - (k : ℂ)) • fblk dat b q (k + 1) =
      (dat.ε b : ℂ) • fblk dat b (q + 1) k := by
  unfold fblk
  have e1 : dat.a b * (((dat.γ b k q : ℝ) : ℂ) • dat.a b ^ (k + q)) =
      ((dat.γ b k q : ℝ) : ℂ) • dat.a b ^ (k + q + 1) := by
    rw [mul_smul_comm, ← pow_succ']
  have e2 : dat.a b ^ (k + 1 + q) = dat.a b ^ (k + q + 1) := by
    congr 1
    omega
  have e3 : dat.a b ^ (k + (q + 1)) = dat.a b ^ (k + q + 1) := by
    congr 1
  rw [e1, e2, e3, smul_smul, smul_smul, ← sub_smul]
  congr 1
  have := dat.hγrec b k q
  have h2 : ((dat.ε b * dat.γ b k (q + 1) : ℝ) : ℂ) =
      ((dat.γ b k q - ((dat.M b : ℝ) - k) * dat.γ b (k + 1) q : ℝ) : ℂ) := by
    rw [this]
  push_cast at h2
  rw [h2]

/-- The block function on the index monoid. -/
def Hb (t0 : (J →₀ ZMod 2) → ℝ) (η : ℝ) (t1 : (J →₀ ZMod 2) → ℝ) (b : Bk) (ι : Idx Bk J) : P :=
  blk t0 η t1 (fun i => ι.1 b i) (dat.M b) (fblk dat b (ι.2 b))

/-- The cyclic vector. -/
noncomputable def Hhat (t0 : (J →₀ ZMod 2) → ℝ) (η : ℝ) (t1 : (J →₀ ZMod 2) → ℝ)
    (ι : Idx Bk J) : P :=
  ∏ᶠ b, Hb dat t0 η t1 b ι

/-- The chain hypotheses for the translation structure of the Boolean group. -/
abbrev ChainB (x : J → ℝ) (κ η : ℝ) (t0 t1 : (J →₀ ZMod 2) → ℝ) : Prop :=
  ChainHyp x κ η t0 t1 (fun j S => S + Finsupp.single j 1)

omit [NormOneClass P] [DecidableEq Bk] in
lemma norm_Hb_le (h : ChainB x κ η t0 t1) (b : Bk) (ι : Idx Bk J) :
    ‖Hb dat t0 η t1 b ι‖ ≤ 1 := by
  unfold Hb blk
  refine (U_norm _ _ _ _ (norm_fblk_le dat b _) 0).trans ?_
  refine Finset.prod_le_one (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ => ?_
  unfold alf bet
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos h.hη]
  exact h.hb _

omit [NormOneClass P] [DecidableEq Bk] in
lemma Hb_eq_one (h : ChainB x κ η t0 t1) (h00 : t0 0 = 1) (b : Bk) (ι : Idx Bk J)
    (h1 : ι.1 b = 0) (h2 : ι.2 b = 0) : Hb dat t0 η t1 b ι = 1 := by
  have ht1 : t1 0 = 0 := by
    have := h.hb 0
    rw [h00, abs_one] at this
    have h3 : η * |t1 0| ≤ 0 := by linarith
    have h4 : |t1 0| ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos h.hη hc
      linarith
    exact abs_nonpos_iff.mp h4
  unfold Hb blk
  rw [U_one]
  · unfold fblk
    rw [h2, dat.hγ0 b]
    simp
  · intro i _
    unfold alf
    rw [h1]
    simp [h00]
  · intro i _
    unfold bet
    rw [h1]
    simp [ht1]

omit [NormOneClass P] in
lemma mulSupport_Hb (h : ChainB x κ η t0 t1) (h00 : t0 0 = 1) (ι : Idx Bk J) :
    Function.mulSupport (fun b => Hb dat t0 η t1 b ι) ⊆ ↑(ι.1.support ∪ ι.2.support) := by
  classical
  intro b hb
  by_contra hn
  rw [Finset.mem_coe, Finset.mem_union, not_or] at hn
  exact hb (Hb_eq_one dat h h00 b ι (Finsupp.notMem_support_iff.mp hn.1)
    (Finsupp.notMem_support_iff.mp hn.2))

lemma norm_Hhat_le (h : ChainB x κ η t0 t1) (h00 : t0 0 = 1) (ι : Idx Bk J) :
    ‖Hhat dat t0 η t1 ι‖ ≤ 1 := by
  classical
  unfold Hhat
  rw [finprod_eq_prod_of_mulSupport_subset _ (mulSupport_Hb dat h h00 ι)]
  refine (Finset.norm_prod_le _ _).trans ?_
  exact Finset.prod_le_one (fun b _ => norm_nonneg _) (fun b _ => norm_Hb_le dat h b ι)

omit [NormOneClass P] [DecidableEq Bk] in
lemma Hhat_zero (h : ChainB x κ η t0 t1) (h00 : t0 0 = 1) :
    Hhat dat t0 η t1 (0 : Idx Bk J) = 1 := by
  unfold Hhat
  exact finprod_eq_one_of_forall_eq_one fun b => Hb_eq_one dat h h00 b 0 rfl rfl

omit [NormOneClass P] in
/-- Changing the index only in block `b` changes only the factor of `b`. -/
lemma Hhat_factor (h : ChainB x κ η t0 t1) (h00 : t0 0 = 1) (b : Bk) (ι ι' : Idx Bk J)
    (hι : ∀ b', b' ≠ b → ι'.1 b' = ι.1 b' ∧ ι'.2 b' = ι.2 b') :
    Hhat dat t0 η t1 ι' =
      Hb dat t0 η t1 b ι' * ∏ᶠ (b') (_ : b' ≠ b), Hb dat t0 η t1 b' ι := by
  classical
  unfold Hhat
  have hfin : (Function.mulSupport (fun b => Hb dat t0 η t1 b ι')).Finite :=
    (Finset.finite_toSet _).subset (mulSupport_Hb dat h h00 ι')
  rw [← mul_finprod_cond_ne b hfin]
  congr 1
  refine finprod_congr fun b' => finprod_congr fun hb' => ?_
  unfold Hb
  rw [(hι b' hb').1, (hι b' hb').2]

end Global

section Ident

variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P] [NormOneClass P] [CompleteSpace P]
variable {Bk : Type u} [DecidableEq Bk] {J : Type} (dat : BlockData Bk P)
variable {x : J → ℝ} {κ η : ℝ} {t0 t1 : (J →₀ ZMod 2) → ℝ}

/-- Translation vector: flip bit `j` of copy `i` of block `b`. -/
noncomputable def wv (b : Bk) (i : ℕ) (j : J) : Idx Bk J :=
  (Finsupp.single b (Finsupp.single i (Finsupp.single j 1)), 0)

/-- Translation vector: raise the counter of block `b`. -/
noncomputable def fq (b : Bk) : Idx Bk J := (0, Finsupp.single b 1)

omit [NormOneClass P] [CompleteSpace P] [DecidableEq Bk] in
lemma Hb_wv (b : Bk) (ι : Idx Bk J) (i : ℕ) (j : J) :
    Hb dat t0 η t1 b (ι + wv b i j) =
      blk t0 η t1 (Function.update (fun i => ι.1 b i) i (ι.1 b i + Finsupp.single j 1))
        (dat.M b) (fblk dat b (ι.2 b)) := by
  unfold Hb
  have h1 : (fun i' => (ι + wv b i j).1 b i') =
      Function.update (fun i => ι.1 b i) i (ι.1 b i + Finsupp.single j 1) := by
    funext i'
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self]
      change ι.1 b i' + (Finsupp.single b (Finsupp.single i' (Finsupp.single j 1))) b i' = _
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Function.update_of_ne hi]
      change ι.1 b i' + (Finsupp.single b (Finsupp.single i (Finsupp.single j 1))) b i' = _
      rw [Finsupp.single_eq_same, Finsupp.single_apply, if_neg (Ne.symm hi), add_zero]
  have h2 : (ι + wv b i j).2 b = ι.2 b := by
    change ι.2 b + (0 : Bk →₀ ℕ) b = ι.2 b
    simp
  rw [h1, h2]

omit [NormOneClass P] [CompleteSpace P] [DecidableEq Bk] in
lemma Hb_fq (b : Bk) (ι : Idx Bk J) :
    Hb dat t0 η t1 b (ι + fq b) =
      blk t0 η t1 (fun i => ι.1 b i) (dat.M b) (fblk dat b (ι.2 b + 1)) := by
  unfold Hb
  have h1 : (fun i' => (ι + fq b).1 b i') = (fun i => ι.1 b i) := by
    funext i'
    change (ι.1 b + (0 : Bk →₀ (ℕ →₀ (J →₀ ZMod 2))) b) i' = _
    simp
  have h2 : (ι + fq b).2 b = ι.2 b + 1 := by
    change ι.2 b + (Finsupp.single b 1 : Bk →₀ ℕ) b = ι.2 b + 1
    rw [Finsupp.single_eq_same]
  rw [h1, h2]

lemma wv_other (b b' : Bk) (hb : b' ≠ b) (ι : Idx Bk J) (i : ℕ) (j : J) :
    (ι + wv b i j).1 b' = ι.1 b' ∧ (ι + wv b i j).2 b' = ι.2 b' := by
  constructor
  · change ι.1 b' + (Finsupp.single b (Finsupp.single i (Finsupp.single j 1))) b' = _
    rw [Finsupp.single_apply, if_neg (Ne.symm hb), add_zero]
  · change ι.2 b' + (0 : Bk →₀ ℕ) b' = ι.2 b'
    simp

lemma fq_other (b b' : Bk) (hb : b' ≠ b) (ι : Idx Bk J) :
    (ι + fq b).1 b' = ι.1 b' ∧ (ι + fq b).2 b' = ι.2 b' := by
  constructor
  · change ι.1 b' + (0 : Bk →₀ (ℕ →₀ (J →₀ ZMod 2))) b' = _
    simp
  · change ι.2 b' + (Finsupp.single b 1 : Bk →₀ ℕ) b' = ι.2 b'
    rw [Finsupp.single_apply, if_neg (Ne.symm hb), add_zero]

omit [NormOneClass P] in
/-- **The global identity** satisfied by the cyclic vector. -/
theorem Hhat_identity (h : ChainB x κ η t0 t1) (h00 : t0 0 = 1) (b : Bk) (ι : Idx Bk J) :
    dat.a b * Hhat dat t0 η t1 ι -
        (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (dat.M b),
          (∑' j, (x j : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) -
            (κ : ℂ) • Hhat dat t0 η t1 ι) =
      (dat.ε b : ℂ) • Hhat dat t0 η t1 (ι + fq b) := by
  set R : P := ∏ᶠ (b') (_ : b' ≠ b), Hb dat t0 η t1 b' ι with hR
  have f0 : Hhat dat t0 η t1 ι = Hb dat t0 η t1 b ι * R :=
    Hhat_factor dat h h00 b ι ι (fun _ _ => ⟨rfl, rfl⟩)
  have f1 : ∀ i j, Hhat dat t0 η t1 (ι + wv b i j) = Hb dat t0 η t1 b (ι + wv b i j) * R :=
    fun i j => Hhat_factor dat h h00 b ι _ (fun b' hb' => wv_other b b' hb' ι i j)
  have f2 : Hhat dat t0 η t1 (ι + fq b) = Hb dat t0 η t1 b (ι + fq b) * R :=
    Hhat_factor dat h h00 b ι _ (fun b' hb' => fq_other b b' hb' ι)
  have g0 : Hb dat t0 η t1 b ι =
      blk t0 η t1 (fun i => ι.1 b i) (dat.M b) (fblk dat b (ι.2 b)) := rfl
  have hB : dat.a b * Hb dat t0 η t1 b ι -
        (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (dat.M b),
          (∑' j, (x j : ℂ) • Hb dat t0 η t1 b (ι + wv b i j) -
            (κ : ℂ) • Hb dat t0 η t1 b ι) =
      (dat.ε b : ℂ) • Hb dat t0 η t1 b (ι + fq b) := by
    simp only [Hb_wv, Hb_fq, g0]
    exact blk_identity h (fun i => ι.1 b i) (dat.M b) (fblk dat b) (dat.a b) (dat.ε b)
      (fblk_rec dat b) (ι.2 b)
  have hsm : ∀ i, Summable (fun j => (x j : ℂ) • Hb dat t0 η t1 b (ι + wv b i j)) := by
    intro i
    refine Summable.of_norm_bounded (g := fun j => |x j|) h.hx.abs fun j => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |x j| * ‖Hb dat t0 η t1 b (ι + wv b i j)‖ ≤ |x j| * 1 :=
          mul_le_mul_of_nonneg_left (norm_Hb_le dat h b _) (abs_nonneg _)
      _ = |x j| := mul_one _
  have e : ∀ i, ∑' j, (x j : ℂ) • (Hb dat t0 η t1 b (ι + wv b i j) * R) =
      (∑' j, (x j : ℂ) • Hb dat t0 η t1 b (ι + wv b i j)) * R := by
    intro i
    rw [← (hsm i).tsum_mul_right]
    exact tsum_congr fun j => (smul_mul_assoc _ _ _).symm
  rw [f0, f2]
  simp only [f1, e]
  calc dat.a b * (Hb dat t0 η t1 b ι * R) -
        (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (dat.M b),
          ((∑' j, (x j : ℂ) • Hb dat t0 η t1 b (ι + wv b i j)) * R -
            (κ : ℂ) • (Hb dat t0 η t1 b ι * R))
      = (dat.a b * Hb dat t0 η t1 b ι -
        (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (dat.M b),
          (∑' j, (x j : ℂ) • Hb dat t0 η t1 b (ι + wv b i j) -
            (κ : ℂ) • Hb dat t0 η t1 b ι)) * R := by
        simp only [sub_mul, smul_mul_assoc, Finset.sum_mul, mul_assoc]
    _ = ((dat.ε b : ℂ) • Hb dat t0 η t1 b (ι + fq b)) * R := by rw [hB]
    _ = (dat.ε b : ℂ) • (Hb dat t0 η t1 b (ι + fq b) * R) := smul_mul_assoc _ _ _

end Ident

section Final

lemma nsmul_mod_two {I : Type u} [AddCommMonoid I] (v : I) (hv : v + v = 0) (n : ℕ) :
    (n % 2) • v = n • v := by
  have h2 : 2 • v = 0 := by rw [two_nsmul]; exact hv
  conv_rhs => rw [← Nat.div_add_mod n 2]
  rw [add_nsmul, mul_nsmul, h2, nsmul_zero, zero_add]

lemma zmod2_nsmul {I : Type u} [AddCommMonoid I] (v : I) (hv : v + v = 0) (z z' : ZMod 2) :
    (z + z').val • v = z.val • v + z'.val • v := by
  rw [ZMod.val_add, nsmul_mod_two v hv, add_nsmul]

/-- A finite set of elements of order two lies in the image of a finite group. -/
theorem bool_local_finite {I : Type u} [AddCommMonoid I] (V : Finset I)
    (hV : ∀ v ∈ V, v + v = 0) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (φ : G → I),
      (∀ g h, φ (g * h) = φ g + φ h) ∧ (∀ g, φ g ∈ AddSubmonoid.closure (V : Set I)) ∧
        ∀ v ∈ V, ∃ g, φ g = v := by
  classical
  let φ₀ : (V → ZMod 2) → I := fun ε => ∑ v : V, (ε v).val • (v : I)
  refine ⟨Multiplicative (V → ZMod 2), inferInstance, inferInstance,
    fun g => φ₀ (Multiplicative.toAdd g), ?_, ?_, ?_⟩
  · intro g h
    change φ₀ (Multiplicative.toAdd g + Multiplicative.toAdd h) = _
    simp only [φ₀, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => zmod2_nsmul _ (hV v v.2) _ _)
  · intro g
    exact AddSubmonoid.sum_mem _ (fun v _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure v.2) _)
  · intro v hv
    refine ⟨Multiplicative.ofAdd (Pi.single ⟨v, hv⟩ 1), ?_⟩
    change φ₀ (Pi.single ⟨v, hv⟩ 1) = v
    simp only [φ₀]
    rw [Finset.sum_eq_single ⟨v, hv⟩]
    · rw [Pi.single_eq_same]
      have : (1 : ZMod 2).val = 1 := rfl
      rw [this, one_nsmul]
    · intro w _ hw
      rw [Pi.single_eq_of_ne hw]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h

variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P] [NormOneClass P] [CompleteSpace P]
variable {Bk : Type u} {J : Type}

/-- Translations by the Boolean part of the index monoid. -/
noncomputable def D0 (Bk : Type u) (J : Type) (P : Type u) [NormedCommRing P] [NormedAlgebra ℂ P] :
    Submonoid (EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P) where
  carrier := {T | ∃ v : Idx Bk J, v.2 = 0 ∧ T = tau v}
  one_mem' := ⟨0, rfl, tau_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨v + w, ?_, (tau_add v w).symm⟩
    change v.2 + w.2 = 0
    rw [hv, hw, add_zero]

lemma idx_add_self (v : Idx Bk J) (hv : v.2 = 0) : v + v = 0 := by
  refine Prod.ext ?_ ?_
  · change v.1 + v.1 = 0
    ext b i j
    simp [CharTwo.add_self_eq_zero]
  · change v.2 + v.2 = 0
    rw [hv, add_zero]

omit [CompleteSpace P] in
lemma D0_local_finite (F : Finset (EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P))
    (hF : (↑F : Set (EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)) ⊆ D0 Bk J P) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G)
      (ρ : G → (EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)),
      (∀ g h, ρ (g * h) = ρ g * ρ h) ∧ (∀ g, ‖ρ g‖ ≤ 1) ∧ (∀ g, ρ g ∈ D0 Bk J P) ∧
        ∀ b ∈ F, ∃ g, ρ g = b := by
  classical
  have hch : ∀ T, T ∈ F → ∃ v : Idx Bk J, v.2 = 0 ∧ T = tau v := fun T hT => hF hT
  choose! vsel hv2 hvT using hch
  have hV : ∀ v ∈ F.image vsel, v + v = 0 := by
    intro v hv
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv
    exact idx_add_self _ (hv2 T hT)
  obtain ⟨G, iG, iF, φ, hφ, hcl, hcov⟩ := bool_local_finite (F.image vsel) hV
  let Gsub : AddSubmonoid (Idx Bk J) :=
    { carrier := {v | v.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {v w} hv hw => by
        change v.2 + w.2 = 0
        rw [hv, hw, add_zero] }
  have hle : AddSubmonoid.closure ((F.image vsel : Finset (Idx Bk J)) : Set (Idx Bk J)) ≤ Gsub :=
    AddSubmonoid.closure_le.mpr (fun v hv => by
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hv2 T hT)
  have hsnd : ∀ g, (φ g).2 = 0 := fun g => hle (hcl g)
  refine ⟨G, iG, iF, fun g => tau (φ g), fun g h => ?_,
    fun g => norm_tau_le _, fun g => ⟨φ g, hsnd g, rfl⟩, fun T hT => ?_⟩
  · change tau (φ (g * h)) = tau (φ g) * tau (φ h)
    rw [hφ, tau_add]
  · obtain ⟨g, hg⟩ := hcov (vsel T) (Finset.mem_image_of_mem _ hT)
    refine ⟨g, ?_⟩
    change tau (φ g) = T
    rw [hg]
    exact (hvT T hT).symm

lemma exists_tail {x : J → ℝ} (hx : Summable x) (θ : ℝ) (hθ : 0 < θ) :
    ∃ s : Finset J, ∑' j, |Set.indicator ((↑s : Set J)ᶜ) x j| ≤ θ := by
  classical
  have hab := hx.abs
  obtain ⟨s, hs⟩ := (hab.hasSum.eventually
    (lt_mem_nhds (show ∑' j, |x j| - θ < ∑' j, |x j| by linarith))).exists
  refine ⟨s, ?_⟩
  have h1 := hab.sum_add_tsum_compl (s := s)
  rw [tsum_subtype ((↑s : Set J)ᶜ) (fun j => |x j|)] at h1
  have e : ∀ j, |Set.indicator ((↑s : Set J)ᶜ) x j| =
      Set.indicator ((↑s : Set J)ᶜ) (fun j => |x j|) j := by
    intro j
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  rw [tsum_congr e]
  linarith

omit [NormOneClass P] in
lemma tsum_split {x : J → ℝ} (hx : Summable x) (s : Finset J) (hf : J → P)
    (hb : ∀ j, ‖hf j‖ ≤ 1) :
    ∑ j ∈ s, (x j : ℂ) • hf j +
        ∑' j, ((Set.indicator ((↑s : Set J)ᶜ) x j : ℝ) : ℂ) • hf j =
      ∑' j, (x j : ℂ) • hf j := by
  classical
  have hsum : Summable (fun j => (x j : ℂ) • hf j) := by
    refine Summable.of_norm_bounded (g := fun j => |x j|) hx.abs fun j => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |x j| * ‖hf j‖ ≤ |x j| * 1 := mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
      _ = |x j| := mul_one _
  have h1 := hsum.sum_add_tsum_compl (s := s)
  rw [tsum_subtype ((↑s : Set J)ᶜ) (fun j => (x j : ℂ) • hf j)] at h1
  rw [← h1]
  congr 1
  refine tsum_congr fun j => ?_
  simp only [Set.indicator_apply]
  split_ifs <;> simp

end Final

section Assemble

variable {P : Type u} [NormedCommRing P] [NormedAlgebra ℂ P] [NormOneClass P] [CompleteSpace P]

set_option maxHeartbeats 4000000 in
/-- **The model, from the scalar chain.** -/
theorem exists_model_gen {J : Type} {x : J → ℝ} {κ η : ℝ} {t0 t1 : (J →₀ ZMod 2) → ℝ}
    (h : ChainB x κ η t0 t1) (h00 : t0 0 = 1)
    (S : Set P) (hS1 : ∀ a ∈ S, ‖a‖ ≤ 1)
    (hSqn : ∀ a ∈ S, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ‖a ^ n‖ ≤ ε ^ n) :
    ∃ (Q : Type u) (_ : NormedRing Q) (_ : NormedAlgebra ℂ Q) (_ : CompleteSpace Q)
      (e : P →L[ℂ] Q) (D : Submonoid Q),
      (∀ c c', e (c * c') = e c * e c') ∧ (∀ c, ‖c‖ ≤ ‖e c‖) ∧
      (∀ F : Finset Q, (↑F : Set Q) ⊆ D →
        ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (ρ : G → Q),
          (∀ g h, ρ (g * h) = ρ g * ρ h) ∧ (∀ g, ‖ρ g‖ ≤ 1) ∧ (∀ g, ρ g ∈ D) ∧
            ∀ b ∈ F, ∃ g, ρ g = b) ∧
      (∀ a ∈ S, ∀ δ : ℝ, 0 < δ →
        ∃ y ∈ Submodule.span ℂ (D : Set Q), ‖e a - y‖ < δ) := by
  classical
  let Bk : Type u := S × ℕ
  have hex : ∀ b : Bk, ∃ (M : ℕ) (γ : ℕ → ℕ → ℝ), γ 0 0 = 1 ∧
      (∀ k q, (1 / ((b.2 : ℝ) + 1)) * γ k (q + 1) = γ k q - ((M : ℝ) - k) * γ (k + 1) q) ∧
      (∀ k q, |γ k q| * ‖(b.1 : P) ^ (k + q)‖ ≤ 1) := fun b =>
    exists_gamma (b.1 : P) (hS1 _ b.1.2) (hSqn _ b.1.2) _ (by positivity)
  choose Mf γf h0 hrec hn using hex
  let dat : BlockData Bk P :=
    { a := fun b => (b.1 : P)
      M := Mf
      γ := γf
      ε := fun b => 1 / ((b.2 : ℝ) + 1)
      hγ0 := h0
      hγrec := hrec
      hγn := hn }
  let ξ : EE (Idx Bk J) P := ⟨Hhat dat t0 η t1, memℓp_infty ⟨1, by
    rintro _ ⟨ι, rfl⟩
    exact norm_Hhat_le dat h h00 ι⟩⟩
  have hξa : ∀ ι, ξ ι = Hhat dat t0 η t1 ι := fun ι => rfl
  have hξ : ‖ξ‖ ≤ 1 :=
    lp.norm_le_of_forall_le zero_le_one (fun ι => norm_Hhat_le dat h h00 ι)
  have hηpos : 0 < η := h.hη
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hηpos)
  -- the centralizer contains all the building blocks
  set C : Subalgebra ℂ (EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P) :=
    Subalgebra.centralizer ℂ (Set.range (Lop (I := Idx Bk J) (P := P)) ∪
      (D0 Bk J P : Set (EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P))) with hC
  have cL : ∀ c : P, (Lfun c : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P) ∈ C := by
    intro c
    rw [hC, Subalgebra.mem_centralizer_iff]
    rintro g (⟨c', rfl⟩ | ⟨v, -, rfl⟩)
    · exact Lfun_comm c' c
    · exact (Lfun_tau c v).symm
  have cT : ∀ w : Idx Bk J, (tau w : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P) ∈ C := by
    intro w
    rw [hC, Subalgebra.mem_centralizer_iff]
    rintro g (⟨c', rfl⟩ | ⟨v, -, rfl⟩)
    · exact Lfun_tau c' w
    · exact tau_comm v w
  have cC : ∀ (x' : J → ℝ) (w : J → Idx Bk J) (hx' : Summable x'),
      (conv x' w hx' : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P) ∈ C := by
    intro x' w hx'
    rw [hC, Subalgebra.mem_centralizer_iff]
    rintro g (⟨c', rfl⟩ | ⟨v, -, rfl⟩)
    · exact conv_Lfun x' w hx' c'
    · exact conv_tau x' w hx' v
  refine model_of_host (Lop (I := Idx Bk J) (P := P)) (fun c c' => Lfun_mul c c')
    (D0 Bk J P) D0_local_finite ξ hξ ev0 norm_ev0_le ?_ S ?_
  · intro c
    change c * ξ 0 = c
    rw [hξa, Hhat_zero dat h h00, mul_one]
  · intro a ha δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 2 by linarith)
    let b : Bk := (⟨a, ha⟩, m)
    have hMpos : (0 : ℝ) < (Mf b : ℝ) + 1 := by positivity
    set θ : ℝ := δ * η / (2 * ((Mf b : ℝ) + 1)) with hθ
    have hθ0 : 0 < θ := by positivity
    obtain ⟨s, hs⟩ := exists_tail h.hx θ hθ0
    set x' : J → ℝ := Set.indicator ((↑s : Set J)ᶜ) x with hx'def
    have hx' : Summable x' := h.hx.indicator _
    set εb : ℝ := 1 / ((m : ℝ) + 1) with hεb
    have hεb0 : 0 < εb := by positivity
    obtain ⟨y, hydef⟩ : ∃ y : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P, y =
      (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (Mf b),
        (∑ j ∈ s, (x j : ℂ) • tau (wv b i j) - (κ : ℂ) • tau (0 : Idx Bk J)) := ⟨_, rfl⟩
    obtain ⟨Z, hZdef⟩ : ∃ Z : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P, Z =
      (εb : ℂ) • tau (fq b) +
        (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (Mf b), conv x' (wv b i) hx' := ⟨_, rfl⟩
    refine ⟨y, ?_, Z, ?_, ⟨?_, ?_⟩⟩
    · -- y is in the span
      rw [hydef]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sub_mem _
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨wv b i j, rfl, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl, rfl⟩)))
    · -- Z is small
      have n1 : ‖(εb : ℂ) • (tau (fq b) : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖ ≤ δ / 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεb0]
        calc εb * ‖(tau (fq b) : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖ ≤ εb * 1 :=
              mul_le_mul_of_nonneg_left (norm_tau_le _) hεb0.le
          _ ≤ δ / 2 := by rw [mul_one]; exact hm.le
      have n2 : ‖∑ i ∈ Finset.range (Mf b),
          (conv x' (wv b i) hx' : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖ ≤ (Mf b : ℝ) * θ := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range (Mf b),
              ‖(conv x' (wv b i) hx' : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖
            ≤ ∑ _i ∈ Finset.range (Mf b), θ :=
              Finset.sum_le_sum fun i _ => (norm_conv_le x' (wv b i) hx').trans hs
          _ = (Mf b : ℝ) * θ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have n3 : ‖(η : ℂ)⁻¹ • ∑ i ∈ Finset.range (Mf b),
          (conv x' (wv b i) hx' : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖ ≤ δ / 2 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hηpos]
        have h1 : η⁻¹ * ((Mf b : ℝ) * θ) = δ / 2 * ((Mf b : ℝ) / ((Mf b : ℝ) + 1)) := by
          rw [hθ]
          field_simp
        have h2 : (Mf b : ℝ) / ((Mf b : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hMpos]
          linarith
        calc η⁻¹ * ‖∑ i ∈ Finset.range (Mf b),
              (conv x' (wv b i) hx' : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖
            ≤ η⁻¹ * ((Mf b : ℝ) * θ) :=
              mul_le_mul_of_nonneg_left n2 (inv_nonneg.mpr hηpos.le)
          _ = δ / 2 * ((Mf b : ℝ) / ((Mf b : ℝ) + 1)) := h1
          _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = δ / 2 := mul_one _
      rw [hZdef]
      calc ‖(εb : ℂ) • (tau (fq b) : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P) +
            (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (Mf b),
              (conv x' (wv b i) hx' : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖ ≤ ‖(εb : ℂ) • (tau (fq b) : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖ +
            ‖(η : ℂ)⁻¹ • ∑ i ∈ Finset.range (Mf b),
              (conv x' (wv b i) hx' : EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P)‖ := norm_add_le _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add n1 n3
        _ = δ := by ring
    · -- commutation
      have hy : y ∈ C := by
        rw [hydef]
        exact C.smul_mem (C.sum_mem fun i _ => C.sub_mem
          (C.sum_mem fun j _ => C.smul_mem (cT _) _) (C.smul_mem (cT _) _)) _
      have hZ : Z ∈ C := by
        rw [hZdef]
        exact C.add_mem (C.smul_mem (cT _) _)
          (C.smul_mem (C.sum_mem fun i _ => cC x' (wv b i) hx') _)
      have hLa : (Lop (I := Idx Bk J) (P := P) a) ∈ C := cL a
      exact C.sub_mem (C.sub_mem hLa hy) hZ
    · -- the relation kills ξ
      apply lp.ext
      funext ι
      let evL : (EE (Idx Bk J) P →L[ℂ] EE (Idx Bk J) P) →ₗ[ℂ] P :=
        { toFun := fun T => (T ξ) ι
          map_add' := fun T T' => by
            rw [add_apply, lp.coeFn_add]
            rfl
          map_smul' := fun t T => by
            rw [smul_apply, lp.coeFn_smul]
            rfl }
      change evL (Lop (I := Idx Bk J) (P := P) a - y - Z) = 0
      have hid := Hhat_identity dat h h00 b ι
      have hsplit : ∀ i, ∑ j ∈ s, (x j : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) +
          ∑' j, ((x' j : ℝ) : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) =
          ∑' j, (x j : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) := fun i =>
        tsum_split h.hx s _ (fun j => norm_Hhat_le dat h h00 _)
      have e1 : evL (Lop (I := Idx Bk J) (P := P) a) = a * Hhat dat t0 η t1 ι := rfl
      have e2 : ∀ w : Idx Bk J, evL (tau w) = Hhat dat t0 η t1 (ι + w) := fun w => rfl
      have e3 : ∀ i, evL (conv x' (wv b i) hx') =
          ∑' j, ((x' j : ℝ) : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) := fun i => rfl
      have e4 : evL y = (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (Mf b),
          (∑ j ∈ s, (x j : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) -
            (κ : ℂ) • Hhat dat t0 η t1 ι) := by
        rw [hydef]
        simp only [map_smul, map_sum, map_sub, e2]
        rw [show ι + (0 : Idx Bk J) = ι from add_zero ι]
      have e5 : evL Z = (εb : ℂ) • Hhat dat t0 η t1 (ι + fq b) +
          (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (Mf b),
            ∑' j, ((x' j : ℝ) : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) := by
        rw [hZdef]
        simp only [map_smul, map_sum, map_add, e2, e3]
      rw [map_sub, map_sub, e1, e4, e5]
      have e6 : ∑ i ∈ Finset.range (Mf b),
          (∑' j, (x j : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) - (κ : ℂ) • Hhat dat t0 η t1 ι) =
          ∑ i ∈ Finset.range (Mf b),
            (∑ j ∈ s, (x j : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) -
              (κ : ℂ) • Hhat dat t0 η t1 ι) +
          ∑ i ∈ Finset.range (Mf b),
            ∑' j, ((x' j : ℝ) : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hsplit i]
        abel
      have hid' : dat.a b * Hhat dat t0 η t1 ι -
          (η : ℂ)⁻¹ • ∑ i ∈ Finset.range (Mf b),
            (∑' j, (x j : ℂ) • Hhat dat t0 η t1 (ι + wv b i j) -
              (κ : ℂ) • Hhat dat t0 η t1 ι) =
          (εb : ℂ) • Hhat dat t0 η t1 (ι + fq b) := hid
      rw [e6, smul_add] at hid'
      have hab : dat.a b = a := rfl
      rw [hab] at hid'
      rw [← hid']
      abel

end Assemble

section Glue

/-- The scalar chain on the Boolean group (the remaining analytic input). -/
def ChainExists : Prop :=
  ∃ (J : Type) (x : J → ℝ) (κ η : ℝ) (t0 t1 : (J →₀ ZMod 2) → ℝ),
    ChainB x κ η t0 t1 ∧ t0 0 = 1

variable (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [CompleteSpace A]

omit [CompleteSpace A] in
lemma unit_norm_one : ‖(1 : WithLp 1 (Unitization ℂ A))‖ = 1 := by
  rw [WithLp.unitization_norm_def]
  have h1 : (WithLp.ofLp (1 : WithLp 1 (Unitization ℂ A))) = (1 : Unitization ℂ A) := rfl
  rw [h1, Unitization.fst_one, Unitization.snd_one]
  simp

set_option maxHeartbeats 1000000 in
/-- The operator model exists as soon as the scalar chain does. -/
theorem exists_model_of_chain (hch : ChainExists)
    (hcomm : ∀ a b : A, a * b = b * a)
    (hrad : ∀ φ : A →L[ℂ] ℂ, (∀ a b, φ (a * b) = φ a * φ b) → φ = 0) :
    ∃ (Q : Type u) (_ : NormedRing Q) (_ : NormedAlgebra ℂ Q) (_ : CompleteSpace Q)
      (e : A →L[ℂ] Q) (D : Submonoid Q),
      (∀ a b, e (a * b) = e a * e b) ∧ (∀ a, 1 * ‖a‖ ≤ ‖e a‖) ∧
      (∀ F : Finset Q, (↑F : Set Q) ⊆ D →
        ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (ρ : G → Q),
          (∀ g h, ρ (g * h) = ρ g * ρ h) ∧ (∀ g, ‖ρ g‖ ≤ 1) ∧ (∀ g, ρ g ∈ D) ∧
            ∀ b ∈ F, ∃ g, ρ g = b) ∧
      (∀ (a : A) (δ : ℝ), 0 < δ →
        ∃ y ∈ Submodule.span ℂ (D : Set Q), ‖e a - y‖ < δ) := by
  obtain ⟨J, x, κ, η, t0, t1, h, h00⟩ := hch
  let : NormedCommRing (WithLp 1 (Unitization ℂ A)) :=
    { (inferInstance : NormedRing (WithLp 1 (Unitization ℂ A))) with
      mul_comm := unit_mul_comm hcomm }
  have : NormOneClass (WithLp 1 (Unitization ℂ A)) := ⟨unit_norm_one A⟩
  set S : Set (WithLp 1 (Unitization ℂ A)) := {c | ∃ a : A, ‖a‖ ≤ 1 ∧ c = inrL a} with hS
  have hS1 : ∀ c ∈ S, ‖c‖ ≤ 1 := by
    rintro c ⟨a, ha, rfl⟩
    rw [norm_inrL]
    exact ha
  have hSqn : ∀ c ∈ S, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ‖c ^ n‖ ≤ ε ^ n := by
    rintro c ⟨a, -, rfl⟩ ε hε
    exact quasinilpotent hcomm hrad a ε hε
  obtain ⟨Q, iQ1, iQ2, iQ3, e, D, hmul, hbd, hG, happ⟩ := exists_model_gen h h00 S hS1 hSqn
  refine ⟨Q, iQ1, iQ2, iQ3, e.comp inrL, D, ?_, ?_, hG, ?_⟩
  · intro a b
    change e (inrL (a * b)) = e (inrL a) * e (inrL b)
    rw [inrL_mul, hmul]
  · intro a
    rw [one_mul]
    change ‖a‖ ≤ ‖e (inrL a)‖
    calc ‖a‖ = ‖inrL a‖ := (norm_inrL a).symm
      _ ≤ ‖e (inrL a)‖ := hbd _
  · intro a δ hδ
    set r : ℝ := ‖a‖ + 1 with hr
    have hr0 : 0 < r := by positivity
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
    set a' : A := ((r : ℂ)⁻¹) • a with ha'
    have hnorm : ‖a'‖ ≤ 1 := by
      rw [ha', norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        inv_mul_le_iff₀ hr0, mul_one]
      linarith
    have haa : a = (r : ℂ) • a' := by
      rw [ha', smul_smul, mul_inv_cancel₀ hrc, one_smul]
    obtain ⟨y, hy, hlt⟩ := happ (inrL a') ⟨a', hnorm, rfl⟩ (δ / r) (div_pos hδ hr0)
    refine ⟨(r : ℂ) • y, Submodule.smul_mem _ _ hy, ?_⟩
    change ‖e (inrL a) - (r : ℂ) • y‖ < δ
    have h1 : e (inrL a) = (r : ℂ) • e (inrL a') := by
      conv_lhs => rw [haa]
      rw [map_smul, map_smul]
    rw [h1, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    calc r * ‖e (inrL a') - y‖ < r * (δ / r) := mul_lt_mul_of_pos_left hlt hr0
      _ = δ := by field_simp

end Glue

section SoftChain

open Filter Topology

/-- Approximate chains with uniform bounds (the output of the analysis). -/
def ApproxChain : Prop :=
  ∃ (J : Type) (x : J → ℝ) (C K : ℝ) (F0 : Finset J) (err : ℕ → ℝ) (κ : ℕ → ℝ)
    (t0 t1 : ℕ → (J →₀ ZMod 2) → ℝ),
    Summable x ∧ 0 < K ∧ Tendsto err atTop (𝓝 0) ∧
    (∀ n, |κ n| ≤ C) ∧
    (∀ n, t0 n 0 = 1) ∧
    (∀ n S, |t0 n S| ≤ 1 + err n) ∧
    (∀ n S, |t1 n S| ≤ C) ∧
    (∀ n S, |∑' j, x j * t0 n (S + Finsupp.single j 1) - κ n * t0 n S| ≤ err n) ∧
    (∀ n S, |∑' j, x j * t1 n (S + Finsupp.single j 1) - (κ n * t1 n S + t0 n S)| ≤ err n) ∧
    (∀ n S (lam : ℝ), |t0 n S + lam * t1 n S| ≤ 1 + err n + K * lam ^ 2) ∧
    (∀ n S, 1 / 2 < |t0 n S| → S.support ⊆ F0)

lemma ultra_lim (U : Ultrafilter ℕ) (u : ℕ → ℝ) (B : ℝ) (hB : ∀ᶠ n in (U : Filter ℕ), |u n| ≤ B) :
    ∃ a, Tendsto u (U : Filter ℕ) (𝓝 a) := by
  have h1 : ((U.map u : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-B) B) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hB] with n hn
    exact abs_le.mp hn
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map u) h1
  exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩

lemma landau_step {a b K : ℝ} (hK : 0 < K) (h : ∀ lam : ℝ, |a + lam * b| ≤ 1 + K * lam ^ 2) :
    b ^ 2 ≤ 4 * K * (1 - |a|) := by
  rcases le_or_gt 0 a with ha | ha
  · have h1 := h (b / (2 * K))
    have h2 : a + b / (2 * K) * b ≤ |a + b / (2 * K) * b| := le_abs_self _
    have e1 : b / (2 * K) * b = b ^ 2 / (2 * K) := by ring
    have e2 : K * (b / (2 * K)) ^ 2 = b ^ 2 / (4 * K) := by
      field_simp
      ring
    rw [e2] at h1
    rw [e1] at h1 h2
    rw [abs_of_nonneg ha]
    have e3 : b ^ 2 / (2 * K) = 2 * (b ^ 2 / (4 * K)) := by
      field_simp
      ring
    have h4 : b ^ 2 / (4 * K) ≤ 1 - a := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    linarith
  · have h1 := h (-(b / (2 * K)))
    have h2 : -(a + -(b / (2 * K)) * b) ≤ |a + -(b / (2 * K)) * b| := neg_le_abs _
    have e1 : -(b / (2 * K)) * b = -(b ^ 2 / (2 * K)) := by ring
    have e2 : K * (-(b / (2 * K))) ^ 2 = b ^ 2 / (4 * K) := by
      field_simp
      ring
    rw [e2] at h1
    rw [e1] at h1 h2
    rw [abs_of_neg ha]
    have e3 : b ^ 2 / (2 * K) = 2 * (b ^ 2 / (4 * K)) := by
      field_simp
      ring
    have h4 : b ^ 2 / (4 * K) ≤ 1 - -a := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    linarith

set_option maxHeartbeats 1000000 in
/-- **From approximate chains to an exact chain** (compactness along an ultrafilter). -/
theorem chain_of_approx (h : ApproxChain) : ChainExists := by
  classical
  obtain ⟨J, x, C, K, F0, err, κ, t0, t1, hx, hK, herr, hκ, h00, hb0, hb1, hr0, hr1, hL, hsup⟩ := h
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have herrU : Tendsto err (U : Filter ℕ) (𝓝 0) := herr.mono_left hU
  have herr0 : ∀ n, 0 ≤ err n := by
    intro n
    have := hb0 n 0
    rw [h00 n, abs_one] at this
    linarith
  have herr1 : ∀ᶠ n in (U : Filter ℕ), err n ≤ 1 :=
    herrU.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hκ 0)
  -- limits
  obtain ⟨κ', hκ'⟩ := ultra_lim U κ C (Eventually.of_forall hκ)
  have h0lim : ∀ S, ∃ a, Tendsto (fun n => t0 n S) (U : Filter ℕ) (𝓝 a) := fun S =>
    ultra_lim U _ 2 (by
      filter_upwards [herr1] with n hn
      have := hb0 n S
      linarith)
  choose T0 hT0 using h0lim
  have h1lim : ∀ S, ∃ a, Tendsto (fun n => t1 n S) (U : Filter ℕ) (𝓝 a) := fun S =>
    ultra_lim U _ C (Eventually.of_forall fun n => hb1 n S)
  choose T1 hT1 using h1lim
  -- basic properties of the limit
  have hT00 : T0 0 = 1 :=
    tendsto_nhds_unique (hT0 0) (tendsto_const_nhds.congr (fun n => (h00 n).symm))
  have hT0b : ∀ S, |T0 S| ≤ 1 := by
    intro S
    have h1 : Tendsto (fun n => |t0 n S|) (U : Filter ℕ) (𝓝 |T0 S|) := (hT0 S).abs
    have h2 : Tendsto (fun n => 1 + err n) (U : Filter ℕ) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add herrU
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 (fun n => hb0 n S)
  have hT1b : ∀ S, |T1 S| ≤ C := by
    intro S
    have h1 : Tendsto (fun n => |t1 n S|) (U : Filter ℕ) (𝓝 |T1 S|) := (hT1 S).abs
    exact le_of_tendsto' h1 (fun n => hb1 n S)
  have hTL : ∀ S (lam : ℝ), |T0 S + lam * T1 S| ≤ 1 + K * lam ^ 2 := by
    intro S lam
    have h1 : Tendsto (fun n => |t0 n S + lam * t1 n S|) (U : Filter ℕ)
        (𝓝 |T0 S + lam * T1 S|) := ((hT0 S).add ((hT1 S).const_mul lam)).abs
    have h2 : Tendsto (fun n => 1 + err n + K * lam ^ 2) (U : Filter ℕ)
        (𝓝 (1 + 0 + K * lam ^ 2)) := (tendsto_const_nhds.add herrU).add tendsto_const_nhds
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 (fun n => hL n S lam)
  have hland : ∀ S, T1 S ^ 2 ≤ 4 * K * (1 - |T0 S|) := fun S => landau_step hK (hTL S)
  have hTsup : ∀ S, 1 / 2 < |T0 S| → S.support ⊆ F0 := by
    intro S hS
    have h1 : Tendsto (fun n => |t0 n S|) (U : Filter ℕ) (𝓝 |T0 S|) := (hT0 S).abs
    have h2 : ∀ᶠ n in (U : Filter ℕ), 1 / 2 < |t0 n S| := h1.eventually (lt_mem_nhds hS)
    obtain ⟨n, hn⟩ := h2.exists
    exact hsup n S hn
  -- the relations pass to the limit
  have hrel0 : ∀ S, ∑' j, x j * T0 (S + Finsupp.single j 1) = κ' * T0 S := by
    intro S
    have hs : Tendsto (fun n => ∑' j, x j * t0 n (S + Finsupp.single j 1)) (U : Filter ℕ)
        (𝓝 (∑' j, x j * T0 (S + Finsupp.single j 1))) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun j => |x j| * 2)
        (hx.abs.mul_right 2) (fun j => (hT0 _).const_mul (x j)) ?_
      filter_upwards [herr1] with n hn j
      rw [Real.norm_eq_abs, abs_mul]
      have := hb0 n (S + Finsupp.single j 1)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hd : Tendsto (fun n => ∑' j, x j * t0 n (S + Finsupp.single j 1) - κ n * t0 n S)
        (U : Filter ℕ) (𝓝 (∑' j, x j * T0 (S + Finsupp.single j 1) - κ' * T0 S)) :=
      hs.sub (hκ'.mul (hT0 S))
    have hle : |∑' j, x j * T0 (S + Finsupp.single j 1) - κ' * T0 S| ≤ 0 :=
      le_of_tendsto_of_tendsto' hd.abs herrU (fun n => hr0 n S)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  have hrel1 : ∀ S, ∑' j, x j * T1 (S + Finsupp.single j 1) = κ' * T1 S + T0 S := by
    intro S
    have hs : Tendsto (fun n => ∑' j, x j * t1 n (S + Finsupp.single j 1)) (U : Filter ℕ)
        (𝓝 (∑' j, x j * T1 (S + Finsupp.single j 1))) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun j => |x j| * C)
        (hx.abs.mul_right C) (fun j => (hT1 _).const_mul (x j)) ?_
      refine Eventually.of_forall fun n j => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb1 n _) (abs_nonneg _)
    have hd : Tendsto (fun n => ∑' j, x j * t1 n (S + Finsupp.single j 1) -
          (κ n * t1 n S + t0 n S))
        (U : Filter ℕ) (𝓝 (∑' j, x j * T1 (S + Finsupp.single j 1) - (κ' * T1 S + T0 S))) :=
      hs.sub ((hκ'.mul (hT1 S)).add (hT0 S))
    have hle : |∑' j, x j * T1 (S + Finsupp.single j 1) - (κ' * T1 S + T0 S)| ≤ 0 :=
      le_of_tendsto_of_tendsto' hd.abs herrU (fun n => hr1 n S)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  -- the finite exceptional set
  have hfin : Set.Finite {S : J →₀ ZMod 2 | (↑S.support : Set J) ⊆ (↑F0 : Set J)} := by
    have : Fintype (↑(↑F0 : Set J)) := (Finset.finite_toSet F0).fintype
    have hF : Finite { f : J →₀ ZMod 2 // (↑f.support : Set J) ⊆ (↑F0 : Set J) } :=
      Finite.of_equiv _ (Finsupp.restrictSupportEquiv (↑F0 : Set J) (ZMod 2)).symm
    exact Set.finite_coe_iff.mp hF
  set C1 : ℝ := C + 1 with hC1
  have hC1pos : 0 < C1 := by linarith
  -- a positive lower bound for the positive slacks on the exceptional set
  have hslack : ∃ m : ℝ, 0 < m ∧ ∀ S : J →₀ ZMod 2, (↑S.support : Set J) ⊆ (↑F0 : Set J) →
      0 < 1 - |T0 S| → m ≤ 1 - |T0 S| := by
    set s : Finset (J →₀ ZMod 2) := hfin.toFinset.filter (fun S => 0 < 1 - |T0 S|) with hs
    rcases s.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun S hS hpos => ?_⟩
      have : S ∈ s := by
        rw [hs, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hS, hpos⟩
      rw [he] at this
      exact absurd this (Finset.notMem_empty S)
    · obtain ⟨S0, hS0, hmin⟩ := s.exists_min_image (fun S => 1 - |T0 S|) hne
      have hS0' := hS0
      rw [hs, Finset.mem_filter] at hS0'
      refine ⟨1 - |T0 S0|, hS0'.2, fun S hS hpos => hmin S ?_⟩
      rw [hs, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hS, hpos⟩
  obtain ⟨m, hm, hmle⟩ := hslack
  set η : ℝ := min (1 / (2 * C1)) (m / C1) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hbound : ∀ S, |T0 S| + η * |T1 S| ≤ 1 := by
    intro S
    have hT1C : |T1 S| ≤ C1 := (hT1b S).trans (by linarith)
    rcases le_or_gt |T0 S| (1 / 2) with hsmall | hbig
    · have h1 : η * |T1 S| ≤ 1 / (2 * C1) * C1 :=
        mul_le_mul (min_le_left _ _) hT1C (abs_nonneg _) (by positivity)
      have h2 : 1 / (2 * C1) * C1 = 1 / 2 := by
        field_simp
      linarith
    · have hS : (↑S.support : Set J) ⊆ (↑F0 : Set J) := by
        exact_mod_cast hTsup S hbig
      rcases (sub_nonneg.mpr (hT0b S)).eq_or_lt with hz | hpos
      · have h3 := hland S
        rw [← hz, mul_zero] at h3
        have h4 : T1 S = 0 := by
          have : T1 S ^ 2 = 0 := le_antisymm h3 (sq_nonneg _)
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        rw [h4, abs_zero, mul_zero, add_zero]
        exact hT0b S
      · have h1 : η * |T1 S| ≤ m / C1 * C1 :=
          mul_le_mul (min_le_right _ _) hT1C (abs_nonneg _) (by positivity)
        have h2 : m / C1 * C1 = m := by
          field_simp
        have h3 := hmle S hS hpos
        linarith
  exact ⟨J, x, κ', η, T0, T1,
    { hx := hx, hη := hηpos, hb := hbound, h0 := hrel0, h1 := hrel1 }, hT00⟩

end SoftChain

section RawChain

open Filter Topology

/-- Unnormalised approximate chains (the output of the integral estimates). -/
def RawChain : Prop :=
  ∃ (J : Type) (x : J → ℝ) (Jn : ℕ → Finset J) (C0 c0 : ℝ) (F0 : Finset J) (err : ℕ → ℝ)
    (τ0 τ1 : ℕ → (J →₀ ZMod 2) → ℝ → ℝ),
    Summable x ∧ 0 < c0 ∧ Tendsto err atTop (𝓝 0) ∧ (∀ n, err n ≤ 1) ∧
    (∀ n, ∀ j, j ∉ Jn n → |x j| ≤ err n) ∧
    (∀ n S, ¬ (S.support ⊆ Jn n) → ∀ k, τ0 n S k = 0 ∧ τ1 n S k = 0) ∧
    (∀ n S k, |τ0 n S k| ≤ C0) ∧ (∀ n S k, |τ1 n S k| ≤ C0) ∧
    (∀ n, c0 ≤ |τ0 n 0 0|) ∧
    (∀ n S k, S.support ⊆ Jn n →
      |∑ j ∈ Jn n, x j * τ0 n (S + Finsupp.single j 1) k - k * τ0 n S k| ≤ err n) ∧
    (∀ n S k, S.support ⊆ Jn n →
      |∑ j ∈ Jn n, x j * τ1 n (S + Finsupp.single j 1) k - (k * τ1 n S k - τ0 n S k)| ≤ err n) ∧
    (∀ n S k (h : ℝ), |τ0 n S (k + h) - τ0 n S k + h * τ1 n S k| ≤ C0 * h ^ 2) ∧
    (∀ n S k, c0 / 4 < |τ0 n S k| → S.support ⊆ F0)

lemma raw_tsum {J : Type} (x : J → ℝ) (Jn : Finset J) (g : (J →₀ ZMod 2) → ℝ)
    (hg : ∀ S : J →₀ ZMod 2, ¬ (S.support ⊆ Jn) → g S = 0) (T : J →₀ ZMod 2) :
    (T.support ⊆ Jn → ∑' j, x j * g (T + Finsupp.single j 1) =
        ∑ j ∈ Jn, x j * g (T + Finsupp.single j 1)) ∧
    (¬ (T.support ⊆ Jn) → ∃ j0, j0 ∉ Jn ∧
      ∑' j, x j * g (T + Finsupp.single j 1) = x j0 * g (T + Finsupp.single j0 1)) := by
  classical
  constructor
  · intro hT
    refine tsum_eq_sum (fun j hj => ?_)
    have hTj : T j = 0 := by
      by_contra h
      exact hj (hT (Finsupp.mem_support_iff.mpr h))
    have hns : ¬ ((T + Finsupp.single j 1).support ⊆ Jn) := by
      intro hsub
      refine hj (hsub (Finsupp.mem_support_iff.mpr ?_))
      rw [Finsupp.add_apply, hTj, Finsupp.single_eq_same, zero_add]
      exact one_ne_zero
    rw [hg _ hns, mul_zero]
  · intro hT
    obtain ⟨j0, hj0, hj0n⟩ := Finset.not_subset.mp hT
    refine ⟨j0, hj0n, tsum_eq_single j0 (fun j hj => ?_)⟩
    have hns : ¬ ((T + Finsupp.single j 1).support ⊆ Jn) := by
      intro hsub
      refine hj0n (hsub (Finsupp.mem_support_iff.mpr ?_))
      have hz : (Finsupp.single j (1 : ZMod 2)) j0 = 0 := by
        rw [Finsupp.single_apply]
        exact if_neg hj
      rw [Finsupp.add_apply, hz, add_zero]
      exact Finsupp.mem_support_iff.mp hj0
    rw [hg _ hns, mul_zero]

lemma fz2_add_cancel {J : Type} (A S : J →₀ ZMod 2) : S = A + (A + S) := by
  ext j
  rw [Finsupp.add_apply, Finsupp.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

set_option maxHeartbeats 2000000 in
/-- **Normalisation**: raw chains give approximate chains. -/
theorem approx_of_raw (h : RawChain) : ApproxChain := by
  classical
  obtain ⟨J, x, Jn, C0, c0, F0, err, τ0, τ1, hx, hc0, herr, herr1, htail, hsupp, hb0, hb1, hnv,
    hr0, hr1, hTay, hdec⟩ := h
  have hC0 : 0 ≤ C0 := (abs_nonneg _).trans (hb0 0 0 0)
  have herr0 : ∀ n, 0 ≤ err n := fun n =>
    (abs_nonneg _).trans (hr0 n 0 0 (by simp))
  have hθpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hθ2 : ∀ n : ℕ, 1 + 1 / ((n : ℝ) + 1) ≤ 2 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith
  -- near-maximisers
  have hpick : ∀ n : ℕ, ∃ (S : J →₀ ZMod 2) (k : ℝ), c0 / 2 ≤ |τ0 n S k| ∧
      ∀ S' k', |τ0 n S' k'| ≤ (1 + 1 / ((n : ℝ) + 1)) * |τ0 n S k| := by
    intro n
    obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = Set.range (fun p : (J →₀ ZMod 2) × ℝ => |τ0 n p.1 p.2|) :=
      ⟨_, rfl⟩
    have hmemA : ∀ S k, |τ0 n S k| ∈ A := fun S k => by
      rw [hA]
      exact ⟨(S, k), rfl⟩
    have hbdd : BddAbove A := ⟨C0, by
      rw [hA]
      rintro _ ⟨p, rfl⟩
      exact hb0 n p.1 p.2⟩
    have hne : A.Nonempty := ⟨_, hmemA 0 0⟩
    have hmem : ∀ S k, |τ0 n S k| ≤ sSup A := fun S k => le_csSup hbdd (hmemA S k)
    have hN : c0 ≤ sSup A := (hnv n).trans (hmem 0 0)
    have hNpos : 0 < sSup A := lt_of_lt_of_le hc0 hN
    have hθ : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by linarith [hθpos n]
    obtain ⟨v, hvA, hv⟩ := exists_lt_of_lt_csSup hne (div_lt_self hNpos hθ)
    rw [hA] at hvA
    obtain ⟨p, rfl⟩ := hvA
    have hp' : sSup A / (1 + 1 / ((n : ℝ) + 1)) < |τ0 n p.1 p.2| := hv
    refine ⟨p.1, p.2, ?_, fun S' k' => ?_⟩
    · have h1 : sSup A / 2 ≤ sSup A / (1 + 1 / ((n : ℝ) + 1)) :=
        div_le_div_of_nonneg_left hNpos.le (by linarith) (hθ2 n)
      linarith
    · rw [div_lt_iff₀ (by linarith)] at hp'
      have := hmem S' k'
      linarith
  choose Sn kn hpick1 hpick2 using hpick
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = τ0 n (Sn n) (kn n) := ⟨_, fun _ => rfl⟩
  have ha : ∀ n, c0 / 2 ≤ |a n| := fun n => by
    rw [ha_def n]
    exact hpick1 n
  have hapos : ∀ n, 0 < |a n| := fun n => lt_of_lt_of_le (by linarith) (ha n)
  have ha0 : ∀ n, a n ≠ 0 := fun n => abs_pos.mp (hapos n)
  have hSnJ : ∀ n, (Sn n).support ⊆ Jn n := by
    intro n
    by_contra hcon
    refine ha0 n ?_
    rw [ha_def n]
    exact (hsupp n _ hcon (kn n)).1
  have hSnF : ∀ n, (Sn n).support ⊆ F0 := fun n =>
    hdec n _ (kn n) (by
      have := ha n
      rw [ha_def n] at this
      linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 / c0 := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  have hq1 : q * (c0 / 2) = 1 := by
    rw [hq]
    field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑' j, |x j| := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact tsum_nonneg (fun j => abs_nonneg _)
  have hsumle : ∀ (s : Finset J) (g : J → ℝ) (B : ℝ), 0 ≤ B → (∀ j, |g j| ≤ B) →
      |∑ j ∈ s, x j * g j| ≤ X * B := by
    intro s g B hB hg
    calc |∑ j ∈ s, x j * g j| ≤ ∑ j ∈ s, |x j * g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, |x j| * B := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _))
      _ = (∑ j ∈ s, |x j|) * B := by rw [Finset.sum_mul]
      _ ≤ X * B := by
          rw [hX]
          exact mul_le_mul_of_nonneg_right
            (hx.abs.sum_le_tsum s (fun j _ => abs_nonneg _)) hB
  have hdiv : ∀ n (num e : ℝ), |num| ≤ e → |num / a n| ≤ e * q := by
    intro n num e he
    have he0 : 0 ≤ e := (abs_nonneg _).trans he
    rw [abs_div, div_le_iff₀ (hapos n)]
    have h1 : e * q * (c0 / 2) ≤ e * q * |a n| :=
      mul_le_mul_of_nonneg_left (ha n) (mul_nonneg he0 hq0.le)
    have h2 : e * q * (c0 / 2) = e := by rw [mul_assoc, hq1, mul_one]
    linarith
  have ht0 : ∀ n T k', |τ0 n T k' / a n| ≤ 1 + 1 / ((n : ℝ) + 1) := by
    intro n T k'
    rw [abs_div, div_le_iff₀ (hapos n), ha_def n]
    exact hpick2 n T k'
  have hkn : ∀ n, |kn n| ≤ (1 + X * C0) * q := by
    intro n
    have h1 := hr0 n (Sn n) (kn n) (hSnJ n)
    have h2 : |∑ j ∈ Jn n, x j * τ0 n (Sn n + Finsupp.single j 1) (kn n)| ≤ X * C0 :=
      hsumle (Jn n) (fun j => τ0 n (Sn n + Finsupp.single j 1) (kn n)) C0 hC0
        (fun j => hb0 n _ _)
    have h3 : |kn n * τ0 n (Sn n) (kn n)| ≤ 1 + X * C0 := by
      have h4 := abs_sub_abs_le_abs_sub (kn n * τ0 n (Sn n) (kn n))
        (∑ j ∈ Jn n, x j * τ0 n (Sn n + Finsupp.single j 1) (kn n))
      rw [abs_sub_comm] at h4
      have := herr1 n
      linarith
    rw [abs_mul, ← ha_def n] at h3
    have h4 : |kn n| * (c0 / 2) ≤ 1 + X * C0 :=
      (mul_le_mul_of_nonneg_left (ha n) (abs_nonneg _)).trans h3
    have h5 : |kn n| = |kn n| * (c0 / 2) * q := by rw [mul_assoc, mul_comm (c0 / 2), hq1, mul_one]
    rw [h5]
    exact mul_le_mul_of_nonneg_right h4 hq0.le
  have hE : ∀ (n : ℕ) (v : ℝ), (v ≤ q * err n ∨ v ≤ 2 * err n ∨ v ≤ C0 * q * err n) →
      v ≤ 1 / ((n : ℝ) + 1) + (q + 2 + C0 * q) * err n := by
    intro n v hv
    have h1 := hθpos n
    have h2 := mul_nonneg hq0.le (herr0 n)
    have h3 := mul_nonneg (mul_nonneg hC0 hq0.le) (herr0 n)
    have h4 := herr0 n
    rcases hv with hv | hv | hv <;> nlinarith
  have hE0 : ∀ n : ℕ, 0 ≤ (q + 2 + C0 * q) * err n := fun n =>
    mul_nonneg (by nlinarith [mul_nonneg hC0 hq0.le]) (herr0 n)
  refine ⟨J, x, (1 + X * C0) * q + C0 * q, C0 * q + 1, F0,
    fun n => 1 / ((n : ℝ) + 1) + (q + 2 + C0 * q) * err n, kn,
    fun n S => τ0 n (Sn n + S) (kn n) / a n, fun n S => -(τ1 n (Sn n + S) (kn n)) / a n,
    hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_nonneg hC0 hq0.le
    linarith
  · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (herr.const_mul (q + 2 + C0 * q))
    rw [mul_zero, add_zero] at h1
    exact h1
  · intro n
    have := mul_nonneg hC0 hq0.le
    exact (hkn n).trans (by linarith)
  · intro n
    change τ0 n (Sn n + 0) (kn n) / a n = 1
    rw [add_zero, ← ha_def n]
    exact div_self (ha0 n)
  · intro n S
    change |τ0 n (Sn n + S) (kn n) / a n| ≤ 1 + (1 / ((n : ℝ) + 1) + (q + 2 + C0 * q) * err n)
    have := ht0 n (Sn n + S) (kn n)
    have := hE0 n
    linarith
  · intro n S
    change |-(τ1 n (Sn n + S) (kn n)) / a n| ≤ (1 + X * C0) * q + C0 * q
    have h1 := hdiv n (-(τ1 n (Sn n + S) (kn n))) C0 (by
      rw [abs_neg]
      exact hb1 n _ _)
    have h2 : 0 ≤ (1 + X * C0) * q := mul_nonneg (by nlinarith) hq0.le
    linarith
  · -- first relation
    intro n S
    change |∑' j, x j * (τ0 n (Sn n + (S + Finsupp.single j 1)) (kn n) / a n) -
      kn n * (τ0 n (Sn n + S) (kn n) / a n)| ≤ 1 / ((n : ℝ) + 1) + (q + 2 + C0 * q) * err n
    have e1 : ∑' j, x j * (τ0 n (Sn n + (S + Finsupp.single j 1)) (kn n) / a n) =
        (∑' j, x j * τ0 n (Sn n + S + Finsupp.single j 1) (kn n)) / a n := by
      rw [← tsum_div_const]
      refine tsum_congr (fun j => ?_)
      rw [add_assoc, mul_div_assoc]
    rw [e1]
    obtain ⟨hA, hB⟩ := raw_tsum x (Jn n) (fun T => τ0 n T (kn n))
      (fun T hT => (hsupp n T hT (kn n)).1) (Sn n + S)
    by_cases hT : (Sn n + S).support ⊆ Jn n
    · have hA' : ∑' j, x j * τ0 n (Sn n + S + Finsupp.single j 1) (kn n) =
          ∑ j ∈ Jn n, x j * τ0 n (Sn n + S + Finsupp.single j 1) (kn n) := hA hT
      have key : (∑' j, x j * τ0 n (Sn n + S + Finsupp.single j 1) (kn n)) / a n -
          kn n * (τ0 n (Sn n + S) (kn n) / a n) =
          (∑ j ∈ Jn n, x j * τ0 n (Sn n + S + Finsupp.single j 1) (kn n) -
            kn n * τ0 n (Sn n + S) (kn n)) / a n := by
        rw [hA']
        ring
      rw [key]
      have h1 := hdiv n _ _ (hr0 n (Sn n + S) (kn n) hT)
      exact hE n _ (Or.inl (by linarith))
    · obtain ⟨j0, hj0, hB'⟩ := hB hT
      have hB'' : ∑' j, x j * τ0 n (Sn n + S + Finsupp.single j 1) (kn n) =
          x j0 * τ0 n (Sn n + S + Finsupp.single j0 1) (kn n) := hB'
      have h0 : τ0 n (Sn n + S) (kn n) = 0 := (hsupp n _ hT _).1
      have key : (∑' j, x j * τ0 n (Sn n + S + Finsupp.single j 1) (kn n)) / a n -
          kn n * (τ0 n (Sn n + S) (kn n) / a n) =
          x j0 * (τ0 n (Sn n + S + Finsupp.single j0 1) (kn n) / a n) := by
        rw [hB'', h0]
        ring
      rw [key, abs_mul]
      have h1 := htail n j0 hj0
      have h3 : |τ0 n (Sn n + S + Finsupp.single j0 1) (kn n) / a n| ≤ 2 :=
        (ht0 n _ _).trans (hθ2 n)
      have h4 := mul_le_mul h1 h3 (abs_nonneg _) (herr0 n)
      exact hE n _ (Or.inr (Or.inl (by linarith)))
  · -- second relation
    intro n S
    change |∑' j, x j * (-(τ1 n (Sn n + (S + Finsupp.single j 1)) (kn n)) / a n) -
      (kn n * (-(τ1 n (Sn n + S) (kn n)) / a n) + τ0 n (Sn n + S) (kn n) / a n)| ≤
      1 / ((n : ℝ) + 1) + (q + 2 + C0 * q) * err n
    have e1 : ∑' j, x j * (-(τ1 n (Sn n + (S + Finsupp.single j 1)) (kn n)) / a n) =
        (∑' j, x j * τ1 n (Sn n + S + Finsupp.single j 1) (kn n)) * (-(a n)⁻¹) := by
      rw [← tsum_mul_right]
      refine tsum_congr (fun j => ?_)
      rw [add_assoc]
      ring
    rw [e1]
    obtain ⟨hA, hB⟩ := raw_tsum x (Jn n) (fun T => τ1 n T (kn n))
      (fun T hT => (hsupp n T hT (kn n)).2) (Sn n + S)
    by_cases hT : (Sn n + S).support ⊆ Jn n
    · have hA' : ∑' j, x j * τ1 n (Sn n + S + Finsupp.single j 1) (kn n) =
          ∑ j ∈ Jn n, x j * τ1 n (Sn n + S + Finsupp.single j 1) (kn n) := hA hT
      have key : (∑' j, x j * τ1 n (Sn n + S + Finsupp.single j 1) (kn n)) * (-(a n)⁻¹) -
          (kn n * (-(τ1 n (Sn n + S) (kn n)) / a n) + τ0 n (Sn n + S) (kn n) / a n) =
          (-(∑ j ∈ Jn n, x j * τ1 n (Sn n + S + Finsupp.single j 1) (kn n) -
            (kn n * τ1 n (Sn n + S) (kn n) - τ0 n (Sn n + S) (kn n)))) / a n := by
        rw [hA']
        ring
      rw [key]
      have h1 := hdiv n (-(∑ j ∈ Jn n, x j * τ1 n (Sn n + S + Finsupp.single j 1) (kn n) -
            (kn n * τ1 n (Sn n + S) (kn n) - τ0 n (Sn n + S) (kn n)))) (err n) (by
        rw [abs_neg]
        exact hr1 n (Sn n + S) (kn n) hT)
      exact hE n _ (Or.inl (by linarith))
    · obtain ⟨j0, hj0, hB'⟩ := hB hT
      have hB'' : ∑' j, x j * τ1 n (Sn n + S + Finsupp.single j 1) (kn n) =
          x j0 * τ1 n (Sn n + S + Finsupp.single j0 1) (kn n) := hB'
      have h0 : τ0 n (Sn n + S) (kn n) = 0 := (hsupp n _ hT _).1
      have h1' : τ1 n (Sn n + S) (kn n) = 0 := (hsupp n _ hT _).2
      have key : (∑' j, x j * τ1 n (Sn n + S + Finsupp.single j 1) (kn n)) * (-(a n)⁻¹) -
          (kn n * (-(τ1 n (Sn n + S) (kn n)) / a n) + τ0 n (Sn n + S) (kn n) / a n) =
          (-(x j0 * τ1 n (Sn n + S + Finsupp.single j0 1) (kn n))) / a n := by
        rw [hB'', h0, h1']
        ring
      rw [key]
      have h1 := htail n j0 hj0
      have h2 := hdiv n (-(x j0 * τ1 n (Sn n + S + Finsupp.single j0 1) (kn n))) (err n * C0) (by
        rw [abs_neg, abs_mul]
        exact mul_le_mul h1 (hb1 n _ _) (abs_nonneg _) (herr0 n))
      exact hE n _ (Or.inr (Or.inr (by linarith)))
  · -- the quadratic bound
    intro n S lam
    change |τ0 n (Sn n + S) (kn n) / a n + lam * (-(τ1 n (Sn n + S) (kn n)) / a n)| ≤
      1 + (1 / ((n : ℝ) + 1) + (q + 2 + C0 * q) * err n) + (C0 * q + 1) * lam ^ 2
    have key : τ0 n (Sn n + S) (kn n) / a n + lam * (-(τ1 n (Sn n + S) (kn n)) / a n) =
        τ0 n (Sn n + S) (kn n + lam) / a n -
        (τ0 n (Sn n + S) (kn n + lam) - τ0 n (Sn n + S) (kn n) +
          lam * τ1 n (Sn n + S) (kn n)) / a n := by
      ring
    rw [key]
    have h1 := ht0 n (Sn n + S) (kn n + lam)
    have h2 := hdiv n _ _ (hTay n (Sn n + S) (kn n) lam)
    have h3 := abs_sub (τ0 n (Sn n + S) (kn n + lam) / a n)
      ((τ0 n (Sn n + S) (kn n + lam) - τ0 n (Sn n + S) (kn n) +
          lam * τ1 n (Sn n + S) (kn n)) / a n)
    have h4 := hE0 n
    have h5 := sq_nonneg lam
    nlinarith
  · -- supports
    intro n S hS
    change 1 / 2 < |τ0 n (Sn n + S) (kn n) / a n| at hS
    rw [abs_div, lt_div_iff₀ (hapos n)] at hS
    have h1 : c0 / 4 < |τ0 n (Sn n + S) (kn n)| := by
      have := ha n
      linarith
    have hT := hdec n _ _ h1
    intro j hj
    rw [fz2_add_cancel (Sn n) S] at hj
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
    · exact hSnF n h
    · exact hT h

end RawChain

section Integ

open Filter Topology

/-- Coordinates: level `m` has `90 * m` copies. -/
abbrev JJ : Type := Σ m : ℕ, Fin (90 * m)

noncomputable def xw (j : JJ) : ℝ := (1 / 2 : ℝ) ^ j.1

noncomputable def Jlev (n : ℕ) : Finset JJ :=
  (Finset.range (n + 2)).sigma (fun _ => Finset.univ)

noncomputable def cfac (S : JJ →₀ ZMod 2) (u : ℝ) (j : JJ) : ℂ :=
  if S j = 0 then ((Real.cos (u * xw j) : ℝ) : ℂ)
  else Complex.I * ((Real.sin (u * xw j) : ℝ) : ℂ)

noncomputable def Qp (n : ℕ) (S : JJ →₀ ZMod 2) (u : ℝ) : ℂ := ∏ j ∈ Jlev n, cfac S u j

lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma flip_same (S : JJ →₀ ZMod 2) (j : JJ) : (S + Finsupp.single j 1 : JJ →₀ ZMod 2) j = S j + 1 := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same]

lemma flip_other (S : JJ →₀ ZMod 2) {i j : JJ} (h : j ≠ i) :
    (S + Finsupp.single j 1 : JJ →₀ ZMod 2) i = S i := by
  rw [Finsupp.add_apply, Finsupp.single_apply, if_neg h, add_zero]

lemma cfac_other (S : JJ →₀ ZMod 2) (u : ℝ) {i j : JJ} (h : j ≠ i) :
    cfac (S + Finsupp.single j 1) u i = cfac S u i := by
  unfold cfac
  rw [flip_other S h]

lemma cfac_deriv (S : JJ →₀ ZMod 2) (j : JJ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => cfac S v j)
      ((xw j : ℂ) * Complex.I * cfac (S + Finsupp.single j 1) u j) u := by
  have hf : HasDerivAt (fun v : ℝ => v * xw j) (xw j) u := by
    simpa using (hasDerivAt_id' u).mul_const (xw j)
  have key : ∀ a s : ℂ, a * Complex.I * (Complex.I * s) = -s * a := by
    intro a s
    linear_combination (a * s) * Complex.I_mul_I
  rcases zmod2_cases (S j) with h | h
  · have h' : (S + Finsupp.single j 1 : JJ →₀ ZMod 2) j ≠ 0 := by
      rw [flip_same, h, zero_add]
      exact one_ne_zero
    have e1 : (fun v : ℝ => cfac S v j) = fun v : ℝ => ((Real.cos (v * xw j) : ℝ) : ℂ) := by
      funext v
      unfold cfac
      rw [if_pos h]
    have e2 : cfac (S + Finsupp.single j 1) u j =
        Complex.I * ((Real.sin (u * xw j) : ℝ) : ℂ) := by
      unfold cfac
      rw [if_neg h']
    rw [e1, e2]
    have hd := hf.cos.ofReal_comp
    convert hd using 1
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
    exact key _ _
  · have h' : (S + Finsupp.single j 1 : JJ →₀ ZMod 2) j = 0 := by
      rw [flip_same, h]
      decide
    have hne : S j ≠ 0 := by
      rw [h]
      exact one_ne_zero
    have e1 : (fun v : ℝ => cfac S v j) =
        fun v : ℝ => Complex.I * ((Real.sin (v * xw j) : ℝ) : ℂ) := by
      funext v
      unfold cfac
      rw [if_neg hne]
    have e2 : cfac (S + Finsupp.single j 1) u j = ((Real.cos (u * xw j) : ℝ) : ℂ) := by
      unfold cfac
      rw [if_pos h']
    rw [e1, e2]
    have hd : HasDerivAt (fun y : ℝ => Complex.I * ((Real.sin (y * xw j) : ℝ) : ℂ))
        (Complex.I * ((Real.cos (u * xw j) * xw j : ℝ) : ℂ)) u :=
      (hf.sin.ofReal_comp).const_mul Complex.I
    have e3 : (xw j : ℂ) * Complex.I * ((Real.cos (u * xw j) : ℝ) : ℂ) =
        Complex.I * ((Real.cos (u * xw j) * xw j : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      ring
    rw [e3]
    exact hd

lemma Qp_deriv (n : ℕ) (S : JJ →₀ ZMod 2) (u : ℝ) :
    HasDerivAt (fun v : ℝ => Qp n S v)
      (Complex.I * ∑ j ∈ Jlev n, (xw j : ℂ) * Qp n (S + Finsupp.single j 1) u) u := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Jlev n) (f := fun j (v : ℝ) => cfac S v j)
    (f' := fun j => (xw j : ℂ) * Complex.I * cfac (S + Finsupp.single j 1) u j) (x := u)
    (fun j _ => cfac_deriv S j u)
  have e : (∑ i ∈ Jlev n, (∏ j ∈ (Jlev n).erase i, cfac S u j) •
        ((xw i : ℂ) * Complex.I * cfac (S + Finsupp.single i 1) u i)) =
      Complex.I * ∑ j ∈ Jlev n, (xw j : ℂ) * Qp n (S + Finsupp.single j 1) u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have e2 : Qp n (S + Finsupp.single i 1) u =
        cfac (S + Finsupp.single i 1) u i * ∏ j ∈ (Jlev n).erase i, cfac S u j := by
      unfold Qp
      rw [← Finset.mul_prod_erase _ _ hi]
      congr 1
      refine Finset.prod_congr rfl (fun j hj => ?_)
      exact cfac_other S u (Finset.ne_of_mem_erase hj).symm
    rw [e2, smul_eq_mul]
    ring
  rw [← e]
  exact h

lemma cfac_norm_le_one (S : JJ →₀ ZMod 2) (u : ℝ) (j : JJ) : ‖cfac S u j‖ ≤ 1 := by
  unfold cfac
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

lemma trig_bound {t : ℝ} (h1 : 1 / 2 ≤ |t|) (h2 : |t| ≤ 1) :
    |Real.cos t| ≤ 31 / 32 ∧ |Real.sin t| ≤ 31 / 32 := by
  have hc1 : Real.cos t ≤ 1 - 2 / Real.pi ^ 2 * t ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (h2.trans (by linarith [Real.pi_gt_three]))
  have hc0 : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  have ht2' : 1 / 4 ≤ t ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  have hpi : 1 / 8 ≤ 2 / Real.pi ^ 2 := by
    have h16 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hprod : 1 / 8 * (1 / 4) ≤ 2 / Real.pi ^ 2 * t ^ 2 :=
    mul_le_mul hpi ht2' (by norm_num) (by positivity)
  have hcpos : 1 / 2 ≤ Real.cos t := by linarith
  have hcle : Real.cos t ≤ 31 / 32 := by linarith
  constructor
  · rw [abs_of_nonneg (by linarith)]
    exact hcle
  · have hs : Real.sin t ^ 2 ≤ 3 / 4 := by nlinarith [Real.sin_sq_add_cos_sq t]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma exists_level (N : ℕ) (u : ℝ) (h1 : 1 < |u|) (h2 : |u| ≤ 2 ^ N) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ (2 : ℝ) ^ m / 2 < |u| ∧ |u| ≤ 2 ^ m := by
  induction N with
  | zero =>
    rw [pow_zero] at h2
    linarith
  | succ N ih =>
    by_cases h : |u| ≤ 2 ^ N
    · obtain ⟨m, a, b, c, d⟩ := ih h
      exact ⟨m, a, by omega, c, d⟩
    · refine ⟨N + 1, by omega, le_refl _, ?_, h2⟩
      rw [pow_succ]
      rw [not_le] at h
      linarith

/-- The pointwise decay bound, with one factor possibly left out. -/
lemma prod_bound (n : ℕ) (S : JJ →₀ ZMod 2) (u : ℝ) (j0 : JJ) (hu : |u| ≤ 2 ^ (n + 1)) :
    (1 + u ^ 2) * ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖ ≤ 4 / (1 + u ^ 2) := by
  classical
  have hP0 : 0 ≤ ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖ := norm_nonneg _
  have hle1 : ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖ ≤ 1 :=
    (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => cfac_norm_le_one S u j))
  rcases le_or_gt |u| 1 with hsmall | hbig
  · have hu2 : u ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    have h4 : (1 + u ^ 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg u]
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h4 hP0
    nlinarith
  · obtain ⟨m, hm1, hmN, hlow, hhigh⟩ := exists_level (n + 1) u hbig hu
    obtain ⟨t, ht⟩ : ∃ t : Finset JJ, t =
        ((Finset.univ : Finset (Fin (90 * m))).map (Function.Embedding.sigmaMk m)).erase j0 :=
      ⟨_, rfl⟩
    have htsub : t ⊆ (Jlev n).erase j0 := by
      rw [ht]
      refine Finset.erase_subset_erase _ ?_
      intro j hj
      rw [Finset.mem_map] at hj
      obtain ⟨r, -, rfl⟩ := hj
      unfold Jlev
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_range.mpr (show m < n + 2 by omega), Finset.mem_univ _⟩
    have htcard : 90 * m - 1 ≤ t.card := by
      have h := Finset.pred_card_le_card_erase
        (s := (Finset.univ : Finset (Fin (90 * m))).map (Function.Embedding.sigmaMk m)) (a := j0)
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
      rw [ht]
      exact h
    have hfac : ∀ j ∈ t, ‖cfac S u j‖ ≤ 31 / 32 := by
      intro j hj
      rw [ht] at hj
      have hj' := Finset.mem_of_mem_erase hj
      rw [Finset.mem_map] at hj'
      obtain ⟨r, -, rfl⟩ := hj'
      have hx : xw (Function.Embedding.sigmaMk m r) = (1 / 2 : ℝ) ^ m := rfl
      have habs : |u * xw (Function.Embedding.sigmaMk m r)| = |u| / 2 ^ m := by
        rw [hx, abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 2) ^ m by positivity), one_div, inv_pow,
          div_eq_mul_inv]
      have hb := trig_bound (t := u * xw (Function.Embedding.sigmaMk m r))
        (by
          rw [habs, le_div_iff₀ (by positivity)]
          linarith)
        (by
          rw [habs, div_le_one (by positivity)]
          exact hhigh)
      unfold cfac
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact hb.1
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hb.2
    have hP : ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖ ≤ (31 / 32 : ℝ) ^ (90 * m - 1) := by
      calc ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖
          ≤ ∏ j ∈ (Jlev n).erase j0, ‖cfac S u j‖ := Finset.norm_prod_le _ _
        _ = (∏ j ∈ ((Jlev n).erase j0) \ t, ‖cfac S u j‖) * ∏ j ∈ t, ‖cfac S u j‖ :=
            (Finset.prod_sdiff htsub).symm
        _ ≤ 1 * (31 / 32 : ℝ) ^ t.card :=
            mul_le_mul
              (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => cfac_norm_le_one S u j))
              ((Finset.prod_le_prod (fun j _ => norm_nonneg _) hfac).trans_eq (Finset.prod_const _))
              (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
        _ ≤ (31 / 32 : ℝ) ^ (90 * m - 1) := by
            rw [one_mul]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) htcard
    have h89 : (31 / 32 : ℝ) ^ (90 * m - 1) ≤ (1 / 16) ^ m := by
      have hm : 89 * m ≤ 90 * m - 1 := by omega
      calc (31 / 32 : ℝ) ^ (90 * m - 1) ≤ (31 / 32) ^ (89 * m) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        _ = ((31 / 32) ^ 89) ^ m := by rw [pow_mul]
        _ ≤ (1 / 16) ^ m := pow_le_pow_left₀ (by positivity) (by norm_num) m
    have hu4 : u ^ 4 * (1 / 16 : ℝ) ^ m ≤ 1 := by
      have e : (1 / 16 : ℝ) ^ m = 1 / ((2 : ℝ) ^ m) ^ 4 := by
        rw [← pow_mul, mul_comm, pow_mul, one_div_pow]
        norm_num
      have hu4' : u ^ 4 ≤ ((2 : ℝ) ^ m) ^ 4 := by
        have e4 : u ^ 4 = |u| ^ 4 := by
          rw [← abs_pow, abs_of_nonneg (by positivity)]
        rw [e4]
        exact pow_le_pow_left₀ (abs_nonneg u) hhigh 4
      rw [e, mul_one_div, div_le_one (by positivity)]
      exact hu4'
    have hu1 : 1 ≤ u ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hPu : u ^ 4 * ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hP.trans h89) (by positivity)).trans hu4
    have h4 : (1 + u ^ 2) ^ 2 ≤ 4 * u ^ 4 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h4 hP0
    nlinarith

lemma Qp_cont (n : ℕ) (S : JJ →₀ ZMod 2) : Continuous (fun u : ℝ => Qp n S u) :=
  continuous_iff_continuousAt.mpr (fun u => (Qp_deriv n S u).continuousAt)

lemma Jlev_mem (n : ℕ) (j : JJ) : j ∈ Jlev n ↔ j.1 < n + 2 := by
  unfold Jlev
  rw [Finset.mem_sigma, Finset.mem_range]
  exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ _⟩⟩

lemma Qp_norm_split (n : ℕ) (S : JJ →₀ ZMod 2) (u : ℝ) (j0 : JJ) (hj0 : j0 ∈ Jlev n) :
    ‖Qp n S u‖ = ‖cfac S u j0‖ * ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖ := by
  classical
  unfold Qp
  rw [← Finset.mul_prod_erase _ _ hj0, norm_mul]

lemma Qp_bound (n : ℕ) (S : JJ →₀ ZMod 2) (u : ℝ) (hu : |u| ≤ 2 ^ (n + 1)) :
    (1 + u ^ 2) * ‖Qp n S u‖ ≤ 4 / (1 + u ^ 2) := by
  classical
  have hj : (⟨1, ⟨0, by norm_num⟩⟩ : JJ) ∈ Jlev n :=
    (Jlev_mem n _).mpr (show 1 < n + 2 by omega)
  rw [Qp_norm_split n S u _ hj]
  have h1 := cfac_norm_le_one S u ⟨1, ⟨0, by norm_num⟩⟩
  have h2 := prod_bound n S u ⟨1, ⟨0, by norm_num⟩⟩ hu
  have h3 : 0 ≤ ‖∏ j ∈ (Jlev n).erase ⟨1, ⟨0, by norm_num⟩⟩, cfac S u j‖ := norm_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
  calc ‖cfac S u ⟨1, ⟨0, by norm_num⟩⟩‖ * ‖∏ j ∈ (Jlev n).erase ⟨1, ⟨0, by norm_num⟩⟩, cfac S u j‖
      ≤ 1 * ‖∏ j ∈ (Jlev n).erase ⟨1, ⟨0, by norm_num⟩⟩, cfac S u j‖ :=
        mul_le_mul_of_nonneg_right h1 h3
    _ = _ := one_mul _

lemma int_bound (R : ℝ) (hR : 0 ≤ R) (g : ℝ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hg : ∀ u, |u| ≤ R → ‖g u‖ ≤ A * (1 + u ^ 2)⁻¹) :
    ‖∫ u in (-R)..R, g u‖ ≤ A * Real.pi := by
  have hc : Continuous (fun u : ℝ => A * (1 + u ^ 2)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun u => by positivity))
  have h1 : ‖∫ u in (-R)..R, g u‖ ≤ ∫ u in (-R)..R, A * (1 + u ^ 2)⁻¹ :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall (fun u hu => hg u (abs_le.mpr ⟨hu.1.le, hu.2⟩)))
      (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq] at h1
  have h2 := Real.arctan_lt_pi_div_two R
  have h3 := Real.neg_pi_div_two_lt_arctan (-R)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hA)

/-- The weighted transform at stage `n`. -/
noncomputable def Wt (n : ℕ) (w : ℝ → ℂ) (S : JJ →₀ ZMod 2) : ℂ :=
  ∫ u in (-((2 : ℝ) ^ (n + 1)))..((2 : ℝ) ^ (n + 1)), w u * Qp n S u

lemma Wt_bound (n : ℕ) (S : JJ →₀ ZMod 2) (g : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ u : ℝ, |u| ≤ 2 ^ (n + 1) → ‖g u‖ ≤ B * (1 + u ^ 2)) :
    ‖Wt n g S‖ ≤ 4 * B * Real.pi := by
  unfold Wt
  refine int_bound _ (by positivity) _ (4 * B) (by positivity) (fun u hu => ?_)
  rw [norm_mul]
  have h1 := hg u hu
  have h2 := Qp_bound n S u hu
  have h3 : 0 ≤ ‖Qp n S u‖ := norm_nonneg _
  calc ‖g u‖ * ‖Qp n S u‖ ≤ B * (1 + u ^ 2) * ‖Qp n S u‖ := mul_le_mul_of_nonneg_right h1 h3
    _ = B * ((1 + u ^ 2) * ‖Qp n S u‖) := by ring
    _ ≤ B * (4 / (1 + u ^ 2)) := mul_le_mul_of_nonneg_left h2 hB
    _ = 4 * B * (1 + u ^ 2)⁻¹ := by ring

lemma Wt_bound_S (n : ℕ) (S : JJ →₀ ZMod 2) (g : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ u : ℝ, |u| ≤ 2 ^ (n + 1) → ‖g u‖ ≤ B) (j0 : JJ) (hj0 : j0 ∈ Jlev n)
    (hS : S j0 ≠ 0) :
    ‖Wt n g S‖ ≤ 4 * (B * xw j0) * Real.pi := by
  classical
  have hx0 : 0 ≤ xw j0 := by
    unfold xw
    positivity
  unfold Wt
  refine int_bound _ (by positivity) _ (4 * (B * xw j0)) (by positivity) (fun u hu => ?_)
  rw [norm_mul, Qp_norm_split n S u j0 hj0]
  have h1 := hg u hu
  have h2 := prod_bound n S u j0 hu
  have h3 : 0 ≤ ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖ := norm_nonneg _
  have h4 : ‖cfac S u j0‖ ≤ (1 + u ^ 2) * xw j0 := by
    unfold cfac
    rw [if_neg hS, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h5 := Real.abs_sin_le_abs (x := u * xw j0)
    rw [abs_mul, abs_of_nonneg hx0] at h5
    have h6 : |u| ≤ 1 + u ^ 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|u| - 1), abs_nonneg u]
    exact h5.trans (mul_le_mul_of_nonneg_right h6 hx0)
  calc ‖g u‖ * (‖cfac S u j0‖ * ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖)
      ≤ B * ((1 + u ^ 2) * xw j0 * ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h4 h3)
          (mul_nonneg (norm_nonneg _) h3) hB
    _ = B * xw j0 * ((1 + u ^ 2) * ‖∏ j ∈ (Jlev n).erase j0, cfac S u j‖) := by ring
    _ ≤ B * xw j0 * (4 / (1 + u ^ 2)) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hB hx0)
    _ = 4 * (B * xw j0) * (1 + u ^ 2)⁻¹ := by ring

lemma ibp_zero (R : ℝ) (U U' V V' : ℝ → ℂ) (hU : ∀ x, HasDerivAt U (U' x) x)
    (hV : ∀ x, HasDerivAt V (V' x) x) (hU'c : Continuous U') (hV'c : Continuous V')
    (h1 : U R = 0) (h2 : U (-R) = 0) :
    ∫ x in (-R)..R, U x * V' x = -∫ x in (-R)..R, U' x * V x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hU x) (fun x _ => hV x)
    (hU'c.intervalIntegrable _ _) (hV'c.intervalIntegrable _ _), h1, h2]
  simp

lemma Wt_rel (n : ℕ) (S : JJ →₀ ZMod 2) (w w' : ℝ → ℂ) (hw : ∀ u, HasDerivAt w (w' u) u)
    (hw'c : Continuous w') (h1 : w ((2 : ℝ) ^ (n + 1)) = 0) (h2 : w (-((2 : ℝ) ^ (n + 1))) = 0) :
    ∑ j ∈ Jlev n, (xw j : ℂ) * Wt n w (S + Finsupp.single j 1) = Complex.I * Wt n w' S := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr (fun u => (hw u).continuousAt)
  unfold Wt
  have hpt : ∀ u : ℝ, (-(Complex.I * w u)) *
      (Complex.I * ∑ j ∈ Jlev n, (xw j : ℂ) * Qp n (S + Finsupp.single j 1) u) =
      ∑ j ∈ Jlev n, (xw j : ℂ) * (w u * Qp n (S + Finsupp.single j 1) u) := by
    intro u
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    linear_combination (-(w u * (xw j : ℂ) * Qp n (S + Finsupp.single j 1) u)) * Complex.I_mul_I
  have e1 : ∑ j ∈ Jlev n, (xw j : ℂ) *
      ∫ u in (-((2 : ℝ) ^ (n + 1)))..((2 : ℝ) ^ (n + 1)), w u * Qp n (S + Finsupp.single j 1) u =
      ∫ u in (-((2 : ℝ) ^ (n + 1)))..((2 : ℝ) ^ (n + 1)), (-(Complex.I * w u)) *
        (Complex.I * ∑ j ∈ Jlev n, (xw j : ℂ) * Qp n (S + Finsupp.single j 1) u) := by
    rw [intervalIntegral.integral_congr (fun u _ => hpt u), intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [intervalIntegral.integral_const_mul]
    · intro j _
      exact (continuous_const.mul (hwc.mul (Qp_cont n _))).intervalIntegrable _ _
  rw [e1]
  have hV'c : Continuous (fun u : ℝ =>
      Complex.I * ∑ j ∈ Jlev n, (xw j : ℂ) * Qp n (S + Finsupp.single j 1) u) :=
    continuous_const.mul
      (continuous_finsetSum _ (fun j _ => continuous_const.mul (Qp_cont n _)))
  have hibp := ibp_zero ((2 : ℝ) ^ (n + 1)) (fun u => -(Complex.I * w u))
    (fun u => -(Complex.I * w' u)) (fun u => Qp n S u)
    (fun u => Complex.I * ∑ j ∈ Jlev n, (xw j : ℂ) * Qp n (S + Finsupp.single j 1) u)
    (fun u => ((hw u).const_mul Complex.I).neg) (fun u => Qp_deriv n S u)
    (continuous_const.mul hw'c).neg hV'c
    (by
      rw [h1, mul_zero, neg_zero])
    (by
      rw [h2, mul_zero, neg_zero])
  rw [hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  ring

lemma Wt_sub (n : ℕ) (S : JJ →₀ ZMod 2) (w v : ℝ → ℂ) (hw : Continuous w) (hv : Continuous v) :
    Wt n w S - Wt n v S = Wt n (fun u => w u - v u) S := by
  unfold Wt
  have hwQ : Continuous (fun u : ℝ => w u * Qp n S u) := hw.mul (Qp_cont n S)
  have hvQ : Continuous (fun u : ℝ => v u * Qp n S u) := hv.mul (Qp_cont n S)
  rw [← intervalIntegral.integral_sub (hwQ.intervalIntegrable _ _) (hvQ.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  beta_reduce
  ring

lemma Wt_add (n : ℕ) (S : JJ →₀ ZMod 2) (w v : ℝ → ℂ) (hw : Continuous w) (hv : Continuous v) :
    Wt n w S + Wt n v S = Wt n (fun u => w u + v u) S := by
  unfold Wt
  have hwQ : Continuous (fun u : ℝ => w u * Qp n S u) := hw.mul (Qp_cont n S)
  have hvQ : Continuous (fun u : ℝ => v u * Qp n S u) := hv.mul (Qp_cont n S)
  rw [← intervalIntegral.integral_add (hwQ.intervalIntegrable _ _) (hvQ.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  beta_reduce
  ring

lemma Wt_smul (n : ℕ) (S : JJ →₀ ZMod 2) (w : ℝ → ℂ) (a : ℂ) :
    a * Wt n w S = Wt n (fun u => a * w u) S := by
  unfold Wt
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  beta_reduce
  ring

lemma sin_sub_le (t : ℝ) : |Real.sin t - t| ≤ 2 * t ^ 2 := by
  have key : ∀ s : ℝ, 0 < s → |Real.sin s - s| ≤ 2 * s ^ 2 := by
    intro s hs
    have h1 := Real.sin_lt hs
    have h2 := Real.sin_gt_sub_cube hs
    rw [abs_of_neg (by linarith)]
    rcases le_or_gt s 1 with h | h
    · have h3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      nlinarith [sq_nonneg s]
    · have h4 := Real.neg_one_le_sin s
      nlinarith
  rcases lt_trichotomy t 0 with h | h | h
  · have := key (-t) (by linarith)
    rw [Real.sin_neg, neg_sq] at this
    rw [← abs_neg]
    have e : -(Real.sin t - t) = -Real.sin t - -t := by ring
    rw [e]
    exact this
  · rw [h]
    simp
  · exact key t h

lemma exp_taylor (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ 5 / 2 * t ^ 2 := by
  have h := Complex.norm_le_abs_re_add_abs_im
    (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I)
  have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I).re =
      Real.cos t - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I).im =
      Real.sin t - t := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him] at h
  have h1 : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := t)
    have := Real.cos_le_one t
    rw [abs_of_nonpos (by linarith)]
    linarith
  have h2 := sin_sub_le t
  linarith

noncomputable def om (c u : ℝ) : ℝ := 1 - u ^ 2 * c ^ 2

noncomputable def ek (k u : ℝ) : ℂ := Complex.exp (((-(u * k) : ℝ) : ℂ) * Complex.I)

noncomputable def w0 (c k u : ℝ) : ℂ := ((om c u : ℝ) : ℂ) * ek k u

noncomputable def w0' (c k u : ℝ) : ℂ :=
  ((-(2 * u * c ^ 2) : ℝ) : ℂ) * ek k u +
    ((om c u : ℝ) : ℂ) * (ek k u * (((-k : ℝ) : ℂ) * Complex.I))

noncomputable def w1 (c k u : ℝ) : ℂ := ((om c u : ℝ) : ℂ) * (Complex.I * (u : ℂ)) * ek k u

noncomputable def w1' (c k u : ℝ) : ℂ :=
  (((-(2 * u * c ^ 2) : ℝ) : ℂ) * (Complex.I * (u : ℂ)) +
      ((om c u : ℝ) : ℂ) * (Complex.I * 1)) * ek k u +
    ((om c u : ℝ) : ℂ) * (Complex.I * (u : ℂ)) * (ek k u * (((-k : ℝ) : ℂ) * Complex.I))

lemma om_deriv (c u : ℝ) : HasDerivAt (fun v : ℝ => om c v) (-(2 * u * c ^ 2)) u := by
  have h := ((hasDerivAt_pow 2 u).mul_const (c ^ 2)).const_sub 1
  refine HasDerivAt.congr_deriv h ?_
  simp

lemma ek_deriv (k u : ℝ) :
    HasDerivAt (fun v : ℝ => ek k v) (ek k u * (((-k : ℝ) : ℂ) * Complex.I)) u := by
  have h1 : HasDerivAt (fun v : ℝ => -(v * k)) (-k) u := by
    have h := (hasDerivAt_mul_const (x := u) k).neg
    exact h
  have h2 : HasDerivAt (fun v : ℝ => ((-(v * k) : ℝ) : ℂ) * Complex.I)
      (((-k : ℝ) : ℂ) * Complex.I) u := h1.ofReal_comp.mul_const Complex.I
  exact h2.cexp

lemma ofReal_id_deriv (u : ℝ) : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := by
  simpa using (hasDerivAt_id' u).ofReal_comp

lemma w0_deriv (c k u : ℝ) : HasDerivAt (fun v : ℝ => w0 c k v) (w0' c k u) u :=
  ((om_deriv c u).ofReal_comp).mul (ek_deriv k u)

lemma w1_deriv (c k u : ℝ) : HasDerivAt (fun v : ℝ => w1 c k v) (w1' c k u) u :=
  (((om_deriv c u).ofReal_comp).mul ((ofReal_id_deriv u).const_mul Complex.I)).mul
    (ek_deriv k u)

lemma ek_cont (k : ℝ) : Continuous (fun u : ℝ => ek k u) :=
  continuous_iff_continuousAt.mpr (fun u => (ek_deriv k u).continuousAt)

lemma om_cont (c : ℝ) : Continuous (fun u : ℝ => om c u) :=
  continuous_iff_continuousAt.mpr (fun u => (om_deriv c u).continuousAt)

lemma w0_cont (c k : ℝ) : Continuous (fun u : ℝ => w0 c k u) :=
  continuous_iff_continuousAt.mpr (fun u => (w0_deriv c k u).continuousAt)

lemma w1_cont (c k : ℝ) : Continuous (fun u : ℝ => w1 c k u) :=
  continuous_iff_continuousAt.mpr (fun u => (w1_deriv c k u).continuousAt)

lemma w0'_cont (c k : ℝ) : Continuous (fun u : ℝ => w0' c k u) := by
  have h1 := ek_cont k
  have h2 := om_cont c
  unfold w0'
  fun_prop

lemma w1'_cont (c k : ℝ) : Continuous (fun u : ℝ => w1' c k u) := by
  have h1 := ek_cont k
  have h2 := om_cont c
  unfold w1'
  fun_prop

lemma ek_norm (k u : ℝ) : ‖ek k u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma abs_le_one_add_sq (u : ℝ) : |u| ≤ 1 + u ^ 2 := by
  rw [← sq_abs]
  nlinarith [sq_nonneg (|u| - 1), abs_nonneg u]

lemma om_range (c u R : ℝ) (hc : 0 < c) (hRc : R * c = 1) (hu : |u| ≤ R) :
    0 ≤ om c u ∧ om c u ≤ 1 ∧ |u| * c ≤ 1 := by
  have h1 : |u| * c ≤ 1 := by
    calc |u| * c ≤ R * c := mul_le_mul_of_nonneg_right hu hc.le
      _ = 1 := hRc
  have h2 : u ^ 2 * c ^ 2 = (|u| * c) ^ 2 := by rw [mul_pow, sq_abs]
  have h3 : 0 ≤ |u| * c := mul_nonneg (abs_nonneg u) hc.le
  unfold om
  rw [h2]
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (|u| * c)], h1⟩

lemma om_zero (c R : ℝ) (hRc : R * c = 1) : om c R = 0 ∧ om c (-R) = 0 := by
  unfold om
  rw [neg_sq, ← mul_pow, hRc]
  norm_num

lemma alg0 (a o e k : ℂ) :
    Complex.I * (a * e + o * (e * (-k * Complex.I))) - k * (o * e) = Complex.I * a * e := by
  linear_combination (-k * o * e) * Complex.I_mul_I

lemma alg1 (a o e k v : ℂ) :
    Complex.I * ((a * (Complex.I * v) + o * (Complex.I * 1)) * e +
      o * (Complex.I * v) * (e * (-k * Complex.I))) - k * (o * (Complex.I * v) * e) + o * e =
      -(a * v * e) := by
  linear_combination (a * v * e + o * e - Complex.I * k * o * v * e) * Complex.I_mul_I

/-- The two transforms. -/
noncomputable def T0 (n : ℕ) (S : JJ →₀ ZMod 2) (k : ℝ) : ℂ :=
  Wt n (fun u => w0 ((1 / 2 : ℝ) ^ (n + 1)) k u) S

noncomputable def T1 (n : ℕ) (S : JJ →₀ ZMod 2) (k : ℝ) : ℂ :=
  Wt n (fun u => w1 ((1 / 2 : ℝ) ^ (n + 1)) k u) S

lemma stage_Rc (n : ℕ) : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  rw [← mul_pow]
  norm_num

lemma w0_norm_le (n : ℕ) (k u : ℝ) (hu : |u| ≤ 2 ^ (n + 1)) :
    ‖w0 ((1 / 2 : ℝ) ^ (n + 1)) k u‖ ≤ 1 := by
  obtain ⟨h1, h2, -⟩ := om_range ((1 / 2 : ℝ) ^ (n + 1)) u _ (by positivity) (stage_Rc n) hu
  unfold w0
  rw [norm_mul, ek_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2

lemma T0_bound (n : ℕ) (S : JJ →₀ ZMod 2) (k : ℝ) : ‖T0 n S k‖ ≤ 4 * Real.pi := by
  have h := Wt_bound n S (fun u => w0 ((1 / 2 : ℝ) ^ (n + 1)) k u) 1 zero_le_one
    (fun u hu => by
      have := w0_norm_le n k u hu
      nlinarith [sq_nonneg u])
  rw [mul_one] at h
  exact h

lemma T1_bound (n : ℕ) (S : JJ →₀ ZMod 2) (k : ℝ) : ‖T1 n S k‖ ≤ 4 * Real.pi := by
  have h := Wt_bound n S (fun u => w1 ((1 / 2 : ℝ) ^ (n + 1)) k u) 1 zero_le_one
    (fun u hu => by
      obtain ⟨h1, h2, -⟩ := om_range ((1 / 2 : ℝ) ^ (n + 1)) u _ (by positivity) (stage_Rc n) hu
      have h3 := abs_le_one_add_sq u
      change ‖w1 ((1 / 2 : ℝ) ^ (n + 1)) k u‖ ≤ 1 * (1 + u ^ 2)
      unfold w1
      rw [norm_mul, norm_mul, norm_mul, ek_norm, mul_one, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h1]
      nlinarith [abs_nonneg u])
  rw [mul_one] at h
  exact h

lemma T0_decay (n : ℕ) (S : JJ →₀ ZMod 2) (k : ℝ) (j0 : JJ) (hj0 : j0 ∈ Jlev n)
    (hS : S j0 ≠ 0) : ‖T0 n S k‖ ≤ 4 * xw j0 * Real.pi := by
  have h := Wt_bound_S n S (fun u => w0 ((1 / 2 : ℝ) ^ (n + 1)) k u) 1 zero_le_one
    (fun u hu => w0_norm_le n k u hu) j0 hj0 hS
  rw [one_mul] at h
  exact h

lemma T_rel0 (n : ℕ) (S : JJ →₀ ZMod 2) (k : ℝ) :
    ‖∑ j ∈ Jlev n, (xw j : ℂ) * T0 n (S + Finsupp.single j 1) k - (k : ℂ) * T0 n S k‖ ≤
      8 * (1 / 2 : ℝ) ^ (n + 1) * Real.pi := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 / 2 : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  have hRc : (2 : ℝ) ^ (n + 1) * c = 1 := by
    rw [hc]
    exact stage_Rc n
  unfold T0
  rw [← hc]
  have hz := om_zero c _ hRc
  have hrel := Wt_rel n S (fun u => w0 c k u) (fun u => w0' c k u) (fun u => w0_deriv c k u)
    (w0'_cont c k)
    (by
      unfold w0
      rw [hz.1, Complex.ofReal_zero, zero_mul])
    (by
      unfold w0
      rw [hz.2, Complex.ofReal_zero, zero_mul])
  rw [hrel, Wt_smul, Wt_smul, Wt_sub n S (fun u => Complex.I * w0' c k u)
    (fun u => (k : ℂ) * w0 c k u) (continuous_const.mul (w0'_cont c k))
    (continuous_const.mul (w0_cont c k))]
  have h := Wt_bound n S (fun u => Complex.I * w0' c k u - (k : ℂ) * w0 c k u) (2 * c)
    (by positivity)
    (fun u hu => by
      obtain ⟨h1, h2, h3⟩ := om_range c u _ hcpos hRc hu
      have e : Complex.I * w0' c k u - (k : ℂ) * w0 c k u =
          Complex.I * ((-(2 * u * c ^ 2) : ℝ) : ℂ) * ek k u := by
        unfold w0' w0
        rw [show ((-k : ℝ) : ℂ) = -(k : ℂ) from Complex.ofReal_neg k]
        exact alg0 _ _ _ _
      rw [e, norm_mul, norm_mul, ek_norm, mul_one, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
        abs_of_nonneg (sq_nonneg c)]
      nlinarith [sq_nonneg u, abs_nonneg u, mul_nonneg (abs_nonneg u) hcpos.le])
  calc _ ≤ 4 * (2 * c) * Real.pi := h
    _ = 8 * c * Real.pi := by ring

lemma T_rel1 (n : ℕ) (S : JJ →₀ ZMod 2) (k : ℝ) :
    ‖∑ j ∈ Jlev n, (xw j : ℂ) * T1 n (S + Finsupp.single j 1) k -
        ((k : ℂ) * T1 n S k - T0 n S k)‖ ≤ 8 * (1 / 2 : ℝ) ^ (n + 1) * Real.pi := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 / 2 : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  have hRc : (2 : ℝ) ^ (n + 1) * c = 1 := by
    rw [hc]
    exact stage_Rc n
  unfold T1 T0
  rw [← hc]
  have hz := om_zero c _ hRc
  have hrel := Wt_rel n S (fun u => w1 c k u) (fun u => w1' c k u) (fun u => w1_deriv c k u)
    (w1'_cont c k)
    (by
      unfold w1
      rw [hz.1, Complex.ofReal_zero, zero_mul, zero_mul])
    (by
      unfold w1
      rw [hz.2, Complex.ofReal_zero, zero_mul, zero_mul])
  have e0 : Complex.I * Wt n (fun u => w1' c k u) S -
      ((k : ℂ) * Wt n (fun u => w1 c k u) S - Wt n (fun u => w0 c k u) S) =
      Wt n (fun u => Complex.I * w1' c k u - (k : ℂ) * w1 c k u + w0 c k u) S := by
    rw [Wt_smul, Wt_smul, ← Wt_add n S (fun u => Complex.I * w1' c k u - (k : ℂ) * w1 c k u)
      (fun u => w0 c k u) ((continuous_const.mul (w1'_cont c k)).sub
      (continuous_const.mul (w1_cont c k))) (w0_cont c k),
      ← Wt_sub n S (fun u => Complex.I * w1' c k u) (fun u => (k : ℂ) * w1 c k u)
      (continuous_const.mul (w1'_cont c k)) (continuous_const.mul (w1_cont c k))]
    ring
  rw [hrel, e0]
  have h := Wt_bound n S (fun u => Complex.I * w1' c k u - (k : ℂ) * w1 c k u + w0 c k u)
    (2 * c) (by positivity)
    (fun u hu => by
      obtain ⟨h1, h2, h3⟩ := om_range c u _ hcpos hRc hu
      have e : Complex.I * w1' c k u - (k : ℂ) * w1 c k u + w0 c k u =
          -(((-(2 * u * c ^ 2) : ℝ) : ℂ) * (u : ℂ) * ek k u) := by
        unfold w1' w1 w0
        rw [show ((-k : ℝ) : ℂ) = -(k : ℂ) from Complex.ofReal_neg k]
        exact alg1 _ _ _ _ _
      rw [e, norm_neg, norm_mul, norm_mul, ek_norm, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_nonneg (sq_nonneg c)]
      have h4 : 0 ≤ |u| * c := mul_nonneg (abs_nonneg u) hcpos.le
      have h5 := abs_le_one_add_sq u
      have h6 : 2 * |u| * c ^ 2 * |u| = 2 * c * (|u| * c) * |u| := by ring
      rw [h6]
      have h7 : 2 * c * (|u| * c) * |u| ≤ 2 * c * 1 * |u| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
          (abs_nonneg u)
      nlinarith [mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 * c by positivity)])
  calc _ ≤ 4 * (2 * c) * Real.pi := h
    _ = 8 * c * Real.pi := by ring

lemma T_taylor (n : ℕ) (S : JJ →₀ ZMod 2) (k h : ℝ) :
    ‖T0 n S (k + h) - T0 n S k + (h : ℂ) * T1 n S k‖ ≤ 10 * Real.pi * h ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 / 2 : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  have hRc : (2 : ℝ) ^ (n + 1) * c = 1 := by
    rw [hc]
    exact stage_Rc n
  unfold T1 T0
  rw [← hc]
  have e0 : Wt n (fun u => w0 c (k + h) u) S - Wt n (fun u => w0 c k u) S +
      (h : ℂ) * Wt n (fun u => w1 c k u) S =
      Wt n (fun u => w0 c (k + h) u - w0 c k u + (h : ℂ) * w1 c k u) S := by
    rw [Wt_smul, ← Wt_add n S (fun u => w0 c (k + h) u - w0 c k u)
      (fun u => (h : ℂ) * w1 c k u) ((w0_cont c (k + h)).sub (w0_cont c k))
      (continuous_const.mul (w1_cont c k)),
      ← Wt_sub n S (fun u => w0 c (k + h) u) (fun u => w0 c k u) (w0_cont c (k + h))
      (w0_cont c k)]
  rw [e0]
  have hb := Wt_bound n S (fun u => w0 c (k + h) u - w0 c k u + (h : ℂ) * w1 c k u)
    (5 / 2 * h ^ 2) (by positivity)
    (fun u hu => by
      obtain ⟨h1, h2, h3⟩ := om_range c u _ hcpos hRc hu
      have hek : ek (k + h) u = ek k u * Complex.exp (((-(u * h) : ℝ) : ℂ) * Complex.I) := by
        unfold ek
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have e : w0 c (k + h) u - w0 c k u + (h : ℂ) * w1 c k u =
          ((om c u : ℝ) : ℂ) * ek k u * (Complex.exp (((-(u * h) : ℝ) : ℂ) * Complex.I) - 1 -
            ((-(u * h) : ℝ) : ℂ) * Complex.I) := by
        unfold w0 w1
        rw [hek]
        push_cast
        ring
      rw [e, norm_mul, norm_mul, ek_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h1]
      have h4 := exp_taylor (-(u * h))
      have h5 : (-(u * h)) ^ 2 = h ^ 2 * u ^ 2 := by ring
      rw [h5] at h4
      have h6 : 0 ≤ ‖Complex.exp (((-(u * h) : ℝ) : ℂ) * Complex.I) - 1 -
            ((-(u * h) : ℝ) : ℂ) * Complex.I‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h2 h6, sq_nonneg h, sq_nonneg u,
        mul_nonneg (sq_nonneg h) (sq_nonneg u)])
  calc _ ≤ 4 * (5 / 2 * h ^ 2) * Real.pi := hb
    _ = 10 * Real.pi * h ^ 2 := by ring

lemma prod_ge_one_sub {ι : Type} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, (1 - a i) ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hp0 : 0 ≤ ∏ j ∈ s, a j :=
      Finset.prod_nonneg (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    have hp1 : ∏ j ∈ s, a j ≤ 1 :=
      Finset.prod_le_one (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    have ih' := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    have ha0 := h0 i (Finset.mem_insert_self i s)
    have ha1 := h1 i (Finset.mem_insert_self i s)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hp1)]

lemma xw_nonneg (j : JJ) : 0 ≤ xw j := by
  unfold xw
  positivity

lemma xw_le_one (j : JJ) : xw j ≤ 1 := by
  unfold xw
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma xw_summable : Summable xw := by
  rw [summable_sigma_of_nonneg xw_nonneg]
  constructor
  · intro m
    exact (hasSum_fintype _).summable
  · have h : (fun m : ℕ => ∑' r : Fin (90 * m), xw ⟨m, r⟩) =
        fun m : ℕ => 90 * ((m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m) := by
      funext m
      rw [tsum_fintype]
      have hr : ∀ r : Fin (90 * m), xw ⟨m, r⟩ = (1 / 2 : ℝ) ^ m := fun r => rfl
      rw [Finset.sum_congr rfl (fun r _ => hr r), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [h]
    have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
      norm_num
    have hs : Summable (fun m : ℕ => (m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    exact hs.mul_left 90

lemma Qp_zero_real (n : ℕ) (u : ℝ) :
    Qp n 0 u = ((∏ j ∈ Jlev n, Real.cos (u * xw j) : ℝ) : ℂ) := by
  unfold Qp
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold cfac
  rw [if_pos Finsupp.zero_apply]

lemma P0_nonneg (n : ℕ) (u : ℝ) : 0 ≤ ∏ j ∈ Jlev n, Real.cos (u * xw j) := by
  unfold Jlev
  rw [Finset.prod_sigma]
  refine Finset.prod_nonneg (fun m _ => ?_)
  have h : ∀ r : Fin (90 * m), Real.cos (u * xw ⟨m, r⟩) = Real.cos (u * (1 / 2 : ℝ) ^ m) :=
    fun r => rfl
  rw [Finset.prod_congr rfl (fun r _ => h r), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact Even.pow_nonneg ⟨45 * m, by ring⟩ _

lemma P0_lower (n : ℕ) (u X : ℝ) (hX : ∑ j ∈ Jlev n, xw j ≤ X) (hu : |u| ≤ 1) :
    1 - u ^ 2 * X / 2 ≤ ∏ j ∈ Jlev n, Real.cos (u * xw j) := by
  have hu2 : u ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  have hsq : ∀ j : JJ, (u * xw j) ^ 2 ≤ u ^ 2 * xw j := by
    intro j
    have h0 := xw_nonneg j
    have h1 := xw_le_one j
    have h2 : xw j ^ 2 ≤ xw j := by nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
  have hcos : ∀ j : JJ, 1 - u ^ 2 * xw j / 2 ≤ Real.cos (u * xw j) := by
    intro j
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u * xw j)
    have h2 := hsq j
    linarith
  have hcos0 : ∀ j ∈ Jlev n, 0 ≤ Real.cos (u * xw j) := by
    intro j _
    have h1 := hcos j
    have h2 := mul_le_mul hu2 (xw_le_one j) (xw_nonneg j) zero_le_one
    linarith
  have hB := prod_ge_one_sub (Jlev n) (fun j => Real.cos (u * xw j)) hcos0
    (fun j _ => Real.cos_le_one _)
  have hsum : ∑ j ∈ Jlev n, (1 - Real.cos (u * xw j)) ≤ u ^ 2 * X / 2 := by
    calc ∑ j ∈ Jlev n, (1 - Real.cos (u * xw j)) ≤ ∑ j ∈ Jlev n, (u ^ 2 / 2 * xw j) :=
          Finset.sum_le_sum (fun j _ => by
            have := hcos j
            linarith)
      _ = u ^ 2 / 2 * ∑ j ∈ Jlev n, xw j := by rw [Finset.mul_sum]
      _ ≤ u ^ 2 / 2 * X := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = u ^ 2 * X / 2 := by ring
  linarith

lemma T0_lower (n : ℕ) (X : ℝ) (hX0 : 0 ≤ X) (hX : ∑ j ∈ Jlev n, xw j ≤ X) :
    3 / 4 / (X + 1) ≤ (T0 n 0 0).re := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 / 2 : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc, pow_succ]
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  have hRc : R * c = 1 := by
    rw [hc, hR]
    exact stage_Rc n
  have hR2 : 2 ≤ R := by
    rw [hR, pow_succ]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (X + 1) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hδX : δ * X ≤ 1 := by
    have e : δ * X = X / (X + 1) := by
      rw [hδ]
      ring
    rw [e, div_le_one (by positivity)]
    linarith
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ u, f u = om c u * ∏ j ∈ Jlev n, Real.cos (u * xw j) :=
    ⟨_, fun _ => rfl⟩
  have hfc : Continuous f := by
    have e : f = fun u => om c u * ∏ j ∈ Jlev n, Real.cos (u * xw j) := funext hf
    rw [e]
    exact (om_cont c).mul (continuous_finsetProd _ (fun j _ => by fun_prop))
  have hf0 : ∀ u, |u| ≤ R → 0 ≤ f u := by
    intro u hu
    rw [hf]
    exact mul_nonneg (om_range c u R hcpos hRc hu).1 (P0_nonneg n u)
  have hf1 : ∀ u, |u| ≤ δ → 3 / 8 ≤ f u := by
    intro u hu
    rw [hf]
    have hu1 : |u| ≤ 1 := hu.trans hδ1
    have hu21 : u ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    have hu2 : u ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg u) hu 2
    have hP := P0_lower n u X hX hu1
    have hP2 : 1 / 2 ≤ ∏ j ∈ Jlev n, Real.cos (u * xw j) := by
      have ha : u ^ 2 * X ≤ δ ^ 2 * X := mul_le_mul_of_nonneg_right hu2 hX0
      have hb : δ ^ 2 * X = δ * (δ * X) := by ring
      have hcc : δ * (δ * X) ≤ δ * 1 := mul_le_mul_of_nonneg_left hδX hδpos.le
      linarith
    have hom : 3 / 4 ≤ om c u := by
      have h1 : u ^ 2 * c ^ 2 ≤ 1 / 4 := by
        calc u ^ 2 * c ^ 2 ≤ 1 * (1 / 2) ^ 2 :=
              mul_le_mul hu21 (pow_le_pow_left₀ hcpos.le hc2 2) (sq_nonneg c) zero_le_one
          _ = 1 / 4 := by norm_num
      unfold om
      linarith
    have := mul_le_mul hom hP2 (by norm_num) (by linarith)
    linarith
  have hT : T0 n 0 0 = ((∫ u in (-R)..R, f u : ℝ) : ℂ) := by
    unfold T0 Wt
    rw [← hc, ← hR, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    beta_reduce
    rw [Qp_zero_real, hf]
    unfold w0 ek
    simp
  rw [hT, Complex.ofReal_re]
  have hi : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hfc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-R) (-δ)) (hi (-δ) R),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-δ) δ) (hi δ R)]
  have h1 : 0 ≤ ∫ u in (-R)..(-δ), f u :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun u hu => hf0 u (abs_le.mpr ⟨hu.1, by linarith [hu.2]⟩))
  have h3 : 0 ≤ ∫ u in δ..R, f u :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun u hu => hf0 u (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩))
  have h2 : ∫ _u in (-δ)..δ, (3 / 8 : ℝ) ≤ ∫ u in (-δ)..δ, f u :=
    intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
      (hi _ _) (fun u hu => hf1 u (abs_le.mpr ⟨hu.1, hu.2⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have e : 3 / 4 / (X + 1) = (δ - -δ) * (3 / 8) := by
    rw [hδ]
    ring
  linarith

end Integ

section ChainStub

open Filter Topology

set_option maxHeartbeats 1000000 in
theorem raw_chain : RawChain := by
  classical
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = ∑' j, xw j := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    exact tsum_nonneg xw_nonneg
  have hXle : ∀ n, ∑ j ∈ Jlev n, xw j ≤ X := fun n => by
    rw [hXdef]
    exact xw_summable.sum_le_tsum _ (fun j _ => xw_nonneg j)
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = 3 / 4 / (X + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c0 := by
    rw [hc0def]
    positivity
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (show 0 < c0 / (16 * Real.pi) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hm0' : 4 * (1 / 2 : ℝ) ^ m0 * Real.pi ≤ c0 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hm0
    linarith
  have herrpos : ∀ n : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 4 + 1) := fun n => by positivity
  have hsupp0 : ((0 : JJ →₀ ZMod 2).support : Finset JJ) = ∅ := Finsupp.support_zero
  refine ⟨JJ, xw, fun n => Jlev (n + 4), 10 * Real.pi, c0, Jlev m0,
    fun n => 8 * (1 / 2 : ℝ) ^ (n + 4 + 1) * Real.pi,
    fun n S k => if S.support ⊆ Jlev (n + 4) then (T0 (n + 4) S k).re else 0,
    fun n S k => if S.support ⊆ Jlev (n + 4) then (T1 (n + 4) S k).re else 0,
    xw_summable, hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- err tends to 0
    have e : (fun n : ℕ => 8 * (1 / 2 : ℝ) ^ (n + 4 + 1) * Real.pi) =
        fun n : ℕ => (8 * (1 / 2 : ℝ) ^ 5 * Real.pi) * (1 / 2 : ℝ) ^ n := by
      funext n
      rw [show n + 4 + 1 = n + 5 from rfl, pow_add]
      ring
    rw [e]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul (8 * (1 / 2 : ℝ) ^ 5 * Real.pi)
    rw [mul_zero] at h
    exact h
  · -- err ≤ 1
    intro n
    have h1 : (1 / 2 : ℝ) ^ (n + 4 + 1) ≤ 1 / 32 := by
      rw [show n + 4 + 1 = n + 5 from rfl, pow_add]
      have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ 5 = 1 / 32 := by norm_num
      rw [h3]
      linarith
    have h4 := mul_le_mul h1 hpi4 hpi.le (by norm_num : (0 : ℝ) ≤ 1 / 32)
    change 8 * (1 / 2 : ℝ) ^ (n + 4 + 1) * Real.pi ≤ 1
    linarith
  · -- tails
    intro n j hj
    rw [Jlev_mem, not_lt] at hj
    rw [abs_of_nonneg (xw_nonneg j)]
    have h1 : xw j ≤ (1 / 2 : ℝ) ^ (n + 4 + 1) := by
      unfold xw
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := mul_le_mul_of_nonneg_left hpi3.le (herrpos n).le
    change xw j ≤ 8 * (1 / 2 : ℝ) ^ (n + 4 + 1) * Real.pi
    linarith [herrpos n]
  · -- vanishing off the level set
    intro n S hS k
    exact ⟨if_neg hS, if_neg hS⟩
  · intro n S k
    change |if S.support ⊆ Jlev (n + 4) then (T0 (n + 4) S k).re else 0| ≤ 10 * Real.pi
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans ((T0_bound _ _ _).trans (by linarith))
    · rw [abs_zero]
      positivity
  · intro n S k
    change |if S.support ⊆ Jlev (n + 4) then (T1 (n + 4) S k).re else 0| ≤ 10 * Real.pi
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans ((T1_bound _ _ _).trans (by linarith))
    · rw [abs_zero]
      positivity
  · -- lower bound
    intro n
    change c0 ≤ |if (0 : JJ →₀ ZMod 2).support ⊆ Jlev (n + 4) then (T0 (n + 4) 0 0).re else 0|
    rw [if_pos (by
      rw [hsupp0]
      exact Finset.empty_subset _)]
    have h := T0_lower (n + 4) X hX0 (hXle _)
    rw [← hc0def] at h
    exact h.trans (le_abs_self _)
  · -- first relation
    intro n S k hS
    have hsub : ∀ j ∈ Jlev (n + 4), (S + Finsupp.single j 1 : JJ →₀ ZMod 2).support ⊆ Jlev (n + 4) :=
      fun j hj => Finsupp.support_add.trans (Finset.union_subset hS
        (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hj)))
    change |∑ j ∈ Jlev (n + 4), xw j *
        (if (S + Finsupp.single j 1 : JJ →₀ ZMod 2).support ⊆ Jlev (n + 4) then
          (T0 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k).re else 0) -
      k * (if S.support ⊆ Jlev (n + 4) then (T0 (n + 4) S k).re else 0)| ≤
      8 * (1 / 2 : ℝ) ^ (n + 4 + 1) * Real.pi
    have es : ∑ j ∈ Jlev (n + 4), xw j *
        (if (S + Finsupp.single j 1 : JJ →₀ ZMod 2).support ⊆ Jlev (n + 4) then
          (T0 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k).re else 0) =
        ∑ j ∈ Jlev (n + 4), xw j * (T0 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k).re :=
      Finset.sum_congr rfl (fun j hj => by rw [if_pos (hsub j hj)])
    have e : ∑ j ∈ Jlev (n + 4), xw j * (T0 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k).re -
        k * (T0 (n + 4) S k).re =
        (∑ j ∈ Jlev (n + 4), (xw j : ℂ) * T0 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k -
          (k : ℂ) * T0 (n + 4) S k).re := by
      rw [Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => (Complex.re_ofReal_mul _ _).symm)
    rw [es, if_pos hS, e]
    exact (Complex.abs_re_le_norm _).trans (T_rel0 (n + 4) S k)
  · -- second relation
    intro n S k hS
    have hsub : ∀ j ∈ Jlev (n + 4), (S + Finsupp.single j 1 : JJ →₀ ZMod 2).support ⊆ Jlev (n + 4) :=
      fun j hj => Finsupp.support_add.trans (Finset.union_subset hS
        (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hj)))
    change |∑ j ∈ Jlev (n + 4), xw j *
        (if (S + Finsupp.single j 1 : JJ →₀ ZMod 2).support ⊆ Jlev (n + 4) then
          (T1 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k).re else 0) -
      (k * (if S.support ⊆ Jlev (n + 4) then (T1 (n + 4) S k).re else 0) -
        (if S.support ⊆ Jlev (n + 4) then (T0 (n + 4) S k).re else 0))| ≤
      8 * (1 / 2 : ℝ) ^ (n + 4 + 1) * Real.pi
    have es : ∑ j ∈ Jlev (n + 4), xw j *
        (if (S + Finsupp.single j 1 : JJ →₀ ZMod 2).support ⊆ Jlev (n + 4) then
          (T1 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k).re else 0) =
        ∑ j ∈ Jlev (n + 4), xw j * (T1 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k).re :=
      Finset.sum_congr rfl (fun j hj => by rw [if_pos (hsub j hj)])
    have e : ∑ j ∈ Jlev (n + 4), xw j * (T1 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k).re -
        (k * (T1 (n + 4) S k).re - (T0 (n + 4) S k).re) =
        (∑ j ∈ Jlev (n + 4), (xw j : ℂ) * T1 (n + 4) (S + Finsupp.single j 1 : JJ →₀ ZMod 2) k -
          ((k : ℂ) * T1 (n + 4) S k - T0 (n + 4) S k)).re := by
      rw [Complex.sub_re, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => (Complex.re_ofReal_mul _ _).symm)
    rw [es, if_pos hS, if_pos hS, e]
    exact (Complex.abs_re_le_norm _).trans (T_rel1 (n + 4) S k)
  · -- Taylor
    intro n S k h
    change |(if S.support ⊆ Jlev (n + 4) then (T0 (n + 4) S (k + h)).re else 0) -
        (if S.support ⊆ Jlev (n + 4) then (T0 (n + 4) S k).re else 0) +
        h * (if S.support ⊆ Jlev (n + 4) then (T1 (n + 4) S k).re else 0)| ≤
      10 * Real.pi * h ^ 2
    by_cases hS : S.support ⊆ Jlev (n + 4)
    · rw [if_pos hS, if_pos hS, if_pos hS]
      have e : (T0 (n + 4) S (k + h)).re - (T0 (n + 4) S k).re + h * (T1 (n + 4) S k).re =
          (T0 (n + 4) S (k + h) - T0 (n + 4) S k + (h : ℂ) * T1 (n + 4) S k).re := by
        rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
      rw [e]
      exact (Complex.abs_re_le_norm _).trans (T_taylor (n + 4) S k h)
    · rw [if_neg hS, if_neg hS, if_neg hS, sub_zero, mul_zero, add_zero, abs_zero]
      positivity
  · -- decay in S
    intro n S k hlt
    change c0 / 4 < |if S.support ⊆ Jlev (n + 4) then (T0 (n + 4) S k).re else 0| at hlt
    by_cases hS : S.support ⊆ Jlev (n + 4)
    · rw [if_pos hS] at hlt
      intro j hj
      by_contra hjn
      rw [Jlev_mem, not_lt] at hjn
      have hSj : S j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hd := T0_decay (n + 4) S k j (hS hj) hSj
      have hx : xw j ≤ (1 / 2 : ℝ) ^ m0 := by
        unfold xw
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h1 := Complex.abs_re_le_norm (T0 (n + 4) S k)
      have h2 := mul_le_mul_of_nonneg_right hx hpi.le
      linarith
    · rw [if_neg hS, abs_zero] at hlt
      linarith

theorem chain_exists : ChainExists := chain_of_approx (approx_of_raw raw_chain)

end ChainStub

end MO514659

theorem OMA.solution : type_of% @OMA.S_mo_514659.main := by
  intro A _ _ _ _ _ hcomm hrad
  obtain ⟨Q, _, _, _, e, D, hmul, hbd, hG, hA⟩ :=
    MO514659.exists_model_of_chain A MO514659.chain_exists hcomm hrad
  exact MO514659.main_of_model e 1 one_pos hmul hbd D 1 hG hA
