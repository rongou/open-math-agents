import OMAStatements.S_mo_160636
import Mathlib

-- Problem: mo-160636
-- Upstream: https://mathoverflow.net/questions/160636
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_160636

open scoped ENNReal NNReal
open InnerProductSpace Filter Topology
open OMA.S_mo_160636

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Frames (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  n : ℕ
  e : Fin n → H
  f : Fin n → H
  he : Orthonormal ℂ e
  hf : Orthonormal ℂ f

abbrev CoeffSpace (p : ℝ) (i : Frames H) := PiLp (ENNReal.ofReal p) (fun _ : Fin i.n => ℂ)

noncomputable def coeff (p : ℝ) (i : Frames H) : (H →L[ℂ] H) →ₗ[ℂ] CoeffSpace p i where
  toFun A := WithLp.toLp _ (fun j => inner ℂ (i.e j) (A (i.f j)))
  map_add' A B := by
    ext j
    simp
  map_smul' c A := by
    ext j
    simp

theorem coeff_continuous (p : ℝ) (i : Frames H) : Continuous (coeff p i) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro j
  exact continuous_const.inner (ContinuousLinearMap.apply ℂ H (i.f j)).continuous

theorem coeff_norm (p : ℝ) (hp : 1 ≤ p) (i : Frames H) (A : H →L[ℂ] H) :
    ‖coeff p i A‖ = (∑ j, ‖inner ℂ (i.e j) (A (i.f j))‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rw [PiLp.norm_eq_sum (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0)]
  simp [coeff, ENNReal.toReal_ofReal hp0.le]

theorem schatten_iff (p : ℝ) (hp : 1 ≤ p) (A : H →L[ℂ] H) :
    IsSchatten H p A ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Frames H, ‖coeff p i A‖ ≤ C := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp0 : 0 < p := by linarith
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨(max C 0) ^ (1 / p), by positivity, ?_⟩
    intro i
    rw [coeff_norm p hp]
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) _ (by positivity)
    exact le_trans (hC ⟨i.n, i.e, i.f, i.he, i.hf, rfl⟩) (le_max_left _ _)
  · rintro ⟨C, hC, h⟩
    refine ⟨C ^ p, ?_⟩
    rintro _ ⟨n, e, f, he, hf, rfl⟩
    have hh := Real.rpow_le_rpow (norm_nonneg (coeff p ⟨n,e,f,he,hf⟩ A))
      (h ⟨n,e,f,he,hf⟩) hp0.le
    rw [coeff_norm p hp, one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => by positivity)
      hp0.ne'] at hh
    exact hh

noncomputable def schattenSub (p : ℝ) (hp : 1 ≤ p) : Submodule ℂ (H →L[ℂ] H) where
  carrier := {A | IsSchatten H p A}
  zero_mem' := by
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rw [Set.mem_ofPred_eq, schatten_iff p hp]
    exact ⟨0, le_rfl, by simp⟩
  add_mem' := by
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    intro A B hA hB
    obtain ⟨C, hC, h⟩ := (schatten_iff p hp A).mp hA
    obtain ⟨D, hD, h'⟩ := (schatten_iff p hp B).mp hB
    refine (schatten_iff p hp _).mpr ⟨C+D, add_nonneg hC hD, fun i => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (h i) (h' i))
  smul_mem' := by
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    intro c A hA
    obtain ⟨C,hC,h⟩ := (schatten_iff p hp A).mp hA
    refine (schatten_iff p hp _).mpr ⟨‖c‖ * C, by positivity, fun i => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem schatten_mem (p : ℝ) (hp : 1 ≤ p) (A : H →L[ℂ] H) :
    A ∈ schattenSub p hp ↔ IsSchatten H p A := Iff.rfl

theorem rankOne_coeff_le (p : ℝ) (hp : 1 ≤ p) (i : Frames H) (x y : H) :
    ‖coeff p i (rankOne ℂ x y)‖ ≤ ‖x‖ * ‖y‖ := by
  have hp0 : 0 < p := by linarith
  have hsum : ∑ j, ‖inner ℂ (i.e j) (rankOne ℂ x y (i.f j))‖ ≤ ‖x‖ * ‖y‖ := by
    simp_rw [inner_right_rankOne_apply, norm_mul]
    have h1 := i.he.sum_inner_products_le (s := Finset.univ) x
    have h2 := i.hf.sum_inner_products_le (s := Finset.univ) y
    simp_rw [norm_inner_symm (𝕜 := ℂ) y] 
    calc
      _ ≤ Real.sqrt (∑ j, ‖inner ℂ (i.e j) x‖ ^ 2) *
            Real.sqrt (∑ j, ‖inner ℂ (i.f j) y‖ ^ 2) := by
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ ‖x‖ * ‖y‖ := by
        simpa using mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
          (Real.sqrt_nonneg _) (by positivity : 0 ≤ Real.sqrt (‖x‖ ^ 2))
  rw [coeff_norm p hp]
  have hpow : (∑ j, ‖inner ℂ (i.e j) (rankOne ℂ x y (i.f j))‖ ^ p) ≤
      (∑ j, ‖inner ℂ (i.e j) (rankOne ℂ x y (i.f j))‖) ^ p := by
    generalize (Finset.univ : Finset (Fin i.n)) = s
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hp0.ne']
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      apply le_trans (add_le_add_right ih _)
      exact Real.add_rpow_le_rpow_add (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _) hp
  have h := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hpow (by positivity : 0 ≤ 1 / p)
  rw [one_div, Real.rpow_rpow_inv (Finset.sum_nonneg fun _ _ => norm_nonneg _) hp0.ne'] at h
  simpa [one_div] using h.trans hsum


theorem rankOne_mem (p : ℝ) (hp : 1 ≤ p) (x y : H) :
    rankOne ℂ x y ∈ schattenSub p hp := by
  exact (schatten_iff p hp _).mpr ⟨‖x‖ * ‖y‖, by positivity, fun i => rankOne_coeff_le p hp i x y⟩

section Complete
variable [CompleteSpace H]

theorem orthonormal_unitary (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) : Orthonormal ℂ (fun i => U (e i)) := by
  classical
  have hu : ∀ x : H, U.adjoint (U x) = x := by
    intro x
    have h := congrArg (fun A : H →L[ℂ] H => A x) (Unitary.star_mul_self_of_mem hU)
    exact h
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  rw [← U.adjoint_inner_right, hu, he]

theorem mul_mem_schatten (p : ℝ) (hp : 1 ≤ p) (A : H →L[ℂ] H)
    (hA : A ∈ schattenSub p hp) (D : H →L[ℂ] H) :
    A * D ∈ schattenSub p hp ∧ D * A ∈ schattenSub p hp := by
  classical
  have hD : D ∈ Submodule.span ℂ (unitary (H →L[ℂ] H) : Set _) := by
    rw [CStarAlgebra.span_unitary]
    trivial
  induction hD using Submodule.span_induction with
  | mem U hU =>
    obtain ⟨C, hC, h⟩ := (schatten_iff p hp A).mp hA
    constructor
    · refine (schatten_iff p hp _).mpr ⟨C, hC, fun i => ?_⟩
      let j : Frames H := ⟨i.n, i.e, fun k => U (i.f k), i.he, orthonormal_unitary U hU i.hf⟩
      exact h j
    · refine (schatten_iff p hp _).mpr ⟨C, hC, fun i => ?_⟩
      have hU' : U.adjoint ∈ unitary (H →L[ℂ] H) := by
        exact (Unitary.star_mem_iff.mpr hU)
      let j : Frames H := ⟨i.n, fun k => U.adjoint (i.e k), i.f, orthonormal_unitary _ hU' i.he, i.hf⟩
      have eq : coeff p i (U * A) = coeff p j A := by
        ext k
        change inner ℂ _ _ = inner ℂ _ _
        exact (U.adjoint_inner_left _ _).symm
      rw [eq]
      exact h j
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [mul_add, add_mul]
    exact ⟨Submodule.add_mem _ hX.1 hY.1, Submodule.add_mem _ hX.2 hY.2⟩
  | smul c X _ hX =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ _ hX.1, Submodule.smul_mem _ _ hX.2⟩

end Complete

section Graph
variable (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
noncomputable abbrev Fam (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :=
  lp (fun i : Frames H => CoeffSpace p i) ∞

noncomputable def schattenGraph : Submodule ℂ ((H →L[ℂ] H) × Fam H p) where
  carrier := {x | ∀ i, x.2 i = coeff p i x.1}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB i
    simp only [Prod.snd_add, Prod.fst_add, lp.coeFn_add, Pi.add_apply, map_add]
    rw [hA i, hB i]
  smul_mem' := by
    intro c A hA i
    change c • A.2 i = coeff p i (c • A.1)
    rw [map_smul, hA i]

theorem schattenGraph_closed : IsClosed (↑(schattenGraph (H := H) p) : Set ((H →L[ℂ] H) × Fam H p)) := by
  change IsClosed {x : (H →L[ℂ] H) × Fam H p | ∀ i, x.2 i = coeff p i x.1}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq
  · exact (lp.evalCLM ℂ _ ∞ i).continuous.comp continuous_snd
  · exact (coeff_continuous p i).comp continuous_fst

abbrev GS (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] := ↥(schattenGraph (H := H) p)

noncomputable def gsProj : GS H p →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.fst ℂ _ _).comp (schattenGraph p).subtypeL

theorem gsProj_inj : Function.Injective (gsProj (H := H) p) := by
  intro x y h
  change x.val.1 = y.val.1 at h
  apply Subtype.ext
  apply Prod.ext h
  apply Subtype.ext
  funext i
  change x.val.2 i = y.val.2 i
  rw [x.prop i, y.prop i, h]

theorem gsProj_mem (hp : 1 ≤ p) (x : GS H p) : gsProj p x ∈ schattenSub p hp := by
  apply (schatten_iff p hp _).mpr
  refine ⟨‖x.val.2‖, norm_nonneg _, fun i => ?_⟩
  change ‖coeff p i x.val.1‖ ≤ _
  rw [← x.prop i]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ _

noncomputable def gsEquiv (hp : 1 ≤ p) : GS H p ≃ₗ[ℂ] schattenSub (H := H) p hp :=
  LinearEquiv.ofBijective ((gsProj p).toLinearMap.codRestrict _ (gsProj_mem p hp)) (by
    constructor
    · intro x y h
      apply gsProj_inj p
      exact congrArg Subtype.val h
    · intro A
      obtain ⟨C,hC,h⟩ := (schatten_iff p hp A.val).mp A.prop
      have hh : Memℓp (fun i : Frames H => coeff p i A.val) ∞ := by
        apply memℓp_infty
        refine ⟨C, ?_⟩
        rintro _ ⟨i,rfl⟩
        exact h i
      exact ⟨⟨(A.val, ⟨_, hh⟩), fun i => rfl⟩, rfl⟩)

theorem gsEquiv_val (hp : 1 ≤ p) (x : GS H p) :
    (gsEquiv p hp x).val = gsProj p x := rfl

theorem gs_norm_le (x : GS H p) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ‖gsProj p x‖ ≤ C) (h2 : ∀ i, ‖coeff p i (gsProj p x)‖ ≤ C) : ‖x‖ ≤ C := by
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ C
  refine max_le h1 (lp.norm_le_of_forall_le hC fun i => ?_)
  rw [x.prop i]
  exact h2 i

noncomputable def gsRank (hp : 1 ≤ p) (x y : H) : GS H p :=
  (gsEquiv p hp).symm ⟨rankOne ℂ x y, rankOne_mem p hp x y⟩

theorem gsRank_proj (hp : 1 ≤ p) (x y : H) : gsProj p (gsRank p hp x y) = rankOne ℂ x y := by
  rw [← gsEquiv_val p hp, gsRank, LinearEquiv.apply_symm_apply]

theorem gsRank_norm (hp : 1 ≤ p) (x y : H) : ‖gsRank p hp x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply gs_norm_le p _ (by positivity)
  · rw [gsRank_proj p hp, norm_rankOne]
  · intro i
    rw [gsRank_proj p hp]
    exact rankOne_coeff_le p hp i x y

end Graph


section Calkin
variable [CompleteSpace H]

abbrev CompSub (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  compactOperator (RingHom.id ℂ) H H

abbrev Calk (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (H →L[ℂ] H) ⧸ CompSub H

local instance compactClosed : IsClosed (↑(CompSub H) : Set (H →L[ℂ] H)) :=
  isClosed_setOfPred_isCompactOperator

noncomputable def calkLeft (D : H →L[ℂ] H) : Calk H →L[ℂ] Calk H :=
  (CompSub H).liftQL ((CompSub H).mkQL.comp ((ContinuousLinearMap.mulLeftRight ℂ _) D 1))
    (by
      intro A hA
      change Submodule.Quotient.mk (D * A * 1) = 0
      rw [mul_one, Submodule.Quotient.mk_eq_zero]
      exact (show IsCompactOperator A from hA).clm_comp D)

theorem calkLeft_mk (D A : H →L[ℂ] H) :
    calkLeft D (Submodule.Quotient.mk A) = Submodule.Quotient.mk (D * A) := by
  change Submodule.Quotient.mk (D * A * 1) = _
  rw [mul_one]

theorem calkLeft_one : calkLeft (1 : H →L[ℂ] H) = 1 := by
  ext x
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (CompSub H) x
  rw [calkLeft_mk, one_mul]
  rfl

theorem calkLeft_mul (D B : H →L[ℂ] H) : calkLeft (D * B) = calkLeft D * calkLeft B := by
  ext x
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (CompSub H) x
  rw [mul_apply_eq_comp, calkLeft_mk, calkLeft_mk, calkLeft_mk, mul_assoc]

theorem calkLeft_sub (D B : H →L[ℂ] H) : calkLeft (D - B) = calkLeft D - calkLeft B := by
  ext x
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (CompSub H) x
  rw [sub_apply, calkLeft_mk, calkLeft_mk, calkLeft_mk, sub_mul]
  rfl

theorem calkLeft_smul (c : ℂ) (D : H →L[ℂ] H) : calkLeft (c • D) = c • calkLeft D := by
  ext x
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (CompSub H) x
  rw [smul_apply, calkLeft_mk, calkLeft_mk, smul_mul_assoc]
  rfl

theorem calkLeft_compact (D : H →L[ℂ] H) (hD : IsCompactOperator D) : calkLeft D = 0 := by
  ext x
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (CompSub H) x
  rw [calkLeft_mk, zero_apply, Submodule.Quotient.mk_eq_zero]
  exact hD.comp_clm A

theorem calkLeft_eq_one_of_sub_compact (D : H →L[ℂ] H) (hD : IsCompactOperator (D - 1 : H →L[ℂ] H)) :
    calkLeft D = 1 := by
  have h := calkLeft_compact _ hD
  rwa [calkLeft_sub, calkLeft_one, sub_eq_zero] at h

omit [CompleteSpace H] in
theorem calk_nontrivial (hH : ¬ FiniteDimensional ℂ H) : Nontrivial (Calk H) := by
  apply nontrivial_of_ne (Submodule.Quotient.mk (1 : H →L[ℂ] H)) 0
  intro h
  exact hH (isCompactOperator_id_iff_finiteDimensional.mp
    ((Submodule.Quotient.mk_eq_zero (CompSub H)).mp h))

theorem boundary_one_sided {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (T : A) {z : ℂ} (hz : z ∈ frontier (spectrum ℂ T)) :
    (∀ B : A, B * (z • 1 - T) ≠ 1) ∧ (∀ B : A, (z • 1 - T) * B ≠ 1) := by
  have hzs : z ∈ spectrum ℂ T := (spectrum.isClosed (𝕜 := ℂ) T).closure_eq ▸ frontier_subset_closure hz
  have hzc : z ∈ closure (spectrum ℂ T)ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hz
    exact hz.2
  have hn : ¬ IsUnit (z • (1 : A) - T) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact spectrum.mem_iff.mp hzs
  constructor
  · intro B hb
    have hc : Continuous (fun w : ℂ => B * (w • (1 : A) - T)) := by fun_prop
    have ho : IsOpen {w : ℂ | IsUnit (B * (w • (1 : A) - T))} := Units.isOpen.preimage hc
    have hzO : z ∈ {w : ℂ | IsUnit (B * (w • (1 : A) - T))} := by
      change IsUnit (B * (z • 1 - T))
      rw [hb]
      exact isUnit_one
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp hzc _ (ho.mem_nhds hzO)
    have hwU : IsUnit (w • (1 : A) - T) := by
      simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff (R := ℂ) (A := A)).mp hw'
    have hB : IsUnit B := hwU.mul_right_iff.mp hw
    apply hn
    have hunit : IsUnit (B * (z • (1 : A) - T)) := by rw [hb]; exact isUnit_one
    exact hB.mul_left_iff.mp hunit
  · intro B hb
    have hc : Continuous (fun w : ℂ => (w • (1 : A) - T) * B) := by fun_prop
    have ho : IsOpen {w : ℂ | IsUnit ((w • (1 : A) - T) * B)} := Units.isOpen.preimage hc
    have hzO : z ∈ {w : ℂ | IsUnit ((w • (1 : A) - T) * B)} := by
      change IsUnit ((z • 1 - T) * B)
      rw [hb]
      exact isUnit_one
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp hzc _ (ho.mem_nhds hzO)
    have hwU : IsUnit (w • (1 : A) - T) := by
      simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff (R := ℂ) (A := A)).mp hw'
    have hB : IsUnit B := hwU.mul_left_iff.mp hw
    have hunit : IsUnit ((z • (1 : A) - T) * B) := by rw [hb]; exact isUnit_one
    exact hn (hB.mul_right_iff.mp hunit)


theorem bounded_below_of_unit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : E, ‖x‖ = 1 → ε ≤ ‖T x‖) :
    ∀ x, ‖x‖ ≤ ε⁻¹ * ‖T x‖ := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn := h (NormedSpace.normalize x) (NormedSpace.norm_normalize hx)
  have hnorm : ‖T x‖ = ‖x‖ * ‖T (NormedSpace.normalize x)‖ := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize x]
    rw [map_real_smul T T.continuous, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hnorm]
  calc
    ‖x‖ = ‖x‖ * (ε⁻¹ * ε) := by rw [inv_mul_cancel₀ hε.ne', mul_one]
    _ ≤ ‖x‖ * (ε⁻¹ * ‖T (NormedSpace.normalize x)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) (norm_nonneg _)
    _ = _ := by ring

theorem left_inverse_of_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] H) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : E, ‖x‖ = 1 → ε ≤ ‖T x‖) :
    ∃ B : H →L[ℂ] E, B.comp T = ContinuousLinearMap.id ℂ E := by
  have hb := bounded_below_of_unit T hε h
  let c : ℝ≥0 := ⟨ε⁻¹, by positivity⟩
  have ha : AntilipschitzWith c T := ContinuousLinearMap.antilipschitz_of_bound T hb
  have hi := ha.injective
  have hc := ha.isClosed_range T.uniformContinuous
  let : IsClosed (T.range : Set H) := hc
  let : CompleteSpace T.range := IsClosed.completeSpace_coe
  let B := (T.equivRange hi hc).symm.toContinuousLinearMap.comp T.range.orthogonalProjectionOnto
  refine ⟨B, ?_⟩
  ext x
  change (T.equivRange hi hc).symm (T.range.orthogonalProjectionOnto (T x)) = x
  let v : T.range := ⟨T x, ⟨x,rfl⟩⟩
  have hv : T.range.orthogonalProjectionOnto (T x) = v :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
  rw [hv]
  exact ContinuousLinearMap.equivRange_symm_apply hi hc x

theorem left_mod_compact_of_bound (T : H →L[ℂ] H) (K : Submodule ℂ H)
    [FiniteDimensional ℂ K] {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : H, x ∈ Kᗮ → ‖x‖ = 1 → ε ≤ ‖T x‖) :
    ∃ B : H →L[ℂ] H, IsCompactOperator (B * T - 1 : H →L[ℂ] H) := by
  let : IsClosed (Kᗮ : Set H) := K.isClosed_orthogonal
  let : CompleteSpace (↥Kᗮ) := IsClosed.completeSpace_coe
  obtain ⟨B, hB⟩ := left_inverse_of_bound (T.comp Kᗮ.subtypeL) hε (fun x hx => h x x.prop hx)
  let B' := Kᗮ.subtypeL.comp B
  have heq : ∀ x : H, x ∈ Kᗮ → (B' * T - 1) x = 0 := by
    intro x hx
    have h := congrArg (fun F : ↥Kᗮ →L[ℂ] ↥Kᗮ => F ⟨x,hx⟩) hB
    change B (T x) = ⟨x,hx⟩ at h
    change ((B (T x) : Kᗮ) : H) - x = 0
    simp [h]
  have hproj : IsCompactOperator K.starProjection := by
    exact (isCompactOperator_of_locallyCompactSpace_dom K.orthogonalProjectionOnto).clm_comp K.subtypeL
  refine ⟨B', ?_⟩
  have eq : B' * T - 1 = (B' * T - 1) * K.starProjection := by
    ext x
    change (B' * T - 1) x = (B' * T - 1) (K.starProjection x)
    have hh := K.starProjection_add_starProjection_orthogonal x
    nth_rw 1 [← hh]
    rw [map_add, heq _ (Kᗮ.starProjection_apply_mem x), add_zero]
  rw [eq]
  exact hproj.clm_comp (B' * T - 1 : H →L[ℂ] H)

theorem essential_approx (D : H →L[ℂ] H) (hH : ¬ FiniteDimensional ℂ H) :
    ∃ z : ℂ, ∀ ε > 0, (∃ y : H, ‖y‖ = 1 ∧ ‖(z • 1 - D).adjoint y‖ < ε) ∧
      ∀ (K : Submodule ℂ H) [FiniteDimensional ℂ K],
        ∃ x : H, x ∈ Kᗮ ∧ ‖x‖ = 1 ∧ ‖(z • 1 - D) x‖ < ε := by
  let : Nontrivial (Calk H) := calk_nontrivial hH
  let L := calkLeft D
  obtain ⟨z,hz⟩ : (frontier (spectrum ℂ L)).Nonempty := by
    apply nonempty_frontier_iff.mpr
    refine ⟨spectrum.nonempty L, ?_⟩
    intro h
    exact NormedSpace.unbounded_univ ℂ ℂ (h ▸ spectrum.isBounded (𝕜 := ℂ) L)
  have hbound := boundary_one_sided L hz
  have heq : calkLeft (z • 1 - D) = z • 1 - L := by rw [calkLeft_sub, calkLeft_smul, calkLeft_one]
  refine ⟨z, fun ε hε => ⟨?_, ?_⟩⟩
  · by_contra hn
    push Not at hn
    obtain ⟨B, hB⟩ := left_inverse_of_bound (z • 1 - D).adjoint hε hn
    have hB' := congrArg ContinuousLinearMap.adjoint hB
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_id] at hB'
    have eq : (z • 1 - D) * B.adjoint = 1 := hB'
    apply hbound.2 (calkLeft B.adjoint)
    rw [← heq, ← calkLeft_mul, eq, calkLeft_one]
  · intro K hK
    by_contra hn
    push Not at hn
    obtain ⟨B,hB⟩ := left_mod_compact_of_bound (z • 1 - D) K hε hn
    apply hbound.1 (calkLeft B)
    rw [← heq, ← calkLeft_mul]
    exact calkLeft_eq_one_of_sub_compact _ hB

end Calkin


section Derivation

variable [CompleteSpace H]

noncomputable def comm (D : H →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.mulLeftRight ℂ _ 1 D) - (ContinuousLinearMap.mulLeftRight ℂ _ D 1)

theorem comm_apply (D A : H →L[ℂ] H) : comm D A = A * D - D * A := by
  simp [comm, ContinuousLinearMap.mulLeftRight_apply]

noncomputable def schattenDer (p : ℝ) (hp : 1 ≤ p) (D : H →L[ℂ] H) :
    schattenSub (H := H) p hp →ₗ[ℂ] schattenSub (H := H) p hp :=
  ((comm D).toLinearMap.comp (schattenSub p hp).subtype).codRestrict _ (by
    intro A
    change comm D A.val ∈ schattenSub p hp
    rw [comm_apply]
    exact Submodule.sub_mem _ (mul_mem_schatten p hp A.val A.prop D).1
      (mul_mem_schatten p hp A.val A.prop D).2)

theorem schattenDer_val (p : ℝ) (hp : 1 ≤ p) (D : H →L[ℂ] H)
    (A : schattenSub (H := H) p hp) :
    (schattenDer p hp D A).val = comm D A.val := rfl

variable (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]

local instance gsComplete : CompleteSpace (GS H p) :=
  let : IsClosed (↑(schattenGraph (H := H) p) : Set ((H →L[ℂ] H) × Fam H p)) :=
    schattenGraph_closed (H := H) p
  IsClosed.completeSpace_coe

noncomputable def gsDerLinear (hp : 1 ≤ p) (D : H →L[ℂ] H) : GS H p →ₗ[ℂ] GS H p :=
  (gsEquiv p hp).symm.toLinearMap.comp ((schattenDer p hp D).comp (gsEquiv p hp).toLinearMap)

theorem gsDerLinear_proj (hp : 1 ≤ p) (D : H →L[ℂ] H) (x : GS H p) :
    gsProj p (gsDerLinear p hp D x) = comm D (gsProj p x) := by
  rw [← gsEquiv_val p hp]
  simp only [gsDerLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    schattenDer_val, gsEquiv_val p hp]

noncomputable def gsDer (hp : 1 ≤ p) (D : H →L[ℂ] H) : GS H p →L[ℂ] GS H p where
  toLinearMap := gsDerLinear p hp D
  cont := (gsDerLinear p hp D).continuous_of_seq_closed_graph (by
    intro u x y hx hy
    apply gsProj_inj p
    have H1 := ((gsProj p).continuous.tendsto y).comp hy
    have H2 := ((comm D).continuous.tendsto (gsProj p x)).comp (((gsProj p).continuous.tendsto x).comp hx)
    have eq : (fun n => gsProj p (gsDerLinear p hp D (u n))) = (fun n => comm D (gsProj p (u n))) := by
      funext n
      exact gsDerLinear_proj p hp D (u n)
    change Tendsto (fun n => gsProj p (gsDerLinear p hp D (u n))) atTop (𝓝 (gsProj p y)) at H1
    rw [eq] at H1
    rw [gsDerLinear_proj p hp]
    exact tendsto_nhds_unique H1 H2)

theorem gsDer_proj (hp : 1 ≤ p) (D : H →L[ℂ] H) (x : GS H p) :
    gsProj p (gsDer p hp D x) = comm D (gsProj p x) :=
  gsDerLinear_proj p hp D x

theorem comm_rank (D : H →L[ℂ] H) (z : ℂ) (x y : H) :
    comm D (rankOne ℂ x y) =
      rankOne ℂ ((z • 1 - D) x) y - rankOne ℂ x ((z • 1 - D).adjoint y) := by
  rw [comm_apply]
  have eq : rankOne ℂ x y * D - D * rankOne ℂ x y =
      (z • 1 - D) * rankOne ℂ x y - rankOne ℂ x y * (z • 1 - D) := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  rw [eq]
  change (z • 1 - D).comp (rankOne ℂ x y) - (rankOne ℂ x y).comp (z • 1 - D) = _
  rw [comp_rankOne, rankOne_comp]

theorem gsDer_rank (hp : 1 ≤ p) (D : H →L[ℂ] H) (z : ℂ) (x y : H) :
    gsDer p hp D (gsRank p hp x y) =
      gsRank p hp ((z • 1 - D) x) y - gsRank p hp x ((z • 1 - D).adjoint y) := by
  apply gsProj_inj p
  rw [gsDer_proj p hp, gsRank_proj p hp, map_sub, gsRank_proj p hp, gsRank_proj p hp, comm_rank D z]

omit [CompleteSpace H] in
theorem gsProj_norm (x : GS H p) : ‖gsProj p x‖ ≤ ‖x‖ :=
  norm_fst_le x.val

theorem equiv_map_ker (hp : 1 ≤ p) (D : H →L[ℂ] H) :
    Submodule.map (gsEquiv p hp).toLinearMap (gsDer p hp D).ker =
      (schattenDer p hp D).ker := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change gsDer p hp D y = 0 at hy
    change schattenDer p hp D (gsEquiv p hp y) = 0
    rw [← LinearEquiv.apply_symm_apply (gsEquiv p hp) (schattenDer p hp D (gsEquiv p hp y))]
    change gsEquiv p hp (gsDer p hp D y) = 0
    rw [hy, map_zero]
  · intro hx
    refine ⟨(gsEquiv p hp).symm x, ?_, LinearEquiv.apply_symm_apply _ _⟩
    change (gsEquiv p hp).symm (schattenDer p hp D (gsEquiv p hp ((gsEquiv p hp).symm x))) = 0
    rw [LinearEquiv.apply_symm_apply, show schattenDer p hp D x = 0 from hx, map_zero]

theorem equiv_map_range (hp : 1 ≤ p) (D : H →L[ℂ] H) :
    Submodule.map (gsEquiv p hp).toLinearMap (gsDer p hp D).range =
      (schattenDer p hp D).range := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨gsEquiv p hp y, (LinearEquiv.apply_symm_apply _ _).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨gsDer p hp D ((gsEquiv p hp).symm y), ⟨_, rfl⟩, ?_⟩
    change gsEquiv p hp ((gsEquiv p hp).symm (schattenDer p hp D (gsEquiv p hp ((gsEquiv p hp).symm y)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]


theorem cofinite_range_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) [FiniteDimensional ℂ (E ⧸ T.range)] :
    ∃ C > 0, ∀ x : E, ∃ w : E, T w = T x ∧ ‖w‖ ≤ C * ‖T x‖ := by
  obtain ⟨K, hK⟩ := T.range.exists_isCompl
  let : FiniteDimensional ℂ K := (T.range.quotientEquivOfIsCompl K hK).finiteDimensional
  let : CompleteSpace K := FiniteDimensional.complete ℂ K
  let S : E × K →L[ℂ] E := T.coprod K.subtypeL
  have hs : Function.Surjective S := by
    intro x
    have hx : x ∈ T.range ⊔ K := by rw [hK.sup_eq_top]; trivial
    obtain ⟨y, ⟨w,rfl⟩, z, hz, he⟩ := Submodule.mem_sup.mp hx
    exact ⟨(w,⟨z,hz⟩), he⟩
  obtain ⟨C,hC,hh⟩ := S.exists_preimage_norm_le hs
  refine ⟨C,hC, fun x => ?_⟩
  obtain ⟨⟨w,k⟩, hw, hn⟩ := hh (T x)
  change T w + k.val = T x at hw
  have hk : k.val ∈ T.range := by
    refine ⟨x - w, ?_⟩
    change T (x - w) = k.val
    rw [map_sub, ← hw, add_sub_cancel_left]
  have hzero : k.val = 0 := Submodule.disjoint_def.mp hK.disjoint _ hk k.prop
  refine ⟨w, by simpa [hzero] using hw, ?_⟩
  exact (norm_fst_le (w,k)).trans hn

theorem gsDer_rank_bound (hp : 1 ≤ p) (D : H →L[ℂ] H) (z : ℂ) (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {ε : ℝ}
    (hxres : ‖(z • 1 - D) x‖ < ε) (hyres : ‖(z • 1 - D).adjoint y‖ < ε) :
    ‖gsDer p hp D (gsRank p hp x y)‖ < 2 * ε := by
  rw [gsDer_rank p hp D z]
  calc
    _ ≤ ‖gsRank p hp ((z • 1 - D) x) y‖ + ‖gsRank p hp x ((z • 1 - D).adjoint y)‖ :=
      norm_sub_le _ _
    _ ≤ ‖(z • 1 - D) x‖ * ‖y‖ + ‖x‖ * ‖(z • 1 - D).adjoint y‖ :=
      add_le_add (gsRank_norm p hp _ _) (gsRank_norm p hp _ _)
    _ < 2 * ε := by rw [hx, hy, one_mul, mul_one]; linarith

omit [CompleteSpace H] in
theorem gsRank_separation (hp : 1 ≤ p) (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (w : GS H p) (horth : inner ℂ x (gsProj p (gsRank p hp x y - w) y) = 0) :
    1 ≤ ‖w‖ := by
  have hA : gsProj p (gsRank p hp x y) y = x := by
    rw [gsRank_proj p hp, rankOne_apply, inner_self_eq_norm_sq_to_K, hy]
    simp
  rw [map_sub, sub_apply, hA, inner_sub_right, sub_eq_zero] at horth
  have hinner := norm_inner_le_norm (𝕜 := ℂ) x (gsProj p w y)
  rw [← horth, inner_self_eq_norm_sq_to_K, hx] at hinner
  have hinner' : (1 : ℝ) ≤ ‖gsProj p w y‖ := by simpa using hinner
  exact hinner'.trans (by
    calc
      _ ≤ ‖gsProj p w‖ * ‖y‖ := (gsProj p w).le_opNorm y
      _ ≤ ‖w‖ := by rw [hy, mul_one]; exact gsProj_norm p w)

theorem infinite_not_fredholm_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : H →L[ℂ] H) (hH : ¬ FiniteDimensional ℂ H)
    (T : E →L[ℂ] E) (P : E →L[ℂ] (H →L[ℂ] H)) (R : H → H → E)
    (bound : ∀ (z : ℂ) (x y : H), ‖x‖ = 1 → ‖y‖ = 1 → ∀ {ε : ℝ},
      ‖(z • 1 - D) x‖ < ε → ‖(z • 1 - D).adjoint y‖ < ε → ‖T (R x y)‖ < 2 * ε)
    (sep : ∀ (x y : H), ‖x‖ = 1 → ‖y‖ = 1 → ∀ w : E,
      inner ℂ x (P (R x y - w) y) = 0 → 1 ≤ ‖w‖)
    (hk : FiniteDimensional ℂ T.ker) (hr : FiniteDimensional ℂ (E ⧸ T.range)) : False := by
  let : FiniteDimensional ℂ T.ker := hk
  let : FiniteDimensional ℂ (E ⧸ T.range) := hr
  obtain ⟨C,hC,hest⟩ := cofinite_range_estimate T
  obtain ⟨z,hz⟩ := essential_approx D hH
  let ε : ℝ := (4 * C)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨⟨y,hy,hyres⟩, happrox⟩ := hz ε hε
  let ev : T.ker →ₗ[ℂ] H := (ContinuousLinearMap.apply ℂ H y).toLinearMap.comp
    (P.toLinearMap.comp T.ker.subtype)
  let K := ev.range
  let : FiniteDimensional ℂ K := LinearMap.finiteDimensional_range ev
  obtain ⟨x,hxK,hx,hxres⟩ := happrox K
  have hres := bound z x y hx hy hxres hyres
  obtain ⟨w,hw,hwn⟩ := hest (R x y)
  have hsmall : ‖w‖ < 1 := by
    refine lt_of_le_of_lt hwn ((mul_lt_mul_of_pos_left hres hC).trans_le ?_)
    have he : C * (2 * ε) = 1 / 2 := by dsimp [ε]; field_simp; ring
    rw [he]
    norm_num
  have hker : R x y - w ∈ T.ker := by
    change T (R x y - w) = 0
    rw [map_sub, hw, sub_self]
  have hEy : P (R x y - w) y ∈ K := ⟨⟨R x y - w,hker⟩,rfl⟩
  have horth := (Submodule.mem_orthogonal' K x).mp hxK _ hEy
  exact (not_lt_of_ge (sep x y hx hy w horth)) hsmall

theorem fd_transfer {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (e : E ≃ₗ[ℂ] F) (T : E →ₗ[ℂ] E) (S : F →ₗ[ℂ] F)
    (hk : Submodule.map e.toLinearMap T.ker = S.ker)
    (hr : Submodule.map e.toLinearMap T.range = S.range)
    (h : FiniteDimensional ℂ S.ker ∧ FiniteDimensional ℂ (F ⧸ S.range)) :
      FiniteDimensional ℂ T.ker ∧ FiniteDimensional ℂ (E ⧸ T.range) := by
  let : FiniteDimensional ℂ S.ker := h.1
  let : FiniteDimensional ℂ (F ⧸ S.range) := h.2
  exact ⟨(LinearEquiv.ofSubmodules e _ _ hk).symm.finiteDimensional,
    (Submodule.Quotient.equiv _ _ e hr).symm.finiteDimensional⟩

theorem infinite_not_fredholm (hp : 1 ≤ p) (D : H →L[ℂ] H) (hH : ¬ FiniteDimensional ℂ H)
    (h : FiniteDimensional ℂ (schattenDer p hp D).ker ∧
      FiniteDimensional ℂ (schattenSub (H := H) p hp ⧸ (schattenDer p hp D).range)) : False := by
  have hf := fd_transfer (gsEquiv p hp) (gsDer p hp D).toLinearMap (schattenDer p hp D)
    (equiv_map_ker p hp D) (equiv_map_range p hp D) h
  exact infinite_not_fredholm_aux D hH (gsDer p hp D) (gsProj p) (gsRank p hp)
    (gsDer_rank_bound p hp D) (gsRank_separation p hp) hf.1 hf.2

end Derivation

end OMA.Aux_mo_160636

open OMA.Aux_mo_160636 in
theorem OMA.solution : type_of% @OMA.S_mo_160636.main := by
  intro H _ _ _ p hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  refine ⟨schattenSub p hp, schatten_mem p hp, fun D => ⟨schattenDer p hp D, ?_, ?_⟩⟩
  · intro A
    rw [schattenDer_val, comm_apply]
    rfl
  · constructor
    · intro h
      by_contra hn
      exact infinite_not_fredholm p hp D hn h
    · intro h
      let : FiniteDimensional ℂ H := h
      exact ⟨inferInstance, inferInstance⟩
