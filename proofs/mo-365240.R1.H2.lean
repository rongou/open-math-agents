import OMAReductions.R_mo_365240_R1
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecificLimits.Normed

-- Step mo-365240.R1.H2 of reduction mo-365240.R1.
-- The body below is the ACCEPTED root proof proofs/mo-365240.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_365240, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_mo_365240).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

open ZeroAtInfty Topology Filter
open OMA.S_mo_365240

namespace OMA.P_mo_365240

section BasicHelpers

variable {X : Type} [TopologicalSpace X]
variable {A : Type} [NonUnitalCStarAlgebra A]

private lemma norm_eval_le (f : C₀(X, A)) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm x

private lemma norm_le_of_forall {f : C₀(X, A)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : X, ‖f x‖ ≤ C) :
    ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr h

private lemma continuous_eval_c0 (x : X) : Continuous (fun f : C₀(X, A) => f x) := by
  refine Metric.continuous_iff.mpr fun f ε hε => ⟨ε, hε, fun g hfg => ?_⟩
  rw [dist_eq_norm] at hfg ⊢
  calc ‖g x - f x‖ = ‖(g - f) x‖ := rfl
    _ ≤ ‖g - f‖ := norm_eval_le (g - f) x
    _ < ε := hfg

private def mulBump (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)) : C₀(X, A) where
  toFun t := (φ t : ℂ) • g t
  continuous_toFun := (Complex.continuous_ofReal.comp φ.continuous).smul g.continuous
  zero_at_infty' := by
    have hmem : (tsupport φ)ᶜ ∈ cocompact X :=
      mem_cocompact.mpr ⟨tsupport φ, hφ, Set.Subset.rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with t ht
    have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp [h0]

@[simp]
private lemma mulBump_apply (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)) (t : X) :
    mulBump φ hφ g t = (φ t : ℂ) • g t := rfl

private def constBump (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (a : A) : C₀(X, A) where
  toFun t := (φ t : ℂ) • a
  continuous_toFun := (Complex.continuous_ofReal.comp φ.continuous).smul continuous_const
  zero_at_infty' := by
    have hmem : (tsupport φ)ᶜ ∈ cocompact X :=
      mem_cocompact.mpr ⟨tsupport φ, hφ, Set.Subset.rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with t ht
    have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp [h0]

@[simp]
private lemma constBump_apply (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (a : A) (t : X) :
    constBump φ hφ a t = (φ t : ℂ) • a := rfl

private lemma mulBump_mul_eq (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g r : C₀(X, A)) :
    mulBump φ hφ g * r = g * mulBump φ hφ r := by
  ext t
  change ((φ t : ℂ) • g t) * r t = g t * ((φ t : ℂ) • r t)
  rw [smul_mul_assoc, mul_smul_comm]

private lemma isCompact_norm_ge (f : C₀(X, A)) {r : ℝ} (hr : 0 < r) :
    IsCompact {x : X | r ≤ ‖f x‖} := by
  have hball : Metric.ball (0 : A) r ∈ 𝓝 (0 : A) := Metric.ball_mem_nhds 0 hr
  have hpre : f ⁻¹' Metric.ball (0 : A) r ∈ cocompact X := f.zero_at_infty' hball
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hpre
  have hsub : {x : X | r ≤ ‖f x‖} ⊆ K := by
    intro x hx
    by_contra hxK
    have hlt : dist (f x) 0 < r := hK_sub hxK
    rw [dist_zero_right] at hlt
    linarith [show r ≤ ‖f x‖ from hx]
  have hclosed : IsClosed {x : X | r ≤ ‖f x‖} :=
    isClosed_le continuous_const (continuous_norm.comp f.continuous)
  exact hK_comp.of_isClosed_subset hclosed hsub

end BasicHelpers

section Helpers

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
variable {A : Type} [NonUnitalCStarAlgebra A]

private lemma exists_bump_at (x : X) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ φ : C(X, ℝ), φ x = 1 ∧ (∀ t, t ∉ U → φ t = 0) ∧ HasCompactSupport φ ∧
      ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1 := by
  have hdisj : Disjoint ({x} : Set X) Uᶜ := by
    simp [hxU]
  obtain ⟨φ, h1, h0, hsupp, hIcc⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x)) hU.isClosed_compl hdisj
  exact ⟨φ, h1 (Set.mem_singleton x), fun t ht => h0 ht, hsupp, hIcc⟩

private lemma exists_eval_eq (x : X) (a : A) : ∃ f : C₀(X, A), f x = a := by
  obtain ⟨φ, h1, _, hsupp, _⟩ := exists_bump_at x isOpen_univ (Set.mem_univ x)
  refine ⟨constBump φ hsupp a, ?_⟩
  simp [h1]

private lemma sum_mem_ideal {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∈ I) : ∑ i ∈ s, f i ∈ I := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact I.zero_mem
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma telescoping_sum {m : ℕ} (a : Fin m → ℝ) :
    (∑ k : Fin m, (∏ j : Fin m with j.val < k.val, (1 - a j)) * a k) +
      ∏ j : Fin m, (1 - a j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast : ∀ k : Fin m,
        (∏ j : Fin (m + 1) with j.val < k.castSucc.val, (1 - a j)) =
          ∏ j : Fin m with j.val < k.val, (1 - a j.castSucc) := by
      intro k
      refine Finset.prod_bij (fun j hj => ⟨j.val, lt_trans (Finset.mem_filter.mp hj).2 k.is_lt⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.castSucc, by simp [hj], rfl⟩
      · intro j _; rfl
    have hlast : (∏ j : Fin (m + 1) with j.val < (Fin.last m).val, (1 - a j)) =
        ∏ j : Fin m, (1 - a j.castSucc) := by
      refine Finset.prod_bij (fun j _ => ⟨j.val, by simp_all⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      · intro j _
        exact ⟨j.castSucc, by simp [Fin.is_lt], rfl⟩
      · intro j _; rfl
    simp_rw [hcast, hlast]
    have hih := ih (fun j => a j.castSucc)
    linarith

/-! ### 1. Fiberwise representation of closed `C_c(X, ℝ)`-invariant ideals of `C₀(X, A)` -/

private def fiberIdeal (I : TwoSidedIdeal C₀(X, A)) (x : X) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | ∃ f : C₀(X, A), f ∈ I ∧ f x = a}
    ⟨0, I.zero_mem, rfl⟩
    (fun {a b} ⟨f, hf, hfx⟩ ⟨g, hg, hgx⟩ => ⟨f + g, I.add_mem hf hg, by simp [hfx, hgx]⟩)
    (fun {a} ⟨f, hf, hfx⟩ => ⟨-f, I.neg_mem hf, by simp [hfx]⟩)
    (fun {a b} ⟨g, hg, hgx⟩ => by
      obtain ⟨f, hfx⟩ := exists_eval_eq (X := X) x a
      exact ⟨f * g, I.mul_mem_left f g hg, by simp [hfx, hgx]⟩)
    (fun {a b} ⟨f, hf, hfx⟩ => by
      obtain ⟨g, hgx⟩ := exists_eval_eq (X := X) x b
      exact ⟨f * g, I.mul_mem_right f g hf, by simp [hfx, hgx]⟩)

private lemma mem_fiberIdeal_iff (I : TwoSidedIdeal C₀(X, A)) (x : X) (a : A) :
    a ∈ fiberIdeal I x ↔ ∃ f : C₀(X, A), f ∈ I ∧ f x = a :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

private lemma fiber_lift_bound (I : TwoSidedIdeal C₀(X, A))
    (hI_inv : ∀ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)),
      g ∈ I → mulBump φ hφ g ∈ I)
    (x : X) {b : A} (hb : b ∈ fiberIdeal I x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : C₀(X, A), h ∈ I ∧ h x = b ∧ ‖h‖ ≤ ‖b‖ + δ := by
  obtain ⟨g, hgI, hgx⟩ := (mem_fiberIdeal_iff I x b).mp hb
  let U : Set X := {t : X | ‖g t‖ < ‖b‖ + δ}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp g.continuous) continuous_const
  have hxU : x ∈ U := by
    change ‖g x‖ < ‖b‖ + δ
    rw [hgx]; linarith
  obtain ⟨φ, hφx, hφ0, hsupp, hIcc⟩ := exists_bump_at x hU hxU
  refine ⟨mulBump φ hsupp g, hI_inv φ hsupp g hgI, by simp [hφx, hgx], ?_⟩
  apply norm_le_of_forall (by linarith [norm_nonneg b])
  intro t
  simp only [mulBump_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h01 := hIcc t
  rw [abs_of_nonneg h01.1]
  by_cases ht : t ∈ U
  · have hlt : ‖g t‖ < ‖b‖ + δ := ht
    calc φ t * ‖g t‖ ≤ 1 * ‖g t‖ := mul_le_mul_of_nonneg_right h01.2 (norm_nonneg _)
      _ = ‖g t‖ := one_mul _
      _ ≤ ‖b‖ + δ := hlt.le
  · rw [hφ0 t ht, zero_mul]
    linarith [norm_nonneg b]

private lemma fiberIdeal_isClosed (I : TwoSidedIdeal C₀(X, A))
    (hI_closed : IsClosed (I : Set C₀(X, A)))
    (hI_inv : ∀ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)),
      g ∈ I → mulBump φ hφ g ∈ I)
    (x : X) : IsClosed (fiberIdeal I x : Set A) := by
  rw [← closure_subset_iff_isClosed]
  intro a ha
  have hex : ∀ n : ℕ, ∃ b : A, b ∈ fiberIdeal I x ∧ ‖a - b‖ < (2 : ℝ)⁻¹ ^ (n + 2) := by
    intro n
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 2) := pow_pos (by norm_num) _
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp ha _ hpos
    exact ⟨b, hb, by rwa [dist_eq_norm] at hdist⟩
  choose seq hseq_mem hseq_dist using hex
  have hstep_lift : ∀ n : ℕ, ∃ h : C₀(X, A),
      h ∈ I ∧ h x = seq (n + 1) - seq n ∧ ‖h‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    intro n
    have hmem : seq (n + 1) - seq n ∈ fiberIdeal I x := by
      rw [sub_eq_add_neg]
      exact (fiberIdeal I x).add_mem (hseq_mem (n + 1)) ((fiberIdeal I x).neg_mem (hseq_mem n))
    have hnorm : ‖seq (n + 1) - seq n‖ < (2 : ℝ)⁻¹ ^ (n + 1) := by
      have htri : ‖seq (n + 1) - seq n‖ ≤ ‖a - seq n‖ + ‖a - seq (n + 1)‖ := by
        have : seq (n + 1) - seq n = (a - seq n) - (a - seq (n + 1)) := by abel
        rw [this]
        exact norm_sub_le _ _
      have h1 := hseq_dist n
      have h2 := hseq_dist (n + 1)
      have hpow : (2 : ℝ)⁻¹ ^ (n + 2) + (2 : ℝ)⁻¹ ^ (n + 3) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := pow_nonneg (by norm_num) _
        have e1 : (2 : ℝ)⁻¹ ^ (n + 2) = (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ := pow_succ _ _
        have e2 : (2 : ℝ)⁻¹ ^ (n + 3) = (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
          rw [pow_succ, pow_succ]
        linarith
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := pow_pos (by norm_num) _
    obtain ⟨h, hhI, hhx, hhnorm⟩ := fiber_lift_bound I hI_inv x hmem hpos
    refine ⟨h, hhI, hhx, ?_⟩
    have hpow2 : (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n := by
      rw [pow_succ]; ring
    linarith
  choose hstep hhstepI hhstepx hhstep_norm using hstep_lift
  obtain ⟨h0, hh0I, hh0x⟩ := (mem_fiberIdeal_iff I x (seq 0)).mp (hseq_mem 0)
  have hsumm : Summable hstep := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ)⁻¹ ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hhstep_norm
  let F : C₀(X, A) := h0 + ∑' n : ℕ, hstep n
  have hFI : F ∈ I := by
    have hsumI : (∑' n : ℕ, hstep n) ∈ I := by
      have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, hstep n) atTop
          (𝓝 (∑' n : ℕ, hstep n)) := hsumm.hasSum.tendsto_sum_nat
      refine hI_closed.mem_of_tendsto htend (Eventually.of_forall fun N => ?_)
      exact sum_mem_ideal I (Finset.range N) hstep fun n _ => hhstepI n
    exact I.add_mem hh0I hsumI
  have hFx : F x = a := by
    have hpart : ∀ N : ℕ, (h0 + ∑ n ∈ Finset.range N, hstep n) x = seq N := by
      intro N
      induction N with
      | zero => simp [hh0x]
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        change (h0 + ∑ n ∈ Finset.range N, hstep n) x + hstep N x = seq (N + 1)
        rw [ih, hhstepx N]
        abel
    have htendF : Tendsto (fun N : ℕ => h0 + ∑ n ∈ Finset.range N, hstep n) atTop (𝓝 F) := by
      simpa [F] using (hsumm.hasSum.tendsto_sum_nat).const_add h0
    have htend1 : Tendsto seq atTop (𝓝 (F x)) := by
      have := (continuous_eval_c0 (X := X) (A := A) x).continuousAt.tendsto.comp htendF
      simpa [Function.comp_def, hpart] using this
    have htend2 : Tendsto seq atTop (𝓝 a) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      have hgeo : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 2)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeo) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_comm, dist_eq_norm]
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) _)] at hlt
      exact lt_trans (hseq_dist n) hlt
    exact tendsto_nhds_unique htend1 htend2
  exact (mem_fiberIdeal_iff I x a).mpr ⟨F, hFI, hFx⟩

private lemma mem_iff_forall_mem_fiber (I : TwoSidedIdeal C₀(X, A))
    (hI_closed : IsClosed (I : Set C₀(X, A)))
    (hI_inv : ∀ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)),
      g ∈ I → mulBump φ hφ g ∈ I)
    (f : C₀(X, A)) :
    f ∈ I ↔ ∀ x : X, f x ∈ fiberIdeal I x := by
  constructor
  · intro hf x
    exact (mem_fiberIdeal_iff I x (f x)).mpr ⟨f, hf, rfl⟩
  · intro hforall
    change f ∈ (I : Set C₀(X, A))
    rw [← hI_closed.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let K : Set X := {x : X | ε / 2 ≤ ‖f x‖}
    have hK_comp : IsCompact K := isCompact_norm_ge f (by linarith)
    have hcov : ∀ x ∈ K, ∃ (g : C₀(X, A)) (U V : Set X),
        g ∈ I ∧ IsOpen U ∧ IsCompact V ∧ V ⊆ U ∧ x ∈ interior V ∧
        ∀ t ∈ U, ‖f t - g t‖ < ε / 2 := by
      intro x _
      obtain ⟨g, hgI, hgx⟩ := (mem_fiberIdeal_iff I x (f x)).mp (hforall x)
      let U : Set X := {t : X | ‖f t - g t‖ < ε / 2}
      have hU : IsOpen U := isOpen_lt (continuous_norm.comp (f.continuous.sub g.continuous)) continuous_const
      have hxU : x ∈ U := by
        change ‖f x - g x‖ < ε / 2
        rw [hgx, sub_self, norm_zero]
        linarith
      obtain ⟨V, hV_comp, _, hxV, hVU⟩ :=
        exists_compact_closed_between (isCompact_singleton (x := x)) hU
          (Set.singleton_subset_iff.mpr hxU)
      exact ⟨g, U, V, hgI, hU, hV_comp, hVU, hxV (Set.mem_singleton x), fun t ht => ht⟩
    choose gOf UOf VOf hgOf hUOf hVOf hVUOf hxVOf hboundOf using fun x : K => hcov x.1 x.2
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K => interior (VOf x))
      (fun x => isOpen_interior) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxVOf ⟨x, hx⟩⟩)
    let e := s.equivFin
    let m := s.card
    let idx : Fin m → K := fun i => (e.symm i).1
    have hpsi : ∀ i : Fin m, ∃ ψ : C(X, ℝ),
        Set.EqOn ψ 1 (VOf (idx i)) ∧ Set.EqOn ψ 0 (UOf (idx i))ᶜ ∧
        HasCompactSupport ψ ∧ ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have hdisj : Disjoint (VOf (idx i)) (UOf (idx i))ᶜ :=
        Set.disjoint_compl_right_iff_subset.mpr (hVUOf (idx i))
      exact exists_continuous_one_zero_of_isCompact (hVOf (idx i)) (hUOf (idx i)).isClosed_compl hdisj
    choose ψ hψ1 hψ0 hψsupp hψIcc using hpsi
    let φ : Fin m → C(X, ℝ) := fun k =>
      ⟨fun t => (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t, by
        refine Continuous.mul ?_ (ψ k).continuous
        exact continuous_finsetProd _ fun j _ => continuous_const.sub (ψ j).continuous⟩
    have hφ_supp : ∀ k : Fin m, HasCompactSupport (φ k) := by
      intro k
      refine (hψsupp k).mono fun t ht => ?_
      simp only [Function.mem_support, ne_eq] at ht ⊢
      intro h0
      apply ht
      change (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t = 0
      rw [h0, mul_zero]
    have hφ_nonneg : ∀ (k : Fin m) (t : X), 0 ≤ φ k t := by
      intro k t
      apply mul_nonneg
      · exact Finset.prod_nonneg fun j _ => by linarith [(hψIcc j t).2]
      · exact (hψIcc k t).1
    let G : C₀(X, A) := ∑ k : Fin m, mulBump (φ k) (hφ_supp k) (gOf (idx k))
    have hGI : G ∈ I :=
      sum_mem_ideal I Finset.univ _ fun k _ => hI_inv (φ k) (hφ_supp k) (gOf (idx k)) (hgOf (idx k))
    refine ⟨G, hGI, ?_⟩
    rw [dist_eq_norm]
    have hle : ‖f - G‖ ≤ ε / 2 := by
      apply norm_le_of_forall (by linarith)
      intro t
      let r : ℝ := ∏ j : Fin m, (1 - ψ j t)
      have hr_nonneg : 0 ≤ r := Finset.prod_nonneg fun j _ => by linarith [(hψIcc j t).2]
      have htel : (∑ k : Fin m, φ k t) + r = 1 := telescoping_sum (fun j => ψ j t)
      have htelC : ((∑ k : Fin m, (φ k t : ℂ)) + (r : ℂ)) = 1 := by
        exact_mod_cast htel
      have hdecomp : (f - G) t = (r : ℂ) • f t + ∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t) := by
        have hGt : G t = ∑ k : Fin m, (φ k t : ℂ) • gOf (idx k) t := by
          let ev : C₀(X, A) →+ A := AddMonoidHom.mk' (fun h => h t) (fun _ _ => rfl)
          exact map_sum ev (fun k : Fin m => mulBump (φ k) (hφ_supp k) (gOf (idx k))) Finset.univ
        change f t - G t = _
        rw [hGt]
        have h1 : f t = ((∑ k : Fin m, (φ k t : ℂ)) + (r : ℂ)) • f t := by
          rw [htelC, one_smul]
        conv_lhs => rw [h1]
        rw [add_smul, Finset.sum_smul]
        simp_rw [smul_sub, Finset.sum_sub_distrib]
        abel
      rw [hdecomp]
      have hterm_le : ∀ k : Fin m, ‖(φ k t : ℂ) • (f t - gOf (idx k) t)‖ ≤ φ k t * (ε / 2) := by
        intro k
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg k t)]
        by_cases htU : t ∈ UOf (idx k)
        · exact mul_le_mul_of_nonneg_left (hboundOf (idx k) t htU).le (hφ_nonneg k t)
        · have hψ0t : ψ k t = 0 := hψ0 k htU
          have hφ0t : φ k t = 0 := by
            change (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t = 0
            rw [hψ0t, mul_zero]
          rw [hφ0t, zero_mul, zero_mul]
      have hr_le : ‖(r : ℂ) • f t‖ ≤ r * (ε / 2) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
        by_cases htK : t ∈ K
        · have hmemU := hs htK
          simp only [Set.mem_iUnion] at hmemU
          rcases hmemU with ⟨x, hxs, htx⟩
          let k0 : Fin m := e ⟨x, hxs⟩
          have hidx : idx k0 = x := by simp [idx, k0]
          have htV : t ∈ VOf (idx k0) := by
            rw [hidx]; exact interior_subset htx
          have hψ1t : ψ k0 t = 1 := hψ1 k0 htV
          have hr0 : r = 0 := Finset.prod_eq_zero (Finset.mem_univ k0) (by rw [hψ1t, sub_self])
          rw [hr0, zero_mul, zero_mul]
        · have hlt : ‖f t‖ < ε / 2 := not_le.mp htK
          exact mul_le_mul_of_nonneg_left hlt.le hr_nonneg
      calc ‖(r : ℂ) • f t + ∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t)‖
          ≤ ‖(r : ℂ) • f t‖ + ‖∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t)‖ := norm_add_le _ _
        _ ≤ r * (ε / 2) + ∑ k : Fin m, ‖(φ k t : ℂ) • (f t - gOf (idx k) t)‖ :=
            add_le_add hr_le (norm_sum_le _ _)
        _ ≤ r * (ε / 2) + ∑ k : Fin m, φ k t * (ε / 2) :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ => hterm_le k)
        _ = ((∑ k : Fin m, φ k t) + r) * (ε / 2) := by rw [← Finset.sum_mul]; ring
        _ = ε / 2 := by rw [htel, one_mul]
    linarith

/-! ### 2. Primitive ideals of `C₀(X, A)` -/

private lemma primitive_subset_left {R : Type*} [NonUnitalRing R] {P : TwoSidedIdeal R}
    {L : Set R} (hL : IsModularMaximalLeftIdeal L) (hPL : ∀ a : R, a ∈ P ↔ ∀ r : R, a * r ∈ L)
    {p : R} (hp : p ∈ P) : p ∈ L := by
  obtain ⟨hL_ideal, _, ⟨u, hu⟩, _⟩ := hL
  have h1 : p - p * u ∈ L := hu p
  have h2 : p * u ∈ L := (hPL p).mp hp u
  have heq : p = (p - p * u) + p * u := by abel
  rw [heq]
  exact hL_ideal.2.1 _ _ h1 h2

private lemma primitive_ne_top {R : Type*} [NonUnitalRing R] {P : TwoSidedIdeal R}
    (hP : IsPrimitiveIdeal P) : P ≠ ⊤ := by
  intro htop
  obtain ⟨L, hL, hPL⟩ := hP
  apply hL.2.1
  ext x
  simp only [Set.mem_univ, iff_true]
  exact primitive_subset_left hL hPL (by rw [htop]; trivial)

omit [LocallyCompactSpace X] [T2Space X] in
private lemma primitive_mulBump {P : TwoSidedIdeal C₀(X, A)} (hP : IsPrimitiveIdeal P)
    (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)) (hg : g ∈ P) :
    mulBump φ hφ g ∈ P := by
  obtain ⟨L, _, hPL⟩ := hP
  rw [hPL]
  intro r
  rw [mulBump_mul_eq]
  exact (hPL g).mp hg (mulBump φ hφ r)

private lemma primitive_isPrime {R : Type*} [NonUnitalRing R] {P : TwoSidedIdeal R}
    (hP : IsPrimitiveIdeal P) (I₁ I₂ : TwoSidedIdeal R)
    (hprod : ∀ a ∈ I₁, ∀ b ∈ I₂, a * b ∈ P) :
    (∀ a ∈ I₁, a ∈ P) ∨ (∀ b ∈ I₂, b ∈ P) := by
  by_cases h2 : ∀ b ∈ I₂, b ∈ P
  · exact Or.inr h2
  · left
    obtain ⟨L, hL, hPL⟩ := hP
    push Not at h2
    obtain ⟨b0, hb0I2, hb0nP⟩ := h2
    have hb0L : ∃ r0 : R, b0 * r0 ∉ L := by
      by_contra h
      push Not at h
      exact hb0nP ((hPL b0).mpr h)
    obtain ⟨r0, hr0⟩ := hb0L
    let L' : Set R := {z : R | ∃ x ∈ L, ∃ y ∈ I₂, z = x + y}
    have hL'_ideal : IsLeftIdeal L' := by
      refine ⟨⟨0, hL.1.1, 0, I₂.zero_mem, by simp⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨x1, hx1, y1, hy1, rfl⟩ ⟨x2, hx2, y2, hy2, rfl⟩
        exact ⟨x1 + x2, hL.1.2.1 _ _ hx1 hx2, y1 + y2, I₂.add_mem hy1 hy2, by abel⟩
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        exact ⟨-x, hL.1.2.2.1 _ hx, -y, I₂.neg_mem hy, by abel⟩
      · rintro r _ ⟨x, hx, y, hy, rfl⟩
        exact ⟨r * x, hL.1.2.2.2 r x hx, r * y, I₂.mul_mem_left r y hy, mul_add r x y⟩
    have hLL' : L ⊆ L' := fun x hx => ⟨x, hx, 0, I₂.zero_mem, by simp⟩
    have hL'_ne : L' ≠ L := by
      intro heq
      have hmem : b0 * r0 ∈ L' := ⟨0, hL.1.1, b0 * r0, I₂.mul_mem_right b0 r0 hb0I2, by simp⟩
      rw [heq] at hmem
      exact hr0 hmem
    have hL'_univ : L' = Set.univ := (hL.2.2.2 L' hL'_ideal hLL').resolve_left hL'_ne
    intro a haI1
    rw [hPL]
    intro r
    have hr : r ∈ L' := by rw [hL'_univ]; trivial
    rcases hr with ⟨x, hxL, y, hyI2, rfl⟩
    rw [mul_add]
    exact hL.1.2.1 _ _ (hL.1.2.2.2 a x hxL) (primitive_subset_left hL hPL (hprod a haI1 y hyI2))

private lemma primitive_forward (P : TwoSidedIdeal C₀(X, A))
    (hP_closed : IsClosed (P : Set C₀(X, A))) (hP_prim : IsPrimitiveIdeal P) :
    ∃ (x : X) (Q : TwoSidedIdeal A),
      IsClosed (Q : Set A) ∧ IsPrimitiveIdeal Q ∧
      (∀ f : C₀(X, A), f ∈ P ↔ f x ∈ Q) ∧
      (∀ (x' : X) (Q' : TwoSidedIdeal A),
        IsClosed (Q' : Set A) → IsPrimitiveIdeal Q' →
        (∀ f : C₀(X, A), f ∈ P ↔ f x' ∈ Q') → x' = x ∧ Q' = Q) := by
  have hP_inv := primitive_mulBump hP_prim
  have hfib := mem_iff_forall_mem_fiber P hP_closed hP_inv
  have hex_x : ∃ x : X, fiberIdeal P x ≠ ⊤ := by
    by_contra h
    push Not at h
    apply primitive_ne_top hP_prim
    apply le_antisymm le_top
    intro f _
    rw [hfib]
    intro x
    rw [h x]
    trivial
  obtain ⟨x0, hx0⟩ := hex_x
  have huniq_fiber : ∀ x : X, fiberIdeal P x ≠ ⊤ → x = x0 := by
    intro x1 hx1
    by_contra hne
    obtain ⟨U1, U2, hU1, hU2, hx1U1, hx0U2, hdisj⟩ := t2_separation hne
    let J1 : TwoSidedIdeal C₀(X, A) :=
      TwoSidedIdeal.mk' {f : C₀(X, A) | ∀ t, t ∉ U1 → f t = 0}
        (fun _ _ => rfl)
        (fun {f g} hf hg t ht => by simp [hf t ht, hg t ht])
        (fun {f} hf t ht => by simp [hf t ht])
        (fun {f g} hg t ht => by simp [hg t ht])
        (fun {f g} hf t ht => by simp [hf t ht])
    let J2 : TwoSidedIdeal C₀(X, A) :=
      TwoSidedIdeal.mk' {f : C₀(X, A) | ∀ t, t ∉ U2 → f t = 0}
        (fun _ _ => rfl)
        (fun {f g} hf hg t ht => by simp [hf t ht, hg t ht])
        (fun {f} hf t ht => by simp [hf t ht])
        (fun {f g} hg t ht => by simp [hg t ht])
        (fun {f g} hf t ht => by simp [hf t ht])
    have hprod : ∀ f ∈ J1, ∀ g ∈ J2, f * g ∈ P := by
      intro f hf g hg
      have hf' : ∀ t, t ∉ U1 → f t = 0 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f).mp hf
      have hg' : ∀ t, t ∉ U2 → g t = 0 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ g).mp hg
      have h0 : f * g = 0 := by
        ext t
        by_cases ht1 : t ∈ U1
        · have ht2 : t ∉ U2 := Set.disjoint_left.mp hdisj ht1
          simp [hg' t ht2]
        · simp [hf' t ht1]
      rw [h0]
      exact P.zero_mem
    have hJ1_not : ¬ (∀ f ∈ J1, f ∈ P) := by
      intro hsub
      apply hx1
      apply le_antisymm le_top
      intro a _
      obtain ⟨φ, h1, h0, hsupp, _⟩ := exists_bump_at x1 hU1 hx1U1
      have hmemJ1 : constBump φ hsupp a ∈ J1 :=
        (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun t ht => by simp [h0 t ht]
      have hmemP := hsub _ hmemJ1
      exact (mem_fiberIdeal_iff P x1 a).mpr ⟨constBump φ hsupp a, hmemP, by simp [h1]⟩
    have hJ2_not : ¬ (∀ g ∈ J2, g ∈ P) := by
      intro hsub
      apply hx0
      apply le_antisymm le_top
      intro a _
      obtain ⟨φ, h1, h0, hsupp, _⟩ := exists_bump_at x0 hU2 hx0U2
      have hmemJ2 : constBump φ hsupp a ∈ J2 :=
        (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun t ht => by simp [h0 t ht]
      have hmemP := hsub _ hmemJ2
      exact (mem_fiberIdeal_iff P x0 a).mpr ⟨constBump φ hsupp a, hmemP, by simp [h1]⟩
    rcases primitive_isPrime hP_prim J1 J2 hprod with h1 | h2
    · exact hJ1_not h1
    · exact hJ2_not h2
  let Q : TwoSidedIdeal A := fiberIdeal P x0
  have hP_iff : ∀ f : C₀(X, A), f ∈ P ↔ f x0 ∈ Q := by
    intro f
    rw [hfib]
    constructor
    · intro h; exact h x0
    · intro h x
      by_cases hx : x = x0
      · subst hx; exact h
      · have htop : fiberIdeal P x = ⊤ := by
          by_contra hne
          exact hx (huniq_fiber x hne)
        rw [htop]; trivial
  have hQ_closed : IsClosed (Q : Set A) := fiberIdeal_isClosed P hP_closed hP_inv x0
  have hQ_prim : IsPrimitiveIdeal Q := by
    obtain ⟨L, hL, hPL⟩ := hP_prim
    let L0 : Set A := {a : A | ∃ f : C₀(X, A), f ∈ L ∧ f x0 = a}
    have hkerL : ∀ f : C₀(X, A), f x0 = 0 → f ∈ L := by
      intro f hf0
      have hfP : f ∈ P := (hP_iff f).mpr (by rw [hf0]; exact Q.zero_mem)
      exact primitive_subset_left hL hPL hfP
    have hL_iff : ∀ f : C₀(X, A), f ∈ L ↔ f x0 ∈ L0 := by
      intro f
      constructor
      · intro hf; exact ⟨f, hf, rfl⟩
      · rintro ⟨g, hgL, hgx⟩
        have hdiff : f - g ∈ L := hkerL (f - g) (by simp [hgx])
        have heq : f = (f - g) + g := by abel
        rw [heq]
        exact hL.1.2.1 _ _ hdiff hgL
    have hL0_ideal : IsLeftIdeal L0 := by
      refine ⟨⟨0, hL.1.1, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f + g, hL.1.2.1 _ _ hf hg, rfl⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact ⟨-f, hL.1.2.2.1 _ hf, rfl⟩
      · rintro a _ ⟨g, hg, rfl⟩
        obtain ⟨f, hfx⟩ := exists_eval_eq (X := X) x0 a
        exact ⟨f * g, hL.1.2.2.2 f g hg, by simp [hfx]⟩
    have hL0_ne : L0 ≠ Set.univ := by
      intro huniv
      apply hL.2.1
      ext f
      simp only [Set.mem_univ, iff_true]
      rw [hL_iff, huniv]
      trivial
    have hL0_mod : ∃ u0 : A, ∀ a : A, a - a * u0 ∈ L0 := by
      obtain ⟨u, hu⟩ := hL.2.2.1
      refine ⟨u x0, fun a => ?_⟩
      obtain ⟨f, hfx⟩ := exists_eval_eq (X := X) x0 a
      exact ⟨f - f * u, hu f, by simp [hfx]⟩
    have hL0_max : ∀ L0' : Set A, IsLeftIdeal L0' → L0 ⊆ L0' → L0' = L0 ∨ L0' = Set.univ := by
      intro L0' hL0' hsub
      let L' : Set C₀(X, A) := {f : C₀(X, A) | f x0 ∈ L0'}
      have hL'_ideal : IsLeftIdeal L' := by
        refine ⟨hL0'.1, fun f g hf hg => hL0'.2.1 _ _ hf hg,
          fun f hf => hL0'.2.2.1 _ hf, fun r f hf => hL0'.2.2.2 (r x0) (f x0) hf⟩
      have hLL' : L ⊆ L' := fun f hf => hsub ((hL_iff f).mp hf)
      rcases hL.2.2.2 L' hL'_ideal hLL' with heq | huniv
      · left
        ext a
        obtain ⟨f, rfl⟩ := exists_eval_eq (X := X) x0 a
        have : f ∈ L' ↔ f ∈ L := by rw [heq]
        simpa [L', hL_iff] using this
      · right
        ext a
        simp only [Set.mem_univ, iff_true]
        obtain ⟨f, rfl⟩ := exists_eval_eq (X := X) x0 a
        have : f ∈ L' := by rw [huniv]; trivial
        exact this
    refine ⟨L0, ⟨hL0_ideal, hL0_ne, hL0_mod, hL0_max⟩, fun a => ?_⟩
    obtain ⟨f, rfl⟩ := exists_eval_eq (X := X) x0 a
    rw [← hP_iff f, hPL f]
    constructor
    · intro h b
      obtain ⟨r, rfl⟩ := exists_eval_eq (X := X) x0 b
      exact (hL_iff (f * r)).mp (h r)
    · intro h r
      exact (hL_iff (f * r)).mpr (h (r x0))
  refine ⟨x0, Q, hQ_closed, hQ_prim, hP_iff, ?_⟩
  intro x' Q' _ hQ'_prim hP_iff'
  have hfib_eq : fiberIdeal P x' = Q' := by
    apply le_antisymm
    · intro a ha
      obtain ⟨f, hfP, rfl⟩ := (mem_fiberIdeal_iff P x' a).mp ha
      exact (hP_iff' f).mp hfP
    · intro a ha
      obtain ⟨f, rfl⟩ := exists_eval_eq (X := X) x' a
      exact (mem_fiberIdeal_iff P x' (f x')).mpr ⟨f, (hP_iff' f).mpr ha, rfl⟩
  have hx'_eq : x' = x0 := by
    apply huniq_fiber
    rw [hfib_eq]
    exact primitive_ne_top hQ'_prim
  refine ⟨hx'_eq, ?_⟩
  rw [← hfib_eq, hx'_eq]

private lemma primitive_backward (P : TwoSidedIdeal C₀(X, A))
    (x0 : X) (Q : TwoSidedIdeal A)
    (hQ_closed : IsClosed (Q : Set A)) (hQ_prim : IsPrimitiveIdeal Q)
    (hP_iff : ∀ f : C₀(X, A), f ∈ P ↔ f x0 ∈ Q) :
    IsClosed (P : Set C₀(X, A)) ∧ IsPrimitiveIdeal P := by
  constructor
  · have heq : (P : Set C₀(X, A)) = (fun f : C₀(X, A) => f x0) ⁻¹' (Q : Set A) := by
      ext f; exact hP_iff f
    rw [heq]
    exact hQ_closed.preimage (continuous_eval_c0 x0)
  · obtain ⟨L0, hL0, hQL0⟩ := hQ_prim
    let L : Set C₀(X, A) := {f : C₀(X, A) | f x0 ∈ L0}
    have hL_ideal : IsLeftIdeal L :=
      ⟨hL0.1.1, fun f g hf hg => hL0.1.2.1 _ _ hf hg,
        fun f hf => hL0.1.2.2.1 _ hf, fun r f hf => hL0.1.2.2.2 (r x0) (f x0) hf⟩
    have hL_ne : L ≠ Set.univ := by
      intro huniv
      apply hL0.2.1
      ext a
      simp only [Set.mem_univ, iff_true]
      obtain ⟨f, rfl⟩ := exists_eval_eq (X := X) x0 a
      have : f ∈ L := by rw [huniv]; trivial
      exact this
    have hL_mod : ∃ u : C₀(X, A), ∀ r : C₀(X, A), r - r * u ∈ L := by
      obtain ⟨u0, hu0⟩ := hL0.2.2.1
      obtain ⟨u, hux0⟩ := exists_eval_eq (X := X) x0 u0
      refine ⟨u, fun r => ?_⟩
      change (r - r * u) x0 ∈ L0
      simp only [ZeroAtInftyContinuousMap.coe_sub, ZeroAtInftyContinuousMap.coe_mul,
        Pi.sub_apply, Pi.mul_apply, hux0]
      exact hu0 (r x0)
    have hL_max : ∀ L' : Set C₀(X, A), IsLeftIdeal L' → L ⊆ L' → L' = L ∨ L' = Set.univ := by
      intro L' hL' hsub
      let L0' : Set A := {a : A | ∃ f : C₀(X, A), f ∈ L' ∧ f x0 = a}
      have hkerL' : ∀ f : C₀(X, A), f x0 = 0 → f ∈ L' := by
        intro f hf0
        exact hsub (show f x0 ∈ L0 by rw [hf0]; exact hL0.1.1)
      have hL'_iff : ∀ f : C₀(X, A), f ∈ L' ↔ f x0 ∈ L0' := by
        intro f
        constructor
        · intro hf; exact ⟨f, hf, rfl⟩
        · rintro ⟨g, hgL', hgx⟩
          have hdiff : f - g ∈ L' := hkerL' (f - g) (by simp [hgx])
          have heq : f = (f - g) + g := by abel
          rw [heq]
          exact hL'.2.1 _ _ hdiff hgL'
      have hL0'_ideal : IsLeftIdeal L0' := by
        refine ⟨⟨0, hL'.1, rfl⟩, ?_, ?_, ?_⟩
        · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
          exact ⟨f + g, hL'.2.1 _ _ hf hg, rfl⟩
        · rintro _ ⟨f, hf, rfl⟩
          exact ⟨-f, hL'.2.2.1 _ hf, rfl⟩
        · rintro a _ ⟨g, hg, rfl⟩
          obtain ⟨f, hfx⟩ := exists_eval_eq (X := X) x0 a
          exact ⟨f * g, hL'.2.2.2 f g hg, by simp [hfx]⟩
      have hL0_sub : L0 ⊆ L0' := by
        intro a ha
        obtain ⟨f, rfl⟩ := exists_eval_eq (X := X) x0 a
        exact ⟨f, hsub ha, rfl⟩
      rcases hL0.2.2.2 L0' hL0'_ideal hL0_sub with heq | huniv
      · left
        ext f
        rw [hL'_iff, heq]; rfl
      · right
        ext f
        simp only [Set.mem_univ, iff_true]
        rw [hL'_iff, huniv]; trivial
    refine ⟨L, ⟨hL_ideal, hL_ne, hL_mod, hL_max⟩, fun f => ?_⟩
    rw [hP_iff f, hQL0 (f x0)]
    constructor
    · intro h r
      exact h (r x0)
    · intro h b
      obtain ⟨r, rfl⟩ := exists_eval_eq (X := X) x0 b
      exact h r

/-! ### 3. Structure of closed modular ideals of `C₀(X, A)` -/

private def powSucc (v : A) : ℕ → A
  | 0 => v
  | k + 1 => powSucc v k * v

private lemma norm_powSucc_le (v : A) : ∀ k : ℕ, ‖powSucc v k‖ ≤ ‖v‖ ^ (k + 1)
  | 0 => by simp [powSucc]
  | k + 1 => by
    calc ‖powSucc v (k + 1)‖ = ‖powSucc v k * v‖ := rfl
      _ ≤ ‖powSucc v k‖ * ‖v‖ := norm_mul_le _ _
      _ ≤ ‖v‖ ^ (k + 1) * ‖v‖ := mul_le_mul_of_nonneg_right (norm_powSucc_le v k) (norm_nonneg v)
      _ = ‖v‖ ^ (k + 2) := (pow_succ ‖v‖ (k + 1)).symm

private lemma modular_eq_top_of_norm_lt_one (J : TwoSidedIdeal A) {v : A}
    (hv : ∀ a : A, a - a * v ∈ J ∧ a - v * a ∈ J) (hnorm : ‖v‖ < 1) : J = ⊤ := by
  have hsumm : Summable (powSucc v) := by
    have hgeo : Summable (fun k : ℕ => ‖v‖ ^ (k + 1)) :=
      (summable_geometric_of_lt_one (norm_nonneg v) hnorm).comp_injective Nat.succ_injective
    exact Summable.of_norm_bounded hgeo (norm_powSucc_le v)
  let s : A := ∑' k : ℕ, powSucc v k
  have hsv : s * v = ∑' k : ℕ, powSucc v (k + 1) := by
    simpa [s, powSucc] using (hsumm.tsum_mul_right v).symm
  have hsplit : s = v + ∑' k : ℕ, powSucc v (k + 1) := hsumm.tsum_eq_zero_add
  have hs_eq : s - s * v = v := by
    rw [hsv, hsplit, add_sub_cancel_right]
  apply le_antisymm le_top
  intro a _
  let b : A := a + a * s
  have hbJ : b - b * v ∈ J := (hv b).1
  have hba : b - b * v = a := by
    calc b - b * v = (a + a * s) - (a * v + a * (s * v)) := by
          simp only [b, add_mul, mul_assoc]
      _ = a + a * (s - s * v) - a * v := by
          rw [mul_sub]; abel
      _ = a + a * v - a * v := by rw [hs_eq]
      _ = a := add_sub_cancel_right a (a * v)
  rwa [hba] at hbJ

omit [LocallyCompactSpace X] [T2Space X] in
private lemma modular_mulBump {I : TwoSidedIdeal C₀(X, A)} (hI_mod : IsModularIdeal I)
    (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)) (hg : g ∈ I) :
    mulBump φ hφ g ∈ I := by
  obtain ⟨u, hu⟩ := hI_mod
  have h1 : mulBump φ hφ g - mulBump φ hφ g * u ∈ I := (hu (mulBump φ hφ g)).1
  have h2 : mulBump φ hφ g * u ∈ I := by
    rw [mulBump_mul_eq]
    exact I.mul_mem_right g (mulBump φ hφ u) hg
  have heq : mulBump φ hφ g = (mulBump φ hφ g - mulBump φ hφ g * u) + mulBump φ hφ g * u := by
    abel
  rw [heq]
  exact I.add_mem h1 h2

private lemma modular_structure (I : TwoSidedIdeal C₀(X, A))
    (hI_closed : IsClosed (I : Set C₀(X, A))) (hI_mod : IsModularIdeal I) :
    ∃ (K : Set X) (Iseq : X → TwoSidedIdeal A),
      IsCompact K ∧
      (∀ x ∈ K, IsClosed (Iseq x : Set A) ∧ IsModularIdeal (Iseq x) ∧ Iseq x ≠ ⊤) ∧
      ∀ f : C₀(X, A), f ∈ I ↔ ∀ x ∈ K, f x ∈ Iseq x := by
  have hI_inv := modular_mulBump hI_mod
  have hfib := mem_iff_forall_mem_fiber I hI_closed hI_inv
  obtain ⟨u, hu⟩ := hI_mod
  have hfib_mod : ∀ (u' : C₀(X, A)),
      (∀ f : C₀(X, A), f - f * u' ∈ I ∧ f - u' * f ∈ I) →
      ∀ (x : X) (a : A), a - a * u' x ∈ fiberIdeal I x ∧ a - u' x * a ∈ fiberIdeal I x := by
    intro u' hu' x a
    obtain ⟨f, rfl⟩ := exists_eval_eq (X := X) x a
    constructor
    · exact (mem_fiberIdeal_iff I x _).mpr ⟨f - f * u', (hu' f).1, rfl⟩
    · exact (mem_fiberIdeal_iff I x _).mpr ⟨f - u' * f, (hu' f).2, rfl⟩
  let K : Set X := {x : X | fiberIdeal I x ≠ ⊤}
  have hK_sub : K ⊆ {x : X | 1 ≤ ‖u x‖} := by
    intro x hx
    by_contra hlt
    have hlt' : ‖u x‖ < 1 := not_le.mp hlt
    exact hx (modular_eq_top_of_norm_lt_one (fiberIdeal I x) (hfib_mod u hu x) hlt')
  have hK_closed : IsClosed K := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr fun x0 hx0 => ?_
    have hx0_top : fiberIdeal I x0 = ⊤ := by
      simpa [K] using hx0
    have hu0 : u x0 ∈ fiberIdeal I x0 := by rw [hx0_top]; trivial
    obtain ⟨f, hfI, hfx0⟩ := (mem_fiberIdeal_iff I x0 (u x0)).mp hu0
    let u' : C₀(X, A) := u - f
    have hu'_mod : ∀ g : C₀(X, A), g - g * u' ∈ I ∧ g - u' * g ∈ I := by
      intro g
      constructor
      · have heq : g - g * u' = (g - g * u) + g * f := by
          simp only [u', mul_sub]; abel
        rw [heq]
        exact I.add_mem (hu g).1 (I.mul_mem_left g f hfI)
      · have heq : g - u' * g = (g - u * g) + f * g := by
          simp only [u', sub_mul]; abel
        rw [heq]
        exact I.add_mem (hu g).2 (I.mul_mem_right f g hfI)
    let U : Set X := {x : X | ‖u' x‖ < 1}
    refine ⟨U, ?_, isOpen_lt (continuous_norm.comp u'.continuous) continuous_const, ?_⟩
    · intro x hxU
      change ¬ (fiberIdeal I x ≠ ⊤)
      push Not
      exact modular_eq_top_of_norm_lt_one (fiberIdeal I x) (hfib_mod u' hu'_mod x) hxU
    · change ‖u' x0‖ < 1
      have h0 : u' x0 = 0 := by simp [u', hfx0]
      rw [h0, norm_zero]
      exact zero_lt_one
  have hK_comp : IsCompact K := (isCompact_norm_ge u zero_lt_one).of_isClosed_subset hK_closed hK_sub
  refine ⟨K, fiberIdeal I, hK_comp, ?_, ?_⟩
  · intro x hx
    exact ⟨fiberIdeal_isClosed I hI_closed hI_inv x, ⟨u x, hfib_mod u hu x⟩, hx⟩
  · intro f
    rw [hfib]
    constructor
    · intro h x _; exact h x
    · intro h x
      by_cases hx : x ∈ K
      · exact h x hx
      · have htop : fiberIdeal I x = ⊤ := by simpa [K] using hx
        rw [htop]; trivial

end Helpers

end OMA.P_mo_365240

theorem oma_root_main_mo_365240 : type_of% @OMA.S_mo_365240.main := by
  intro X _ _ _ A _
  refine ⟨fun P => ⟨fun ⟨hc, hp⟩ => OMA.P_mo_365240.primitive_forward P hc hp, ?_⟩,
    fun I hc hm => OMA.P_mo_365240.modular_structure I hc hm⟩
  rintro ⟨x, Q, hQc, hQp, hiff, _⟩
  exact OMA.P_mo_365240.primitive_backward P x Q hQc hQp hiff

theorem OMA.solution : OMA.R_mo_365240_R1.H2 := by
  intro X _ _ _ _ A _ ⟨e⟩ I hI
  have hu (a : A) : e.symm 1 * a = a := by
    apply e.injective
    simp
  have hinv : ∀ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)),
      g ∈ I → OMA.P_mo_365240.mulBump φ hφ g ∈ I := by
    intro φ hφ g hg
    have heq : OMA.P_mo_365240.mulBump φ hφ g =
        OMA.P_mo_365240.constBump φ hφ (e.symm 1) * g := by
      ext t
      rw [ZeroAtInftyContinuousMap.mul_apply, OMA.P_mo_365240.mulBump_apply,
        OMA.P_mo_365240.constBump_apply, smul_mul_assoc, hu]
    rw [heq]
    exact I.mul_mem_left _ _ hg
  refine ⟨fun x => OMA.P_mo_365240.fiberIdeal I x, fun x => ?_,
    fun f => OMA.P_mo_365240.mem_iff_forall_mem_fiber I hI hinv f⟩
  have hc := OMA.P_mo_365240.fiberIdeal_isClosed I hI hinv x
  have hset : (OMA.P_mo_365240.fiberIdeal I x : Set A) =
      (fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨f, hf, hfx⟩ := (OMA.P_mo_365240.mem_fiberIdeal_iff I x a).mp ha
      exact ⟨f, hf, hfx⟩
    · rintro ⟨f, hf, hfx⟩
      exact (OMA.P_mo_365240.mem_fiberIdeal_iff I x a).mpr ⟨f, hf, hfx⟩
  rw [← hset]
  exact hc.closure_eq.symm
