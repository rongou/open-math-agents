import OMAStatements.S_mo_354045
import Mathlib

/- Counterexample: a(x) = g(x) g(1-x) with g = expNegInvGlue (flat at 0). Its shift
   b(x) = g(x - t) g(1-x) agrees with a off [-2,2], is C^p-close to a on [-2,2] for small t > 0
   (joint smoothness in (t, x) plus compactness), has a larger kernel, and the kernel of b
   contains g(x) g(t - x), which is not in the kernel of a. -/
namespace OMA.W354045

open scoped ContDiff Topology
open Filter Set

noncomputable def F (η x : ℝ) : ℝ := expNegInvGlue (x - η) * expNegInvGlue (1 - x)

theorem g_smooth : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff

theorem F_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ => F q.1 q.2) :=
  (g_smooth.comp (contDiff_snd.sub contDiff_fst)).mul (g_smooth.comp (contDiff_const.sub contDiff_snd))

theorem itd : ∀ (j : ℕ) (H : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (fun q : ℝ × ℝ => H q.1 q.2) →
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => iteratedDeriv j (H q.1) q.2) := by
  intro j
  induction j with
  | zero =>
    intro H hH
    simpa using hH
  | succ j ih =>
    intro H hH
    simp_rw [iteratedDeriv_succ']
    apply ih (fun η x => deriv (H η) x)
    have hf : ContDiff ℝ ∞ (Function.uncurry fun (q : ℝ × ℝ) (y : ℝ) => H q.1 y) :=
      hH.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have h1 := ContDiff.fderiv (𝕜 := ℝ) hf (contDiff_snd (E := ℝ) (F := ℝ)) (n := ∞) (m := ∞)
      (by exact_mod_cast le_top)
    exact h1.clm_apply contDiff_const

theorem F_ker (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    (fun x => expNegInvGlue x * expNegInvGlue (η - x)) ∈ OMA.S_mo_354045.sectionKernel (F η) ∧
    (fun x => expNegInvGlue x * expNegInvGlue (η - x)) ∉ OMA.S_mo_354045.sectionKernel (F 0) := by
  refine ⟨⟨g_smooth.mul (g_smooth.comp (contDiff_const.sub contDiff_id)), ?_⟩, ?_⟩
  · intro x
    simp only [F]
    rcases le_or_gt x η with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos (by linarith : x - η ≤ 0)]; ring
    · rw [expNegInvGlue.zero_of_nonpos (by linarith : η - x ≤ 0)]; ring
  · rintro ⟨-, h⟩
    have := h (η / 2)
    simp only [F] at this
    have h1 := expNegInvGlue.pos_of_pos (by linarith : (0:ℝ) < η / 2 - 0)
    have h2 := expNegInvGlue.pos_of_pos (by linarith : (0:ℝ) < η / 2)
    have h3 := expNegInvGlue.pos_of_pos (by linarith : (0:ℝ) < η - η / 2)
    have h4 := expNegInvGlue.pos_of_pos (by linarith : (0:ℝ) < 1 - η / 2)
    have : 0 < expNegInvGlue (η / 2 - 0) * expNegInvGlue (1 - η / 2) *
        (expNegInvGlue (η / 2) * expNegInvGlue (η - η / 2)) := by positivity
    linarith

theorem F_sub (η : ℝ) (hη : 0 < η) :
    OMA.S_mo_354045.sectionKernel (F 0) ⊆ OMA.S_mo_354045.sectionKernel (F η) := by
  rintro u ⟨hu, h⟩
  refine ⟨hu, fun x => ?_⟩
  simp only [F] at h ⊢
  rcases le_or_gt (x - η) 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]; ring
  · rcases le_or_gt (1 - x) 0 with hx' | hx'
    · rw [expNegInvGlue.zero_of_nonpos hx']; ring
    · have h1 := expNegInvGlue.pos_of_pos (by linarith : (0:ℝ) < x - 0)
      have h2 := expNegInvGlue.pos_of_pos hx'
      have := h x
      have hux : u x = 0 := by
        rcases mul_eq_zero.1 this with h0 | h0
        · exact absurd h0 (by positivity)
        · exact h0
      rw [hux]; ring

theorem F_eqOn (η : ℝ) (hη : 0 < η) : Set.EqOn (F η) (F 0) (Set.Icc (-2 : ℝ) 2)ᶜ := by
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  simp only [F]
  rcases hx with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : x - η ≤ 0),
      expNegInvGlue.zero_of_nonpos (by linarith : x - 0 ≤ 0)]
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - x ≤ 0)]; ring

end OMA.W354045

open scoped ContDiff Topology in
open Filter Set OMA.W354045 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354045.main) := by
  intro h
  have hsm : ∀ η : ℝ, ContDiff ℝ ∞ (F η) := fun η =>
    F_smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨p, ε, hε, hm⟩ := h (F 0) (hsm 0)
  have hev : ∀ᶠ η in 𝓝 (0:ℝ), ∀ x ∈ Icc (-2 : ℝ) 2, ∀ j ∈ Finset.range (p + 1),
      |iteratedDeriv j (F η) x - iteratedDeriv j (F 0) x| < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y _
    apply (Filter.eventually_all_finset _).2
    intro j _
    have hc : Continuous (fun q : ℝ × ℝ => iteratedDeriv j (F q.1) q.2) :=
      (itd j F F_smooth).continuous
    have hc2 : Continuous (fun q : ℝ × ℝ =>
        iteratedDeriv j (F q.1) q.2 - iteratedDeriv j (F 0) q.2) :=
      hc.sub (hc.comp (continuous_const.prodMk continuous_snd))
    have ht := hc2.tendsto ((0:ℝ), y)
    simp only [sub_self] at ht
    filter_upwards [Metric.tendsto_nhds.1 ht ε hε] with q hq
    simpa [Real.dist_eq] using hq
  obtain ⟨η, hclose, hη0, hη1⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).exists
  have heq := hm (F η) (hsm η) (F_eqOn η hη0)
    (fun j hj x hx => hclose x hx j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) (F_sub η hη0)
  obtain ⟨h1, h2⟩ := F_ker η hη0 hη1
  exact h2 (heq ▸ h1)

