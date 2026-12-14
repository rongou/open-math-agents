import OMAStatements.S_mo_428763
import Mathlib
-- Credit: @pankajarm
open MeasureTheory Filter
open scoped InnerProductSpace NNReal ContDiff

noncomputable section

namespace OMA.X180w1C
open OMA.S_mo_428763

instance instCompleteZ : CompleteSpace (Z : Submodule ℂ E) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem Z_le_H : Z ≤ H :=
  Submodule.topologicalClosure_mono
    (Submodule.span_mono fun _ ⟨f, hf, hj, _⟩ => ⟨f, hf, hj⟩)

theorem inner_E (y u : E) :
    ⟪y, u⟫_ℂ = ⟪y 0, u 0⟫_ℂ + ⟪y 1, u 1⟫_ℂ + ⟪y 2, u 2⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]

theorem inner_single (y : E) (f : L) :
    ⟪y, (PiLp.single 2 (0 : Fin 3) f : E)⟫_ℂ = ⟪y 0, f⟫_ℂ := by
  rw [inner_E]
  simp

theorem norm_sub_apply_le (u v : E) : ‖u 0 - v 0‖ ≤ ‖u - v‖ := by
  rw [← PiLp.sub_apply]
  exact PiLp.norm_apply_le _ 0

theorem form {b : ℂ → ℂ} {g u : E} (h : weak b g u) :
    ∃ Bu : L, (∀ᵐ x ∂μ, Bu x = b (u 0 x)) ∧ ∀ y ∈ Z, ⟪y, u⟫_ℂ = ⟪y 0, Bu⟫_ℂ := by
  obtain ⟨_, _, r, hr, hy⟩ := h
  refine ⟨u 0 - r, ?_, ?_⟩
  · filter_upwards [hr, Lp.coeFn_sub (u 0) r] with x h1 h2
    rw [h2, Pi.sub_apply, h1]
    ring
  · intro y hyZ
    have h := hy y hyZ
    have hr' : r = u 0 - (u 0 - r) := by abel
    rw [hr', inner_sub_right] at h
    rw [inner_E]
    linear_combination h

theorem lip {b : ℂ → ℂ} {q : ℝ≥0} (hb : LipschitzWith q b) (u v : E) (Bu Bv : L)
    (hu : ∀ᵐ x ∂μ, Bu x = b (u 0 x)) (hv : ∀ᵐ x ∂μ, Bv x = b (v 0 x)) :
    ‖Bu - Bv‖ ≤ q * ‖u 0 - v 0‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu, hv, Lp.coeFn_sub Bu Bv, Lp.coeFn_sub (u 0) (v 0)] with x h1 h2 h3 h4
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2, ← dist_eq_norm, ← dist_eq_norm]
  exact hb.dist_le_mul _ _

theorem stab {q : ℝ≥0} (u v e : E) (Bu Bv : L) (hlip : ‖Bu - Bv‖ ≤ q * ‖u 0 - v 0‖)
    (hu : ∀ y ∈ Z, ⟪y, u⟫_ℂ = ⟪y 0, Bu⟫_ℂ) (hv : ∀ y ∈ Z, ⟪y, v⟫_ℂ = ⟪y 0, Bv⟫_ℂ)
    (he : u - v - e ∈ Z) : (1 - (q : ℝ)) * ‖u - v‖ ≤ ‖e‖ := by
  set d := u - v with hd
  set z := Z.starProjection d with hz
  have hzZ : z ∈ Z := Z.starProjection_apply_mem d
  have hp : d - z ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal d
  have hdi : ∀ y ∈ Z, ⟪y, d⟫_ℂ = ⟪y 0, Bu - Bv⟫_ℂ := by
    intro y hy
    rw [hd, inner_sub_right, inner_sub_right, hu y hy, hv y hy]
  have h1 : ⟪z, d⟫_ℂ = ((‖z‖ : ℂ)) ^ 2 := by
    have e1 : d = z + (d - z) := by abel
    rw [e1, inner_add_right, Submodule.inner_right_of_mem_orthogonal hzZ hp, add_zero,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hlip' : ‖Bu - Bv‖ ≤ q * ‖d‖ :=
    hlip.trans (mul_le_mul_of_nonneg_left (norm_sub_apply_le u v) q.2)
  have h2 : ‖z‖ ^ 2 ≤ ‖z‖ * (q * ‖d‖) := by
    calc ‖z‖ ^ 2 = ‖⟪z, d⟫_ℂ‖ := by rw [h1]; simp
      _ = ‖⟪z 0, Bu - Bv⟫_ℂ‖ := by rw [hdi z hzZ]
      _ ≤ ‖z 0‖ * ‖Bu - Bv‖ := norm_inner_le_norm _ _
      _ ≤ ‖z‖ * (q * ‖d‖) :=
        mul_le_mul (PiLp.norm_apply_le z 0) hlip' (norm_nonneg _) (norm_nonneg _)
  have h3 : ‖z‖ ≤ q * ‖d‖ := by
    by_contra hc
    push Not at hc
    have hq0 : 0 ≤ (q : ℝ) * ‖d‖ := mul_nonneg q.2 (norm_nonneg _)
    nlinarith
  have h4 : ‖d - z‖ ≤ ‖e‖ := by
    rw [hz, Z.starProjection_minimal d]
    have e2 : e = d - ((⟨d - e, he⟩ : Z) : E) := by simp
    rw [e2]
    exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ _
  have h5 : ‖d‖ ≤ ‖z‖ + ‖d - z‖ := by
    have := norm_add_le z (d - z)
    rwa [add_sub_cancel] at this
  nlinarith

theorem exist {b : ℂ → ℂ} {q : ℝ≥0} (hb0 : b 0 = 0) (hq : q < 1) (hb : LipschitzWith q b)
    (g : E) (hg : g ∈ H) : ∃ u, weak b g u := by
  set B : L → L := hb.compLp hb0 with hB
  set ι0 : L → E := fun f => (PiLp.single 2 (0 : Fin 3) f : E) with hι0
  set T : Z → Z := fun z =>
    ⟨Z.starProjection (ι0 (B ((g + (z : E)) 0)) - g), Z.starProjection_apply_mem _⟩ with hT
  have hTc : ContractingWith q T := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖Z.starProjection (ι0 (B ((g + (z : E)) 0)) - g) -
      Z.starProjection (ι0 (B ((g + (z' : E)) 0)) - g)‖ ≤ q * ‖(z : E) - z'‖
    rw [← map_sub, sub_sub_sub_cancel_right]
    refine (Z.norm_starProjection_apply_le _).trans ?_
    simp only [hι0]
    rw [← PiLp.single_sub, PiLp.norm_single]
    refine (hb.norm_compLp_sub_le hb0 _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ q.2
    refine (norm_sub_apply_le _ _).trans ?_
    rw [add_sub_add_left_eq_sub]
  set z := ContractingWith.fixedPoint T hTc with hzdef
  have hz : T z = z := ContractingWith.fixedPoint_isFixedPt hTc
  have hzE : (z : E) = Z.starProjection (ι0 (B ((g + (z : E)) 0)) - g) := by
    conv_lhs => rw [← hz]
  refine ⟨g + z, H.add_mem hg (Z_le_H z.2), by simp, (g + (z : E)) 0 - B ((g + (z : E)) 0),
    ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub ((g + (z : E)) 0) (B ((g + (z : E)) 0)),
      hb.coeFn_compLp hb0 ((g + (z : E)) 0)] with x h1 h2
    rw [h1, Pi.sub_apply, hB, h2]
    rfl
  · intro y hy
    set x := ι0 (B ((g + (z : E)) 0)) - g with hx
    have k1 : ⟪y, (z : E)⟫_ℂ = ⟪y, x⟫_ℂ := by
      have k := Z.starProjection_inner_eq_zero x y hy
      have k' : ⟪y, x - Z.starProjection x⟫_ℂ = 0 := by
        rw [← inner_conj_symm, k, map_zero]
      rw [inner_sub_right] at k'
      rw [hzE]
      linear_combination -k'
    have k2 : ⟪y, g + (z : E)⟫_ℂ = ⟪y 0, B ((g + (z : E)) 0)⟫_ℂ := by
      rw [inner_add_right, k1, hx, inner_sub_right, hι0]
      simp only
      rw [inner_single]
      ring
    rw [inner_E] at k2
    rw [inner_sub_right]
    linear_combination k2

end OMA.X180w1C

open OMA.X180w1C OMA.S_mo_428763 in
theorem OMA.solution : type_of% @OMA.S_mo_428763.main := by
  intro b q hb0 hq hb
  have stabl : ∀ g ∈ H, ∀ h ∈ H, ∀ u v, weak b g u → weak b h v →
      ∀ w ∈ Z, (1 - (q : ℝ)) * ‖u - v‖ ≤ ‖g - h - w‖ := by
    intro g _ h _ u v hu hv w hw
    obtain ⟨Bu, hBu, hu'⟩ := form hu
    obtain ⟨Bv, hBv, hv'⟩ := form hv
    refine stab u v (g - h - w) Bu Bv (lip hb u v Bu Bv hBu hBv) hu' hv' ?_
    have e : u - v - (g - h - w) = (u - g) - (v - h) + w := by abel
    rw [e]
    exact Z.add_mem (Z.sub_mem hu.2.1 hv.2.1) hw
  refine ⟨fun g hg => ?_, stabl⟩
  obtain ⟨u, hu⟩ := exist hb0 hq hb g hg
  refine ⟨u, hu, fun v hv => ?_⟩
  have h := stabl g hg g hg v u hv hu 0 Z.zero_mem
  simp only [sub_self, norm_zero] at h
  have hq' : (0 : ℝ) < 1 - q := by
    have : (q : ℝ) < 1 := by exact_mod_cast hq
    linarith
  have h0 : ‖v - u‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hq') (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)
