import OMAReductions.R_mo_3332_R2
import Mathlib

/-!
# Proof of H1 for MathOverflow #3332 (DeMarr 1963 / Browder 1965 on the unit disk)

Credit: @bigdegenenergy
-/

namespace OMA.Proof_mo_3332_R2_H1

open Metric Filter Topology NNReal

private abbrev E := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_convex_identity (u v z : E) (t : ℝ) :
    ‖z - ((1 - t) • u + t • v)‖ ^ 2 + t * (1 - t) * ‖v - u‖ ^ 2 =
      (1 - t) * ‖z - u‖ ^ 2 + t * ‖z - v‖ ^ 2 := by
  set w : E := (1 - t) • u + t • v
  have hzu : z - u = (z - w) + t • (v - u) := by
    simp only [w]
    module
  have hzv : z - v = (z - w) - (1 - t) • (v - u) := by
    simp only [w]
    module
  rw [hzu, hzv, norm_add_sq_real (z - w) (t • (v - u)),
    norm_sub_sq_real (z - w) ((1 - t) • (v - u))]
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma fixedPt_convex {K : Set E} (hKconv : Convex ℝ K) (h : K → K)
    (hh : LipschitzWith 1 h) :
    Convex ℝ {x : E | ∃ hx : x ∈ K, (h ⟨x, hx⟩ : E) = x} := by
  rintro u ⟨hu, hfu⟩ v ⟨hv, hfv⟩ a b ha hb hab
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hw : (1 - b) • u + b • v ∈ K := hKconv hu hv ha hb hab
  refine ⟨hw, ?_⟩
  set w : E := (1 - b) • u + b • v
  set z : E := (h ⟨w, hw⟩ : E)
  have hzu_le : ‖z - u‖ ≤ ‖w - u‖ := by
    have h1 := hh.dist_le_mul ⟨w, hw⟩ ⟨u, hu⟩
    simpa [z, hfu, Subtype.dist_eq, dist_eq_norm] using h1
  have hzv_le : ‖z - v‖ ≤ ‖w - v‖ := by
    have h1 := hh.dist_le_mul ⟨w, hw⟩ ⟨v, hv⟩
    simpa [z, hfv, Subtype.dist_eq, dist_eq_norm] using h1
  have hzu_sq : ‖z - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
    nlinarith [norm_nonneg (z - u), norm_nonneg (w - u)]
  have hzv_sq : ‖z - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
    nlinarith [norm_nonneg (z - v), norm_nonneg (w - v)]
  have hwu : ‖w - u‖ ^ 2 = b ^ 2 * ‖v - u‖ ^ 2 := by
    have : w - u = b • (v - u) := by simp only [w]; module
    rw [this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hwv : ‖w - v‖ ^ 2 = (1 - b) ^ 2 * ‖v - u‖ ^ 2 := by
    have : w - v = -(1 - b) • (v - u) := by simp only [w]; module
    rw [this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hid := norm_sq_convex_identity u v z b
  have hle : ‖z - w‖ ^ 2 ≤ 0 := by
    nlinarith [ha, hb, hzu_sq, hzv_sq, hwu, hwv, hid]
  have heq0 : ‖z - w‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  have hnorm0 : ‖z - w‖ = 0 := sq_eq_zero_iff.mp heq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma fixedPt_nonempty_compact {K : Set E} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (h : K → K) (hh : LipschitzWith 1 h) :
    {x : E | ∃ hx : x ∈ K, (h ⟨x, hx⟩ : E) = x}.Nonempty ∧
      IsCompact {x : E | ∃ hx : x ∈ K, (h ⟨x, hx⟩ : E) = x} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
  have : CompleteSpace K := hKcomp.isComplete.completeSpace_coe
  have hcomp : IsCompact {x : E | ∃ hx : x ∈ K, (h ⟨x, hx⟩ : E) = x} := by
    have heq : {x : E | ∃ hx : x ∈ K, (h ⟨x, hx⟩ : E) = x} =
        Subtype.val '' {x : K | h x = x} := by
      ext x
      simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hx, hfx⟩ => ⟨hx, Subtype.ext hfx⟩,
        fun ⟨hx, hfx⟩ => ⟨hx, congrArg Subtype.val hfx⟩⟩
    rw [heq]
    exact (isClosed_eq hh.continuous continuous_id).isCompact.image continuous_subtype_val
  refine ⟨?_, hcomp⟩
  obtain ⟨p, hp⟩ := hKne
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lt : ∀ n, ε n < 1 := fun n => by
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    linarith
  let hn : ℕ → K → K := fun n x =>
    ⟨(1 - ε n) • (h x : E) + ε n • p,
      hKconv (h x).2 hp (by linarith [hε_lt n]) (le_of_lt (hε_pos n)) (by ring)⟩
  have hcontr : ∀ n, ∃ x : K, hn n x = x := by
    intro n
    let c : ℝ≥0 := ⟨1 - ε n, by linarith [hε_lt n]⟩
    have hc_lt : c < 1 := by
      change (1 - ε n : ℝ) < 1
      linarith [hε_pos n]
    have hlip : LipschitzWith c (hn n) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      change dist (hn n x) (hn n y) ≤ (1 - ε n) * dist x y
      rw [Subtype.dist_eq, dist_eq_norm]
      have hdiff : (hn n x : E) - (hn n y : E) = (1 - ε n) • ((h x : E) - (h y : E)) := by
        simp only [hn]
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hε_lt n])]
      have hhxy : ‖(h x : E) - (h y : E)‖ ≤ dist x y := by
        have := hh.dist_le_mul x y
        simpa [Subtype.dist_eq, dist_eq_norm] using this
      exact mul_le_mul_of_nonneg_left hhxy (by linarith [hε_lt n])
    have hc : ContractingWith c (hn n) := ⟨hc_lt, hlip⟩
    obtain ⟨x, hx, _⟩ := hc.exists_fixedPoint ⟨p, hp⟩ (edist_ne_top _ _)
    exact ⟨x, hx⟩
  choose xseq hxseq using hcontr
  obtain ⟨a, ha, φ, hφ_mono, hφ_lim⟩ :=
    hKcomp.tendsto_subseq (fun n => (xseq n).2)
  have hlim_sub : Tendsto (fun n => xseq (φ n)) atTop (𝓝 ⟨a, ha⟩) :=
    tendsto_subtype_rng.mpr hφ_lim
  have hlim_h : Tendsto (fun n => (h (xseq (φ n)) : E)) atTop (𝓝 (h ⟨a, ha⟩ : E)) :=
    (continuous_subtype_val.comp hh.continuous).continuousAt.tendsto.comp hlim_sub
  have hlim_ε : Tendsto (fun n => ε (φ n)) atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
      have h1 : ε = fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        funext n
        dsimp [ε]
        push_cast
        ring_nf
      rw [h1]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    exact h0.comp hφ_mono.tendsto_atTop
  have hlim_comb :
      Tendsto (fun n => (1 - ε (φ n)) • (h (xseq (φ n)) : E) + ε (φ n) • p) atTop
        (𝓝 ((1 - (0 : ℝ)) • (h ⟨a, ha⟩ : E) + (0 : ℝ) • p)) :=
    ((tendsto_const_nhds.sub hlim_ε).smul hlim_h).add (hlim_ε.smul tendsto_const_nhds)
  have hlim_comb' :
      Tendsto (fun n => (xseq (φ n) : E)) atTop (𝓝 (h ⟨a, ha⟩ : E)) := by
    have heq : (fun n => (1 - ε (φ n)) • (h (xseq (φ n)) : E) + ε (φ n) • p) =
        (fun n => (xseq (φ n) : E)) := by
      funext n
      exact congrArg Subtype.val (hxseq (φ n))
    rw [heq] at hlim_comb
    simpa using hlim_comb
  exact ⟨a, ha, tendsto_nhds_unique hlim_comb' hφ_lim⟩

end OMA.Proof_mo_3332_R2_H1

theorem OMA.solution : OMA.R_mo_3332_R2.H1 := by
  intro f g hf hg hcomm
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hDne : D.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hDcomp : IsCompact D := isCompact_closedBall 0 1
  have hDconv : Convex ℝ D := convex_closedBall 0 1
  let Fixf : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∃ hx : x ∈ D, (f ⟨x, hx⟩ : EuclideanSpace ℝ (Fin 2)) = x}
  obtain ⟨hFix_ne, hFix_comp⟩ :=
    OMA.Proof_mo_3332_R2_H1.fixedPt_nonempty_compact hDne hDcomp hDconv f hf
  have hFix_conv : Convex ℝ Fixf :=
    OMA.Proof_mo_3332_R2_H1.fixedPt_convex hDconv f hf
  have hg_maps : ∀ x : Fixf, (g ⟨x.1, x.2.1⟩ : EuclideanSpace ℝ (Fin 2)) ∈ Fixf := by
    intro ⟨x, hxD, hfx⟩
    refine ⟨(g ⟨x, hxD⟩).2, ?_⟩
    have hfg : f (g ⟨x, hxD⟩) = g (f ⟨x, hxD⟩) := congr_fun hcomm ⟨x, hxD⟩
    have hf_eq : f ⟨x, hxD⟩ = ⟨x, hxD⟩ := Subtype.ext hfx
    rw [hfg, hf_eq]
  let g' : Fixf → Fixf := fun x => ⟨g ⟨x.1, x.2.1⟩, hg_maps x⟩
  have hg'_lip : LipschitzWith 1 g' := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := hg.dist_le_mul ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
    simpa [g', Subtype.dist_eq] using this
  obtain ⟨x, ⟨hxD, hfx⟩, hgx⟩ :=
    (OMA.Proof_mo_3332_R2_H1.fixedPt_nonempty_compact hFix_ne hFix_comp hFix_conv g' hg'_lip).1
  exact ⟨⟨x, hxD⟩, Subtype.ext hfx, Subtype.ext hgx⟩
