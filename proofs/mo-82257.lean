import OMAStatements.S_mo_82257
import Mathlib

-- Problem: mo-82257
-- Upstream: https://mathoverflow.net/questions/82257
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory
open scoped InnerProductSpace
noncomputable section


noncomputable section

namespace OMA.Aux_mo_82257

open OMA.S_mo_82257

private theorem position_zero : position 0 0 := by
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with t ht
  change (0 : H) t = 0 at ht
  rw [ht, mul_zero]

private theorem position_add {f g f' g' : H}
    (h : position f g) (h' : position f' g') : position (f + f') (g + g') := by
  filter_upwards [h, h', Lp.coeFn_add f f', Lp.coeFn_add g g'] with t ht ht' hf hg
  simp only [Pi.add_apply, hf, hg, ht, ht', mul_add]

private theorem position_smul {f g : H} (c : ℂ)
    (h : position f g) : position (c • f) (c • g) := by
  filter_upwards [h, Lp.coeFn_smul c f, Lp.coeFn_smul c g] with t ht hf hg
  simp only [Pi.smul_apply, hf, hg, ht, smul_eq_mul]
  ring

private theorem position_unique {f g k : H} (hg : position f g) (hk : position f k) :
    g = k := by
  apply Lp.ext
  filter_upwards [hg, hk] with t hgt hkt using hgt.trans hkt.symm

private theorem position_symm {f g x y : H} (h : position f g) (h' : position x y) :
    ⟪g, x⟫_ℂ = ⟪f, y⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h, h'] with t ht ht'
  simp only [RCLike.inner_apply, ht, ht']
  change x t * star ((t : ℂ) * f t) = ((t : ℂ) * x t) * star (f t)
  rw [star_mul]
  have hr : star (t : ℂ) = t := Complex.conj_ofReal t
  rw [hr]
  ring

private theorem orbit_invariant (D : Submodule ℂ H)
    (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g) :
    ∀ f ∈ orbit D, ∃ g ∈ orbit D, position f g := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, hx, p, hp⟩ := hf
    obtain ⟨g, hg⟩ := hD x hx (Polynomial.X * p)
    refine ⟨g, Submodule.subset_span ⟨x, hx, Polynomial.X * p, hg⟩, ?_⟩
    filter_upwards [hp, hg] with t ht ht'
    simpa only [ht, Polynomial.eval_mul, Polynomial.eval_X, mul_assoc] using ht'
  | zero => exact ⟨0, Submodule.zero_mem _, position_zero⟩
  | add f f' _ _ ih ih' =>
    obtain ⟨g, hg, hp⟩ := ih
    obtain ⟨g', hg', hp'⟩ := ih'
    exact ⟨g + g', Submodule.add_mem _ hg hg', position_add hp hp'⟩
  | smul c f _ ih =>
    obtain ⟨g, hg, hp⟩ := ih
    exact ⟨c • g, Submodule.smul_mem _ c hg, position_smul c hp⟩

private theorem inner_eq_integral {p : Polynomial ℂ} {f g : H}
    (hg : PolyImage p f g) (u : H) :
    ⟪u, g⟫_ℂ = ∫ t : ℝ, (p.eval (t : ℂ) * f t) * star (u t) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg] with t ht
  rw [RCLike.inner_apply, ht]
  rfl

private theorem orbit_proper (D : Submodule ℂ H)
    (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g) :
    (orbit D).topologicalClosure ≠ ⊤ ↔
      ∃ u : H, u ≠ 0 ∧ ∀ f ∈ D, ∀ p : Polynomial ℂ,
        (∫ t : ℝ, (p.eval (t : ℂ) * f t) * star (u t)) = 0 := by
  classical
  let E := orbit D
  let : CompleteSpace E.topologicalClosure :=
    completeSpace_coe_iff_isComplete.mpr E.isClosed_topologicalClosure.isComplete
  change E.topologicalClosure ≠ ⊤ ↔ _
  refine (not_congr E.topologicalClosure.orthogonal_eq_bot_iff).symm.trans ?_
  rw [Submodule.orthogonal_closure]
  refine (not_congr (Submodule.eq_bot_iff E.orthogonal)).trans ?_
  push Not
  constructor
  · rintro ⟨u, hu, hne⟩
    refine ⟨u, hne, fun f hf p => ?_⟩
    obtain ⟨g, hg⟩ := hD f hf p
    rw [← inner_eq_integral hg u]
    exact (E.mem_orthogonal' u).mp hu g (Submodule.subset_span ⟨f, hf, p, hg⟩)
  · rintro ⟨u, hne, hu⟩
    refine ⟨u, (E.mem_orthogonal' u).mpr ?_, hne⟩
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨f, hf, p, hfg⟩ := hg
      rw [inner_eq_integral hfg]
      exact hu f hf p
    | zero => rw [inner_zero_right]
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

private def graph (E : Submodule ℂ H) : Submodule ℂ (H × H) where
  carrier := restriction E
  zero_mem' := ⟨E.zero_mem, position_zero⟩
  add_mem' hx hy := ⟨E.add_mem hx.1 hy.1, position_add hx.2 hy.2⟩
  smul_mem' c _ hx := ⟨E.smul_mem c hx.1, position_smul c hx.2⟩

private theorem isClosed_adjGraph (E : Submodule ℂ H) : IsClosed (adjGraph E) := by
  have heq (w : H × H) :
      IsClosed {z : H × H | ⟪w.2, z.1⟫_ℂ = ⟪w.1, z.2⟫_ℂ} := by
    exact isClosed_eq ((innerSL ℂ w.2).continuous.comp continuous_fst)
      ((innerSL ℂ w.1).continuous.comp continuous_snd)
  have he : IsClosed ((E.topologicalClosure : Submodule ℂ H) : Set H) :=
    E.isClosed_topologicalClosure
  have hset : adjGraph E = (E.topologicalClosure : Set H) ×ˢ (E.topologicalClosure : Set H) ∩
      ⋂ w ∈ restriction E, {z : H × H | ⟪w.2, z.1⟫_ℂ = ⟪w.1, z.2⟫_ℂ} := by
    ext z
    simp only [adjGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter,
      SetLike.mem_coe, and_assoc]
  rw [hset]
  exact (he.prod he).inter (isClosed_iInter fun w => isClosed_iInter fun _ => heq w)

private theorem eq_adjGraph_of_closed (E : Submodule ℂ H)
    (hinv : ∀ f ∈ E, ∃ g ∈ E, position f g) (hc : IsClosed (E : Set H)) :
    restriction E = adjGraph E := by
  have hE : E.topologicalClosure = E := hc.submodule_topologicalClosure_eq
  ext ⟨f, g⟩
  change (f ∈ E ∧ position f g) ↔
    f ∈ E.topologicalClosure ∧ g ∈ E.topologicalClosure ∧
      ∀ w ∈ restriction E, ⟪w.2, f⟫_ℂ = ⟪w.1, g⟫_ℂ
  rw [hE]
  constructor
  · rintro ⟨hf, hp⟩
    obtain ⟨g', hg', hp'⟩ := hinv f hf
    exact ⟨hf, position_unique hp' hp ▸ hg', fun w hw => position_symm hw.2 hp⟩
  · rintro ⟨hf, hg, hadj⟩
    obtain ⟨g', hg', hp'⟩ := hinv f hf
    have hz : ⟪g - g', g - g'⟫_ℂ = 0 := by
      obtain ⟨y, _, hy⟩ := hinv (g - g') (E.sub_mem hg hg')
      have h := hadj (g - g', y) ⟨E.sub_mem hg hg', hy⟩
      rw [position_symm hy hp'] at h
      rw [inner_sub_right, sub_eq_zero, h]
    have heq : g = g' := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
    exact ⟨hf, heq ▸ hp'⟩

private theorem closed_of_eq_adjGraph (E : Submodule ℂ H)
    (hinv : ∀ f ∈ E, ∃ g ∈ E, position f g)
    (heq : restriction E = adjGraph E) : IsClosed (E : Set H) := by
  let G := graph E
  have hc : IsClosed (G : Set (H × H)) := by
    change IsClosed (restriction E)
    rw [heq]
    exact isClosed_adjGraph E
  let : CompleteSpace G := completeSpace_coe_iff_isComplete.mpr hc.isComplete
  have hgraph (z : G) : z.val.1 ∈ E ∧ position z.val.1 z.val.2 := z.property
  have hsnd (z : G) : z.val.2 ∈ E := by
    obtain ⟨y, hy, hpos⟩ := hinv z.val.1 (hgraph z).1
    exact position_unique hpos (hgraph z).2 ▸ hy
  have hnext (z : G) : ∃ y : H, position z.val.2 y := by
    obtain ⟨y, _, hy⟩ := hinv z.val.2 (hsnd z)
    exact ⟨y, hy⟩
  -- Applying position to the second coordinate gives the second iterate.
  let A : G →ₗ[ℂ] H :=
    { toFun := fun z => (hnext z).choose
      map_add' := fun x y => position_unique (hnext (x + y)).choose_spec
        (position_add (hnext x).choose_spec (hnext y).choose_spec)
      map_smul' := fun c x => position_unique (hnext (c • x)).choose_spec
        (position_smul c (hnext x).choose_spec) }
  have hA (z : G) : position z.val.2 (A z) := (hnext z).choose_spec
  let F : G × H → H × H := fun z => (z.1.val.2, z.2)
  have hcF : Continuous F :=
    ((continuous_subtype_val.comp continuous_fst).snd).prodMk continuous_snd
  have hAclosed : IsClosed (A.graph : Set (G × H)) := by
    have hpre : (A.graph : Set (G × H)) = F ⁻¹' (G : Set (H × H)) := by
      ext ⟨z, y⟩
      change ((z, y) ∈ A.graph) ↔ z.val.2 ∈ E ∧ position z.val.2 y
      rw [A.mem_graph_iff]
      change (y = A z) ↔ _
      exact ⟨fun h => ⟨hsnd z, h ▸ hA z⟩,
        fun h => position_unique h.2 (hA z)⟩
    rw [hpre]
    exact hc.preimage hcF
  let B : G →L[ℂ] H := ContinuousLinearMap.ofIsClosedGraph hAclosed
  let K : NNReal := max 1 ‖B‖₊
  have hbound (z : G) : ‖z‖ ≤ (K : ℝ) * ‖z.val.1‖ := by
    have hnorm : ‖z‖ = max ‖z.val.1‖ ‖z.val.2‖ := Prod.norm_def z.val
    -- Symmetry bounds the square of the norm of the second coordinate.
    have hestimate : ‖z.val.2‖ ^ 2 ≤ ‖z.val.1‖ * (‖B‖ * ‖z‖) := by
      have h := norm_inner_le_norm (𝕜 := ℂ) z.val.1 (A z)
      rw [← position_symm (hgraph z).2 (hA z), inner_self_eq_norm_sq_to_K] at h
      change ‖((‖z.val.2‖ : ℝ) : ℂ) ^ 2‖ ≤ _ at h
      rw [norm_pow, Complex.norm_of_nonneg (norm_nonneg _)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (B.le_opNorm z) (norm_nonneg _))
    have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast (le_max_left (1 : NNReal) ‖B‖₊)
    have hKB : ‖B‖ ≤ (K : ℝ) := by exact_mod_cast (le_max_right (1 : NNReal) ‖B‖₊)
    rcases le_or_gt ‖z.val.2‖ ‖z.val.1‖ with h | h
    · rw [hnorm, max_eq_left h]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK₁ (norm_nonneg z.val.1)
    · rw [hnorm, max_eq_right h.le] at hestimate ⊢
      have hpos : 0 < ‖z.val.2‖ := (norm_nonneg _).trans_lt h
      rw [pow_two, ← mul_assoc] at hestimate
      have h' := le_of_mul_le_mul_right hestimate hpos
      rw [mul_comm ‖z.val.1‖ ‖B‖] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right hKB (norm_nonneg _))
  let P : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL
  have hanti : AntilipschitzWith K P := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hbound (x - y)
  have hrange : Set.range P = (E : Set H) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (hgraph z).1
    · intro hx
      obtain ⟨y, _, hy⟩ := hinv x hx
      exact ⟨⟨(x, y), hx, hy⟩, rfl⟩
  rw [← hrange]
  exact hanti.isClosed_range P.uniformContinuous

end OMA.Aux_mo_82257

theorem OMA.solution : type_of% @OMA.S_mo_82257.main := by
  intro D hD
  open OMA.Aux_mo_82257 in
  exact ⟨orbit_invariant D hD, orbit_proper D hD,
    not_congr ⟨closed_of_eq_adjGraph _ (orbit_invariant D hD),
      eq_adjGraph_of_closed _ (orbit_invariant D hD)⟩⟩
