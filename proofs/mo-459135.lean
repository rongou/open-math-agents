import OMAStatements.S_mo_459135
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

open MeasureTheory Set
open scoped ENNReal

namespace OMA.TransportProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def gap (u v : E → ℝ) (x y : E) : ℝ :=
  2 * (u x + v y - inner ℝ x y)

private noncomputable def model (u : E → ℝ) (T : E → E) (k : ℝ) (x z : E) : ℝ :=
  u x + inner ℝ (T x) (z - x) + (k / 2) * ‖z - x‖ ^ 2

private theorem quadratic_eq (k : ℝ) (hk : k ≠ 0) (w : E) :
    2 * inner ℝ ((1 / k) • w) w - k * ‖(1 / k) • w‖ ^ 2 = ‖w‖ ^ 2 / k := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp
  ring

private theorem quadratic_le (k : ℝ) (hk : 0 < k) (v w : E) :
    2 * inner ℝ v w - k * ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 / k := by
  apply (le_div_iff₀ hk).2
  have hn := sq_nonneg ‖k • v - w‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
    real_inner_smul_left] at hn
  nlinarith only [hn]

private theorem gap_at {u v : E → ℝ} {T : E → E}
    (heq : ∀ z, u z + v (T z) = inner ℝ z (T z)) (x z : E) :
    gap u v x (T z) = 2 * (u x - u z - inner ℝ (T z) (x - z)) := by
  rw [gap, inner_sub_right, real_inner_comm x (T z), real_inner_comm z (T z)]
  linarith only [heq z]

private theorem gap_bounds {u v : E → ℝ} {T : E → E} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hs : Function.Surjective T)
    (hd : ∀ x y, inner ℝ x y ≤ u x + v y)
    (heq : ∀ z, u z + v (T z) = inner ℝ z (T z))
    (hlo : ∀ x z, model u T m x z ≤ u z)
    (hhi : ∀ x z, u z ≤ model u T L x z) :
    (∀ x y, ‖y - T x‖ ^ 2 / L ≤ gap u v x y) ∧
    (∀ x y, gap u v x y ≤ ‖y - T x‖ ^ 2 / m) := by
  constructor
  · intro x y
    let a : E := (1 / L) • (y - T x)
    have h₁ := hd (x + a) y
    have h₂ := hhi x (x + a)
    simp only [model, add_sub_cancel_left] at h₂
    rw [inner_add_left] at h₁
    rw [← quadratic_eq L hL.ne' (y - T x)]
    change 2 * inner ℝ a (y - T x) - L * ‖a‖ ^ 2 ≤ gap u v x y
    rw [inner_sub_right, ← real_inner_comm a (T x), gap]
    linarith only [h₁, h₂]
  · intro x y
    obtain ⟨z, rfl⟩ := hs y
    have h₁ := hlo x z
    have h₂ := heq z
    have h₃ := quadratic_le m hm (z - x) (T z - T x)
    rw [inner_sub_right, inner_sub_left, inner_sub_left,
      ← real_inner_comm x (T x), ← real_inner_comm z (T x)] at h₃
    unfold model at h₁
    rw [inner_sub_right] at h₁
    unfold gap
    linarith only [h₁, h₂, h₃]

private theorem controlled {u v : E → ℝ} {T : E → E} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L)
    (heq : ∀ z, u z + v (T z) = inner ℝ z (T z))
    (hlo : ∀ x z, model u T m x z ≤ u z)
    (hhi : ∀ x z, u z ≤ model u T L x z)
    (h₁ : ∀ x y, ‖y - T x‖ ^ 2 / L ≤ gap u v x y)
    (h₂ : ∀ x y, gap u v x y ≤ ‖y - T x‖ ^ 2 / m) :
    (∀ x z, dist (T x) (T z) ≤ L * dist x z) ∧
    (∀ x z, dist x z ≤ (1 / m) * dist (T x) (T z)) := by
  constructor
  · intro z x
    have h := hhi z x
    unfold model at h
    have hg : gap u v x (T z) ≤ L * ‖x - z‖ ^ 2 := by
      rw [gap_at heq]
      linarith only [h]
    have hsq := (div_le_iff₀ hL).1 (h₁ x (T z))
    rw [dist_eq_norm, dist_eq_norm z x, norm_sub_rev z x]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).1
    calc
      ‖T z - T x‖ ^ 2 ≤ gap u v x (T z) * L := hsq
      _ ≤ (L * ‖x - z‖) ^ 2 := by
        simpa [mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_right hg hL.le
  · intro x z
    have h := hlo z x
    unfold model at h
    have hg : m * ‖x - z‖ ^ 2 ≤ gap u v x (T z) := by
      rw [gap_at heq]
      linarith only [h]
    have hsq := (le_div_iff₀ hm).1 (hg.trans (h₂ x (T z)))
    have hnorm : m * ‖x - z‖ ≤ ‖T z - T x‖ := by
      apply (sq_le_sq₀ (mul_nonneg hm.le (norm_nonneg _)) (norm_nonneg _)).1
      simpa [mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq
    rw [dist_eq_norm, dist_eq_norm (T x) (T z), norm_sub_rev (T x) (T z),
      one_div_mul_eq_div]
    exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hnorm)

section Measure

variable [MeasurableSpace E]

private def Plan (α β : Measure E) (γ : Measure (E × E)) : Prop :=
  γ.map Prod.fst = α ∧ γ.map Prod.snd = β

private def values (α β : Measure E) (c : E × E → ℝ) : Set ℝ :=
  {r | ∃ γ, Plan α β γ ∧ r = ∫ p, c p ∂γ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem values_nonempty (α β : Measure E)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] (c : E × E → ℝ) :
    (values α β c).Nonempty :=
  ⟨_, α.prod β, ⟨by simp, by simp⟩, rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem values_bdd (α β : Measure E) (c : E × E → ℝ)
    (hc : ∀ p, 0 ≤ c p) : BddBelow (values α β c) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, _, rfl⟩
  exact integral_nonneg hc

private theorem inf_le_affine {s t : Set ℝ} (hs : BddBelow s) (ht : t.Nonempty)
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (h : ∀ y ∈ t, ∃ x ∈ s, x ≤ a * y + b) :
    sInf s ≤ a * sInf t + b := by
  have hh : (sInf s - b) / a ≤ sInf t := by
    apply le_csInf ht
    intro y hy
    obtain ⟨x, hx, hxy⟩ := h y hy
    apply (div_le_iff₀ ha).2
    have := csInf_le hs hx
    linarith only [this, hxy]
  have := (div_le_iff₀ ha).1 hh
  linarith only [this]

variable [BorelSpace E] [SecondCountableTopology E] in
omit [InnerProductSpace ℝ E] in
private theorem plan_integrable {α β : Measure E} [IsProbabilityMeasure α]
    {Ω : Set E} (hΩ : IsCompact Ω) (hα : α Ωᶜ = 0) (hβ : β Ωᶜ = 0)
    {γ : Measure (E × E)} (hγ : Plan α β γ)
    {f : E × E → ℝ} (hf : Continuous f) : Integrable f γ := by
  let : IsProbabilityMeasure γ := ⟨by
    rw [← Set.preimage_univ (f := @Prod.fst E E),
      ← Measure.map_apply measurable_fst MeasurableSet.univ, hγ.1]
    simp⟩
  have hfst : ∀ᵐ p ∂γ, p.1 ∈ Ω := by
    change Prod.fst ⁻¹' Ω ∈ ae γ
    rw [mem_ae_iff, ← preimage_compl,
      ← Measure.map_apply measurable_fst hΩ.isClosed.measurableSet.compl, hγ.1]
    exact hα
  have hsnd : ∀ᵐ p ∂γ, p.2 ∈ Ω := by
    change Prod.snd ⁻¹' Ω ∈ ae γ
    rw [mem_ae_iff, ← preimage_compl,
      ← Measure.map_apply measurable_snd hΩ.isClosed.measurableSet.compl, hγ.2]
    exact hβ
  have hmem : ∀ᵐ p ∂γ, p ∈ Ω ×ˢ Ω := hfst.and hsnd
  have hi := hf.continuousOn.integrableOn_compact (μ := γ) (hΩ.prod hΩ)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hi
  exact hi

private def liftFirst (f : E → E) (p : E × E) : E × E := (f p.1, p.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem measurable_liftFirst {f : E → E} (hf : Measurable f) :
    Measurable (liftFirst f) :=
  (hf.comp measurable_fst).prodMk measurable_snd

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem plan_map {α β : Measure E} {γ : Measure (E × E)}
    (hγ : Plan α β γ) {f : E → E} (hf : Measurable f) :
    Plan (α.map f) β (γ.map (liftFirst f)) := by
  constructor
  · rw [Measure.map_map measurable_fst (measurable_liftFirst hf),
      ← hγ.1, Measure.map_map hf measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd (measurable_liftFirst hf)]
    exact hγ.2

variable [BorelSpace E] [SecondCountableTopology E] in
omit [InnerProductSpace ℝ E] in
private theorem values_map (α β : Measure E) {f g : E → E}
    (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f)
    {c : E × E → ℝ} (hc : Continuous c) :
    values (α.map f) β c = values α β (c ∘ liftFirst f) := by
  have hm := measurable_liftFirst hf
  have hn := measurable_liftFirst hg
  have hmap (γ : Measure (E × E)) :
      (∫ p, c p ∂(γ.map (liftFirst f))) = ∫ p, c (liftFirst f p) ∂γ :=
    integral_map hm.aemeasurable hc.aestronglyMeasurable
  ext r
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have ha : (α.map f).map g = α := by
      rw [Measure.map_map hg hf, show g ∘ f = id from funext hgf, Measure.map_id]
    have hb : (γ.map (liftFirst g)).map (liftFirst f) = γ := by
      rw [Measure.map_map hm hn, show liftFirst f ∘ liftFirst g = id from
        funext (fun p => Prod.ext (hfg p.1) rfl), Measure.map_id]
    refine ⟨γ.map (liftFirst g), ha ▸ plan_map hγ hg, ?_⟩
    change (∫ p, c p ∂γ) = ∫ p, c (liftFirst f p) ∂(γ.map (liftFirst g))
    rw [← hmap, hb]
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ.map (liftFirst f), plan_map hγ hf, (hmap γ).symm⟩

end Measure

end OMA.TransportProof

open OMA.TransportProof

theorem OMA.solution : type_of% @OMA.S_mo_459135.main := by
  classical
  intro d _ _ Ω hΩ μ μ' ν _ _ _ _ hμ' hν φ ψ hφ hψ hdual hopt
  let E := EuclideanSpace ℝ (Fin d)
  let c : E × E → ℝ := fun p => ‖p.1 - p.2‖ ^ 2
  let r : E × E → ℝ := fun p => c p - φ p.1 - ψ p.2
  let b := (∫ x, φ x ∂μ') + (∫ y, ψ y ∂ν)
  let D := sInf (values μ' ν c) - sInf (values μ ν c) -
    ((∫ x, φ x ∂μ') - (∫ x, φ x ∂μ))
  simp only [← and_assoc] at hopt ⊢
  change sInf (values μ ν c) = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) at hopt
  change (D = sInf (values μ' ν r) ∧ 0 ≤ D) ∧ _
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hr : Continuous r := by dsimp [r]; fun_prop
  have hr0 (p : E × E) : 0 ≤ r p := by
    change 0 ≤ ‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2
    linarith only [hdual p.1 p.2]
  have hC := values_bdd μ' ν c (fun p => sq_nonneg ‖p.1 - p.2‖)
  have hR := values_bdd μ' ν r hr0
  have hCn := values_nonempty μ' ν c
  have hRn := values_nonempty μ' ν r
  have hi {γ : Measure (E × E)} (hγ : Plan μ' ν γ)
      {f : E × E → ℝ} (hf : Continuous f) : Integrable f γ :=
    plan_integrable hΩ hμ' hν hγ hf
  have shift {γ : Measure (E × E)} (hγ : Plan μ' ν γ) :
      (∫ p, r p ∂γ) = (∫ p, c p ∂γ) - b := by
    have h₁ := hi hγ hc
    have h₂ : Integrable (fun p : E × E => φ p.1) γ := hi hγ (by fun_prop)
    have h₃ : Integrable (fun p : E × E => ψ p.2) γ := hi hγ (by fun_prop)
    have e₁ : (∫ p : E × E, φ p.1 ∂γ) = ∫ x, φ x ∂μ' := by
      rw [← hγ.1, integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
    have e₂ : (∫ p : E × E, ψ p.2 ∂γ) = ∫ y, ψ y ∂ν := by
      rw [← hγ.2, integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable]
    have e₃ : (∫ p, c p - φ p.1 ∂γ) =
        (∫ p, c p ∂γ) - (∫ p, φ p.1 ∂γ) := integral_sub h₁ h₂
    have e₄ : (∫ p, r p ∂γ) =
        (∫ p, c p - φ p.1 ∂γ) - (∫ p, ψ p.2 ∂γ) := integral_sub (h₁.sub h₂) h₃
    rw [e₄, e₃, e₁, e₂]
    dsimp [b]
    ring
  have hD : D = sInf (values μ' ν r) := by
    have h₁ := inf_le_affine hR hCn zero_lt_one (-b) (by
      rintro y ⟨γ, hγ, rfl⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, by linarith only [shift hγ]⟩)
    have h₂ := inf_le_affine hC hRn zero_lt_one b (by
      rintro y ⟨γ, hγ, rfl⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, by linarith only [shift hγ]⟩)
    dsimp [D]
    rw [hopt]
    dsimp [b] at h₁ h₂
    linarith only [h₁, h₂]
  refine ⟨⟨hD, hD.symm ▸ le_csInf hRn (fun _ ⟨γ, _, e⟩ => e.symm ▸ integral_nonneg hr0)⟩, ?_⟩
  intro T m L hm hL hs heq hlo hhi
  let u : E → ℝ := fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * φ x
  let v : E → ℝ := fun y => (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ψ y
  have er (x y : E) : r (x, y) = gap u v x y := by
    change ‖x - y‖ ^ 2 - φ x - ψ y = _
    rw [norm_sub_sq_real]
    dsimp [gap, u, v]
    ring
  have hd (x y : E) : inner ℝ x y ≤ u x + v y := by
    have h := hr0 (x, y)
    rw [er, gap] at h
    linarith only [h]
  have he : ∀ z, u z + v (T z) = inner ℝ z (T z) := heq
  have hl : ∀ x z, model u T m x z ≤ u z := hlo
  have hh : ∀ x z, u z ≤ model u T L x z := hhi
  obtain ⟨lower, upper⟩ := gap_bounds hm hL hs hd he hl hh
  obtain ⟨hT, hInv⟩ := controlled hm hL he hl hh lower upper
  have hTc : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) hT).continuous
  have hTi : Function.Injective T := by
    intro x z hxz
    apply dist_le_zero.mp
    simpa [hxz] using hInv x z
  let e : E ≃ E := Equiv.ofBijective T ⟨hTi, hs⟩
  have hgf : Function.LeftInverse e.symm T := e.left_inv
  have hfg : Function.RightInverse e.symm T := e.right_inv
  have hgc : Continuous e.symm := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨1 / m, by positivity⟩) ?_).continuous
    intro x y
    change dist (e.symm x) (e.symm y) ≤ (1 / m) * dist x y
    simpa only [hfg x, hfg y] using hInv (e.symm x) (e.symm y)
  let k := c ∘ liftFirst T
  have hk : Continuous k := by
    apply hc.comp
    exact (hTc.comp continuous_fst).prodMk continuous_snd
  have hK := values_bdd μ' ν k (fun p => sq_nonneg ‖T p.1 - p.2‖)
  have hKn := values_nonempty μ' ν k
  change (1 / L) * sInf (values (μ'.map T) ν c) ≤ D ∧
    D ≤ (1 / m) * sInf (values (μ'.map T) ν c)
  rw [hD, values_map μ' ν hTc.measurable hgc.measurable hgf hfg hc]
  have lower_int {γ : Measure (E × E)} (hγ : Plan μ' ν γ) :
      (∫ p, k p ∂γ) ≤ L * (∫ p, r p ∂γ) := by
    rw [← integral_const_mul]
    refine integral_mono (hi hγ hk) ((hi hγ hr).const_mul L) (fun p => ?_)
    change ‖T p.1 - p.2‖ ^ 2 ≤ L * r p
    rw [er p.1 p.2, norm_sub_rev (T p.1) p.2, mul_comm L]
    exact (div_le_iff₀ hL).1 (lower p.1 p.2)
  have upper_int {γ : Measure (E × E)} (hγ : Plan μ' ν γ) :
      (∫ p, r p ∂γ) ≤ (1 / m) * (∫ p, k p ∂γ) := by
    rw [← integral_const_mul]
    refine integral_mono (hi hγ hr) ((hi hγ hk).const_mul _) (fun p => ?_)
    change r p ≤ (1 / m) * ‖T p.1 - p.2‖ ^ 2
    rw [er p.1 p.2, norm_sub_rev (T p.1) p.2, one_div_mul_eq_div]
    exact upper p.1 p.2
  constructor
  · have h := inf_le_affine hK hRn hL 0 (by
      rintro _ ⟨γ, hγ, rfl⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, by simpa only [add_zero] using lower_int hγ⟩)
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hL).2 (by simpa only [add_zero, mul_comm L] using h)
  · have h := inf_le_affine hR hKn (one_div_pos.mpr hm) 0 (by
      rintro _ ⟨γ, hγ, rfl⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, by simpa only [add_zero] using upper_int hγ⟩)
    simpa only [add_zero] using h
