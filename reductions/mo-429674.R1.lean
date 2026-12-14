import OMAStatements.S_mo_429674
import Mathlib.MeasureTheory.Group.Prod

-- Credit: @bigdegenenergy

open MeasureTheory Set Metric
open scoped ENNReal
open OMA.S_mo_429674 (Index Unitary coordinateVolume sphereProbability reshape firstColumn mixedMonomial)

namespace OMA.R_mo_429674_R1

/-- The normalized angular law is preserved by the jointly measurable,
transitive action of unitary matrices. -/
def H1 : Prop :=
  ∀ d₁ d₂ : ℕ,
    let S := sphere (0 : EuclideanSpace ℂ (Index d₁ d₂)) 1
    let σ := sphereProbability (Index d₁ d₂)
    IsProbabilityMeasure σ ∧
    ∃ (e : S) (A : Unitary (Index d₁ d₂) → S → S),
      Measurable (fun p : Unitary (Index d₁ d₂) × S => A p.1 p.2) ∧
      (∀ U, MeasurePreserving (A U) σ σ) ∧
      (∀ x, ∃ g, ∀ U, A U x = A (U * g) e) ∧
      (∀ U, reshape (A U e).1 = firstColumn d₁ d₂ U)

/-- The Euclidean Gaussian weight separates in complex coordinates. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (a b : ι → ℕ),
    (∫ x : EuclideanSpace ℂ ι, (Real.exp (-‖x‖ ^ 2) : ℂ) *
      ∏ i, x i ^ a i * star (x i) ^ b i ∂coordinateVolume ι) =
    ∏ i, ∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a i * star z ^ b i)

/-- Polar disintegration compares a homogeneous Gaussian integral with the
Gaussian mass and a normalized angular integral. -/
def H3 : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a b : ι → ℕ),
    (∫ x : EuclideanSpace ℂ ι, (Real.exp (-‖x‖ ^ 2) : ℂ) *
      ∏ i, x i ^ a i * star (x i) ^ b i ∂coordinateVolume ι) *
      (Real.Gamma (Fintype.card ι) : ℂ) =
    (∫ x : EuclideanSpace ℂ ι, (Real.exp (-‖x‖ ^ 2) : ℂ) ∂coordinateVolume ι) *
      (Real.Gamma ((Fintype.card ι : ℝ) + ((∑ i, (a i + b i) : ℕ) : ℝ) / 2) : ℂ) *
      (∫ x, ∏ i, x.1 i ^ a i * star (x.1 i) ^ b i ∂sphereProbability ι)

/-- The planar Gaussian has rotational cancellation and factorial diagonal moments. -/
def H4 : Prop :=
  ∀ a b : ℕ,
    (∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ b)) =
      if a = b then (Real.pi : ℂ) * (a.factorial : ℂ) else 0

section

private theorem measurable_unitary_entries {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Measurable (fun U : Unitary ι => U i j) := by
  have hm : Measurable (fun U : Unitary ι => fun i j => U i j) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)

private theorem measurable_reshape (d₁ d₂ : ℕ) :
    Measurable (reshape (m := Fin (d₁ + 1)) (n := Fin (d₂ + 1))) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply (i,j)).comp (MeasurableEquiv.toLp 2 _).symm.measurable

private theorem measurable_monomial (d₁ d₂ : ℕ) (a b : Index d₁ d₂ → ℕ) :
    Measurable (mixedMonomial a b) := by
  unfold mixedMonomial
  apply Finset.measurable_prod
  intro i hi
  have hm : Measurable (fun V : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ => V i.1 i.2) :=
    (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  exact (hm.pow_const _).mul ((Complex.continuous_conj.measurable.comp hm).pow_const _)

private theorem unitary_right {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure (Unitary ι)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (g : Unitary ι) : MeasurePreserving (· * g) μ μ := by
  letI : MeasurableMul₂ (Unitary ι) := ⟨by
    apply measurable_comap_iff.mpr
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    change Measurable (fun p : Unitary ι × Unitary ι => ∑ k, p.1 i k * p.2 k j)
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_unitary_entries i k).comp measurable_fst).mul
        ((measurable_unitary_entries k j).comp measurable_snd)⟩
  letI : MeasurableInv (Unitary ι) := ⟨by
    apply measurable_comap_iff.mpr
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    change Measurable (fun U : Unitary ι => star (U j i))
    exact Complex.continuous_conj.measurable.comp (measurable_unitary_entries j i)⟩
  have h := (measurePreserving_snd (μ := μ) (ν := μ)).comp
    (measurePreserving_mul_prod_inv μ μ)
  have hinv : MeasurePreserving (fun U : Unitary ι => U⁻¹) μ μ := by
    refine ⟨measurable_inv, ?_⟩
    calc
      μ.map Inv.inv = ((μ.prod μ).map Prod.fst).map Inv.inv := by
        rw [(measurePreserving_fst (μ := μ) (ν := μ)).map_eq]
      _ = _ := (Measure.map_map measurable_inv measurable_fst).trans h.map_eq
  simpa only [Function.comp_def, mul_inv_rev, inv_inv] using
    hinv.comp ((measurePreserving_mul_left μ g⁻¹).comp hinv)

private theorem orbit_law (h : H1) (d₁ d₂ : ℕ)
    (μ : Measure (Unitary (Index d₁ d₂))) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ.map (firstColumn d₁ d₂) = (sphereProbability (Index d₁ d₂)).map
      (fun x => reshape x.1) := by
  obtain ⟨hp, e, A, hA, hpres, htrans, hcol⟩ := h d₁ d₂
  let σ := sphereProbability (Index d₁ d₂)
  letI : IsProbabilityMeasure σ := hp
  have hAe : Measurable (fun U => A U e) := hA.comp (measurable_id.prodMk measurable_const)
  have horbit : μ.map (fun U => A U e) = σ := by
    ext s hs
    have hmeas : Measurable (fun p : Unitary (Index d₁ d₂) ×
        sphere (0 : EuclideanSpace ℂ (Index d₁ d₂)) 1 =>
        s.indicator (fun _ => (1 : ℝ≥0∞)) (A p.1 p.2)) :=
      (measurable_const.indicator hs).comp hA
    have hv (U) : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (A U x) ∂σ) = σ s := by
      calc
        _ = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂σ :=
          (hpres U).lintegral_comp (measurable_const.indicator hs)
        _ = _ := by rw [lintegral_indicator_const hs, one_mul]
    have hu (x) : (∫⁻ U, s.indicator (fun _ => (1 : ℝ≥0∞)) (A U x) ∂μ) =
        ∫⁻ U, s.indicator (fun _ => (1 : ℝ≥0∞)) (A U e) ∂μ := by
      obtain ⟨g, hg⟩ := htrans x
      simp_rw [hg]
      exact (unitary_right μ g).lintegral_comp ((measurable_const.indicator hs).comp hAe)
    have hh := lintegral_lintegral_swap (μ := μ) (ν := σ)
      (f := fun U x => s.indicator (fun _ => (1 : ℝ≥0∞)) (A U x)) hmeas.aemeasurable
    simp_rw [hv, hu, lintegral_const, measure_univ, mul_one] at hh
    rw [Measure.map_apply hAe hs, hh, lintegral_indicator_const_comp hAe hs, one_mul]
  have hR : Measurable (fun x : sphere (0 : EuclideanSpace ℂ (Index d₁ d₂)) 1 => reshape x.1) :=
    (measurable_reshape d₁ d₂).comp measurable_subtype_coe
  change μ.map _ = σ.map _
  rw [← horbit, Measure.map_map hR hAe]
  congr 1
  exact (funext hcol).symm

private theorem angular_moment (h₂ : H2) (h₃ : H3) (h₄ : H4)
    (ι : Type) [Fintype ι] [Nonempty ι] (a b : ι → ℕ) [Decidable (a = b)] :
    (∫ x, ∏ i, x.1 i ^ a i * star (x.1 i) ^ b i ∂sphereProbability ι) =
      if a = b then ((∏ i, (a i).factorial : ℕ) : ℂ) *
        (Nat.factorial (Fintype.card ι - 1) : ℂ) /
        (Nat.factorial (Fintype.card ι - 1 + ∑ i, a i) : ℂ)
      else 0 := by
  classical
  have hm := h₃ ι a b
  have hg := h₂ ι a b
  have hmass : (∫ x : EuclideanSpace ℂ ι, (Real.exp (-‖x‖ ^ 2) : ℂ) ∂coordinateVolume ι) =
      (Real.pi : ℂ) ^ Fintype.card ι := by
    have h00 := h₄ 0 0
    simp only [pow_zero, mul_one, ite_true, Nat.factorial_zero, Nat.cast_one] at h00
    simpa only [pow_zero, mul_one, Finset.prod_const_one, Finset.prod_const, Finset.card_univ,
      h00, ite_true]
      using h₂ ι (fun _ => 0) (fun _ => 0)
  rw [hg, hmass] at hm
  unfold H4 at h₄
  simp_rw [h₄] at hm
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hπ : (Real.pi : ℂ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  split_ifs with hab
  · subst b
    simp only [ite_true] at hm
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hm
    have hcast : (Real.Gamma (Fintype.card ι) : ℂ) =
        (Nat.factorial (Fintype.card ι - 1) : ℂ) := by
      have h : ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 = (Fintype.card ι : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (show 1 ≤ Fintype.card ι by omega)
      rw [← h, Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]
    have hsum : (Fintype.card ι : ℝ) + ((∑ i, (a i + a i) : ℕ) : ℝ) / 2 =
        ((Fintype.card ι - 1 + ∑ i, a i : ℕ) : ℝ) + 1 := by
      rw [Finset.sum_add_distrib]
      push_cast [Nat.cast_sub (show 1 ≤ Fintype.card ι by omega)]
      ring
    rw [hcast, hsum, Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast, ← Nat.cast_prod] at hm
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).2
    apply mul_left_cancel₀ hπ
    calc
      _ = (Real.pi : ℂ) ^ Fintype.card ι * (Nat.factorial _ *
          (∫ x, ∏ i, x.1 i ^ a i * star (x.1 i) ^ a i ∂sphereProbability ι)) := by ring
      _ = _ := by rw [← mul_assoc, ← hm, mul_assoc]
  · have hdiff : ∃ i, a i ≠ b i := by simpa [funext_iff] using hab
    obtain ⟨i, hi⟩ := hdiff
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul] at hm
    have hr : 0 < (Fintype.card ι : ℝ) + ((∑ i, (a i + b i) : ℕ) : ℝ) / 2 := by
      positivity
    exact (mul_eq_zero.mp hm.symm).resolve_left
      (mul_ne_zero hπ (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hr).ne'))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_429674.main := by
  classical
  intro h₁ h₂ h₃ h₄ d₁ d₂ μ _ _
  have hlaw := orbit_law h₁ d₁ d₂ μ
  refine ⟨hlaw, ?_⟩
  intro a b
  have hC : Measurable (firstColumn d₁ d₂) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_unitary_entries (i,j) (0,0)
  have hR : Measurable (fun x : sphere (0 : EuclideanSpace ℂ (Index d₁ d₂)) 1 => reshape x.1) :=
    (measurable_reshape d₁ d₂).comp measurable_subtype_coe
  rw [← integral_map hC.aemeasurable (measurable_monomial d₁ d₂ a b).aestronglyMeasurable,
    hlaw, integral_map hR.aemeasurable (measurable_monomial d₁ d₂ a b).aestronglyMeasurable]
  simpa [Function.comp_def, reshape, mixedMonomial, Index, Fintype.card_prod] using
    angular_moment h₂ h₃ h₄ (Index d₁ d₂) a b

end

end OMA.R_mo_429674_R1
