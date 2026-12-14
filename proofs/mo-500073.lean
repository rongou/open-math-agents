import OMAStatements.S_mo_500073

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace Pointwise

namespace MO500073Aux

open OMA.S_mo_500073

private abbrev q0 := EuclideanSpace ℝ (Fin 1)

private def q1 : Set q0 := {x : q0 | 0 < x 0 ∧ x 0 < 1}

private noncomputable def q2 (x : q0) : ℝ := (x 0)⁻¹ - 1

private noncomputable def q3 (x : q0) : ℝ := 2 * ((x 0)⁻¹ - 1)

private lemma q4 : IsOpen q1 :=
  (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
    (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const)

private lemma q5 : Bornology.IsBounded q1 := by
  refine (Metric.isBounded_ball (x := (0 : q0)) (r := 2)).subset fun x hx => ?_
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private lemma q6 : Convex ℝ q1 := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      simp [hab, hy.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.1, hy.1, mul_nonneg hb hy.1.le]
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      simp [hab, hy.2]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : a * x 0 < a := by simpa using mul_lt_mul_of_pos_left hx.2 ha_pos
      have h2 : b * y 0 ≤ b := mul_le_of_le_one_right hb hy.2.le
      linarith

private lemma q7 : ConvexOn ℝ q1 q2 := by
  refine ⟨q6, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [q2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hx0 : 0 < x 0 := hx.1
  have hy0 : 0 < y 0 := hy.1
  have hden : 0 < a * x 0 + b * y 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      nlinarith
    · nlinarith [mul_nonneg hb hy0.le]
  have hinv : (a * x 0 + b * y 0)⁻¹ ≤ a * (x 0)⁻¹ + b * (y 0)⁻¹ := by
    rw [← sub_nonneg]
    have hid : a * (x 0)⁻¹ + b * (y 0)⁻¹ - (a * x 0 + b * y 0)⁻¹ =
        a * b * (x 0 - y 0) ^ 2 / (x 0 * y 0 * (a * x 0 + b * y 0)) := by
      field_simp [hx0.ne', hy0.ne', hden.ne']
      calc (a * y 0 + x 0 * b) * (a * x 0 + b * y 0) - x 0 * y 0
          = (a + b) ^ 2 * x 0 * y 0 - x 0 * y 0 + a * b * (x 0 - y 0) ^ 2 := by ring
        _ = a * b * (x 0 - y 0) ^ 2 := by rw [hab]; ring
    rw [hid]
    exact div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hx0.le hy0.le) hden.le)
  nlinarith

private lemma q8 : ConvexOn ℝ q1 q3 := by
  refine ⟨q6, fun x hx y hy a b ha hb hab => ?_⟩
  have h := q7.2 hx hy ha hb hab
  simp only [q3, q2, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at h ⊢
  nlinarith

private lemma q9 (x : q0) (hx : x ∈ frontier q1) :
    x 0 = 0 ∨ x 0 = 1 := by
  have hcl : x ∈ closure q1 := hx.1
  have hnot : x ∉ interior q1 := hx.2
  rw [q4.interior_eq] at hnot
  have hclosed : IsClosed {y : q0 | 0 ≤ y 0 ∧ y 0 ≤ 1} :=
    (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isClosed_le (EuclideanSpace.proj 0).continuous continuous_const)
  have hsub : closure q1 ⊆ {y : q0 | 0 ≤ y 0 ∧ y 0 ≤ 1} :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩) hclosed
  obtain ⟨h0, h1⟩ := hsub hcl
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · exact Or.inl h0'.symm
  · rcases eq_or_lt_of_le h1 with h1' | h1'
    · exact Or.inr h1'
    · exact absurd ⟨h0', h1'⟩ hnot

private lemma q10 (f : q0 → ℝ) (x : q0) (hx : x ∈ frontier q1)
    (hcf : ContinuousAt f x) (hf0 : f x = 0) :
    lowerEnvelope q1 f x = 0 := by
  have : (𝓝[q1] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hx)
  have htend : Tendsto (fun y => (f y : EReal)) (𝓝[q1] x) (𝓝 (0 : EReal)) := by
    have hfx : ((f x : ℝ) : EReal) = 0 := by simp [hf0]
    rw [← hfx]
    exact (EReal.tendsto_coe.mpr hcf).mono_left nhdsWithin_le_nhds
  exact htend.liminf_eq

private lemma q11 (x : q0) (hx : x ∈ frontier q1) (hx0 : x 0 = 0) :
    lowerEnvelope q1 q2 x = ⊤ := by
  have : (𝓝[q1] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hx)
  by_contra hne
  have htop : lowerEnvelope q1 q2 x < ⊤ := lt_top_iff_ne_top.mpr hne
  have hnonneg : 0 ≤ lowerEnvelope q1 q2 x := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    refine eventually_nhdsWithin_of_forall fun y hy => ?_
    norm_cast
    have hy0 : 0 < y 0 := hy.1
    have hy1 : y 0 < 1 := hy.2
    have hinv : 1 ≤ (y 0)⁻¹ := one_le_inv₀ hy0 |>.mpr hy1.le
    dsimp [q2]
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, lowerEnvelope q1 q2 x = (r : EReal) :=
    ⟨(lowerEnvelope q1 q2 x).toReal,
      (EReal.coe_toReal htop.ne (ne_bot_of_le_ne_bot (by simp) hnonneg)).symm⟩
  let M : ℝ := max r 0 + 1
  have hMpos : 0 < M + 1 := by positivity
  have hbig : (M : EReal) ≤ lowerEnvelope q1 q2 x := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    refine eventually_nhdsWithin_iff.mpr ?_
    refine eventually_of_mem (Metric.ball_mem_nhds x (one_div_pos.mpr hMpos)) fun y hyb hyΩ => ?_
    rw [Metric.mem_ball] at hyb
    have hdist : |y 0 - x 0| ≤ dist y x := by
      have : |y 0 - x 0| = ‖(y - x) 0‖ := by simp [Real.norm_eq_abs]
      rw [this, dist_eq_norm]
      exact PiLp.norm_apply_le (y - x) 0
    have hy0_lt : y 0 < 1 / (M + 1) := by
      have : y 0 - x 0 ≤ |y 0 - x 0| := le_abs_self _
      linarith
    have hy0_pos : 0 < y 0 := hyΩ.1
    have hinv : M + 1 < (y 0)⁻¹ :=
      (lt_inv_comm₀ hy0_pos hMpos).mp (by simpa [one_div] using hy0_lt)
    norm_cast
    dsimp [q2]
    linarith
  rw [hr] at hbig
  have hrM : M ≤ r := EReal.coe_le_coe_iff.mp hbig
  have : r + 1 ≤ M := by simp [M]
  linarith

private lemma q12 (s : Set q0) :
    mongeAmpereMass q1 q2 s ≤ mongeAmpereMass q1 q3 s := by
  let A : Set q0 := {p | ∃ x ∈ s ∩ q1, ∀ y ∈ q1,
    q2 x + inner ℝ p (y - x) ≤ q2 y}
  let B : Set q0 := {p | ∃ x ∈ s ∩ q1, ∀ y ∈ q1,
    q3 x + inner ℝ p (y - x) ≤ q3 y}
  have hB : B = (2 : ℝ) • A := by
    ext p
    simp only [B, A, Set.mem_smul_set, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨(2⁻¹ : ℝ) • p, ⟨x, hx, fun y hy => ?_⟩, ?_⟩
      · have h := hxy y hy
        simp only [q3, q2] at h ⊢
        rw [inner_smul_left]
        norm_num at h ⊢
        linarith
      · ext i; simp
    · rintro ⟨q, ⟨x, hx, hxy⟩, rfl⟩
      refine ⟨x, hx, fun y hy => ?_⟩
      have h := hxy y hy
      simp only [q3, q2] at h ⊢
      rw [inner_smul_left]
      norm_num at h ⊢
      linarith
  change volume A ≤ volume B
  rw [hB, MeasureTheory.Measure.addHaar_smul volume (2 : ℝ) A]
  have hcoef : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |(2 : ℝ)| ^ Module.finrank ℝ q0 := by
    simp
  simpa using mul_le_mul_left hcoef (volume A)

end MO500073Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500073.main) := by
  intro hmain
  have h := hmain 1 zero_lt_one MO500073Aux.q1 MO500073Aux.q3 MO500073Aux.q2
    MO500073Aux.q4 MO500073Aux.q5
    MO500073Aux.q8 MO500073Aux.q7
    (fun x hx => ?_) (fun s _ _ => MO500073Aux.q12 s)
  · let x₀ : MO500073Aux.q0 := WithLp.toLp 2 ![1 / 2]
    have hx₀ : x₀ ∈ MO500073Aux.q1 := by
      simp [MO500073Aux.q1, x₀]
      norm_num
    have hle := h x₀ hx₀
    simp only [MO500073Aux.q3, MO500073Aux.q2, x₀] at hle
    norm_num at hle
  · rcases MO500073Aux.q9 x hx with hx0 | hx1
    · rw [MO500073Aux.q11 x hx hx0]
      exact le_top
    · have hcont_v : ContinuousAt MO500073Aux.q2 x :=
        ((EuclideanSpace.proj 0).continuous.continuousAt.inv₀ (by simp [hx1])).sub
          continuousAt_const
      have hcont_u : ContinuousAt MO500073Aux.q3 x :=
        continuousAt_const.mul hcont_v
      have hv0 : MO500073Aux.q2 x = 0 := by simp [MO500073Aux.q2, hx1]
      have hu0 : MO500073Aux.q3 x = 0 := by simp [MO500073Aux.q3, hx1]
      rw [MO500073Aux.q10 MO500073Aux.q3 x hx hcont_u hu0,
        MO500073Aux.q10 MO500073Aux.q2 x hx hcont_v hv0]
