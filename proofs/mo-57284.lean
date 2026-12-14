import OMAStatements.S_mo_57284

namespace OMA.S_mo_57284_proof

open MeasureTheory ProbabilityTheory Set OMA.S_mo_57284
open scoped ProbabilityTheory

lemma part1
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (η ξ : Ω → ℝ) (q : Quote) (μ v x p : ℝ)
    (hη2 : MemLp η 2 P) (hξ2 : MemLp ξ 2 P) (hind : η ⟂ᵢ[P] ξ)
    (hη0 : (∫ ω, η ω ∂P) = 0) (hξ0 : (∫ ω, ξ ω ∂P) = 0) :
    let Y := fun ω => value q (v + η ω) (x + μ * (v - p) + ξ ω)
    (∫ ω, Y ω ∂P) = meanNext μ q v x p ∧
    Var[Y; P] = varianceNext (Var[η; P]) (Var[ξ; P]) q := by
  intro Y
  have hY_eq : Y = fun ω => meanNext μ q v x p + (q.fundamental * η ω + q.inventory * ξ ω) := by
    ext ω
    simp only [Y, meanNext, value]
    ring
  have hη1 : Integrable η P := hη2.integrable one_le_two
  have hξ1 : Integrable ξ P := hξ2.integrable one_le_two
  have hlin1 : Integrable (fun ω => q.fundamental * η ω + q.inventory * ξ ω) P :=
    (hη1.const_mul q.fundamental).add (hξ1.const_mul q.inventory)
  have hmean : (∫ ω, Y ω ∂P) = meanNext μ q v x p := by
    rw [hY_eq, integral_add (integrable_const _) hlin1,
      integral_add (hη1.const_mul _) (hξ1.const_mul _),
      integral_const_mul, integral_const_mul, hη0, hξ0]
    simp
  have h1m : MemLp (fun ω => q.fundamental * η ω) 2 P := hη2.const_mul q.fundamental
  have h2m : MemLp (fun ω => q.inventory * ξ ω) 2 P := hξ2.const_mul q.inventory
  have hind' : (fun ω => q.fundamental * η ω) ⟂ᵢ[P] (fun ω => q.inventory * ξ ω) :=
    hind.comp (continuous_const_mul q.fundamental).measurable
      (continuous_const_mul q.inventory).measurable
  have hvar : Var[Y; P] = varianceNext (Var[η; P]) (Var[ξ; P]) q := by
    rw [hY_eq]
    show Var[fun ω => meanNext μ q v x p + ((fun ω => q.fundamental * η ω) +
      (fun ω => q.inventory * ξ ω)) ω; P] = _
    rw [variance_const_add (h1m.add h2m).aestronglyMeasurable,
      hind'.variance_add h1m h2m, variance_const_mul, variance_const_mul]
    rfl
  exact ⟨hmean, hvar⟩

lemma part2
    (δ μ risk interest vv vx : ℝ) (next : Quote)
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hr : 0 ≤ risk) (hvv : 0 ≤ vv) (hvx : 0 ≤ vx)
    (hni : 0 ≤ next.inventory) :
    0 ≤ (backward δ μ risk interest vv vx next).inventory ∧
    ∀ v x p,
      (reduced δ μ risk interest vv vx next v x p ↔
        p = value (backward δ μ risk interest vv vx next) v x) ∧
      (x ≠ 0 →
        (original δ μ risk interest vv vx next v x p ↔
          p = value (backward δ μ risk interest vv vx next) v x)) := by
  have hD_pos : 0 < 1 + δ * μ * next.inventory := by positivity
  have hvar_nonneg : 0 ≤ varianceNext vv vx next := by
    unfold varianceNext
    positivity
  refine ⟨?_, ?_⟩
  · unfold backward
    positivity
  · intro v x p
    have hred : reduced δ μ risk interest vv vx next v x p ↔
        p = value (backward δ μ risk interest vv vx next) v x := by
      unfold reduced meanNext value backward
      have hD_ne : 1 + δ * μ * next.inventory ≠ 0 := hD_pos.ne'
      constructor <;> intro h
      · field_simp
        linarith
      · field_simp at h
        linarith
    refine ⟨hred, ?_⟩
    intro hx
    rw [← hred]
    unfold original reduced
    constructor <;> intro h
    · apply mul_left_cancel₀ hx
      linarith
    · linear_combination x * h

lemma part3
    (δ μ risk interest vv vx : ℝ) (q : Quote) :
    equilibrium δ μ risk interest vv vx q ↔ affineFixed δ μ risk interest vv vx q := by
  constructor
  · intro heq
    have h1 := heq 0 1
    have hm1 := heq 0 (-1)
    have h11 := heq 1 1
    unfold original meanNext value varianceNext at h1 hm1 h11
    unfold affineFixed denominator varianceNext
    refine ⟨by linear_combination (h1 - hm1) / 2, by linear_combination h11 - h1,
      by linear_combination (h1 + hm1) / 2⟩
  · intro haf v x
    unfold affineFixed denominator varianceNext at haf
    unfold original meanNext value varianceNext
    linear_combination x * haf.1 + x * v * haf.2.1 + x ^ 2 * haf.2.2

lemma part4
    (δ μ risk interest vv vx : ℝ) (hδ : δ < 1) :
    equilibrium δ μ risk interest vv vx ⟨δ * interest / (1 - δ), 0, 0⟩ ∧
    ∀ q, equilibrium δ μ risk interest vv vx q → q.fundamental ≠ 1 := by
  have h1δ : 1 - δ ≠ 0 := by intro h; linarith
  refine ⟨?_, ?_⟩
  · rw [part3]
    unfold affineFixed denominator varianceNext
    refine ⟨?_, by simp, by simp⟩
    simp only [mul_zero, add_zero]
    try field_simp
  · intro q hq hf
    rw [part3] at hq
    unfold affineFixed denominator at hq
    have h := hq.2.1
    rw [hf] at h
    linarith

lemma scaled_iff (δ μ risk interest vv vx y : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ : 0 < μ)
    (hy : 0 < y) :
    affineFixed δ μ risk interest vv vx (scaledQuote δ μ interest y) ↔
      cubic (α δ μ risk vx) (β δ μ risk vv) y := by
  have h1δ : (1 - δ) ≠ 0 := by intro h; linarith
  have hk : δ * μ ≠ 0 := by positivity
  have hy1 : (1 + y) ≠ 0 := by positivity
  have hD : denominator δ μ (scaledQuote δ μ interest y) = (1 - δ) * (1 + y) := by
    unfold denominator scaledQuote
    dsimp only
    try field_simp
    try ring
  have hid : (1 - δ) * (1 + y) * ((1 - δ) * y / (δ * μ)) - risk * ((y / (1 + y))^2 * vv
      + ((1 - δ) * y / (δ * μ))^2 * vx)
      = (1 - δ)^2 * y / (δ * μ * (1 + y)^2) * ((1 + (1 - risk * vx / (δ * μ)) * y) * (1 + y)^2
        - risk * vv * (δ * μ) / (1 - δ)^2 * y) := by
    field_simp
    ring
  have hK : (1 - δ)^2 * y / (δ * μ * (1 + y)^2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1δ) hy.ne') (by positivity)
  unfold affineFixed cubic α β varianceNext
  rw [hD]
  simp only [scaledQuote]
  constructor
  · rintro ⟨-, -, h3⟩
    have h0 := sub_eq_zero.mpr h3
    rw [hid] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hK)
  · intro hc
    refine ⟨?_, ?_, ?_⟩
    · field_simp
    · field_simp
    · apply sub_eq_zero.mp
      rw [hid, sub_eq_zero.mpr hc, mul_zero]

lemma part5
    (δ μ risk interest vv vx : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ : 0 < μ)
    (q : Quote) (hq : 0 < q.inventory) :
    equilibrium δ μ risk interest vv vx q ↔
      ∃ y, 0 < y ∧ q = scaledQuote δ μ interest y ∧
        cubic (α δ μ risk vx) (β δ μ risk vv) y := by
  have h1δ : 0 < 1 - δ := by linarith
  have h1δne : 1 - δ ≠ 0 := h1δ.ne'
  have hk : δ * μ ≠ 0 := by positivity
  rw [part3]
  constructor
  · intro haf
    obtain ⟨a, b, c⟩ := q
    simp only at hq
    have hy : 0 < δ * μ * c / (1 - δ) := div_pos (by positivity) h1δ
    have hyc : (1 - δ) * (δ * μ * c / (1 - δ)) = δ * μ * c := by field_simp
    have hqe : (⟨a, b, c⟩ : Quote) = scaledQuote δ μ interest (δ * μ * c / (1 - δ)) := by
      generalize δ * μ * c / (1 - δ) = y at hy hyc
      unfold affineFixed denominator at haf
      simp only at haf
      have hD : 1 - δ + δ * μ * c = (1 - δ) * (1 + y) := by linear_combination (-1 : ℝ) * hyc
      rw [hD] at haf
      obtain ⟨ha, hb, hc⟩ := haf
      unfold scaledQuote
      have hy1 : 1 + y ≠ 0 := by positivity
      simp only [Quote.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [eq_div_iff (mul_ne_zero h1δne hy1)]; linear_combination ha
      · rw [eq_div_iff hy1]
        have h0 : (1 - δ) * (b * (1 + y) - y) = 0 := by linear_combination hb - hyc
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h1δne)
      · rw [eq_div_iff hk]; linear_combination (-1 : ℝ) * hyc
    refine ⟨_, hy, hqe, ?_⟩
    rw [hqe] at haf
    exact (scaled_iff δ μ risk interest vv vx _ hδ0 hδ1 hμ hy).mp haf
  · rintro ⟨y, hy, rfl, hcub⟩
    exact (scaled_iff δ μ risk interest vv vx y hδ0 hδ1 hμ hy).mpr hcub

lemma ivt_down (b l h : ℝ) (hlh : l ≤ h) (hl : 0 ≤ (1 + 1 * l) * (1 + l) ^ 2 - b * l)
    (hh : (1 + 1 * h) * (1 + h) ^ 2 - b * h ≤ 0) :
    ∃ c ∈ Icc l h, (1 + 1 * c) * (1 + c) ^ 2 - b * c = 0 := by
  have hc : ContinuousOn (fun y : ℝ => (1 + 1 * y) * (1 + y) ^ 2 - b * y) (Icc l h) :=
    Continuous.continuousOn (by fun_prop)
  exact intermediate_value_Icc' hlh hc ⟨hh, hl⟩

lemma ivt_up (b l h : ℝ) (hlh : l ≤ h) (hl : (1 + 1 * l) * (1 + l) ^ 2 - b * l ≤ 0)
    (hh : 0 ≤ (1 + 1 * h) * (1 + h) ^ 2 - b * h) :
    ∃ c ∈ Icc l h, (1 + 1 * c) * (1 + c) ^ 2 - b * c = 0 := by
  have hc : ContinuousOn (fun y : ℝ => (1 + 1 * y) * (1 + y) ^ 2 - b * y) (Icc l h) :=
    Continuous.continuousOn (by fun_prop)
  exact intermediate_value_Icc hlh hc ⟨hl, hh⟩

lemma part6 (b : ℝ) : (∃ y, 0 < y ∧ cubic 1 b y) ↔ 27/4 ≤ b := by
  unfold cubic
  constructor
  · rintro ⟨y, hy, h⟩
    by_contra hb
    have hb' : b < 27/4 := lt_of_not_ge hb
    nlinarith [mul_nonneg (sq_nonneg (y - 1/2)) (le_of_lt (by linarith : (0:ℝ) < y + 4)),
      mul_pos hy (sub_pos.mpr hb')]
  · intro hb
    obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := ivt_down b 0 (1/2) (by norm_num) (by norm_num)
      (by nlinarith)
    refine ⟨c, ?_, by linarith⟩
    rcases hc0.lt_or_eq with h | h
    · exact h
    · subst h; norm_num at hc

lemma part7 (y : ℝ) (hy : 0 < y) : cubic 1 (27/4) y ↔ y = 1/2 := by
  unfold cubic
  constructor
  · intro h
    have h0 : (y - 1/2)^2 * (y + 4) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linarith
    · linarith
  · rintro rfl; norm_num

lemma part8 (b : ℝ) (hb : 27/4 < b) :
    (∃ y, 0 < y ∧ y < 1/2 ∧ cubic 1 b y) ∧ (∃ y, 1/2 < y ∧ cubic 1 b y) := by
  unfold cubic
  constructor
  · obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := ivt_down b 0 (1/2) (by norm_num) (by norm_num)
      (by nlinarith)
    refine ⟨c, ?_, ?_, by linarith⟩
    · rcases hc0.lt_or_eq with h | h
      · exact h
      · subst h; norm_num at hc
    · rcases hc1.lt_or_eq with h | h
      · exact h
      · subst h; norm_num at hc; linarith
  · obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := ivt_up b (1/2) b (by linarith) (by nlinarith)
      (by nlinarith [sq_nonneg b])
    refine ⟨c, ?_, by linarith⟩
    rcases hc0.lt_or_eq with h | h
    · exact h
    · subst h; norm_num at hc; linarith

lemma part9 (b u v w : ℝ) (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (h1 : cubic 1 b u) (h2 : cubic 1 b v) : ¬ cubic 1 b w := by
  intro h3
  unfold cubic at *
  have e1 : (u - v) * (u^2 + u*v + v^2 + 3*(u+v) + 3 - b) = 0 := by linear_combination h1 - h2
  have e2 : (u - w) * (u^2 + u*w + w^2 + 3*(u+w) + 3 - b) = 0 := by linear_combination h1 - h3
  have A := (mul_eq_zero.mp e1).resolve_left (by intro h; linarith)
  have B := (mul_eq_zero.mp e2).resolve_left (by intro h; linarith)
  have e3 : (v - w) * (u + v + w + 3) = 0 := by linear_combination A - B
  rcases mul_eq_zero.mp e3 with h | h <;> linarith

lemma part10 (interest : ℝ) :
      equilibrium (1/2) 1 1 interest (18/7) (5/14) (scaledQuote (1/2) 1 interest (1/2)) ∧
      equilibrium (1/2) 1 1 interest (18/7) (5/14) (scaledQuote (1/2) 1 interest 1) ∧
      (scaledQuote (1/2) 1 interest (1/2)).inventory ≠
        (scaledQuote (1/2) 1 interest 1).inventory ∧
      |1-(scaledQuote (1/2) 1 interest (1/2)).inventory| < 1 ∧
      |1-(scaledQuote (1/2) 1 interest 1).inventory| < 1 := by
  have key : ∀ y : ℝ, 0 < y → cubic (α (1/2) 1 1 (5/14)) (β (1/2) 1 1 (18/7)) y →
      equilibrium (1/2) 1 1 interest (18/7) (5/14) (scaledQuote (1/2) 1 interest y) :=
    fun y hy hc => (part3 _ _ _ _ _ _ _).mpr
      ((scaled_iff _ _ _ _ _ _ y (by norm_num) (by norm_num) (by norm_num) hy).mpr hc)
  refine ⟨key _ (by norm_num) ?_, key _ (by norm_num) ?_, ?_, ?_, ?_⟩
  · unfold cubic α β; norm_num
  · unfold cubic α β; norm_num
  · simp only [scaledQuote]; norm_num
  · simp only [scaledQuote]; rw [abs_lt]; constructor <;> norm_num
  · simp only [scaledQuote]; rw [abs_lt]; constructor <;> norm_num

end OMA.S_mo_57284_proof

open OMA.S_mo_57284_proof in
theorem OMA.solution : type_of% @OMA.S_mo_57284.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ η ξ q μ v x p h1 h2 h3 h4 h5
    exact part1 P η ξ q μ v x p h1 h2 h3 h4 h5
  · intro δ μ risk interest vv vx next h1 h2 h3 h4 h5 h6
    exact part2 δ μ risk interest vv vx next h1 h2 h3 h4 h5 h6
  · exact part3
  · intro δ μ risk interest vv vx h
    exact part4 δ μ risk interest vv vx h
  · intro δ μ risk interest vv vx h1 h2 h3 q hq
    exact part5 δ μ risk interest vv vx h1 h2 h3 q hq
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
