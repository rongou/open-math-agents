import FormalConjectures.Paper.RiemannZetaZeros
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Separating frequency from multiplicity for zeros of Dirichlet L-functions

Count common zeros of L and L' just once, and control the mass in high
multiplicities separately. For any cutoff K we prove

    N - Nd ≤ K * (number of common zeros) + (mass above K).

Both inputs are necessary as well. A bounded second moment is sufficient for
the tail input, with no sharp constant required. All windows are dyadic.
-/

namespace OMA.R_DirichletCharacter_distinct_prop_one_hundred_R3

open ZetaZeros Filter DirichletCharacter Set
open scoped Classical

/-- Sparsity of common zeros, with no multiplicity weights. -/
def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      let f := LFunction χ
      ({z ∈ nontrivialZeros f T (2 * T) | deriv f z = 0}.ncard : ℝ) ≤
        ε * N f T (2 * T)

/-- Uniform integrability of the orders. The cutoff is independent of T. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ T : ℝ in atTop,
      let f := LFunction χ
      (Complex.zeroCountOn f {z ∈ nontrivialZeros f T (2 * T) |
        K < analyticOrderNatAt f z} : ℝ) ≤ ε * N f T (2 * T)

/-- On the upper half-plane there is no pole, even for the principal character.
Nonvanishing at 1+i excludes infinite orders throughout this connected domain. -/
lemma window {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros (LFunction χ) T (2 * T)).Finite ∧
    ∀ z ∈ nontrivialZeros (LFunction χ) T (2 * T),
      0 < analyticOrderNatAt (LFunction χ) z ∧
      (deriv (LFunction χ) z = 0 ↔ 1 < analyticOrderNatAt (LFunction χ) z) := by
  let U := {z : ℂ | 0 < z.im}
  have away (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    rintro rfl
    simp [U] at hz
  have ha : AnalyticOnNhd ℂ (LFunction χ) U := by
    have hd : DifferentiableOn ℂ (LFunction χ) U :=
      fun z hz => (differentiableAt_LFunction χ z (.inl (away z hz))).differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)
  have hc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hi : 1 + Complex.I ∈ U := by simp [U]
  have hn : LFunction χ (1 + Complex.I) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re χ (.inr (away _ hi)) (by simp)
  constructor
  · let B : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc T (2 * T)
    have hB : IsCompact B := isCompact_Icc.reProdIm isCompact_Icc
    have sub : B ⊆ U := fun _ hz => hT.trans_le hz.2.1
    have he := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected hc).resolve_left
      (fun h => hn (h hi))
    have hfin : (B \ {z | LFunction χ z ≠ 0}).Finite :=
      hB.finite_sdiff_of_mem_codiscreteWithin (Filter.codiscreteWithin_mono sub he)
    exact hfin.subset fun z hz =>
      ⟨⟨⟨hz.2.1.le, hz.2.2.1.le⟩, ⟨hz.2.2.2.1.le, hz.2.2.2.2⟩⟩, fun h => h hz.1⟩
  · intro z hz
    have hu : z ∈ U := hT.trans hz.2.2.2.1
    have hf := ha z hu
    have hnt := ha.analyticOrderAt_ne_top_of_isPreconnected hc hi hu
      (by rw [(ha _ hi).analyticOrderAt_eq_zero.mpr hn]; simp)
    have hm := Nat.cast_analyticOrderNatAt hnt
    have hp : 0 < analyticOrderNatAt (LFunction χ) z := by
      exact Nat.pos_of_ne_zero fun h => (hf.analyticOrderAt_ne_zero.mpr hz.1)
        (by rw [← hm, h, Nat.cast_zero])
    refine ⟨hp, ?_⟩
    have hzero : LFunction χ z = 0 := hz.1
    constructor
    · intro hd
      have hh : (2 : ℕ) ≤ analyticOrderAt (LFunction χ) z := by
        apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
        intro i hi'
        interval_cases i <;> simp [hzero, hd]
      rw [← hm] at hh
      exact_mod_cast hh
    · intro hg
      by_contra h
      have ho := hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero h
      simp [analyticOrderNatAt, ho] at hg

/-- The two inequalities in opposite directions hold before taking any limits. -/
lemma finite_bounds (Z : Finset ℂ) (m : ℂ → ℕ) (p : ℂ → Prop) [DecidablePred p]
    (hp : ∀ z ∈ Z, 0 < m z ∧ (p z ↔ 1 < m z)) (K : ℕ) :
    (∑ z ∈ Z, m z) ≤ Z.card + K * (Z.filter p).card +
        (∑ z ∈ Z.filter (fun z => K < m z), m z) ∧
    Z.card + (Z.filter p).card ≤ (∑ z ∈ Z, m z) ∧
    2 * Z.card + (∑ z ∈ Z.filter (fun z => 1 < m z), m z) ≤
        2 * (∑ z ∈ Z, m z) := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun z hz => ?_, Finset.sum_le_sum fun z hz => ?_,
    Finset.sum_le_sum fun z hz => ?_⟩
  all_goals
    obtain ⟨hpos, hiff⟩ := hp z hz
    split_ifs <;> grind

/-- A second moment estimate controls the high multiplicity tail. -/
lemma tail_bound (Z : Finset ℂ) (m : ℂ → ℕ) (K : ℕ) :
    K * (∑ z ∈ Z.filter (fun z => K < m z), m z) ≤ ∑ z ∈ Z, m z ^ 2 := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · rename_i h
    exact (Nat.mul_le_mul_right _ h.le).trans_eq (sq _).symm
  · simp

lemma counts {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {T : ℝ} (hT : 0 < T)
    (K : ℕ) :
    let f := LFunction χ
    let S := nontrivialZeros f T (2 * T)
    let c := {z ∈ S | deriv f z = 0}.ncard
    let tail := fun k : ℕ => Complex.zeroCountOn f {z ∈ S | k < analyticOrderNatAt f z}
    let n := N f T (2 * T)
    let d := Nd f T (2 * T)
    n ≤ d + K * c + tail K ∧ d + c ≤ n ∧ 2 * d + tail 1 ≤ 2 * n := by
  obtain ⟨hs, hp⟩ := window χ hT
  let Z := hs.toFinset
  have he : (Z : Set ℂ) = nontrivialZeros (LFunction χ) T (2 * T) := hs.coe_toFinset
  have hf (p : ℂ → Prop) [DecidablePred p] :
      {z ∈ (Z : Set ℂ) | p z} = (↑(Z.filter p) : Set ℂ) := by
    ext z
    simp
  dsimp only
  unfold N Nd Complex.zeroCountOn
  rw [← he, hf, hf, hf]
  simp only [finsum_mem_coe_finset, Set.ncard_coe_finset]
  exact finite_bounds Z (analyticOrderNatAt (LFunction χ)) (fun z => deriv (LFunction χ) z = 0)
    (fun z hz => hp z (he ▸ (show z ∈ (Z : Set ℂ) from hz))) K

/-- The tail condition follows from any O(N) bound for the sum of squares
of the orders, even if its constant depends on the character. -/
lemma tail_of_second_moment
    (h : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
      ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
        (Z : Set ℂ) = nontrivialZeros (LFunction χ) T (2 * T) →
        ((∑ z ∈ Z, (analyticOrderNatAt (LFunction χ) z) ^ 2 : ℕ) : ℝ) ≤
          C * N (LFunction χ) T (2 * T)) : H2 := by
  intro M _ χ hχ ε hε
  obtain ⟨C, hC⟩ := h M χ hχ
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 (C / ε))
  have hk : 0 < (K : ℝ) := (le_max_left _ _).trans_lt hK
  have hc : C ≤ (K : ℝ) * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hK) |>.le
  refine ⟨K, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with T hm hT
  let Z := (window χ hT).1.toFinset
  have he : (Z : Set ℂ) = nontrivialZeros (LFunction χ) T (2 * T) := Set.Finite.coe_toFinset _
  specialize hm Z he
  let m := analyticOrderNatAt (LFunction χ)
  have he' : {z ∈ nontrivialZeros (LFunction χ) T (2 * T) | K < m z} =
      (↑(Z.filter (fun z => K < m z)) : Set ℂ) := by
    rw [← he]
    ext z
    simp
  dsimp only
  unfold Complex.zeroCountOn
  rw [he', finsum_mem_coe_finset]
  apply le_of_mul_le_mul_left _ hk
  have ht := Nat.cast_le (α := ℝ) |>.mpr (tail_bound Z m K)
  rw [Nat.cast_mul] at ht
  rw [← mul_assoc]
  exact ht.trans (hm.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))

/-- The two conditions do not strengthen the conjecture. In the converse
direction even the fixed cutoff one works for the tail. -/
lemma necessary (h : type_of% @DirichletCharacter.distinct_prop_one_hundred) : H1 ∧ H2 := by
  constructor
  · intro M _ χ hχ ε hε
    obtain ⟨o, ho, hb⟩ := h hχ
    have ht := (Asymptotics.isLittleO_one_iff ℝ).mp ho
    filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop (0 : ℝ)] with T he hT
    have hc := (counts χ hT 1).2.1
    have hr := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [Nat.cast_add] at hr
    dsimp only
    linarith [hb T hT, mul_le_mul_of_nonneg_right he.le
      (Nat.cast_nonneg (α := ℝ) (N (LFunction χ) T (2 * T)))]
  · intro M _ χ hχ ε hε
    obtain ⟨o, ho, hb⟩ := h hχ
    have ht := (Asymptotics.isLittleO_one_iff ℝ).mp ho
    refine ⟨1, ?_⟩
    filter_upwards [ht.eventually_lt_const (half_pos hε), eventually_gt_atTop (0 : ℝ)]
      with T he hT
    have hc := (counts χ hT 1).2.2
    have hr := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at hr
    dsimp only
    linarith [hb T hT, mul_le_mul_of_nonneg_right he.le
      (Nat.cast_nonneg (α := ℝ) (N (LFunction χ) T (2 * T)))]

/-- Choose the cutoff first. The density needed for the unweighted count
can then depend on that fixed cutoff. -/
lemma deficit {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive)
    (h1 : H1) (h2 : H2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (N (LFunction χ) T (2 * T) : ℝ) - Nd (LFunction χ) T (2 * T) ≤
        ε * N (LFunction χ) T (2 * T) := by
  obtain ⟨K, htail⟩ := h2 M χ hχ (ε / 2) (half_pos hε)
  have hk : 0 < (K : ℝ) + 1 := by positivity
  have hc := h1 M χ hχ (ε / 2 / (K + 1)) (div_pos (half_pos hε) hk)
  filter_upwards [htail, hc, eventually_gt_atTop (0 : ℝ)] with T ht hs hT
  dsimp only at ht hs
  have hb := Nat.cast_le (α := ℝ) |>.mpr (counts χ hT K).1
  push_cast at hb
  have hw := mul_le_mul_of_nonneg_left hs hk.le
  rw [← mul_assoc, mul_div_cancel₀ _ hk.ne'] at hw
  have hnonneg : (0 : ℝ) ≤ ({z ∈ nontrivialZeros (LFunction χ) T (2 * T) |
      deriv (LFunction χ) z = 0}.ncard : ℝ) := Nat.cast_nonneg _
  linarith

theorem main : H1 → H2 → type_of% @DirichletCharacter.distinct_prop_one_hundred := by
  intro h1 h2 M _ χ hχ
  let n := fun T : ℝ => (N (LFunction χ) T (2 * T) : ℝ)
  let d := fun T : ℝ => (Nd (LFunction χ) T (2 * T) : ℝ)
  refine ⟨fun T => (n T - d T) / n T, (Asymptotics.isLittleO_one_iff ℝ).2 ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [deficit χ hχ h1 h2 (half_pos hε), eventually_gt_atTop (0 : ℝ)]
      with T he hT
    have hd : d T ≤ n T := by
      exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (counts χ hT 1).2.1)
    have hn : 0 ≤ n T := Nat.cast_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hd) hn)]
    rcases hn.eq_or_lt with hz | hz
    · simp [← hz, hε]
    · exact lt_of_le_of_lt ((div_le_iff₀ hz).2 he) (half_lt_self hε)
  · intro T _
    change (1 - (n T - d T) / n T) * n T ≤ d T
    by_cases hz : n T = 0
    · rw [hz, mul_zero]
      exact Nat.cast_nonneg _
    · rw [sub_mul, one_mul, div_mul_cancel₀ _ hz, sub_sub_cancel]

end OMA.R_DirichletCharacter_distinct_prop_one_hundred_R3
