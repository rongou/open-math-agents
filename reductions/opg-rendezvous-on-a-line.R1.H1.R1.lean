import OMAReductions.R_opg_rendezvous_on_a_line_R1
import Mathlib

/-!
# Continuous-to-discrete Borel-measurable rotated-coordinate staircase reduction

Reduction `opg-rendezvous-on-a-line.R1.H1.R1` of step `opg-rendezvous-on-a-line.R1.H1`
(`(17 / 4 : ℝ≥0∞) ≤ OMA.S_opg_rendezvous_on_a_line.rendezvousValue`).

Inside `main`, we formalize the continuous-to-discrete Borel-measurable rotated-coordinate
staircase reduction (Han–Du–Vera–Zuluaga 2008 Theorem 2.1 with deterministic diagonal
tie-breaking):

1. For every continuous 1-Lipschitz route `s : Route`, define rotated coordinates
   `u(t) = (t + s t) / 2` and `v(t) = (t - s t) / 2` (continuous, monotone, zero at `0`,
   `u + v = t`, `u - v = s`).
2. Define the closed-form deterministic staircase `gridU s k` (taking `⌊u(k)⌋₊` when the
   curve visits cell `(⌊u(k)⌋₊, k - ⌊u(k)⌋₊)` and `⌊u(k)⌋₊ + 1` otherwise) and unit-speed
   `±1` integer-grid path `gridStep s k = 2 * gridU s k - k`.
3. Prove Borel measurability of `s ↦ gridStep s k` (and hence of the `n`-step binary
   prefix `s ↦ gridPrefix n s : Fin n → Bool`) via the exact rational characterization of
   lattice-cell visits on right-open intervals.
4. Prove pointwise dominance in all 4 orientations `(a, b) ∈ {±1}²`:
   `gridFirstHit a b (gridStep f) (gridStep g) ≤ firstHit a b f g`.
5. Push any Borel probability measure `μ` on `Route` forward onto `Fin n → Bool`,
   completely eliminating continuous paths and Borel measure theory.

The remaining purely discrete problem is split into two complementary hypotheses:
* `H1`: Soundness of the explicit horizon-`n` truncated hitting-time lower-bound matrix
  `hit(a, b, u, v)` against infinite unit-speed `±1` walks `ℕ → Bool` (provable via the
  2-Lipschitz gap-closing bound).
* `H2`: Finite-horizon discrete minimax lower bound: for every `c < 17 / 4`, there exists
  `n : ℕ` such that the finite quadratic form over `Fin n → Bool` is at least `c` on the
  probability simplex (equivalent to `17 / 4 ≤ R_s` by monotone convergence and compactness
  of Cantor space, so true whether `R_s = 17 / 4` or `R_s > 17 / 4`).
-/

-- Credit: @jrobert1430-cyber

namespace OMA.R_opg_rendezvous_on_a_line_R1_H1_R1

open MeasureTheory
open scoped ENNReal NNReal

section ContinuousToDiscrete

open OMA.S_opg_rendezvous_on_a_line

lemma floor_eq_iff_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ⌊x⌋₊ = n ↔ (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 := by
  constructor
  · rintro rfl
    exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩
  · rintro ⟨h1, h2⟩
    exact (Nat.floor_eq_iff hx).mpr ⟨h1, h2⟩

lemma route_abs_sub_le (s : Route) (t₁ t₂ : ℝ≥0) :
    |s.val t₂ - s.val t₁| ≤ |(t₂ : ℝ) - (t₁ : ℝ)| := by
  have h := s.prop.2.dist_le_mul t₂ t₁
  simpa [Real.dist_eq, NNReal.dist_eq] using h

lemma rotU_mono (s : Route) : Monotone (fun t : ℝ≥0 => ((t : ℝ) + s.val t) / 2) := by
  intro t₁ t₂ hle
  have habs := route_abs_sub_le s t₁ t₂
  have hdiff : |(t₂ : ℝ) - (t₁ : ℝ)| = (t₂ : ℝ) - (t₁ : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
  rw [hdiff, abs_le] at habs
  linarith

lemma rotV_mono (s : Route) : Monotone (fun t : ℝ≥0 => ((t : ℝ) - s.val t) / 2) := by
  intro t₁ t₂ hle
  have habs := route_abs_sub_le s t₁ t₂
  have hdiff : |(t₂ : ℝ) - (t₁ : ℝ)| = (t₂ : ℝ) - (t₁ : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
  rw [hdiff, abs_le] at habs
  linarith

lemma rotU_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ ((t : ℝ) + s.val t) / 2 := by
  have h0 : ((0 : ℝ≥0) : ℝ) + s.val 0 = 0 := by simp [s.prop.1]
  have hm := rotU_mono s (show (0 : ℝ≥0) ≤ t from bot_le)
  dsimp only at hm
  linarith

lemma rotV_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ ((t : ℝ) - s.val t) / 2 := by
  have h0 : ((0 : ℝ≥0) : ℝ) - s.val 0 = 0 := by simp [s.prop.1]
  have hm := rotV_mono s (show (0 : ℝ≥0) ≤ t from bot_le)
  dsimp only at hm
  linarith

lemma rotU_sub_le (s : Route) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    ((t₂ : ℝ) + s.val t₂) / 2 - ((t₁ : ℝ) + s.val t₁) / 2 ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  have hv := rotV_mono s hle
  dsimp only at hv
  linarith

lemma rotV_sub_le (s : Route) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    ((t₂ : ℝ) - s.val t₂) / 2 - ((t₁ : ℝ) - s.val t₁) / 2 ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  have hu := rotU_mono s hle
  dsimp only at hu
  linarith

lemma continuous_rotU (s : Route) : Continuous (fun t : ℝ≥0 => ((t : ℝ) + s.val t) / 2) :=
  (NNReal.continuous_coe.add s.val.continuous).div_const 2

lemma continuous_rotV (s : Route) : Continuous (fun t : ℝ≥0 => ((t : ℝ) - s.val t) / 2) :=
  (NNReal.continuous_coe.sub s.val.continuous).div_const 2

lemma continuous_rotU_route (t : ℝ≥0) : Continuous (fun s : Route => ((t : ℝ) + s.val t) / 2) :=
  (continuous_const.add ((continuous_eval_const t).comp continuous_subtype_val)).div_const 2

lemma continuous_rotV_route (t : ℝ≥0) : Continuous (fun s : Route => ((t : ℝ) - s.val t) / 2) :=
  (continuous_const.sub ((continuous_eval_const t).comp continuous_subtype_val)).div_const 2

lemma hitsCell_iff_exists_rat (s : Route) (i j : ℕ) :
    (∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j) ↔
      ∃ q : ℚ≥0,
        (i : ℝ) ≤ (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2 ∧
        (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2 < (i : ℝ) + 1 ∧
        (j : ℝ) ≤ (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2 ∧
        (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2 < (j : ℝ) + 1 := by
  constructor
  · rintro ⟨t, hu, hv⟩
    rw [floor_eq_iff_nonneg (rotU_nonneg s t)] at hu
    rw [floor_eq_iff_nonneg (rotV_nonneg s t)] at hv
    have hopen : IsOpen {τ : ℝ≥0 |
        (((τ : ℝ) + s.val τ) / 2) < (i : ℝ) + 1 ∧
        (((τ : ℝ) - s.val τ) / 2) < (j : ℝ) + 1} :=
      (isOpen_lt (continuous_rotU s) continuous_const).inter
        (isOpen_lt (continuous_rotV s) continuous_const)
    have hmem : t ∈ {τ : ℝ≥0 |
        (((τ : ℝ) + s.val τ) / 2) < (i : ℝ) + 1 ∧
        (((τ : ℝ) - s.val τ) / 2) < (j : ℝ) + 1} := ⟨hu.2, hv.2⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen t hmem
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
    have hq0 : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg hq1.le
      exact_mod_cast this
    let qnn : ℚ≥0 := ⟨q, hq0⟩
    have hqcoe : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    have htq : t ≤ (qnn : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, hqcoe]
      exact hq1.le
    have hdist : dist (qnn : ℝ≥0) t < δ := by
      rw [NNReal.dist_eq, hqcoe, abs_of_nonneg (by linarith)]
      linarith
    have hlt := hball hdist
    refine ⟨qnn, hu.1.trans (rotU_mono s htq), hlt.1, hv.1.trans (rotV_mono s htq), hlt.2⟩
  · rintro ⟨q, hu1, hu2, hv1, hv2⟩
    refine ⟨(q : ℝ≥0), ?_, ?_⟩
    · exact (floor_eq_iff_nonneg (rotU_nonneg s _) i).mpr ⟨hu1, hu2⟩
    · exact (floor_eq_iff_nonneg (rotV_nonneg s _) j).mpr ⟨hv1, hv2⟩

lemma measurableSet_hitsCell (i j : ℕ) :
    @MeasurableSet Route (borel Route)
      {s : Route | ∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j} := by
  let _ : MeasurableSpace Route := borel Route
  have _ : BorelSpace Route := ⟨rfl⟩
  have heq : {s : Route | ∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j} =
      ⋃ q : ℚ≥0,
        ({s : Route | (i : ℝ) ≤ (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2} ∩
         {s : Route | (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2 < (i : ℝ) + 1}) ∩
        ({s : Route | (j : ℝ) ≤ (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2} ∩
         {s : Route | (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2 < (j : ℝ) + 1}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hitsCell_iff_exists_rat]
    constructor
    · rintro ⟨q, h1, h2, h3, h4⟩; exact ⟨q, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨q, ⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨q, h1, h2, h3, h4⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  have h1 : MeasurableSet {s : Route | (i : ℝ) ≤ (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2} :=
    (isClosed_le continuous_const (continuous_rotU_route (q : ℝ≥0))).measurableSet
  have h2 : MeasurableSet {s : Route | (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2 < (i : ℝ) + 1} :=
    (isOpen_lt (continuous_rotU_route (q : ℝ≥0)) continuous_const).measurableSet
  have h3 : MeasurableSet {s : Route | (j : ℝ) ≤ (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2} :=
    (isClosed_le continuous_const (continuous_rotV_route (q : ℝ≥0))).measurableSet
  have h4 : MeasurableSet {s : Route | (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2 < (j : ℝ) + 1} :=
    (isOpen_lt (continuous_rotV_route (q : ℝ≥0)) continuous_const).measurableSet
  exact (h1.inter h2).inter (h3.inter h4)

lemma hitsCell_diag_unique {s : Route} {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : ∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i₁ ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j₁)
    (h2 : ∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i₂ ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j₂)
    (hsum : i₁ + j₁ = i₂ + j₂) :
    i₁ = i₂ := by
  obtain ⟨t₁, hu1, hv1⟩ := h1
  obtain ⟨t₂, hu2, hv2⟩ := h2
  rcases le_total t₁ t₂ with hle | hle
  · have hi : i₁ ≤ i₂ := hu1 ▸ hu2 ▸ Nat.floor_mono (rotU_mono s hle)
    have hj : j₁ ≤ j₂ := hv1 ▸ hv2 ▸ Nat.floor_mono (rotV_mono s hle)
    omega
  · have hi : i₂ ≤ i₁ := hu2 ▸ hu1 ▸ Nat.floor_mono (rotU_mono s hle)
    have hj : j₂ ≤ j₁ := hv2 ▸ hv1 ▸ Nat.floor_mono (rotV_mono s hle)
    omega

lemma floor_rotU_add_floor_rotV_bounds (s : Route) (k : ℕ) :
    ⌊(((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊(((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ ≤ k ∧
      k ≤ ⌊(((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊(((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ + 1 := by
  have hu_le : (⌊(((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ : ℝ) ≤ (((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2 :=
    Nat.floor_le (rotU_nonneg s _)
  have hv_le : (⌊(((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ : ℝ) ≤ (((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2 :=
    Nat.floor_le (rotV_nonneg s _)
  have hu_lt : (((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2 < (⌊(((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hv_lt : (((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2 < (⌊(((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk_coe : ((k : ℝ≥0) : ℝ) = (k : ℝ) := by simp
  rw [hk_coe] at hu_le hv_le hu_lt hv_lt
  have h1 : ((⌊((k : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊((k : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ : ℕ) : ℝ) ≤ (k : ℝ) := by
    push_cast; linarith
  have h2 : (k : ℝ) < ((⌊((k : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊((k : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have h1' : ⌊((k : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊((k : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ ≤ k := by
    exact_mod_cast h1
  have h2' : k < ⌊((k : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊((k : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ + 2 := by
    exact_mod_cast h2
  rw [hk_coe]
  omega

/-- **Continuous-to-Discrete Borel-Measurable Staircase Theorem:**
There exists a deterministic map `φ : Route → (ℕ → Bool)` whose length-`n` prefix
fibers `(fun s i => φ s i.val) ⁻¹' {u}` are Borel measurable for every `n : ℕ` and
`u : Fin n → Bool`, and whose induced integer walk `walk (φ s) k = ∑ i < k, ±1`
pointwise dominates `orientationMean f g` across all 4 local orientations `(a, b) ∈ {±1}²`. -/
theorem exists_measurable_staircase_map :
    ∃ φ : Route → (ℕ → Bool),
      (∀ (n : ℕ) (u : Fin n → Bool),
        @MeasurableSet Route (borel Route) ((fun s i => φ s i.val) ⁻¹' {u})) ∧
      ∀ f g : Route,
        let walk (w : ℕ → Bool) (k : ℕ) : ℤ :=
          ∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1
        let gHit (a b : ℤ) : ℝ≥0∞ :=
          ⨅ k : {k : ℕ // a * walk (φ f) k = 2 + b * walk (φ g) k}, (k.val : ℝ≥0∞)
        (gHit 1 1 + gHit 1 (-1) + gHit (-1) 1 + gHit (-1) (-1)) / 4 ≤
          orientationMean f g := by
  classical
  let _ : MeasurableSpace Route := borel Route
  have _ : BorelSpace Route := ⟨rfl⟩
  let rotU (s : Route) (t : ℝ≥0) : ℝ := ((t : ℝ) + s.val t) / 2
  let rotV (s : Route) (t : ℝ≥0) : ℝ := ((t : ℝ) - s.val t) / 2
  let hitsCell (s : Route) (i j : ℕ) : Prop :=
    ∃ t : ℝ≥0, ⌊rotU s t⌋₊ = i ∧ ⌊rotV s t⌋₊ = j
  let gridU (s : Route) (k : ℕ) : ℕ :=
    if hitsCell s ⌊rotU s (k : ℝ≥0)⌋₊ (k - ⌊rotU s (k : ℝ≥0)⌋₊) then
      ⌊rotU s (k : ℝ≥0)⌋₊
    else
      ⌊rotU s (k : ℝ≥0)⌋₊ + 1
  let gridStep (s : Route) (k : ℕ) : ℤ := 2 * (gridU s k : ℤ) - (k : ℤ)
  let gridBits (s : Route) (k : ℕ) : Bool := decide (gridU s (k + 1) = gridU s k + 1)
  have hgridU_zero : ∀ s : Route, gridU s 0 = 0 := by
    intro s
    have h0 : ⌊rotU s (0 : ℝ≥0)⌋₊ = 0 := by simp [rotU, s.prop.1]
    have hv0 : ⌊rotV s (0 : ℝ≥0)⌋₊ = 0 := by simp [rotV, s.prop.1]
    have hhit : hitsCell s 0 0 := ⟨0, h0, hv0⟩
    dsimp only [gridU]
    simp [h0, hhit]
  have hgridU_eq_of_hitsCell : ∀ {s : Route} {a b : ℕ}, hitsCell s a b → gridU s (a + b) = a := by
    intro s a b ⟨t₀, hua, hvb⟩
    set k := a + b
    set i := ⌊rotU s (k : ℝ≥0)⌋₊
    set j := ⌊rotV s (k : ℝ≥0)⌋₊
    have hkt : (k : ℝ≥0) ≤ t₀ := by
      rw [← NNReal.coe_le_coe]
      have ha : (a : ℝ) ≤ rotU s t₀ := hua ▸ Nat.floor_le (rotU_nonneg s t₀)
      have hb : (b : ℝ) ≤ rotV s t₀ := hvb ▸ Nat.floor_le (rotV_nonneg s t₀)
      have hsum : rotU s t₀ + rotV s t₀ = (t₀ : ℝ) := by dsimp only [rotU, rotV]; ring
      show ((a + b : ℕ) : ℝ) ≤ (t₀ : ℝ)
      push_cast; linarith
    have hia : i ≤ a := hua ▸ Nat.floor_mono (rotU_mono s hkt)
    have hjb : j ≤ b := hvb ▸ Nat.floor_mono (rotV_mono s hkt)
    have hbounds : i + j ≤ k ∧ k ≤ i + j + 1 := floor_rotU_add_floor_rotV_bounds s k
    dsimp only [gridU]
    by_cases heq : i = a
    · have hhit : hitsCell s i (k - i) := by
        have hsub : k - a = b := by omega
        rw [heq, hsub]
        exact ⟨t₀, hua, hvb⟩
      rw [if_pos hhit]
      exact heq
    · have hi_eq : i + 1 = a := by omega
      have hno : ¬ hitsCell s i (k - i) := by
        intro hhit
        have hsum_eq : i + (k - i) = a + b := by omega
        have := hitsCell_diag_unique hhit ⟨t₀, hua, hvb⟩ hsum_eq
        omega
      rw [if_neg hno]
      exact hi_eq
  have hgridU_step : ∀ (s : Route) (k : ℕ), gridU s k ≤ gridU s (k + 1) ∧ gridU s (k + 1) ≤ gridU s k + 1 := by
    intro s k
    set i₀ := ⌊rotU s (k : ℝ≥0)⌋₊
    set j₀ := ⌊rotV s (k : ℝ≥0)⌋₊
    set i₁ := ⌊rotU s ((k + 1 : ℕ) : ℝ≥0)⌋₊
    set j₁ := ⌊rotV s ((k + 1 : ℕ) : ℝ≥0)⌋₊
    have hk_le : (k : ℝ≥0) ≤ ((k + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_succ k
    have hi_le : i₀ ≤ i₁ := Nat.floor_mono (rotU_mono s hk_le)
    have hj_le : j₀ ≤ j₁ := Nat.floor_mono (rotV_mono s hk_le)
    have hk1r : (((k + 1 : ℕ) : ℝ≥0) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    have hkr : ((k : ℝ≥0) : ℝ) = (k : ℝ) := by simp
    have hi_up : i₁ ≤ i₀ + 1 := by
      have hstep : rotU s ((k + 1 : ℕ) : ℝ≥0) - rotU s (k : ℝ≥0) ≤
          (((k + 1 : ℕ) : ℝ≥0) : ℝ) - ((k : ℝ≥0) : ℝ) := rotU_sub_le s hk_le
      rw [hk1r, hkr] at hstep
      have hlt : rotU s (k : ℝ≥0) < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2r : ((i₀ + 2 : ℕ) : ℝ) = (i₀ : ℝ) + 2 := by push_cast; rfl
      have hlt1 : rotU s ((k + 1 : ℕ) : ℝ≥0) < ((i₀ + 2 : ℕ) : ℝ) := by
        rw [h2r]; linarith
      have := (Nat.floor_lt (rotU_nonneg s ((k + 1 : ℕ) : ℝ≥0))).mpr hlt1
      change i₁ < i₀ + 2 at this
      omega
    have hj_up : j₁ ≤ j₀ + 1 := by
      have hstep : rotV s ((k + 1 : ℕ) : ℝ≥0) - rotV s (k : ℝ≥0) ≤
          (((k + 1 : ℕ) : ℝ≥0) : ℝ) - ((k : ℝ≥0) : ℝ) := rotV_sub_le s hk_le
      rw [hk1r, hkr] at hstep
      have hlt : rotV s (k : ℝ≥0) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2r : ((j₀ + 2 : ℕ) : ℝ) = (j₀ : ℝ) + 2 := by push_cast; rfl
      have hlt1 : rotV s ((k + 1 : ℕ) : ℝ≥0) < ((j₀ + 2 : ℕ) : ℝ) := by
        rw [h2r]; linarith
      have := (Nat.floor_lt (rotV_nonneg s ((k + 1 : ℕ) : ℝ≥0))).mpr hlt1
      change j₁ < j₀ + 2 at this
      omega
    have hb0 : i₀ + j₀ ≤ k ∧ k ≤ i₀ + j₀ + 1 := floor_rotU_add_floor_rotV_bounds s k
    have hb1 : i₁ + j₁ ≤ k + 1 ∧ k + 1 ≤ i₁ + j₁ + 1 := floor_rotU_add_floor_rotV_bounds s (k + 1)
    dsimp only [gridU]
    by_cases h0 : hitsCell s i₀ (k - i₀)
    · rw [if_pos h0]
      by_cases hi_eq : i₁ = i₀
      · split_ifs <;> omega
      · have hi1_eq : i₁ = i₀ + 1 := by omega
        have h1 : hitsCell s i₁ (k + 1 - i₁) := by
          by_cases hsum0 : i₀ + j₀ = k
          · have hu0_ge : (i₀ : ℝ) ≤ rotU s (k : ℝ≥0) := Nat.floor_le (rotU_nonneg s _)
            have hv0_ge : (j₀ : ℝ) ≤ rotV s (k : ℝ≥0) := Nat.floor_le (rotV_nonneg s _)
            have hsum_r : rotU s (k : ℝ≥0) + rotV s (k : ℝ≥0) = (k : ℝ) := by
              dsimp only [rotU, rotV]; rw [hkr]; ring
            have hu0_eq : rotU s (k : ℝ≥0) = (i₀ : ℝ) := by
              have : (i₀ : ℝ) + (j₀ : ℝ) = (k : ℝ) := by exact_mod_cast hsum0
              linarith
            have hu1_le : rotU s ((k + 1 : ℕ) : ℝ≥0) ≤ (i₀ : ℝ) + 1 := by
              have hstep : rotU s ((k + 1 : ℕ) : ℝ≥0) - rotU s (k : ℝ≥0) ≤
                  (((k + 1 : ℕ) : ℝ≥0) : ℝ) - ((k : ℝ≥0) : ℝ) := rotU_sub_le s hk_le
              rw [hk1r, hkr] at hstep
              linarith
            have hu1_ge : (i₀ : ℝ) + 1 ≤ rotU s ((k + 1 : ℕ) : ℝ≥0) := by
              have hfl : (i₁ : ℝ) ≤ rotU s ((k + 1 : ℕ) : ℝ≥0) := Nat.floor_le (rotU_nonneg s _)
              have : (i₁ : ℝ) = (i₀ : ℝ) + 1 := by exact_mod_cast hi1_eq
              linarith
            have hv1_eq : rotV s ((k + 1 : ℕ) : ℝ≥0) = (j₀ : ℝ) := by
              have hsum1 : rotU s ((k + 1 : ℕ) : ℝ≥0) + rotV s ((k + 1 : ℕ) : ℝ≥0) = (k : ℝ) + 1 := by
                dsimp only [rotU, rotV]; rw [hk1r]; ring
              have : (i₀ : ℝ) + (j₀ : ℝ) = (k : ℝ) := by exact_mod_cast hsum0
              linarith
            have hj1_eq : j₁ = j₀ :=
              (floor_eq_iff_nonneg (rotV_nonneg s _) j₀).mpr
                ⟨show (j₀ : ℝ) ≤ rotV s _ by linarith, show rotV s _ < (j₀ : ℝ) + 1 by linarith⟩
            refine ⟨((k + 1 : ℕ) : ℝ≥0), rfl, ?_⟩
            have : k + 1 - i₁ = j₁ := by omega
            rw [this]
          · obtain ⟨tstar, hustar, hvstar⟩ := h0
            have hk1_le : tstar ≤ ((k + 1 : ℕ) : ℝ≥0) := by
              by_contra hgt
              push Not at hgt
              have : i₁ ≤ i₀ := hustar ▸ Nat.floor_mono (rotU_mono s hgt.le)
              omega
            have hj1_ge : k - i₀ ≤ j₁ := hvstar ▸ Nat.floor_mono (rotV_mono s hk1_le)
            have hj1_eq : j₁ = j₀ + 1 := by omega
            refine ⟨((k + 1 : ℕ) : ℝ≥0), rfl, ?_⟩
            have : k + 1 - i₁ = j₁ := by omega
            rw [this]
        rw [if_pos h1]
        omega
    · rw [if_neg h0]
      have hsum0 : i₀ + j₀ + 1 = k := by
        by_contra hne
        have heq : i₀ + j₀ = k := by omega
        exact h0 ⟨(k : ℝ≥0), rfl, by show j₀ = k - i₀; omega⟩
      by_cases hi_eq : i₁ = i₀
      · have h1 : ¬ hitsCell s i₁ (k + 1 - i₁) := by
          rintro ⟨t₂, hu2, hv2⟩
          have hkj2 : k + 1 - i₁ = j₀ + 2 := by omega
          rw [hi_eq] at hu2
          rw [hkj2] at hv2
          have hu2_lt : rotU s t₂ < (i₀ : ℝ) + 1 :=
            (floor_eq_iff_nonneg (rotU_nonneg s t₂) i₀).mp hu2 |>.2
          have hv2_ge : (j₀ : ℝ) + 2 ≤ rotV s t₂ := by
            have hfl : ((j₀ + 2 : ℕ) : ℝ) ≤ rotV s t₂ :=
              (floor_eq_iff_nonneg (rotV_nonneg s t₂) (j₀ + 2)).mp hv2 |>.1
            push_cast at hfl; linarith
          have hv0_lt : rotV s (k : ℝ≥0) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hkt2 : (k : ℝ≥0) ≤ t₂ := by
            by_contra hgt
            push Not at hgt
            have : rotV s t₂ ≤ rotV s (k : ℝ≥0) := rotV_mono s hgt.le
            linarith
          have hmem_Icc : ((j₀ : ℝ) + 1) ∈ Set.Icc (rotV s (k : ℝ≥0)) (rotV s t₂) :=
            ⟨hv0_lt.le, by linarith⟩
          obtain ⟨t₁, ht1_mem, ht1_eq⟩ := intermediate_value_Icc hkt2
            (continuous_rotV s).continuousOn hmem_Icc
          have hu1_ge : (i₀ : ℝ) ≤ rotU s t₁ :=
            (Nat.floor_le (rotU_nonneg s (k : ℝ≥0))).trans (rotU_mono s ht1_mem.1)
          have hu1_lt : rotU s t₁ < (i₀ : ℝ) + 1 :=
            lt_of_le_of_lt (rotU_mono s ht1_mem.2) hu2_lt
          have hhit : hitsCell s i₀ (k - i₀) := by
            refine ⟨t₁, (floor_eq_iff_nonneg (rotU_nonneg s t₁) i₀).mpr ⟨hu1_ge, hu1_lt⟩, ?_⟩
            have : k - i₀ = j₀ + 1 := by omega
            rw [this]
            exact (floor_eq_iff_nonneg (rotV_nonneg s t₁) (j₀ + 1)).mpr
              ⟨by push_cast; linarith, by push_cast; linarith⟩
          exact h0 hhit
        rw [if_neg h1]
        omega
      · split_ifs <;> omega
  have hwalk_eq : ∀ (s : Route) (k : ℕ),
      (∑ i ∈ Finset.range k, if gridBits s i then (1 : ℤ) else -1) = gridStep s k := by
    intro s k
    induction k with
    | zero => simp [gridStep, hgridU_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have ⟨h1, h2⟩ := hgridU_step s k
      dsimp only [gridBits, gridStep]
      by_cases heq : gridU s (k + 1) = gridU s k + 1
      · simp [heq]; omega
      · have h0 : gridU s (k + 1) = gridU s k := by omega
        simp [h0]; omega
  have hmeas_gridU : ∀ k : ℕ, Measurable (fun s : Route => gridU s k) := by
    intro k
    refine measurable_to_countable' fun n => ?_
    have heq : (fun s : Route => gridU s k) ⁻¹' {n} =
        ({s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = n} ∩ {s : Route | hitsCell s n (k - n)}) ∪
        ⋃ (m : ℕ) (_ : m + 1 = n),
          ({s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = m} ∩ {s : Route | hitsCell s m (k - m)}ᶜ) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff]
      change ((if hitsCell s ⌊rotU s (k : ℝ≥0)⌋₊ (k - ⌊rotU s (k : ℝ≥0)⌋₊) then
        ⌊rotU s (k : ℝ≥0)⌋₊ else ⌊rotU s (k : ℝ≥0)⌋₊ + 1) = n) ↔ _
      constructor
      · intro h
        split_ifs at h with hh
        · left; exact ⟨h, h ▸ hh⟩
        · right; exact ⟨⌊rotU s (k : ℝ≥0)⌋₊, h, rfl, hh⟩
      · rintro (⟨h1, h2⟩ | ⟨m, rfl, h1, h2⟩)
        · rw [if_pos (h1.symm ▸ h2), h1]
        · rw [if_neg (h1.symm ▸ h2), h1]
    rw [heq]
    have hfloor : ∀ m : ℕ, MeasurableSet {s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = m} := fun m =>
      (Nat.measurable_floor.comp (continuous_rotU_route (k : ℝ≥0)).measurable)
        (measurableSet_singleton m)
    refine ((hfloor n).inter (measurableSet_hitsCell n (k - n))).union ?_
    refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => ?_
    exact (hfloor m).inter (measurableSet_hitsCell m (k - m)).compl
  have hmeas_bits : ∀ k : ℕ, Measurable (fun s : Route => gridBits s k) := fun k =>
    (measurable_of_countable (fun p : ℕ × ℕ => decide (p.1 = p.2 + 1))).comp
      ((hmeas_gridU (k + 1)).prodMk (hmeas_gridU k))
  have hdom_pair : ∀ {a b : ℤ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → ∀ f g : Route,
      (⨅ k : {k : ℕ // a * gridStep f k = 2 + b * gridStep g k}, (k.val : ℝ≥0∞)) ≤
        firstHit (a : ℝ) (b : ℝ) f g := by
    intro a b ha hb f g
    refine le_iInf fun ⟨t₀, ht₀⟩ => ?_
    set uf := rotU f t₀
    set vf := rotV f t₀
    set ug := rotU g t₀
    set vg := rotV g t₀
    have huf0 : 0 ≤ uf := rotU_nonneg f t₀
    have hvf0 : 0 ≤ vf := rotV_nonneg f t₀
    have hug0 : 0 ≤ ug := rotU_nonneg g t₀
    have hvg0 : 0 ≤ vg := rotV_nonneg g t₀
    have hsumf : uf + vf = (t₀ : ℝ) := by dsimp only [uf, vf, rotU, rotV]; ring
    have hsubf : uf - vf = f.val t₀ := by dsimp only [uf, vf, rotU, rotV]; ring
    have hsumg : ug + vg = (t₀ : ℝ) := by dsimp only [ug, vg, rotU, rotV]; ring
    have hsubg : ug - vg = g.val t₀ := by dsimp only [ug, vg, rotU, rotV]; ring
    set k : ℕ := ⌊uf⌋₊ + ⌊vf⌋₊
    have hk_le_t : (k : ℝ≥0∞) ≤ (t₀ : ℝ≥0∞) := by
      have hk_real : (k : ℝ) ≤ (t₀ : ℝ) := by
        have h1 : (⌊uf⌋₊ : ℝ) ≤ uf := Nat.floor_le huf0
        have h2 : (⌊vf⌋₊ : ℝ) ≤ vf := Nat.floor_le hvf0
        show ((⌊uf⌋₊ + ⌊vf⌋₊ : ℕ) : ℝ) ≤ (t₀ : ℝ)
        push_cast; linarith
      have hk_nn : (k : ℝ≥0) ≤ t₀ := by exact_mod_cast hk_real
      exact_mod_cast hk_nn
    have hgf : gridU f k = ⌊uf⌋₊ := hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
    have hstepf : gridStep f k = (⌊uf⌋₊ : ℤ) - (⌊vf⌋₊ : ℤ) := by
      dsimp only [gridStep]; rw [hgf]; omega
    have hhit_k : a * gridStep f k = 2 + b * gridStep g k := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have huf_eq : uf = ug + 1 := by push_cast at ht₀; linarith
        have hvg_eq : vg = vf + 1 := by push_cast at ht₀; linarith
        have hf1 : ⌊uf⌋₊ = ⌊ug⌋₊ + 1 := by rw [huf_eq, Nat.floor_add_one hug0]
        have hf2 : ⌊vg⌋₊ = ⌊vf⌋₊ + 1 := by rw [hvg_eq, Nat.floor_add_one hvf0]
        have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
        have hgg : gridU g k = ⌊ug⌋₊ := by rw [← hk_g]; exact hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
        have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
          dsimp only [gridStep]; rw [hgg]; omega
        omega
      · have huf_eq : uf = vg + 1 := by push_cast at ht₀; linarith
        have hug_eq : ug = vf + 1 := by push_cast at ht₀; linarith
        have hf1 : ⌊uf⌋₊ = ⌊vg⌋₊ + 1 := by rw [huf_eq, Nat.floor_add_one hvg0]
        have hf2 : ⌊ug⌋₊ = ⌊vf⌋₊ + 1 := by rw [hug_eq, Nat.floor_add_one hvf0]
        have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
        have hgg : gridU g k = ⌊ug⌋₊ := by rw [← hk_g]; exact hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
        have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
          dsimp only [gridStep]; rw [hgg]; omega
        omega
      · have hvf_eq : vf = ug + 1 := by push_cast at ht₀; linarith
        have hvg_eq : vg = uf + 1 := by push_cast at ht₀; linarith
        have hf1 : ⌊vf⌋₊ = ⌊ug⌋₊ + 1 := by rw [hvf_eq, Nat.floor_add_one hug0]
        have hf2 : ⌊vg⌋₊ = ⌊uf⌋₊ + 1 := by rw [hvg_eq, Nat.floor_add_one huf0]
        have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
        have hgg : gridU g k = ⌊ug⌋₊ := by rw [← hk_g]; exact hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
        have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
          dsimp only [gridStep]; rw [hgg]; omega
        omega
      · have hvf_eq : vf = vg + 1 := by push_cast at ht₀; linarith
        have hug_eq : ug = uf + 1 := by push_cast at ht₀; linarith
        have hf1 : ⌊vf⌋₊ = ⌊vg⌋₊ + 1 := by rw [hvf_eq, Nat.floor_add_one hvg0]
        have hf2 : ⌊ug⌋₊ = ⌊uf⌋₊ + 1 := by rw [hug_eq, Nat.floor_add_one huf0]
        have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
        have hgg : gridU g k = ⌊ug⌋₊ := by rw [← hk_g]; exact hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
        have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
          dsimp only [gridStep]; rw [hgg]; omega
        omega
    exact (iInf_le (fun m : {k : ℕ // a * gridStep f k = 2 + b * gridStep g k} => (m.val : ℝ≥0∞))
      ⟨k, hhit_k⟩).trans hk_le_t
  have hmeas_prefix : ∀ (n : ℕ) (u : Fin n → Bool),
      MeasurableSet ((fun (s : Route) (i : Fin n) => gridBits s i.val) ⁻¹' {u}) := by
    intro n u
    have heq : (fun (s : Route) (i : Fin n) => gridBits s i.val) ⁻¹' {u} =
        ⋂ i : Fin n, (fun s : Route => gridBits s i.val) ⁻¹' {u i} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i => (hmeas_bits i.val) (measurableSet_singleton (u i))
  refine ⟨gridBits, hmeas_prefix, fun f g => ?_⟩
  dsimp only
  have hinf_le : ∀ {a b : ℤ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      (⨅ k : {k : ℕ // a * (∑ i ∈ Finset.range k, if gridBits f i then (1 : ℤ) else -1) =
          2 + b * (∑ i ∈ Finset.range k, if gridBits g i then (1 : ℤ) else -1)}, (k.val : ℝ≥0∞)) ≤
        firstHit (a : ℝ) (b : ℝ) f g := by
    intro a b ha hb
    refine le_trans ?_ (hdom_pair ha hb f g)
    refine le_iInf fun ⟨k, hk⟩ => ?_
    exact iInf_le
      (fun m : {k : ℕ // a * (∑ i ∈ Finset.range k, if gridBits f i then (1 : ℤ) else -1) =
          2 + b * (∑ i ∈ Finset.range k, if gridBits g i then (1 : ℤ) else -1)} => (m.val : ℝ≥0∞))
      ⟨k, by rw [hwalk_eq f k, hwalk_eq g k]; exact hk⟩
  unfold orientationMean
  have h11 := hinf_le (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl)
  have h1m := hinf_le (a := 1) (b := -1) (Or.inl rfl) (Or.inr rfl)
  have hm1 := hinf_le (a := -1) (b := 1) (Or.inr rfl) (Or.inl rfl)
  have hmm := hinf_le (a := -1) (b := -1) (Or.inr rfl) (Or.inr rfl)
  norm_num at h11 h1m hm1 hmm
  exact ENNReal.div_le_div_right (add_le_add (add_le_add (add_le_add h11 h1m) hm1) hmm) 4

/-- Finite measurable pushforward inequality for `expectedTime μ`. -/
theorem expectedTime_ge_finite_quad {ι : Type*} [Fintype ι]
    (leaf : Route → ι) (hleaf : ∀ u : ι, @MeasurableSet Route (borel Route) (leaf ⁻¹' {u}))
    (B : ι → ι → ℝ≥0∞)
    (hB : ∀ f g : Route, B (leaf f) (leaf g) ≤ orientationMean f g)
    (μ : @Measure Route (borel Route))
    (hμ : @IsProbabilityMeasure Route (borel Route) μ) :
    (∑ u : ι, ∑ v : ι, μ (leaf ⁻¹' {u}) * μ (leaf ⁻¹' {v}) * B u v) ≤ expectedTime μ ∧
      (∑ u : ι, μ (leaf ⁻¹' {u})) = 1 := by
  classical
  let _ : MeasurableSpace Route := borel Route
  have _ : IsProbabilityMeasure μ := hμ
  constructor
  · unfold expectedTime
    have hmono :
        (∫⁻ p : Route × Route, B (leaf p.1) (leaf p.2) ∂(μ.prod μ)) ≤
          ∫⁻ p : Route × Route, orientationMean p.1 p.2 ∂(μ.prod μ) :=
      lintegral_mono fun p => hB p.1 p.2
    refine le_trans ?_ hmono
    have hdecomp : ∀ p : Route × Route,
        B (leaf p.1) (leaf p.2) =
          ∑ u : ι, ∑ v : ι,
            ((leaf ⁻¹' {u}) ×ˢ (leaf ⁻¹' {v})).indicator (fun _ => B u v) p := by
      intro p
      rw [Finset.sum_eq_single (leaf p.1)]
      · rw [Finset.sum_eq_single (leaf p.2)]
        · simp
        · intro v _ hv
          have hnot : p ∉ (leaf ⁻¹' {leaf p.1}) ×ˢ (leaf ⁻¹' {v}) := by
            simp [Ne.symm hv]
          rw [Set.indicator_of_notMem hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ => ?_
        have hnot : p ∉ (leaf ⁻¹' {u}) ×ˢ (leaf ⁻¹' {v}) := by
          simp [Ne.symm hu]
        rw [Set.indicator_of_notMem hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hmeas_cell : ∀ u v : ι, MeasurableSet ((leaf ⁻¹' {u}) ×ˢ (leaf ⁻¹' {v})) := fun u v =>
      (hleaf u).prod (hleaf v)
    have hmeas_ind : ∀ u v : ι,
        Measurable (((leaf ⁻¹' {u}) ×ˢ (leaf ⁻¹' {v})).indicator (fun _ : Route × Route => B u v)) :=
      fun u v => measurable_const.indicator (hmeas_cell u v)
    have heval :
        (∫⁻ p : Route × Route, B (leaf p.1) (leaf p.2) ∂(μ.prod μ)) =
          ∑ u : ι, ∑ v : ι, μ (leaf ⁻¹' {u}) * μ (leaf ⁻¹' {v}) * B u v := by
      simp_rw [hdecomp]
      rw [lintegral_finsetSum _ fun u _ => Finset.measurable_sum _ fun v _ => hmeas_ind u v]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [lintegral_finsetSum _ fun v _ => hmeas_ind u v]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [lintegral_indicator_const (hmeas_cell u v), Measure.prod_prod]
      ring
    rw [heval]
  · have hunion : (⋃ u ∈ (Finset.univ : Finset ι), leaf ⁻¹' {u}) = Set.univ := by
      ext s; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) (fun u : ι => leaf ⁻¹' {u}) := by
      intro u _ v _ huv
      exact Set.disjoint_left.mpr fun s hu hv => huv (hu.symm.trans hv)
    have hm := measure_biUnion_finset (μ := μ) hdisj (fun u _ => hleaf u)
    rw [hunion, measure_univ] at hm
    exact hm.symm

end ContinuousToDiscrete

/-- **H1 (Discrete Horizon-`n` Truncation Soundness):**
For every horizon `n` and pair of infinite unit-speed `±1` walks `w₁, w₂ : ℕ → Bool`,
the explicit 4-orientation truncated lower bound `hit(a, b, w₁|_{<n}, w₂|_{<n})` (taking the
earliest hit up to `n`, or `n + |a*x(n) - 2 - b*y(n)| / 2` if no hit occurs by `n`) lower-bounds
the exact 4-orientation meeting-time average of the infinite walks. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w₁ w₂ : ℕ → Bool),
    let pos (u : Fin n → Bool) (k : ℕ) : ℤ :=
      ∑ i : Fin n, if i.val < k then (if u i then 1 else -1) else 0
    let hit (a b : ℤ) (u v : Fin n → Bool) : ℝ≥0∞ :=
      min (⨅ k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k}, (k.val.val : ℝ≥0∞))
        ((n + (a * pos u n - (2 + b * pos v n)).natAbs / 2 : ℕ) : ℝ≥0∞)
    let walk (w : ℕ → Bool) (k : ℕ) : ℤ :=
      ∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1
    let gHit (a b : ℤ) : ℝ≥0∞ :=
      ⨅ k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k}, (k.val : ℝ≥0∞)
    let u : Fin n → Bool := fun i => w₁ i.val
    let v : Fin n → Bool := fun i => w₂ i.val
    (hit 1 1 u v + hit 1 (-1) u v + hit (-1) 1 u v + hit (-1) (-1) u v) / 4 ≤
      (gHit 1 1 + gHit 1 (-1) + gHit (-1) 1 + gHit (-1) (-1)) / 4

/-- **H2 (Finite-Horizon Discrete Minimax Lower Bound):**
For every `c < 17 / 4`, there exists a finite horizon `n : ℕ` whose truncated discrete payoff
matrix over `Fin n → Bool` has quadratic form at least `c` on the probability simplex. -/
def H2 : Prop :=
  ∀ c : ℝ≥0∞, c < (17 / 4 : ℝ≥0∞) →
    ∃ n : ℕ,
      let pos (u : Fin n → Bool) (k : ℕ) : ℤ :=
        ∑ i : Fin n, if i.val < k then (if u i then 1 else -1) else 0
      let hit (a b : ℤ) (u v : Fin n → Bool) : ℝ≥0∞ :=
        min (⨅ k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k}, (k.val.val : ℝ≥0∞))
          ((n + (a * pos u n - (2 + b * pos v n)).natAbs / 2 : ℕ) : ℝ≥0∞)
      ∀ p : (Fin n → Bool) → ℝ≥0∞, (∑ u, p u) = 1 →
        c ≤ ∑ u, ∑ v, p u * p v *
          ((hit 1 1 u v + hit 1 (-1) u v + hit (-1) 1 u v + hit (-1) (-1) u v) / 4)

theorem main : H1 → H2 → OMA.R_opg_rendezvous_on_a_line_R1.H1 := by
  intro h1 h2
  change (17 / 4 : ℝ≥0∞) ≤ OMA.S_opg_rendezvous_on_a_line.rendezvousValue
  obtain ⟨φ, hφ_meas, hφ_dom⟩ := exists_measurable_staircase_map
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨n, hquad⟩ := h2 c hc
  refine le_iInf fun ⟨μ, hμ⟩ => ?_
  let pos (u : Fin n → Bool) (k : ℕ) : ℤ :=
    ∑ i : Fin n, if i.val < k then (if u i then 1 else -1) else 0
  let hit (a b : ℤ) (u v : Fin n → Bool) : ℝ≥0∞ :=
    min (⨅ k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k}, (k.val.val : ℝ≥0∞))
      ((n + (a * pos u n - (2 + b * pos v n)).natAbs / 2 : ℕ) : ℝ≥0∞)
  have hB : ∀ f g : OMA.S_opg_rendezvous_on_a_line.Route,
      ((hit 1 1 (fun i : Fin n => φ f i.val) (fun i : Fin n => φ g i.val) +
        hit 1 (-1) (fun i : Fin n => φ f i.val) (fun i : Fin n => φ g i.val) +
        hit (-1) 1 (fun i : Fin n => φ f i.val) (fun i : Fin n => φ g i.val) +
        hit (-1) (-1) (fun i : Fin n => φ f i.val) (fun i : Fin n => φ g i.val)) / 4) ≤
        OMA.S_opg_rendezvous_on_a_line.orientationMean f g := by
    intro f g
    have h1fg := h1 n (φ f) (φ g)
    have h2fg := hφ_dom f g
    exact le_trans h1fg h2fg
  obtain ⟨hle, hsum⟩ := expectedTime_ge_finite_quad (fun s i => φ s i.val) (hφ_meas n)
    (fun u v => (hit 1 1 u v + hit 1 (-1) u v + hit (-1) 1 u v + hit (-1) (-1) u v) / 4) hB μ hμ
  have hq := hquad (fun u => μ ((fun s i => φ s i.val) ⁻¹' {u})) hsum
  refine le_trans ?_ hle
  refine le_trans hq ?_
  exact le_of_eq (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => rfl)

end OMA.R_opg_rendezvous_on_a_line_R1_H1_R1
