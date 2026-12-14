import FormalConjectures.ErdosProblems.«1164»
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Separate the number of excursions needed to cover the disc from the
number the planar walk can complete by the prescribed deadline. -/
namespace OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R3
open MeasureTheory Filter Erdos1164 Erdos1165
open scoped ProbabilityTheory Topology

/-- Coverage occurs around (2/3)(log n)²/log log n excursions. Ordered
pairs of visits record the inner closed disc and the outer launch radius.
The initial passage out from the origin accounts for the extra one. -/
def H1 : Prop :=
  let X := fun k (w : ℕ → ℤ × ℤ) => w k
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count steps)
  let e := fun k w => (position X k w).1^2 + (position X k w).2^2
  let crossed := fun (n m : ℕ) (c : ℝ) (w : ℕ → ℤ × ℤ) =>
    ∃ u v : ℕ → ℕ, ∀ i < ⌊c * ((Real.log n)^2 / Real.log (Real.log n))⌋₊ + 1,
      u i ≤ v i ∧ v i ≤ m ∧ ((e (u i) w : ℤ) : ℝ) ≤ (2*(n:ℝ))^2 ∧
      ((n:ℝ) * Real.log n^3)^2 ≤ ((e (v i) w : ℤ) : ℝ) ∧
      (i+1 < ⌊c * ((Real.log n)^2 / Real.log (Real.log n))⌋₊ + 1 → v i ≤ u (i+1))
  (∀ c : ℝ, 0 < c → c < 2/3 → Tendsto (fun n : ℕ => μ.real {w | ∃ m : ℕ,
    Covers X m w (openDisc n) ∧ ¬ crossed n m c w}) atTop (𝓝 0)) ∧
  (∀ c : ℝ, 2/3 < c → Tendsto (fun n : ℕ => μ.real {w | ∃ m : ℕ,
    crossed n m c w ∧ ¬ Covers X m w (openDisc n)}) atTop (𝓝 0))

/-- Distribution of the number of completed excursions by the deterministic deadline. -/
def H2 : Prop :=
  let X := fun k (w : ℕ → ℤ × ℤ) => w k
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count steps)
  let e := fun k w => (position X k w).1^2 + (position X k w).2^2
  let crossed := fun (n m : ℕ) (c : ℝ) (w : ℕ → ℤ × ℤ) =>
    ∃ u v : ℕ → ℕ, ∀ i < ⌊c * ((Real.log n)^2 / Real.log (Real.log n))⌋₊ + 1,
      u i ≤ v i ∧ v i ≤ m ∧ ((e (u i) w : ℤ) : ℝ) ≤ (2*(n:ℝ))^2 ∧
      ((n:ℝ) * Real.log n^3)^2 ≤ ((e (v i) w : ℤ) : ℝ) ∧
      (i+1 < ⌊c * ((Real.log n)^2 / Real.log (Real.log n))⌋₊ + 1 → v i ≤ u (i+1))
  ∀ t c : ℝ, 0 < t → 0 < c →
    Tendsto (fun n : ℕ => μ.real {w | crossed n ⌊Real.exp (t * Real.log n^2)⌋₊ c w})
      atTop (𝓝 (Real.exp (-(6/t)*c)))

theorem main : H1 → H2 → type_of% @Erdos1164.erdos_1164.variants.dembo_peres_rosen_zeitouni := by
  intro concentration timeLaw Ω _ _ Y hX t ht
  let Path := ℕ → ℤ × ℤ
  let X := fun k (w : ℕ → ℤ × ℤ) => w k
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count steps)
  let e := fun k w => (position X k w).1^2 + (position X k w).2^2
  let crossed := fun (n m : ℕ) (c : ℝ) (w : ℕ → ℤ × ℤ) =>
    ∃ u v : ℕ → ℕ, ∀ i < ⌊c * ((Real.log n)^2 / Real.log (Real.log n))⌋₊ + 1,
      u i ≤ v i ∧ v i ≤ m ∧ ((e (u i) w : ℤ) : ℝ) ≤ (2*(n:ℝ))^2 ∧
      ((n:ℝ) * Real.log n^3)^2 ≤ ((e (v i) w : ℤ) : ℝ) ∧
      (i+1 < ⌊c * ((Real.log n)^2 / Real.log (Real.log n))⌋₊ + 1 → v i ≤ u (i+1))
  let Φ := fun (ω : Ω) k => Y k ω
  have hΦ : Measurable Φ := measurable_pi_lambda _ hX.measurable
  have hmap : (ℙ : Measure Ω).map Φ = μ := by
    rw [hX.indep.map_fun_eq_infinitePi_map hX.measurable]
    dsimp [μ]
    congr 1
    ext k : 1
    exact hX.isUniform k
  have : IsProbabilityMeasure μ := hmap ▸ Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have measurableCovers (m n : ℕ) : MeasurableSet {s : Path | Covers X m s (openDisc n)} := by
    change MeasurableSet {s : Path | ∀ x ∈ openDisc n, ∃ k ≤ m, position X k s = x}
    have hpos (k : ℕ) : Measurable (position X k) := by
      unfold position X
      fun_prop
    simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
    measurability
  let M := fun n : ℕ => ⌊Real.exp (t * Real.log n^2)⌋₊
  let P := fun n : ℕ => μ.real {w | Covers X (M n) w (openDisc n)}
  let F := fun c : ℝ => Real.exp (-(6/t)*c)
  let N := fun (c : ℝ) (n : ℕ) => μ.real {w | crossed n (M n) c w}
  let early := fun (c : ℝ) (n : ℕ) => μ.real {w | ∃ m, Covers X m w (openDisc n) ∧ ¬crossed n m c w}
  let late := fun (c : ℝ) (n : ℕ) => μ.real {w | ∃ m, crossed n m c w ∧ ¬Covers X m w (openDisc n)}
  have eq (n : ℕ) : (ℙ {ω | Covers Y (M n) ω (openDisc n)}).toReal = P n := by
    unfold P Measure.real
    rw [← hmap, Measure.map_apply hΦ (measurableCovers _ _)]
    rfl
  change Tendsto (fun n => (ℙ {ω | Covers Y (M n) ω (openDisc n)}).toReal) atTop _
  simp only [eq]
  let center : ℝ := 2/3
  have value : F center = Real.exp (-4/t) := by unfold F center; congr 1; ring
  rw [← value, Metric.tendsto_nhds]
  intro ε hε
  have cont : ContinuousAt F center := by unfold F; fun_prop
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp cont (ε/3) (by linarith)
  let d := min (δ/2) (1/3)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have ds : d < δ := (min_le_left _ _).trans_lt (by linarith)
  let lo := center-d
  let hi := center+d
  have h0 : 0 < lo := by dsimp [lo,center]; linarith [show d ≤ 1/3 from min_le_right _ _]
  have hL : lo < center := by dsimp [lo]; linarith
  have hH : center < hi := by dsimp [hi]; linarith
  have cL := hclose (x := lo) (by rw [Real.dist_eq]; simpa [lo,abs_of_pos hd] using ds)
  have cH := hclose (x := hi) (by rw [Real.dist_eq]; simpa [hi,abs_of_pos hd] using ds)
  have sl : Tendsto (N lo) atTop (𝓝 (F lo)) := timeLaw t lo ht h0
  have sh : Tendsto (N hi) atTop (𝓝 (F hi)) := timeLaw t hi ht (h0.trans (hL.trans hH))
  have el : Tendsto (early lo) atTop (𝓝 0) := concentration.1 lo h0 hL
  have eh : Tendsto (late hi) atTop (𝓝 0) := concentration.2 hi hH
  filter_upwards [Metric.tendsto_nhds.mp sl (ε/3) (by linarith),
    Metric.tendsto_nhds.mp sh (ε/3) (by linarith), Metric.tendsto_nhds.mp el (ε/3) (by linarith),
    Metric.tendsto_nhds.mp eh (ε/3) (by linarith)] with n l h e₁ e₂
  have bound {A B C : Set Path} (inc : A ⊆ B ∪ C) : μ.real A ≤ μ.real B + μ.real C :=
    (measureReal_mono inc).trans (measureReal_union_le _ _)
  have left : P n ≤ N lo n + early lo n := by
    apply bound
    intro w hc
    by_cases hx : crossed n (M n) lo w
    · exact Or.inl hx
    · exact Or.inr ⟨M n,hc,hx⟩
  have right : N hi n ≤ P n + late hi n := by
    apply bound
    intro w hx
    by_cases hc : Covers X (M n) w (openDisc n)
    · exact Or.inl hc
    · exact Or.inr ⟨M n,hx,hc⟩
  rw [Real.dist_eq, abs_lt] at l h e₁ e₂ cL cH ⊢
  constructor <;> linarith

end OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R3
