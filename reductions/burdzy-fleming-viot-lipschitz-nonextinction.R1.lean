import OMAStatements.S_burdzy_fleming_viot_lipschitz_nonextinction

/-!
Reduction R1 for Burdzy's Fleming–Viot non-extinction conjecture in bounded Lipschitz domains
(`burdzy-fleming-viot-lipschitz-nonextinction`).

In `main`, we prove:
* `mem_of_ae_stage`: whenever some initial particle starts outside `D`, the stage hypothesis at
  `j = 0` holds almost nowhere, making the divergence conclusion vacuous; hence we may assume
  `∀ i, x i ∈ D`.
* `isOpen_translate`, `isConnected_translate`, `isBounded_translate`,
  `hasLipschitzBoundary_translate`, `isStage_translate`: translating `D` and the particle
  configurations `x`, `X` by `-x 0` preserves openness, connectedness, boundedness, Lipschitz
  boundary (with the same local isometry `Q`, radius `r`, Lipschitz constant `a`, and graph
  function `g`), and every stage transition `IsStage`, while fixing `0 ∈ D` and `x 0 = 0`
  without changing the driving Brownian motions `B`, uniform indices `R`, or stage durations `T`.

This reduces `burdzy-fleming-viot-lipschitz-nonextinction` to origin-normalized configurations
(`0 ∈ D`, `∀ i, x i ∈ D`, `x 0 = 0`) split into two distinct particle-count regimes:
* `H1`: `N = 2` particles (`k = 0`, the Kwaśnicki 2024 regime);
* `H2`: `N ≥ 3` particles (`1 ≤ k`, the open Lipschitz-domain regime).
-/

namespace OMA.R_burdzy_fleming_viot_lipschitz_nonextinction_R1

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators
open OMA.S_burdzy_fleming_viot_lipschitz_nonextinction

def H1 : Prop :=
  ∀ (d : ℕ) (D : Set (Space (d + 1))), IsOpen D → IsConnected D →
    Bornology.IsBounded D → HasLipschitzBoundary D → 0 ∈ D →
    ∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (x : Fin 2 → Space (d + 1))
        (B : ℕ → Fin 2 → ℝ≥0 → Ω → Space (d + 1))
        (R : ℕ → Ω → Fin 1)
        (X : ℕ → Ω → Fin 2 → Space (d + 1))
        (T : ℕ → Ω → ℝ≥0),
        (∀ i, x i ∈ D) → x 0 = 0 →
        (∀ j i c, IsBrownianReal (fun t ω => B j i t ω c) μ) →
        iIndepFun (fun (j : ℕ × Fin 2 × Fin (d + 1)) ω t =>
          B j.1 j.2.1 t ω j.2.2) μ →
        (∀ j, Measurable (R j)) → iIndepFun R μ →
        (∀ j i, μ {ω | R j ω = i} = 1 / ((0 : ℝ≥0∞) + 1)) →
        IndepFun (fun ω j i t => B j i t ω) (fun ω j => R j ω) μ →
        (∀ j, Measurable (T j)) →
        (∀ᵐ ω ∂μ, X 0 ω = x ∧ ∀ j,
          IsStage D (X j ω) (X (j + 1) ω) (fun i t => B j i t ω) (R j ω) (T j ω)) →
        ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T j ω) atTop atTop

def H2 : Prop :=
  ∀ (d k : ℕ), 1 ≤ k → ∀ (D : Set (Space (d + 1))), IsOpen D → IsConnected D →
    Bornology.IsBounded D → HasLipschitzBoundary D → 0 ∈ D →
    ∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (x : Fin (k + 2) → Space (d + 1))
        (B : ℕ → Fin (k + 2) → ℝ≥0 → Ω → Space (d + 1))
        (R : ℕ → Ω → Fin (k + 1))
        (X : ℕ → Ω → Fin (k + 2) → Space (d + 1))
        (T : ℕ → Ω → ℝ≥0),
        (∀ i, x i ∈ D) → x 0 = 0 →
        (∀ j i c, IsBrownianReal (fun t ω => B j i t ω c) μ) →
        iIndepFun (fun (j : ℕ × Fin (k + 2) × Fin (d + 1)) ω t =>
          B j.1 j.2.1 t ω j.2.2) μ →
        (∀ j, Measurable (R j)) → iIndepFun R μ →
        (∀ j i, μ {ω | R j ω = i} = 1 / ((k : ℝ≥0∞) + 1)) →
        IndepFun (fun ω j i t => B j i t ω) (fun ω j => R j ω) μ →
        (∀ j, Measurable (T j)) →
        (∀ᵐ ω ∂μ, X 0 ω = x ∧ ∀ j,
          IsStage D (X j ω) (X (j + 1) ω) (fun i t => B j i t ω) (R j ω) (T j ω)) →
        ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T j ω) atTop atTop

lemma preimage_add_eq_image_sub {d : ℕ} (D : Set (Space d)) (v : Space d) :
    (fun z => z + v) ⁻¹' D = (fun z => z - v) '' D := by
  ext z
  constructor
  · intro hz
    exact ⟨z + v, hz, by abel_nf⟩
  · rintro ⟨w, hw, rfl⟩
    simpa [sub_add_cancel] using hw

lemma isOpen_translate {d : ℕ} {D : Set (Space d)} (hD : IsOpen D) (v : Space d) :
    IsOpen ((fun z => z + v) ⁻¹' D) :=
  hD.preimage (continuous_id.add continuous_const)

lemma isConnected_translate {d : ℕ} {D : Set (Space d)} (hconn : IsConnected D) (v : Space d) :
    IsConnected ((fun z => z + v) ⁻¹' D) := by
  rw [preimage_add_eq_image_sub]
  exact hconn.image (fun z => z - v) (continuous_id.sub continuous_const).continuousOn

lemma isBounded_translate {d : ℕ} {D : Set (Space d)} (hbdd : Bornology.IsBounded D)
    (v : Space d) : Bornology.IsBounded ((fun z => z + v) ⁻¹' D) := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : Space d)
  refine (Metric.isBounded_ball (x := -v) (r := R)).subset (fun z hz => ?_)
  have hmem : z + v ∈ Metric.ball (0 : Space d) R := hR hz
  simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hmem

lemma frontier_translate {d : ℕ} (D : Set (Space d)) (v : Space d) :
    frontier ((fun z => z + v) ⁻¹' D) = (fun z => z + v) ⁻¹' frontier D := by
  let e : Space d ≃ₜ Space d := Homeomorph.addRight v
  exact (e.preimage_frontier D).symm

lemma hasLipschitzBoundary_translate {d : ℕ} {D : Set (Space (d + 1))}
    (hlip : HasLipschitzBoundary D) (v : Space (d + 1)) :
    HasLipschitzBoundary ((fun z => z + v) ⁻¹' D) := by
  intro x hx
  rw [frontier_translate] at hx
  obtain ⟨Q, r, a, g, hr, hlip_g, hg0, hiff⟩ := hlip (x + v) hx
  refine ⟨Q, r, a, g, hr, hlip_g, hg0, fun y hy => ?_⟩
  have hy' : y + v ∈ Metric.ball (x + v) r := by
    simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
  have hsub : (y + v) - (x + v) = y - x := add_sub_add_right_eq_sub y x v
  simpa [Set.mem_preimage, hsub] using hiff (y + v) hy'

lemma isStage_translate {d k : ℕ} {D : Set (Space d)} {x y : Fin (k + 2) → Space d}
    {B : Fin (k + 2) → ℝ≥0 → Space d} {r : Fin (k + 1)} {t : ℝ≥0}
    (hstage : IsStage D x y B r t) (v : Space d) :
    IsStage ((fun z => z + v) ⁻¹' D) (fun i => x i - v) (fun i => y i - v) B r t := by
  rcases hstage with ⟨hxD, hstay, dead, hdead_out, hsurv, hy_dead, hy_other⟩
  refine ⟨?_, ?_, dead, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [Set.mem_preimage, sub_add_cancel] using hxD i
  · intro s hs i
    have h := hstay s hs i
    have heq : x i - v + B i s + v = x i + B i s := by abel
    simpa [Set.mem_preimage, heq] using h
  · have heq : x dead - v + B dead t + v = x dead + B dead t := by abel
    simpa [Set.mem_preimage, heq] using hdead_out
  · intro i hi
    have h := hsurv i hi
    have heq : x i - v + B i t + v = x i + B i t := by abel
    simpa [Set.mem_preimage, heq] using h
  · dsimp only
    rw [hy_dead]
    abel
  · intro i hi
    dsimp only
    rw [hy_other i hi]
    abel

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_fleming_viot_lipschitz_nonextinction.main := by
  intro h1 h2 d k D hD hconn hbdd hlip Ω mΩ μ hμ x B R X T
    hB hBindep hRm hRindep hRunif hBR hTm hstage
  by_cases hxD : ∀ i, x i ∈ D
  · let v : Space (d + 1) := x 0
    let D' : Set (Space (d + 1)) := (fun z => z + v) ⁻¹' D
    let x' : Fin (k + 2) → Space (d + 1) := fun i => x i - v
    let X' : ℕ → Ω → Fin (k + 2) → Space (d + 1) := fun j ω i => X j ω i - v
    have hD' : IsOpen D' := isOpen_translate hD v
    have hconn' : IsConnected D' := isConnected_translate hconn v
    have hbdd' : Bornology.IsBounded D' := isBounded_translate hbdd v
    have hlip' : HasLipschitzBoundary D' := hasLipschitzBoundary_translate hlip v
    have h0' : (0 : Space (d + 1)) ∈ D' := by
      simpa [D', v, Set.mem_preimage] using hxD 0
    have hx'D : ∀ i, x' i ∈ D' := fun i => by
      simpa [D', x', Set.mem_preimage, sub_add_cancel] using hxD i
    have hx'0 : x' 0 = 0 := sub_self (x 0)
    have hstage' : ∀ᵐ ω ∂μ, X' 0 ω = x' ∧ ∀ j,
        IsStage D' (X' j ω) (X' (j + 1) ω) (fun i t => B j i t ω) (R j ω) (T j ω) := by
      filter_upwards [hstage] with ω ⟨hX0, hst⟩
      refine ⟨?_, fun j => isStage_translate (hst j) v⟩
      funext i
      simp [X', x', hX0]
    cases k with
    | zero =>
      exact h1 d D' hD' hconn' hbdd' hlip' h0' Ω mΩ μ hμ x' B R X' T
        hx'D hx'0 hB hBindep hRm hRindep (by simpa using hRunif) hBR hTm hstage'
    | succ k' =>
      exact h2 d (k' + 1) (Nat.succ_pos k') D' hD' hconn' hbdd' hlip' h0' Ω mΩ μ hμ x' B R X' T
        hx'D hx'0 hB hBindep hRm hRindep hRunif hBR hTm hstage'
  · filter_upwards [hstage] with ω ⟨hX0, hst⟩
    exfalso
    apply hxD
    intro i
    have h0 := (hst 0).1 i
    simpa [hX0] using h0

end OMA.R_burdzy_fleming_viot_lipschitz_nonextinction_R1
