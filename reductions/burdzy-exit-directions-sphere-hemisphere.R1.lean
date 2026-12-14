import OMAStatements.S_burdzy_exit_directions_sphere_hemisphere

/-!
Reduction R1 for Burdzy's asymptotic exit-directions conjecture
(`burdzy-exit-directions-sphere-hemisphere`, Problem 1 of Burdzy's open problems).

In `main`, we prove:
* `continuous_path_ae`: from coordinatewise `IsBrownianReal`, the `d`-dimensional path
  `t ↦ path X ω t` is almost surely continuous on `ℝ≥0`.
* `exitTime_inter_ball_eq` and `asymptoticDirections_inter_ball_eq`: for any continuous path
  `path X ω` leaving an open domain `D` containing `0`, the compact trajectory image
  `path X ω '' Set.Icc 0 (exitTime X D ω)` lies inside an open ball `Metric.ball 0 (m + 1)`.
  Truncating `D` to the bounded open domain `D ∩ Metric.ball 0 (m + 1)` preserves both
  nonemptiness of `exitTimes` and the exact exit time `exitTime`, hence leaves
  `asymptoticDirections` unchanged.
* `bounded_reduction`: taking the countable intersection of almost-sure events over `m : ℕ`
  reduces arbitrary (possibly unbounded) open domains `D` to *bounded* open domains.

This reduces `burdzy-exit-directions-sphere-hemisphere` to bounded open domains in two
geometrically distinct Brownian regimes (double points exist in `d = 3`, while paths are
a.s. simple in `d ≥ 4`):
* `H1`: `d = 3`, bounded open domains `D` containing `0`;
* `H2`: `d ≥ 4`, bounded open domains `D` containing `0`.
-/

namespace OMA.R_burdzy_exit_directions_sphere_hemisphere_R1

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace
open OMA.S_burdzy_exit_directions_sphere_hemisphere

def H1 : Prop :=
  ∀ (D : Set (EuclideanSpace ℝ (Fin 3))), IsOpen D → 0 ∈ D → Bornology.IsBounded D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 3 → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (X i) P) →
    iIndepFun (fun i ω t => X i t ω) P →
    ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty → IsSphereOrHemisphere (asymptoticDirections X D ω)

def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d →
    ∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsOpen D → 0 ∈ D → Bornology.IsBounded D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin d → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (X i) P) →
    iIndepFun (fun i ω t => X i t ω) P →
    ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty → IsSphereOrHemisphere (asymptoticDirections X D ω)

lemma continuous_path_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Fin d → ℝ≥0 → Ω → ℝ} (hX : ∀ i, IsBrownianReal (X i) P) :
    ∀ᵐ ω ∂P, Continuous (path X ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin d, Continuous (fun t => X i t ω) :=
    ae_all_iff.mpr (fun i => (hX i).cont)
  filter_upwards [hall] with ω hω
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi hω)

lemma exists_ball_covering_Icc {d : ℕ} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (τ : ℝ≥0) :
    ∃ m : ℕ, ∀ t ≤ τ, f t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1) := by
  have hcomp : IsCompact (f '' Set.Icc 0 τ) := isCompact_Icc.image hf
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨m, hm⟩ := exists_nat_ge R
  refine ⟨m, fun t ht => ?_⟩
  have hmem : f t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR ⟨t, ⟨bot_le, ht⟩, rfl⟩
  exact Metric.ball_subset_ball (by linarith) hmem

lemma exitTimes_subset_inter {Ω : Type} {d : ℕ} (X : Fin d → ℝ≥0 → Ω → ℝ)
    (D B : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) :
    exitTimes X D ω ⊆ exitTimes X (D ∩ B) ω :=
  fun _ ⟨ht_pos, ht_notD⟩ => ⟨ht_pos, fun h => ht_notD h.1⟩

lemma exitTime_inter_ball_eq {Ω : Type} {d : ℕ} (X : Fin d → ℝ≥0 → Ω → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) (R : ℝ)
    (hne : (exitTimes X D ω).Nonempty)
    (hball : ∀ t ≤ exitTime X D ω, path X ω t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    exitTime X (D ∩ Metric.ball 0 R) ω = exitTime X D ω := by
  have hsub := exitTimes_subset_inter X D (Metric.ball 0 R) ω
  have hne' : (exitTimes X (D ∩ Metric.ball 0 R) ω).Nonempty := hne.mono hsub
  apply le_antisymm
  · exact csInf_le_csInf (OrderBot.bddBelow _) hne hsub
  · refine le_csInf hne' (fun t ht => ?_)
    by_contra hlt
    push Not at hlt
    have hmem_ball : path X ω t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
      hball t (le_of_lt hlt)
    have hnot_exit : t ∉ exitTimes X D ω := fun h => not_le_of_gt hlt (csInf_le (OrderBot.bddBelow _) h)
    have hmem_D : path X ω t ∈ D := by
      by_contra hnotD
      exact hnot_exit ⟨ht.1, hnotD⟩
    exact ht.2 ⟨hmem_D, hmem_ball⟩

lemma asymptoticDirections_inter_ball_eq {Ω : Type} {d : ℕ} (X : Fin d → ℝ≥0 → Ω → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) (R : ℝ)
    (hne : (exitTimes X D ω).Nonempty)
    (hball : ∀ t ≤ exitTime X D ω, path X ω t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    asymptoticDirections X (D ∩ Metric.ball 0 R) ω = asymptoticDirections X D ω := by
  unfold asymptoticDirections
  rw [exitTime_inter_ball_eq X D ω R hne hball]

lemma bounded_reduction {d : ℕ}
    (hbdd : ∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsOpen D → 0 ∈ D → Bornology.IsBounded D →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin d → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (X i) P) →
      iIndepFun (fun i ω t => X i t ω) P →
      ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty → IsSphereOrHemisphere (asymptoticDirections X D ω))
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : IsOpen D) (h0 : 0 ∈ D)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin d → ℝ≥0 → Ω → ℝ) (hX : ∀ i, IsBrownianReal (X i) P)
    (hindep : iIndepFun (fun i ω t => X i t ω) P) :
    ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty → IsSphereOrHemisphere (asymptoticDirections X D ω) := by
  have hall_m : ∀ᵐ ω ∂P, ∀ m : ℕ,
      (exitTimes X (D ∩ Metric.ball 0 ((m : ℝ) + 1)) ω).Nonempty →
      IsSphereOrHemisphere (asymptoticDirections X (D ∩ Metric.ball 0 ((m : ℝ) + 1)) ω) := by
    refine ae_all_iff.mpr (fun m => ?_)
    refine hbdd (D ∩ Metric.ball 0 ((m : ℝ) + 1)) (hD.inter Metric.isOpen_ball)
      ⟨h0, Metric.mem_ball_self (by positivity)⟩
      (Metric.isBounded_ball.subset Set.inter_subset_right) Ω P X hX hindep
  filter_upwards [continuous_path_ae hX, hall_m] with ω hcont hm hne
  obtain ⟨m, hball⟩ := exists_ball_covering_Icc hcont (exitTime X D ω)
  have hne_m : (exitTimes X (D ∩ Metric.ball 0 ((m : ℝ) + 1)) ω).Nonempty :=
    hne.mono (exitTimes_subset_inter X D (Metric.ball 0 ((m : ℝ) + 1)) ω)
  rw [← asymptoticDirections_inter_ball_eq X D ω ((m : ℝ) + 1) hne hball]
  exact hm m hne_m

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_exit_directions_sphere_hemisphere.main := by
  intro h1 h2 d hd D hD h0 Ω _ P _ X hX hindep
  by_cases hd3 : d = 3
  · subst hd3
    exact bounded_reduction h1 D hD h0 Ω P X hX hindep
  · exact bounded_reduction (h2 d (by omega)) D hD h0 Ω P X hX hindep

end OMA.R_burdzy_exit_directions_sphere_hemisphere_R1
