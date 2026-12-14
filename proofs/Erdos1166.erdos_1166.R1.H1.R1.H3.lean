import OMAReductions.R_Erdos1166_erdos_1166_R1_H1_R1
import Mathlib

-- Step Erdos1166.erdos_1166.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1166.erdos_1166.R1.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is by @apullin, PR 218382, with the credits below)
-- H3 has the same text as hypothesis H3 of reduction Erdos1165.erdos_1165.variants.hao_li_okada_zheng.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1165.erdos_1165.variants.hao_li_okada_zheng.R1.H3.lean

/-!
# Infinitely many 3-way favourite-site ties across local-time heights (Erdős 1165, `H3`)

Complete proof of `OMA.R_Erdos1166_erdos_1166_R1_H1_R1.H3`, assembled from:
- Scale-ladder and mixing contraction reduction (`Erdos1165.erdos_1165.R1.H1.R1`, authored by
  `@Narden91`, Apache-2.0).
- Single-scale 3-way tie escape lower bound (`Erdos1165.erdos_1165.R1.H1.R1.H1`, authored by
  Michael Siebert, Apache-2.0, with binomial/block estimates adapted from
  `Erdos1166.erdos_1166.variants.erdos_taylor.R1.H3`).
- Asymptotic mixing / quasi-independence of 3-way tie avoidance
  (`Erdos1165.erdos_1165.R1.H1.R1.H2`, with finite path counting and return bounds adapted from
  `Erdos1165.erdos_1165.R1.H2.R1.H1` authored by `@LordMike`, Apache-2.0).
- First Borel–Cantelli (`MeasureTheory.ae_eventually_notMem`) transferring summable missed-window
  probabilities from `R1.H1` to infinitely many local-time heights with at least 3 favourite sites.
-/

section ChainSection

-- Reduction Erdos1165.erdos_1165.R1.H1.R1 of step Erdos1165.erdos_1165.R1.H1
-- Credit: @Narden91

-- # Scale-Ladder and Mixing Contraction Reduction for Erdős Problem 1165 (`R1.H1`)
--
-- Reduces `HLOZH3.Chain.TargetH1` (existence of summable local-time windows
-- `[j, b j]` for 3-way favourite-site ties of the 2D simple random walk, following
-- Hao-Li-Okada-Zheng, arXiv:2409.00995, Section 5) to two independent probabilistic pillars:
--
-- * `H1`: Uniform positive probability `c > 0` of hitting a 3-way favourite-site tie within a
-- finite local-time shell `[a, T a]` (single-scale Paley-Zygmund lower bound).
-- * `H2`: Asymptotic mixing / quasi-independence of 3-way tie avoidance across widely separated
-- local-time windows `[j, a]` and `[S, U]` as `S → ∞`, uniformly in `U ≥ S`.
--
-- Inside `main`, we prove completely unconditionally:
-- 1. Probability-measure normalization of the canonical 2D simple random walk product measure
-- `μ = Measure.infinitePi (fun _ => cond Measure.count steps)` using `Measure.count steps = 4`.
-- 2. Finite-horizon truncation invariance and measurability of `hit m 3` and of every finite
-- window union `{w | ∃ m ∈ Icc a b, w ∈ hit m 3}`, yielding exact complement probabilities
-- `μ (miss a (T a)) ≤ 1 - c'`.
-- 3. Inductive geometric-contraction chaining across mixing-separated shells `[S_r, T S_r]`,
-- showing `μ (miss j a_r) ≤ (1 - c')^r + 2^(-(j+1))` and hence `μ (miss j (b j)) ≤ 2^(-j)`.
-- 4. Geometric-series summability `∑' j, μ (miss j (b j)) ≤ ∑' j, (1/2)^j < ∞`.

namespace HLOZH3.Chain

open Erdos1165 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private def TargetH1 : Prop :=
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) Erdos1165.steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n+1)).sup fun i =>
    Erdos1165.localTime inc n w (Erdos1165.position inc i w)
  let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
    (k : ℕ∞) ≤ (Erdos1165.favouriteSites inc n w).encard}
  ∃ b : ℕ → ℕ, (∑' j : ℕ, μ {w | ¬ ∃ m ∈ Finset.Icc j (b j), w ∈ hit m 3}) ≠ ∞

private lemma steps_count_ne_zero :
    (Measure.count : Measure (ℤ × ℤ)) steps ≠ 0 := by
  intro h0
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
  have hle : (Measure.count : Measure (ℤ × ℤ)) {((1 : ℤ), (0 : ℤ))} ≤
      (Measure.count : Measure (ℤ × ℤ)) steps :=
    measure_mono (Set.singleton_subset_iff.2 hmem)
  rw [h0, Measure.count_singleton] at hle
  exact one_ne_zero (le_zero_iff.1 hle)

private lemma steps_count_ne_top :
    (Measure.count : Measure (ℤ × ℤ)) steps ≠ ∞ := by
  have hfin : steps.Finite := by
    change ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Set (ℤ × ℤ)).Finite
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  exact ne_of_lt (by simp [Measure.count_apply_finite _ hfin])

private lemma isProb_stepCond :
    IsProbabilityMeasure (ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps) := by
  refine ⟨?_⟩
  rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete (s := steps)), Set.inter_univ]
  exact ENNReal.inv_mul_cancel steps_count_ne_zero steps_count_ne_top

private lemma isProb_srw :
    IsProbabilityMeasure (Measure.infinitePi
      (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure
      (ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps) :=
    fun _ => isProb_stepCond
  infer_instance

private lemma measurableSet_hit_three (m : ℕ) :
    let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
    let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
      localTime inc n w (position inc i w)
    MeasurableSet {w : ℕ → ℤ × ℤ | ∃ n, peak n w = m ∧
      (3 : ℕ∞) ≤ (favouriteSites inc n w).encard} := by
  classical
  intro inc peak
  have hstep : ∀ n : ℕ, MeasurableSet {w : ℕ → ℤ × ℤ | peak n w = m ∧
      (3 : ℕ∞) ≤ (favouriteSites inc n w).encard} := by
    intro n
    let cut (w : ℕ → ℤ × ℤ) (i : Fin n) := w i
    let extend (v : Fin n → ℤ × ℤ) (i : ℕ) := if hi : i < n then v ⟨i, hi⟩ else 0
    have hcut : Measurable cut := measurable_pi_lambda _ fun i => measurable_pi_apply i.1
    let T : Set (Fin n → ℤ × ℤ) := {v | peak n (extend v) = m ∧
      (3 : ℕ∞) ≤ (favouriteSites inc n (extend v)).encard}
    have hT : MeasurableSet T := (Set.to_countable T).measurableSet
    convert hcut hT using 1
    ext w
    have hpos : ∀ k ≤ n, position inc k (extend (cut w)) = position inc k w := by
      intro k hk
      unfold position
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n := lt_of_lt_of_le (Finset.mem_range.1 hi) hk
      simp [inc, extend, cut, hilt]
    have hloc : ∀ x : ℤ × ℤ, localTime inc n (extend (cut w)) x = localTime inc n w x := by
      intro x
      unfold localTime
      congr 1
      refine Finset.filter_congr fun k hk => ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [hpos k hkle]
    have hpeak : peak n (extend (cut w)) = peak n w := by
      dsimp [peak]
      refine Finset.sup_congr rfl fun i hi => ?_
      have hile : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [hpos i hile, hloc]
    have hfav : favouriteSites inc n (extend (cut w)) = favouriteSites inc n w := by
      ext x
      simp only [favouriteSites, Set.mem_ofPred_eq, hloc]
    change (peak n w = m ∧ (3 : ℕ∞) ≤ (favouriteSites inc n w).encard) ↔
      (peak n (extend (cut w)) = m ∧ (3 : ℕ∞) ≤ (favouriteSites inc n (extend (cut w))).encard)
    rw [hpeak, hfav]
  have hunion : {w : ℕ → ℤ × ℤ | ∃ n, peak n w = m ∧
      (3 : ℕ∞) ≤ (favouriteSites inc n w).encard} =
      ⋃ n : ℕ, {w : ℕ → ℤ × ℤ | peak n w = m ∧ (3 : ℕ∞) ≤ (favouriteSites inc n w).encard} := by
    ext w
    simp
  rw [hunion]
  exact MeasurableSet.iUnion hstep

private lemma measurableSet_win_hit_three (a b : ℕ) :
    let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
    let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
      localTime inc n w (position inc i w)
    let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
      (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
    MeasurableSet {w : ℕ → ℤ × ℤ | ∃ m ∈ Finset.Icc a b, w ∈ hit m 3} := by
  intro inc peak hit
  have hunion : {w : ℕ → ℤ × ℤ | ∃ m ∈ Finset.Icc a b, w ∈ hit m 3} =
      ⋃ m ∈ Finset.Icc a b, hit m 3 := by
    ext w
    simp
  rw [hunion]
  exact Finset.measurableSet_biUnion (Finset.Icc a b) fun m _ => measurableSet_hit_three m

-- Single-scale lower bound (HLOZ24, Section 5): there exist a constant `c > 0` and a horizon
-- function `T : ℕ → ℕ` with `a ≤ T a` such that every local-time window `[a, T a]` contains a
-- 3-way favourite-site tie with probability at least `c`.
def H1 : Prop :=
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
    localTime inc n w (position inc i w)
  let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
    (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
  ∃ (c : ℝ) (T : ℕ → ℕ), 0 < c ∧ (∀ a : ℕ, a ≤ T a) ∧
    ∀ a : ℕ, ENNReal.ofReal c ≤ μ {w | ∃ m ∈ Finset.Icc a (T a), w ∈ hit m 3}

-- Asymptotic mixing across separated local-time windows: for any initial window `[j, a]` and
-- tolerance `ε > 0`, there exists a separation height `S ≥ a` such that avoiding 3-way ties on
-- `[j, a]` and on `[S, U]` decouple up to additive error `ε`, uniformly for all `U ≥ S`.
def H2 : Prop :=
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
    localTime inc n w (position inc i w)
  let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
    (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
  ∀ (j a : ℕ), j ≤ a → ∀ ε : ℝ, 0 < ε →
    ∃ S : ℕ, a ≤ S ∧ ∀ U : ℕ, S ≤ U →
      μ ({w | ¬ ∃ m ∈ Finset.Icc j a, w ∈ hit m 3} ∩
         {w | ¬ ∃ m ∈ Finset.Icc S U, w ∈ hit m 3}) ≤
        μ {w | ¬ ∃ m ∈ Finset.Icc j a, w ∈ hit m 3} *
          μ {w | ¬ ∃ m ∈ Finset.Icc S U, w ∈ hit m 3} + ENNReal.ofReal ε

theorem main : H1 → H2 → HLOZH3.Chain.TargetH1 := by
  intro h1 h2
  let μ := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)
  let inc (i : ℕ) (w : ℕ → ℤ × ℤ) := w i
  let peak (n : ℕ) (w : ℕ → ℤ × ℤ) := (Finset.range (n + 1)).sup fun i =>
    localTime inc n w (position inc i w)
  let hit (m k : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ∃ n, peak n w = m ∧
    (k : ℕ∞) ≤ (favouriteSites inc n w).encard}
  let miss (a b : ℕ) : Set (ℕ → ℤ × ℤ) := {w | ¬ ∃ m ∈ Finset.Icc a b, w ∈ hit m 3}
  have : IsProbabilityMeasure μ := isProb_srw
  obtain ⟨c, T, hc_pos, hT_ge, hT_prob⟩ := h1
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc_pos (by norm_num)
  have hc'_le : c' ≤ 1 / 2 := min_le_right _ _
  have hc'_le_c : c' ≤ c := min_le_left _ _
  let q : ℝ := 1 - c'
  have hq_nonneg : 0 ≤ q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hmiss_step : ∀ a : ℕ, μ (miss a (T a)) ≤ ENNReal.ofReal q := by
    intro a
    let E : Set (ℕ → ℤ × ℤ) := {w | ∃ m ∈ Finset.Icc a (T a), w ∈ hit m 3}
    have hE_meas : MeasurableSet E := measurableSet_win_hit_three a (T a)
    have hcompl : miss a (T a) = Eᶜ := rfl
    rw [hcompl, prob_compl_eq_one_sub hE_meas]
    have hlow : ENNReal.ofReal c' ≤ μ E :=
      (ENNReal.ofReal_le_ofReal hc'_le_c).trans (hT_prob a)
    have hsub : 1 - μ E ≤ 1 - ENNReal.ofReal c' := tsub_le_tsub_left hlow 1
    have h1q : 1 - ENNReal.ofReal c' = ENNReal.ofReal q := by
      dsimp [q]
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hc'_pos.le]
    exact hsub.trans_eq h1q
  have hex_bound : ∀ j : ℕ, ∃ B : ℕ, μ (miss j B) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    intro j
    let ε : ℝ := (c' / 2) * (1 / 2 : ℝ) ^ (j + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hind : ∀ r : ℕ, ∃ a : ℕ, j ≤ a ∧
        μ (miss j a) ≤ ENNReal.ofReal (q ^ r + (1 / 2 : ℝ) ^ (j + 1)) := by
      intro r
      induction r with
      | zero =>
        refine ⟨j, le_rfl, ?_⟩
        calc μ (miss j j)
            ≤ 1 := prob_le_one
          _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ ENNReal.ofReal (q ^ 0 + (1 / 2 : ℝ) ^ (j + 1)) := by
              apply ENNReal.ofReal_le_ofReal
              rw [pow_zero]
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
              linarith
      | succ r ih =>
        obtain ⟨a, hja, ha⟩ := ih
        obtain ⟨S, haS, hmix⟩ := h2 j a hja ε hε_pos
        let a' : ℕ := T S
        have hSa' : S ≤ a' := hT_ge S
        have hja' : j ≤ a' := hja.trans (haS.trans hSa')
        have hsub : miss j a' ⊆ miss j a ∩ miss S a' := by
          intro w hw
          refine ⟨fun ⟨m, hm, hwm⟩ => hw ⟨m, ?_, hwm⟩, fun ⟨m, hm, hwm⟩ => hw ⟨m, ?_, hwm⟩⟩
          · rcases Finset.mem_Icc.1 hm with ⟨h1m, h2m⟩
            exact Finset.mem_Icc.2 ⟨h1m, h2m.trans (haS.trans hSa')⟩
          · rcases Finset.mem_Icc.1 hm with ⟨h1m, h2m⟩
            exact Finset.mem_Icc.2 ⟨(hja.trans haS).trans h1m, h2m⟩
        have h1 : μ (miss j a') ≤ μ (miss j a) * μ (miss S a') + ENNReal.ofReal ε :=
          (measure_mono hsub).trans (hmix a' hSa')
        have h2' : μ (miss j a) * μ (miss S a') + ENNReal.ofReal ε ≤
            ENNReal.ofReal (q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * ENNReal.ofReal q + ENNReal.ofReal ε :=
          add_le_add (mul_le_mul' ha (hmiss_step S)) le_rfl
        have h3 : ENNReal.ofReal (q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * ENNReal.ofReal q + ENNReal.ofReal ε =
            ENNReal.ofReal ((q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * q + ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hε_pos.le]
        have h4 : (q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * q + ε ≤ q ^ (r + 1) + (1 / 2 : ℝ) ^ (j + 1) := by
          have hdiff : (q ^ (r + 1) + (1 / 2 : ℝ) ^ (j + 1)) -
              ((q ^ r + (1 / 2 : ℝ) ^ (j + 1)) * q + ε) =
              (c' / 2) * (1 / 2 : ℝ) ^ (j + 1) := by
            dsimp [ε, q]
            rw [pow_succ (1 - c') r]
            ring
          have hnn : 0 ≤ (c' / 2) * (1 / 2 : ℝ) ^ (j + 1) := by positivity
          linarith
        exact ⟨a', hja', h1.trans (h2'.trans (h3.trans_le (ENNReal.ofReal_le_ofReal h4)))⟩
    have htend : Tendsto (fun r : ℕ => q ^ r) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1
    obtain ⟨r, hr⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) by positivity))).exists
    obtain ⟨B, _, hB⟩ := hind r
    refine ⟨B, hB.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [pow_succ] at hr ⊢
    linarith
  choose b hb using hex_bound
  refine ⟨b, ?_⟩
  have htsum_le : (∑' j : ℕ, μ (miss j (b j))) ≤ ∑' j : ℕ, ((1 / 2 : ℝ≥0∞)) ^ j := by
    refine ENNReal.tsum_le_tsum fun j => (hb j).trans_eq ?_
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hgeom : (∑' j : ℕ, ((1 / 2 : ℝ≥0∞)) ^ j) = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  have hlt : (∑' j : ℕ, μ (miss j (b j))) < ∞ :=
    lt_of_le_of_lt (htsum_le.trans_eq hgeom) (by simp)
  exact ne_of_lt hlt

end HLOZH3.Chain

end ChainSection

section ScaleSection

-- # Uniform probability of a three-way favourite-site tie
--
-- At local-time height `m`, a walk that avoids the current favourites can produce a new
-- favourite before the height increases. Last-exit decomposition and the planar heat kernel
-- bound give an escape probability at least a constant times `1 / √m`, even with two sites
-- to avoid. Two successive escapes yield a conditional tie probability at least a constant
-- times `1 / m`, and iteration across a doubling window gives a uniform lower bound.
--
-- The binomial heat-kernel estimates and the independent-block estimate for large local
-- times are adapted from `Erdos1166.erdos_1166.variants.erdos_taylor.R1.H3`.

open Erdos1165 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Function

namespace HLOZH3.Scale

def maxLocalTime {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  (Finset.range (n + 1)).sup fun k ↦ localTime X n ω (position X k ω)

-- Every site has local time at most the maximal local time.
theorem localTime_le_maxLocalTime {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω)
    (x : ℤ × ℤ) : localTime X n ω x ≤ maxLocalTime X n ω := by
  by_cases h : localTime X n ω x = 0
  · rw [h]
    exact Nat.zero_le _
  · have hpos : 0 < ((Finset.range (n + 1)).filter fun k ↦ position X k ω = x).card :=
      Nat.pos_of_ne_zero h
    obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hk
    rw [← hk.2]
    exact Finset.le_sup (f := fun j ↦ localTime X n ω (position X j ω)) hk.1

-- A site is a favourite site at time `n` if and only if its local time equals the maximal local
-- time.
theorem mem_favouriteSites_iff {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω)
    (x : ℤ × ℤ) : x ∈ favouriteSites X n ω ↔ localTime X n ω x = maxLocalTime X n ω := by
  constructor
  · intro hx
    refine le_antisymm (localTime_le_maxLocalTime X n ω x) ?_
    exact Finset.sup_le fun k _ ↦ hx _
  · intro h
    show ∀ y, localTime X n ω y ≤ localTime X n ω x
    intro y
    rw [h]
    exact localTime_le_maxLocalTime X n ω y

end HLOZH3.Scale

namespace HLOZH3.Scale

-- Partial sums of a step sequence.
def pos (y : ℕ → ℤ × ℤ) (t : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range t, y i

-- Number of visits to the origin at times `0, …, n`.
def visits (y : ℕ → ℤ × ℤ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun t ↦ pos y t = 0).card

def sh (t : ℕ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ y (t + i)

def path {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : ℕ → ℤ × ℤ := fun i ↦ X i ω

-- `A` depends only on the first `m` coordinates.
def Det (m : ℕ) (A : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ y y' : ℕ → ℤ × ℤ, (∀ i < m, y i = y' i) → y ∈ A → y' ∈ A

lemma pos_shift (y : ℕ → ℤ × ℤ) (t s : ℕ) : pos y (t + s) = pos y t + pos (sh t y) s :=
  Finset.sum_range_add _ _ _

lemma pos_congr {y y' : ℕ → ℤ × ℤ} {m t : ℕ} (h : ∀ i < m, y i = y' i) (ht : t ≤ m) :
    pos y t = pos y' t :=
  Finset.sum_congr rfl fun i hi ↦ h i (by rw [Finset.mem_range] at hi; omega)

lemma visits_congr {y y' : ℕ → ℤ × ℤ} {n : ℕ} (h : ∀ i < n, y i = y' i) :
    visits y n = visits y' n := by
  unfold visits
  congr 1
  refine Finset.filter_congr fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [pos_congr h (by omega)]

-- extension by zero of a finite window
def ext (m : ℕ) (z : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ if h : i < m then z ⟨i, h⟩ else 0

lemma map_window {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ X (j + i) ω) ℙ =
      Measure.pi (fun _ : Fin n ↦ Measure.map (X 0) ℙ) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (j + i)) ℙ :=
    hX.indep.precomp (g := fun i : Fin n ↦ j + (i : ℕ)) fun a b h ↦ Fin.ext (by simpa using h)
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hX.measurable _).aemeasurable).mp hind]
  congr 1
  funext i
  exact Eq.trans (hX.isUniform (j + i)) (Eq.symm (hX.isUniform 0))

lemma det_pre {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A)
    (j : ℕ) : {ω | sh j (path X ω) ∈ A} =
      (fun ω (i : Fin m) ↦ X (j + i) ω) ⁻¹' {z | ext m z ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]

lemma meas_window {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (m j : ℕ) :
    Measurable (fun ω (i : Fin m) ↦ X (j + i) ω) :=
  measurable_pi_iff.mpr fun _ ↦ hX.measurable _

lemma det_meas {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) (j : ℕ) :
    MeasurableSet {ω | sh j (path X ω) ∈ A} := by
  rw [det_pre X hA j]
  exact meas_window hX m j (Set.to_countable _).measurableSet

lemma sh_zero (y : ℕ → ℤ × ℤ) : sh 0 y = y := funext fun i ↦ by simp [sh]

lemma path_eq {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (A : Set (ℕ → ℤ × ℤ)) :
    {ω | path X ω ∈ A} = {ω | sh 0 (path X ω) ∈ A} := by
  simp only [sh_zero]

-- fixed-time Markov property: shifting does not change probabilities
lemma prob_shift {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)}
    (hA : Det m A) (j : ℕ) :
    ℙ {ω | sh j (path X ω) ∈ A} = ℙ {ω | path X ω ∈ A} := by
  have hT : MeasurableSet {z : Fin m → ℤ × ℤ | ext m z ∈ A} := (Set.to_countable _).measurableSet
  rw [path_eq, det_pre X hA, det_pre X hA, ← Measure.map_apply (meas_window hX m j) hT,
    ← Measure.map_apply (meas_window hX m 0) hT, map_window hX, map_window hX]

end HLOZH3.Scale

namespace HLOZH3.Scale

lemma preA {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det t A) :
    {ω | path X ω ∈ A} = (fun ω (i : Finset.range t) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : i ∈ Finset.range t then z ⟨i, h⟩ else 0) ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [hi, path]
  · exact hA _ _ fun i hi ↦ by simp [hi, path]

lemma preB {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t s : ℕ} {B : Set (ℕ → ℤ × ℤ)} (hB : Det s B) :
    {ω | sh t (path X ω) ∈ B} = (fun ω (i : Finset.Ico t (t + s)) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then z ⟨t + i, h⟩ else 0) ∈ B} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have key : ∀ i < s, sh t (path X ω) i =
      (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then
        (fun (i : Finset.Ico t (t + s)) ↦ X i ω) ⟨t + i, h⟩ else 0) i := by
    intro i hi
    have hm : t + i ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hm, sh, path]
  constructor
  · exact hB _ _ key
  · exact hB _ _ fun i hi ↦ (key i hi).symm

-- independence of disjoint blocks, combined with the Markov property
lemma prob_block {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {t s : ℕ}
    {A B : Set (ℕ → ℤ × ℤ)} (hA : Det t A) (hB : Det s B) :
    ℙ {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      ℙ {ω | path X ω ∈ A} * ℙ {ω | path X ω ∈ B} := by
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hind := hX.indep.indepFun_finset (Finset.range t) (Finset.Ico t (t + s)) hdisj
    hX.measurable
  have hset : {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      {ω | path X ω ∈ A} ∩ {ω | sh t (path X ω) ∈ B} := rfl
  rw [hset, ← prob_shift hX hB t, preA X hA, preB X hB]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

end HLOZH3.Scale

namespace HLOZH3.Scale

-- number of `±1` paths of length `t` ending at `u`
def c : ℕ → ℤ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | t + 1, u => c t (u - 1) + c t (u + 1)

lemma c_neg : ∀ (t : ℕ) (u : ℤ), u < -(t : ℤ) → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_neg t (u - 1) (by push_cast at h; omega), c_neg t (u + 1) (by push_cast at h; omega)]

lemma c_odd : ∀ (t : ℕ) (u : ℤ), ((t : ℤ) + u) % 2 = 1 → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_odd t (u - 1) (by push_cast at h; omega), c_odd t (u + 1) (by push_cast at h; omega)]

lemma c_choose : ∀ (t i : ℕ), c t (2 * (i : ℤ) - t) = t.choose i
  | 0, i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [c]
    · simp [c, Nat.choose_eq_zero_of_lt h]; omega
  | t + 1, 0 => by
    simp only [c, Nat.choose_zero_right]
    rw [c_neg t _ (by push_cast; omega)]
    have := c_choose t 0
    simp only [Nat.choose_zero_right] at this
    rw [show (2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - (t : ℤ) by
      push_cast; ring, this]
  | t + 1, i + 1 => by
    simp only [c, Nat.choose_succ_succ]
    have h1 := c_choose t i
    have h2 := c_choose t (i + 1)
    rw [show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) = 2 * (i : ℤ) - t by push_cast; ring,
      show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((i + 1 : ℕ) : ℤ) - t by
        push_cast; ring, h1, h2]

lemma c_even (j : ℕ) : c (2 * j) 0 = j.centralBinom := by
  have := c_choose (2 * j) j
  rw [show (2 * (j : ℤ) - ((2 * j : ℕ) : ℤ)) = 0 by push_cast; ring] at this
  rw [this, Nat.centralBinom_eq_two_mul_choose]

-- the 2D count factorizes after the 45 degree rotation
lemma c_step (t : ℕ) (a b : ℤ) :
    c (t + 1) (a + b) * c (t + 1) (a - b) =
      c t ((a - 1) + b) * c t ((a - 1) - b) + c t ((a + 1) + b) * c t ((a + 1) - b) +
      c t (a + (b - 1)) * c t (a - (b - 1)) + c t (a + (b + 1)) * c t (a - (b + 1)) := by
  simp only [c]
  rw [show a - 1 + b = a + b - 1 by ring, show a - 1 - b = a - b - 1 by ring,
    show a + 1 + b = a + b + 1 by ring, show a + 1 - b = a - b + 1 by ring,
    show a + (b - 1) = a + b - 1 by ring, show a - (b - 1) = a - b + 1 by ring,
    show a + (b + 1) = a + b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
  ring

end HLOZH3.Scale

namespace HLOZH3.Scale

def stepsF : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma steps_eq : steps = (stepsF : Set (ℤ × ℤ)) := by
  simp [steps, stepsF]

lemma prob_step {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) (S : Set (ℤ × ℤ)) :
    ℙ (X k ⁻¹' S) = (4 : ℝ≥0∞)⁻¹ * Measure.count (steps ∩ S) := by
  have hu : Measure.map (X k) ℙ = ProbabilityTheory.cond Measure.count steps := hX.isUniform k
  rw [← Measure.map_apply (hX.measurable k) (Set.to_countable S).measurableSet, hu,
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, steps_eq,
    Measure.count_apply_finset]
  rfl

lemma prob_step_eq {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) {e : ℤ × ℤ} (he : e ∈ steps) :
    ℙ (X k ⁻¹' {e}) = (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_step hX, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr he),
    Measure.count_singleton, mul_one]

lemma prob_step_bad {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) : ℙ (X k ⁻¹' stepsᶜ) = 0 := by
  rw [prob_step hX, Set.inter_compl_self, measure_empty, mul_zero]

lemma det_pos (t : ℕ) (z : ℤ × ℤ) : Det t {y | pos y t = z} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← pos_congr h le_rfl, hy]

lemma det_zero (e : ℤ × ℤ) : Det 1 {y | y 0 = e} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← h 0 one_pos, hy]

lemma prob_pos_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (x e : ℤ × ℤ)
    (he : e ∈ steps) :
    ℙ {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}} =
      ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_block hX (det_pos t (x - e)) (det_zero e)]
  congr 1
  exact prob_step_eq hX 0 he

lemma pos_succ (y : ℕ → ℤ × ℤ) (t : ℕ) : pos y (t + 1) = pos y t + y t :=
  Finset.sum_range_succ _ _

-- the return probability bound, in counting form
lemma prob_pos_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t ≤
      ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞)
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      simp only [c, add_zero, sub_self, if_true, mul_one, Nat.cast_one]
      exact prob_le_one
    · have : {ω | pos (path X ω) 0 = (a, b)} = ∅ := by
        ext ω
        simp only [pos, Finset.range_zero, Finset.sum_empty, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h' ↦ h h'.symm
      rw [this, measure_empty]
      simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hsub : {ω | pos (path X ω) (t + 1) = x} ⊆
        (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ∪ X t ⁻¹' stepsᶜ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ] at hω
      by_cases hs : X t ω ∈ steps
      · have hx : pos (path X ω) t = x - X t ω := by rw [← hω]; simp [path]
        have hE : ω ∈ E (X t ω) := ⟨hx, rfl⟩
        simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with h | h | h | h <;> rw [h] at hE <;> simp [hE]
      · exact Or.inr hs
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) ≤
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      apply le_of_eq
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hm : ℙ {ω | pos (path X ω) (t + 1) = x} ≤
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [prob_step_bad hX t, add_zero]
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      exact measure_union_le _ _
    calc ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1)
        ≤ (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) :=
          by gcongr
      _ = ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by ring
      _ ≤ ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
        gcongr
        · refine (hE _ h1).trans ?_
          have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h2).trans ?_
          have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h3).trans ?_
          have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h4).trans ?_
          have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
      _ = ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞) := by
        rw [c_step]; push_cast; ring

end HLOZH3.Scale

namespace HLOZH3.Scale

lemma cb_sq_le (j : ℕ) (hj : 1 ≤ j) :
    ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j ≤ 1 / (Real.pi * j) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.le_W j
  have h1 : Real.pi * j / (2 * j + 1) ≤ (2 * (j : ℝ) + 1) / (2 * j + 2) * (Real.pi / 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (j : ℝ) + 1) * Real.pi * (2 * j + 1) =
        Real.pi * j * ((2 * j + 2) * 2) + Real.pi := by ring
    rw [this]
    linarith [Real.pi_pos]
  have h2 : Real.pi * j ≤ Real.Wallis.W j * (2 * j + 1) := by
    have := h1.trans hle
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc (j.centralBinom : ℝ) ^ 2 * (Real.pi * j)
      ≤ (j.centralBinom : ℝ) ^ 2 * (Real.Wallis.W j * (2 * j + 1)) := by gcongr
    _ = Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by ring

-- return probability, as a real number
noncomputable def u {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | pos (path X ω) t = 0}).toReal

lemma u_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : 0 ≤ u X t :=
  ENNReal.toReal_nonneg

end HLOZH3.Scale
namespace HLOZH3.Scale

def NoRet (m : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∀ s, 1 ≤ s → s ≤ m → pos y s ≠ 0}

def FR (t : ℕ) : Set (ℕ → ℤ × ℤ) := {y | pos y t = 0 ∧ ∀ s, 1 ≤ s → s < t → pos y s ≠ 0}

def Vis (n k : ℕ) : Set (ℕ → ℤ × ℤ) := {y | k ≤ visits y n}

lemma det_noRet (m : ℕ) : Det m (NoRet m) := fun y y' h hy s h1 h2 ↦ by
  rw [← pos_congr h h2]; exact hy s h1 h2

lemma det_FR (t : ℕ) : Det t (FR t) := fun y y' h hy ↦
  ⟨by rw [← pos_congr h le_rfl]; exact hy.1,
   fun s h1 h2 ↦ by rw [← pos_congr h h2.le]; exact hy.2 s h1 h2⟩

lemma det_vis (n k : ℕ) : Det n (Vis n k) := fun y y' h hy ↦ by
  simp only [Vis, Set.mem_ofPred_eq] at hy ⊢
  rw [← visits_congr h]; exact hy

lemma pos_zero (y : ℕ → ℤ × ℤ) : pos y 0 = 0 := by simp [pos]

lemma pos_sh (y : ℕ → ℤ × ℤ) {t : ℕ} (ht : pos y t = 0) (s : ℕ) :
    pos (sh t y) s = pos y (t + s) := by
  rw [pos_shift, ht, zero_add]

lemma sum_pairs (u : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ Finset.range (2 * M + 1), u t =
      u 0 + ∑ j ∈ Finset.range M, (u (2 * j + 1) + u (2 * j + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring_nf

noncomputable def q {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (m : ℕ) : ℝ :=
  (ℙ {ω | path X ω ∈ NoRet m}).toReal

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma q_nonneg (m : ℕ) : 0 ≤ q X m := ENNReal.toReal_nonneg

lemma q_le_one (m : ℕ) : q X m ≤ 1 := by
  unfold q
  calc (ℙ {ω | path X ω ∈ NoRet m}).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) prob_le_one
    _ = 1 := by simp

lemma q_anti : Antitone (q X) := by
  intro a b hab
  unfold q
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω s h1 h2 ↦ ?_)
  exact hω s h1 (h2.trans hab)


end HLOZH3.Scale

namespace HLOZH3.Scale.Blocks
open HLOZH3.Scale

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma meas_block (hX : IsSimpleRandomWalkSteps X) {t s : ℕ} {A B : Set (ℕ → ℤ × ℤ)}
    (hA : Det t A) (hB : Det s B) :
    MeasurableSet {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} := by
  have h1 : MeasurableSet {ω | path X ω ∈ A} := by rw [path_eq]; exact det_meas hX hA 0
  exact h1.inter (det_meas hX hB t)

-- the return probability lower bound, in counting form
lemma prob_pos_ge (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞) ≤
      ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      have : {ω | pos (path X ω) 0 = ((0 : ℤ), (0 : ℤ))} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pos_zero]; rfl
      rw [this, measure_univ]
      simp [c]
    · have hc : c 0 (a + b) * c 0 (a - b) = 0 := by
        simp only [c]
        by_cases ha : a + b = 0
        · have : a - b ≠ 0 := by
            intro hb; apply h; ext <;> simp <;> omega
          simp [this]
        · simp [ha]
      rw [hc]; simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hEm : ∀ e, MeasurableSet (E e) := fun e ↦ meas_block hX (det_pos t _) (det_zero e)
    have hsub : (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ⊆
        {ω | pos (path X ω) (t + 1) = x} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ]
      have key : ∀ e, ω ∈ E e → pos (path X ω) t + path X ω t = x := by
        rintro e ⟨h1, h2⟩
        simp only [Set.mem_ofPred_eq] at h1 h2
        have : path X ω t = e := h2
        rw [h1, this]; abel
      rcases hω with ((h | h) | h) | h <;> exact key _ h
    have hd : ∀ e e', e ≠ e' → Disjoint (E e) (E e') := by
      intro e e' hne
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact hne ((show path X ω t = e from h1).symm.trans h2)
    have hsum : ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) ≤
        ℙ {ω | pos (path X ω) (t + 1) = x} := by
      refine le_trans (le_of_eq ?_) (measure_mono hsub)
      rw [measure_union _ (hEm _), measure_union _ (hEm _), measure_union _ (hEm _)]
      · exact hd _ _ (by decide)
      · exact Disjoint.union_left (hd _ _ (by decide)) (hd _ _ (by decide))
      · exact Disjoint.union_left (Disjoint.union_left (hd _ _ (by decide))
          (hd _ _ (by decide))) (hd _ _ (by decide))
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) =
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    calc ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞)
        = ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
          rw [c_step]; push_cast; ring
      _ ≤ ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by
        rw [hE _ h1, hE _ h2, hE _ h3, hE _ h4]
        gcongr
        · have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
      _ = (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) := by ring
      _ ≤ ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1) := by gcongr

end HLOZH3.Scale.Blocks

namespace HLOZH3.Scale.Blocks
open HLOZH3.Scale Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma cb_sq_ge (j : ℕ) : 1 / (π * ((j : ℝ) + 1)) ≤ ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.W_le j
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1))
      ≤ π / 2 * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by gcongr
    _ ≤ (j.centralBinom : ℝ) ^ 2 * (π * ((j : ℝ) + 1)) := by nlinarith

lemma u_even_ge (hX : IsSimpleRandomWalkSteps X) (j : ℕ) :
    1 / (π * ((j : ℝ) + 1)) ≤ u X (2 * j) := by
  have h := prob_pos_ge hX (2 * j) 0 0
  simp only [add_zero, sub_zero] at h
  change _ ≤ ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j) at h
  have h' : ((c (2 * j) 0 * c (2 * j) 0 : ℕ) : ℝ≥0∞).toReal ≤
      (ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4, c_even, pow_mul] at h'
  norm_num at h'
  refine (cb_sq_ge j).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold u
  nlinarith

lemma green_ge (hX : IsSimpleRandomWalkSteps X) (M : ℕ) :
    Real.log (M + 1) / π ≤ ∑ t ∈ Finset.range (2 * M + 1), u X t := by
  have hpi := Real.pi_pos
  rw [sum_pairs]
  have h0 : 1 ≤ u X 0 := by
    have hu : u X 0 = 1 := by
      unfold u
      have : {ω | pos (path X ω) 0 = 0} = Set.univ := by
        ext ω; simp [pos_zero]
      rw [this, measure_univ]; simp
    rw [hu]
  have hs : ∑ j ∈ Finset.range M, 1 / (π * (((j + 1 : ℕ) : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range M, (u X (2 * j + 1) + u X (2 * j + 2)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have := u_even_ge hX (j + 1)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring] at this
    linarith [u_nonneg X (2 * j + 1)]
  have hH : ∑ j ∈ Finset.range M, 1 / (π * (((j + 1 : ℕ) : ℝ) + 1)) =
      ((harmonic (M + 1) : ℝ) - 1) / π := by
    rw [harmonic, Finset.sum_range_succ', Rat.cast_add, Rat.cast_sum]
    simp only [Nat.cast_add, Nat.cast_one, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, zero_add, inv_one, add_sub_cancel_right]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]
  have hlog := log_add_one_le_harmonic (M + 1)
  have hcast : Real.log ((M : ℝ) + 1) ≤ Real.log (((M + 1 + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have e : Real.log (M + 1) / π ≤ 1 + ((harmonic (M + 1) : ℝ) - 1) / π := by
    have h1 : Real.log (M + 1) / π ≤ (harmonic (M + 1) : ℝ) / π := by
      gcongr; exact hcast.trans hlog
    have h2 : (harmonic (M + 1) : ℝ) / π = ((harmonic (M + 1) : ℝ) - 1) / π + 1 / π := by ring
    have h3 : 1 / π ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    linarith
  linarith

lemma lastexit_le (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1),
      ℙ {ω | pos (path X ω) t = 0} * ℙ {ω | path X ω ∈ NoRet (n - t)} ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) fun t ↦
      {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq] at h1 h3
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    rcases lt_or_gt_of_ne hab with h | h
    · apply h2 (b - a) (by omega) (by omega)
      rw [pos_sh _ h1, show a + (b - a) = b by omega]; exact h3
    · apply h4 (a - b) (by omega) (by omega)
      rw [pos_sh _ h3, show b + (a - b) = a by omega]; exact h1
  calc ∑ t ∈ Finset.range (n + 1),
        ℙ {ω | pos (path X ω) t = 0} * ℙ {ω | path X ω ∈ NoRet (n - t)}
      = ∑ t ∈ Finset.range (n + 1),
          ℙ {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)} :=
        Finset.sum_congr rfl fun t _ ↦ (prob_block hX (det_pos t 0) (det_noRet (n - t))).symm
    _ = ℙ (⋃ t ∈ Finset.range (n + 1),
          {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)}) :=
        (measure_biUnion_finset hdisj fun t _ ↦ meas_block hX (det_pos t 0)
          (det_noRet (n - t))).symm
    _ ≤ 1 := prob_le_one

lemma q_green (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    q X n * ∑ t ∈ Finset.range (n + 1), u X t ≤ 1 := by
  have h := lastexit_le hX n
  have hne : ∀ t ∈ Finset.range (n + 1), ℙ {ω | pos (path X ω) t = 0} *
      ℙ {ω | path X ω ∈ NoRet (n - t)} ≠ ⊤ := fun t _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_sum hne] at h'
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul] at h'
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun t ht ↦ ?_) h'
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (q_anti (Nat.sub_le n t)) (u_nonneg X t)

-- the upper bound on the escape probability at even times
lemma q_le (hX : IsSimpleRandomWalkSteps X) (M : ℕ) :
    q X (2 * M) * Real.log (M + 1) ≤ π := by
  have hpi := Real.pi_pos
  have h1 := q_green hX (2 * M)
  have h2 := green_ge hX M
  have h3 : q X (2 * M) * (Real.log (M + 1) / π) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h2 (q_nonneg _)) h1
  have e : q X (2 * M) * Real.log (M + 1) = q X (2 * M) * (Real.log (M + 1) / π) * π := by
    rw [mul_assoc, div_mul_cancel₀ _ hpi.ne']
  rw [e]
  nlinarith

end HLOZH3.Scale.Blocks

namespace HLOZH3.Scale.Blocks
open HLOZH3.Scale Real

lemma visits_sh_le (y : ℕ → ℤ × ℤ) {t n N : ℕ} (ht : 1 ≤ t) (hp : pos y t = 0)
    (hN : t + n ≤ N) : visits (sh t y) n + 1 ≤ visits y N := by
  unfold visits
  set V := (Finset.range (N + 1)).filter fun a ↦ pos y a = 0
  have h0 : 0 ∈ V := Finset.mem_filter.mpr ⟨by simp, pos_zero y⟩
  have hc := Finset.card_erase_of_mem h0
  have hle : ((Finset.range (n + 1)).filter fun a ↦ pos (sh t y) a = 0).card ≤ (V.erase 0).card := by
    refine Finset.card_le_card_of_injOn (fun a ↦ t + a) ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have han := Finset.mem_range.mp ha'.1
      refine Finset.mem_erase.mpr ⟨show t + a ≠ 0 by omega, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (show t + a < N + 1 by omega), ?_⟩⟩
      show pos y (t + a) = 0
      rw [← pos_sh y hp]; exact ha'.2
    · intro a _ b _ hab
      have : t + a = t + b := hab
      omega
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

lemma det_compl {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) : Det m Aᶜ :=
  fun y y' h hy hy' ↦ hy (hA y' y (fun i hi ↦ (h i hi).symm) hy')

lemma sh_sh (a b : ℕ) (y : ℕ → ℤ × ℤ) : sh a (sh b y) = sh (b + a) y :=
  funext fun i ↦ by simp [sh, add_assoc]

-- no block of length `M` among the first `N` blocks has `v` visits to its start
def Bad (M v N : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∀ i < N, sh (i * M) y ∉ Vis M v}

lemma det_bad (M v N : ℕ) : Det (N * M) (Bad M v N) := by
  intro y y' h hy i hi hv
  apply hy i hi
  refine det_vis M v _ _ (fun j hj ↦ ?_) hv
  simp only [sh]
  have : i * M + j < N * M := by
    have : (i + 1) * M ≤ N * M := Nat.mul_le_mul_right M hi
    nlinarith
  exact (h _ this).symm

lemma bad_succ (M v N : ℕ) :
    Bad M v (N + 1) = {y | y ∈ (Vis M v)ᶜ ∧ sh M y ∈ Bad M v N} := by
  ext y
  simp only [Bad, Set.mem_ofPred_eq, Set.mem_compl_iff]
  constructor
  · intro h
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have := h 0 (by omega)
      rwa [Nat.zero_mul, sh_zero] at this
    rw [sh_sh, show M + i * M = (i + 1) * M by ring]
    exact h (i + 1) (by omega)
  · rintro ⟨h0, h⟩ i hi
    rcases i with _ | i
    · rw [Nat.zero_mul, sh_zero]; exact h0
    · have := h i (by omega)
      rwa [sh_sh, show M + i * M = (i + 1) * M by ring] at this

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma prob_bad (hX : IsSimpleRandomWalkSteps X) (M v : ℕ) :
    ∀ N, ℙ {ω | path X ω ∈ Bad M v N} = ℙ {ω | path X ω ∈ (Vis M v)ᶜ} ^ N
  | 0 => by
    have : {ω | path X ω ∈ Bad M v 0} = Set.univ := by
      ext ω; simp [Bad]
    rw [this, measure_univ, pow_zero]
  | N + 1 => by
    rw [bad_succ, pow_succ', ← prob_bad hX M v N]
    exact prob_block hX (det_compl (det_vis M v)) (det_bad M v N)

omit [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma bad_of_max (n M v N : ℕ) (hNM : N * M ≤ n) :
    {ω | maxLocalTime X n ω < v} ⊆ {ω | path X ω ∈ Bad M v N} := by
  intro ω hω i hi hv
  simp only [Set.mem_ofPred_eq] at hω
  simp only [Vis, Set.mem_ofPred_eq] at hv
  have hiM : i * M + M ≤ n := by
    have : (i + 1) * M ≤ N * M := Nat.mul_le_mul_right M hi
    nlinarith
  have h1 : visits (sh (i * M) (path X ω)) M ≤ localTime X n ω (position X (i * M) ω) := by
    unfold visits localTime
    refine Finset.card_le_card_of_injOn (fun a ↦ i * M + a) ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have han := Finset.mem_range.mp ha'.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show i * M + a < n + 1 by omega), ?_⟩
      show pos (path X ω) (i * M + a) = pos (path X ω) (i * M)
      have e := pos_shift (path X ω) (i * M) a
      rw [ha'.2, add_zero] at e
      exact e
    · intro a _ b _ hab
      have : i * M + a = i * M + b := hab
      omega
  have h2 : localTime X n ω (position X (i * M) ω) ≤ maxLocalTime X n ω :=
    Finset.le_sup (f := fun k ↦ localTime X n ω (position X k ω))
      (Finset.mem_range.mpr (by omega))
  omega

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma compl_noRet (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ℙ {ω | path X ω ∈ NoRet n}ᶜ = ∑ t ∈ Finset.Icc 1 n, ℙ {ω | path X ω ∈ FR t} := by
  have hU : {ω | path X ω ∈ NoRet n}ᶜ = ⋃ t ∈ Finset.Icc 1 n, {ω | path X ω ∈ FR t} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, NoRet, Set.mem_iUnion, FR,
      Finset.mem_Icc, exists_prop, not_forall, not_not]
    constructor
    · rintro ⟨s, h1, h2, hs⟩
      classical
      let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ s ≤ n ∧ pos (path X ω) s = 0
      have hex : ∃ s, P s := ⟨s, h1, h2, hs⟩
      refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩,
        (Nat.find_spec hex).2.2, fun r hr1 hr2 hr ↦ ?_⟩
      exact Nat.find_min hex hr2 ⟨hr1, by have := (Nat.find_spec hex).2.1; omega, hr⟩
    · rintro ⟨t, ⟨h1, h2⟩, ht, -⟩
      exact ⟨t, h1, h2, ht⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n)) fun t ↦ {ω | path X ω ∈ FR t} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq, FR] at h1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact h2.2 a (Finset.mem_Icc.mp ha).1 h h1.1
    · exact h1.2 b (Finset.mem_Icc.mp hb).1 h h2.1
  rw [hU, measure_biUnion_finset hdisj fun t _ ↦ by rw [path_eq]; exact det_meas hX (det_FR t) 0]

lemma renewal_lower (hX : IsSimpleRandomWalkSteps X) (s : ℕ) :
    ∀ k, ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ k ≤ ℙ {ω | path X ω ∈ Vis (k * s) (k + 1)}
  | 0 => by
    have : {ω | path X ω ∈ Vis (0 * s) (0 + 1)} = Set.univ := by
      ext ω
      simp only [Vis, Set.mem_ofPred_eq, Set.mem_univ, iff_true, visits]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by simp, pos_zero _⟩⟩
    rw [this, measure_univ, pow_zero]
  | k + 1 => by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 s)) fun t ↦
        {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)} := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h1, -⟩ ⟨h2, -⟩
      simp only [FR, Set.mem_ofPred_eq] at h1 h2
      rcases lt_or_gt_of_ne hab with h | h
      · exact h2.2 a (Finset.mem_Icc.mp ha).1 h h1.1
      · exact h1.2 b (Finset.mem_Icc.mp hb).1 h h2.1
    calc ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ (k + 1)
        = ℙ {ω | path X ω ∈ NoRet s}ᶜ * ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ k := pow_succ' _ _
      _ ≤ ℙ {ω | path X ω ∈ NoRet s}ᶜ * ℙ {ω | path X ω ∈ Vis (k * s) (k + 1)} := by
          gcongr; exact renewal_lower hX s k
      _ = ∑ t ∈ Finset.Icc 1 s,
            ℙ {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)} := by
          rw [compl_noRet hX, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦
            (prob_block hX (det_FR t) (det_vis (k * s) (k + 1))).symm
      _ = ℙ (⋃ t ∈ Finset.Icc 1 s,
            {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)}) :=
          (measure_biUnion_finset hdisj fun t _ ↦
            meas_block hX (det_FR t) (det_vis _ _)).symm
      _ ≤ ℙ {ω | path X ω ∈ Vis ((k + 1) * s) (k + 1 + 1)} := by
          refine measure_mono fun ω hω ↦ ?_
          obtain ⟨t, ht, h1, h2⟩ := Set.mem_iUnion₂.mp hω
          have ht' := Finset.mem_Icc.mp ht
          simp only [Vis, Set.mem_ofPred_eq] at h2 ⊢
          have := visits_sh_le (path X ω) ht'.1 h1.1
            (show t + k * s ≤ (k + 1) * s by nlinarith)
          omega

-- the master estimate: independent blocks of `k` excursions of length `s`
lemma master (hX : IsSimpleRandomWalkSteps X) (n s k N : ℕ) (h : N * (k * s) ≤ n) :
    ℙ {ω | maxLocalTime X n ω < k + 1} ≤
      ENNReal.ofReal ((1 - (1 - q X s) ^ k) ^ N) := by
  refine (measure_mono (bad_of_max n (k * s) (k + 1) N h)).trans ?_
  rw [prob_bad hX]
  have hmV : MeasurableSet {ω | path X ω ∈ Vis (k * s) (k + 1)} := by
    rw [path_eq]; exact det_meas hX (det_vis _ _) 0
  have hmN : MeasurableSet {ω | path X ω ∈ NoRet s} := by
    rw [path_eq]; exact det_meas hX (det_noRet s) 0
  have e1 : ℙ {ω | path X ω ∈ (Vis (k * s) (k + 1))ᶜ} =
      1 - ℙ {ω | path X ω ∈ Vis (k * s) (k + 1)} := prob_compl_eq_one_sub hmV
  have e2 : ℙ {ω | path X ω ∈ NoRet s}ᶜ = ENNReal.ofReal (1 - q X s) := by
    rw [prob_compl_eq_one_sub hmN]
    unfold q
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hq1 := q_le_one (X := X) s
  have hq0 := q_nonneg (X := X) s
  have hr : (1 - q X s) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [e1, ENNReal.ofReal_pow (by linarith [pow_nonneg (show 0 ≤ 1 - q X s by linarith) k]),
    ENNReal.ofReal_sub _ (pow_nonneg (by linarith) k), ENNReal.ofReal_one]
  gcongr
  rw [ENNReal.ofReal_pow (by linarith), ← e2]
  exact renewal_lower hX s k

end HLOZH3.Scale.Blocks
namespace HLOZH3.Scale.Blocks
open Real

lemma one_sub_ge_exp {x : ℝ} (h1 : x < 1) : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hp : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (x / (1 - x))
  have e : x / (1 - x) + 1 = 1 / (1 - x) := by
    rw [div_add_one hp.ne', show x + (1 - x) = 1 by ring]
  rw [e] at h
  rw [Real.exp_neg]
  calc (Real.exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ := by
        gcongr
    _ = 1 - x := by rw [one_div, inv_inv]


end HLOZH3.Scale.Blocks

namespace HLOZH3.Scale

abbrev Site := ℤ × ℤ
abbrev Path := ℕ → Site

noncomputable def stepLaw : Measure Site := ProbabilityTheory.cond Measure.count steps

lemma step_count : (Measure.count : Measure Site) steps = 4 := by
  rw [steps_eq, Measure.count_apply_finset]
  rfl

instance : IsProbabilityMeasure stepLaw :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [step_count]; norm_num)
    (by rw [step_count]; exact ENNReal.ofNat_ne_top)

noncomputable def law : Measure Path := Measure.infinitePi (fun _ : ℕ => stepLaw)

instance : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => stepLaw)))

noncomputable local instance : MeasureSpace Path := ⟨law⟩

local instance : IsProbabilityMeasure (ℙ : Measure Path) := inferInstanceAs (IsProbabilityMeasure law)

abbrev coord (i : ℕ) (w : Path) := w i

lemma walk : IsSimpleRandomWalkSteps coord := by
  refine ⟨fun i => measurable_pi_apply i, ?_, ?_⟩
  · apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)).mpr
    change law.map id = Measure.infinitePi (fun i : ℕ => law.map (coord i))
    rw [Measure.map_id]
    exact congrArg Measure.infinitePi (funext fun i => (Measure.infinitePi_map_eval (fun _ : ℕ => stepLaw) i).symm)
  · intro i
    exact Measure.infinitePi_map_eval (fun _ : ℕ => stepLaw) i

lemma prob_block_law {t s : ℕ} {A B : Set Path} (hA : Det t A) (hB : Det s B) :
    law {w | w ∈ A ∧ sh t w ∈ B} = law A * law B :=
  prob_block walk hA hB

lemma measurable_det {t : ℕ} {A : Set Path} (hA : Det t A) : MeasurableSet A := by
  let cut (w : Path) (i : Fin t) := w i
  have he : A = cut ⁻¹' {x | ext t x ∈ A} := by
    ext w
    exact ⟨hA _ _ (fun i hi => by simp [ext, cut, hi]),
      hA _ _ (fun i hi => by simp [ext, cut, hi])⟩
  rw [he]
  exact (measurable_pi_lambda _ fun i => measurable_pi_apply i.val) MeasurableSet.of_discrete

lemma det_localTime {w v : Path} {k n : ℕ} (h : ∀ i < n, w i = v i) (hk : k ≤ n)
    (x : Site) : localTime coord k w x = localTime coord k v x := by
  unfold localTime
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [show position coord j w = position coord j v from
    pos_congr h ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk)]

lemma det_peak {w v : Path} {k n : ℕ} (h : ∀ i < n, w i = v i) (hk : k ≤ n) :
    maxLocalTime coord k w = maxLocalTime coord k v := by
  apply Finset.sup_congr rfl
  intro j hj
  rw [show position coord j w = position coord j v from
    pos_congr h ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk), det_localTime h hk]

lemma cast_log_pow_two (j : ℕ) : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

-- A block of `2^(36*j)` steps reaches height `j²` with probability at least one half.
lemma peak_half (j : ℕ) (hj : 1 ≤ j) :
    (1 / 2 : ℝ≥0∞) ≤ law {w | j ^ 2 ≤ maxLocalTime coord (2 ^ (36 * j)) w} := by
  let s : ℕ := 2 * 2 ^ (32 * j)
  let k := j ^ 2
  let N := 2 ^ j
  let L : ℕ := 2 ^ (36 * j)
  have hs : N * (k * s) ≤ L := by
    have hk : k ≤ 2 ^ (2 * j) := by
      rw [pow_mul, pow_right_comm]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := j)).le _
    calc N * (k * s) ≤ 2 ^ j * (2 ^ (2 * j) * (2 * 2 ^ (32 * j))) := by
          dsimp [N, s]
          gcongr
      _ = 2 ^ (35 * j + 1) := by
          rw [← pow_succ' 2 (32 * j), ← pow_add, ← pow_add]
          congr 1
          omega
      _ ≤ L := Nat.pow_le_pow_right (by decide) (by omega)
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hq := Blocks.q_le walk (2 ^ (32 * j))
  change q coord s * Real.log (((2 ^ (32 * j) : ℕ) : ℝ) + 1) ≤ Real.pi at hq
  have hlog : 16 * (j : ℝ) ≤ Real.log (((2 ^ (32 * j) : ℕ) : ℝ) + 1) := by
    refine le_trans ?_ (Real.log_le_log (x := ((2 ^ (32 * j) : ℕ) : ℝ))
      (by positivity) (by linarith))
    rw [cast_log_pow_two]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  have hq0 : 0 ≤ q coord s := q_nonneg _
  have hqj : q coord s * (4 * j) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlog hq0
    linarith [Real.pi_lt_four]
  have hq4 : q coord s ≤ 1 / 4 := by nlinarith
  have hbase : 0 ≤ 1 - q coord s := by linarith
  have hkey : q coord s / (1 - q coord s) * (k : ℝ) ≤ (j : ℝ) / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_right hqj (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    dsimp [k]
    push_cast
    nlinarith
  have hsmall : (N : ℝ)⁻¹ ≤ (1 - q coord s) ^ k := by
    calc (N : ℝ)⁻¹ = Real.exp (-(j * Real.log 2)) := by
          dsimp [N]
          rw [Real.exp_neg, ← cast_log_pow_two, Real.exp_log (by positivity)]
      _ ≤ Real.exp (-(q coord s / (1 - q coord s)) * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          nlinarith [Real.log_two_gt_d9]
      _ = (Real.exp (-(q coord s / (1 - q coord s)))) ^ k := by rw [mul_comm, Real.exp_nat_mul]
      _ ≤ (1 - q coord s) ^ k := by
          gcongr
          exact Blocks.one_sub_ge_exp (by linarith)
  have hpow : (1 - (1 - q coord s) ^ k) ^ N ≤ 1 / 2 := by
    let p : ℝ := (1 - q coord s) ^ k
    have hp : 0 ≤ p := pow_nonneg hbase _
    have hp1 : p ≤ 1 := pow_le_one₀ hbase (by linarith)
    have hN : (0 : ℝ) < N := by dsimp [N]; positivity
    have hNp : 1 ≤ p * N := (inv_le_iff_one_le_mul₀ hN).mp hsmall
    calc (1 - p) ^ N ≤ (Real.exp (-p)) ^ N := by
          gcongr
          linarith [Real.add_one_le_exp (-p)]
      _ = Real.exp (-(p * N)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
  have hb : law {w | maxLocalTime coord L w < k + 1} ≤ (1 / 2 : ℝ≥0∞) := by
    refine (Blocks.master walk L s k N hs).trans ((ENNReal.ofReal_le_ofReal hpow).trans_eq ?_)
    norm_num [ENNReal.ofReal_div_of_pos]
  let B : Set Path := {w | j ^ 2 ≤ maxLocalTime coord L w}
  have hB : MeasurableSet B := measurable_det (fun w v h hw => by
    change j ^ 2 ≤ maxLocalTime coord L v
    rwa [← det_peak h le_rfl])
  have hbc : law Bᶜ ≤ 1 / 2 := hb.trans' (measure_mono fun w hw => by
    change ¬ j ^ 2 ≤ maxLocalTime coord L w at hw
    change maxLocalTime coord L w < k + 1
    omega)
  change _ ≤ law B
  rw [← compl_compl B, prob_compl_eq_one_sub hB.compl]
  exact (by norm_num : (1 / 2 : ℝ≥0∞) = 1 - 1 / 2).le.trans (tsub_le_tsub_left hbc 1)

/- ### Heat kernel and reflection of the increment law -/

noncomputable def pr (A : Set Path) : ℝ := (law A).toReal

lemma pr_le_one (A : Set Path) : pr A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := law) (s := A)))

lemma pr_mono {A B : Set Path} (h : A ⊆ B) : pr A ≤ pr B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

lemma pr_block {t s : ℕ} {A B : Set Path} (hA : Det t A) (hB : Det s B) :
    pr {w | w ∈ A ∧ sh t w ∈ B} = pr A * pr B := by
  simp [pr, prob_block_law hA hB, ENNReal.toReal_mul]

lemma pr_union_finset {ι : Type*} (I : Finset ι) (A : ι → Set Path) :
    pr (⋃ i ∈ I, A i) ≤ ∑ i ∈ I, pr (A i) := by
  unfold pr
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top law (A i))]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top law (A i)))
    (measure_biUnion_finset_le I A)

lemma pr_union (A B : Set Path) : pr (A ∪ B) ≤ pr A + pr B := by
  rw [pr, pr, pr, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_union_le _ _)

lemma c_even_le (j : ℕ) (u : ℤ) : c (2 * j) u ≤ j.centralBinom := by
  by_cases hn : u < -((2 * j : ℕ) : ℤ)
  · simp [c_neg _ _ hn]
  by_cases h : u % 2 = 0
  · let i := ((u + (2 * j : ℕ)) / 2).toNat
    have hi : 2 * (i : ℤ) - (2 * j : ℕ) = u := by dsimp [i]; omega
    rw [← hi, c_choose]
    exact Nat.choose_le_centralBinom _ _
  · rw [c_odd _ _ (by omega)]
    exact Nat.zero_le _

lemma c_odd_le (j : ℕ) (v : ℤ) : c (2 * j + 1) v ≤ 2 * j.centralBinom := by
  rw [c]
  simpa only [two_mul] using Nat.add_le_add (c_even_le j (v - 1)) (c_even_le j (v + 1))

lemma heat_bound (t : ℕ) (x : Site) : pr {w | pos w t = x} ≤ 2 / ((t : ℝ) + 1) := by
  obtain ⟨a, b⟩ := x
  have h := prob_pos_le walk t a b
  have ht := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_mul,
    show (4 : ℝ≥0∞).toReal = 4 by norm_num] at ht
  change pr {w | pos w t = (a,b)} * (4 : ℝ) ^ t ≤ _ at ht
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · by_cases hj : j = 0
    · subst j; norm_num; linarith [pr_le_one {w | pos w 0 = (a,b)}]
    have hp : pr {w | pos w (2*j) = (a,b)} ≤ (j.centralBinom : ℝ)^2 / 16^j := by
      rw [le_div_iff₀ (by positivity)]; rw [pow_mul] at ht; norm_num at ht
      refine ht.trans ?_
      have h₁ : (c (2*j) (a+b) : ℝ) ≤ j.centralBinom := by exact_mod_cast c_even_le j (a+b)
      have h₂ : (c (2*j) (a-b) : ℝ) ≤ j.centralBinom := by exact_mod_cast c_even_le j (a-b)
      simpa [pow_two] using mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine hp.trans ((cb_sq_le j (by omega)).trans ?_)
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three])
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · by_cases hj : j = 0
    · subst j; norm_num; exact pr_le_one _
    have hp : pr {w | pos w (2*j+1) = (a,b)} ≤ (j.centralBinom : ℝ)^2 / 16^j := by
      rw [le_div_iff₀ (by positivity)]
      rw [pow_succ, pow_mul] at ht; norm_num at ht
      have h₁ : (c (2*j+1) (a+b) : ℝ) ≤ 2 * j.centralBinom := by exact_mod_cast c_odd_le j (a+b)
      have h₂ : (c (2*j+1) (a-b) : ℝ) ≤ 2 * j.centralBinom := by exact_mod_cast c_odd_le j (a-b)
      have hmul := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (show (0 : ℝ) ≤ 2 * j.centralBinom by positivity)
      nlinarith only [ht, hmul]
    refine hp.trans ((cb_sq_le j (by omega)).trans ?_)
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three])
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma neg_step (x : Site) : -x ∈ steps ↔ x ∈ steps := by
  have h (y : Site) : y ∈ steps → -y ∈ steps := by
    simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl) <;> norm_num
  exact ⟨fun hx => neg_neg x ▸ h (-x) hx, h x⟩

lemma map_neg_step : stepLaw.map (fun x : Site => -x) = stepLaw := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (Measurable.of_discrete (f := fun x : Site => -x)) (measurableSet_singleton x)]
  have he : (fun y : Site => -y) ⁻¹' ({x} : Set Site) = {-x} := by
    ext y; simp
  rw [he]
  unfold stepLaw
  simp only [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, step_count]
  by_cases hx : x ∈ steps
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx),
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ((neg_step x).mpr hx)),
      Measure.count_singleton, Measure.count_singleton]
  · have key (z : Site) (hz : z ∉ steps) : steps ∩ {z} = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact ⟨fun ⟨hy,he⟩ => hz (he ▸ hy), False.elim⟩
    rw [key x hx, key (-x) (fun h => hx ((neg_step x).mp h))]

lemma map_neg : law.map (fun w : Path => fun i => -w i) = law := by
  unfold law
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => stepLaw)
    (f := fun _ (x : Site) => -x) (fun _ => Measurable.of_discrete)]
  simp only [map_neg_step]

lemma pos_neg (w : Path) (t : ℕ) : pos (fun i => -w i) t = -pos w t := by
  simp [pos]

def avoid (z : Site) (t : ℕ) : Set Path :=
  {w | ∀ k, 1 ≤ k → k ≤ t → pos w k ≠ 0 ∧ pos w k ≠ z}

lemma det_avoid (z : Site) (t : ℕ) : Det t (avoid z t) := by
  intro w v h hw k hk hkt
  rw [← pos_congr h hkt]
  exact hw k hk hkt

lemma pr_avoid_neg (z : Site) (t : ℕ) : pr (avoid (-z) t) = pr (avoid z t) := by
  have he : (fun w : Path => fun i => -w i) ⁻¹' avoid z t = avoid (-z) t := by
    ext w
    simp [avoid, pos_neg, neg_eq_iff_eq_neg]
  unfold pr
  have hm : Measurable (fun w : Path => fun i => -w i) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).neg
  rw [← he, ← Measure.map_apply hm (measurable_det (det_avoid z t)), map_neg]

lemma pr_avoid_anti (z : Site) : Antitone (fun t => pr (avoid z t)) :=
  fun _ _ h => pr_mono fun _ hw k hk hkt => hw k hk (hkt.trans h)

/- ### Escape from one or two sites -/

-- Decompose according to the last visit to `0` or `z` before the time horizon.
lemma last_taboo (z : Site) (N : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (N + 1),
      (pr {w | pos w k = 0} + pr {w | pos w k = z}) * pr (avoid z (N - k)) := by
  let A (k : ℕ) : Set Path := {w | pos w k = 0 ∧ sh k w ∈ avoid z (N - k)}
  let B (k : ℕ) : Set Path := {w | pos w k = z ∧ sh k w ∈ avoid (-z) (N - k)}
  have hcover : (⋃ k ∈ Finset.range (N + 1), A k ∪ B k) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    classical
    let s := (Finset.range (N + 1)).filter (fun k => pos w k = 0 ∨ pos w k = z)
    have hs : s.Nonempty := ⟨0, by simp [s, pos_zero]⟩
    let k := s.max' hs
    have hk : k ∈ s := Finset.max'_mem s hs
    have hkm := Finset.mem_filter.mp hk
    have hlast (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ N - k) :
        pos w (k + j) ≠ 0 ∧ pos w (k + j) ≠ z := by
      have hkN := Finset.mem_range.mp hkm.1
      refine not_or.mp (fun h => ?_)
      have hmem : k + j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      have := Finset.le_max' s _ hmem
      omega
    refine Set.mem_iUnion₂.mpr ⟨k, hkm.1, ?_⟩
    rcases hkm.2 with h | h
    · refine Or.inl ⟨h, fun j hj hjn => ?_⟩
      simpa [pos_shift, h] using hlast j hj hjn
    · refine Or.inr ⟨h, fun j hj hjn => ?_⟩
      have hl := hlast j hj hjn
      rw [pos_shift, h] at hl
      refine ⟨fun hz => hl.2 (by simp [hz]), fun hz => hl.1 (by simp [hz])⟩
  have hau (k : ℕ) : pr (A k) = pr {w | pos w k = 0} * pr (avoid z (N - k)) :=
    pr_block (det_pos k 0) (det_avoid z (N - k))
  have hbu (k : ℕ) : pr (B k) = pr {w | pos w k = z} * pr (avoid z (N - k)) := by
    change pr {w | w ∈ {v | pos v k = z} ∧ sh k w ∈ avoid (-z) (N - k)} = _
    rw [pr_block (det_pos k z) (det_avoid (-z) (N - k)), pr_avoid_neg]
  calc 1 = pr (⋃ k ∈ Finset.range (N + 1), A k ∪ B k) := by rw [hcover, pr, measure_univ, ENNReal.toReal_one]
    _ ≤ ∑ k ∈ Finset.range (N + 1), pr (A k ∪ B k) := pr_union_finset _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      rw [add_mul, ← hau, ← hbu]
      exact pr_union _ _

lemma tab_heat (z : Site) (k : ℕ) :
    pr {w | pos w k = 0} + pr {w | pos w k = z} ≤ 4 / ((k : ℝ) + 1) := by
  linarith [heat_bound k 0, heat_bound k z, show (4 : ℝ) / (k + 1) =
    2 / (k + 1) + 2 / (k + 1) by ring]

lemma tab_green (z : Site) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (pr {w | pos w k = 0} + pr {w | pos w k = z})) ≤
      4 * (1 + Real.log ((N : ℝ) + 1)) := by
  calc _ ≤ ∑ k ∈ Finset.range (N + 1), 4 / ((k : ℝ) + 1) :=
      Finset.sum_le_sum fun k _ => tab_heat z k
    _ = 4 * (harmonic (N + 1) : ℝ) := by
      rw [harmonic, Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [div_eq_mul_inv]
    _ ≤ _ := by
      have h := harmonic_le_one_add_log (N + 1)
      push_cast at h
      linarith

lemma escape_prob (z : Site) (j : ℕ) (hj : 1 ≤ j) :
    1 / (2000 * (j : ℝ)) ≤ pr (avoid z (2 ^ (160 * j))) := by
  let t : ℕ := 2 ^ (160 * j)
  let N := 16 * t
  let g (k : ℕ) := pr {w | pos w k = 0} + pr {w | pos w k = z}
  let R := pr (avoid z t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsplit : N + 1 = (15 * t + 1) + t := by dsimp [N]; omega
  have hlast := last_taboo z N
  change 1 ≤ ∑ k ∈ Finset.range (N + 1), g k * pr (avoid z (N - k)) at hlast
  rw [hsplit, Finset.sum_range_add] at hlast
  have hearly : (∑ k ∈ Finset.range (15 * t + 1), g k * pr (avoid z (N - k))) ≤
      R * (∑ k ∈ Finset.range (N + 1), g k) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => by
        exact mul_nonneg hR (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    rw [mul_comm R]
    refine mul_le_mul_of_nonneg_left (pr_avoid_anti z ?_)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have := Finset.mem_range.mp hk
    dsimp [N]; omega
  have hlate : (∑ k ∈ Finset.range t, g (15 * t + 1 + k) *
      pr (avoid z (N - (15 * t + 1 + k)))) ≤ 1 / 2 := by
    calc _ ≤ ∑ _k ∈ Finset.range t, 4 / (15 * (t : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc _ ≤ g _ * 1 := mul_le_mul_of_nonneg_left (pr_le_one _)
                (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            _ ≤ _ := by
                rw [mul_one]
                refine (tab_heat z _).trans ?_
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                push_cast
                linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ ≤ 1 / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have htr : (0 : ℝ) < t := by exact_mod_cast ht
          field_simp
          linarith
  have hlog : Real.log ((N : ℝ) + 1) ≤ 165 * (j : ℝ) := by
    have hx : (N : ℝ) + 1 ≤ (32 : ℝ) * (t : ℝ) := by
      have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
      dsimp [N]; push_cast; linarith
    refine (Real.log_le_log (by positivity) hx).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num,
      Real.log_pow]
    dsimp [t]
    rw [cast_log_pow_two]
    push_cast
    nlinarith [Real.log_two_lt_d9]
  have hgr : ∑ k ∈ Finset.range (N + 1), g k ≤ 1000 * (j : ℝ) := by
    exact (tab_green z N).trans (by linarith)
  have hh := mul_le_mul_of_nonneg_left hgr hR
  change _ ≤ R
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

def box (L : ℕ) (x : Site) : Finset Site :=
  (Finset.Icc (x.1 - L) (x.1 + L)) ×ˢ (Finset.Icc (x.2 - L) (x.2 + L))

lemma box_mem (L : ℕ) (x y : Site) : y ∈ box L x ↔
    |y.1 - x.1| ≤ (L : ℤ) ∧ |y.2 - x.2| ≤ (L : ℤ) := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

lemma box_card (L : ℕ) (x : Site) : (box L x).card = (2 * L + 1) ^ 2 := by
  have h (a : ℤ) : (Finset.Icc (a - L) (a + L)).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  rw [box, Finset.card_product, h, h, pow_two]

def closeTo (z : Site) (L t : ℕ) : Set Path :=
  {w | pos w t ∈ (box L 0 ∪ box L z)}

lemma det_close (z : Site) (L t : ℕ) : Det t (closeTo z L t) := by
  intro w v h hw
  change pos v t ∈ box L 0 ∪ box L z
  rw [← pos_congr h le_rfl]
  exact hw

lemma close_bound (z : Site) (L t : ℕ) :
    pr (closeTo z L t) ≤ 4 * (2 * (L : ℝ) + 1) ^ 2 / ((t : ℝ) + 1) := by
  classical
  let F := box L 0 ∪ box L z
  have heq : closeTo z L t = ⋃ x ∈ F, {w | pos w t = x} := by
    ext w
    simp [F, closeTo]
  rw [heq]
  refine (pr_union_finset F _).trans ?_
  calc _ ≤ ∑ _x ∈ F, 2 / ((t : ℝ) + 1) := Finset.sum_le_sum fun x _ => heat_bound t x
    _ ≤ _ := by
      have hc : F.card ≤ 2 * (2 * L + 1) ^ 2 := by
        have := Finset.card_union_le (box L 0) (box L z)
        rw [box_card, box_card] at this
        dsimp [F]
        linarith
      have hc' : (F.card : ℝ) ≤ 2 * (2 * (L : ℝ) + 1) ^ 2 := by exact_mod_cast hc
      rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (2 * (2 * (L : ℝ) + 1) ^ 2) * (2 / ((t : ℝ) + 1)) := by gcongr
        _ = _ := by ring

lemma separation_prob (z : Site) (j : ℕ) (hj : 1 ≤ j) :
    1 / (4000 * (j : ℝ)) ≤ pr (avoid z (2 ^ (160 * j)) \ closeTo z (2 ^ (36 * j)) (2 ^ (160 * j))) := by
  let t : ℕ := 2 ^ (160 * j)
  let L : ℕ := 2 ^ (36 * j)
  have hL : (1 : ℝ) ≤ L := by dsimp [L]; push_cast; exact one_le_pow₀ (by norm_num)
  have hnum : 144000 * (j : ℝ) * (L : ℝ) ^ 2 ≤ t := by
    have hj2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    dsimp [L, t]
    push_cast
    calc _ ≤ (2 : ℝ) ^ (18 : ℕ) * 2 ^ j * (2 ^ (36 * j)) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (18 + j + (36 * j) * 2) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (160 * j) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
  have hc : pr (closeTo z L t) ≤ 1 / (4000 * (j : ℝ)) := by
    refine (close_bound z L t).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (2 * (L : ℝ) + 1) ^ 2 ≤ 9 * (L : ℝ) ^ 2 := by
      calc _ ≤ (3 * (L : ℝ)) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have hf := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 16000 * (j : ℝ) by positivity)
    nlinarith only [hnum, hf]
  have he := escape_prob z j hj
  have hs : avoid z t ⊆ (avoid z t \ closeTo z L t) ∪ closeTo z L t := by
    intro w hw
    by_cases h : w ∈ closeTo z L t
    · exact Or.inr h
    · exact Or.inl ⟨hw, h⟩
  have h := (pr_mono hs).trans (pr_union _ _)
  change _ ≤ pr (avoid z t \ closeTo z L t)
  have hEq : 1 / (2000 * (j : ℝ)) = 2 * (1 / (4000 * (j : ℝ))) := by ring
  change 1 / (2000 * (j : ℝ)) ≤ pr (avoid z t) at he
  linarith

/- ### A fresh block after the escape -/

def legal (L : ℕ) : Set Path := {w | ∀ i < L, w i ∈ steps}

lemma legal_det (L : ℕ) : Det L (legal L) := by
  intro w v h hw i hi
  rw [← h i hi]
  exact hw i hi

lemma ae_legal : ∀ᵐ w ∂law, ∀ i : ℕ, w i ∈ steps := by
  rw [ae_all_iff]
  intro i
  have h := prob_step walk i stepsᶜ
  rw [Set.inter_compl_self, measure_empty, mul_zero] at h
  exact ae_iff.mpr h

lemma peakLegal_half (j : ℕ) (hj : 1 ≤ j) :
    (1 / 2 : ℝ≥0∞) ≤ law ({w | j^2 ≤ maxLocalTime coord (2 ^ (36*j)) w} ∩ legal (2 ^ (36*j))) := by
  refine (peak_half j hj).trans_eq (measure_congr ?_)
  filter_upwards [ae_legal] with w hw
  apply propext
  exact ⟨fun h => ⟨h, fun i _ => hw i⟩, fun h => h.1⟩

lemma displacement {w : Path} {L : ℕ} (hw : w ∈ legal L) (k : ℕ) (hk : k ≤ L) :
    |(pos w k).1| ≤ (k : ℤ) ∧ |(pos w k).2| ≤ (k : ℤ) := by
  induction k with
  | zero => simp [pos_zero]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    have he (v : Site) (hv : v ∈ steps) : |v.1| ≤ 1 ∧ |v.2| ≤ 1 := by
      simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨h3,h4⟩ := he (w k) (hw k (by omega))
    rw [pos_succ]
    constructor
    · change |(pos w k).1 + (w k).1| ≤ _
      exact (abs_add_le ..).trans (by omega)
    · change |(pos w k).2 + (w k).2| ≤ _
      exact (abs_add_le ..).trans (by omega)

def safe (j : ℕ) (z : Site) : Set Path :=
  let t : ℕ := 2 ^ (160*j)
  let L : ℕ := 2 ^ (36*j)
  {w | w ∈ avoid z t \ closeTo z L t ∧
    sh t w ∈ {v | j^2 ≤ maxLocalTime coord L v} ∩ legal L}

lemma det_peak_ge (L m : ℕ) : Det L {w | m ≤ maxLocalTime coord L w} := by
  intro w v h hw
  change m ≤ maxLocalTime coord L v
  rwa [← det_peak h le_rfl]

lemma safe_det (j : ℕ) (z : Site) : Det (2^(160*j) + 2^(36*j)) (safe j z) := by
  intro w v h hw
  have hfirst : ∀ i < 2^(160*j), w i = v i := fun i hi => h i
    (hi.trans_le (Nat.le_add_right _ _))
  refine ⟨⟨det_avoid _ _ _ _ (hfirst) hw.1.1,
    fun hv => hw.1.2 (det_close _ _ _ _ _ (fun i hi => (hfirst i hi).symm) hv)⟩, ?_⟩
  have he : ∀ i < 2^(36*j), sh (2^(160*j)) w i = sh (2^(160*j)) v i :=
    fun i hi => h _ (by omega)
  exact ⟨det_peak_ge _ _ _ _ he hw.2.1, legal_det _ _ _ he hw.2.2⟩

lemma safe_prob (j : ℕ) (hj : 1 ≤ j) (z : Site) :
    ENNReal.ofReal (1 / (8000 * (j : ℝ))) ≤ law (safe j z) := by
  let t : ℕ := 2 ^ (160*j)
  let L : ℕ := 2 ^ (36*j)
  have hA : Det t (avoid z t \ closeTo z L t) := by
    intro w v h hw
    exact ⟨det_avoid _ _ _ _ h hw.1, fun hv => hw.2 (det_close _ _ _ _ _ (fun i hi => (h i hi).symm) hv)⟩
  have hB : Det L ({v | j^2 ≤ maxLocalTime coord L v} ∩ legal L) :=
    fun w v h hw => ⟨det_peak_ge _ _ _ _ h hw.1, legal_det _ _ _ h hw.2⟩
  unfold safe
  dsimp only
  rw [prob_block_law hA hB]
  have hh := ENNReal.ofReal_le_ofReal (separation_prob z j hj)
  rw [pr, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  have hm := mul_le_mul' hh (peakLegal_half j hj)
  refine le_trans ?_ hm
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    norm_num [ENNReal.ofReal_div_of_pos], ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

lemma safe_avoid (j : ℕ) (z : Site) {w : Path} (hw : w ∈ safe j z) :
    w ∈ avoid z (2 ^ (160*j) + 2 ^ (36*j)) := by
  let t : ℕ := 2 ^ (160*j)
  let L : ℕ := 2 ^ (36*j)
  intro k hk hkn
  by_cases hkt : k ≤ t
  · exact hw.1.1 k hk hkt
  have hdist := displacement hw.2.2 (k - t) (show k - t ≤ L by omega)
  have hshift : pos w k = pos w t + pos (sh t w) (k - t) := by
    conv_lhs => rw [show k = t + (k-t) by omega]
    exact pos_shift w t _
  have hn : pos w t ∉ box L 0 ∪ box L z := hw.1.2
  have hb (x : Site) (he : pos w k = x) : pos w t ∈ box L x := by
    have heq : pos w t - x = -pos (sh t w) (k - t) := by rw [← he, hshift]; abel
    rw [box_mem]
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    change (pos w t).1 - x.1 = -(pos (sh t w) (k-t)).1 at h1
    change (pos w t).2 - x.2 = -(pos (sh t w) (k-t)).2 at h2
    rw [h1, h2, abs_neg, abs_neg]
    exact ⟨hdist.1.trans (by omega), hdist.2.trans (by omega)⟩
  exact ⟨fun he => hn (Finset.mem_union_left _ (hb 0 he)),
    fun he => hn (Finset.mem_union_right _ (hb z he))⟩

/- ### Local times before the next record -/

abbrev peak (w : Path) (n : ℕ) := maxLocalTime coord n w
abbrev localTimeAt (w : Path) (n : ℕ) (x : Site) := localTime coord n w x

def levelSet (w : Path) (n m : ℕ) : Set Site := {x | m ≤ localTimeAt w n x}

lemma local_succ (w : Path) (n : ℕ) (x : Site) :
    localTimeAt w (n + 1) x = localTimeAt w n x + if pos w (n + 1) = x then 1 else 0 := by
  unfold localTimeAt localTime
  rw [Finset.range_add_one (n := n + 1)]
  split_ifs with h
  · have hh : position coord (n + 1) w = x := h
    rw [Finset.filter_insert, if_pos hh, Finset.card_insert_of_notMem]
    simp
  · have hh : position coord (n + 1) w ≠ x := h
    rw [Finset.filter_insert, if_neg hh, add_zero]

lemma local_mono (w : Path) (x : Site) : Monotone (fun n => localTimeAt w n x) := by
  intro n k h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

lemma peak_mono (w : Path) : Monotone (peak w) :=
  fun _ _ h => Finset.sup_le fun _ _ => (local_mono w _ h).trans (localTime_le_maxLocalTime _ _ _ _)

lemma peak_zero (w : Path) : peak w 0 = 1 := by
  have hz : ({0} : Finset ℕ).filter (fun k => position coord k w = 0) = {0} := by
    rw [Finset.filter_singleton, if_pos (position_zero coord w)]
  simp only [peak, maxLocalTime, zero_add, Finset.range_one, Finset.sup_singleton,
    position_zero, localTime, hz, Finset.card_singleton]

lemma peak_succ (w : Path) (n : ℕ) : peak w (n + 1) ≤ peak w n + 1 := by
  refine Finset.sup_le fun i _ => ?_
  change localTimeAt w (n + 1) (pos w i) ≤ _
  rw [local_succ]
  have hh : localTimeAt w n (pos w i) ≤ peak w n := localTime_le_maxLocalTime coord n w _
  split_ifs <;> omega

lemma level_nonempty (w : Path) (n m : ℕ) (hm : m ≤ peak w n) : (levelSet w n m).Nonempty := by
  by_contra h
  have hz : ∀ x : Site, localTimeAt w n x < m := fun x =>
    lt_of_not_ge (fun hx => h ⟨x, hx⟩)
  have hm0 := hz 0
  have hg : peak w n ≤ m - 1 := Finset.sup_le fun i _ => by
    change localTimeAt w n (pos w i) ≤ _
    have := hz (pos w i)
    omega
  omega

lemma level_favourite {w : Path} {n m : ℕ} (h : peak w n = m) :
    levelSet w n m = favouriteSites coord n w := by
  ext x
  rw [mem_favouriteSites_iff]
  change _ ↔ localTimeAt w n x = peak w n
  rw [h]
  exact ⟨fun hx => le_antisymm (h ▸ localTime_le_maxLocalTime coord n w x) hx, fun hx => hx.ge⟩

lemma level_mono (w : Path) (m : ℕ) : Monotone (fun n => levelSet w n m) :=
  fun _ _ h x hx => hx.trans (local_mono w x h)

lemma level_succ (w : Path) (n m : ℕ) :
    levelSet w (n + 1) m ⊆ insert (pos w (n + 1)) (levelSet w n m) := by
  intro x hx
  change m ≤ localTimeAt w (n + 1) x at hx
  rw [local_succ] at hx
  by_cases h : pos w (n + 1) = x
  · exact Or.inl h.symm
  · exact Or.inr (show m ≤ localTimeAt w n x by simpa [h] using hx)

lemma level_zero (w : Path) (m : ℕ) (hm : 1 ≤ m) : levelSet w 0 m ⊆ {pos w 0} := by
  intro x hx
  change m ≤ localTimeAt w 0 x at hx
  by_contra h
  have he : pos w 0 ≠ x := fun he => h (Set.mem_singleton_iff.mpr he.symm)
  have hz : localTimeAt w 0 x = 0 := by simp [localTime, show position coord 0 w ≠ x from he]
  omega

def atLevel (w : Path) (m k n : ℕ) : Prop := peak w n = m ∧ (k : ℕ∞) ≤ (levelSet w n m).encard

def firstLevel (w : Path) (m k n : ℕ) : Prop :=
  atLevel w m k n ∧ ∀ t < n, ¬ atLevel w m k t

lemma firstLevel_exact {w : Path} {m k n : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (h : firstLevel w m k n) : (levelSet w n m).encard = k ∧ pos w n ∈ levelSet w n m := by
  cases n with
  | zero =>
    have hs := level_zero w m hm
    have hb : (levelSet w 0 m).encard ≤ 1 := (Set.encard_le_encard hs).trans_eq (Set.encard_singleton _)
    have hk' : (1 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
    have he := le_antisymm (hb.trans hk') h.1.2
    obtain ⟨x,hx⟩ := Set.one_le_encard_iff_nonempty.mp (hk'.trans h.1.2)
    exact ⟨he, (Set.mem_singleton_iff.mp (hs hx)) ▸ hx⟩
  | succ n =>
    have hbefore : (levelSet w n m).encard < (k : ℕ∞) := by
      by_contra! hcon
      apply h.2 n (by omega)
      refine ⟨le_antisymm ((peak_mono w (by omega : n ≤ n + 1)).trans_eq h.1.1) ?_, hcon⟩
      have hk' : (1 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
      obtain ⟨x,hx⟩ := Set.one_le_encard_iff_nonempty.mp (hk'.trans hcon)
      exact hx.trans (localTime_le_maxLocalTime _ _ _ _)
    have hkpred : (levelSet w n m).encard ≤ ((k - 1 : ℕ) : ℕ∞) := by
      have he : ((k - 1 : ℕ) : ℕ∞) + 1 = k := by
        exact_mod_cast (show k - 1 + 1 = k by omega)
      exact (ENat.lt_add_one_iff (by simp)).mp (he ▸ hbefore)
    have hle := (Set.encard_le_encard (level_succ w n m)).trans (Set.encard_insert_le _ _)
    refine ⟨le_antisymm (hle.trans ?_) h.1.2, ?_⟩
    · have he : ((k - 1 : ℕ) : ℕ∞) + 1 = k := by
        exact_mod_cast (show k - 1 + 1 = k by omega)
      rw [← he]
      gcongr
    · by_contra hp
      have hsub : levelSet w (n + 1) m ⊆ levelSet w n m := by
        intro x hx
        rcases level_succ w n m hx with he | hx'
        · exact False.elim (hp (he ▸ hx))
        · exact hx'
      exact (not_le_of_gt hbefore) (h.1.2.trans (Set.encard_le_encard hsub))

lemma level_pair {w : Path} {m k n : ℕ} (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2)
    (h : firstLevel w m k n) : ∃ z : Site, levelSet w n m = {pos w n, pos w n + z} := by
  have he := firstLevel_exact hm (by omega : 1 ≤ k) h
  rcases hk with rfl | rfl
  · obtain ⟨x,hx⟩ := Set.encard_eq_one.mp he.1
    have hp : pos w n = x := by simpa [hx] using he.2
    exact ⟨0, by simp [hx, hp]⟩
  · obtain ⟨x,y,hne,hxy⟩ := Set.encard_eq_two.mp he.1
    have hp : pos w n = x ∨ pos w n = y := by simpa [hxy] using he.2
    rcases hp with heq | heq
    · refine ⟨y - pos w n, ?_⟩
      rw [hxy, heq, show x + (y - x) = y by abel]
    · refine ⟨x - pos w n, ?_⟩
      rw [hxy, heq, show y + (x - y) = x by abel]
      ext u; simp [or_comm]

lemma shift_local (w : Path) (n s : ℕ) (x : Site) :
    localTimeAt (sh n w) s x ≤ localTimeAt w (n + s) (pos w n + x) := by
  unfold localTimeAt localTime
  refine Finset.card_le_card_of_injOn (fun i => n + i) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h)
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
  refine ⟨by omega, ?_⟩
  change pos w (n + i) = pos w n + x
  rw [pos_shift, show pos (sh n w) i = x from hi.2]

lemma avoid_frozen {w : Path} {n : ℕ} {z : Site} {D : ℕ} (h : sh n w ∈ avoid z D)
    {x : Site} (hx : x ∈ ({pos w n, pos w n + z} : Set Site)) (k : ℕ) (hk : k ≤ D) :
    localTimeAt w (n + k) x = localTimeAt w n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, local_succ, if_neg, add_zero, ih (by omega)]
    intro he
    rw [Nat.add_assoc, pos_shift w n (k+1)] at he
    rcases hx with hx | hx
    · have he' : pos w n + pos (sh n w) (k+1) = pos w n + 0 :=
        he.trans (hx.trans (add_zero _).symm)
      exact (h (k+1) (by omega) hk).1 (add_left_cancel he')
    · have hxx : x = pos w n + z := hx
      rw [hxx] at he
      exact (h (k+1) (by omega) hk).2 (add_left_cancel he)

lemma safe_advances {w : Path} {m n j k : ℕ} {z : Site} (hm : 1 ≤ m) (hmj : m ≤ j^2)
    (hle : atLevel w m k n) (hset : levelSet w n m = {pos w n, pos w n + z})
    (hs : sh n w ∈ safe j z) : ∃ r, atLevel w m (k + 1) r := by
  classical
  let t : ℕ := 2 ^ (160*j)
  let L : ℕ := 2 ^ (36*j)
  let D := t + L
  let F : Set Site := levelSet w n m
  have hf (x : Site) (hx : x ∈ F) (s : ℕ) (hsD : s ≤ D) : localTimeAt w (n+s) x = localTimeAt w n x :=
    avoid_frozen (safe_avoid j z hs) (hset ▸ hx) s hsD
  have hh : m ≤ peak (sh t (sh n w)) L := hmj.trans hs.2.1
  obtain ⟨x,hx⟩ := level_nonempty (sh t (sh n w)) L m hh
  have hv := (show m ≤ localTimeAt (sh t (sh n w)) L x from hx).trans
    (shift_local (sh n w) t L x)
  have hv' := hv.trans (shift_local w n (t+L) (pos (sh n w) t + x))
  have hnot : pos w n + (pos (sh n w) t + x) ∉ F := by
    intro hmem
    -- The fresh block contains no visit to either of the already level-m sites.
    obtain ⟨s, hsx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < m) (show m ≤ localTimeAt (sh t (sh n w)) L x from hx))
    rw [Finset.mem_filter, Finset.mem_range] at hsx
    have hpos : pos (sh n w) (t + s) = pos (sh n w) t + x := by
      rw [pos_shift, show pos (sh t (sh n w)) s = x from hsx.2]
    have ht : 0 < t := by dsimp [t]; positivity
    have hz := safe_avoid j z hs (t + s) (by omega)
      (show t + s ≤ t + L by omega)
    change _ ∈ levelSet w n m at hmem
    have he := hset ▸ hmem
    rcases he with he | he
    · have he' : pos w n + (pos (sh n w) t + x) = pos w n := he
      exact hz.1 (hpos.trans (add_left_cancel (he'.trans (add_zero _).symm)))
    · have he' : pos w n + (pos (sh n w) t + x) = pos w n + z := he
      exact hz.2 (hpos.trans (add_left_cancel he'))
  let P (s : ℕ) := ∃ y ∉ F, m ≤ localTimeAt w (n + s) y
  have hex : ∃ s, P s := ⟨D, _, hnot, hv'⟩
  let s := Nat.find hex
  have hsD : s ≤ D := Nat.find_min' hex ⟨_,hnot,hv'⟩
  have hs0 : 0 < s := by
    by_contra! h
    have h' : s = 0 := by omega
    obtain ⟨y,hy,hym⟩ := Nat.find_spec hex
    change m ≤ localTimeAt w (n+s) y at hym
    rw [h', Nat.add_zero] at hym
    exact hy hym
  obtain ⟨y,hy,hym⟩ := Nat.find_spec hex
  have hcap (u : Site) : localTimeAt w (n + s) u ≤ m := by
    by_cases hu : u ∈ F
    · rw [hf u hu s hsD]
      exact (localTime_le_maxLocalTime coord n w _).trans_eq hle.1
    · have hprev : localTimeAt w (n + (s - 1)) u < m := by
        by_contra! hh'
        exact Nat.find_min hex (show s - 1 < s by omega) ⟨u,hu,hh'⟩
      rw [show n + s = n + (s-1) + 1 by omega, local_succ]
      split_ifs <;> omega
  refine ⟨n+s, le_antisymm (Finset.sup_le fun _ _ => hcap _) (hym.trans
    (localTime_le_maxLocalTime _ _ _ _)), ?_⟩
  have hsub : insert y F ⊆ levelSet w (n+s) m := by
    intro u hu
    rcases hu with rfl | hu
    · exact hym
    · exact level_mono w m (by omega : n ≤ n+s) hu
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (Set.encard_le_encard hsub)
  rw [Set.encard_insert_of_notMem hy]
  exact add_le_add_left hle.2 1

/- ### Conditioning at the first time a level has a given number of favourites -/

lemma level_congr {w v : Path} {n t m : ℕ} (h : ∀ i < n, w i = v i) (ht : t ≤ n) :
    levelSet w t m = levelSet v t m := by
  ext x
  change (m ≤ localTimeAt w t x) ↔ (m ≤ localTimeAt v t x)
  rw [show localTimeAt w t x = localTimeAt v t x from det_localTime h ht x]

lemma atLevel_congr {w v : Path} {n t m k : ℕ} (h : ∀ i < n, w i = v i) (ht : t ≤ n) :
    atLevel w m k t ↔ atLevel v m k t := by
  unfold atLevel
  rw [show peak w t = peak v t from det_peak h ht, level_congr h ht]

def stage (m k : ℕ) : Set Path := {w | ∃ n, atLevel w m k n}

def clean (a m : ℕ) : Set Path := {w | ∀ l, a ≤ l → l < m → w ∉ stage l 3}

lemma stage_meas (m k : ℕ) : MeasurableSet (stage m k) := by
  have he : stage m k = ⋃ n : ℕ, {w | atLevel w m k n} := by ext w; simp [stage]
  rw [he]
  exact MeasurableSet.iUnion fun n => measurable_det (fun _ _ h hw => (atLevel_congr h le_rfl).mp hw)

lemma clean_meas (a m : ℕ) : MeasurableSet (clean a m) := by
  have he : clean a m = ⋂ l : ℕ, ⋂ (_ : a ≤ l), ⋂ (_ : l < m), (stage l 3)ᶜ := by
    ext w; simp [clean]
  rw [he]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (stage_meas l 3).compl

lemma clean_prefix {w v : Path} {a m n : ℕ} (h : ∀ i < n, w i = v i)
    (hw : w ∈ clean a m) (hp : peak v n = m) : v ∈ clean a m := by
  intro l hal hlm ⟨t, ht⟩
  have htn : t < n := by
    by_contra! hnt
    have hle := peak_mono v hnt
    rw [hp, ht.1] at hle
    exact (not_le_of_gt hlm) hle
  exact hw l hal hlm ⟨t, (atLevel_congr h htn.le).mpr ht⟩

def slice (a m k : ℕ) (i : ℕ × Site) : Set Path :=
  {w | w ∈ clean a m ∧ firstLevel w m k i.1 ∧ levelSet w i.1 m = {pos w i.1, pos w i.1 + i.2}}

lemma slice_det (a m k : ℕ) (i : ℕ × Site) : Det i.1 (slice a m k i) := by
  intro w v h hw
  have ht := (atLevel_congr h le_rfl).mp hw.2.1.1
  refine ⟨clean_prefix h hw.1 ht.1, ⟨ht, fun t htn ht' => hw.2.1.2 t htn
    ((atLevel_congr h htn.le).mpr ht')⟩, ?_⟩
  rw [← level_congr h le_rfl, ← pos_congr h le_rfl]
  exact hw.2.2

lemma pair_same {x y z : Site} (h : ({x, x+y} : Set Site) = {x, x+z}) : y = z := by
  have h1 : x+y ∈ ({x, x+z} : Set Site) := h ▸ (Or.inr rfl : x+y ∈ ({x, x+y} : Set Site))
  have h2 : x+z ∈ ({x, x+y} : Set Site) := h.symm ▸ (Or.inr rfl : x+z ∈ ({x, x+z} : Set Site))
  rcases h1 with h1 | h1
  · have hy : x+y = x := h1
    rcases h2 with h2 | h2
    · have hz : x+z = x := h2
      exact add_left_cancel (hy.trans hz.symm)
    · have hz : x+z = x+y := h2
      exact (add_left_cancel hz).symm
  · have he : x+y = x+z := h1
    exact add_left_cancel he

lemma slice_disjoint (a m k : ℕ) : Pairwise (Disjoint on slice a m k) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun w hi hj => hij ?_
  have hi' := hi.2.1
  have hj' := hj.2.1
  have hn : i.1 = j.1 := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => hi'.2 _ h hj'.1)
    · exact le_of_not_gt (fun h => hj'.2 _ h hi'.1)
  have hjs := hj.2.2
  rw [← hn] at hjs
  have he := hi.2.2.symm.trans hjs
  exact Prod.ext hn (pair_same he)

lemma slice_cover (a m k : ℕ) (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2) :
    (⋃ i, slice a m k i) = clean a m ∩ stage m k := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact ⟨hi.1, ⟨i.1, hi.2.1.1⟩⟩
  · rintro ⟨hc,hs⟩
    change ∃ n, atLevel w m k n at hs
    let n := Nat.find hs
    have hf : firstLevel w m k n := ⟨Nat.find_spec hs, fun _ ht => Nat.find_min hs ht⟩
    obtain ⟨z,hz⟩ := level_pair hm hk hf
    exact Set.mem_iUnion.mpr ⟨(n,z), hc, hf, hz⟩

noncomputable def rate (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / (8000 * (j : ℝ)))

-- Partition by the first time and relative positions of the current favourites.
lemma stage_lower (a m k j : ℕ) (hm : 1 ≤ m) (hmj : m ≤ j^2) (hj : 1 ≤ j)
    (hk : k = 1 ∨ k = 2) :
    rate j * law (clean a m ∩ stage m k) ≤ law (clean a m ∩ stage m (k+1)) := by
  let A := slice a m k
  let B (i : ℕ × Site) : Set Path := {w | w ∈ A i ∧ sh i.1 w ∈ safe j i.2}
  have hA (i : ℕ × Site) : MeasurableSet (A i) := measurable_det (slice_det a m k i)
  have hB (i : ℕ × Site) : MeasurableSet (B i) := by
    apply measurable_det (t := i.1 + (2^(160*j) + 2^(36*j)))
    intro w v h hw
    refine ⟨slice_det _ _ _ _ _ _ (fun l hl => h l (hl.trans_le (Nat.le_add_right _ _))) hw.1,
      safe_det _ _ _ _ (fun l hl => h _ (Nat.add_lt_add_left hl i.1)) hw.2⟩
  have hAd : Pairwise (Disjoint on A) := slice_disjoint a m k
  have hBd : Pairwise (Disjoint on B) := fun i l h =>
    (hAd h).mono (fun _ hw => hw.1) (fun _ hw => hw.1)
  have hs : (⋃ i, B i) ⊆ clean a m ∩ stage m (k+1) := by
    intro w hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
    exact ⟨hi.1.1, safe_advances hm hmj hi.1.2.1.1 hi.1.2.2 hi.2⟩
  have he : (⋃ i, A i) = clean a m ∩ stage m k := slice_cover a m k hm hk
  rw [← he, measure_iUnion hAd hA, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun i => ?_).trans ((measure_iUnion hBd hB).symm.trans_le (measure_mono hs))
  rw [show law (B i) = law (A i) * law (safe j i.2) from
    prob_block_law (slice_det a m k i) (safe_det j i.2)]
  calc rate j * law (A i) ≤ law (safe j i.2) * law (A i) :=
        mul_le_mul' (safe_prob j hj i.2) le_rfl
    _ = _ := mul_comm _ _

lemma ae_reach (m : ℕ) : ∀ᵐ w ∂law, ∃ n, m ≤ peak w n := by
  let s : ℕ := 2 * 2^32
  let Q : Set Path := {w | ¬ ∃ n, m ≤ peak w n}
  let r : ℝ := 1 - (1 - q coord s)^m
  have hq := Blocks.q_le walk (2^32)
  have hq0 : 0 ≤ q coord s := q_nonneg _
  have hq1 : q coord s < 1 := by
    change q coord s * Real.log (((2^32 : ℕ) : ℝ) + 1) ≤ Real.pi at hq
    have hl : 16 ≤ Real.log (((2^32 : ℕ) : ℝ) + 1) := by
      refine le_trans ?_ (Real.log_le_log (x := ((2^32 : ℕ) : ℝ)) (by positivity) (by linarith))
      rw [cast_log_pow_two]
      norm_num
      linarith [Real.log_two_gt_d9]
    have := mul_le_mul_of_nonneg_left hl hq0
    linarith [Real.pi_lt_four]
  have hr0 : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hr1 : r < 1 := by dsimp [r]; linarith [pow_pos (show 0 < 1 - q coord s by linarith) m]
  have h (N : ℕ) : pr Q ≤ r^N := by
    have hsub : Q ⊆ {w | peak w (N * (m*s)) < m+1} := by
      intro w hw
      change peak w (N * (m*s)) < m+1
      exact lt_of_not_ge (fun hh => hw ⟨_, (Nat.le_succ m).trans hh⟩)
    have hh := (measure_mono hsub).trans (Blocks.master walk _ s m N le_rfl)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal (pow_nonneg hr0 _)] at hreal
  have hzero := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) h
  have hQ : pr Q = 0 := le_antisymm hzero ENNReal.toReal_nonneg
  apply ae_iff.mpr
  exact ((ENNReal.toReal_eq_zero_iff (law Q)).mp hQ).resolve_right (measure_ne_top _ _)

lemma ae_stage_one (m : ℕ) (hm : 1 ≤ m) : ∀ᵐ w ∂law, w ∈ stage m 1 := by
  filter_upwards [ae_reach m] with w hw
  classical
  let n := Nat.find hw
  have hn : m ≤ peak w n := Nat.find_spec hw
  have heq : peak w n = m := by
    apply le_antisymm _ hn
    cases h : n with
    | zero => rw [peak_zero]; exact hm
    | succ k =>
      have hp : peak w k < m := lt_of_not_ge (Nat.find_min hw (by omega : k < n))
      exact (peak_succ w k).trans (by omega)
  have hs := level_nonempty w n m hn
  exact ⟨n, heq, Set.one_le_encard_iff_nonempty.mpr hs⟩

-- Two escapes give the conditional success probability at a single height.
lemma clean_contract (a m j : ℕ) (ha : a ≤ m) (hm : 1 ≤ m) (hmj : m ≤ j^2) (hj : 1 ≤ j) :
    pr (clean a (m+1)) ≤ (1 - (1 / (8000 * (j : ℝ)))^2) * pr (clean a m) := by
  let p : ℝ := 1 / (8000 * (j : ℝ))
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have he : law (clean a m ∩ stage m 1) = law (clean a m) := by
    apply measure_congr
    filter_upwards [ae_stage_one m hm] with w hw
    exact propext ⟨fun h => h.1, fun h => ⟨h,hw⟩⟩
  have h1 := stage_lower a m 1 j hm hmj hj (Or.inl rfl)
  rw [he] at h1
  have h2 := stage_lower a m 2 j hm hmj hj (Or.inr rfl)
  have hb : rate j * (rate j * law (clean a m)) ≤ law (clean a m ∩ stage m 3) :=
    (mul_le_mul' le_rfl h1).trans h2
  have hbr := ENNReal.toReal_mono (measure_ne_top _ _) hb
  have hp0' : 0 ≤ (1 : ℝ) / (8000 * (j : ℝ)) := hp0
  simp only [ENNReal.toReal_mul, rate, ENNReal.toReal_ofReal hp0'] at hbr
  change p * (p * pr (clean a m)) ≤ pr (clean a m ∩ stage m 3) at hbr
  have hs : clean a (m+1) = clean a m \ stage m 3 := by
    ext w
    constructor
    · intro hw
      exact ⟨fun l hl hlt => hw l hl (by omega), hw m ha (by omega)⟩
    · rintro ⟨hw, hnm⟩ l hl hlt
      by_cases heq : l = m
      · simpa [heq] using hnm
      · exact hw l hl (by omega)
  have hs' : clean a (m+1) = clean a m \ (clean a m ∩ stage m 3) := by
    rw [hs]
    ext w; simp
  have hd : pr (clean a (m+1)) = pr (clean a m) - pr (clean a m ∩ stage m 3) := by
    rw [hs', pr, measure_sdiff Set.inter_subset_left ((clean_meas a m).inter (stage_meas m 3)).nullMeasurableSet
      (measure_ne_top _ _), ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) (measure_ne_top _ _)]
    rfl
  rw [hd]
  change _ ≤ (1 - p^2) * pr (clean a m)
  nlinarith only [hbr]

/- ### Iteration across the local-time window -/

lemma shell (a : ℕ) (ha : 1 ≤ a) :
    pr (clean a (2*a)) ≤ Real.exp (-(1 / 512000000 : ℝ)) := by
  let j := (2*a).sqrt + 1
  let p : ℝ := 1 / (8000 * (j : ℝ))
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsq : 2*a ≤ j ^ 2 := (Nat.lt_succ_sqrt' (2*a)).le
  have hsq' : j ^ 2 ≤ 8*a := by
    have hs : 1 ≤ (2*a).sqrt := Nat.sqrt_pos.mpr (by omega)
    have hb : j ≤ 2 * (2*a).sqrt := by dsimp [j]; omega
    calc j ^ 2 ≤ (2 * (2*a).sqrt)^2 := Nat.pow_le_pow_left hb 2
      _ = 4 * (2*a).sqrt ^ 2 := by ring
      _ ≤ 4 * (2*a) := Nat.mul_le_mul_left 4 (Nat.sqrt_le' _)
      _ = 8*a := by ring
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpa : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    linarith
  have hp2 : 0 ≤ 1 - p^2 := by nlinarith
  have hb (r : ℕ) (hr : r ≤ a) : pr (clean a (a+r)) ≤ (1-p^2)^r := by
    induction r with
    | zero => rw [pow_zero]; exact pr_le_one _
    | succ r ih =>
      rw [pow_succ']
      have hc := clean_contract a (a+r) j (by omega) (by omega) (by omega) hj
      exact hc.trans (mul_le_mul_of_nonneg_left (ih (by omega)) hp2)
  have hpa' : (1 / 512000000 : ℝ) ≤ p^2 * (a : ℝ) := by
    have hsqR : (j : ℝ)^2 ≤ 8 * (a : ℝ) := by exact_mod_cast hsq'
    dsimp [p]
    rw [div_pow, one_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [hsqR]
  calc pr (clean a (2*a)) ≤ (1-p^2)^a := by simpa [two_mul] using hb a le_rfl
    _ ≤ (Real.exp (-(p^2)))^a := by
      gcongr
      linarith [Real.add_one_le_exp (-(p^2))]
    _ = Real.exp (-(p^2 * (a : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end HLOZH3.Scale

open HLOZH3.Scale in
theorem HLOZH3.Scale.solution : HLOZH3.Chain.H1 := by
  let c : ℝ := 1 - Real.exp (-(1 / 512000000 : ℝ))
  refine ⟨c, fun a => 2 * max a 1, by
    dsimp [c]; have := Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 512000000 : ℝ) < 0)
    linarith, fun a => by
      change a ≤ 2 * max a 1
      have := le_max_left a 1
      omega, ?_⟩
  intro a
  let A := max a 1
  let W : Set Path := {w | ∃ m ∈ Finset.Icc a (2*A), ∃ n,
    peak w n = m ∧ (3 : ℕ∞) ≤ (favouriteSites coord n w).encard}
  change ENNReal.ofReal c ≤ law W
  have hA : 1 ≤ A := le_max_right _ _
  have hs : (clean A (2*A))ᶜ ⊆ W := by
    classical
    intro w hw
    change ¬ (∀ l, A ≤ l → l < 2*A → w ∉ stage l 3) at hw
    push Not at hw
    obtain ⟨m,hm,hm',n,hn,ht⟩ := hw
    refine ⟨m, Finset.mem_Icc.mpr ⟨(le_max_left a 1).trans hm, hm'.le⟩, n, hn, ?_⟩
    rwa [← level_favourite hn]
  have hc : c ≤ pr ((clean A (2*A))ᶜ) := by
    have hf := shell A hA
    rw [pr, prob_compl_eq_one_sub (clean_meas A (2*A)),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    exact sub_le_sub_left hf 1
  have h := ENNReal.ofReal_le_ofReal (hc.trans (pr_mono hs))
  rwa [pr, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h

end ScaleSection

section MixSection

-- Step Erdos1165.erdos_1165.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1165.erdos_1165.R1.H1.R1
-- Credit: @illya-naumov
-- Finite path counting, cylinder measures, and return probability upper bounds
-- (walks, pos, restr, Z, N, E, first, last, map_restr, measure_cyl, card_split,
-- Z_even_ge, central_ge, partial_ge, r_anti, r_mul_le, low_visits_le, no_return_dyadic)
-- are adapted from proofs/Erdos1165.erdos_1165.R1.H2.R1.H1.lean (authored by LordMike, Apache 2.0).

-- Asymptotic mixing of 3-way favourite-site tie avoidance across separated local-time
-- windows for the 2D simple random walk, proved via elementary return-probability
-- bounds, dyadic block lower bounds on peak local time, and strong Markov cylinder shifting.

namespace HLOZH3.Mix

open MeasureTheory Filter Finset
open scoped ENNReal Topology

abbrev Path := ℕ → ℤ × ℤ

noncomputable def μ : Measure Path :=
  Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)

def coord : ℕ → Path → ℤ × ℤ := fun k s => s k

def shift (t : ℕ) (w : Path) : Path := fun i => w (t + i)

def peak (n : ℕ) (w : Path) : ℕ :=
  (Finset.range (n + 1)).sup fun i => Erdos1165.localTime coord n w (Erdos1165.position coord i w)

def hit (m k : ℕ) : Set Path :=
  {w | ∃ n, peak n w = m ∧ (k : ℕ∞) ≤ (Erdos1165.favouriteSites coord n w).encard}

def miss (a b : ℕ) : Set Path :=
  {w | ¬ ∃ m ∈ Finset.Icc a b, w ∈ hit m 3}

def stepsF : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

def walks (L : ℕ) : Finset (Fin L → ℤ × ℤ) := Fintype.piFinset fun _ => stepsF

def pos {L : ℕ} (w : Fin L → ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L => (i : ℕ) < k), w i

def restr (L : ℕ) (s : Path) : Fin L → ℤ × ℤ := fun i => s i

def Z (L : ℕ) : ℕ := ((walks L).filter fun w => pos w L = 0).card

def N (t : ℕ) : ℕ :=
  ((walks t).filter fun w : Fin t → ℤ × ℤ => ∀ k ∈ Finset.Icc (1 : ℕ) t, pos w k ≠ (0 : ℤ × ℤ)).card

def E (L j : ℕ) : Finset (Fin L → ℤ × ℤ) :=
  (walks L).filter fun w : Fin L → ℤ × ℤ =>
    pos w j = 0 ∧ ∀ k ∈ Finset.Ioc j L, pos w k ≠ (0 : ℤ × ℤ)

def first (j t : ℕ) (w : Fin (j + t) → ℤ × ℤ) : Fin j → ℤ × ℤ := fun i => w (Fin.castAdd t i)

def last (j t : ℕ) (w : Fin (j + t) → ℤ × ℤ) : Fin t → ℤ × ℤ := fun i => w (Fin.natAdd j i)

/- Measure of cylinder events and shift independence -/

private theorem steps_eq : Erdos1165.steps = (stepsF : Set (ℤ × ℤ)) := by
  ext x
  simp [Erdos1165.steps, stepsF]

private theorem isProb_step :
    IsProbabilityMeasure (ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) Erdos1165.steps) := by
  have h4 : Measure.count Erdos1165.steps = 4 := by
    rw [steps_eq, Measure.count_apply_finset]
    rfl
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [h4]; norm_num)
    (by rw [h4]; exact ENNReal.ofNat_ne_top)

private lemma isProb_μ : IsProbabilityMeasure μ := by
  have := isProb_step
  unfold μ
  infer_instance

private theorem cond_singleton (x : ℤ × ℤ) :
    ProbabilityTheory.cond Measure.count Erdos1165.steps {x} =
      if x ∈ stepsF then (4 : ℝ≥0∞)⁻¹ else 0 := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete Measure.count, steps_eq,
    Measure.count_apply_finset]
  have h4 : stepsF.card = 4 := rfl
  rw [h4]
  split_ifs with hx
  · have : (stepsF : Set (ℤ × ℤ)) ∩ {x} = {x} := Set.inter_eq_right.mpr (by simpa using hx)
    rw [this, Measure.count_singleton]
    simp
  · have : (stepsF : Set (ℤ × ℤ)) ∩ {x} = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro hy rfl
      exact hx hy
    rw [this]
    simp

private theorem map_restr_aux2 (L : ℕ) (w : Fin L → ℤ × ℤ) :
    restr L ⁻¹' {w} =
      Set.pi ((Finset.range L : Finset ℕ) : Set ℕ)
        (fun k => {if h : k < L then w ⟨k, h⟩ else 0}) := by
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro rfl k hk
    simp [restr, hk]
  · intro h
    funext i
    have := h i i.isLt
    simpa [restr, i.isLt] using this

private theorem map_restr (L : ℕ) :
    μ.map (restr L) =
      (4 ^ L : ℝ≥0∞)⁻¹ • Measure.count.restrict (walks L : Set (Fin L → ℤ × ℤ)) := by
  have hmeas : Measurable (restr L) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have := isProb_step
  refine Measure.ext_of_singleton fun w => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton w), map_restr_aux2, μ,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton w), smul_eq_mul]
  rw [← Fin.prod_univ_eq_prod_range (fun k => ProbabilityTheory.cond Measure.count Erdos1165.steps
    {if h : k < L then w ⟨k, h⟩ else 0}) L]
  have hterm : ∀ i : Fin L, ProbabilityTheory.cond Measure.count Erdos1165.steps
      {if h : (i : ℕ) < L then w ⟨i, h⟩ else 0} = if w i ∈ stepsF then (4 : ℝ≥0∞)⁻¹ else 0 := by
    intro i
    rw [dif_pos i.isLt, cond_singleton]
  rw [Finset.prod_congr rfl (fun i _ => hterm i)]
  by_cases hw : w ∈ walks L
  · have hall : ∀ i : Fin L, w i ∈ stepsF := Fintype.mem_piFinset.mp hw
    rw [Finset.prod_congr rfl (fun i _ => if_pos (hall i)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.inv_pow]
    have : ({w} : Set (Fin L → ℤ × ℤ)) ∩ (walks L : Set _) = {w} :=
      Set.inter_eq_left.mpr (by simpa using hw)
    rw [this, Measure.count_singleton, mul_one]
  · have hex : ∃ i : Fin L, w i ∉ stepsF := by
      by_contra hc
      push Not at hc
      exact hw (Fintype.mem_piFinset.mpr hc)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
    have : ({w} : Set (Fin L → ℤ × ℤ)) ∩ (walks L : Set _) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl
      exact hw
    rw [this]
    simp

private theorem measure_cyl (L : ℕ) (P : (Fin L → ℤ × ℤ) → Prop) [DecidablePred P] :
    μ {s | P (restr L s)} = (((walks L).filter P).card : ℝ≥0∞) / 4 ^ L := by
  have hmeas : Measurable (restr L) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hset : {s | P (restr L s)} = restr L ⁻¹' {w | P w} := rfl
  rw [hset, ← Measure.map_apply hmeas MeasurableSet.of_discrete, map_restr, Measure.smul_apply,
    Measure.restrict_apply MeasurableSet.of_discrete, smul_eq_mul]
  have : {w | P w} ∩ (walks L : Set (Fin L → ℤ × ℤ)) = (((walks L).filter P : Finset _) : Set _) := by
    ext w
    simp [and_comm]
  rw [this, Measure.count_apply_finset, div_eq_mul_inv, mul_comm]

private theorem measure_not_walks (L : ℕ) : μ {s | restr L s ∉ walks L} = 0 := by
  have hmeas : Measurable (restr L) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hset : {s | restr L s ∉ walks L} = restr L ⁻¹' (walks L : Set (Fin L → ℤ × ℤ))ᶜ := rfl
  rw [hset, ← Measure.map_apply hmeas MeasurableSet.of_discrete, map_restr, Measure.smul_apply,
    Measure.restrict_apply MeasurableSet.of_discrete, Set.compl_inter_self, measure_empty,
    smul_eq_mul, mul_zero]

private theorem measurable_restr (L : ℕ) : Measurable (restr L) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.1

private theorem measurable_shift (t : ℕ) : Measurable (shift t) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (t + i)

private theorem measurableSet_cyl (L : ℕ) (P : (Fin L → ℤ × ℤ) → Prop) :
    MeasurableSet {s | P (restr L s)} :=
  (measurable_restr L) MeasurableSet.of_discrete

private theorem measure_restr_eq_inter_shift (t : ℕ) (v : Fin t → ℤ × ℤ)
    {B : Set Path} (hB : MeasurableSet B) :
    μ ({w | restr t w = v} ∩ shift t ⁻¹' B) = μ {w | restr t w = v} * μ B := by
  have := isProb_step
  have := isProb_μ
  let ν : Measure Path := μ.restrict {w | restr t w = v}
  have hdisj : ∀ (s : Finset ℕ), Disjoint (Finset.range t) (s.image (t + ·)) := by
    intro s
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_image] at hk2
    obtain ⟨j, _, rfl⟩ := hk2
    omega
  have hbox : ∀ (s : Finset ℕ) (u : ℕ → Set (ℤ × ℤ)),
      (∀ i, MeasurableSet (u i)) →
      ν (shift t ⁻¹' (Set.pi s u)) = μ {w | restr t w = v} * ∏ i ∈ s,
        ProbabilityTheory.cond Measure.count Erdos1165.steps (u i) := by
    intro s u hu
    have hpre : {w | restr t w = v} ∩ shift t ⁻¹' (Set.pi s u) =
        Set.pi ((Finset.range t ∪ s.image (t + ·) : Finset ℕ) : Set ℕ)
          (fun k => if k < t then {if h : k < t then v ⟨k, h⟩ else 0} else u (k - t)) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.coe_union,
        Set.mem_union, Finset.mem_coe, Finset.mem_range, Finset.mem_image, shift]
      constructor
      · rintro ⟨hv, hw⟩ k (hk | ⟨j, hj, rfl⟩)
        · rw [if_pos hk, dif_pos hk]
          rw [Set.mem_ofPred_eq] at hv
          simp [← hv, restr]
        · rw [if_neg (by omega), Nat.add_sub_cancel_left]
          exact hw j hj
      · intro h
        refine ⟨?_, ?_⟩
        · funext i
          have := h i (Or.inl i.isLt)
          rw [if_pos i.isLt, dif_pos i.isLt] at this
          simpa [restr] using this
        · intro j hj
          have := h (t + j) (Or.inr ⟨j, hj, rfl⟩)
          rw [if_neg (by omega), Nat.add_sub_cancel_left] at this
          exact this
    rw [Measure.restrict_apply (measurable_shift t (MeasurableSet.pi s.countable_toSet fun _ _ => hu _)),
      Set.inter_comm, hpre, μ, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    rw [Finset.prod_union (hdisj s)]
    have h1 : ∏ k ∈ Finset.range t, ProbabilityTheory.cond Measure.count Erdos1165.steps
        (if k < t then {if h : k < t then v ⟨k, h⟩ else 0} else u (k - t)) =
        μ {w | restr t w = v} := by
      have hsetv : {w | restr t w = v} = restr t ⁻¹' {v} := rfl
      rw [hsetv, map_restr_aux2, μ, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_pos hk]
    have h2 : ∏ k ∈ s.image (t + ·), ProbabilityTheory.cond Measure.count Erdos1165.steps
        (if k < t then {if h : k < t then v ⟨k, h⟩ else 0} else u (k - t)) =
        ∏ i ∈ s, ProbabilityTheory.cond Measure.count Erdos1165.steps (u i) := by
      rw [Finset.prod_image (fun a _ b _ h => by omega)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [h1, h2]
    rfl
  have hmap : (ν.map (shift t)) = μ {w | restr t w = v} • μ := by
    by_cases hc : μ {w | restr t w = v} = 0
    · rw [hc, zero_smul]
      ext E hE
      rw [Measure.map_apply (measurable_shift t) hE]
      have : ν (shift t ⁻¹' E) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      have huniv : ν Set.univ = 0 := by
        simp [ν, Measure.restrict_apply, hc]
      exact le_antisymm (this.trans_eq huniv) bot_le
    · have hne_top : μ {w | restr t w = v} ≠ ∞ := measure_ne_top μ _
      let c := μ {w | restr t w = v}
      have hinv : (c⁻¹ • (ν.map (shift t))) = μ := by
        unfold μ
        apply Measure.eq_infinitePi
        intro s u hu
        rw [Measure.smul_apply, Measure.map_apply (measurable_shift t)
          (MeasurableSet.pi s.countable_toSet fun _ _ => hu _), smul_eq_mul, hbox s u hu]
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc hne_top, one_mul]
      calc ν.map (shift t)
          = c • (c⁻¹ • (ν.map (shift t))) := by
              rw [smul_smul, ENNReal.mul_inv_cancel hc hne_top, one_smul]
        _ = c • μ := by rw [hinv]
  have heq : μ ({w | restr t w = v} ∩ shift t ⁻¹' B) = (ν.map (shift t)) B := by
    rw [Measure.map_apply (measurable_shift t) hB, Measure.restrict_apply (measurable_shift t hB),
      Set.inter_comm]
  rw [heq, hmap, Measure.smul_apply, smul_eq_mul]

private theorem measure_cyl_inter_shift (t : ℕ) (P : (Fin t → ℤ × ℤ) → Prop)
    {B : Set Path} (hB : MeasurableSet B) :
    μ ({w | P (restr t w)} ∩ shift t ⁻¹' B) = μ {w | P (restr t w)} * μ B := by
  classical
  let F : Finset (Fin t → ℤ × ℤ) := (walks t).filter P
  have hzero1 : μ ({w | P (restr t w) ∧ restr t w ∉ walks t} ∩ shift t ⁻¹' B) = 0 := by
    refine measure_mono_null ?_ (measure_not_walks t)
    intro w hw
    exact hw.1.2
  have hzero2 : μ {w | P (restr t w) ∧ restr t w ∉ walks t} = 0 :=
    measure_mono_null (fun w hw => hw.2) (measure_not_walks t)
  have hunion1 : {w | P (restr t w)} ∩ shift t ⁻¹' B =
      ({w | P (restr t w) ∧ restr t w ∉ walks t} ∩ shift t ⁻¹' B) ∪
        (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B)) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      F, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hb⟩
      by_cases hw : restr t w ∈ walks t
      · exact Or.inr ⟨restr t w, ⟨hw, hp⟩, rfl, hb⟩
      · exact Or.inl ⟨⟨hp, hw⟩, hb⟩
    · rintro (⟨⟨hp, _⟩, hb⟩ | ⟨v, ⟨_, hp⟩, rfl, hb⟩) <;> exact ⟨hp, hb⟩
  have hunion2 : {w | P (restr t w)} =
      {w | P (restr t w) ∧ restr t w ∉ walks t} ∪ (⋃ v ∈ F, {w | restr t w = v}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, F, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hw : restr t w ∈ walks t
      · exact Or.inr ⟨restr t w, ⟨hw, hp⟩, rfl⟩
      · exact Or.inl ⟨hp, hw⟩
    · rintro (⟨hp, _⟩ | ⟨v, ⟨_, hp⟩, rfl⟩) <;> exact hp
  have hd1 : (↑F : Set (Fin t → ℤ × ℤ)).PairwiseDisjoint
      (fun v => {w | restr t w = v} ∩ shift t ⁻¹' B) := by
    intro v1 _ v2 _ hne
    apply Set.disjoint_left.mpr
    intro w hw1 hw2
    exact hne (hw1.1.symm.trans hw2.1)
  have hd2 : (↑F : Set (Fin t → ℤ × ℤ)).PairwiseDisjoint (fun v => {w | restr t w = v}) := by
    intro v1 _ v2 _ hne
    apply Set.disjoint_left.mpr
    intro w hw1 hw2
    exact hne (hw1.symm.trans hw2)
  have hm1 : μ ({w | P (restr t w)} ∩ shift t ⁻¹' B) =
      ∑ v ∈ F, μ ({w | restr t w = v} ∩ shift t ⁻¹' B) := by
    rw [hunion1]
    have hle : μ (({w | P (restr t w) ∧ restr t w ∉ walks t} ∩ shift t ⁻¹' B) ∪
        (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B))) ≤
        μ (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B)) :=
      (measure_union_le _ _).trans (by rw [hzero1, zero_add])
    have hge : μ (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B)) ≤
        μ (({w | P (restr t w) ∧ restr t w ∉ walks t} ∩ shift t ⁻¹' B) ∪
          (⋃ v ∈ F, ({w | restr t w = v} ∩ shift t ⁻¹' B))) :=
      measure_mono Set.subset_union_right
    rw [le_antisymm hle hge,
      measure_biUnion_finset hd1 (fun v _ => (measurableSet_cyl t (· = v)).inter (measurable_shift t hB))]
  have hm2 : μ {w | P (restr t w)} = ∑ v ∈ F, μ {w | restr t w = v} := by
    rw [hunion2]
    have hle : μ ({w | P (restr t w) ∧ restr t w ∉ walks t} ∪ (⋃ v ∈ F, {w | restr t w = v})) ≤
        μ (⋃ v ∈ F, {w | restr t w = v}) :=
      (measure_union_le _ _).trans (by rw [hzero2, zero_add])
    have hge : μ (⋃ v ∈ F, {w | restr t w = v}) ≤
        μ ({w | P (restr t w) ∧ restr t w ∉ walks t} ∪ (⋃ v ∈ F, {w | restr t w = v})) :=
      measure_mono Set.subset_union_right
    rw [le_antisymm hle hge,
      measure_biUnion_finset hd2 (fun v _ => measurableSet_cyl t (· = v))]
  rw [hm1, hm2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => measure_restr_eq_inter_shift t v hB

private theorem measure_shift_preimage (t : ℕ) {B : Set Path} (hB : MeasurableSet B) :
    μ (shift t ⁻¹' B) = μ B := by
  have := isProb_μ
  have h := measure_cyl_inter_shift t (fun _ => True) hB
  simp only [Set.ofPred_true, Set.univ_inter, measure_univ, one_mul] at h
  exact h

/- Finite path combinatorics and exact return probabilities -/

private theorem card_walks (L : ℕ) : (walks L).card = 4 ^ L := by
  rw [walks, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

private theorem card_split (j t : ℕ) (P : (Fin j → ℤ × ℤ) → Prop) (Q : (Fin t → ℤ × ℤ) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((walks (j + t)).filter fun w => P (first j t w) ∧ Q (last j t w)).card =
      ((walks j).filter P).card * ((walks t).filter Q).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_nbij' (fun p => Fin.append p.1 p.2) (fun w => (first j t w, last j t w))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have hf : first j t (Fin.append p.1 p.2) = p.1 := by funext i; simp [first]
    have hl : last j t (Fin.append p.1 p.2) = p.2 := by funext i; simp [last]
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hf, hl]
    refine ⟨?_, h2, h4⟩
    rw [walks, Fintype.mem_piFinset] at h1 h3 ⊢
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using h1 a
    · simpa using h3 b
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq]
    rw [walks, Fintype.mem_piFinset] at h1
    refine ⟨⟨?_, h2⟩, ?_, h3⟩
    · rw [walks, Fintype.mem_piFinset]; intro i; exact h1 _
    · rw [walks, Fintype.mem_piFinset]; intro i; exact h1 _
  · intro p _
    exact Prod.ext (funext fun i => by simp [first]) (funext fun i => by simp [last])
  · intro w _
    exact Fin.append_castAdd_natAdd

private theorem pos_first (j t : ℕ) (w : Fin (j + t) → ℤ × ℤ) (k : ℕ) (hk : k ≤ j) :
    pos w k = pos (first j t w) k := by
  unfold pos first
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  have h0 : ∑ i : Fin t, (if ((Fin.natAdd j i : Fin (j + t)) : ℕ) < k then w (Fin.natAdd j i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    simp only [Fin.val_natAdd]
    omega
  rw [h0, add_zero]
  rfl

private theorem pos_last (j t : ℕ) (w : Fin (j + t) → ℤ × ℤ) (k : ℕ) :
    pos w (j + k) = pos (first j t w) j + pos (last j t w) k := by
  unfold pos first last
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos, if_pos i.isLt]
    simp only [Fin.val_castAdd]
    omega
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_natAdd]
    by_cases h : (i : ℕ) < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

private theorem pos_restr (L k : ℕ) (hk : k ≤ L) (s : Path) :
    Erdos1165.position coord k s = pos (restr L s) k := by
  unfold Erdos1165.position pos restr coord
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < k then s i else 0) L,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

private theorem card_E (L j : ℕ) (hj : j ≤ L) : (E L j).card = Z j * N (L - j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  have hE : E (j + t) j = (walks (j + t)).filter fun w : Fin (j + t) → ℤ × ℤ =>
      pos (first j t w) j = 0 ∧
        ∀ k ∈ Finset.Icc (1 : ℕ) t, pos (last j t w) k ≠ (0 : ℤ × ℤ) := by
    unfold E
    refine Finset.filter_congr fun w _ => ?_
    rw [pos_first j t w j le_rfl]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun k hk => ?_⟩
      have hk' := Finset.mem_Icc.mp hk
      have := h (j + k) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      rwa [pos_last, h0, zero_add] at this
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun k hk => ?_⟩
      have hk' := Finset.mem_Ioc.mp hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk'.1
      have := h (k' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show j + k' + 1 = j + (k' + 1) by omega, pos_last, h0, zero_add]
      exact this
  rw [hE, card_split j t (fun u => pos u j = 0)
    (fun v => ∀ k ∈ Finset.Icc (1 : ℕ) t, pos v k ≠ (0 : ℤ × ℤ))]
  rfl

private theorem E_disj (L : ℕ) : ((Finset.range (L + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (E L) := by
  have key : ∀ j j', j < j' → j' ≤ L → Disjoint (E L j) (E L j') := by
    intro j j' hjj' hj'
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [E, Finset.mem_filter] at hw hw'
    exact hw.2.2 j' (Finset.mem_Ioc.mpr ⟨hjj', hj'⟩) hw'.2.1
  intro j hj j' hj' hne
  simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key j j' h (by omega)
  · exact (key j' j h (by omega)).symm

private theorem sum_ZN_eq (L : ℕ) : ∑ j ∈ Finset.range (L + 1), Z j * N (L - j) = 4 ^ L := by
  have h1 : ∑ j ∈ Finset.range (L + 1), Z j * N (L - j) =
      ∑ j ∈ Finset.range (L + 1), (E L j).card := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [card_E L j (by simpa [Nat.lt_succ_iff] using hj)]
  rw [h1, ← Finset.card_biUnion (E_disj L), ← card_walks L]
  congr 1
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_range, E, Finset.mem_filter]
  constructor
  · rintro ⟨j, _, hw, _, _⟩
    exact hw
  · intro hw
    let S := (Finset.range (L + 1)).filter (fun k => pos w k = 0)
    have h0 : 0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ L), by simp [pos]⟩
    let j := S.max' ⟨0, h0⟩
    have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj_mem
    refine ⟨j, hj_mem.1, hw, hj_mem.2, fun k hk hpk => ?_⟩
    have hk' := Finset.mem_Ioc.mp hk
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpk⟩
    have hle : k ≤ j := Finset.le_max' S k hkS
    omega

private theorem sum_ZN_le (L : ℕ) : ∑ j ∈ Finset.range (L + 1), Z j * N (L - j) ≤ 4 ^ L :=
  (sum_ZN_eq L).le

private theorem N_succ_le (t : ℕ) : N (t + 1) ≤ 4 * N t := by
  have h := card_split t 1 (fun u => ∀ k ∈ Finset.Icc (1 : ℕ) t, pos u k ≠ (0 : ℤ × ℤ))
    (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), card_walks] at h
  have h4 : N t * 4 ^ 1 = 4 * N t := by ring
  rw [← h4]
  refine le_trans ?_ (le_of_eq h)
  unfold N
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_filter] at hw ⊢
  refine ⟨hw.1, fun k hk => ?_, trivial⟩
  have hk' := Finset.mem_Icc.mp hk
  rw [← pos_first t 1 w k hk'.2]
  exact hw.2 k (Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩)

private theorem r_anti : Antitone fun m : ℕ => (N m : ℝ) / 4 ^ m := by
  refine antitone_nat_of_succ_le fun m => ?_
  have h : (N (m + 1) : ℝ) ≤ 4 * N m := by exact_mod_cast N_succ_le m
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) m]

private def decouplePhi (L : ℕ) (p : Finset (Fin L) × Finset (Fin L)) : Fin L → ℤ × ℤ :=
  fun i => if i ∈ p.1 then (if i ∈ p.2 then (1, 0) else (0, 1))
    else (if i ∈ p.2 then (0, -1) else (-1, 0))

private def decouplePsi (L : ℕ) (w : Fin L → ℤ × ℤ) : Finset (Fin L) × Finset (Fin L) :=
  (Finset.univ.filter fun i => (w i).1 + (w i).2 = 1,
   Finset.univ.filter fun i => (w i).1 - (w i).2 = 1)

private theorem decouple_mem_walks (L : ℕ) (p : Finset (Fin L) × Finset (Fin L)) :
    decouplePhi L p ∈ walks L := by
  rw [walks, Fintype.mem_piFinset]
  intro i
  unfold decouplePhi
  simp only [stepsF, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp

private theorem decouple_left_inv (L : ℕ) (p : Finset (Fin L) × Finset (Fin L)) :
    decouplePsi L (decouplePhi L p) = p := by
  ext i <;>
    (simp only [decouplePsi, Finset.mem_filter, Finset.mem_univ, true_and];
      dsimp only [decouplePhi];
      by_cases h1 : i ∈ p.1 <;> by_cases h2 : i ∈ p.2 <;> simp [h1, h2])

private theorem decouple_right_inv (L : ℕ) {w : Fin L → ℤ × ℤ} (hw : w ∈ walks L) :
    decouplePhi L (decouplePsi L w) = w := by
  rw [walks, Fintype.mem_piFinset] at hw
  funext i
  have hi := hw i
  simp only [stepsF, Finset.mem_insert, Finset.mem_singleton] at hi
  simp only [decouplePhi, decouplePsi, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hi with h | h | h | h <;> rw [h] <;> simp

private theorem decouple_pos_zero_iff (L : ℕ) (p : Finset (Fin L) × Finset (Fin L)) :
    pos (decouplePhi L p) L = 0 ↔ 2 * p.1.card = L ∧ 2 * p.2.card = L := by
  have hp : pos (decouplePhi L p) L = ∑ i : Fin L, decouplePhi L p i := by
    unfold pos
    congr 1
    rw [Finset.filter_true_of_mem]
    intro i _
    exact i.2
  have sum_bool : ∀ (A : Finset (Fin L)),
      ∑ i : Fin L, (if i ∈ A then (1 : ℤ) else -1) = 2 * (A.card : ℤ) - L := by
    intro A
    have h1 : ∀ i : Fin L, (if i ∈ A then (1 : ℤ) else -1) = 2 * (if i ∈ A then (1 : ℤ) else 0) - 1 := by
      intro i; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  have f1 : ∑ i : Fin L, (decouplePhi L p i).1 + ∑ i : Fin L, (decouplePhi L p i).2 =
      2 * (p.1.card : ℤ) - L := by
    rw [← sum_bool p.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold decouplePhi
    split_ifs <;> simp
  have f2 : ∑ i : Fin L, (decouplePhi L p i).1 - ∑ i : Fin L, (decouplePhi L p i).2 =
      2 * (p.2.card : ℤ) - L := by
    rw [← sum_bool p.2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold decouplePhi
    split_ifs <;> simp
  rw [hp]
  constructor
  · intro h0
    have hfst : ∑ i : Fin L, (decouplePhi L p i).1 = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst h0
    have hsnd : ∑ i : Fin L, (decouplePhi L p i).2 = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd h0
    rw [hfst, hsnd] at f1 f2
    omega
  · rintro ⟨h1, h2⟩
    have h1z : (2 * (p.1.card : ℤ) - L) = 0 := by omega
    have h2z : (2 * (p.2.card : ℤ) - L) = 0 := by omega
    rw [h1z] at f1
    rw [h2z] at f2
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.fst_zero]; omega
    · simp only [Prod.snd_sum, Prod.snd_zero]; omega

private theorem Z_odd (n : ℕ) : Z (2 * n + 1) = 0 := by
  unfold Z
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hpos
  have hw' := decouple_right_inv (2 * n + 1) hw
  rw [← hw', decouple_pos_zero_iff] at hpos
  omega

private theorem Z_even (n : ℕ) : Z (2 * n) = n.centralBinom ^ 2 := by
  let S : Finset (Finset (Fin (2 * n))) := (Finset.univ : Finset (Fin (2 * n))).powersetCard n
  have hSc : S.card = n.centralBinom := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.centralBinom_eq_two_mul_choose]
  have hc : (S ×ˢ S).card = n.centralBinom ^ 2 := by
    rw [Finset.card_product, hSc, sq]
  rw [← hc]
  unfold Z
  refine Finset.card_nbij' (decouplePsi (2 * n)) (decouplePhi (2 * n)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw
    have hw' := decouple_right_inv (2 * n) hw.1
    have hpos := hw.2
    rw [← hw', decouple_pos_zero_iff] at hpos
    simp only [Finset.mem_coe, Finset.mem_product, S, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, S, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨decouple_mem_walks (2 * n) p, ?_⟩
    rw [decouple_pos_zero_iff]
    omega
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw
    exact decouple_right_inv (2 * n) hw.1
  · intro p _
    exact decouple_left_inv (2 * n) p

private theorem central_ge (n : ℕ) (hn : 1 ≤ n) : 16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have key : (n + 1) * 16 ^ (n + 1) ≤ (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) := by
      have e : (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) =
          4 * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
      rw [e, hrec, pow_succ]
      nlinarith [ih, Nat.zero_le (n.centralBinom ^ 2)]
    exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos n)

private theorem central_le (n : ℕ) : (2 * n + 1) * n.centralBinom ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have hkey : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      have e1 : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2) =
          (2 * n + 3) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
      rw [e1, hrec]
      have e2 : (2 * n + 3) * (2 * (2 * n + 1) * n.centralBinom) ^ 2 =
          (4 * (2 * n + 1) * (2 * n + 3)) * ((2 * n + 1) * n.centralBinom ^ 2) := by ring
      rw [e2, pow_succ]
      have hpoly : 4 * (2 * n + 1) * (2 * n + 3) ≤ 16 * (n + 1) ^ 2 := by nlinarith
      calc (4 * (2 * n + 1) * (2 * n + 3)) * ((2 * n + 1) * n.centralBinom ^ 2)
          ≤ (16 * (n + 1) ^ 2) * 16 ^ n := Nat.mul_le_mul hpoly ih
        _ = (n + 1) ^ 2 * (16 ^ n * 16) := by ring
    exact Nat.le_of_mul_le_mul_left hkey (by positivity)

private theorem Z_even_div_le (k : ℕ) : (Z (2 * k) : ℝ) / 4 ^ (2 * k) ≤ 1 / (2 * (k : ℝ) + 1) := by
  rw [Z_even]
  have h1 : ((2 * k + 1 : ℕ) : ℝ) * (k.centralBinom : ℝ) ^ 2 ≤ (16 : ℝ) ^ k := by
    exact_mod_cast central_le k
  have h4 : (4 : ℝ) ^ (2 * k) = 16 ^ k := by rw [pow_mul]; norm_num
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at h1 ⊢
  linarith

private theorem partial_ge_aux1 (n : ℕ) :
    (1 : ℝ) / (4 * ((n : ℝ) + 1)) ≤ (Z (2 * (n + 1)) : ℝ) / 4 ^ (2 * (n + 1)) := by
  have h1 : (16 : ℝ) ^ (n + 1) ≤ 4 * ((n + 1 : ℕ) : ℝ) * ((n + 1).centralBinom : ℝ) ^ 2 := by
    exact_mod_cast central_ge (n + 1) (by omega)
  have h2 : ((n + 1).centralBinom : ℝ) ^ 2 ≤ (Z (2 * (n + 1)) : ℝ) := by
    exact_mod_cast (by rw [Z_even] : (n + 1).centralBinom ^ 2 ≤ Z (2 * (n + 1)))
  have h4 : (4 : ℝ) ^ (2 * (n + 1)) = 16 ^ (n + 1) := by
    rw [pow_mul]; norm_num
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at h1
  have h5 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by positivity
  calc (1 : ℝ) * 16 ^ (n + 1) ≤ 4 * ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) ^ 2 := by linarith
    _ ≤ 4 * ((n : ℝ) + 1) * (Z (2 * (n + 1)) : ℝ) := mul_le_mul_of_nonneg_left h2 h5
    _ = (Z (2 * (n + 1)) : ℝ) * (4 * ((n : ℝ) + 1)) := by ring

private theorem partial_ge (m : ℕ) :
    ∑ n ∈ Finset.range m, (1 : ℝ) / (4 * ((n : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range (2 * m + 1), (Z j : ℝ) / 4 ^ j := by
  calc ∑ n ∈ Finset.range m, (1 : ℝ) / (4 * ((n : ℝ) + 1))
      ≤ ∑ n ∈ Finset.range m, (Z (2 * (n + 1)) : ℝ) / 4 ^ (2 * (n + 1)) :=
        Finset.sum_le_sum fun n _ => partial_ge_aux1 n
    _ = ∑ j ∈ (Finset.range m).image (fun n : ℕ => 2 * (n + 1)), (Z j : ℝ) / 4 ^ j := by
        rw [Finset.sum_image]
        intro a _ b _ h
        simp only at h
        omega
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1), (Z j : ℝ) / 4 ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
          obtain ⟨n, hn, rfl⟩ := hj
          omega
        · intro j _ _
          positivity

private theorem r_mul_le (L : ℕ) :
    (N L : ℝ) / 4 ^ L * ∑ j ∈ Finset.range (L + 1), (Z j : ℝ) / 4 ^ j ≤ 1 := by
  have key : ∀ j ∈ Finset.range (L + 1),
      (N L : ℝ) / 4 ^ L * ((Z j : ℝ) / 4 ^ j) ≤ ((Z j * N (L - j) : ℕ) : ℝ) / 4 ^ L := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := r_anti (Nat.sub_le L j)
    have h2 : (0 : ℝ) ≤ (Z j : ℝ) / 4 ^ j := by positivity
    have h3 : (4 : ℝ) ^ L = 4 ^ (L - j) * 4 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjL]
    calc (N L : ℝ) / 4 ^ L * ((Z j : ℝ) / 4 ^ j)
        ≤ (N (L - j) : ℝ) / 4 ^ (L - j) * ((Z j : ℝ) / 4 ^ j) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ((Z j * N (L - j) : ℕ) : ℝ) / 4 ^ L := by
          rw [h3, Nat.cast_mul]
          field_simp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h5 : (((∑ j ∈ Finset.range (L + 1), Z j * N (L - j) : ℕ)) : ℝ) ≤ 4 ^ L := by
    exact_mod_cast sum_ZN_le L
  exact (div_le_one (by positivity)).mpr h5

private theorem no_return_dyadic (a : ℕ) :
    ((N (2 * 2 ^ a) : ℝ) / 4 ^ (2 * 2 ^ a)) * (a : ℝ) ≤ 8 := by
  let n : ℕ := 2 ^ a
  let R := (N (2 * n) : ℝ) / 4 ^ (2 * n)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have log_le := log_add_one_le_harmonic n
  have hlog : (a : ℝ) * Real.log 2 ≤ (harmonic n : ℝ) := by
    rw [← Real.log_pow]
    apply le_trans _ log_le
    apply Real.log_le_log (by positivity)
    simp [n]
  have harm : (harmonic n : ℝ) / 4 = ∑ k ∈ Finset.range n, (1 : ℝ) / (4 * ((k : ℝ) + 1)) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add_one,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    field_simp
  have HG : (a : ℝ) / 8 ≤ ∑ j ∈ Finset.range (2 * n + 1), (Z j : ℝ) / 4 ^ j := by
    apply le_trans _ (partial_ge n)
    rw [← harm]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg a)
    linarith
  have hb := mul_le_mul_of_nonneg_left HG hR
  have hc : R * (∑ j ∈ Finset.range (2 * n + 1), (Z j : ℝ) / 4 ^ j) ≤ 1 := r_mul_le _
  change R * a ≤ 8
  linarith

private theorem harmonic_two_pow_le (m : ℕ) : (harmonic (2 ^ m) : ℝ) ≤ m + 1 := by
  induction m with
  | zero => norm_num [harmonic]
  | succ m ih =>
    have hsplit : harmonic (2 ^ (m + 1)) = harmonic (2 ^ m) +
        ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℚ) / (k + 1) := by
      simp only [harmonic]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [one_div]
    have hcast : (harmonic (2 ^ (m + 1)) : ℝ) = (harmonic (2 ^ m) : ℝ) +
        ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [hsplit]
      push_cast
      rfl
    have hterm : ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      have hle : ∀ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
          (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / (2 ^ m : ℝ) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hkm : (2 ^ m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ^ m ≤ k + 1)
        exact one_div_le_one_div_of_le (by positivity) hkm
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by
        rw [pow_succ]; omega, nsmul_eq_mul, mul_one_div]
      push_cast
      rw [div_self (by positivity)]
    rw [hcast]
    push_cast
    linarith

private theorem sum_Z_tail_le (s : ℕ) :
    ∑ j ∈ Finset.Ioc s (2 * s), (Z j : ℝ) / 4 ^ j ≤ 1 / 2 := by
  have hsub : ∑ j ∈ Finset.Ioc s (2 * s), (Z j : ℝ) / 4 ^ j ≤
      ∑ k ∈ Finset.Ioc (s / 2) s, (Z (2 * k) : ℝ) / 4 ^ (2 * k) := by
    have himg : ∑ k ∈ Finset.Ioc (s / 2) s, (Z (2 * k) : ℝ) / 4 ^ (2 * k) =
        ∑ j ∈ (Finset.Ioc (s / 2) s).image (2 * ·), (Z j : ℝ) / 4 ^ j := by
      rw [Finset.sum_image]
      intro a _ b _ h; simp only at h; omega
    rw [himg]
    have hsplit : Finset.Ioc s (2 * s) =
        (Finset.Ioc s (2 * s)).filter Even ∪ (Finset.Ioc s (2 * s)).filter (fun j => ¬ Even j) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hodd : ∑ j ∈ (Finset.Ioc s (2 * s)).filter (fun j => ¬ Even j), (Z j : ℝ) / 4 ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_filter] at hj
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hj.2
      rw [Z_odd, Nat.cast_zero, zero_div]
    rw [hodd, add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ioc] at hj
    obtain ⟨k, rfl⟩ := hj.2
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by ring⟩
  refine hsub.trans ?_
  have hle : ∀ k ∈ Finset.Ioc (s / 2) s,
      (Z (2 * k) : ℝ) / 4 ^ (2 * k) ≤ 1 / ((s : ℝ) + 2) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    refine (Z_even_div_le k).trans ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast (by omega : s + 2 ≤ 2 * k + 1)
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : (s - s / 2) * 2 ≤ 1 * (s + 2) := by omega
  exact_mod_cast hnum

private theorem N_dyadic_lower (K : ℕ) :
    1 / (2 * ((K : ℝ) + 2)) ≤ (N (2 ^ K) : ℝ) / 4 ^ (2 ^ K) := by
  let s : ℕ := 2 ^ K
  have hs_pos : 0 < s := by positivity
  have hsum1 : ∑ j ∈ Finset.range (2 * s + 1),
      ((Z j : ℝ) / 4 ^ j) * ((N (2 * s - j) : ℝ) / 4 ^ (2 * s - j)) = 1 := by
    have key : ∀ j ∈ Finset.range (2 * s + 1),
        ((Z j : ℝ) / 4 ^ j) * ((N (2 * s - j) : ℝ) / 4 ^ (2 * s - j)) =
          ((Z j * N (2 * s - j) : ℕ) : ℝ) / 4 ^ (2 * s) := by
      intro j hj
      have hjL : j ≤ 2 * s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h4 : (4 : ℝ) ^ (2 * s) = 4 ^ j * 4 ^ (2 * s - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjL]
      rw [h4, Nat.cast_mul]
      field_simp
    rw [Finset.sum_congr rfl key, ← Finset.sum_div, ← Nat.cast_sum, sum_ZN_eq,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  have hsplit : Finset.range (2 * s + 1) = Finset.range (s + 1) ∪ Finset.Ioc s (2 * s) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ioc s (2 * s)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hsum1
  have hleft : ∑ j ∈ Finset.range (s + 1),
      ((Z j : ℝ) / 4 ^ j) * ((N (2 * s - j) : ℝ) / 4 ^ (2 * s - j)) ≤
      ((N s : ℝ) / 4 ^ s) * ∑ j ∈ Finset.range (s + 1), (Z j : ℝ) / 4 ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjL : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hanti := r_anti (show s ≤ 2 * s - j by omega)
    rw [mul_comm ((N s : ℝ) / 4 ^ s)]
    exact mul_le_mul_of_nonneg_left hanti (by positivity)
  have hright : ∑ j ∈ Finset.Ioc s (2 * s),
      ((Z j : ℝ) / 4 ^ j) * ((N (2 * s - j) : ℝ) / 4 ^ (2 * s - j)) ≤ 1 / 2 := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_Z_tail_le s)
    have hN1 : (N (2 * s - j) : ℝ) / 4 ^ (2 * s - j) ≤ 1 := by
      have : N (2 * s - j) ≤ 4 ^ (2 * s - j) := by
        rw [← card_walks]; exact Finset.card_filter_le _ _
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
    exact mul_le_of_le_one_right (by positivity) hN1
  have hZsum : ∑ j ∈ Finset.range (s + 1), (Z j : ℝ) / 4 ^ j ≤ (K : ℝ) + 2 := by
    have hsub : ∑ j ∈ Finset.range (s + 1), (Z j : ℝ) / 4 ^ j ≤
        ∑ k ∈ Finset.range (s + 1), (Z (2 * k) : ℝ) / 4 ^ (2 * k) := by
      have himg : ∑ k ∈ Finset.range (s + 1), (Z (2 * k) : ℝ) / 4 ^ (2 * k) =
          ∑ j ∈ (Finset.range (s + 1)).image (2 * ·), (Z j : ℝ) / 4 ^ j := by
        rw [Finset.sum_image]
        intro a _ b _ h; simp only at h; omega
      rw [himg]
      have hsp : Finset.range (s + 1) =
          (Finset.range (s + 1)).filter Even ∪ (Finset.range (s + 1)).filter (fun j => ¬ Even j) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      conv_lhs => rw [hsp]
      rw [Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      have hodd : ∑ j ∈ (Finset.range (s + 1)).filter (fun j => ¬ Even j), (Z j : ℝ) / 4 ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_filter] at hj
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hj.2
        rw [Z_odd, Nat.cast_zero, zero_div]
      rw [hodd, add_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨k, rfl⟩ := hj.2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by ring⟩
    refine hsub.trans ?_
    rw [Finset.sum_range_succ']
    have hZ0 : (Z (2 * 0) : ℝ) / 4 ^ (2 * 0) = 1 := by
      rw [show (2 * 0 : ℕ) = 0 from rfl, pow_zero, div_one, Nat.cast_eq_one,
        show (0 : ℕ) = 2 * 0 from rfl, Z_even]
      decide
    rw [hZ0]
    have htail : ∑ k ∈ Finset.range s, (Z (2 * (k + 1)) : ℝ) / 4 ^ (2 * (k + 1)) ≤
        (harmonic s : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add_one]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [inv_eq_one_div]
      refine (Z_even_div_le (k + 1)).trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith
    have hhm : (harmonic s : ℝ) ≤ (K : ℝ) + 1 := harmonic_two_pow_le K
    linarith
  have hprod : 1 / 2 ≤ ((N s : ℝ) / 4 ^ s) * ((K : ℝ) + 2) := by
    have hNnn : (0 : ℝ) ≤ (N s : ℝ) / 4 ^ s := by positivity
    have h1 : 1 / 2 ≤ ((N s : ℝ) / 4 ^ s) * ∑ j ∈ Finset.range (s + 1), (Z j : ℝ) / 4 ^ j := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hZsum hNnn)
  rw [div_le_iff₀ (by positivity)]
  linarith

/- Dyadic local-time tail bound from R1.H2.R1.H1 -/

private def visits (x : ℕ → ℤ × ℤ) (j : ℕ) : ℕ := ((Finset.range j).filter (fun k => x k = 0)).card

private theorem visits_mono (x : ℕ → ℤ × ℤ) : Monotone (visits x) :=
  fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private theorem visits_lt {x : ℕ → ℤ × ℤ} {j k : ℕ} (h : j < k) (hx : x j = 0) :
    visits x j < visits x k := by
  have hs : visits x (j + 1) = visits x j + 1 := by
    simp [visits, Finset.range_add_one, Finset.filter_insert, hx]
  have := visits_mono x (show j + 1 ≤ k from h)
  omega

private theorem long_gap (x : ℕ → ℤ × ℤ) (h0 : x 0 = 0) {m t H : ℕ}
    (hH : m * t ≤ H) (hM : visits x (H + 1) ≤ m) :
    ∃ i ∈ Finset.range m, ∃ j ∈ Finset.range (H + 1), visits x j = i ∧ x j = 0 ∧
      ∀ k ∈ Finset.Icc 1 t, x (j + k) ≠ 0 := by
  by_contra! h
  have reach : ∀ i ≤ m, ∃ j ≤ i * t, x j = 0 ∧ i ≤ visits x j := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, by simp, h0, Nat.zero_le _⟩
    | succ i ih =>
      intro hi
      obtain ⟨j, hj, hz, hn⟩ := ih (by omega)
      have jH : j ≤ H := hj.trans ((Nat.mul_le_mul_right t (by omega : i ≤ m)).trans hH)
      have count := visits_lt (show j < H + 1 by omega) hz
      obtain ⟨k, hk, ret⟩ := h (visits x j) (Finset.mem_range.mpr (by omega)) j
        (Finset.mem_range.mpr (by omega)) rfl hz
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      exact ⟨j + k, by rw [Nat.succ_mul]; omega, ret,
        Nat.succ_le_of_lt (hn.trans_lt (visits_lt (by omega) hz))⟩
  obtain ⟨j, hj, hz, hn⟩ := reach m le_rfl
  have := visits_lt (show j < H + 1 by omega) hz
  omega

private def visitEvent (i j : ℕ) : Set Path :=
  {s | visits (fun k => Erdos1165.position coord k s) j = i ∧ Erdos1165.position coord j s = 0}

private def wordVisit (i j : ℕ) (w : Fin j → ℤ × ℤ) : Prop :=
  visits (pos w) j = i ∧ pos w j = 0

private theorem visit_prefix (i j : ℕ) (s : Path) :
    s ∈ visitEvent i j ↔ wordVisit i j (restr j s) := by
  have h : visits (fun k => Erdos1165.position coord k s) j = visits (pos (restr j s)) j := by
    unfold visits
    congr 1
    apply Finset.filter_congr
    intro k hk
    exact congrArg (· = 0) (pos_restr j k (Nat.le_of_lt (Finset.mem_range.mp hk)) s) |>.to_iff
  change (_ = i ∧ _ = 0) ↔ (_ = i ∧ _ = 0)
  rw [h, pos_restr j j le_rfl]

private def gap (j t : ℕ) : Set Path :=
  {s | ∀ k ∈ Finset.Icc 1 t, Erdos1165.position coord (j + k) s ≠ Erdos1165.position coord j s}

private theorem visit_measurable (i j : ℕ) : MeasurableSet (visitEvent i j) := by
  have h : visitEvent i j = restr j ⁻¹' {w | wordVisit i j w} := Set.ext (visit_prefix i j)
  rw [h]
  exact (measurable_restr j) MeasurableSet.of_discrete

private theorem gap_joint (i j t : ℕ) :
    μ (visitEvent i j ∩ gap j t) = μ (visitEvent i j) * ENNReal.ofReal ((N t : ℝ) / 4 ^ t) := by
  classical
  let P := wordVisit i j
  let Q := fun (w : Fin t → ℤ × ℤ) => ∀ k ∈ Finset.Icc 1 t, pos w k ≠ 0
  have eq₁ : visitEvent i j = {s : Path | P (restr j s)} := Set.ext (visit_prefix i j)
  have eq₂ : visitEvent i j ∩ gap j t =
      {s : Path | (fun w => P (first j t w) ∧ Q (last j t w)) (restr (j + t) s)} := by
    ext s
    change (s ∈ visitEvent i j ∧ _) ↔ (_ ∧ _)
    rw [visit_prefix]
    apply and_congr Iff.rfl
    apply forall_congr'; intro k
    apply forall_congr'; intro hk
    have hk' := Finset.mem_Icc.mp hk
    change Erdos1165.position coord (j + k) s ≠ Erdos1165.position coord j s ↔ _
    rw [pos_restr (j + t) (j + k) (by omega), pos_restr (j + t) j (by omega),
      pos_last, pos_first j t _ j le_rfl]
    simp
  rw [eq₂, eq₁, measure_cyl (j + t) (fun w => P (first j t w) ∧ Q (last j t w)),
    measure_cyl j P, card_split j t P Q]
  change (↑(_ * N t) : ℝ≥0∞) / 4 ^ (j + t) = _ * _
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), Nat.cast_mul, pow_add]
  norm_num only [ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv, ENNReal.mul_inv (a := (4 : ℝ≥0∞) ^ j) (b := (4 : ℝ≥0∞) ^ t)
    (Or.inl (pow_ne_zero _ (by norm_num))) (Or.inr (pow_ne_zero _ (by norm_num)))]
  ac_rfl

private theorem one_visit (i H : ℕ) : ∑ j ∈ Finset.range (H + 1), μ (visitEvent i j) ≤ 1 := by
  classical
  have := isProb_μ
  have hd : (↑(Finset.range (H + 1)) : Set ℕ).PairwiseDisjoint (visitEvent i) := by
    intro j _ k _ hne
    apply Set.disjoint_left.mpr
    rintro s ⟨hj, hz⟩ ⟨hk, hw⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have := visits_lt (x := fun l => Erdos1165.position coord l s) h hz
      omega
    · have := visits_lt (x := fun l => Erdos1165.position coord l s) h hw
      omega
  rw [← measure_biUnion_finset hd (fun j _ => visit_measurable i j)]
  exact prob_le_one

private theorem low_visits_le (m t H : ℕ) (ht : m * t ≤ H) :
    μ {s | Erdos1165.localTime coord H s (0, 0) ≤ m} ≤
      m * ENNReal.ofReal ((N t : ℝ) / 4 ^ t) := by
  classical
  let q := ENNReal.ofReal ((N t : ℝ) / 4 ^ t)
  let U (i : ℕ) := ⋃ j ∈ Finset.range (H + 1), visitEvent i j ∩ gap j t
  have each (i : ℕ) : μ (U i) ≤ q := calc
    μ (U i) ≤ ∑ j ∈ Finset.range (H + 1), μ (visitEvent i j ∩ gap j t) :=
      measure_biUnion_finset_le _ _
    _ = (∑ j ∈ Finset.range (H + 1), μ (visitEvent i j)) * q := by
      simp only [gap_joint, Finset.sum_mul, q]
    _ ≤ 1 * q := by gcongr; exact one_visit i H
    _ = q := one_mul _
  have sub : {s | Erdos1165.localTime coord H s (0, 0) ≤ m} ⊆ ⋃ i ∈ Finset.range m, U i := by
    intro s hs
    let x := fun k => Erdos1165.position coord k s
    have h0 : x 0 = 0 := by simp [x, Erdos1165.position]
    obtain ⟨i, hi, j, hj, r, hz, hgap⟩ := long_gap x h0 ht hs
    refine Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨j, hj, ⟨r, hz⟩, ?_⟩⟩
    intro k hk
    change x (j + k) ≠ x j
    rw [hz]
    exact hgap k hk
  calc
    _ ≤ _ := measure_mono sub
    _ ≤ ∑ i ∈ Finset.range m, μ (U i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range m, q := Finset.sum_le_sum fun i _ => each i
    _ = _ := by simp [q]

private theorem localTime_dyadic_tail {m : ℕ} (hm : 2 ≤ m) :
    μ {s | Erdos1165.localTime coord (2 ^ (m ^ 3)) s (0, 0) ≤ m} ≤
      ENNReal.ofReal (32 / (m : ℝ) ^ 2) := by
  let a := m ^ 3 / 2
  have hcube : 2 * m + 2 ≤ m ^ 3 := by
    nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul_right (m ^ 2) hm]
  have ha : a + (m + 1) ≤ m ^ 3 := by dsimp [a]; omega
  have ht : m * (2 * 2 ^ a) ≤ 2 ^ (m ^ 3) := calc
    m * (2 * 2 ^ a) ≤ 2 ^ m * (2 * 2 ^ a) :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)).le
    _ = 2 ^ (a + (m + 1)) := by rw [pow_add, pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ha
  have bound := low_visits_le m (2 * 2 ^ a) (2 ^ (m ^ 3)) ht
  refine bound.trans ?_
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  apply ENNReal.ofReal_le_ofReal
  have key := no_return_dyadic a
  let R := (N (2 * 2 ^ a) : ℝ) / 4 ^ (2 * 2 ^ a)
  change R * (a : ℝ) ≤ 8 at key
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hfour : m ^ 3 ≤ 4 * a := by dsimp [a]; omega
  have hfour' : (m : ℝ) ^ 3 ≤ 4 * (a : ℝ) := by exact_mod_cast hfour
  change (m : ℝ) * R ≤ 32 / (m : ℝ) ^ 2
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [key, mul_le_mul_of_nonneg_left hfour' hr]

/- Cylinder properties, exact returns, and block independence -/

private theorem position_congr {t : ℕ} {w₁ w₂ : Path} (h : restr t w₁ = restr t w₂)
    {k : ℕ} (hk : k ≤ t) :
    Erdos1165.position coord k w₁ = Erdos1165.position coord k w₂ := by
  rw [pos_restr t k hk w₁, pos_restr t k hk w₂, h]

private theorem localTime_congr {t : ℕ} {w₁ w₂ : Path} (h : restr t w₁ = restr t w₂)
    {k : ℕ} (hk : k ≤ t) (x : ℤ × ℤ) :
    Erdos1165.localTime coord k w₁ x = Erdos1165.localTime coord k w₂ x := by
  unfold Erdos1165.localTime
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  have hi' : i ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk
  rw [position_congr h hi']

private theorem peak_congr {t : ℕ} {w₁ w₂ : Path} (h : restr t w₁ = restr t w₂)
    {k : ℕ} (hk : k ≤ t) : peak k w₁ = peak k w₂ := by
  unfold peak
  refine Finset.sup_congr rfl fun i hi => ?_
  have hi' : i ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk
  rw [position_congr h hi', localTime_congr h hk]

private theorem favouriteSites_congr {t : ℕ} {w₁ w₂ : Path} (h : restr t w₁ = restr t w₂)
    {k : ℕ} (hk : k ≤ t) :
    Erdos1165.favouriteSites coord k w₁ = Erdos1165.favouriteSites coord k w₂ := by
  ext x
  simp only [Erdos1165.favouriteSites, Set.mem_ofPred_eq, localTime_congr h hk]

private def extPath {t : ℕ} (v : Fin t → ℤ × ℤ) : Path :=
  fun i => if h : i < t then v ⟨i, h⟩ else 0

private theorem restr_extPath {t : ℕ} (v : Fin t → ℤ × ℤ) : restr t (extPath v) = v := by
  funext i
  simp [restr, extPath, i.isLt]

private theorem measurableSet_of_restr_congr (t : ℕ) (Q : Path → Prop)
    (hQ : ∀ w₁ w₂, restr t w₁ = restr t w₂ → (Q w₁ ↔ Q w₂)) :
    MeasurableSet {w | Q w} := by
  have heq : {w | Q w} = {w | Q (extPath (restr t w))} := by
    ext w
    exact hQ w (extPath (restr t w)) (restr_extPath (restr t w)).symm
  rw [heq]
  exact measurableSet_cyl t (fun v => Q (extPath v))

private theorem measure_inter_shift_of_restr_congr (t : ℕ) (Q : Path → Prop)
    (hQ : ∀ w₁ w₂, restr t w₁ = restr t w₂ → (Q w₁ ↔ Q w₂))
    {B : Set Path} (hB : MeasurableSet B) :
    μ ({w | Q w} ∩ shift t ⁻¹' B) = μ {w | Q w} * μ B := by
  have heq : {w | Q w} = {w | Q (extPath (restr t w))} := by
    ext w
    exact hQ w (extPath (restr t w)) (restr_extPath (restr t w)).symm
  rw [heq]
  exact measure_cyl_inter_shift t (fun v => Q (extPath v)) hB

private theorem restr_le_eq {t u : ℕ} (htu : t ≤ u) {w₁ w₂ : Path} (h : restr u w₁ = restr u w₂) :
    restr t w₁ = restr t w₂ := by
  funext i
  have hi : (i : ℕ) < u := lt_of_lt_of_le i.isLt htu
  have := congrFun h ⟨i.1, hi⟩
  simpa [restr] using this

private def exactReturn : ℕ → ℕ → Path → Prop
  | 0, t, _ => t = 0
  | m + 1, t, w => ∃ u < t, exactReturn m u w ∧
      Erdos1165.position coord t w = 0 ∧
      ∀ v ∈ Finset.Ioo u t, Erdos1165.position coord v w ≠ 0

private theorem exactReturn_pos_zero {m t : ℕ} {w : Path} (h : exactReturn m t w) :
    Erdos1165.position coord t w = 0 := by
  cases m with
  | zero =>
    subst h
    simp [Erdos1165.position]
  | succ m =>
    obtain ⟨_, _, _, h0, _⟩ := h
    exact h0

private theorem exactReturn_congr (m t : ℕ) (w₁ w₂ : Path) (h : restr t w₁ = restr t w₂) :
    exactReturn m t w₁ ↔ exactReturn m t w₂ := by
  induction m generalizing t with
  | zero => simp [exactReturn]
  | succ m ih =>
    constructor
    · rintro ⟨u, hut, hu, h0, hne⟩
      have hu' : restr u w₁ = restr u w₂ := restr_le_eq hut.le h
      refine ⟨u, hut, (ih u hu').mp hu, ?_, ?_⟩
      · rw [← position_congr h le_rfl]; exact h0
      · intro v hv
        rw [Finset.mem_Ioo] at hv
        rw [← position_congr h hv.2.le]
        exact hne v (Finset.mem_Ioo.mpr hv)
    · rintro ⟨u, hut, hu, h0, hne⟩
      have hu' : restr u w₁ = restr u w₂ := restr_le_eq hut.le h
      refine ⟨u, hut, (ih u hu').mpr hu, ?_, ?_⟩
      · rw [position_congr h le_rfl]; exact h0
      · intro v hv
        rw [Finset.mem_Ioo] at hv
        rw [position_congr h hv.2.le]
        exact hne v (Finset.mem_Ioo.mpr hv)

private theorem exactReturn_disj (m : ℕ) {t₁ t₂ : ℕ} {w : Path}
    (h1 : exactReturn m t₁ w) (h2 : exactReturn m t₂ w) : t₁ = t₂ := by
  induction m generalizing t₁ t₂ with
  | zero =>
    change t₁ = 0 at h1
    change t₂ = 0 at h2
    omega
  | succ m ih =>
    obtain ⟨u₁, hu₁, hm₁, hz₁, hne₁⟩ := h1
    obtain ⟨u₂, hu₂, hm₂, hz₂, hne₂⟩ := h2
    have hu : u₁ = u₂ := ih hm₁ hm₂
    subst hu
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hne₂ t₁ (Finset.mem_Ioo.mpr ⟨hu₁, hlt⟩) hz₁
    · exact hne₁ t₂ (Finset.mem_Ioo.mpr ⟨hu₂, hlt⟩) hz₂

private theorem localTime_mono {w : Path} {n m : ℕ} (hnm : n ≤ m) (x : ℤ × ℤ) :
    Erdos1165.localTime coord n w x ≤ Erdos1165.localTime coord m w x := by
  unfold Erdos1165.localTime
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hnm)))

private theorem localTime_zero (w : Path) : Erdos1165.localTime coord 0 w 0 = 1 := by
  unfold Erdos1165.localTime
  rw [show Finset.range (0 + 1) = {0} from rfl, Finset.filter_singleton,
    if_pos (Erdos1165.position_zero coord w), Finset.card_singleton]

private theorem localTime_succ_le {w : Path} (n : ℕ) (x : ℤ × ℤ) :
    Erdos1165.localTime coord (n + 1) w x ≤ Erdos1165.localTime coord n w x + 1 := by
  unfold Erdos1165.localTime
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_range, not_and]
    intro h
    omega
  · exact Nat.le_succ _

private theorem localTime_lt_of_lt_pos {w : Path} {u v : ℕ} (huv : u < v)
    (hv : Erdos1165.position coord v w = 0) :
    Erdos1165.localTime coord u w 0 < Erdos1165.localTime coord v w 0 := by
  unfold Erdos1165.localTime
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ huv.le)))]
  refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self v), hv⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, not_and]
  intro h
  omega

private theorem localTime_ge_exactReturn_aux (m H : ℕ) {w : Path}
    (h : m + 1 ≤ Erdos1165.localTime coord H w 0) :
    ∃ t ≤ H, exactReturn m t w ∧ Erdos1165.localTime coord t w 0 = m + 1 := by
  induction m generalizing H with
  | zero => exact ⟨0, Nat.zero_le H, rfl, localTime_zero w⟩
  | succ m ih =>
    let S := (Finset.range (H + 1)).filter fun t => m + 2 ≤ Erdos1165.localTime coord t w 0
    have hH : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self H), h⟩
    let t := S.min' ⟨H, hH⟩
    have ht_mem : t ∈ S := Finset.min'_mem S ⟨H, hH⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at ht_mem
    have ht_le_H : t ≤ H := Nat.lt_succ_iff.mp ht_mem.1
    have ht_ge : m + 2 ≤ Erdos1165.localTime coord t w 0 := ht_mem.2
    have h0_lt : Erdos1165.localTime coord 0 w 0 = 1 := localTime_zero w
    have ht_pos : 0 < t := by
      by_contra h0
      have htz : t = 0 := by omega
      rw [htz, h0_lt] at ht_ge
      omega
    have hpred_lt : Erdos1165.localTime coord (t - 1) w 0 < m + 2 := by
      by_contra hbad
      push Not at hbad
      have hmem : t - 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hbad⟩
      have hmin := Finset.min'_le S (t - 1) hmem
      omega
    have hstep := localTime_succ_le (w := w) (t - 1) 0
    rw [Nat.sub_add_cancel ht_pos] at hstep
    have hpred_eq : Erdos1165.localTime coord (t - 1) w 0 = m + 1 := by omega
    have ht_eq : Erdos1165.localTime coord t w 0 = m + 2 := by omega
    have ht_pos_zero : Erdos1165.position coord t w = 0 := by
      by_contra hnz
      have heq : Erdos1165.localTime coord t w 0 = Erdos1165.localTime coord (t - 1) w 0 := by
        unfold Erdos1165.localTime
        conv_lhs => rw [show t + 1 = (t - 1 + 1) + 1 by omega, Finset.range_add_one,
          Finset.filter_insert]
        rw [if_neg (by rw [Nat.sub_add_cancel ht_pos]; exact hnz)]
      omega
    obtain ⟨u, hu_le, hu_ret, hu_eq⟩ := ih (t - 1) (le_of_eq hpred_eq.symm)
    refine ⟨t, ht_le_H, ⟨u, by omega, hu_ret, ht_pos_zero, fun v hv hvz => ?_⟩, ht_eq⟩
    rw [Finset.mem_Ioo] at hv
    have hlt := localTime_lt_of_lt_pos hv.1 hvz
    have hle := localTime_mono (w := w) (show v ≤ t - 1 by omega) 0
    omega

private theorem localTime_ge_exactReturn {m H : ℕ} {w : Path}
    (h : m + 1 ≤ Erdos1165.localTime coord H w 0) : ∃ t ≤ H, exactReturn m t w :=
  let ⟨t, ht, hret, _⟩ := localTime_ge_exactReturn_aux m H h
  ⟨t, ht, hret⟩

private theorem exactReturn_le_localTime {m t H : ℕ} {w : Path}
    (h : exactReturn m t w) (ht : t ≤ H) : m + 1 ≤ Erdos1165.localTime coord H w 0 := by
  have h1 : m + 1 ≤ Erdos1165.localTime coord t w 0 := by
    induction m generalizing t with
    | zero =>
      change t = 0 at h
      subst h
      rw [localTime_zero]
    | succ m ih =>
      obtain ⟨u, hut, hu, h0, _⟩ := h
      have hlt := localTime_lt_of_lt_pos hut h0
      have hih := ih hu
      omega
  exact h1.trans (localTime_mono ht 0)

private theorem position_shift (t k : ℕ) (w : Path) :
    Erdos1165.position coord (t + k) w =
      Erdos1165.position coord t w + Erdos1165.position coord k (shift t w) := by
  unfold Erdos1165.position shift coord
  rw [Finset.sum_range_add]

private theorem measure_avoid_zero (H : ℕ) :
    μ {w | ∀ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w ≠ 0} =
      ENNReal.ofReal ((N H : ℝ) / 4 ^ H) := by
  classical
  have heq : {w : Path | ∀ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w ≠ 0} =
      {w : Path | (fun v : Fin H → ℤ × ℤ => ∀ k ∈ Finset.Icc 1 H, pos v k ≠ 0) (restr H w)} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    refine forall₂_congr fun k hk => ?_
    rw [pos_restr H k (Finset.mem_Icc.mp hk).2 w]
  rw [heq, measure_cyl H (fun v => ∀ k ∈ Finset.Icc 1 H, pos v k ≠ 0)]
  have hcard : ((walks H).filter (fun v : Fin H → ℤ × ℤ =>
      ∀ k ∈ Finset.Icc 1 H, pos v k ≠ 0)).card = N H := by
    unfold N
    convert rfl
  rw [hcard, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat]

private theorem measure_return_within (H : ℕ) :
    μ {w | ∃ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w = 0} =
      ENNReal.ofReal (1 - (N H : ℝ) / 4 ^ H) := by
  have := isProb_μ
  have hmeas : MeasurableSet {w : Path | ∀ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w ≠ 0} := by
    refine measurableSet_of_restr_congr H _ fun w₁ w₂ h => ?_
    refine forall₂_congr fun k hk => ?_
    rw [position_congr h (Finset.mem_Icc.mp hk).2]
  have hcompl : {w : Path | ∃ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w = 0} =
      {w : Path | ∀ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w ≠ 0}ᶜ := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    push Not
    rfl
  rw [hcompl, prob_compl_eq_one_sub hmeas, measure_avoid_zero H]
  have hle1 : (N H : ℝ) / 4 ^ H ≤ 1 := by
    have : N H ≤ 4 ^ H := by rw [← card_walks]; exact Finset.card_filter_le _ _
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (by positivity)]

private def returnSet (m H : ℕ) : Set Path :=
  ⋃ t ∈ Finset.range (H + 1), {w | exactReturn m t w}

private theorem returnSet_measurable (m H : ℕ) : MeasurableSet (returnSet m H) :=
  Finset.measurableSet_biUnion _ fun t _ => measurableSet_of_restr_congr t _ (exactReturn_congr m t)

private theorem return_prob_upper (m H : ℕ) :
    μ (returnSet m H) ≤ ENNReal.ofReal ((1 - (N H : ℝ) / 4 ^ H) ^ m) := by
  have hNle : (N H : ℝ) / 4 ^ H ≤ 1 := by
    have : N H ≤ 4 ^ H := by rw [← card_walks]; exact Finset.card_filter_le _ _
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
  have hnonneg : 0 ≤ 1 - (N H : ℝ) / 4 ^ H := by linarith
  let Ret := {w : Path | ∃ k ∈ Finset.Icc 1 H, Erdos1165.position coord k w = 0}
  have hRet_meas : MeasurableSet Ret := by
    refine measurableSet_of_restr_congr H _ fun w₁ w₂ h => ?_
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [position_congr h (Finset.mem_Icc.mp hk).2]
  induction m with
  | zero =>
    have := isProb_μ
    rw [pow_zero, ENNReal.ofReal_one]
    exact prob_le_one
  | succ m ih =>
    have hsub : returnSet (m + 1) H ⊆
        ⋃ u ∈ Finset.range (H + 1), ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) := by
      intro w hw
      simp only [returnSet, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq] at hw ⊢
      obtain ⟨t, ht, u, hut, hu, h0, _⟩ := hw
      refine ⟨u, by omega, hu, ?_⟩
      refine ⟨t - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hpos := position_shift u (t - u) w
      rw [Nat.add_sub_cancel' hut.le, exactReturn_pos_zero hu, zero_add] at hpos
      rw [← hpos, h0]
    have h1 : μ (returnSet (m + 1) H) ≤
        ∑ u ∈ Finset.range (H + 1), μ ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have h2 : ∑ u ∈ Finset.range (H + 1), μ ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) =
        (∑ u ∈ Finset.range (H + 1), μ {w | exactReturn m u w}) * μ Ret := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ =>
        measure_inter_shift_of_restr_congr u _ (exactReturn_congr m u) hRet_meas
    have hdisj : (↑(Finset.range (H + 1)) : Set ℕ).PairwiseDisjoint (fun u => {w | exactReturn m u w}) := by
      intro u₁ _ u₂ _ hne
      apply Set.disjoint_left.mpr
      intro w hw1 hw2
      exact hne (exactReturn_disj m hw1 hw2)
    have h3 : ∑ u ∈ Finset.range (H + 1), μ {w | exactReturn m u w} = μ (returnSet m H) := by
      rw [returnSet, measure_biUnion_finset hdisj fun u _ =>
        measurableSet_of_restr_congr u _ (exactReturn_congr m u)]
    rw [h2, h3, measure_return_within H] at h1
    refine h1.trans ?_
    calc μ (returnSet m H) * ENNReal.ofReal (1 - (N H : ℝ) / 4 ^ H)
        ≤ ENNReal.ofReal ((1 - (N H : ℝ) / 4 ^ H) ^ m) * ENNReal.ofReal (1 - (N H : ℝ) / 4 ^ H) :=
          mul_le_mul_of_nonneg_right ih bot_le
      _ = ENNReal.ofReal ((1 - (N H : ℝ) / 4 ^ H) ^ (m + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hnonneg m), pow_succ]

private theorem return_prob_lower (m s : ℕ) :
    ENNReal.ofReal ((1 - (N s : ℝ) / 4 ^ s) ^ m) ≤ μ (returnSet m (m * s)) := by
  have hNle : (N s : ℝ) / 4 ^ s ≤ 1 := by
    have : N s ≤ 4 ^ s := by rw [← card_walks]; exact Finset.card_filter_le _ _
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
  have hnonneg : 0 ≤ 1 - (N s : ℝ) / 4 ^ s := by linarith
  let Ret := {w : Path | ∃ k ∈ Finset.Icc 1 s, Erdos1165.position coord k w = 0}
  have hRet_meas : MeasurableSet Ret := by
    refine measurableSet_of_restr_congr s _ fun w₁ w₂ h => ?_
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [position_congr h (Finset.mem_Icc.mp hk).2]
  induction m with
  | zero =>
    have := isProb_μ
    rw [pow_zero, ENNReal.ofReal_one, Nat.zero_mul]
    have huniv : returnSet 0 0 = Set.univ := by
      ext w
      simp [returnSet, exactReturn]
    rw [huniv, measure_univ]
  | succ m ih =>
    have hsub : ⋃ u ∈ Finset.range (m * s + 1), ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) ⊆
        returnSet (m + 1) ((m + 1) * s) := by
      intro w hw
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_preimage] at hw
      obtain ⟨u, hu, hret_u, k, hk, hk0⟩ := hw
      let K := (Finset.Icc 1 s).filter fun j => Erdos1165.position coord j (shift u w) = 0
      have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hk, hk0⟩
      let k₀ := K.min' ⟨k, hkK⟩
      have hk₀_mem : k₀ ∈ K := Finset.min'_mem K ⟨k, hkK⟩
      simp only [K, Finset.mem_filter, Finset.mem_Icc] at hk₀_mem
      have ht_le : u + k₀ ≤ (m + 1) * s := by
        rw [Nat.succ_mul]
        omega
      simp only [returnSet, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨u + k₀, by omega, u, by omega, hret_u, ?_, ?_⟩
      · rw [position_shift, exactReturn_pos_zero hret_u, zero_add]
        exact hk₀_mem.2
      · intro v hv hv0
        rw [Finset.mem_Ioo] at hv
        have hv' : Erdos1165.position coord (v - u) (shift u w) = 0 := by
          have := position_shift u (v - u) w
          rw [Nat.add_sub_cancel' hv.1.le, exactReturn_pos_zero hret_u, zero_add] at this
          rw [← this, hv0]
        have hv_mem : v - u ∈ K := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hv'⟩
        have hmin := Finset.min'_le K (v - u) hv_mem
        omega
    have hdisj : (↑(Finset.range (m * s + 1)) : Set ℕ).PairwiseDisjoint
        (fun u => {w | exactReturn m u w} ∩ shift u ⁻¹' Ret) := by
      intro u₁ _ u₂ _ hne
      apply Set.disjoint_left.mpr
      intro w hw1 hw2
      exact hne (exactReturn_disj m hw1.1 hw2.1)
    have hmeas_piece : ∀ u ∈ Finset.range (m * s + 1),
        MeasurableSet ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) := fun u _ =>
      (measurableSet_of_restr_congr u _ (exactReturn_congr m u)).inter (measurable_shift u hRet_meas)
    have h1 : (∑ u ∈ Finset.range (m * s + 1), μ ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret)) ≤
        μ (returnSet (m + 1) ((m + 1) * s)) := by
      rw [← measure_biUnion_finset hdisj hmeas_piece]
      exact measure_mono hsub
    have h2 : ∑ u ∈ Finset.range (m * s + 1), μ ({w | exactReturn m u w} ∩ shift u ⁻¹' Ret) =
        (∑ u ∈ Finset.range (m * s + 1), μ {w | exactReturn m u w}) * μ Ret := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ =>
        measure_inter_shift_of_restr_congr u _ (exactReturn_congr m u) hRet_meas
    have hdisj0 : (↑(Finset.range (m * s + 1)) : Set ℕ).PairwiseDisjoint (fun u => {w | exactReturn m u w}) := by
      intro u₁ _ u₂ _ hne
      apply Set.disjoint_left.mpr
      intro w hw1 hw2
      exact hne (exactReturn_disj m hw1 hw2)
    have h3 : ∑ u ∈ Finset.range (m * s + 1), μ {w | exactReturn m u w} = μ (returnSet m (m * s)) := by
      rw [returnSet, measure_biUnion_finset hdisj0 fun u _ =>
        measurableSet_of_restr_congr u _ (exactReturn_congr m u)]
    rw [h2, h3, measure_return_within s] at h1
    refine le_trans ?_ h1
    rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hnonneg m)]
    exact mul_le_mul_of_nonneg_right ih bot_le

private theorem block_indep (L₀ M k : ℕ) :
    μ (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' {w : Path | Erdos1165.localTime coord L₀ w 0 ≤ 3 * M}) =
      (μ {w : Path | Erdos1165.localTime coord L₀ w 0 ≤ 3 * M}) ^ k := by
  let E : Set Path := {w | Erdos1165.localTime coord L₀ w 0 ≤ 3 * M}
  have hE_congr : ∀ w₁ w₂, restr L₀ w₁ = restr L₀ w₂ → (w₁ ∈ E ↔ w₂ ∈ E) := by
    intro w₁ w₂ h
    simp only [E, Set.mem_ofPred_eq, localTime_congr h le_rfl]
  have hE_meas : MeasurableSet E := measurableSet_of_restr_congr L₀ _ hE_congr
  induction k with
  | zero =>
    have := isProb_μ
    simp [measure_univ]
  | succ k ih =>
    have hsplit : ⋂ b ∈ Finset.range (k + 1), shift (b * L₀) ⁻¹' E =
        (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E) ∩ shift (k * L₀) ⁻¹' E := by
      ext w
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun b hb => h b (Nat.lt_succ_of_lt hb), h k (Nat.lt_succ_self k)⟩
      · rintro ⟨h1, h2⟩ b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
        · exact h1 b hlt
        · exact h2
    have hcongr : ∀ w₁ w₂, restr (k * L₀) w₁ = restr (k * L₀) w₂ →
        (w₁ ∈ (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E) ↔
         w₂ ∈ (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E)) := by
      intro w₁ w₂ h
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
      refine forall₂_congr fun b hb => ?_
      refine hE_congr _ _ ?_
      funext i
      have hidx : b * L₀ + (i : ℕ) < k * L₀ := by
        have h1 : b + 1 ≤ k := hb
        calc b * L₀ + (i : ℕ) < b * L₀ + L₀ := Nat.add_lt_add_left i.isLt _
          _ = (b + 1) * L₀ := by ring
          _ ≤ k * L₀ := Nat.mul_le_mul_right L₀ h1
      have := congrFun h ⟨b * L₀ + i.1, hidx⟩
      simpa [restr, shift] using this
    rw [hsplit]
    change μ ({w | w ∈ ⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E} ∩ shift (k * L₀) ⁻¹' E) = _
    rw [measure_inter_shift_of_restr_congr (k * L₀) _ hcongr hE_meas]
    change μ (⋂ b ∈ Finset.range k, shift (b * L₀) ⁻¹' E) * μ E = _
    rw [ih, pow_succ]

/- Peak local time properties and dyadic Step B bounds -/

private theorem localTime_pos {n i : ℕ} {w : Path} (hi : i ≤ n) :
    1 ≤ Erdos1165.localTime coord n w (Erdos1165.position coord i w) := by
  unfold Erdos1165.localTime
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩⟩

private theorem localTime_le_peak (n : ℕ) (w : Path) (x : ℤ × ℤ) :
    Erdos1165.localTime coord n w x ≤ peak n w := by
  by_cases h0 : Erdos1165.localTime coord n w x = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 0 < Erdos1165.localTime coord n w x := Nat.pos_of_ne_zero h0
    unfold Erdos1165.localTime at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [← hi.2]
    exact Finset.le_sup (f := fun j => Erdos1165.localTime coord n w (Erdos1165.position coord j w))
      (Finset.mem_range.mpr hi.1)

private theorem peak_ge_localTime_zero (n : ℕ) (w : Path) :
    Erdos1165.localTime coord n w 0 ≤ peak n w :=
  localTime_le_peak n w 0

private theorem peak_mono {n m : ℕ} (hnm : n ≤ m) (w : Path) : peak n w ≤ peak m w := by
  unfold peak
  refine Finset.sup_le fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  exact (localTime_mono hnm _).trans (localTime_le_peak m w _)

private theorem peak_le_succ (n : ℕ) (w : Path) : peak n w ≤ n + 1 := by
  unfold peak
  refine Finset.sup_le fun i _ => ?_
  unfold Erdos1165.localTime
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

private theorem peak_pos (n : ℕ) (w : Path) : 1 ≤ peak n w :=
  (localTime_pos (Nat.zero_le n)).trans (localTime_le_peak n w _)

private theorem favouriteSites_iff_localTime_eq_peak {n : ℕ} {w : Path} {x : ℤ × ℤ} :
    x ∈ Erdos1165.favouriteSites coord n w ↔ Erdos1165.localTime coord n w x = peak n w := by
  constructor
  · intro hx
    refine le_antisymm (localTime_le_peak n w x) ?_
    unfold peak
    refine Finset.sup_le fun i _ => hx (Erdos1165.position coord i w)
  · intro hx y
    rw [hx]
    exact localTime_le_peak n w y

private theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos1 : 0 < 1 + 2 * x := by linarith
  have h2 : Real.exp (-(2 * x)) ≤ (1 + 2 * x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos1 h1
  have h3 : 1 ≤ (1 + 2 * x) * (1 - x) := by
    have : (1 + 2 * x) * (1 - x) - 1 = x * (1 - 2 * x) := by ring
    have hnn : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx0 (by linarith)
    linarith
  have h4 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀' hpos1]
    exact h3
  exact h2.trans h4

private theorem exp_neg_nat_le_half_pow (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have heq : Real.exp (-(n : ℝ)) = ((Real.exp 1)⁻¹) ^ n := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq]
  exact pow_le_pow_left₀ (by positivity) hinv n

private theorem exp_nat_le_four_pow (n : ℕ) : Real.exp (n : ℝ) ≤ (4 : ℝ) ^ n := by
  have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have heq : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le he n

private theorem two_pow_ge_const_mul_sq {r : ℕ} (hr : 30 ≤ r) : 393280 * r ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hpoly : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
    calc 393280 * (r + 1) ^ 2 ≤ 393280 * (2 * r ^ 2) := Nat.mul_le_mul_left _ hpoly
      _ = 2 * (393280 * r ^ 2) := by ring
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 1) := by rw [pow_succ']

private def dyadicBad (r : ℕ) : Set Path :=
  {w | ∃ k, 2 ^ r ≤ Erdos1165.localTime coord k w 0 ∧ peak k w ≤ 3 * 2 ^ r}

private theorem dyadicBad_measurable (r : ℕ) : MeasurableSet (dyadicBad r) := by
  have heq : dyadicBad r =
      ⋃ k : ℕ, {w | 2 ^ r ≤ Erdos1165.localTime coord k w 0 ∧ peak k w ≤ 3 * 2 ^ r} := by
    ext w
    simp [dyadicBad]
  rw [heq]
  refine MeasurableSet.iUnion fun k => measurableSet_of_restr_congr k _ fun w₁ w₂ h => ?_
  rw [localTime_congr h le_rfl, peak_congr h le_rfl]

private theorem dyadicBad_bound {r : ℕ} (hr : 30 ≤ r) :
    μ (dyadicBad r) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r) := by
  let M : ℕ := 2 ^ r
  let d : ℕ := M / (32 * r)
  let L₀ : ℕ := 2 ^ d
  let N_r : ℕ := L₀ * L₀
  have hbig : 393280 * r ^ 2 ≤ M := two_pow_ge_const_mul_sq hr
  have hd_ge_num : 6145 * r ≤ d := by
    dsimp [d]
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 6145 * r * (32 * r) = 196640 * r ^ 2 := by ring
      _ ≤ 393280 * r ^ 2 := by nlinarith
      _ ≤ M := hbig
  have hNr_pow : N_r = 2 ^ (2 * d) := by
    dsimp [N_r, L₀]
    rw [← pow_add, two_mul]
  have hsub : dyadicBad r ⊆
      {w | M ≤ Erdos1165.localTime coord N_r w 0} ∪ {w | peak N_r w ≤ 3 * M} := by
    intro w hw
    obtain ⟨k, hk1, hk2⟩ := hw
    by_cases hkn : k ≤ N_r
    · exact Or.inl (hk1.trans (localTime_mono hkn 0))
    · exact Or.inr ((peak_mono (by omega : N_r ≤ k) w).trans hk2)
  have hpart1 : μ {w | M ≤ Erdos1165.localTime coord N_r w 0} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := by
    have hM1 : M = (M - 1) + 1 := by
      have : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hsub1 : {w | M ≤ Erdos1165.localTime coord N_r w 0} ⊆ returnSet (M - 1) N_r := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [hM1] at hw
      obtain ⟨t, ht, hret⟩ := localTime_ge_exactReturn hw
      exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr (by omega), hret⟩
    refine (measure_mono hsub1).trans ((return_prob_upper (M - 1) N_r).trans (ENNReal.ofReal_le_ofReal ?_))
    have hNlow : 1 / (2 * ((2 * d : ℕ) : ℝ) + 4) ≤ (N N_r : ℝ) / 4 ^ N_r := by
      rw [hNr_pow]
      have h := N_dyadic_lower (2 * d)
      refine le_trans ?_ h
      apply le_of_eq
      push_cast
      ring
    have hden : 2 * ((2 * d : ℕ) : ℝ) + 4 ≤ (M : ℝ) / (4 * (r : ℝ)) := by
      have hd_le : (d : ℝ) ≤ (M : ℝ) / (32 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self M (32 * r)
      have h4_le : (4 : ℝ) ≤ (M : ℝ) / (8 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 4 * (8 * r) ≤ M := by nlinarith
        exact_mod_cast this
      have h4d : 2 * ((2 * d : ℕ) : ℝ) ≤ (M : ℝ) / (8 * (r : ℝ)) := by
        push_cast
        have hdiv : (M : ℝ) / (8 * (r : ℝ)) = 4 * ((M : ℝ) / (32 * (r : ℝ))) := by ring
        linarith
      have hadd : (M : ℝ) / (8 * (r : ℝ)) + (M : ℝ) / (8 * (r : ℝ)) = (M : ℝ) / (4 * (r : ℝ)) := by ring
      linarith
    have hNlow2 : 4 * (r : ℝ) / (M : ℝ) ≤ (N N_r : ℝ) / 4 ^ N_r := by
      refine le_trans ?_ hNlow
      have h1 : 4 * (r : ℝ) / (M : ℝ) = 1 / ((M : ℝ) / (4 * (r : ℝ))) := by
        field_simp
      rw [h1]
      exact one_div_le_one_div_of_le (by positivity) hden
    have hNle1 : (N N_r : ℝ) / 4 ^ N_r ≤ 1 := by
      have : N N_r ≤ 4 ^ N_r := by rw [← card_walks]; exact Finset.card_filter_le _ _
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast this)
    have hbase : 1 - (N N_r : ℝ) / 4 ^ N_r ≤ Real.exp (-(4 * (r : ℝ) / (M : ℝ))) :=
      (show 1 - (N N_r : ℝ) / 4 ^ N_r ≤ 1 - 4 * (r : ℝ) / (M : ℝ) by linarith).trans
        (one_sub_le_exp_neg _)
    have hnonneg : 0 ≤ 1 - (N N_r : ℝ) / 4 ^ N_r := by linarith
    have hpow : (1 - (N N_r : ℝ) / 4 ^ N_r) ^ (M - 1) ≤
        (Real.exp (-(4 * (r : ℝ) / (M : ℝ)))) ^ (M - 1) :=
      pow_le_pow_left₀ hnonneg hbase (M - 1)
    refine hpow.trans ?_
    rw [← Real.exp_nat_mul]
    have hexp_le : ((M - 1 : ℕ) : ℝ) * (-(4 * (r : ℝ) / (M : ℝ))) ≤ -(r : ℝ) := by
      have hM2 : 2 ≤ M := by
        have : 393280 * 30 ^ 2 ≤ M := le_trans (by nlinarith) hbig
        omega
      have hM_half : (M : ℝ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
        have : M ≤ 2 * (M - 1) := by omega
        have : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hpos_frac : 0 ≤ 4 * (r : ℝ) / (M : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hM_half hpos_frac
      have hsimp : (M : ℝ) / 2 * (4 * (r : ℝ) / (M : ℝ)) = 2 * (r : ℝ) := by
        have hMne : (M : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans (exp_neg_nat_le_half_pow r)
  have hpart2 : μ {w | peak N_r w ≤ 3 * M} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := by
    let E_blk : Set Path := {w | Erdos1165.localTime coord L₀ w 0 ≤ 3 * M}
    have hsub2 : {w | peak N_r w ≤ 3 * M} ⊆ ⋂ b ∈ Finset.range L₀, shift (b * L₀) ⁻¹' E_blk := by
      intro w hw
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, E_blk, Set.mem_ofPred_eq]
      intro b hb
      let x := Erdos1165.position coord (b * L₀) w
      have hle_x : Erdos1165.localTime coord L₀ (shift (b * L₀) w) 0 ≤
          Erdos1165.localTime coord N_r w x := by
        unfold Erdos1165.localTime
        refine Finset.card_le_card_of_injOn (fun i => b * L₀ + i) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
          have hbound : b * L₀ + i < N_r + 1 := by
            have h1 : b + 1 ≤ L₀ := hb
            calc b * L₀ + i ≤ b * L₀ + L₀ := by omega
              _ = (b + 1) * L₀ := by ring
              _ ≤ L₀ * L₀ := Nat.mul_le_mul_right L₀ h1
              _ < N_r + 1 := Nat.lt_succ_self N_r
          refine ⟨hbound, ?_⟩
          rw [position_shift, hi.2, add_zero]
        · intro i₁ _ i₂ _ h
          dsimp only at h
          omega
      exact hle_x.trans ((localTime_le_peak N_r w x).trans hw)
    have hindep := block_indep L₀ M L₀
    have hmeas_inter := (measure_mono hsub2).trans_eq hindep
    let s : ℕ := L₀ / (3 * M)
    let a : ℕ := d - r - 3
    have hs_mul : (3 * M) * s ≤ L₀ := Nat.mul_div_le L₀ (3 * M)
    have hs_ge_pow : 2 * 2 ^ a ≤ s := by
      have h3M : 3 * M ≤ 2 ^ (r + 2) := by
        dsimp [M]
        rw [pow_add]
        norm_num
        omega
      have hmul : (3 * M) * (2 * 2 ^ a) ≤ L₀ := calc
        (3 * M) * (2 * 2 ^ a) ≤ 2 ^ (r + 2) * (2 * 2 ^ a) := Nat.mul_le_mul_right _ h3M
        _ = 2 ^ (a + r + 3) := by rw [pow_add, pow_add]; ring
        _ ≤ L₀ := by
            dsimp [L₀, a]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
    have ha_ge : (M : ℝ) / (64 * (r : ℝ)) ≤ (a : ℝ) := by
      have h1 : M ≤ a * (64 * r) := by
        have h2 : M ≤ 32 * r * (d + 1) := by
          dsimp [d]
          have := Nat.lt_div_mul_add (a := M) (by omega : 0 < 32 * r)
          nlinarith
        have hdr : 2 * r + 7 ≤ d := by linarith
        have hsub_eq : d - r - 3 + (r + 3) = d := by
          rw [Nat.sub_sub]
          exact Nat.sub_add_cancel (by linarith)
        have h4 : d + 1 ≤ 2 * (d - r - 3) := by linarith
        calc M ≤ 32 * r * (d + 1) := h2
          _ ≤ 32 * r * (2 * (d - r - 3)) := Nat.mul_le_mul_left _ h4
          _ = a * (64 * r) := by dsimp [a]; ring
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast h1
    have ha_pos : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity) ha_ge
    have hNs_le : (N s : ℝ) / 4 ^ s ≤ 512 * (r : ℝ) / (M : ℝ) := by
      have h1 : (N s : ℝ) / 4 ^ s ≤ (N (2 * 2 ^ a) : ℝ) / 4 ^ (2 * 2 ^ a) := r_anti hs_ge_pow
      have h2 : (N (2 * 2 ^ a) : ℝ) / 4 ^ (2 * 2 ^ a) ≤ 8 / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]
        exact no_return_dyadic a
      have h3 : 8 / (a : ℝ) ≤ 512 * (r : ℝ) / (M : ℝ) := by
        have : 8 / (a : ℝ) ≤ 8 / ((M : ℝ) / (64 * (r : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) ha_ge
        refine this.trans_eq ?_
        field_simp
        ring
      exact h1.trans (h2.trans h3)
    have h512_le : 512 * (r : ℝ) / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1024 * (r : ℝ)) ≤ (M : ℝ) := by exact_mod_cast (by nlinarith : 1024 * r ≤ M)
      linarith
    have hNs_nonneg : 0 ≤ (N s : ℝ) / 4 ^ s := by positivity
    have hNs_half : (N s : ℝ) / 4 ^ s ≤ 1 / 2 := hNs_le.trans h512_le
    have hp_low : Real.exp (-(3072 * (r : ℝ))) ≤ (1 - (N s : ℝ) / 4 ^ s) ^ (3 * M) := by
      have h1 : Real.exp (-(2 * ((N s : ℝ) / 4 ^ s))) ≤ 1 - (N s : ℝ) / 4 ^ s :=
        exp_neg_two_mul_le_one_sub hNs_nonneg hNs_half
      have h2 : Real.exp (-(2 * (512 * (r : ℝ) / (M : ℝ)))) ≤ 1 - (N s : ℝ) / 4 ^ s := by
        refine le_trans (Real.exp_le_exp.mpr ?_) h1
        linarith
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 (3 * M)
      refine le_trans ?_ hpow
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hMne : (M : ℝ) ≠ 0 := by positivity
      have heq : ((3 * M : ℕ) : ℝ) * (-(2 * (512 * (r : ℝ) / (M : ℝ)))) = -(3072 * (r : ℝ)) := by
        push_cast
        field_simp
        ring
      exact le_of_eq heq.symm
    have hblk_le : μ E_blk ≤ ENNReal.ofReal (1 - Real.exp (-(3072 * (r : ℝ)))) := by
      have hsub_ret : returnSet (3 * M) ((3 * M) * s) ⊆ E_blkᶜ := by
        intro w hw
        simp only [returnSet, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq] at hw
        obtain ⟨t, ht, hret⟩ := hw
        have hlt := exactReturn_le_localTime hret (show t ≤ L₀ by omega)
        simp only [Set.mem_compl_iff, E_blk, Set.mem_ofPred_eq, not_le]
        omega
      have hmeas_E : MeasurableSet E_blk := by
        refine measurableSet_of_restr_congr L₀ _ fun w₁ w₂ h => ?_
        rw [localTime_congr h le_rfl]
      have := isProb_μ
      have hcompl : μ E_blk = 1 - μ E_blkᶜ := by
        rw [prob_compl_eq_one_sub hmeas_E, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      rw [hcompl]
      have hlow_prob : ENNReal.ofReal (Real.exp (-(3072 * (r : ℝ)))) ≤ μ E_blkᶜ := by
        refine (ENNReal.ofReal_le_ofReal hp_low).trans ?_
        exact (return_prob_lower (3 * M) s).trans (measure_mono hsub_ret)
      have hsub2' : 1 - μ E_blkᶜ ≤ 1 - ENNReal.ofReal (Real.exp (-(3072 * (r : ℝ)))) :=
        tsub_le_tsub_left hlow_prob 1
      refine hsub2'.trans_eq ?_
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
    refine hmeas_inter.trans ?_
    calc (μ E_blk) ^ L₀
        ≤ (ENNReal.ofReal (1 - Real.exp (-(3072 * (r : ℝ))))) ^ L₀ :=
          pow_le_pow_left' hblk_le L₀
      _ = ENNReal.ofReal ((1 - Real.exp (-(3072 * (r : ℝ)))) ^ L₀) := by
          rw [ENNReal.ofReal_pow (by linarith [Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r] : -(3072 * (r : ℝ)) ≤ 0)])]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (1 - Real.exp (-(3072 * (r : ℝ)))) ^ L₀ ≤
              (Real.exp (-Real.exp (-(3072 * (r : ℝ))))) ^ L₀ :=
            pow_le_pow_left₀
              (by linarith [Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r] : -(3072 * (r : ℝ)) ≤ 0)])
              (one_sub_le_exp_neg _) L₀
          refine h1.trans ?_
          rw [← Real.exp_nat_mul]
          have hbig_L₀ : (r : ℝ) ≤ (L₀ : ℝ) * Real.exp (-(3072 * (r : ℝ))) := by
            have hd_big : 6144 * r + r ≤ d := by omega
            have hL0_pow : (4 : ℝ) ^ (3072 * r) * (r : ℝ) ≤ (L₀ : ℝ) := by
              have h4 : (4 : ℝ) ^ (3072 * r) = (2 : ℝ) ^ (6144 * r) := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
                ring_nf
              have hr_pow : (r : ℝ) ≤ (2 : ℝ) ^ r := by
                exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
              have h2d : (2 : ℝ) ^ (6144 * r) * (2 : ℝ) ^ r ≤ (L₀ : ℝ) := by
                rw [← pow_add]
                exact_mod_cast Nat.pow_le_pow_right (by norm_num) hd_big
              calc (4 : ℝ) ^ (3072 * r) * (r : ℝ)
                  ≤ (2 : ℝ) ^ (6144 * r) * (2 : ℝ) ^ r := by
                    rw [h4]
                    exact mul_le_mul_of_nonneg_left hr_pow (by positivity)
                _ ≤ (L₀ : ℝ) := h2d
            have hexp_le : Real.exp (3072 * (r : ℝ)) ≤ (4 : ℝ) ^ (3072 * r) := by
              have := exp_nat_le_four_pow (3072 * r)
              simpa [Nat.cast_mul, Nat.cast_ofNat] using this
            have hmul : Real.exp (3072 * (r : ℝ)) * (r : ℝ) ≤ (L₀ : ℝ) :=
              (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg r)).trans hL0_pow
            rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _)]
            nlinarith
          have hexp_neg : (L₀ : ℝ) * (-Real.exp (-(3072 * (r : ℝ)))) ≤ -(r : ℝ) := by linarith
          exact (Real.exp_le_exp.mpr hexp_neg).trans (exp_neg_nat_le_half_pow r)
  calc μ (dyadicBad r)
      ≤ μ ({w | M ≤ Erdos1165.localTime coord N_r w 0} ∪ {w | peak N_r w ≤ 3 * M}) :=
        measure_mono hsub
    _ ≤ μ {w | M ≤ Erdos1165.localTime coord N_r w 0} + μ {w | peak N_r w ≤ 3 * M} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r) + ENNReal.ofReal ((1 / 2 : ℝ) ^ r) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

/- Origin and box tail bounds for Step B -/

private def originBad (M T₀ : ℕ) : Set Path :=
  {w | ∃ k, M ≤ Erdos1165.localTime coord k w 0 ∧
    peak k w ≤ Erdos1165.localTime coord k w 0 + T₀}

private theorem originBad_measurable (M T₀ : ℕ) : MeasurableSet (originBad M T₀) := by
  have heq : originBad M T₀ =
      ⋃ k : ℕ, {w | M ≤ Erdos1165.localTime coord k w 0 ∧
        peak k w ≤ Erdos1165.localTime coord k w 0 + T₀} := by
    ext w
    simp [originBad]
  rw [heq]
  refine MeasurableSet.iUnion fun k => measurableSet_of_restr_congr k _ fun w₁ w₂ h => ?_
  rw [localTime_congr h le_rfl, peak_congr h le_rfl]

private theorem originBad_bound (T₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, μ (originBad M₀ T₀) < ENNReal.ofReal ε := by
  have htend : Tendsto (fun r : ℕ => (4 : ℝ) * (1 / 2 : ℝ) ^ r) atTop (nhds 0) := by
    have h0 : Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul 4
  obtain ⟨r₁, hr₁⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let r₀ := max r₁ (max 30 T₀)
  have hr₀_ge_r₁ : r₁ ≤ r₀ := le_max_left _ _
  have hr₀_ge_30 : 30 ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hr₀_ge_T₀ : T₀ ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hpow_T₀ : T₀ ≤ 2 ^ r₀ := hr₀_ge_T₀.trans (Nat.lt_two_pow_self (n := r₀)).le
  have h4_lt : (4 : ℝ) * (1 / 2 : ℝ) ^ r₀ < ε := by
    have hle : (1 / 2 : ℝ) ^ r₀ ≤ (1 / 2 : ℝ) ^ r₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr₀_ge_r₁
    linarith
  refine ⟨2 ^ r₀, ?_⟩
  have hsub : originBad (2 ^ r₀) T₀ ⊆ ⋃ n : ℕ, dyadicBad (r₀ + n) := by
    intro w hw
    obtain ⟨k, hk1, hk2⟩ := hw
    let r := Nat.log 2 (Erdos1165.localTime coord k w 0)
    have hlt_pos : 0 < Erdos1165.localTime coord k w 0 :=
      lt_of_lt_of_le (by positivity) hk1
    have hlow : 2 ^ r ≤ Erdos1165.localTime coord k w 0 := Nat.pow_log_le_self 2 hlt_pos.ne'
    have hhigh : Erdos1165.localTime coord k w 0 < 2 ^ (r + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hr_ge : r₀ ≤ r := Nat.le_log_of_pow_le (by norm_num) hk1
    have hT₀_le : T₀ ≤ 2 ^ r := hpow_T₀.trans (Nat.pow_le_pow_right (by norm_num) hr_ge)
    have hpeak : peak k w ≤ 3 * 2 ^ r := by
      have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      omega
    refine Set.mem_iUnion.mpr ⟨r - r₀, ?_⟩
    rw [show r₀ + (r - r₀) = r by omega]
    exact ⟨k, hlow, hpeak⟩
  have hsum_le : μ (originBad (2 ^ r₀) T₀) ≤ ∑' n : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (r₀ + n)) := by
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
    exact dyadicBad_bound (by omega)
  have heval : (∑' n : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (r₀ + n))) =
      ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ r₀) := by
    have hterm : ∀ n : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (r₀ + n)) =
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r₀) * ((1 / 2 : ℝ≥0∞) ^ n) := by
      intro n
      rw [pow_add, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h2 : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = ENNReal.ofReal 2 := by
      have hhalf : (1 : ℝ≥0∞) - 1 / 2 = (2 : ℝ≥0∞)⁻¹ := by
        conv_lhs => arg 1; rw [← ENNReal.inv_two_add_inv_two]
        rw [one_div, ENNReal.add_sub_cancel_right (by simp)]
      rw [hhalf, inv_inv, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (hsum_le.trans_eq heval).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr h4_lt

private def box (T₀ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(T₀ : ℤ)) T₀) ×ˢ (Finset.Icc (-(T₀ : ℤ)) T₀)

private def G_bad (S T₀ : ℕ) : Set Path :=
  {w' | ∃ k, S - T₀ ≤ peak k w' ∧ ∃ z ∈ box T₀,
    peak k w' ≤ Erdos1165.localTime coord k w' z + T₀}

private theorem G_bad_measurable (S T₀ : ℕ) : MeasurableSet (G_bad S T₀) := by
  have heq : G_bad S T₀ =
      ⋃ k : ℕ, {w' | S - T₀ ≤ peak k w' ∧ ∃ z ∈ box T₀,
        peak k w' ≤ Erdos1165.localTime coord k w' z + T₀} := by
    ext w'; simp [G_bad]
  rw [heq]
  refine MeasurableSet.iUnion fun k => measurableSet_of_restr_congr k _ fun w₁ w₂ h => ?_
  rw [peak_congr h le_rfl]
  refine and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => ?_
  rw [localTime_congr h le_rfl]

private def firstHit (z : ℤ × ℤ) (t : ℕ) (w : Path) : Prop :=
  Erdos1165.position coord t w = z ∧ ∀ i < t, Erdos1165.position coord i w ≠ z

private theorem firstHit_congr (z : ℤ × ℤ) (t : ℕ) (w₁ w₂ : Path)
    (h : restr t w₁ = restr t w₂) : firstHit z t w₁ ↔ firstHit z t w₂ := by
  simp only [firstHit]
  rw [position_congr h le_rfl]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [position_congr h hi.le]

private theorem firstHit_disj (z : ℤ × ℤ) {t₁ t₂ : ℕ} {w : Path}
    (h1 : firstHit z t₁ w) (h2 : firstHit z t₂ w) : t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h2.2 t₁ hlt h1.1
  · exact h1.2 t₂ hlt h2.1

private theorem localTime_shift_firstHit {z : ℤ × ℤ} {t₀ k' : ℕ} {w : Path}
    (hfirst : firstHit z t₀ w) :
    Erdos1165.localTime coord (t₀ + k') w z = Erdos1165.localTime coord k' (shift t₀ w) 0 := by
  unfold Erdos1165.localTime
  refine Finset.card_nbij' (fun i => i - t₀) (fun r => t₀ + r) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hge : t₀ ≤ i := by
      by_contra hlt
      push Not at hlt
      exact hfirst.2 i hlt hi.2
    refine ⟨by omega, ?_⟩
    have hpos := position_shift t₀ (i - t₀) w
    rw [Nat.add_sub_cancel' hge, hfirst.1] at hpos
    have heq : Erdos1165.position coord (i - t₀) (shift t₀ w) + z = z := by
      rw [add_comm, ← hpos, hi.2]
    exact add_eq_right.mp heq
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨by omega, ?_⟩
    rw [position_shift, hfirst.1, hr.2, add_zero]
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    have hge : t₀ ≤ i := by
      by_contra hlt
      push Not at hlt
      exact hfirst.2 i hlt hi.2
    exact Nat.add_sub_cancel' hge
  · intro r _
    exact Nat.add_sub_cancel_left t₀ r

private theorem peak_shift_le {t₀ k' : ℕ} {w : Path} :
    peak k' (shift t₀ w) ≤ peak (t₀ + k') w := by
  unfold peak
  refine Finset.sup_le fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hle : Erdos1165.localTime coord k' (shift t₀ w) (Erdos1165.position coord r (shift t₀ w)) ≤
      Erdos1165.localTime coord (t₀ + k') w (Erdos1165.position coord (t₀ + r) w) := by
    unfold Erdos1165.localTime
    refine Finset.card_le_card_of_injOn (fun j => t₀ + j) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [position_shift, position_shift, hj.2]
    · intro j₁ _ j₂ _ h
      dsimp only at h
      omega
  exact hle.trans (localTime_le_peak (t₀ + k') w _)

private theorem G_bad_bound (T₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, 2 * T₀ + 1 ≤ S₀ ∧ ∀ S, S₀ ≤ S → μ (G_bad S T₀) < ENNReal.ofReal ε := by
  have h0_mem : (0 : ℤ × ℤ) ∈ box T₀ := by
    simp [box]
  have hbox_pos : 0 < (box T₀).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hbox_r_pos : (0 : ℝ) < ((box T₀).card : ℝ) := by positivity
  obtain ⟨M₀, hM₀⟩ := originBad_bound T₀ (div_pos (half_pos hε) hbox_r_pos)
  refine ⟨2 * T₀ + max M₀ 1, by omega, fun S hS => ?_⟩
  have hEz : ∀ z ∈ box T₀,
      μ {w' | ∃ k, S - T₀ ≤ peak k w' ∧ peak k w' ≤ Erdos1165.localTime coord k w' z + T₀} ≤
        ENNReal.ofReal ((ε / 2) / ((box T₀).card : ℝ)) := by
    intro z _
    let E_z : Set Path :=
      {w' | ∃ k, S - T₀ ≤ peak k w' ∧ peak k w' ≤ Erdos1165.localTime coord k w' z + T₀}
    have hsub : E_z ⊆
        ⋃ t₀ : ℕ, ({w' | firstHit z t₀ w'} ∩ shift t₀ ⁻¹' originBad M₀ T₀) := by
      intro w' hw'
      obtain ⟨k, hk1, hk2⟩ := hw'
      have hloc_ge : 1 ≤ Erdos1165.localTime coord k w' z := by omega
      have hne : ((Finset.range (k + 1)).filter fun t => Erdos1165.position coord t w' = z).Nonempty :=
        Finset.card_pos.mp hloc_ge
      let Tset := (Finset.range (k + 1)).filter fun t => Erdos1165.position coord t w' = z
      let t₀ := Tset.min' hne
      have ht₀_mem : t₀ ∈ Tset := Finset.min'_mem Tset hne
      simp only [Tset, Finset.mem_filter, Finset.mem_range] at ht₀_mem
      have hfirst : firstHit z t₀ w' := by
        refine ⟨ht₀_mem.2, fun i hit hiz => ?_⟩
        have hi_mem : i ∈ Tset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hiz⟩
        have hmin := Finset.min'_le Tset i hi_mem
        omega
      let k' := k - t₀
      have hk_eq : k = t₀ + k' := by omega
      have hloc_shift : Erdos1165.localTime coord k' (shift t₀ w') 0 =
          Erdos1165.localTime coord k w' z := by
        rw [hk_eq, localTime_shift_firstHit hfirst]
      have hpeak_shift : peak k' (shift t₀ w') ≤ peak k w' := by
        rw [hk_eq]
        exact peak_shift_le
      refine Set.mem_iUnion.mpr ⟨t₀, hfirst, ?_⟩
      refine ⟨by omega, ?_⟩
      omega
    have hmeas_sum : μ E_z ≤
        (∑' t₀ : ℕ, μ {w' | firstHit z t₀ w'}) * μ (originBad M₀ T₀) := by
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
      have hterm : ∀ t₀ : ℕ, μ ({w' | firstHit z t₀ w'} ∩ shift t₀ ⁻¹' originBad M₀ T₀) =
          μ {w' | firstHit z t₀ w'} * μ (originBad M₀ T₀) := fun t₀ =>
        measure_inter_shift_of_restr_congr t₀ _ (firstHit_congr z t₀) (originBad_measurable M₀ T₀)
      simp_rw [hterm, ENNReal.tsum_mul_right]
      exact le_rfl
    have hsum1 : ∑' t₀ : ℕ, μ {w' | firstHit z t₀ w'} ≤ 1 := by
      have := isProb_μ
      have hpart : ∀ n : ℕ, ∑ t₀ ∈ Finset.range n, μ {w' | firstHit z t₀ w'} ≤ 1 := by
        intro n
        have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun t₀ => {w' | firstHit z t₀ w'}) := by
          intro t₁ _ t₂ _ hne
          apply Set.disjoint_left.mpr
          intro w hw1 hw2
          exact hne (firstHit_disj z hw1 hw2)
        rw [← measure_biUnion_finset hd fun t₀ _ =>
          measurableSet_of_restr_congr t₀ _ (firstHit_congr z t₀)]
        exact prob_le_one
      exact ENNReal.tsum_le_of_sum_range_le hpart
    refine hmeas_sum.trans ?_
    calc (∑' t₀ : ℕ, μ {w' | firstHit z t₀ w'}) * μ (originBad M₀ T₀)
        ≤ 1 * μ (originBad M₀ T₀) := mul_le_mul_of_nonneg_right hsum1 bot_le
      _ = μ (originBad M₀ T₀) := one_mul _
      _ ≤ ENNReal.ofReal ((ε / 2) / ((box T₀).card : ℝ)) := hM₀.le
  have hG_sub : G_bad S T₀ ⊆ ⋃ z ∈ box T₀,
      {w' | ∃ k, S - T₀ ≤ peak k w' ∧ peak k w' ≤ Erdos1165.localTime coord k w' z + T₀} := by
    intro w' hw'
    obtain ⟨k, hk1, z, hz, hk2⟩ := hw'
    exact Set.mem_iUnion₂.mpr ⟨z, hz, k, hk1, hk2⟩
  have hG_le : μ (G_bad S T₀) ≤ ∑ z ∈ box T₀,
      μ {w' | ∃ k, S - T₀ ≤ peak k w' ∧ peak k w' ≤ Erdos1165.localTime coord k w' z + T₀} :=
    (measure_mono hG_sub).trans (measure_biUnion_finset_le _ _)
  have hG_le2 : μ (G_bad S T₀) ≤ ENNReal.ofReal (ε / 2) := by
    refine hG_le.trans ((Finset.sum_le_sum fun z hz => hEz z hz).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hne : ((box T₀).card : ℝ) ≠ 0 := hbox_r_pos.ne'
    field_simp
    rfl
  exact hG_le2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))

/- Step C: strong Markov decoupling and main theorem -/

private theorem measurableSet_hit_three (m : ℕ) : MeasurableSet (hit m 3) := by
  have heq : hit m 3 =
      ⋃ n : ℕ, {w : Path | peak n w = m ∧ (3 : ℕ∞) ≤ (Erdos1165.favouriteSites coord n w).encard} := by
    ext w; simp [hit]
  rw [heq]
  refine MeasurableSet.iUnion fun n => measurableSet_of_restr_congr n _ fun w₁ w₂ h => ?_
  rw [peak_congr h le_rfl, favouriteSites_congr h le_rfl]

private theorem measurableSet_miss (a b : ℕ) : MeasurableSet (miss a b) := by
  have heq : miss a b = (⋃ m ∈ Finset.Icc a b, hit m 3)ᶜ := by
    ext w
    simp [miss]
  rw [heq]
  exact (Finset.measurableSet_biUnion _ fun m _ => measurableSet_hit_three m).compl

private def preLocalTime (t : ℕ) (w : Path) (z : ℤ × ℤ) : ℕ :=
  ((Finset.range t).filter fun i => Erdos1165.position coord i w = z).card

private theorem preLocalTime_le (t : ℕ) (w : Path) (z : ℤ × ℤ) :
    preLocalTime t w z ≤ t :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

private theorem preLocalTime_pos_mem_box {t T₀ : ℕ} (ht : t ≤ T₀) {w : Path}
    (hw : restr t w ∈ walks t) {z : ℤ × ℤ} (hz : 0 < preLocalTime t w z) :
    z ∈ box T₀ := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hz
  rw [Finset.mem_filter, Finset.mem_range] at hi
  rw [walks, Fintype.mem_piFinset] at hw
  have hbound : ∀ n ≤ t,
      |(Erdos1165.position coord n w).1| ≤ (n : ℤ) ∧
      |(Erdos1165.position coord n w).2| ≤ (n : ℤ) := by
    intro n hn
    induction n with
    | zero => simp [Erdos1165.position]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hstep := hw ⟨n, by omega⟩
      change w n ∈ stepsF at hstep
      simp only [stepsF, Finset.mem_insert, Finset.mem_singleton] at hstep
      have hstep_abs : |(w n).1| ≤ 1 ∧ |(w n).2| ≤ 1 := by
        rcases hstep with h | h | h | h <;> rw [h] <;> decide
      rw [Erdos1165.position_succ]
      simp only [coord, Prod.fst_add, Prod.snd_add]
      refine ⟨?_, ?_⟩
      · calc |(Erdos1165.position coord n w).1 + (w n).1|
            ≤ |(Erdos1165.position coord n w).1| + |(w n).1| := abs_add_le _ _
          _ ≤ (n : ℤ) + 1 := add_le_add h1 hstep_abs.1
          _ = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      · calc |(Erdos1165.position coord n w).2 + (w n).2|
            ≤ |(Erdos1165.position coord n w).2| + |(w n).2| := abs_add_le _ _
          _ ≤ (n : ℤ) + 1 := add_le_add h2 hstep_abs.2
          _ = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  obtain ⟨h1, h2⟩ := hbound i hi.1.le
  rw [hi.2] at h1 h2
  have hiT : (i : ℤ) ≤ (T₀ : ℤ) := by exact_mod_cast (hi.1.le.trans ht)
  simp only [box, Finset.mem_product, Finset.mem_Icc, abs_le] at h1 h2 ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem localTime_split_zero {t k : ℕ} {w : Path}
    (ht : Erdos1165.position coord t w = 0) (z : ℤ × ℤ) :
    Erdos1165.localTime coord (t + k) w z =
      preLocalTime t w z + Erdos1165.localTime coord k (shift t w) z := by
  unfold Erdos1165.localTime preLocalTime
  have hrange : Finset.range (t + k + 1) = Finset.range t ∪ Finset.Ico t (t + k + 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + k + 1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hrange, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)]
  congr 1
  refine Finset.card_nbij' (fun i => i - t) (fun r => t + r) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    rcases hi with ⟨⟨hit, hik⟩, hip⟩
    refine ⟨Nat.sub_lt_left_of_lt_add hit (by omega), ?_⟩
    have hpos := position_shift t (i - t) w
    rw [Nat.add_sub_cancel' hit, ht, zero_add] at hpos
    rw [← hpos, hip]
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr ⊢
    rcases hr with ⟨hrk, hrp⟩
    refine ⟨⟨Nat.le_add_right t r, by omega⟩, ?_⟩
    rw [position_shift, ht, zero_add, hrp]
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi
    exact Nat.add_sub_cancel' hi.1.1
  · intro r _
    exact Nat.add_sub_cancel_left t r

private theorem shift_miss_equiv {t T₀ S U : ℕ} (ht : t ≤ T₀) (hS : T₀ + 2 ≤ S)
    {w : Path} (hw_walks : restr t w ∈ walks t) (hw_pos : Erdos1165.position coord t w = 0)
    (hw_good : shift t w ∉ G_bad S T₀) :
    w ∈ miss S U ↔ shift t w ∈ miss S U := by
  have hagree : ∀ k : ℕ, S - T₀ ≤ peak k (shift t w) →
      peak (t + k) w = peak k (shift t w) ∧
      Erdos1165.favouriteSites coord (t + k) w = Erdos1165.favouriteSites coord k (shift t w) := by
    intro k hk_ge
    have hstrict : ∀ z, 0 < preLocalTime t w z →
        Erdos1165.localTime coord (t + k) w z < peak k (shift t w) := by
      intro z hz
      have hbox : z ∈ box T₀ := preLocalTime_pos_mem_box ht hw_walks hz
      have hlt : Erdos1165.localTime coord k (shift t w) z + T₀ < peak k (shift t w) := by
        by_contra hbad
        push Not at hbad
        exact hw_good ⟨k, hk_ge, z, hbox, hbad⟩
      rw [localTime_split_zero hw_pos z]
      have hpre := (preLocalTime_le t w z).trans ht
      omega
    have hle_all : ∀ z, Erdos1165.localTime coord (t + k) w z ≤ peak k (shift t w) := by
      intro z
      by_cases hz : 0 < preLocalTime t w z
      · exact (hstrict z hz).le
      · have hz0 : preLocalTime t w z = 0 := by omega
        rw [localTime_split_zero hw_pos z, hz0, zero_add]
        exact localTime_le_peak k (shift t w) z
    have hpeak_eq : peak (t + k) w = peak k (shift t w) := by
      refine le_antisymm ?_ peak_shift_le
      unfold peak
      exact Finset.sup_le fun i _ => hle_all _
    have hfav_eq : Erdos1165.favouriteSites coord (t + k) w =
        Erdos1165.favouriteSites coord k (shift t w) := by
      ext z
      rw [favouriteSites_iff_localTime_eq_peak, favouriteSites_iff_localTime_eq_peak, hpeak_eq]
      constructor
      · intro hz
        by_cases hpos : 0 < preLocalTime t w z
        · exact absurd hz (hstrict z hpos).ne
        · have hz0 : preLocalTime t w z = 0 := by omega
          rwa [localTime_split_zero hw_pos z, hz0, zero_add] at hz
      · intro hz
        by_cases hpos : 0 < preLocalTime t w z
        · have hlt := hstrict z hpos
          have hge : Erdos1165.localTime coord k (shift t w) z ≤
              Erdos1165.localTime coord (t + k) w z := by
            rw [localTime_split_zero hw_pos z]
            omega
          omega
        · have hz0 : preLocalTime t w z = 0 := by omega
          rw [localTime_split_zero hw_pos z, hz0, zero_add]
          exact hz
    exact ⟨hpeak_eq, hfav_eq⟩
  have hhit : ∀ m ∈ Finset.Icc S U, w ∈ hit m 3 ↔ shift t w ∈ hit m 3 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    constructor
    · rintro ⟨n, hn_peak, hn_fav⟩
      have htn : t ≤ n := by
        by_contra hlt
        push Not at hlt
        have := peak_le_succ n w
        omega
      have hnk : n = t + (n - t) := (Nat.add_sub_cancel' htn).symm
      rw [hnk] at hn_peak hn_fav
      have hpeak_le : peak (t + (n - t)) w ≤ T₀ + peak (n - t) (shift t w) := by
        unfold peak
        refine Finset.sup_le fun i _ => ?_
        rw [localTime_split_zero hw_pos _]
        have h1 : preLocalTime t w (Erdos1165.position coord i w) ≤ T₀ :=
          (preLocalTime_le t w _).trans ht
        have h2 : Erdos1165.localTime coord (n - t) (shift t w) (Erdos1165.position coord i w) ≤
            peak (n - t) (shift t w) :=
          localTime_le_peak (n - t) (shift t w) _
        exact Nat.add_le_add h1 h2
      have hk_ge : S - T₀ ≤ peak (n - t) (shift t w) := by
        have hS_le : S ≤ peak (t + (n - t)) w := by rw [hn_peak]; exact hm.1
        omega
      obtain ⟨hp_eq, hf_eq⟩ := hagree (n - t) hk_ge
      rw [hp_eq] at hn_peak
      rw [hf_eq] at hn_fav
      exact ⟨n - t, hn_peak, hn_fav⟩
    · rintro ⟨k, hk_peak, hk_fav⟩
      have hk_ge : S - T₀ ≤ peak k (shift t w) := by
        have hS_le : S ≤ peak k (shift t w) := by rw [hk_peak]; exact hm.1
        omega
      obtain ⟨hp_eq, hf_eq⟩ := hagree k hk_ge
      refine ⟨t + k, ?_, ?_⟩
      · rw [hp_eq, hk_peak]
      · rw [hf_eq]
        exact hk_fav
  simp only [miss, Set.mem_ofPred_eq, not_iff_not]
  exact exists_congr fun m => and_congr_right fun hm => hhit m hm

private theorem exists_N_cut (a : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N_cut : ℕ, μ {w | peak N_cut w ≤ a} < ENNReal.ofReal δ := by
  obtain ⟨m_raw, hm_raw⟩ := exists_nat_gt (32 / δ)
  let m : ℕ := max m_raw (max a 2)
  have hm_2 : 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm_a : a ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_eps : 32 / (m : ℝ) ^ 2 < δ := by
    have hm_gt : 32 / δ < (m : ℝ) := lt_of_lt_of_le hm_raw (by exact_mod_cast le_max_left _ _)
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 : 32 / (m : ℝ) < δ := (div_lt_iff₀ hm_pos).mpr (by
      rw [div_lt_iff₀ hδ] at hm_gt
      linarith)
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    exact (div_le_div_of_nonneg_left (by norm_num) hm_pos h2).trans_lt h1
  refine ⟨2 ^ (m ^ 3), ?_⟩
  have hsub : {w : Path | peak (2 ^ (m ^ 3)) w ≤ a} ⊆
      {w : Path | Erdos1165.localTime coord (2 ^ (m ^ 3)) w (0, 0) ≤ m} := by
    intro w hw
    exact (peak_ge_localTime_zero (2 ^ (m ^ 3)) w).trans (hw.trans hm_a)
  exact (measure_mono hsub).trans_lt ((localTime_dyadic_tail hm_2).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hm_eps))

private theorem exists_T0_stop (N_cut : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℕ, N_cut ≤ T₀ ∧
      μ (⋃ t ∈ Finset.Icc N_cut T₀,
        {w : Path | restr t w ∈ walks t ∧ Erdos1165.position coord t w = 0 ∧
          ∀ u ∈ Finset.Ico N_cut t, Erdos1165.position coord u w ≠ 0})ᶜ < ENNReal.ofReal δ := by
  obtain ⟨m_raw, hm_raw⟩ := exists_nat_gt (32 / δ)
  let m : ℕ := max m_raw (max N_cut 2)
  have hm_2 : 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm_N : N_cut ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_eps : 32 / (m : ℝ) ^ 2 < δ := by
    have hm_gt : 32 / δ < (m : ℝ) := lt_of_lt_of_le hm_raw (by exact_mod_cast le_max_left _ _)
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 : 32 / (m : ℝ) < δ := (div_lt_iff₀ hm_pos).mpr (by
      rw [div_lt_iff₀ hδ] at hm_gt
      linarith)
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    exact (div_le_div_of_nonneg_left (by norm_num) hm_pos h2).trans_lt h1
  let T₀ : ℕ := 2 ^ (m ^ 3)
  have hNT₀ : N_cut ≤ T₀ := by
    have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
    exact hm_N.trans (h1.trans (Nat.lt_two_pow_self (n := m ^ 3)).le)
  let F : ℕ → Set Path := fun t =>
    {w | restr t w ∈ walks t ∧ Erdos1165.position coord t w = 0 ∧
      ∀ u ∈ Finset.Ico N_cut t, Erdos1165.position coord u w ≠ 0}
  refine ⟨T₀, hNT₀, ?_⟩
  have hsub : (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ ⊆
      {w | restr T₀ w ∉ walks T₀} ∪ {w | Erdos1165.localTime coord T₀ w (0, 0) ≤ m} := by
    intro w hw
    by_cases hwk : restr T₀ w ∈ walks T₀
    · refine Or.inr ?_
      have hno : ∀ t ∈ Finset.Icc N_cut T₀, Erdos1165.position coord t w ≠ 0 := by
        intro t ht ht0
        let K := (Finset.Icc N_cut T₀).filter fun u => Erdos1165.position coord u w = 0
        have htK : t ∈ K := Finset.mem_filter.mpr ⟨ht, ht0⟩
        let t_min := K.min' ⟨t, htK⟩
        have htmin_mem : t_min ∈ K := Finset.min'_mem K ⟨t, htK⟩
        simp only [K, Finset.mem_filter, Finset.mem_Icc] at htmin_mem
        have hwalks_min : restr t_min w ∈ walks t_min := by
          rw [walks, Fintype.mem_piFinset] at hwk ⊢
          intro i
          exact hwk ⟨i.1, lt_of_lt_of_le i.isLt htmin_mem.1.2⟩
        have hmem_F : w ∈ F t_min := by
          refine ⟨hwalks_min, htmin_mem.2, fun u hu hu0 => ?_⟩
          rw [Finset.mem_Ico] at hu
          have hu_mem : u ∈ K := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hu.1, by omega⟩, hu0⟩
          have hmin := Finset.min'_le K u hu_mem
          omega
        exact hw (Set.mem_iUnion₂.mpr ⟨t_min, Finset.mem_Icc.mpr htmin_mem.1, hmem_F⟩)
      have hlt_sub : (Finset.range (T₀ + 1)).filter (fun t => Erdos1165.position coord t w = (0, 0)) ⊆
          Finset.range N_cut := by
        intro t ht
        rw [Finset.mem_filter, Finset.mem_range] at ht
        rw [Finset.mem_range]
        by_contra hge
        exact hno t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ht.2
      have hcard : Erdos1165.localTime coord T₀ w (0, 0) ≤ N_cut :=
        (Finset.card_le_card hlt_sub).trans (by rw [Finset.card_range])
      exact hcard.trans hm_N
    · exact Or.inl hwk
  have hle : μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ ≤
      μ {w | restr T₀ w ∉ walks T₀} + μ {w | Erdos1165.localTime coord T₀ w (0, 0) ≤ m} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [measure_not_walks T₀, zero_add] at hle
  exact hle.trans_lt ((localTime_dyadic_tail hm_2).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hm_eps))

theorem h2_proof : HLOZH3.Chain.H2 := by
  intro j a hja ε hε
  have := isProb_μ
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨N_cut, hN_peak⟩ := exists_N_cut a hε8
  let E_N : Set Path :=
    {w | ¬ ∃ n ≤ N_cut, ∃ m ∈ Finset.Icc j a,
      peak n w = m ∧ (3 : ℕ∞) ≤ (Erdos1165.favouriteSites coord n w).encard}
  have hEN_congr : ∀ w₁ w₂, restr N_cut w₁ = restr N_cut w₂ → (w₁ ∈ E_N ↔ w₂ ∈ E_N) := by
    intro w₁ w₂ h
    simp only [E_N, Set.mem_ofPred_eq, not_iff_not]
    refine exists_congr fun n => and_congr_right fun hn =>
      exists_congr fun m => and_congr_right fun _ => ?_
    rw [peak_congr h hn, favouriteSites_congr h hn]
  have hEN_meas : MeasurableSet E_N := measurableSet_of_restr_congr N_cut _ hEN_congr
  have hmiss_sub_EN : miss j a ⊆ E_N := by
    intro w hw ⟨n, _, m, hm, hnp, hnf⟩
    exact hw ⟨m, hm, n, hnp, hnf⟩
  have hEN_sub_miss : E_N ⊆ miss j a ∪ {w | peak N_cut w ≤ a} := by
    intro w hw
    by_cases hp : peak N_cut w ≤ a
    · exact Or.inr hp
    · refine Or.inl fun ⟨m, hm, n, hnp, hnf⟩ => ?_
      have hm_le : m ≤ a := (Finset.mem_Icc.mp hm).2
      have hn_le : n ≤ N_cut := by
        by_contra hgt
        push Not at hgt
        have := peak_mono (by omega : N_cut ≤ n) w
        omega
      exact hw ⟨n, hn_le, m, hm, hnp, hnf⟩
  have hEN_le : μ E_N ≤ μ (miss j a) + ENNReal.ofReal (ε / 8) := by
    refine (measure_mono hEN_sub_miss).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add le_rfl hN_peak.le
  obtain ⟨T₀, hNT₀, hBad_stop⟩ := exists_T0_stop N_cut hε8
  let F : ℕ → Set Path := fun t =>
    {w | restr t w ∈ walks t ∧ Erdos1165.position coord t w = 0 ∧
      ∀ u ∈ Finset.Ico N_cut t, Erdos1165.position coord u w ≠ 0}
  have hF_congr : ∀ t, ∀ w₁ w₂, restr t w₁ = restr t w₂ → (w₁ ∈ F t ↔ w₂ ∈ F t) := by
    intro t w₁ w₂ h
    simp only [F, Set.mem_ofPred_eq, h]
    refine and_congr_right fun _ => ?_
    rw [position_congr h le_rfl]
    refine and_congr_right fun _ => forall₂_congr fun u hu => ?_
    rw [position_congr h (Finset.mem_Ico.mp hu).2.le]
  have hF_disj : (↑(Finset.Icc N_cut T₀) : Set ℕ).PairwiseDisjoint F := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    apply Set.disjoint_left.mpr
    intro w hw1 hw2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hw2.2.2 t₁ (Finset.mem_Ico.mpr ⟨ht₁.1, hlt⟩) hw1.2.1
    · exact hw1.2.2 t₂ (Finset.mem_Ico.mpr ⟨ht₂.1, hlt⟩) hw2.2.1
  obtain ⟨S₀, hS₀_ge, hS₀_bound⟩ := G_bad_bound T₀ hε8
  let S : ℕ := max a (max (T₀ + 2) S₀)
  have haS : a ≤ S := le_max_left _ _
  have hST₀ : T₀ + 2 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSS₀ : S₀ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hG_lt : μ (G_bad S T₀) < ENNReal.ofReal (ε / 8) := hS₀_bound S hSS₀
  refine ⟨S, haS, fun U hSU => ?_⟩
  have hstep_union : μ (miss j a ∩ miss S U) ≤
      (∑ t ∈ Finset.Icc N_cut T₀, μ (E_N ∩ F t ∩ miss S U)) +
        μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ := by
    have hsub1 : miss j a ∩ miss S U ⊆
        (⋃ t ∈ Finset.Icc N_cut T₀, (E_N ∩ F t ∩ miss S U)) ∪
          (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ := by
      intro w ⟨hw1, hw2⟩
      by_cases hF : w ∈ ⋃ t ∈ Finset.Icc N_cut T₀, F t
      · rw [Set.mem_iUnion₂] at hF
        obtain ⟨t, ht, hwt⟩ := hF
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, ht, ⟨hmiss_sub_EN hw1, hwt⟩, hw2⟩)
      · exact Or.inr hF
    refine (measure_mono hsub1).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add (measure_biUnion_finset_le _ _) le_rfl
  have hterm_le : ∀ t ∈ Finset.Icc N_cut T₀,
      μ (E_N ∩ F t ∩ miss S U) ≤
        μ (E_N ∩ F t) * μ (miss S U) + μ (F t) * μ (G_bad S T₀) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hsub_t : E_N ∩ F t ∩ miss S U ⊆
        ((E_N ∩ F t) ∩ shift t ⁻¹' miss S U) ∪ (F t ∩ shift t ⁻¹' G_bad S T₀) := by
      intro w ⟨⟨hwE, hwF⟩, hwM⟩
      by_cases hbad : shift t w ∈ G_bad S T₀
      · exact Or.inr ⟨hwF, hbad⟩
      · refine Or.inl ⟨⟨hwE, hwF⟩, ?_⟩
        exact (shift_miss_equiv ht.2 hST₀ hwF.1 hwF.2.1 hbad).mp hwM
    have hEF_congr : ∀ w₁ w₂, restr t w₁ = restr t w₂ →
        (w₁ ∈ E_N ∩ F t ↔ w₂ ∈ E_N ∩ F t) := by
      intro w₁ w₂ h
      exact and_congr (hEN_congr w₁ w₂ (restr_le_eq ht.1 h)) (hF_congr t w₁ w₂ h)
    have h1 : μ ((E_N ∩ F t) ∩ shift t ⁻¹' miss S U) = μ (E_N ∩ F t) * μ (miss S U) :=
      measure_inter_shift_of_restr_congr t _ hEF_congr (measurableSet_miss S U)
    have h2 : μ (F t ∩ shift t ⁻¹' G_bad S T₀) = μ (F t) * μ (G_bad S T₀) :=
      measure_inter_shift_of_restr_congr t _ (hF_congr t) (G_bad_measurable S T₀)
    refine (measure_mono hsub_t).trans ((measure_union_le _ _).trans ?_)
    rw [h1, h2]
  have hsum_EF : ∑ t ∈ Finset.Icc N_cut T₀, μ (E_N ∩ F t) ≤ μ E_N := by
    have hd : (↑(Finset.Icc N_cut T₀) : Set ℕ).PairwiseDisjoint (fun t => E_N ∩ F t) := by
      intro t₁ ht₁ t₂ ht₂ hne
      exact (hF_disj ht₁ ht₂ hne).mono Set.inter_subset_right Set.inter_subset_right
    have hm : ∀ t ∈ Finset.Icc N_cut T₀, MeasurableSet (E_N ∩ F t) := fun t _ =>
      hEN_meas.inter (measurableSet_of_restr_congr t _ (hF_congr t))
    rw [← measure_biUnion_finset hd hm]
    exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  have hsum_F : ∑ t ∈ Finset.Icc N_cut T₀, μ (F t) ≤ 1 := by
    have hm : ∀ t ∈ Finset.Icc N_cut T₀, MeasurableSet (F t) := fun t _ =>
      measurableSet_of_restr_congr t _ (hF_congr t)
    rw [← measure_biUnion_finset hF_disj hm]
    exact prob_le_one
  calc μ (miss j a ∩ miss S U)
      ≤ (∑ t ∈ Finset.Icc N_cut T₀, μ (E_N ∩ F t ∩ miss S U)) +
          μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ := hstep_union
    _ ≤ (∑ t ∈ Finset.Icc N_cut T₀, (μ (E_N ∩ F t) * μ (miss S U) + μ (F t) * μ (G_bad S T₀))) +
          μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ :=
        add_le_add (Finset.sum_le_sum hterm_le) le_rfl
    _ = (∑ t ∈ Finset.Icc N_cut T₀, μ (E_N ∩ F t)) * μ (miss S U) +
          (∑ t ∈ Finset.Icc N_cut T₀, μ (F t)) * μ (G_bad S T₀) +
          μ (⋃ t ∈ Finset.Icc N_cut T₀, F t)ᶜ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ μ E_N * μ (miss S U) + 1 * ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
        gcongr
    _ ≤ (μ (miss j a) + ENNReal.ofReal (ε / 8)) * μ (miss S U) +
          ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
        rw [one_mul]
        gcongr
    _ ≤ μ (miss j a) * μ (miss S U) + ENNReal.ofReal (ε / 8) * 1 +
          ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
        rw [add_mul]
        gcongr
        exact prob_le_one
    _ ≤ μ (miss j a) * μ (miss S U) + ENNReal.ofReal ε := by
        rw [mul_one, add_assoc, add_assoc]
        refine add_le_add le_rfl ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end HLOZH3.Mix

end MixSection


theorem OMA.solution : OMA.R_Erdos1166_erdos_1166_R1_H1_R1.H3 := by
  have h1 : HLOZH3.Chain.TargetH1 :=
    HLOZH3.Chain.main HLOZH3.Scale.solution HLOZH3.Mix.h2_proof
  obtain ⟨b, hb⟩ := h1
  have hbc := MeasureTheory.ae_eventually_notMem hb
  exact hbc.mono fun s hs M => by
    rw [Filter.eventually_atTop] at hs
    obtain ⟨J, hJ⟩ := hs
    have hnot := hJ (max J M) (le_max_left J M)
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    obtain ⟨m, hm, n, hpeak, hcard⟩ := hnot
    refine ⟨m, (le_max_right J M).trans (Finset.mem_Icc.mp hm).1, n, ?_, ?_, hcard⟩
    · intro x
      rw [← hpeak]
      exact HLOZH3.Scale.localTime_le_maxLocalTime _ n s x
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
        (fun i => Erdos1165.localTime (fun k (s : ℕ → ℤ × ℤ) => s k) n s
          (Erdos1165.position (fun k (s : ℕ → ℤ × ℤ) => s k) i s))
      refine ⟨Erdos1165.position (fun k (s : ℕ → ℤ × ℤ) => s k) i s, ?_⟩
      rw [← hpeak, ← hi]
