import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Logic.Function.DependsOn
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Floor

/-! # Molloy–Reed Phase 4 sparsification -/

/-
# Deterministic part of Molloy–Reed sparsification

Section 7.1 of *A Bound on the Total Chromatic Number* assigns trial colors to
uncolored vertices, then discards trials that would conflict or overload a
center. These lemmas isolate the rules that hold for every sequence of trials.
A separate probabilistic argument must show that some sequence leaves few
uncolored vertices in every distance-two neighborhood.
-/

namespace MolloyReed.Sparsification

open Finset SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

def Proper (c : V → Option P) : Prop :=
  ∀ v w a, G.Adj v w → c v = some a → c w ≠ some a

def Extends (seed c : V → Option P) : Prop :=
  ∀ v a, seed v = some a → c v = some a

/-- An incoming reject at `u` is caused by the color at the other endpoint. -/
def incomingRejects (c : V → Option P) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v => c v = some (label u v)

/-- Incoming rejects whose other endpoint was uncolored before Phase 4. -/
def newRejects (seed c : V → Option P) (u : V) : Finset V :=
  (incomingRejects G label c u).filter fun v => seed v = none

/-- Count trials matching their edge into `u` before discarding any trials. -/
def trialHits (c : V → Option P) (trial : V → P) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v => c v = none ∧ trial v = label u v

def Retains (seed c : V → Option P) (trial : V → P) (critical batch : ℕ) (v : V) : Prop :=
  c v = none ∧
    (∀ w, G.Adj v w → c w ≠ some (trial v)) ∧
    (∀ w, G.Adj v w → c w = none → trial w ≠ trial v) ∧
    ∀ u, G.Adj u v → trial v = label u v →
      (newRejects G label seed c u).card < critical ∧ (trialHits G label c trial u).card ≤ batch

noncomputable def round (seed c : V → Option P) (trial : V → P) (critical batch : ℕ) :
    V → Option P :=
  open Classical in
  fun v => if Retains G label seed c trial critical batch v then some (trial v) else c v

theorem round_extends (seed c : V → Option P) (trial : V → P) (critical batch : ℕ) :
    Extends c (round G label seed c trial critical batch) := by
  classical
  intro v a hc
  have h : ¬ Retains G label seed c trial critical batch v := fun h => by
    simpa [hc] using h.1
  simp [round, h, hc]

theorem round_proper (seed c : V → Option P) (trial : V → P) (critical batch : ℕ)
    (proper : Proper G c) : Proper G (round G label seed c trial critical batch) := by
  classical
  intro v w a hadj hv hw
  by_cases keepV : Retains G label seed c trial critical batch v
  · have colorV : trial v = a := by simpa [round, keepV] using hv
    by_cases keepW : Retains G label seed c trial critical batch w
    · have colorW : trial w = a := by simpa [round, keepW] using hw
      exact keepV.2.2.1 w hadj keepW.1 (colorW.trans colorV.symm)
    · have hc : c w = some a := by simpa [round, keepW] using hw
      exact keepV.2.1 w hadj (hc.trans (congrArg some colorV.symm))
  · have hc : c v = some a := by simpa [round, keepV] using hv
    by_cases keepW : Retains G label seed c trial critical batch w
    · have colorW : trial w = a := by simpa [round, keepW] using hw
      exact keepW.2.1 v hadj.symm (hc.trans (congrArg some colorW.symm))
    · exact proper v w a hadj hc (by simpa [round, keepW] using hw)

theorem newRejects_round_card_le (seed c : V → Option P) (trial : V → P)
    (critical batch : ℕ) (u : V) :
    (newRejects G label seed (round G label seed c trial critical batch) u).card ≤
      max (newRejects G label seed c u).card (critical + batch) := by
  classical
  let old := newRejects G label seed c u
  let fresh := newRejects G label seed (round G label seed c trial critical batch) u \ old
  have freshHit {v : V} (hv : v ∈ fresh) :
      Retains G label seed c trial critical batch v ∧ v ∈ trialHits G label c trial u := by
    obtain ⟨after, notOld⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨incoming, wasUncolored⟩ := Finset.mem_filter.mp after
    obtain ⟨neighbor, hColor⟩ := Finset.mem_filter.mp incoming
    by_cases keep : Retains G label seed c trial critical batch v
    · have hMatch : trial v = label u v := by simpa [round, keep] using hColor
      exact ⟨keep, Finset.mem_filter.mpr ⟨neighbor, keep.1, hMatch⟩⟩
    · have hOld : c v = some (label u v) := by simpa [round, keep] using hColor
      exact (notOld (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨neighbor, hOld⟩, wasUncolored⟩)).elim
  have hUnion : newRejects G label seed (round G label seed c trial critical batch) u ⊆ old ∪ fresh := by
    intro v hv
    by_cases h : v ∈ old
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
  have hSum := (Finset.card_le_card hUnion).trans (Finset.card_union_le old fresh)
  by_cases hEmpty : fresh.Nonempty
  · obtain ⟨v, hv⟩ := hEmpty
    obtain ⟨keep, hit⟩ := freshHit hv
    obtain ⟨hAdj, _, matchColor⟩ := Finset.mem_filter.mp hit
    have bounds := keep.2.2.2 u ((G.mem_neighborFinset u v).mp hAdj) matchColor
    have hBatch : fresh.card ≤ batch :=
      (Finset.card_le_card fun _ h => (freshHit h).2).trans bounds.2
    exact hSum.trans ((Nat.add_le_add bounds.1.le hBatch).trans (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Finset.card_empty, Nat.add_zero] at hSum
    exact hSum.trans (le_max_left _ _)

noncomputable def run (seed c : V → Option P) (trials : List (V → P)) (critical batch : ℕ) : V → Option P :=
  trials.foldl (fun state trial => round G label seed state trial critical batch) c

theorem run_extends (seed c : V → Option P) (trials : List (V → P))
    (critical batch : ℕ) : Extends c (run G label seed c trials critical batch) := by
  induction trials generalizing c with
  | nil => exact fun _ _ h => h
  | cons trial trials ih =>
    exact fun v a h => ih _ v a (round_extends G label seed c trial critical batch v a h)

theorem run_proper (seed c : V → Option P) (trials : List (V → P))
    (critical batch : ℕ) (proper : Proper G c) :
    Proper G (run G label seed c trials critical batch) := by
  induction trials generalizing c with
  | nil => exact proper
  | cons trial trials ih =>
    exact ih _ (round_proper G label seed c trial critical batch proper)

theorem run_newRejects_card_le (seed c : V → Option P) (trials : List (V → P))
    (critical batch : ℕ) (u : V) (hInitial : (newRejects G label seed c u).card ≤ critical + batch) :
    (newRejects G label seed (run G label seed c trials critical batch) u).card ≤ critical + batch := by
  induction trials generalizing c with
  | nil => exact hInitial
  | cons trial trials ih =>
    exact ih _ ((newRejects_round_card_le G label seed c trial critical batch u).trans
      (max_le hInitial le_rfl))

/-- The reject budget is independent of the number of rounds. -/
theorem run_incomingRejects_card_le (seed : V → Option P) (trials : List (V → P))
    (critical batch : ℕ) (u : V) :
    (incomingRejects G label (run G label seed seed trials critical batch) u).card ≤
      (incomingRejects G label seed u).card + (critical + batch) := by
  classical
  let final := run G label seed seed trials critical batch
  have hZero : newRejects G label seed seed u = ∅ := by
    ext v
    cases h : seed v <;> simp [newRejects, incomingRejects, h]
  have hNew : (newRejects G label seed final u).card ≤ critical + batch :=
    run_newRejects_card_le G label seed seed trials critical batch u (by simp [hZero])
  have hSub : incomingRejects G label final u ⊆
      incomingRejects G label seed u ∪ newRejects G label seed final u := by
    intro v hv
    obtain ⟨adj, hColor⟩ := Finset.mem_filter.mp hv
    cases hSeed : seed v with
    | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hSeed⟩)
    | some a =>
      have hExt := run_extends G label seed seed trials critical batch v a hSeed
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨adj, hSeed.trans (hExt.symm.trans hColor)⟩)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hNew _))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem edist_le_two_of_adj {u v : V} (h : G.Adj u v) : G.edist u v ≤ 2 := by
  rw [G.edist_eq_one_iff_adj.mpr h]
  decide

omit [Fintype V] [DecidableRel G.Adj] in
private theorem edist_le_two_of_common_neighbor {u v w : V}
    (hv : G.Adj v u) (hw : G.Adj u w) : G.edist v w ≤ 2 := by
  simpa [G.edist_eq_one_iff_adj.mpr hv, G.edist_eq_one_iff_adj.mpr hw, one_add_one_eq_two] using
    (G.edist_triangle (u := v) (v := u) (w := w))

/-- A round only reads colors and trials at graph distance at most two from
the output vertex. This holds across components by using extended distance. -/
theorem round_local (seed₁ seed₂ c₁ c₂ : V → Option P) (trial₁ trial₂ : V → P)
    (critical batch : ℕ) (v : V)
    (hSeed : ∀ w, G.edist v w ≤ 2 → seed₁ w = seed₂ w)
    (hColor : ∀ w, G.edist v w ≤ 2 → c₁ w = c₂ w)
    (hTrial : ∀ w, G.edist v w ≤ 2 → trial₁ w = trial₂ w) :
    round G label seed₁ c₁ trial₁ critical batch v = round G label seed₂ c₂ trial₂ critical batch v := by
  classical
  have here : G.edist v v ≤ 2 := by simp
  have counts (u : V) (adj : G.Adj u v) :
      newRejects G label seed₁ c₁ u = newRejects G label seed₂ c₂ u ∧
      trialHits G label c₁ trial₁ u = trialHits G label c₂ trial₂ u := by
    constructor <;> ext w <;> by_cases h : G.Adj u w
    · have near := edist_le_two_of_common_neighbor G adj.symm h
      simp [newRejects, incomingRejects, h, hSeed w near, hColor w near]
    · simp [newRejects, incomingRejects, h]
    · have near := edist_le_two_of_common_neighbor G adj.symm h
      simp [trialHits, h, hColor w near, hTrial w near]
    · simp [trialHits, h]
  have hKeep : Retains G label seed₁ c₁ trial₁ critical batch v ↔
      Retains G label seed₂ c₂ trial₂ critical batch v := by
    unfold Retains
    rw [hColor v here, hTrial v here]
    constructor <;> rintro ⟨hv, old, concurrent, capacity⟩ <;> refine ⟨hv, ?_, ?_, ?_⟩
    · intro w h
      simpa only [hColor w (edist_le_two_of_adj G h)] using old w h
    · intro w h uncolored
      have near := edist_le_two_of_adj G h
      simpa only [hTrial w near] using concurrent w h ((hColor w near).trans uncolored)
    · intro u adj hit
      simpa only [(counts u adj).1, (counts u adj).2] using capacity u adj hit
    · intro w h
      simpa only [← hColor w (edist_le_two_of_adj G h)] using old w h
    · intro w h uncolored
      have near := edist_le_two_of_adj G h
      simpa only [← hTrial w near] using concurrent w h ((hColor w near).symm.trans uncolored)
    · intro u adj hit
      simpa only [← (counts u adj).1, ← (counts u adj).2] using capacity u adj hit
  simp [round, hKeep, hTrial v here, hColor v here]

/-- After `t` rounds a vertex only depends on trials within distance `2t`.
The paired lists give corresponding trials for the same rounds. -/
theorem run_local (seed₁ seed₂ c₁ c₂ : V → Option P) (trials₁ trials₂ : List (V → P))
    (critical batch : ℕ) (v : V)
    (hSeed : ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → seed₁ w = seed₂ w)
    (hColor : ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → c₁ w = c₂ w)
    (hTrials : List.Forall₂
      (fun f g => ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → f w = g w) trials₁ trials₂) :
    run G label seed₁ c₁ trials₁ critical batch v = run G label seed₂ c₂ trials₂ critical batch v := by
  induction trials₁ generalizing trials₂ c₁ c₂ with
  | nil =>
    cases hTrials
    exact hColor v (by simp)
  | cons f fs ih =>
    cases hTrials with
    | @cons _ g _ gs hfg hRest =>
      have narrow (w : V) (hw : G.edist v w ≤ (↑(2 * fs.length) : ℕ∞)) :
          G.edist v w ≤ (↑(2 * (f :: fs).length) : ℕ∞) := by
        exact hw.trans (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_succ fs.length))
      change run G label seed₁ (round G label seed₁ c₁ f critical batch) fs critical batch v =
        run G label seed₂ (round G label seed₂ c₂ g critical batch) gs critical batch v
      apply ih _ _ _ (fun w hw => hSeed w (narrow w hw))
      · intro w hw
        have around (x : V) (hx : G.edist w x ≤ 2) :
            G.edist v x ≤ (↑(2 * (f :: fs).length) : ℕ∞) := by
          have hDist := (G.edist_triangle (u := v) (v := w) (w := x)).trans (add_le_add hw hx)
          simpa [List.length_cons, Nat.mul_succ, Nat.cast_add] using hDist
        exact round_local G label seed₁ seed₂ c₁ c₂ f g critical batch w
          (fun x hx => hSeed x (around x hx)) (fun x hx => hColor x (around x hx))
          (fun x hx => hfg x (around x hx))
      · exact hRest.imp (fun _ _ h w hw => h w (narrow w hw))

/-- The uncolored vertices at distance at most two, excluding the center. -/
noncomputable def uncoloredNear (c : V → Option P) (v : V) : Finset V :=
  open Classical in
  Finset.univ.filter fun w => c w = none ∧ w ≠ v ∧ G.edist v w ≤ 2

omit [DecidableEq P] [DecidableRel G.Adj] in
/-- The distance-based count agrees with the adjacency formulation of Phase 4. -/
theorem uncoloredNear_card_eq (c : V → Option P) (v : V) :
    (uncoloredNear G c v).card =
      {w | c w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)}.ncard := by
  have hSet : (uncoloredNear G c v : Set V) =
      {w | c w = none ∧ w ≠ v ∧ (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)} := by
    ext w
    simp only [uncoloredNear, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hw, hne, hDist⟩ => ⟨hw, hne, ?_⟩, fun ⟨hw, hne, hNear⟩ => ⟨hw, hne, ?_⟩⟩
    · rcases lt_or_eq_of_le hDist with hLt | hTwo
      · exact Or.inl
          ((G.edist_le_one_iff_adj_or_eq.mp (ENat.lt_two_iff.mp hLt)).resolve_right hne.symm)
      · obtain ⟨u, hu⟩ := (G.edist_eq_two_iff.mp hTwo).2.2
        obtain ⟨hv, hw⟩ := G.mem_commonNeighbors.mp hu
        exact Or.inr ⟨u, hv.symm, hw.symm⟩
    · rcases hNear with hAdj | ⟨u, hv, hw⟩
      · exact edist_le_two_of_adj G hAdj
      · exact edist_le_two_of_common_neighbor G hv.symm hw
  rw [← hSet, Set.ncard_coe_finset]

/-- Each bad sparsification event after `t` rounds reads only trials within
distance `2t + 2` of the center whose uncolored vertices are counted. -/
theorem run_uncoloredNear_local (seed : V → Option P) (trials₁ trials₂ : List (V → P))
    (critical batch : ℕ) (v : V)
    (hTrials : List.Forall₂
      (fun f g => ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) + 2 → f w = g w)
      trials₁ trials₂) :
    uncoloredNear G (run G label seed seed trials₁ critical batch) v =
      uncoloredNear G (run G label seed seed trials₂ critical batch) v := by
  ext w
  simp only [uncoloredNear, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hNear : G.edist v w ≤ 2
  · have hRun : run G label seed seed trials₁ critical batch w =
        run G label seed seed trials₂ critical batch w := by
      apply run_local G label seed seed seed seed trials₁ trials₂ critical batch w
        (fun _ _ => rfl) (fun _ _ => rfl)
      refine hTrials.imp (fun _ _ h x hx => h x ?_)
      exact (G.edist_triangle (u := v) (v := w) (w := x)).trans
        ((add_le_add hNear hx).trans_eq (add_comm _ _))
    rw [hRun]
  · simp [hNear]

/-- Vertices at extended graph distance at most a finite radius. -/
noncomputable def closedBall (r : ℕ) (v : V) : Finset V :=
  open Classical in
  Finset.univ.filter fun w => G.edist v w ≤ (r : ℕ∞)

omit [DecidableEq P] [DecidableRel G.Adj] in
@[simp] theorem mem_closedBall {r : ℕ} {v w : V} :
    w ∈ closedBall G r v ↔ G.edist v w ≤ (r : ℕ∞) := by
  simp [closedBall]

omit [DecidableEq P] in
theorem closedBall_card_le (d : ℕ) (maxDegree : ∀ v, G.degree v ≤ d) (r : ℕ) (v : V) :
    (closedBall G r v).card ≤ (d + 1) ^ r := by
  classical
  induction r generalizing v with
  | zero =>
    have hBall : closedBall G 0 v = {v} := by
      ext w
      simp [G.edist_eq_zero_iff, eq_comm]
    simp [hBall]
  | succ r ih =>
    let centers := insert v (G.neighborFinset v)
    have hSub : closedBall G (r + 1) v ⊆ centers.biUnion (closedBall G r) := by
      intro w hw
      rw [mem_closedBall] at hw
      obtain ⟨path, hLen⟩ := G.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hw)
      cases path with
      | nil => exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_self _ _, by simp⟩
      | cons hAdj path =>
        refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_of_mem
          ((G.mem_neighborFinset _ _).mpr hAdj), (mem_closedBall G).mpr ?_⟩
        rw [← hLen, Walk.length_cons] at hw
        exact path.edist_le.trans (by
          exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast hw))
    have hCenters : centers.card ≤ d + 1 := by
      dsimp only [centers]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (by simpa using maxDegree v) 1)
    rw [pow_succ, Nat.mul_comm]
    exact (Finset.card_le_card hSub).trans
      ((Finset.card_biUnion_le_card_mul _ _ _ fun w _ => ih w).trans
        (Nat.mul_le_mul_right _ hCenters))

omit [DecidableEq P] [DecidableRel G.Adj] in
theorem closedBall_disjoint {r : ℕ} {v w : V} (hFar : (↑(r + r) : ℕ∞) < G.edist v w) :
    Disjoint (closedBall G r v) (closedBall G r w) := by
  refine Finset.disjoint_left.mpr fun x hv hw => hFar.not_ge ?_
  rw [mem_closedBall, G.edist_comm (u := w)] at hw
  exact (G.edist_triangle (u := v) (v := x) (w := w)).trans
    (by simpa only [Nat.cast_add] using add_le_add ((mem_closedBall G).mp hv) hw)

end MolloyReed.Sparsification

namespace MolloyReed

open Finset

/-- Each distinct color appearing twice under `c` pays for one permanently
unused color in the palette, provided the neighborhood size is at most the
palette size. The argument holds for every extension `p` of `c`. -/
theorem persistent_reserve_of_repeated_colors {V P : Type*}
    [DecidableEq V] [DecidableEq P] [Fintype P]
    (neighbors : Finset V) (c p : V → Option P) (repeated : Finset P)
    (extension : ∀ v a, c v = some a → p v = some a)
    (size : neighbors.card ≤ Fintype.card P)
    (witnesses : ∀ a ∈ repeated, ∃ v ∈ neighbors, ∃ w ∈ neighbors,
      v ≠ w ∧ c v = some a ∧ c w = some a) :
    repeated.card ≤ {a : P | ∀ v ∈ neighbors, p v ≠ some a}.ncard := by
  classical
  have hPair (a : {a // a ∈ repeated}) : ∃ v w : V,
      v ∈ neighbors ∧ w ∈ neighbors ∧ v ≠ w ∧
        c v = some a.val ∧ c w = some a.val := by
    obtain ⟨v, hv, w, hw, hne, hvc, hwc⟩ := witnesses a.val a.property
    exact ⟨v, w, hv, hw, hne, hvc, hwc⟩
  choose first second h using hPair
  let omitted := repeated.attach.image first
  have hInj : Function.Injective first := by
    intro a b hab
    apply Subtype.ext
    exact Option.some.inj ((h a).2.2.2.1.symm.trans
      ((congrArg c hab).trans (h b).2.2.2.1))
  have hCard : omitted.card = repeated.card := by
    rw [show omitted = repeated.attach.image first from rfl,
      Finset.card_image_of_injective _ hInj, Finset.card_attach]
  have hOmitted : omitted ⊆ neighbors := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact (h a).1
  have hSecond (a : {a // a ∈ repeated}) : second a ∉ omitted := by
    intro hmem
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
    have hab : a = b := Subtype.ext <| Option.some.inj <|
      (h a).2.2.2.2.symm.trans ((congrArg c hb.symm).trans (h b).2.2.2.1)
    exact (h a).2.2.1 (hab ▸ hb)
  let used := (Finset.univ : Finset P).filter fun a => ∃ v ∈ neighbors, p v = some a
  let someEmbedding : P ↪ Option P := ⟨some, fun _ _ h => Option.some.inj h⟩
  have hUsed : used.map someEmbedding ⊆ (neighbors \ omitted).image p := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨v, hv, hpv⟩ := (Finset.mem_filter.mp ha).2
    by_cases homit : v ∈ omitted
    · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp homit
      have hpFirst : p (first b) = some b.val := extension _ _ (h b).2.2.2.1
      have hab : b.val = a := Option.some.inj (hpFirst.symm.trans ((congrArg p hb).trans hpv))
      exact Finset.mem_image.mpr ⟨second b,
        Finset.mem_sdiff.mpr ⟨(h b).2.1, hSecond b⟩,
        (extension _ _ (h b).2.2.2.2).trans (congrArg some hab)⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, homit⟩, hpv⟩
  have hCount : used.card ≤ (neighbors \ omitted).card := by
    simpa using (Finset.card_le_card hUsed).trans Finset.card_image_le
  have hSubtract : (neighbors \ omitted).card + repeated.card = neighbors.card := by
    rw [← hCard, Finset.card_sdiff_add_card_eq_card hOmitted]
  have hAvail : (↑(usedᶜ) : Set P) = {a : P | ∀ v ∈ neighbors, p v ≠ some a} := by
    ext a
    simp [used]
  rw [← hAvail, Set.ncard_coe_finset, Finset.card_compl]
  omega

/-- The repeated colors of Phase 3 imply the persistent reserve used by the
first Molloy–Reed reduction hypothesis. -/
theorem graph_reserve_from_repeated_colors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (regular : G.IsRegularOfDegree d)
    (c : V → Option (Fin (d + 1)))
    (repeats : ∀ v, c v = none → ∃ repeated : Finset (Fin (d + 1)),
      d / 1024 ≤ repeated.card ∧
      ∀ a ∈ repeated, ∃ w ∈ G.neighborFinset v, ∃ x ∈ G.neighborFinset v,
        w ≠ x ∧ c w = some a ∧ c x = some a) :
    ∀ p : V → Option (Fin (d + 1)), (∀ v a, c v = some a → p v = some a) →
      ∀ v, p v = none → d / 1024 ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard := by
  intro p hExtension v hp
  have hc : c v = none := by
    cases h : c v with
    | none => rfl
    | some a => have := hExtension v a h; simp [hp] at this
  obtain ⟨repeated, count, witnesses⟩ := repeats v hc
  have degreeBound : (G.neighborFinset v).card ≤ Fintype.card (Fin (d + 1)) := by
    rw [G.card_neighborFinset_eq_degree, regular.degree_eq, Fintype.card_fin]
    exact Nat.le_succ d
  exact count.trans (by
    simpa only [G.mem_neighborFinset] using
      persistent_reserve_of_repeated_colors (G.neighborFinset v) c p repeated hExtension degreeBound witnesses)

/-- The square-root bound of the sparsification phase is eventually less
than half the reserve of color choices. -/
theorem sparse_neighborhood_below_reserve {d k : ℕ}
    (large : 2049 ^ 2 ≤ d) (sparse : k ≤ d.sqrt) : 2 * k < d / 1024 := by
  have hSqrt : 2049 ≤ d.sqrt := Nat.le_sqrt'.mpr large
  have hSquare : 2049 * d.sqrt ≤ d :=
    (Nat.mul_le_mul_right d.sqrt hSqrt).trans (Nat.sqrt_le d)
  have hDiv : 2 * d.sqrt + 1 ≤ d / 1024 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
    omega
  omega

end MolloyReed

/- The symmetric Lovász Local Lemma for a finite family of measurable
events, with independence stated against joint avoidance of nonneighbors. -/

namespace MolloyReed

open MeasureTheory ProbabilityTheory

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Outcomes outside every event indexed by `s`. -/
def avoidEvents (A : ι → Set Ω) (s : Finset ι) : Set Ω :=
  {ω | ∀ i ∈ s, ω ∉ A i}

omit [MeasurableSpace Ω] in
private theorem avoid_insert [DecidableEq ι] (A : ι → Set Ω) (s : Finset ι) (i : ι) :
    avoidEvents A (insert i s) = avoidEvents A s \ A i := by
  ext ω
  simp only [avoidEvents, Set.mem_ofPred_eq, Set.mem_sdiff, Finset.mem_insert]
  constructor
  · exact fun h => ⟨fun j hj => h j (Or.inr hj), h i (Or.inl rfl)⟩
  · rintro ⟨hs, hi⟩ j (rfl | hj)
    · exact hi
    · exact hs j hj

private theorem avoid_insert_lower [DecidableEq ι] (A : ι → Set Ω) (s : Finset ι) (i : ι)
    (hmeas : MeasurableSet (A i)) (x : ℝ)
    (h : μ.real (A i ∩ avoidEvents A s) ≤ x * μ.real (avoidEvents A s)) :
    (1 - x) * μ.real (avoidEvents A s) ≤ μ.real (avoidEvents A (insert i s)) := by
  rw [avoid_insert]
  have hSplit := measureReal_inter_add_sdiff (μ := μ) (s := avoidEvents A s) hmeas
  rw [Set.inter_comm] at hSplit
  rw [sub_mul, one_mul]
  linarith

private theorem avoid_union_lower [DecidableEq ι] (A : ι → Set Ω) (s t : Finset ι)
    (hDisjoint : Disjoint s t) (hmeas : ∀ i, MeasurableSet (A i)) (x : ℝ) (hx : x ≤ 1)
    (hBound : ∀ u ⊂ s ∪ t, ∀ i, i ∉ u →
      μ.real (A i ∩ avoidEvents A u) ≤ x * μ.real (avoidEvents A u)) :
    (1 - x) ^ t.card * μ.real (avoidEvents A s) ≤ μ.real (avoidEvents A (s ∪ t)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    obtain ⟨his, hDisjoint'⟩ := Finset.disjoint_insert_right.mp hDisjoint
    have hiUnion : i ∉ s ∪ t := by simp [his, hi]
    rw [Finset.union_insert] at hBound ⊢
    have hStrict := Finset.ssubset_insert hiUnion
    have hSmaller := ih hDisjoint' (fun u hu => hBound u (hu.trans hStrict))
    have hStep := avoid_insert_lower A (s ∪ t) i (hmeas i) x
      (hBound (s ∪ t) hStrict i hiUnion)
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hSmaller (sub_nonneg.mpr hx)).trans hStep

/-- The symmetric finite local lemma with the standard bound
`x * (1 - x)^D` on the probability of each event. -/
theorem exists_avoid_of_local_lemma [Fintype ι] (A : ι → Set Ω) (neighbors : ι → Finset ι)
    (hmeas : ∀ i, MeasurableSet (A i)) (D : ℕ) (hDegree : ∀ i, (neighbors i).card ≤ D)
    (x : ℝ) (hx : 0 < x) (hx₁ : x < 1)
    (hSmall : ∀ i, μ.real (A i) ≤ x * (1 - x) ^ D)
    (hIndep : ∀ i s, i ∉ s → Disjoint s (neighbors i) → IndepSet (A i) (avoidEvents A s) μ) :
    ∃ ω, ∀ i, ω ∉ A i := by
  classical
  have hBase : 0 < 1 - x := sub_pos.mpr hx₁
  have hBound (s : Finset ι) (i : ι) (hi : i ∉ s) :
      μ.real (A i ∩ avoidEvents A s) ≤ x * μ.real (avoidEvents A s) := by
    induction s using Finset.strongInductionOn generalizing i with
    | _ s ih =>
      let far := s \ neighbors i
      let near := s ∩ neighbors i
      have hUnion : far ∪ near = s := Finset.sdiff_union_inter _ _
      have hSep : Disjoint far near := Finset.disjoint_sdiff_inter _ _
      have hStep := avoid_union_lower A far near hSep hmeas x hx₁.le
        (fun u hu j hj => ih u (hUnion ▸ hu) j hj)
      rw [hUnion] at hStep
      have hCard : near.card ≤ D :=
        (Finset.card_le_card Finset.inter_subset_right).trans (hDegree i)
      have hPow := pow_le_pow_of_le_one hBase.le (by linarith : 1 - x ≤ 1) hCard
      have hSub : far ⊆ s := Finset.sdiff_subset
      have hInter : μ.real (A i ∩ avoidEvents A far) = μ.real (A i) * μ.real (avoidEvents A far) := by
        simp only [Measure.real,
          (hIndep i far (fun h => hi (hSub h)) Finset.sdiff_disjoint).measure_inter_eq_mul,
          ENNReal.toReal_mul]
      calc
        μ.real (A i ∩ avoidEvents A s) ≤ μ.real (A i ∩ avoidEvents A far) :=
          measureReal_mono (Set.inter_subset_inter_right _ (fun _ h j hj => h j (hSub hj)))
        _ = μ.real (A i) * μ.real (avoidEvents A far) := hInter
        _ ≤ (x * (1 - x) ^ near.card) * μ.real (avoidEvents A far) :=
          mul_le_mul_of_nonneg_right ((hSmall i).trans (mul_le_mul_of_nonneg_left hPow hx.le))
            measureReal_nonneg
        _ ≤ x * μ.real (avoidEvents A s) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hStep hx.le
  have hAll := avoid_union_lower (μ := μ) A ∅ Finset.univ (by simp)
    hmeas x hx₁.le (fun u _ => hBound u)
  have hPos : 0 < μ.real (avoidEvents A Finset.univ) := by
    rw [Finset.empty_union] at hAll
    apply lt_of_lt_of_le _ hAll
    exact mul_pos (pow_pos hBase _) (by simp [avoidEvents, Measure.real])
  obtain ⟨ω, hω⟩ := nonempty_of_measureReal_ne_zero hPos.ne'
  exact ⟨ω, fun i => hω i (Finset.mem_univ i)⟩

end MolloyReed

/- For independent trial colors, a bad sparsification event is jointly
independent of the events outside its dependency neighborhood. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph

variable {V P : Type*} [Fintype V] [Fintype P] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- The trials are indexed by vertex and round in the sample space, and
passed to the coloring procedure in round order. -/
def badSparsification (seed : V → Option P) (t critical batch limit : ℕ) (v : V) :
    Set (V → Fin t → P) :=
  {x | limit < (uncoloredNear G
    (run G label seed seed (List.ofFn fun i w => x w i) critical batch) v).card}

omit [Fintype P] in
theorem badSparsification_dependsOn (seed : V → Option P) (t critical batch limit : ℕ) (v : V) :
    DependsOn (fun x => x ∈ badSparsification G label seed t critical batch limit v)
      (closedBall G (2 * t + 2) v : Set V) := by
  intro x y hxy
  have hLists : List.Forall₂ (fun f g : V → P => ∀ w,
      G.edist v w ≤ (↑(2 * t) : ℕ∞) + 2 → f w = g w)
      (List.ofFn fun i w => x w i) (List.ofFn fun i w => y w i) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp, ?_⟩
    intro i hi₁ hi₂ w hw
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hEq := hxy w ((mem_closedBall G).mpr (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hw))
    exact congrFun hEq ⟨i, by simpa using hi₁⟩
  have hNear := run_uncoloredNear_local G label seed (List.ofFn fun i w => x w i)
    (List.ofFn fun i w => y w i) critical batch v (by simpa only [List.length_ofFn] using hLists)
  simp only [badSparsification, Set.mem_ofPred_eq, hNear]

/-- Events supported on disjoint sets of independent coordinates are independent. -/
theorem indepSet_of_dependsOn {α Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    {μ : Measure Ω} (X : V → Ω → α) (hX : iIndepFun X μ) (hMeas : ∀ v, Measurable (X v))
    (s t : Finset V) (hDisjoint : Disjoint s t) (A B : Set (V → α))
    (hA : DependsOn (fun x => x ∈ A) (s : Set V))
    (hB : DependsOn (fun x => x ∈ B) (t : Set V)) :
    IndepSet {ω | (fun v => X v ω) ∈ A} {ω | (fun v => X v ω) ∈ B} μ := by
  obtain ⟨a, ha⟩ := dependsOn_iff_exists_comp.mp hA
  obtain ⟨b, hb⟩ := dependsOn_iff_exists_comp.mp hB
  let := hX.isProbabilityMeasure
  have h := (indepFun_iff_indepSet_preimage
    (measurable_pi_lambda (fun ω (i : s) => X i ω) (fun i => hMeas i))
    (measurable_pi_lambda (fun ω (i : t) => X i ω) (fun i => hMeas i))).mp
    (hX.indepFun_finset s t hDisjoint hMeas) {x | a x} {x | b x}
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  have haSet : {ω | (fun v => X v ω) ∈ A} = (fun ω (i : s) => X i ω) ⁻¹' {x | a x} := by
    ext ω
    change (fun v => X v ω) ∈ A ↔ a (fun (i : s) => X i ω)
    rw [congrFun ha (fun v => X v ω)]
    rfl
  have hbSet : {ω | (fun v => X v ω) ∈ B} = (fun ω (i : t) => X i ω) ⁻¹' {x | b x} := by
    ext ω
    change (fun v => X v ω) ∈ B ↔ b (fun (i : t) => X i ω)
    rw [congrFun hb (fun v => X v ω)]
    rfl
  rwa [← haSet, ← hbSet] at h

/-- Each bad event is independent of avoiding any collection whose centers
are farther than twice the trial radius. -/
theorem badSparsification_indep_avoidance {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace P] [MeasurableSingletonClass P] {μ : Measure Ω}
    (seed : V → Option P) (t critical batch limit : ℕ)
    (X : V → Ω → Fin t → P) (hX : iIndepFun X μ) (hMeas : ∀ v, Measurable (X v))
    (v : V) (centers : Finset V)
    (hFar : ∀ w ∈ centers, (↑((2 * t + 2) + (2 * t + 2)) : ℕ∞) < G.edist v w) :
    IndepSet
      {ω | (fun w => X w ω) ∈ badSparsification G label seed t critical batch limit v}
      {ω | ∀ w ∈ centers, (fun u => X u ω) ∉ badSparsification G label seed t critical batch limit w}
      μ := by
  classical
  let ball := closedBall G (2 * t + 2)
  let outside := centers.biUnion ball
  have hDisjoint : Disjoint (ball v) outside := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    obtain ⟨w, hw, hu''⟩ := Finset.mem_biUnion.mp hu'
    exact Finset.disjoint_left.mp (closedBall_disjoint G (hFar w hw)) hu hu''
  let avoidance : Set (V → Fin t → P) :=
    {x | ∀ w ∈ centers, x ∉ badSparsification G label seed t critical batch limit w}
  have hAvoidance : DependsOn (fun x => x ∈ avoidance) (outside : Set V) := by
    intro x y hxy
    apply propext
    have hLocal w (hw : w ∈ centers) :=
      badSparsification_dependsOn G label seed t critical batch limit w
        (x := x) (y := y) (fun u hu => hxy u (Finset.mem_biUnion.mpr ⟨w, hw, hu⟩))
    exact ⟨fun h w hw => (congrArg Not (hLocal w hw)) ▸ h w hw,
      fun h w hw => (congrArg Not (hLocal w hw)).symm ▸ h w hw⟩
  exact indepSet_of_dependsOn X hX hMeas (ball v) outside hDisjoint
    (badSparsification G label seed t critical batch limit v) avoidance
    (badSparsification_dependsOn G label seed t critical batch limit v) hAvoidance

/-- Small per-vertex failure probabilities yield one sequence of trials that
meets the survivor bound at every vertex. -/
theorem exists_sparse_trials_of_bad_prob {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace P] [MeasurableSingletonClass P] {μ : Measure Ω}
    (seed : V → Option P) (t critical batch limit d : ℕ)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (X : V → Ω → Fin t → P) (hX : iIndepFun X μ) (hMeas : ∀ v, Measurable (X v))
    (x : ℝ) (hx : 0 < x) (hx₁ : x < 1)
    (hSmall : ∀ v,
      μ.real {ω | (fun w => X w ω) ∈ badSparsification G label seed t critical batch limit v} ≤
        x * (1 - x) ^ ((d + 1) ^ ((2 * t + 2) + (2 * t + 2)))) :
    ∃ trials : List (V → P), trials.length = t ∧
      ∀ v, (uncoloredNear G (run G label seed seed trials critical batch) v).card ≤ limit := by
  let := hX.isProbabilityMeasure
  let A (v : V) := {ω | (fun w => X w ω) ∈ badSparsification G label seed t critical batch limit v}
  let r := (2 * t + 2) + (2 * t + 2)
  have hEvent (v : V) : MeasurableSet (A v) :=
    (Set.to_countable (badSparsification G label seed t critical batch limit v)).measurableSet.preimage
      (measurable_pi_lambda (fun ω w => X w ω) hMeas)
  have hIndep (v : V) (s : Finset V) (_ : v ∉ s) (hSep : Disjoint s (closedBall G r v)) :
      IndepSet (A v) (avoidEvents A s) μ := by
    apply badSparsification_indep_avoidance G label seed t critical batch limit X hX hMeas v s
    intro w hw
    exact lt_of_not_ge fun hNear => Finset.disjoint_left.mp hSep hw ((mem_closedBall G).mpr hNear)
  obtain ⟨ω, hGood⟩ := exists_avoid_of_local_lemma A (closedBall G r)
    hEvent ((d + 1) ^ r) (closedBall_card_le G d maxDegree r) x hx hx₁ hSmall hIndep
  exact ⟨List.ofFn (fun i w => X w ω i), List.length_ofFn, fun v => Nat.le_of_not_gt (hGood v)⟩

/-- Independent uniform choices at every vertex and in every round. -/
noncomputable def uniformTrials (V P : Type*) [Fintype V] [Fintype P] [Nonempty P]
    [MeasurableSpace P] (t : ℕ) : Measure (V → Fin t → P) :=
  Measure.pi (fun _ : V => Measure.pi fun _ : Fin t => (PMF.uniformOfFintype P).toMeasure)

/-- A probability bound in terms of the degree and the number of rounds
suffices for the uniform trial process. -/
theorem exists_sparse_trials_of_uniform_bound [Nonempty P]
    [MeasurableSpace P] [MeasurableSingletonClass P]
    (seed : V → Option P) (t critical batch limit d : ℕ)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (hSmall : ∀ v, (uniformTrials V P t).real (badSparsification G label seed t critical batch limit v) ≤
      1 / (4 * (((d + 1 : ℕ) : ℝ) ^ ((2 * t + 2) + (2 * t + 2)) + 1))) :
    ∃ trials : List (V → P), trials.length = t ∧
      ∀ v, (uncoloredNear G (run G label seed seed trials critical batch) v).card ≤ limit := by
  let D := (d + 1) ^ ((2 * t + 2) + (2 * t + 2))
  let x : ℝ := 1 / (2 * ((D : ℝ) + 1))
  have hDen : 0 < 2 * ((D : ℝ) + 1) := by positivity
  have hx : 0 < x := one_div_pos.mpr hDen
  have hx₁ : x < 1 := by
    apply (div_lt_iff₀ hDen).mpr
    have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
    linarith
  have hDx : (D : ℝ) * x ≤ 1 / 2 := by
    rw [show (D : ℝ) * x = D / (2 * ((D : ℝ) + 1)) by
      dsimp only [x]
      rw [mul_one_div]]
    apply (div_le_iff₀ hDen).mpr
    linarith
  have hBernoulli : 1 + (D : ℝ) * (-x) ≤ (1 + (-x)) ^ D :=
    one_add_mul_le_pow (by linarith) D
  have hPow : 1 / 2 ≤ (1 - x) ^ D := by
    rw [sub_eq_add_neg]
    linarith
  have hCoeff : 1 / (4 * ((D : ℝ) + 1)) = x * (1 / 2) := by
    dsimp [x]
    have hD₁ : (D : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hBound : 1 / (4 * ((D : ℝ) + 1)) ≤ x * (1 - x) ^ D :=
    hCoeff.le.trans (mul_le_mul_of_nonneg_left hPow hx.le)
  have hInd : iIndepFun (fun (v : V) (ω : V → Fin t → P) => ω v) (uniformTrials V P t) := by
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  apply exists_sparse_trials_of_bad_prob G label (μ := uniformTrials V P t)
    seed t critical batch limit d maxDegree
    (fun v ω => ω v) hInd (fun v => measurable_pi_apply v) x hx hx₁
  intro v
  exact (hSmall v).trans (by simpa only [D, Nat.cast_pow] using hBound)

end MolloyReed.Sparsification

/- Uniform trial probabilities for finite certificates. In Section 7.1
of Molloy–Reed, certificates specify colors at given vertices and rounds. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators

variable {V P : Type*} [Fintype V] [Fintype P] [Nonempty P]
variable [MeasurableSpace P] [MeasurableSingletonClass P]

/-- All coordinates in `s` receive their prescribed trial colors. -/
def prescribedTrials {t : ℕ} (s : Finset (V × Fin t)) (value : V × Fin t → P) :
    Set (V → Fin t → P) :=
  {x | ∀ j ∈ s, x j.1 j.2 = value j}

instance isProbabilityMeasure_uniformTrials (t : ℕ) :
    IsProbabilityMeasure (uniformTrials V P t) := by
  unfold uniformTrials
  infer_instance

/-- The probability of fixing any set of vertex-round pairs. -/
theorem measureReal_prescribedTrials {t : ℕ} (s : Finset (V × Fin t)) (value : V × Fin t → P) :
    (uniformTrials V P t).real (prescribedTrials s value) =
      (1 / (Fintype.card P : ℝ)) ^ s.card := by
  classical
  let slots (v : V) := (Finset.univ : Finset (Fin t)).filter fun i => (v, i) ∈ s
  have hFiber (v : V) : (slots v).card = (s.filter fun j => j.1 = v).card := by
    let emb : Fin t ↪ V × Fin t := ⟨fun i => (v, i), fun _ _ h => congrArg Prod.snd h⟩
    have hMap : (slots v).map emb = s.filter fun j => j.1 = v := by
      ext ⟨w, i⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, slots]
      constructor
      · rintro ⟨j, hj, heq⟩
        change (v, j) = (w, i) at heq
        cases heq
        exact ⟨hj, rfl⟩
      · rintro ⟨hj, rfl⟩
        exact ⟨i, hj, rfl⟩
    rw [← hMap, Finset.card_map]
  have hTotal : ∑ v, (slots v).card = s.card := by
    simp_rw [hFiber]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hRect : prescribedTrials s value =
      Set.univ.pi (fun v => (slots v : Set (Fin t)).pi fun i => {value (v, i)}) := by
    ext x
    simp [prescribedTrials, slots, Set.mem_pi, Prod.forall]
  rw [hRect, Measure.real, uniformTrials, Measure.pi_pi]
  simp_rw [Measure.pi_pi_finset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hTotal]
  simp [one_div, ENNReal.toReal_pow]

/-- A union of certificates of equal size is bounded by their number
times the probability of each certificate. -/
theorem measureReal_prescribedTrials_biUnion_le {t : ℕ} {W : Type*} (witnesses : Finset W)
    (support : W → Finset (V × Fin t)) (value : W → V × Fin t → P)
    (k : ℕ) (hSize : ∀ w ∈ witnesses, (support w).card = k) :
    (uniformTrials V P t).real (⋃ w ∈ witnesses, prescribedTrials (support w) (value w)) ≤
      witnesses.card * (1 / (Fintype.card P : ℝ)) ^ k := by
  classical
  apply (measureReal_biUnion_finset_le witnesses _).trans
  simp only [measureReal_prescribedTrials]
  rw [Finset.sum_congr rfl (fun w hw => congrArg (fun n => (1 / (Fintype.card P : ℝ)) ^ n) (hSize w hw))]
  simp

variable [DecidableEq P] (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- If a center receives at least `k` trial hits in one round, some
`k` neighbors must have chosen their respective edge colors. -/
theorem measureReal_trialHits_ge_le {t : ℕ} (i : Fin t) (c : V → Option P) (u : V) (k : ℕ) :
    (uniformTrials V P t).real {x | k ≤ (trialHits G label c (fun v => x v i) u).card} ≤
      ((G.degree u).choose k : ℝ) * (1 / (Fintype.card P : ℝ)) ^ k := by
  classical
  let witnesses := (G.neighborFinset u).powersetCard k
  let emb : V ↪ V × Fin t := ⟨fun v => (v, i), fun _ _ h => congrArg Prod.fst h⟩
  let support (s : Finset V) := s.map emb
  let value (_ : Finset V) (j : V × Fin t) := label u j.1
  have hSub : {x | k ≤ (trialHits G label c (fun v => x v i) u).card} ⊆
      ⋃ s ∈ witnesses, prescribedTrials (support s) (value s) := by
    intro x hx
    obtain ⟨s, hSubset, hCard⟩ := Finset.exists_subset_card_eq hx
    have hWitness : s ∈ witnesses := Finset.mem_powersetCard.mpr
      ⟨hSubset.trans (Finset.filter_subset _ _), hCard⟩
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hWitness, ?_⟩⟩
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp (hSubset hv)).2.2
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  simpa only [witnesses, Finset.card_powersetCard, G.card_neighborFinset_eq_degree] using
    measureReal_prescribedTrials_biUnion_le witnesses support value k (fun s hs => by
      rw [show support s = s.map emb from rfl, Finset.card_map]
      exact (Finset.mem_powersetCard.mp hs).2)

/-- Overloads require disjoint witnesses among the unfixed coordinates.
This bounds the intersection with the event specifying the fixed trials.
The colorings at the inspection times may depend on the trials. -/
theorem measureReal_joint_free_trialHits_ge_le [DecidableEq V] {t : ℕ} (centers : Finset V)
    (scheduled : V → Fin t) (state : (V → Fin t → P) → Fin t → V → Option P) (k : ℕ)
    (fixed : Finset (V × Fin t)) (fixedColor : V × Fin t → P)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v) :
    (uniformTrials V P t).real
      (prescribedTrials fixed fixedColor ∩ {x | ∀ u ∈ centers, k ≤
        ((trialHits G label (state x (scheduled u)) (fun v => x v (scheduled u)) u).filter
          (fun v => (v, scheduled u) ∉ fixed)).card}) ≤
      (∏ u : centers, ((G.degree u).choose k : ℝ)) *
        (1 / (Fintype.card P : ℝ)) ^ (fixed.card + centers.card * k) := by
  classical
  let choices (u : centers) := (G.neighborFinset u).powersetCard k
  let Witness := (u : centers) → ↥(choices u)
  let emb (u : centers) : V ↪ V × Fin t :=
    ⟨fun v => (v, scheduled u), fun _ _ h => congrArg Prod.fst h⟩
  let lifted (w : Witness) (u : centers) := (w u).val.map (emb u)
  let fresh (w : Witness) := Finset.univ.biUnion (lifted w)
  let witnesses := (Finset.univ : Finset Witness).filter fun w =>
    Disjoint fixed (fresh w) ∧ Pairwise (fun u v => Disjoint (lifted w u) (lifted w v))
  let support (w : Witness) := fixed ∪ fresh w
  let value (w : Witness) (j : V × Fin t) : P :=
    if j ∈ fixed then fixedColor j
    else if h : ∃ u, j ∈ lifted w u then label ↑(Classical.choose h) j.1 else fixedColor j
  have hSize (w : Witness) (hw : w ∈ witnesses) : (support w).card =
      fixed.card + centers.card * k := by
    obtain ⟨hDisjoint, hPair⟩ := (Finset.mem_filter.mp hw).2
    have hCard (u : centers) : (lifted w u).card = k := by
      rw [Finset.card_map]
      exact (Finset.mem_powersetCard.mp (w u).property).2
    change (fixed ∪ Finset.univ.biUnion (lifted w)).card = _
    rw [Finset.card_union_of_disjoint hDisjoint,
      Finset.card_biUnion (fun u _ v _ huv => hPair huv)]
    simp [hCard]
  have hWitnessCount : (witnesses.card : ℝ) ≤ ∏ u : centers, ((G.degree u).choose k : ℝ) := by
    have hCount : Fintype.card Witness = ∏ u : centers, (G.degree u).choose k := by
      change Fintype.card ((u : centers) → ↥(choices u)) = _
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe, choices, Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    exact_mod_cast (Finset.card_le_univ witnesses).trans_eq hCount
  have hSub : (prescribedTrials fixed fixedColor ∩ {x | ∀ u ∈ centers, k ≤
        ((trialHits G label (state x (scheduled u)) (fun v => x v (scheduled u)) u).filter
          (fun v => (v, scheduled u) ∉ fixed)).card}) ⊆
      ⋃ w ∈ witnesses, prescribedTrials (support w) (value w) := by
    rintro x ⟨hFixed, hx⟩
    have hPick (u : centers) : ∃ a : ↥(choices u),
        a.val ⊆ (trialHits G label (state x (scheduled u)) (fun v => x v (scheduled u)) u).filter
          (fun v => (v, scheduled u) ∉ fixed) := by
      obtain ⟨s, hs, hCard⟩ := Finset.exists_subset_card_eq (hx u u.property)
      exact ⟨⟨s, Finset.mem_powersetCard.mpr
        ⟨hs.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), hCard⟩⟩, hs⟩
    choose pick hPick using hPick
    let w : Witness := pick
    have hHit (u : centers) (j : V × Fin t) (hj : j ∈ lifted w u) :
        j ∉ fixed ∧ G.Adj u j.1 ∧ x j.1 j.2 = label u j.1 := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp hj
      change (v, scheduled u) = j at heq
      cases heq
      obtain ⟨hHit, hFree⟩ := Finset.mem_filter.mp (hPick u hv)
      obtain ⟨hAdj, _, hColor⟩ := Finset.mem_filter.mp hHit
      exact ⟨hFree, (G.mem_neighborFinset _ _).mp hAdj, hColor⟩
    have hDisjoint : Disjoint fixed (fresh w) := by
      refine Finset.disjoint_left.mpr fun j hFixed' hFresh => ?_
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hFresh
      exact (hHit u j hu).1 hFixed'
    have hPair : Pairwise (fun u v => Disjoint (lifted w u) (lifted w v)) := by
      intro u v huv
      refine Finset.disjoint_left.mpr fun j hu hv => ?_
      obtain ⟨_, adjU, colorU⟩ := hHit u j hu
      obtain ⟨_, adjV, colorV⟩ := hHit v j hv
      exact uniqueLabel j.1 u v adjU adjV (fun h => huv (Subtype.ext h)) (colorU.symm.trans colorV)
    have hw : w ∈ witnesses := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDisjoint, hPair⟩
    refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, ?_⟩⟩
    intro j hj
    have hj' : j ∈ fixed ∪ fresh w := hj
    change x j.1 j.2 = value w j
    by_cases hF : j ∈ fixed
    · simpa only [value, if_pos hF] using (hFixed j hF)
    · have hFresh := (Finset.mem_union.mp hj').resolve_left hF
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hFresh
      have hFound : ∃ u, j ∈ lifted w u := ⟨u, hu⟩
      dsimp only [value]
      rw [if_neg hF, dif_pos hFound]
      exact (hHit _ j (Classical.choose_spec hFound)).2.2
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans <|
    (measureReal_prescribedTrials_biUnion_le witnesses support value _ hSize).trans <|
      mul_le_mul_of_nonneg_right hWitnessCount (pow_nonneg (by positivity) _)

/-- For each center, `k` further hits cost a factor at most `1/k!`,
uniformly over any prescribed choices at the other coordinates. -/
theorem measureReal_joint_free_trialHits_le_factorial [DecidableEq V] {t : ℕ} (centers : Finset V)
    (scheduled : V → Fin t) (state : (V → Fin t → P) → Fin t → V → Option P) (k : ℕ)
    (fixed : Finset (V × Fin t)) (fixedColor : V × Fin t → P)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (degreeBound : ∀ u ∈ centers, G.degree u ≤ Fintype.card P) :
    (uniformTrials V P t).real
      (prescribedTrials fixed fixedColor ∩ {x | ∀ u ∈ centers, k ≤
        ((trialHits G label (state x (scheduled u)) (fun v => x v (scheduled u)) u).filter
          (fun v => (v, scheduled u) ∉ fixed)).card}) ≤
      (uniformTrials V P t).real (prescribedTrials fixed fixedColor) *
        (1 / (k.factorial : ℝ)) ^ centers.card := by
  classical
  let p : ℝ := 1 / (Fintype.card P : ℝ)
  have hp : 0 ≤ p := by positivity
  have hChoose (u : centers) : ((G.degree u).choose k : ℝ) * p ^ k ≤ 1 / (k.factorial : ℝ) := by
    have hDeg : (G.degree u : ℝ) ≤ Fintype.card P := by exact_mod_cast degreeBound u u.property
    have hQ : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    calc
      ((G.degree u).choose k : ℝ) * p ^ k ≤
          (((Fintype.card P : ℝ) ^ k / (k.factorial : ℝ)) * p ^ k) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
        apply (Nat.choose_le_pow_div k _).trans
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hDeg _) (by positivity)
      _ = 1 / (k.factorial : ℝ) := by
        dsimp only [p]
        rw [one_div_pow]
        field_simp
  have hProd : (∏ u : centers, ((G.degree u).choose k : ℝ) * p ^ k) ≤
      (1 / (k.factorial : ℝ)) ^ centers.card := by
    calc
      (∏ u : centers, ((G.degree u).choose k : ℝ) * p ^ k) ≤
          ∏ _ : centers, (1 / (k.factorial : ℝ)) :=
        Finset.prod_le_prod (fun _ _ => mul_nonneg (by positivity) (pow_nonneg hp _))
          (fun u _ => hChoose u)
      _ = _ := by simp
  refine (measureReal_joint_free_trialHits_ge_le G label centers scheduled state k fixed
    fixedColor uniqueLabel).trans ?_
  rw [measureReal_prescribedTrials]
  change (∏ u : centers, ((G.degree u).choose k : ℝ)) * p ^ (fixed.card + centers.card * k) ≤ _
  rw [pow_add, Nat.mul_comm centers.card k, pow_mul]
  have hSplit : (∏ u : centers, ((G.degree u).choose k : ℝ)) * (p ^ fixed.card * (p ^ k) ^ centers.card) =
      p ^ fixed.card * ∏ u : centers, ((G.degree u).choose k : ℝ) * p ^ k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    ring
  rw [hSplit]
  exact mul_le_mul_of_nonneg_left hProd (pow_nonneg hp _)

end MolloyReed.Sparsification

/- A bound on simultaneous occupancy of specified bins by independent
trials. Each trial can hit at most one bin and may hit none. This is the
upper-orthant inequality for nonempty bins in Dubhashi and Ranjan's
*Balls and Bins: A Study in Negative Dependence*. -/

namespace MolloyReed.Occupancy

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {R B P : Type*}

/-- Every bin in `bins` is hit by a row in `rows`. -/
def allHit (hit : R → P → Option B) (rows : Finset R) (bins : Finset B) : Set (R → P) :=
  {x | ∀ b ∈ bins, ∃ r ∈ rows, hit r (x r) = some b}

private def rowHit (hit : R → P → Option B) (r : R) (b : B) : Set (R → P) :=
  {x | hit r (x r) = some b}

private def rowMiss (hit : R → P → Option B) (r : R) (bins : Finset B) : Set (R → P) :=
  {x | ∀ b ∈ bins, hit r (x r) ≠ some b}

private theorem allHit_insert [DecidableEq R] [DecidableEq B] (hit : R → P → Option B)
    (r : R) (rows : Finset R) (bins : Finset B) :
    allHit hit (insert r rows) bins = (rowMiss hit r bins ∩ allHit hit rows bins) ∪
      ⋃ b ∈ bins, rowHit hit r b ∩ allHit hit rows (bins.erase b) := by
  ext x
  constructor
  · intro hx
    by_cases h : ∃ b ∈ bins, hit r (x r) = some b
    · obtain ⟨b, hb, hHit⟩ := h
      refine Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hHit, ?_⟩⟩)
      intro a ha
      obtain ⟨v, hv, hVal⟩ := hx a (Finset.erase_subset _ _ ha)
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ((Finset.mem_erase.mp ha).1 (Option.some.inj (hVal.symm.trans hHit))).elim
      · exact ⟨v, hv, hVal⟩
    · refine Or.inl ⟨fun b hb hc => h ⟨b, hb, hc⟩, ?_⟩
      intro b hb
      obtain ⟨v, hv, hVal⟩ := hx b hb
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (h ⟨b, hb, hVal⟩).elim
      · exact ⟨v, hv, hVal⟩
  · rintro (⟨_, hx⟩ | hx)
    · intro b hb
      obtain ⟨v, hv, hVal⟩ := hx b hb
      exact ⟨v, Finset.mem_insert_of_mem hv, hVal⟩
    · obtain ⟨b, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_, hHit, hRest⟩ := Set.mem_iUnion.mp hx
      intro a ha
      by_cases hab : a = b
      · subst a
        exact ⟨r, Finset.mem_insert_self _ _, hHit⟩
      · obtain ⟨v, hv, hVal⟩ := hRest a (Finset.mem_erase.mpr ⟨hab, ha⟩)
        exact ⟨v, Finset.mem_insert_of_mem hv, hVal⟩

private theorem prod_add_lower [DecidableEq B] (bins : Finset B) (q z : B → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hz : ∀ b, 0 ≤ z b) :
    (∏ b ∈ bins, q b) + ∑ b ∈ bins, z b * ∏ a ∈ bins.erase b, q a ≤
      ∏ b ∈ bins, (q b + z b) := by
  induction bins using Finset.induction_on with
  | empty => simp
  | @insert b bins hb ih =>
    have hTail : (∑ a ∈ bins, z a * ∏ j ∈ (insert b bins).erase a, q j) =
        q b * ∑ a ∈ bins, z a * ∏ j ∈ bins.erase a, q j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have hba : b ≠ a := by
        intro heq
        subst a
        exact hb ha
      rw [Finset.erase_insert_of_ne hba,
        Finset.prod_insert (fun h => hb (Finset.mem_erase.mp h).2)]
      ring
    rw [Finset.sum_insert hb, Finset.erase_insert hb, hTail,
      Finset.prod_insert hb, Finset.prod_insert hb]
    have hProd : (∏ a ∈ bins, q a) ≤ ∏ a ∈ bins, (q a + z a) :=
      Finset.prod_le_prod (fun a _ => hq a) (fun a _ => le_add_of_nonneg_right (hz a))
    have h := add_le_add (mul_le_mul_of_nonneg_left ih (hq b))
      (mul_le_mul_of_nonneg_left hProd (hz b))
    linarith only [h, add_mul (q b) (z b) (∏ a ∈ bins, (q a + z a)),
      mul_add (q b) (∏ a ∈ bins, q a) (∑ a ∈ bins, z a * ∏ j ∈ bins.erase a, q j)]

section Measure

variable [Fintype R] [Finite P] [MeasurableSpace P] [MeasurableSingletonClass P]
variable (law : R → Measure P) [∀ r, IsProbabilityMeasure (law r)]

private theorem measureReal_row_inter [DecidableEq R] (hit : R → P → Option B)
    (r : R) (rows : Finset R) (hr : r ∉ rows) (bins : Finset B) (A : Set P) :
    (Measure.pi law).real (((fun x => x r) ⁻¹' A) ∩ allHit hit rows bins) =
      (Measure.pi law).real ((fun x => x r) ⁻¹' A) * (Measure.pi law).real (allHit hit rows bins) := by
  let X (i : R) (x : R → P) := x i
  have hX : iIndepFun X (Measure.pi law) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hA : DependsOn (fun x : R → P => x r ∈ A) ({r} : Set R) := by
    intro x y hxy
    change (x r ∈ A) = (y r ∈ A)
    rw [hxy r (Set.mem_singleton r)]
  have hBins : DependsOn (fun x => x ∈ allHit hit rows bins) (rows : Set R) := by
    intro x y hxy
    apply propext
    constructor <;> intro h b hb <;> obtain ⟨v, hv, hVal⟩ := h b hb
    · exact ⟨v, hv, (congrArg (hit v) (hxy v hv)).symm.trans hVal⟩
    · exact ⟨v, hv, (congrArg (hit v) (hxy v hv)).trans hVal⟩
  have hInd : IndepSet ((fun x => x r) ⁻¹' A) (allHit hit rows bins) (Measure.pi law) := by
    exact Sparsification.indepSet_of_dependsOn X hX (fun i => measurable_pi_apply i)
      {r} rows (Finset.disjoint_singleton_left.mpr hr) ((fun x => x r) ⁻¹' A)
      (allHit hit rows bins) (by simpa using hA) hBins
  simp only [Measure.real, hInd.measure_inter_eq_mul, ENNReal.toReal_mul]

private theorem measureReal_allHit_insert [DecidableEq R] [DecidableEq B]
    (hit : R → P → Option B) (r : R) (rows : Finset R) (hr : r ∉ rows) (bins : Finset B) :
    (Measure.pi law).real (allHit hit (insert r rows) bins) =
      (1 - ∑ b ∈ bins, (Measure.pi law).real (rowHit hit r b)) *
          (Measure.pi law).real (allHit hit rows bins) +
        ∑ b ∈ bins, (Measure.pi law).real (rowHit hit r b) *
          (Measure.pi law).real (allHit hit rows (bins.erase b)) := by
  let m := Measure.pi law
  let hits (b : B) := rowHit hit r b
  let rest (b : B) := allHit hit rows (bins.erase b)
  have hPair : (bins : Set B).PairwiseDisjoint hits := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun x ha hb => hab (Option.some.inj (ha.symm.trans hb))
  have hPairInter : (bins : Set B).PairwiseDisjoint (fun b => hits b ∩ rest b) := by
    intro a ha b hb hne
    exact (hPair ha hb hne).mono Set.inter_subset_left Set.inter_subset_left
  have hNoHit : rowMiss hit r bins = (⋃ b ∈ bins, hits b)ᶜ := by
    ext x
    simp [rowMiss, hits, rowHit]
  have hSep : Disjoint (rowMiss hit r bins ∩ allHit hit rows bins)
      (⋃ b ∈ bins, hits b ∩ rest b) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨b, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hb, hHit, _⟩ := Set.mem_iUnion.mp hy
    exact hx.1 b hb hHit
  have hMiss : m.real (rowMiss hit r bins) = 1 - ∑ b ∈ bins, m.real (hits b) := by
    rw [hNoHit, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
      measureReal_biUnion_finset hPair (fun _ _ => (Set.to_countable _).measurableSet)]
  have hMissInter : m.real (rowMiss hit r bins ∩ allHit hit rows bins) =
      m.real (rowMiss hit r bins) * m.real (allHit hit rows bins) :=
    measureReal_row_inter law hit r rows hr bins {p | ∀ b ∈ bins, hit r p ≠ some b}
  have hHitInter (b : B) : m.real (hits b ∩ rest b) = m.real (hits b) * m.real (rest b) :=
    measureReal_row_inter law hit r rows hr (bins.erase b) {p | hit r p = some b}
  rw [allHit_insert, measureReal_union hSep (Set.to_countable _).measurableSet
      (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset hPairInter (fun _ _ => (Set.to_countable _).measurableSet),
    hMissInter, hMiss]
  simp only [hHitInter, hits, rest, m]

/-- The probability of hitting every specified bin is bounded by the
product of the probabilities of hitting those bins individually. -/
theorem measureReal_allHit_le_prod (hit : R → P → Option B) (rows : Finset R) (bins : Finset B) :
    (Measure.pi law).real (allHit hit rows bins) ≤
      ∏ b ∈ bins, (Measure.pi law).real (allHit hit rows {b}) := by
  classical
  let m := Measure.pi law
  induction rows using Finset.induction_on generalizing bins with
  | empty =>
    by_cases h : bins.Nonempty
    · obtain ⟨b, hb⟩ := h
      have hNone : allHit hit ∅ bins = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        obtain ⟨v, hv, _⟩ := hx b hb
        exact Finset.notMem_empty _ hv
      rw [hNone, measureReal_empty]
      exact Finset.prod_nonneg fun _ _ => measureReal_nonneg
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [allHit]
  | @insert r rows hr ih =>
    let p (b : B) := m.real (rowHit hit r b)
    let q (b : B) := m.real (allHit hit rows {b})
    have hp (b : B) : 0 ≤ p b := measureReal_nonneg
    have hq (b : B) : 0 ≤ q b := measureReal_nonneg
    have hq₁ (b : B) : q b ≤ 1 := measureReal_le_one
    have hWeights : ∑ b ∈ bins, p b ≤ 1 := by
      have hPair : (bins : Set B).PairwiseDisjoint (rowHit hit r) := by
        intro a _ b _ hab
        exact Set.disjoint_left.mpr fun x ha hb => hab (Option.some.inj (ha.symm.trans hb))
      change (∑ b ∈ bins, m.real (rowHit hit r b)) ≤ 1
      rw [← measureReal_biUnion_finset hPair (fun _ _ => (Set.to_countable _).measurableSet)]
      exact measureReal_le_one
    have hEmpty : allHit hit rows ∅ = Set.univ := by ext x; simp [allHit]
    have hUpdate (b : B) : m.real (allHit hit (insert r rows) {b}) = q b + p b * (1 - q b) := by
      have h := measureReal_allHit_insert law hit r rows hr ({b} : Finset B)
      simp only [Finset.sum_singleton, Finset.erase_singleton, hEmpty, probReal_univ, mul_one] at h
      change m.real (allHit hit (insert r rows) {b}) = (1 - p b) * q b + p b at h
      rw [h]
      ring
    rw [measureReal_allHit_insert law hit r rows hr bins]
    change (1 - ∑ b ∈ bins, p b) * m.real (allHit hit rows bins) +
      ∑ b ∈ bins, p b * m.real (allHit hit rows (bins.erase b)) ≤ _
    have hBound := add_le_add (mul_le_mul_of_nonneg_left (ih bins) (sub_nonneg.mpr hWeights))
      (Finset.sum_le_sum fun b (_ : b ∈ bins) =>
        mul_le_mul_of_nonneg_left (ih (bins.erase b)) (hp b))
    refine hBound.trans ?_
    change (1 - ∑ b ∈ bins, p b) * (∏ b ∈ bins, q b) +
      ∑ b ∈ bins, p b * (∏ a ∈ bins.erase b, q a) ≤ _
    have hExpansion : (1 - ∑ b ∈ bins, p b) * (∏ b ∈ bins, q b) +
          ∑ b ∈ bins, p b * (∏ a ∈ bins.erase b, q a) =
        (∏ b ∈ bins, q b) + ∑ b ∈ bins, (p b * (1 - q b)) * ∏ a ∈ bins.erase b, q a := by
      have hTerm (b : B) (hb : b ∈ bins) :
          (p b * (1 - q b)) * (∏ a ∈ bins.erase b, q a) =
            p b * (∏ a ∈ bins.erase b, q a) - p b * ∏ a ∈ bins, q a := by
        rw [← Finset.prod_erase_mul _ _ hb]
        ring
      rw [Finset.sum_congr rfl hTerm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hExpansion]
    simp_rw [show ∀ b, (Measure.pi law).real (allHit hit (insert r rows) {b}) =
      q b + p b * (1 - q b) from hUpdate]
    exact prod_add_lower bins q (fun b => p b * (1 - q b)) hq
      (fun b => mul_nonneg (hp b) (sub_nonneg.mpr (hq₁ b)))

end Measure

private theorem one_third_le_avoid_pow (k d : ℕ) (hk : k ≤ d) :
    (1 / 3 : ℝ) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ k := by
  have hDen : 0 < (d : ℝ) + 1 := by positivity
  have hOne : 1 / ((d : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ hDen).mpr
    linarith [Nat.cast_nonneg (α := ℝ) d]
  refine le_trans ?_ (pow_le_pow_of_le_one (sub_nonneg.mpr hOne)
    (sub_le_self _ (by positivity)) hk)
  cases d with
  | zero => norm_num
  | succ d =>
    let x : ℝ := (d.succ : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    change (1 / 3 : ℝ) ≤ (1 - 1 / (x + 1)) ^ d.succ
    have hRecip : 1 - 1 / (x + 1) = 1 / (1 + 1 / x) := by
      have hPlus : x + 1 ≠ 0 := by positivity
      have hUnit : 1 + 1 / x ≠ 0 := by positivity
      field_simp
      ring
    have hExp : (1 + 1 / x) ^ d.succ ≤ Real.exp 1 := by
      calc
        (1 + 1 / x) ^ d.succ ≤ (Real.exp (1 / x)) ^ d.succ :=
          pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (1 / x)) _
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div, div_self hx.ne']
    rw [hRecip, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (hExp.trans Real.exp_one_lt_three.le)

section Uniform

variable [Fintype R] [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- Probability law for independent uniform colors at the rows. -/
noncomputable def uniformRows (R P : Type*) [Fintype R] [Fintype P] [Nonempty P]
    [MeasurableSpace P] : Measure (R → P) :=
  Measure.pi (fun _ : R => (PMF.uniformOfFintype P).toMeasure)

instance isProbabilityMeasure_uniformRows : IsProbabilityMeasure (uniformRows R P) := by
  unfold uniformRows
  infer_instance

/-- A row can block a bin when eligible and assigned that bin's color.
For distinct bin colors and a palette larger than every bin's eligible
neighborhood, the probability all designated bins are blocked decays
as the number of bins grows. -/
theorem measureReal_all_blocked_le (rows : Finset R) (bins : Finset B) (color : B → P)
    (eligible : R → B → Prop) [∀ r b, Decidable (eligible r b)]
    (uniqueColor : Set.InjOn color (bins : Set B)) (d : ℕ)
    (degreeBound : ∀ b ∈ bins, (rows.filter fun r => eligible r b).card ≤ d)
    (palette : d < Fintype.card P) :
    (uniformRows R P).real {x | ∀ b ∈ bins, ∃ r ∈ rows, eligible r b ∧ x r = color b} ≤
      (2 / 3 : ℝ) ^ bins.card := by
  classical
  let hit (r : R) (p : P) : Option B :=
    if h : ∃ b ∈ bins, eligible r b ∧ p = color b then some (Classical.choose h) else none
  have hHit (b : B) (hb : b ∈ bins) (r : R) (p : P) :
      hit r p = some b ↔ eligible r b ∧ p = color b := by
    constructor
    · intro hResult
      by_cases h : ∃ b ∈ bins, eligible r b ∧ p = color b
      · change (if h : ∃ b ∈ bins, eligible r b ∧ p = color b then
          some (Classical.choose h) else none) = some b at hResult
        rw [dif_pos h, Option.some.injEq] at hResult
        have hSpec := (Classical.choose_spec h).2
        rwa [hResult] at hSpec
      · simp [hit, h] at hResult
    · rintro ⟨hr, hColor⟩
      have h : ∃ b ∈ bins, eligible r b ∧ p = color b := ⟨b, hb, hr, hColor⟩
      have hSpec := Classical.choose_spec h
      have hEq := uniqueColor hSpec.1 hb (hSpec.2.2.symm.trans hColor)
      change (if h : ∃ b ∈ bins, eligible r b ∧ p = color b then
        some (Classical.choose h) else none) = some b
      rw [dif_pos h, hEq]
  have hEvent : {x | ∀ b ∈ bins, ∃ r ∈ rows, eligible r b ∧ x r = color b} =
      allHit hit rows bins := by
    ext x
    exact ⟨fun h b hb => by
      obtain ⟨r, hr, hy⟩ := h b hb
      exact ⟨r, hr, (hHit b hb r (x r)).mpr hy⟩, fun h b hb => by
      obtain ⟨r, hr, hy⟩ := h b hb
      exact ⟨r, hr, (hHit b hb r (x r)).mp hy⟩⟩
  have hIndividual (b : B) (hb : b ∈ bins) :
      (uniformRows R P).real (allHit hit rows {b}) ≤ (2 / 3 : ℝ) := by
    let neighbors := rows.filter fun r => eligible r b
    let m := uniformRows R P
    have hEventMiss : (allHit hit rows {b})ᶜ =
        (neighbors : Set R).pi (fun _ => ({color b} : Set P)ᶜ) := by
      ext x
      simp only [Set.mem_compl_iff, allHit, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
        Set.mem_pi, Set.mem_singleton_iff, Finset.mem_coe, neighbors, Finset.mem_filter, hHit b hb]
      push Not
      exact ⟨fun h r hr => h r hr.1 hr.2,
        fun h r hr he => h r ⟨hr, he⟩⟩
    have hSingle : (PMF.uniformOfFintype P).toMeasure.real ({color b} : Set P) =
        1 / (Fintype.card P : ℝ) := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformOfFintype_apply]
      simp [one_div]
    have hMiss : m.real (allHit hit rows {b})ᶜ =
        (1 - 1 / (Fintype.card P : ℝ)) ^ neighbors.card := by
      rw [hEventMiss]
      change (Measure.pi (fun _ : R => (PMF.uniformOfFintype P).toMeasure)).real _ = _
      rw [Measure.real, Measure.pi_pi_finset, ENNReal.toReal_prod]
      change (∏ _ ∈ neighbors, (PMF.uniformOfFintype P).toMeasure.real ({color b} : Set P)ᶜ) = _
      simp only [probReal_compl_eq_one_sub (measurableSet_singleton _),
        hSingle, Finset.prod_const]
    have hDegree : neighbors.card ≤ d := degreeBound b hb
    have hK : neighbors.card ≤ Fintype.card P - 1 := by omega
    have hAvoid := one_third_le_avoid_pow neighbors.card (Fintype.card P - 1) hK
    have hCard : ((Fintype.card P - 1 : ℕ) : ℝ) + 1 = (Fintype.card P : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card P)), Nat.cast_one]
      ring
    rw [hCard] at hAvoid
    have hTotal := measureReal_add_measureReal_compl (μ := m)
      (Set.to_countable (allHit hit rows ({b} : Finset B))).measurableSet
    rw [probReal_univ, hMiss] at hTotal
    change m.real (allHit hit rows {b}) ≤ _
    linarith
  rw [hEvent]
  refine (measureReal_allHit_le_prod (fun _ : R => (PMF.uniformOfFintype P).toMeasure) hit rows bins).trans ?_
  calc
    (∏ b ∈ bins, (uniformRows R P).real (allHit hit rows {b})) ≤ ∏ _ ∈ bins, (2 / 3 : ℝ) :=
      Finset.prod_le_prod (fun _ _ => measureReal_nonneg) hIndividual
    _ = _ := by rw [Finset.prod_const]

/-- The probability that at least `k` of the bins are blocked, by a union
over subsets of exactly `k` bins. -/
theorem measureReal_many_blocked_le [DecidableEq P] (rows : Finset R) (bins : Finset B)
    (color : B → P) (eligible : R → B → Prop) [∀ r b, Decidable (eligible r b)]
    (uniqueColor : Set.InjOn color (bins : Set B)) (d k : ℕ)
    (degreeBound : ∀ b ∈ bins, (rows.filter fun r => eligible r b).card ≤ d)
    (palette : d < Fintype.card P) :
    (uniformRows R P).real
      {x | k ≤ (bins.filter fun b => ∃ r ∈ rows, eligible r b ∧ x r = color b).card} ≤
      (bins.card.choose k : ℝ) * (2 / 3 : ℝ) ^ k := by
  classical
  let event (s : Finset B) : Set (R → P) :=
    {x | ∀ b ∈ s, ∃ r ∈ rows, eligible r b ∧ x r = color b}
  have hSub : {x | k ≤ (bins.filter fun b => ∃ r ∈ rows, eligible r b ∧ x r = color b).card} ⊆
      ⋃ s ∈ bins.powersetCard k, event s := by
    intro x hx
    obtain ⟨s, hs, hCard⟩ := Finset.exists_subset_card_eq hx
    have hMem : s ∈ bins.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.filter_subset _ _), hCard⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hMem, fun b hb => (Finset.mem_filter.mp (hs hb)).2⟩⟩
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ event).trans ?_
  calc
    (∑ s ∈ bins.powersetCard k, (uniformRows R P).real (event s)) ≤
        ∑ _ ∈ bins.powersetCard k, (2 / 3 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hSubset, hCard⟩ := Finset.mem_powersetCard.mp hs
      rw [← hCard]
      exact measureReal_all_blocked_le rows s color eligible
        (uniqueColor.mono hSubset) d (fun b hb => degreeBound b (hSubset hb)) palette
    _ = _ := by simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

end Uniform

/-- A tail bound for distinct candidate colors blocked by uncolored
neighbors outside the exposed vertices. -/
theorem measureReal_many_candidates_blocked_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (maxDegree : ∀ v, G.degree v ≤ d)
    (c : V → Option (Fin (d + 1))) (outside candidates : Finset V)
    (color : V → Fin (d + 1)) (uniqueColor : Set.InjOn color (candidates : Set V)) (k : ℕ) :
    (uniformRows V (Fin (d + 1))).real {x | k ≤
      (candidates.filter fun v => ∃ w ∈ outside, (G.Adj v w ∧ c w = none) ∧ x w = color v).card} ≤
      (candidates.card.choose k : ℝ) * (2 / 3 : ℝ) ^ k := by
  apply measureReal_many_blocked_le outside candidates color
    (fun w v => G.Adj v w ∧ c w = none) uniqueColor d k
  · intro v _
    refine le_trans ?_ (maxDegree v)
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun w hw => (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hw).2.1
  · simp

end MolloyReed.Occupancy

/- Retention after a set of distinct candidate trials has been exposed.
The remaining trials can remove candidates by neighbor collisions or by
overflow at the centers targeted by their trials. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- Complete a trial assignment by retaining the colors already exposed. -/
def fillTrials (exposed : Finset V) (known random : V → P) (v : V) : P :=
  if v ∈ exposed then known v else random v

/-- Trial hits at vertices outside the exposed set, counted by precoloring
the exposed vertices when computing `trialHits`. -/
def unseenTrialHits (exposed : Finset V) (c : V → Option P) (random : V → P) (u : V) : Finset V :=
  trialHits G label (fun v => if v ∈ exposed then some (random v) else c v) random u

theorem mem_unseenTrialHits (exposed : Finset V) (c : V → Option P) (random : V → P) (u v : V) :
    v ∈ unseenTrialHits G label exposed c random u ↔
      G.Adj u v ∧ v ∉ exposed ∧ c v = none ∧ random v = label u v := by
  by_cases h : v ∈ exposed <;> simp [unseenTrialHits, trialHits, G.mem_neighborFinset, h]

theorem trialHits_fillTrials_card_le (exposed : Finset V) (c : V → Option P) (known random : V → P)
    (u : V) :
    (trialHits G label c (fillTrials exposed known random) u).card ≤
      (trialHits G label c known u ∩ exposed).card +
        (unseenTrialHits G label exposed c random u).card := by
  have hSub : trialHits G label c (fillTrials exposed known random) u ⊆
      (trialHits G label c known u ∩ exposed) ∪ unseenTrialHits G label exposed c random u := by
    intro v hv
    obtain ⟨adj, uncolored, color⟩ := Finset.mem_filter.mp hv
    by_cases hx : v ∈ exposed
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨adj, uncolored, by simpa [fillTrials, hx] using color⟩, hx⟩)
    · exact Finset.mem_union_right _ ((mem_unseenTrialHits G label exposed c random u v).mpr
        ⟨(G.mem_neighborFinset u v).mp adj, hx, uncolored, by simpa [fillTrials, hx] using color⟩)
  exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)

/-- Conditions on the exposed trials for the candidates. A matching trial
may target one center. Two candidates cannot target the same center. -/
structure ScreenedCandidates (seed c : V → Option P) (exposed candidates : Finset V)
    (known : V → P) (target : V → Option V) (critical knownBudget : ℕ) : Prop where
  subset_exposed : candidates ⊆ exposed
  uncolored : ∀ v ∈ candidates, c v = none
  available : ∀ v ∈ candidates, ∀ w, G.Adj v w → c w ≠ some (known v)
  distinct_colors : Set.InjOn known (candidates : Set V)
  no_exposed_collision : ∀ v ∈ candidates, ∀ w ∈ exposed,
    G.Adj v w → c w = none → known w ≠ known v
  target_of_match : ∀ v ∈ candidates, ∀ u, G.Adj u v → known v = label u v → target v = some u
  distinct_targets : ∀ v ∈ candidates, ∀ w ∈ candidates, ∀ u,
    target v = some u → target w = some u → v = w
  target_safe : ∀ v ∈ candidates, ∀ u, target v = some u →
    (newRejects G label seed c u).card < critical ∧
      (trialHits G label c known u ∩ exposed).card ≤ knownBudget

def candidateTargets (candidates : Finset V) (target : V → Option V) : Finset V :=
  Finset.univ.filter fun u => ∃ v ∈ candidates, target v = some u

theorem candidateTargets_card_le (candidates : Finset V) (target : V → Option V) :
    (candidateTargets candidates target).card ≤ candidates.card := by
  classical
  let dest (v : V) := (target v).getD v
  have hSub : candidateTargets candidates target ⊆ candidates.image dest := by
    intro u hu
    obtain ⟨v, hv, hTarget⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_image.mpr ⟨v, hv, by simp [dest, hTarget]⟩
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

def blockedCandidates (c : V → Option P) (exposed candidates : Finset V) (known random : V → P) :
    Finset V :=
  candidates.filter fun v => ∃ w ∈ exposedᶜ, (G.Adj v w ∧ c w = none) ∧ random w = known v

def overloadedTargets (c : V → Option P) (exposed centers : Finset V) (random : V → P) (k : ℕ) :
    Finset V :=
  centers.filter fun u => k ≤ (unseenTrialHits G label exposed c random u).card

/-- If no screened candidate retains its color, each either collides with
an outside trial or has an overloaded target distinct from the others. -/
theorem card_le_blocked_add_overloaded (seed c : V → Option P) (exposed candidates : Finset V)
    (known random : V → P) (target : V → Option V) (critical knownBudget k batch : ℕ)
    (screened : ScreenedCandidates G label seed c exposed candidates known target critical knownBudget)
    (budget : knownBudget + k ≤ batch + 1)
    (noneRetain : ∀ v ∈ candidates, ¬ Retains G label seed c
      (fillTrials exposed known random) critical batch v) :
    candidates.card ≤ (blockedCandidates G c exposed candidates known random).card +
      (overloadedTargets G label c exposed (candidateTargets candidates target) random k).card := by
  classical
  let blocked := blockedCandidates G c exposed candidates known random
  let overloaded := overloadedTargets G label c exposed (candidateTargets candidates target) random k
  let clean := candidates \ blocked
  have hBlocked : blocked ⊆ candidates := Finset.filter_subset _ _
  have hTarget (v : V) (hv : v ∈ clean) :
      ∃ u ∈ overloaded, target v = some u := by
    obtain ⟨hCand, hClean⟩ := Finset.mem_sdiff.mp hv
    by_contra hAbsent
    have knownV : fillTrials exposed known random v = known v :=
      if_pos (screened.subset_exposed hCand)
    apply noneRetain v hCand
    refine ⟨screened.uncolored v hCand, ?_, ?_, ?_⟩
    · rw [knownV]
      exact screened.available v hCand
    · intro w adj uncolored
      rw [knownV]
      by_cases hw : w ∈ exposed
      · simpa [fillTrials, hw] using screened.no_exposed_collision v hCand w hw adj uncolored
      · intro color
        exact hClean (Finset.mem_filter.mpr ⟨hCand, w, Finset.mem_compl.mpr hw, ⟨adj, uncolored⟩,
          by simpa [fillTrials, hw] using color⟩)
    · intro u adj color
      have ht := screened.target_of_match v hCand u adj (knownV.symm.trans color)
      obtain ⟨safe, fixed⟩ := screened.target_safe v hCand u ht
      refine ⟨safe, ?_⟩
      have hCenter : u ∈ candidateTargets candidates target :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hCand, ht⟩
      have hLt : (unseenTrialHits G label exposed c random u).card < k :=
        lt_of_not_ge fun hGe => hAbsent ⟨u, Finset.mem_filter.mpr ⟨hCenter, hGe⟩, ht⟩
      have hCount := trialHits_fillTrials_card_le G label exposed c known random u
      omega
  let dest (v : V) := (target v).getD v
  have hCleanCard : clean.card ≤ overloaded.card := by
    refine Finset.card_le_card_of_injOn dest ?_ ?_
    · intro v hv
      obtain ⟨u, hu, ht⟩ := hTarget v hv
      simpa [dest, ht] using hu
    · intro v hv w hw eq
      obtain ⟨u, _, ht⟩ := hTarget v hv
      obtain ⟨z, _, hz⟩ := hTarget w hw
      have huz : u = z := by simpa [dest, ht, hz] using eq
      subst z
      exact screened.distinct_targets v (Finset.mem_sdiff.mp hv).1 w (Finset.mem_sdiff.mp hw).1 u ht hz
  have hSplit : clean.card + blocked.card = candidates.card :=
    Finset.card_sdiff_add_card_eq_card hBlocked
  change candidates.card ≤ blocked.card + overloaded.card
  rw [← hSplit, Nat.add_comm clean.card]
  exact Nat.add_le_add_left hCleanCard _

section Probability

variable [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]

omit [DecidableEq V] [DecidableEq P] [MeasurableSingletonClass P] in
private theorem map_uniformTrials_eval {t : ℕ} (i : Fin t) :
    (uniformTrials V P t).map (fun x v => x v i) = Occupancy.uniformRows V P := by
  let law := (PMF.uniformOfFintype P).toMeasure
  let perVertex := Measure.pi (fun _ : Fin t => law)
  have hPer : perVertex.map (fun x => x i) = law :=
    (measurePreserving_eval (fun _ : Fin t => law) i).map_eq
  let : ∀ _ : V, SigmaFinite (perVertex.map (fun x => x i)) := fun _ => by
    rw [hPer]
    infer_instance
  change (Measure.pi (fun _ : V => perVertex)).map (fun x v => x v i) = Measure.pi (fun _ : V => law)
  rw [Measure.pi_map_pi (fun _ => (measurable_pi_apply i).aemeasurable)]
  simp only [hPer]

private theorem measureReal_all_unseen_overloaded_le (c : V → Option P) (exposed centers : Finset V)
    (k : ℕ) (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (degreeBound : ∀ u ∈ centers, G.degree u ≤ Fintype.card P) :
    (Occupancy.uniformRows V P).real {x | ∀ u ∈ centers,
      k ≤ (unseenTrialHits G label exposed c x u).card} ≤ (1 / (k.factorial : ℝ)) ^ centers.card := by
  classical
  let i : Fin 1 := 0
  let E : Set (V → P) := {x | ∀ u ∈ centers, k ≤ (unseenTrialHits G label exposed c x u).card}
  let emptyColor : V × Fin 1 → P := fun _ => Classical.choice ‹Nonempty P›
  have hBound := measureReal_joint_free_trialHits_le_factorial G label centers (fun _ => i)
    (fun x _ v => if v ∈ exposed then some (x v i) else c v) k ∅ emptyColor uniqueLabel degreeBound
  have hEmpty : prescribedTrials ∅ emptyColor = Set.univ := by ext x; simp [prescribedTrials]
  simp only [hEmpty, Set.univ_inter, Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
    probReal_univ, one_mul] at hBound
  have hMap := map_uniformTrials_eval (V := V) (P := P) i
  have hMeas : Measurable (fun (x : V → Fin 1 → P) (v : V) => x v i) :=
    measurable_pi_lambda _ fun v => (measurable_pi_apply i).comp (measurable_pi_apply v)
  change (Occupancy.uniformRows V P).real E ≤ _
  rw [← hMap, Measure.real, Measure.map_apply hMeas (Set.to_countable E).measurableSet]
  exact hBound

/-- A tail bound for overloaded centers caused by trials whose colors
have yet to be exposed. -/
theorem measureReal_many_unseen_overloaded_le (c : V → Option P) (exposed centers : Finset V)
    (k q : ℕ) (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (degreeBound : ∀ u ∈ centers, G.degree u ≤ Fintype.card P) :
    (Occupancy.uniformRows V P).real {x | q ≤ (overloadedTargets G label c exposed centers x k).card}
      ≤ (centers.card.choose q : ℝ) * (1 / (k.factorial : ℝ)) ^ q := by
  classical
  let E (s : Finset V) : Set (V → P) :=
    {x | ∀ u ∈ s, k ≤ (unseenTrialHits G label exposed c x u).card}
  have hSub : {x | q ≤ (overloadedTargets G label c exposed centers x k).card} ⊆
      ⋃ s ∈ centers.powersetCard q, E s := by
    intro x hx
    obtain ⟨s, hs, hSize⟩ := Finset.exists_subset_card_eq hx
    have hWitness := Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.filter_subset _ _), hSize⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨hWitness, fun u hu => (Finset.mem_filter.mp (hs hu)).2⟩⟩
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ E).trans ?_
  calc
    (∑ s ∈ centers.powersetCard q, (Occupancy.uniformRows V P).real (E s)) ≤
        ∑ _ ∈ centers.powersetCard q, (1 / (k.factorial : ℝ)) ^ q := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hSubset, hCard⟩ := Finset.mem_powersetCard.mp hs
      rw [← hCard]
      exact measureReal_all_unseen_overloaded_le G label c exposed s k uniqueLabel
        (fun u hu => degreeBound u (hSubset hu))
    _ = _ := by simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

end Probability

/-- With screened trials fixed, the probability that every candidate
remains uncolored is bounded by the collision and overload tails. -/
theorem measureReal_all_screened_remain_uncolored_le (d : ℕ) (lab : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (exposed candidates : Finset V)
    (known : V → Fin (d + 1)) (target : V → Option V) (critical knownBudget k batch p q : ℕ)
    (screened : ScreenedCandidates G lab seed c exposed candidates known target critical knownBudget)
    (budget : knownBudget + k ≤ batch + 1) (split : p + q ≤ candidates.card + 1)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → lab u v ≠ lab w v) :
    (Occupancy.uniformRows V (Fin (d + 1))).real {x | ∀ v ∈ candidates,
      round G lab seed c (fillTrials exposed known x) critical batch v = none} ≤
      (candidates.card.choose p : ℝ) * (2 / 3 : ℝ) ^ p +
      ((candidateTargets candidates target).card.choose q : ℝ) * (1 / (k.factorial : ℝ)) ^ q := by
  classical
  let μ := Occupancy.uniformRows V (Fin (d + 1))
  let blockedCount (x : V → Fin (d + 1)) := (blockedCandidates G c exposed candidates known x).card
  let centers := candidateTargets candidates target
  let overloadCount (x : V → Fin (d + 1)) := (overloadedTargets G lab c exposed centers x k).card
  let A : Set (V → Fin (d + 1)) := {x | p ≤ blockedCount x}
  let B : Set (V → Fin (d + 1)) := {x | q ≤ overloadCount x}
  have hSub : {x | ∀ v ∈ candidates,
      round G lab seed c (fillTrials exposed known x) critical batch v = none} ⊆ A ∪ B := by
    intro x hx
    have noneRetain v (hv : v ∈ candidates) :
        ¬ Retains G lab seed c (fillTrials exposed known x) critical batch v := by
      intro hRetains
      have hNone := hx v hv
      simp [round, hRetains] at hNone
    have hCount : candidates.card ≤ blockedCount x + overloadCount x :=
      card_le_blocked_add_overloaded G lab seed c exposed candidates known x target
        critical knownBudget k batch screened budget noneRetain
    by_contra h
    have hA : ¬p ≤ blockedCount x := fun hA => h (Or.inl hA)
    have hB : ¬q ≤ overloadCount x := fun hB => h (Or.inr hB)
    omega
  have hA := Occupancy.measureReal_many_candidates_blocked_le G d maxDegree c
    exposedᶜ candidates known screened.distinct_colors p
  have hB := measureReal_many_unseen_overloaded_le G lab c exposed centers k q uniqueLabel
    (fun u _ => (maxDegree u).trans (by simp))
  exact (measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans <|
    (measureReal_union_le A B).trans (add_le_add hA hB)

private theorem collision_term_le (m p : ℕ) (hp : p ≤ m) (hLarge : 9 * m ≤ 10 * p) :
    (m.choose p : ℝ) * (2 / 3 : ℝ) ^ p ≤ (49 / 50 : ℝ) ^ m := by
  let A : ℝ := (m.choose p : ℝ) * (2 / 3 : ℝ) ^ p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hEight : (m.choose p : ℝ) * (8 : ℝ) ^ p ≤ (9 : ℝ) ^ m := by
    rw [show (9 : ℝ) = 8 + 1 by norm_num, add_pow]
    simpa only [one_pow, mul_one, one_mul, mul_comm] using
      (Finset.single_le_sum (s := Finset.range (m + 1))
        (f := fun j => (8 : ℝ) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hp)))
  have hScaled : A * (12 : ℝ) ^ p ≤ (9 : ℝ) ^ m := by
    dsimp only [A]
    rw [mul_assoc, ← mul_pow]
    rwa [show (2 / 3 : ℝ) * 12 = 8 by norm_num]
  have hTen : A ^ 10 * (12 : ℝ) ^ (p * 10) ≤ ((9 : ℝ) ^ 10) ^ m := by
    have hRaised := pow_le_pow_left₀ (mul_nonneg hA (by positivity)) hScaled 10
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm m 10] using hRaised
  have hExp : (12 : ℝ) ^ (9 * m) ≤ (12 : ℝ) ^ (p * 10) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hNum : (9 : ℝ) ^ 10 ≤ (49 / 50 : ℝ) ^ 10 * (12 : ℝ) ^ 9 := by norm_num
  have hLimit : ((9 : ℝ) ^ 10) ^ m ≤ ((49 / 50 : ℝ) ^ m) ^ 10 * (12 : ℝ) ^ (9 * m) := by
    have h := pow_le_pow_left₀ (by positivity) hNum m
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm 10 m] using h
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0 < (12 : ℝ) ^ (9 * m) by positivity)).mp
  exact (mul_le_mul_of_nonneg_left hExp (pow_nonneg hA 10)).trans (hTen.trans hLimit)

private theorem overload_term_le (m n k q : ℕ) (hn : n ≤ m) (hk : 10 ≤ k) (hq : m ≤ 10 * q) :
    (n.choose q : ℝ) * (1 / (k.factorial : ℝ)) ^ q ≤ (1 / 2 : ℝ) ^ m := by
  have hChoose : (n.choose q : ℝ) ≤ (2 : ℝ) ^ m :=
    (by exact_mod_cast Nat.choose_le_two_pow n q : (n.choose q : ℝ) ≤ (2 : ℝ) ^ n).trans
      (pow_le_pow_right₀ (by norm_num) hn)
  have hFact : (2 : ℝ) ^ 20 ≤ k.factorial := by
    exact_mod_cast (by decide : (2 : ℕ) ^ 20 ≤ (10 : ℕ).factorial).trans (Nat.factorial_le hk)
  have hBase : (1 / (k.factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ 20 := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hFact
  have hPow : (1 / (k.factorial : ℝ)) ^ q ≤ (1 / 2 : ℝ) ^ (2 * m) := by
    refine (pow_le_pow_left₀ (by positivity) hBase q).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    (n.choose q : ℝ) * (1 / (k.factorial : ℝ)) ^ q ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (2 * m) :=
      mul_le_mul hChoose hPow (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) ^ m := by
      rw [pow_mul, ← mul_pow]
      norm_num

/-- Ten unseen matching trials per targeted center suffice for a geometric
bound in the number of screened candidates. -/
theorem measureReal_all_screened_remain_uncolored_le_geometric (d : ℕ)
    (lab : V → V → Fin (d + 1)) (seed c : V → Option (Fin (d + 1))) (exposed candidates : Finset V)
    (known : V → Fin (d + 1)) (target : V → Option V) (critical knownBudget batch : ℕ)
    (screened : ScreenedCandidates G lab seed c exposed candidates known target critical knownBudget)
    (budget : knownBudget + 10 ≤ batch + 1) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → lab u v ≠ lab w v) :
    (Occupancy.uniformRows V (Fin (d + 1))).real {x | ∀ v ∈ candidates,
      round G lab seed c (fillTrials exposed known x) critical batch v = none} ≤
      2 * (49 / 50 : ℝ) ^ candidates.card := by
  let m := candidates.card
  let p := m - m / 10
  let q := m / 10 + 1
  have hSplit : p + q ≤ m + 1 := by dsimp [p, q]; omega
  have hP : p ≤ m := Nat.sub_le _ _
  have hP' : 9 * m ≤ 10 * p := by dsimp [p]; omega
  have hQ : m ≤ 10 * q := by dsimp [q]; omega
  have hLeast : (1 / 2 : ℝ) ^ m ≤ (49 / 50 : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (measureReal_all_screened_remain_uncolored_le G d lab seed c exposed candidates known
    target critical knownBudget 10 batch p q screened budget hSplit maxDegree uniqueLabel).trans ?_
  have hFirst := collision_term_le m p hP hP'
  have hSecond := overload_term_le m (candidateTargets candidates target).card 10 q
    (candidateTargets_card_le candidates target) le_rfl hQ
  exact (add_le_add hFirst (hSecond.trans hLeast)).trans_eq (by ring)

end MolloyReed.Sparsification

/- Turning good first occurrences in a trial exposure order into screened
candidates for the Molloy–Reed retention estimate. -/

namespace MolloyReed.Sparsification

open SimpleGraph

section Repetitions

variable {V K L : Type*} [LinearOrder V]

/-- A vertex repeats a nonempty key already seen in the exposure order. -/
def earlierMatch (group : Finset V) (key : V → Option K) (v : V) : Prop :=
  ∃ w ∈ group, w < v ∧ ∃ k, key v = some k ∧ key w = some k

/-- A nonempty key at the vertex also occurs at a different vertex. -/
def otherMatch (group : Finset V) (key : V → Option K) (v : V) : Prop :=
  ∃ w ∈ group, w ≠ v ∧ ∃ k, key v = some k ∧ key w = some k

noncomputable def repeatCount (group : Finset V) (key : V → Option K) : ℕ :=
  open Classical in
  (group.filter (earlierMatch group key)).card

noncomputable def firstCandidates (group : Finset V) (good : V → Prop)
    (first : V → Option K) (second : V → Option L) : Finset V :=
  open Classical in
  group.filter fun v => good v ∧ ¬ earlierMatch group first v ∧ ¬ earlierMatch group second v

noncomputable def screenCandidates (group : Finset V) (good : V → Prop)
    (first : V → Option K) (second : V → Option L) : Finset V :=
  open Classical in
  (firstCandidates group good first second).filter fun v =>
    ¬ otherMatch group first v ∧ ¬ otherMatch group second v

private theorem card_le_without_matches_add_repeats (group selected : Finset V)
    (key : V → Option K) (subset : selected ⊆ group)
    (fresh : ∀ v ∈ selected, ¬ earlierMatch group key v) :
    selected.card ≤
      (open Classical in (selected.filter fun v => ¬ otherMatch group key v).card) +
        repeatCount group key := by
  classical
  let kept := selected.filter fun v => ¬ otherMatch group key v
  let removed := selected.filter (otherMatch group key)
  let repeats := group.filter (earlierMatch group key)
  have hFind (v : V) (hv : v ∈ removed) :
      ∃ w ∈ repeats, ∃ k, key v = some k ∧ key w = some k := by
    obtain ⟨hvS, w, hw, hne, k, hvKey, hwKey⟩ := Finset.mem_filter.mp hv
    have hLater : v < w := lt_of_le_of_ne
      (le_of_not_gt fun hBefore => fresh v hvS ⟨w, hw, hBefore, k, hvKey, hwKey⟩) hne.symm
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, v, subset hvS, hLater, k, hwKey, hvKey⟩,
      k, hvKey, hwKey⟩
  let witness (v : V) := if h : v ∈ removed then Classical.choose (hFind v h) else v
  have hWitness (v : V) (hv : v ∈ removed) :
      witness v ∈ repeats ∧ ∃ k, key v = some k ∧ key (witness v) = some k := by
    simpa only [witness, dif_pos hv] using (Classical.choose_spec (hFind v hv))
  have hCount : removed.card ≤ repeats.card := by
    apply Finset.card_le_card_of_injOn witness (fun v hv => (hWitness v hv).1)
    intro v hv w hw heq
    obtain ⟨a, hVa, hWa⟩ := (hWitness v hv).2
    obtain ⟨b, hWb, hWib⟩ := (hWitness w hw).2
    have hab : a = b := Option.some.inj (hWa.symm.trans ((congrArg key heq).trans hWib))
    subst b
    have hvS := (Finset.mem_filter.mp hv).1
    have hwS := (Finset.mem_filter.mp hw).1
    rcases lt_trichotomy v w with hlt | hEq | hgt
    · exact (fresh w hwS ⟨v, subset hvS, hlt, a, hWb, hVa⟩).elim
    · exact hEq
    · exact (fresh v hvS ⟨w, subset hwS, hgt, a, hVa, hWb⟩).elim
  have hPartition : removed.card + kept.card = selected.card :=
    Finset.card_filter_add_card_filter_not (otherMatch group key)
  change selected.card ≤ kept.card + repeats.card
  rw [← hPartition, Nat.add_comm removed.card]
  exact Nat.add_le_add_left hCount _

/-- A later repetition can invalidate at most one fresh candidate under
each key. Repetitions of the empty key are ignored. -/
theorem firstCandidates_card_le_screen_add_repeats (group : Finset V) (good : V → Prop)
    (first : V → Option K) (second : V → Option L) :
    (firstCandidates group good first second).card ≤
      (screenCandidates group good first second).card + repeatCount group first + repeatCount group second := by
  classical
  let initial := firstCandidates group good first second
  let afterFirst := initial.filter fun v => ¬ otherMatch group first v
  have hInitial : initial ⊆ group := Finset.filter_subset _ _
  have hf : initial.card ≤ afterFirst.card + repeatCount group first :=
    card_le_without_matches_add_repeats group initial first hInitial
      (fun _ hv => (Finset.mem_filter.mp hv).2.2.1)
  have hs := card_le_without_matches_add_repeats group afterFirst second
    ((Finset.filter_subset _ _).trans hInitial) (fun _ hv =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.2)
  have hSame : (afterFirst.filter fun v => ¬ otherMatch group second v) =
      screenCandidates group good first second := by
    ext v
    simp [afterFirst, screenCandidates, initial, and_assoc]
  rw [hSame] at hs
  change initial.card ≤ _
  omega

end Repetitions

section Graph

variable {V P : Type*} [Fintype V] [LinearOrder V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- The center targeted by a color that matches an incident edge. -/
noncomputable def trialTarget (v : V) (a : P) : Option V :=
  open Classical in
  if h : ∃ u, G.Adj u v ∧ a = label u v then some (Classical.choose h) else none

theorem trialTarget_eq_some_iff
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (v u : V) (a : P) :
    trialTarget G label v a = some u ↔ G.Adj u v ∧ a = label u v := by
  classical
  by_cases h : ∃ w, G.Adj w v ∧ a = label w v
  · have hChosen := Classical.choose_spec h
    rw [trialTarget, dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl
      exact hChosen
    · rintro ⟨adj, color⟩
      by_contra hne
      exact uniqueLabel v _ u hChosen.1 adj hne (hChosen.2.symm.trans color)
  · simp only [trialTarget, dif_neg h, reduceCtorEq, false_iff]
    exact fun matchAt => h ⟨u, matchAt⟩

/-- A color acceptable before the other members of the group are exposed.
The fixed hits leave room for one more hit at the trial's target. -/
def goodTrialAfterFixed (seed c : V → Option P) (fixed : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) : Prop :=
  c v = none ∧
    (∀ w, G.Adj v w → c w ≠ some (known v)) ∧
    (∀ w ∈ fixed, G.Adj v w → c w = none → known w ≠ known v) ∧
    ∀ u, trialTarget G label v (known v) = some u →
      (newRejects G label seed c u).card < critical ∧
        (trialHits G label c known u ∩ fixed).card < knownBudget

/-- Pruning repeated colors and targets gives candidates satisfying all the
conditions for the one-round retention bound. -/
theorem screened_screenCandidates (seed c : V → Option P) (fixed group : Finset V) (known : V → P)
    (critical knownBudget : ℕ)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v) :
    ScreenedCandidates G label seed c (fixed ∪ group)
      (screenCandidates group (goodTrialAfterFixed G label seed c fixed known critical knownBudget)
        (some ∘ known) (fun v => trialTarget G label v (known v))) known
      (fun v => trialTarget G label v (known v)) critical knownBudget := by
  classical
  let good := goodTrialAfterFixed G label seed c fixed known critical knownBudget
  let target (v : V) := trialTarget G label v (known v)
  let candidates := screenCandidates group good (some ∘ known) target
  have hData (v : V) (hv : v ∈ candidates) :
      v ∈ group ∧ good v ∧ ¬ otherMatch group (some ∘ known) v ∧ ¬ otherMatch group target v := by
    obtain ⟨hvFirst, hColor, hTarget⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvG, hvGood, _⟩ := Finset.mem_filter.mp hvFirst
    exact ⟨hvG, hvGood, hColor, hTarget⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v hv => Finset.mem_union_right _ (hData v hv).1
  · exact fun v hv => (hData v hv).2.1.1
  · exact fun v hv => (hData v hv).2.1.2.1
  · intro v hv w hw heq
    by_contra hne
    exact (hData v hv).2.2.1
      ⟨w, (hData w hw).1, (fun h => hne h.symm), known v, rfl, congrArg some heq.symm⟩
  · intro v hv w hw hAdj hNone
    rcases Finset.mem_union.mp hw with hwFixed | hwGroup
    · exact (hData v hv).2.1.2.2.1 w hwFixed hAdj hNone
    · intro heq
      exact (hData v hv).2.2.1 ⟨w, hwGroup, hAdj.ne.symm, known v, rfl, congrArg some heq⟩
  · intro v _ u hAdj hMatch
    exact (trialTarget_eq_some_iff G label uniqueLabel v u (known v)).mpr ⟨hAdj, hMatch⟩
  · intro v hv w hw u hV hW
    by_contra hne
    exact (hData v hv).2.2.2 ⟨w, (hData w hw).1, (fun h => hne h.symm), u, hV, hW⟩
  · intro v hv u hTarget
    obtain ⟨hSafe, hFixed⟩ := (hData v hv).2.1.2.2.2 u hTarget
    refine ⟨hSafe, ?_⟩
    have hSub : trialHits G label c known u ∩ (fixed ∪ group) ⊆
        (trialHits G label c known u ∩ fixed) ∪ {v} := by
      intro w hw
      obtain ⟨hit, member⟩ := Finset.mem_inter.mp hw
      rcases Finset.mem_union.mp member with fixedW | groupW
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hit, fixedW⟩)
      · obtain ⟨adj, _, color⟩ := Finset.mem_filter.mp hit
        have hwTarget : target w = some u :=
          (trialTarget_eq_some_iff G label uniqueLabel w u (known w)).mpr
            ⟨(G.mem_neighborFinset _ _).mp adj, color⟩
        have hEq : w = v := by
          by_contra hne
          exact (hData v hv).2.2.2 ⟨w, groupW, hne, u, hTarget, hwTarget⟩
        exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq)
    exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by simpa using hFixed))

def earlierVertices (group : Finset V) (v : V) : Finset V :=
  group.filter fun w => w < v

/-- Centers whose cap or already exposed hits rule out one choice at the
next vertex. -/
def unsafeTargets (seed c : V → Option P) (fixed : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => critical ≤ (newRejects G label seed c u).card ∨
    knownBudget ≤ (trialHits G label c known u ∩ fixed).card

/-- Exposed hits can rule out at most one center per exposed vertex. -/
theorem unsafeTargets_card_le (seed c : V → Option P) (fixed : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) (positiveBudget : 0 < knownBudget)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v) :
    (unsafeTargets G label seed c fixed known critical knownBudget v).card ≤
      ((G.neighborFinset v).filter fun u => critical ≤ (newRejects G label seed c u).card).card +
      fixed.card := by
  classical
  let saturated := (G.neighborFinset v).filter fun u => critical ≤ (newRejects G label seed c u).card
  let full := (G.neighborFinset v).filter fun u => knownBudget ≤ (trialHits G label c known u ∩ fixed).card
  have hSub : unsafeTargets G label seed c fixed known critical knownBudget v ⊆ saturated ∪ full := by
    intro u hu
    obtain ⟨adj, hSat | hFull⟩ := Finset.mem_filter.mp hu
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨adj, hSat⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨adj, hFull⟩)
  have hPick (u : V) (hu : u ∈ full) : ∃ w ∈ fixed, G.Adj u w ∧ known w = label u w := by
    have hPos := positiveBudget.trans_le (Finset.mem_filter.mp hu).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hPos
    obtain ⟨hit, hFixed⟩ := Finset.mem_inter.mp hw
    obtain ⟨hAdj, _, hColor⟩ := Finset.mem_filter.mp hit
    exact ⟨w, hFixed, (G.mem_neighborFinset _ _).mp hAdj, hColor⟩
  let witness (u : V) := if h : u ∈ full then Classical.choose (hPick u h) else u
  have hWitness (u : V) (hu : u ∈ full) :
      witness u ∈ fixed ∧ G.Adj u (witness u) ∧ known (witness u) = label u (witness u) := by
    simpa only [witness, dif_pos hu] using (Classical.choose_spec (hPick u hu))
  have hCard : full.card ≤ fixed.card := by
    refine Finset.card_le_card_of_injOn witness (fun u hu => (hWitness u hu).1) ?_
    intro u hu w hw heq
    have hU := (hWitness u hu).2
    have hW := (hWitness w hw).2
    rw [← heq] at hW
    by_contra hne
    exact uniqueLabel (witness u) u w hU.1 hW.1 hne (hU.2.symm.trans hW.2)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hCard _))

/-- Colors which repeat an earlier color or an earlier nonempty target. -/
noncomputable def repeatedChoices (group : Finset V) (known : V → P) (v : V) : Finset P :=
  let prior := earlierVertices group v
  prior.image known ∪
    (candidateTargets prior (fun w => trialTarget G label w (known w))).image fun u => label u v

theorem repeatedChoices_card_le (group : Finset V) (known : V → P) (v : V) :
    (repeatedChoices G label group known v).card ≤ 2 * (earlierVertices group v).card := by
  let prior := earlierVertices group v
  let centers := candidateTargets prior (fun w => trialTarget G label w (known w))
  change (prior.image known ∪ centers.image (fun u => label u v)).card ≤ 2 * prior.card
  have hCenters : centers.card ≤ prior.card :=
    candidateTargets_card_le prior (fun w => trialTarget G label w (known w))
  have hBound := (Finset.card_union_le (prior.image known) (centers.image (fun u => label u v))).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans hCenters))
  omega

theorem mem_repeatedChoices_of_earlierMatch (group : Finset V) (known : V → P) (v : V)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (repeated : earlierMatch group (some ∘ known) v ∨
      earlierMatch group (fun w => trialTarget G label w (known w)) v) :
    known v ∈ repeatedChoices G label group known v := by
  let prior := earlierVertices group v
  rcases repeated with ⟨w, hg, hlt, a, hV, hW⟩ | ⟨w, hg, hlt, u, hV, hW⟩
  · have heq : known w = known v := (Option.some.inj hW).trans (Option.some.inj hV).symm
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hg, hlt⟩, heq⟩)
  · have hColor := ((trialTarget_eq_some_iff G label uniqueLabel v u (known v)).mp hV).2
    have hCenter : u ∈ candidateTargets prior (fun w => trialTarget G label w (known w)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, Finset.mem_filter.mpr ⟨hg, hlt⟩, hW⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hCenter, hColor.symm⟩)

/-- Counting trials in the repetition palette bounds the losses under
both keys. -/
theorem repeatCounts_le_twice_repetitionTrials (group : Finset V) (known : V → P)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v) :
    repeatCount group (some ∘ known) +
      repeatCount group (fun w => trialTarget G label w (known w)) ≤
      2 * (group.filter fun v => known v ∈ repeatedChoices G label group known v).card := by
  classical
  let repeated := group.filter fun v => known v ∈ repeatedChoices G label group known v
  have hColor : repeatCount group (some ∘ known) ≤ repeated.card :=
    Finset.card_le_card fun v hv => by
      obtain ⟨hg, hRepeat⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hg, mem_repeatedChoices_of_earlierMatch G label group known v
        uniqueLabel (Or.inl hRepeat)⟩
  have hTarget : repeatCount group (fun w => trialTarget G label w (known w)) ≤ repeated.card :=
    Finset.card_le_card fun v hv => by
      obtain ⟨hg, hRepeat⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hg, mem_repeatedChoices_of_earlierMatch G label group known v
        uniqueLabel (Or.inr hRepeat)⟩
  change _ ≤ 2 * repeated.card
  omega

variable [Fintype P]

noncomputable def availablePalette (c : V → Option P) (v : V) : Finset P :=
  open Classical in
  Finset.univ.filter fun a => ∀ w, G.Adj v w → c w ≠ some a

omit [LinearOrder V] in
theorem availablePalette_card_eq (c : V → Option P) (v : V) :
    (availablePalette G c v).card = {a : P | ∀ w, G.Adj v w → c w ≠ some a}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp [availablePalette]

/-- The choices at a vertex determined by the fixed colors and the
earlier part of the group. -/
noncomputable def freshChoices (seed c : V → Option P) (fixed group : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) : Finset P :=
  availablePalette G c v \ (((fixed.image known) ∪
    (unsafeTargets G label seed c fixed known critical knownBudget v).image (fun u => label u v)) ∪
      repeatedChoices G label group known v)

theorem availablePalette_card_le_fresh_add_forbidden (seed c : V → Option P) (fixed group : Finset V)
    (known : V → P) (critical knownBudget : ℕ) (v : V) :
    (availablePalette G c v).card ≤
      (freshChoices G label seed c fixed group known critical knownBudget v).card +
      fixed.card + (unsafeTargets G label seed c fixed known critical knownBudget v).card +
      2 * (earlierVertices group v).card := by
  let risky := unsafeTargets G label seed c fixed known critical knownBudget v
  let repeated := repeatedChoices G label group known v
  let forbid := (fixed.image known ∪ risky.image (fun u => label u v)) ∪ repeated
  have hForbid : forbid.card ≤ fixed.card + risky.card + repeated.card :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _)
  have hRepeated : repeated.card ≤ 2 * (earlierVertices group v).card :=
    repeatedChoices_card_le G label group known v
  have hAvail : (availablePalette G c v).card ≤
      ((availablePalette G c v) \ forbid).card + forbid.card :=
    Finset.card_le_card_sdiff_add_card
  change (availablePalette G c v).card ≤
    ((availablePalette G c v) \ forbid).card + fixed.card + risky.card + _
  omega

/-- The reserve supplies a lower bound on the fresh choices, uniformly over
all colors revealed so far. -/
theorem freshChoices_card_ge_of_caps (seed c : V → Option P) (fixed group : Finset V)
    (known : V → P) (critical knownBudget : ℕ) (v : V) (lower reserve cap : ℕ)
    (positiveBudget : 0 < knownBudget)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (available : reserve ≤ {a : P | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ cap)
    (slack : lower + 2 * fixed.card + cap + 2 * group.card ≤ reserve) :
    lower ≤ (freshChoices G label seed c fixed group known critical knownBudget v).card := by
  rw [← availablePalette_card_eq G c v] at available
  have hForbidden := availablePalette_card_le_fresh_add_forbidden G label seed c fixed group known
    critical knownBudget v
  have hUnsafe := unsafeTargets_card_le G label seed c fixed known critical knownBudget v
    positiveBudget uniqueLabel
  have hEarlier : (earlierVertices group v).card ≤ group.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

theorem mem_firstCandidates_of_mem_freshChoices (seed c : V → Option P) (fixed group : Finset V)
    (known : V → P) (critical knownBudget : ℕ) (v : V) (hg : v ∈ group) (hc : c v = none)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (fresh : known v ∈ freshChoices G label seed c fixed group known critical knownBudget v) :
    v ∈ firstCandidates group (goodTrialAfterFixed G label seed c fixed known critical knownBudget)
      (some ∘ known) (fun w => trialTarget G label w (known w)) := by
  classical
  obtain ⟨hAvail, hForbid⟩ := Finset.mem_sdiff.mp fresh
  have hRepeat : known v ∉ repeatedChoices G label group known v :=
    fun h => hForbid (Finset.mem_union_right _ h)
  have hFixed : known v ∉ fixed.image known :=
    fun h => hForbid (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hGood : goodTrialAfterFixed G label seed c fixed known critical knownBudget v := by
    refine ⟨hc, (Finset.mem_filter.mp hAvail).2, ?_, ?_⟩
    · intro w hw _ _ heq
      exact hFixed (Finset.mem_image.mpr ⟨w, hw, heq⟩)
    · intro u ht
      obtain ⟨hAdj, hColor⟩ := (trialTarget_eq_some_iff G label uniqueLabel v u (known v)).mp ht
      have hSafe : u ∉ unsafeTargets G label seed c fixed known critical knownBudget v :=
        fun hu => hForbid (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨u, hu, hColor.symm⟩)))
      refine ⟨lt_of_not_ge (fun h => hSafe ?_), lt_of_not_ge (fun h => hSafe ?_)⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hAdj.symm, Or.inl h⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hAdj.symm, Or.inr h⟩
  exact Finset.mem_filter.mpr ⟨hg, hGood,
    fun h => hRepeat (mem_repeatedChoices_of_earlierMatch G label group known v uniqueLabel (Or.inl h)),
    fun h => hRepeat (mem_repeatedChoices_of_earlierMatch G label group known v uniqueLabel (Or.inr h))⟩

omit [Fintype P] in
/-- Repetition tests read only the colors already exposed in the group. -/
theorem repeatedChoices_congr (group : Finset V) (known known' : V → P) (v : V)
    (agree : ∀ w ∈ earlierVertices group v, known w = known' w) :
    repeatedChoices G label group known v = repeatedChoices G label group known' v := by
  let prior := earlierVertices group v
  have hColors : prior.image known = prior.image known' := Finset.image_congr agree
  have hTargets : candidateTargets prior (fun w => trialTarget G label w (known w)) =
      candidateTargets prior (fun w => trialTarget G label w (known' w)) := by
    ext u
    simp only [candidateTargets, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨w, hw, ht⟩
    · exact ⟨w, hw, (congrArg (trialTarget G label w) (agree w hw)).symm.trans ht⟩
    · exact ⟨w, hw, (congrArg (trialTarget G label w) (agree w hw)).trans ht⟩
  change prior.image known ∪
      (candidateTargets prior (fun w => trialTarget G label w (known w))).image (fun u => label u v) =
    prior.image known' ∪
      (candidateTargets prior (fun w => trialTarget G label w (known' w))).image (fun u => label u v)
  rw [hColors, hTargets]

/-- The admissible choices are fixed before the vertex's trial is revealed. -/
theorem freshChoices_congr (seed c : V → Option P) (fixed group : Finset V)
    (known known' : V → P) (critical knownBudget : ℕ) (v : V)
    (agree : ∀ w ∈ fixed ∪ earlierVertices group v, known w = known' w) :
    freshChoices G label seed c fixed group known critical knownBudget v =
      freshChoices G label seed c fixed group known' critical knownBudget v := by
  have hFixed w (hw : w ∈ fixed) := agree w (Finset.mem_union_left _ hw)
  have hPrior w (hw : w ∈ earlierVertices group v) := agree w (Finset.mem_union_right _ hw)
  have hHits (u : V) : trialHits G label c known u ∩ fixed = trialHits G label c known' u ∩ fixed := by
    ext w
    by_cases hw : w ∈ fixed
    · simp [trialHits, hw, hFixed w hw]
    · simp [hw]
  have hRisky : unsafeTargets G label seed c fixed known critical knownBudget v =
      unsafeTargets G label seed c fixed known' critical knownBudget v := by
    ext u
    simp only [unsafeTargets, Finset.mem_filter, hHits]
  unfold freshChoices
  rw [Finset.image_congr hFixed, hRisky, repeatedChoices_congr G label group known known' v hPrior]

end Graph

section Exposure

open MeasureTheory ProbabilityTheory

variable {V P : Type*} [Fintype V] [LinearOrder V] [Fintype P] [Nonempty P]
variable [DecidableEq P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- A cylinder specifying the colors seen so far. -/
def exposedColors (past : Finset V) (known : V → P) : Set (V → P) :=
  {x | ∀ w ∈ past, x w = known w}

omit [LinearOrder V] [DecidableEq P] in
/-- The probability of a fresh trial landing in a fixed palette after an
exact prefix has been exposed. -/
theorem measureReal_exposed_inter_trial_mem (past : Finset V) (known : V → P)
    (v : V) (unseen : v ∉ past) (choices : Finset P) :
    (Occupancy.uniformRows V P).real (exposedColors past known ∩ {x | x v ∈ choices}) =
      (Occupancy.uniformRows V P).real (exposedColors past known) *
        ((choices.card : ℝ) / Fintype.card P) := by
  let m := Occupancy.uniformRows V P
  let law := (PMF.uniformOfFintype P).toMeasure
  let X (i : V) (x : V → P) := x i
  let A := exposedColors past known
  let B : Set (V → P) := {x | x v ∈ choices}
  have hX : iIndepFun X m := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hA : DependsOn (fun x => x ∈ A) (past : Set V) := by
    intro x y hxy
    apply propext
    exact ⟨fun h w hw => (hxy w hw).symm.trans (h w hw),
      fun h w hw => (hxy w hw).trans (h w hw)⟩
  have hB : DependsOn (fun x => x ∈ B) (({v} : Finset V) : Set V) := by
    intro x y hxy
    change (x v ∈ choices) = (y v ∈ choices)
    rw [hxy v (by simp)]
  have hInd : IndepSet A B m :=
    indepSet_of_dependsOn X hX (fun i => measurable_pi_apply i)
      past {v} (Finset.disjoint_singleton_right.mpr unseen) A B hA hB
  have hBMeasure : m.real B = (choices.card : ℝ) / Fintype.card P := by
    have hMap : m.map (fun x => x v) = law :=
      (measurePreserving_eval (fun _ : V => law) v).map_eq
    have hBSet : B = (fun (x : V → P) => x v) ⁻¹' (choices : Set P) := rfl
    rw [hBSet, Measure.real, ← Measure.map_apply (measurable_pi_apply v)
      (Set.to_countable (choices : Set P)).measurableSet, hMap]
    have hApply := PMF.toMeasure_uniformOfFintype_apply (s := (choices : Set P))
      (Set.to_countable (choices : Set P)).measurableSet
    change (law (choices : Set P)).toReal = _
    rw [hApply, ENNReal.toReal_div]
    simp
  have hMul : m.real (A ∩ B) = m.real A * m.real B := by
    simp only [Measure.real, hInd.measure_inter_eq_mul, ENNReal.toReal_mul]
  rw [hBMeasure] at hMul
  exact hMul

omit [LinearOrder V] [DecidableEq P] in
private theorem measureReal_exposed_inter_local_choices (past : Finset V) (known : V → P)
    (v : V) (unseen : v ∉ past) (choices : (V → P) → Finset P)
    (locality : ∀ x y, (∀ w ∈ past, x w = y w) → choices x = choices y) :
    (Occupancy.uniformRows V P).real (exposedColors past known ∩ {x | x v ∈ choices x}) =
      (Occupancy.uniformRows V P).real (exposedColors past known) *
        (((choices known).card : ℝ) / Fintype.card P) := by
  have hEvent : exposedColors past known ∩ {x | x v ∈ choices x} =
      exposedColors past known ∩ {x | x v ∈ choices known} := by
    ext x
    change (x ∈ exposedColors past known ∧ x v ∈ choices x) ↔
      (x ∈ exposedColors past known ∧ x v ∈ choices known)
    constructor <;> rintro ⟨hPast, hv⟩ <;> refine ⟨hPast, ?_⟩
    · rwa [← locality x known hPast]
    · rwa [locality x known hPast]
  rw [hEvent]
  exact measureReal_exposed_inter_trial_mem past known v unseen _

/-- The next trial has the fresh-palette probability after fixing the
initially exposed colors and all earlier vertices in its group. -/
theorem measureReal_exposed_inter_fresh (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)
    (seed c : V → Option P) (fixed group : Finset V) (known : V → P)
    (critical knownBudget : ℕ) (v : V) (unseen : v ∉ fixed) :
    (Occupancy.uniformRows V P).real
      (exposedColors (fixed ∪ earlierVertices group v) known ∩
        {x | x v ∈ freshChoices G label seed c fixed group x critical knownBudget v}) =
      (Occupancy.uniformRows V P).real (exposedColors (fixed ∪ earlierVertices group v) known) *
        (((freshChoices G label seed c fixed group known critical knownBudget v).card : ℝ) /
          Fintype.card P) := by
  let past := fixed ∪ earlierVertices group v
  have hNot : v ∉ past := by simp [past, earlierVertices, unseen]
  exact measureReal_exposed_inter_local_choices past known v hNot
    (fun x => freshChoices G label seed c fixed group x critical knownBudget v)
    (fun x y => freshChoices_congr G label seed c fixed group x y critical knownBudget v)

/-- Fixing the same prefix gives the exact probability of drawing from
the repetition palette. -/
theorem measureReal_exposed_inter_repeated (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)
    (fixed group : Finset V) (known : V → P) (v : V) (unseen : v ∉ fixed) :
    (Occupancy.uniformRows V P).real
      (exposedColors (fixed ∪ earlierVertices group v) known ∩
        {x | x v ∈ repeatedChoices G label group x v}) =
      (Occupancy.uniformRows V P).real (exposedColors (fixed ∪ earlierVertices group v) known) *
        (((repeatedChoices G label group known v).card : ℝ) / Fintype.card P) := by
  let past := fixed ∪ earlierVertices group v
  have hNot : v ∉ past := by simp [past, earlierVertices, unseen]
  exact measureReal_exposed_inter_local_choices past known v hNot
    (fun x => repeatedChoices G label group x v)
    (fun x y h => repeatedChoices_congr G label group x y v
      (fun w hw => h w (Finset.mem_union_right _ hw)))

end Exposure

open MeasureTheory in
/-- A lower bound on good trials minus later repetitions gives the
exponential one-round survival estimate for the whole waiting group. -/
theorem measureReal_all_group_remain_uncolored_le_of_fresh {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (label : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (fixed group : Finset V) (known : V → Fin (d + 1))
    (critical knownBudget batch m : ℕ)
    (uncolored : ∀ v ∈ group, c v = none)
    (budget : knownBudget + 10 ≤ batch + 1) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (enough : m + repeatCount group (some ∘ known) +
      repeatCount group (fun w => trialTarget G label w (known w)) ≤
        (group.filter fun v =>
          known v ∈ freshChoices G label seed c fixed group known critical knownBudget v).card) :
    (Occupancy.uniformRows V (Fin (d + 1))).real {x | ∀ v ∈ group,
      round G label seed c (fillTrials (fixed ∪ group) known x) critical batch v = none} ≤
      2 * (49 / 50 : ℝ) ^ m := by
  classical
  let target (v : V) := trialTarget G label v (known v)
  let good := goodTrialAfterFixed G label seed c fixed known critical knownBudget
  let initial := firstCandidates group good (some ∘ known) target
  let candidates := screenCandidates group good (some ∘ known) target
  have hFresh : (group.filter fun v => known v ∈
        freshChoices G label seed c fixed group known critical knownBudget v) ⊆ initial := by
    intro v hv
    obtain ⟨hg, ha⟩ := Finset.mem_filter.mp hv
    exact mem_firstCandidates_of_mem_freshChoices G label seed c fixed group known critical knownBudget
      v hg (uncolored v hg) uniqueLabel ha
  have hInitial : m + repeatCount group (some ∘ known) + repeatCount group target ≤ initial.card :=
    enough.trans (Finset.card_le_card hFresh)
  have hPrune : initial.card ≤ candidates.card + repeatCount group (some ∘ known) +
      repeatCount group target := firstCandidates_card_le_screen_add_repeats group good (some ∘ known) target
  have hm : m ≤ candidates.card := by omega
  have hCand : candidates ⊆ group := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hScreened : ScreenedCandidates G label seed c (fixed ∪ group) candidates known target
      critical knownBudget := screened_screenCandidates G label seed c fixed group known
        critical knownBudget uniqueLabel
  let μ := Occupancy.uniformRows V (Fin (d + 1))
  have hBound := measureReal_all_screened_remain_uncolored_le_geometric G d label seed c
    (fixed ∪ group) candidates known target critical knownBudget batch hScreened budget maxDegree uniqueLabel
  have hSub : {x | ∀ v ∈ group,
      round G label seed c (fillTrials (fixed ∪ group) known x) critical batch v = none} ⊆
    {x | ∀ v ∈ candidates,
      round G label seed c (fillTrials (fixed ∪ group) known x) critical batch v = none} :=
    fun _ h v hv => h v (hCand hv)
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans hBound).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by norm_num)

end MolloyReed.Sparsification

/- Moment and tail bounds for adaptively chosen palettes under independent
uniform trials. Each palette can depend on the fixed colors and on earlier
trials in the exposure order. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {V P : Type*} [Fintype V] [Fintype P] [Nonempty P] [DecidableEq P]
variable [LinearOrder V] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- The number of trials lying in their predicted palettes. -/
def adaptiveHits (group : Finset V) (choices : V → (V → P) → Finset P)
    (x : V → P) : ℕ :=
  (group.filter fun v => x v ∈ choices v x).card

omit [Nonempty P] [DecidableEq P] [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem sum_replace (v : V) (F : (V → P) → ℝ) :
    (∑ x : V → P, ∑ a : P, F (Function.update x v a)) =
      (Fintype.card P : ℝ) * ∑ x : V → P, F x := by
  let step (y : (V → P) × P) := (Function.update y.1 v y.2, y.1 v)
  have hStep : Function.Involutive step := by
    intro y
    rcases y with ⟨x, a⟩
    simp [step, Function.update_idem, Function.update_eq_self]
  let swap : ((V → P) × P) ≃ ((V → P) × P) := hStep.toPerm step
  have h := swap.sum_comp (fun y => F y.1)
  change (∑ y : (V → P) × P, F (Function.update y.1 v y.2)) =
    ∑ y : (V → P) × P, F y.1 at h
  simpa only [Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] using h

omit [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem sum_choice_weight (choices : Finset P) (z : ℝ) :
    (∑ a : P, if a ∈ choices then z else 1) =
      (Fintype.card P : ℝ) + (z - 1) * choices.card := by
  classical
  have hs : (∑ a : P, if a ∈ choices then z else 1) =
      (∑ a ∈ choices, z) + ∑ a ∈ choicesᶜ, (1 : ℝ) := by
    have hUn : choices ∪ choicesᶜ = Finset.univ := by simp
    rw [← hUn, Finset.sum_union disjoint_compl_right]
    congr 1
    · exact Finset.sum_congr rfl fun _ ha => if_pos ha
    · exact Finset.sum_congr rfl fun _ ha => if_neg (Finset.mem_compl.mp ha)
  rw [hs, Finset.sum_const, Finset.sum_const, Finset.card_compl, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (Finset.card_le_univ choices)]
  ring

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
open Classical in
private theorem sum_screen_weights_le (fixed group : Finset V) (known : V → P)
    (choices : V → (V → P) → Finset P) (apart : Disjoint fixed group)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (z β : ℝ) (hz : 0 ≤ z) (hβ : 0 ≤ β)
    (meanBound : ∀ v ∈ group, ∀ x, x ∈ exposedColors fixed known →
      (Fintype.card P : ℝ) + (z - 1) * (choices v x).card ≤ (Fintype.card P : ℝ) * β) :
    (∑ x : V → P, if x ∈ exposedColors fixed known then z ^ adaptiveHits group choices x else 0) ≤
      β ^ group.card * ∑ x : V → P, (if x ∈ exposedColors fixed known then 1 else 0 : ℝ) := by
  classical
  let A := exposedColors fixed known
  let wt (v : V) (x : V → P) : ℝ := if x v ∈ choices v x then z else 1
  let W (s : Finset V) (x : V → P) : ℝ := if x ∈ A then ∏ v ∈ s, wt v x else 0
  have hProd (s : Finset V) (x : V → P) :
      (∏ v ∈ s, wt v x) = z ^ adaptiveHits s choices x := by
    rw [← Finset.prod_filter]
    simp only [adaptiveHits, Finset.prod_const]
  have hRec (s : Finset V) (hSub : s ⊆ group) :
      (∑ x : V → P, W s x) ≤ β ^ s.card * ∑ x : V → P, (if x ∈ A then 1 else 0 : ℝ) := by
    induction s using Finset.induction_on_max with
    | empty => simp [W]
    | insert v s hMax ih =>
      have hv : v ∈ group := hSub (Finset.mem_insert_self _ _)
      have hvNot : v ∉ s := fun h => (lt_irrefl v) (hMax v h)
      have hOld : s ⊆ group := (Finset.subset_insert v s).trans hSub
      have hvFixed : v ∉ fixed := fun h => Finset.disjoint_left.mp apart h hv
      have hKeep (x : V → P) (a : P) :
          Function.update x v a ∈ A ↔ x ∈ A := by
        change (∀ w ∈ fixed, Function.update x v a w = known w) ↔ ∀ w ∈ fixed, x w = known w
        have hEq (w : V) (hw : w ∈ fixed) : Function.update x v a w = x w := by
          apply Function.update_of_ne
          intro heq
          subst w
          exact hvFixed hw
        exact ⟨fun h w hw => (hEq w hw).symm.trans (h w hw),
          fun h w hw => (hEq w hw).trans (h w hw)⟩
      have hPool (w : V) (hw : w ∈ group) (hwv : w ≤ v) (x : V → P) (a : P) :
          choices w (Function.update x v a) = choices w x := by
        apply locality w hw
        intro u hu
        apply Function.update_of_ne
        intro hEq
        subst u
        rcases Finset.mem_union.mp hu with hFixed | hEarly
        · exact hvFixed hFixed
        · exact (not_lt_of_ge hwv) (Finset.mem_filter.mp hEarly).2
      have hFactor (x : V → P) (a : P) :
          W (insert v s) (Function.update x v a) = W s x * (if a ∈ choices v x then z else 1) := by
        have hWeights : (∏ w ∈ s, wt w (Function.update x v a)) = ∏ w ∈ s, wt w x := by
          apply Finset.prod_congr rfl
          intro w hw
          have hlt := hMax w hw
          simp only [wt, hPool w (hOld hw) hlt.le x a, Function.update_of_ne hlt.ne]
        by_cases hx : x ∈ A
        · simp only [W, if_pos hx, if_pos ((hKeep x a).mpr hx),
            Finset.prod_insert hvNot, hWeights, wt, Function.update_self, hPool v hv le_rfl x a, mul_comm]
        · simp only [W, if_neg hx, if_neg (fun h => hx ((hKeep x a).mp h)), zero_mul]
      have hMean (x : V → P) : (∑ a : P, W (insert v s) (Function.update x v a)) ≤
          (Fintype.card P : ℝ) * β * W s x := by
        simp only [hFactor, ← Finset.mul_sum, sum_choice_weight]
        by_cases hx : x ∈ A
        · rw [mul_comm ((Fintype.card P : ℝ) * β)]
          exact mul_le_mul_of_nonneg_left (meanBound v hv x hx) (by simp [W, hx, wt]; positivity)
        · simp [W, hx]
      have hPos : 0 < (Fintype.card P : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card P)
      have hNext : (∑ x : V → P, W (insert v s) x) ≤ β * ∑ x : V → P, W s x := by
        apply (mul_le_mul_iff_right₀ hPos).mp
        rw [← sum_replace v, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => hMean x
      rw [Finset.card_insert_of_notMem hvNot, pow_succ', mul_assoc]
      exact hNext.trans (mul_le_mul_of_nonneg_left (ih hOld) hβ)
  simpa only [W, hProd] using hRec group (fun _ hx => hx)

omit [DecidableEq P] in
open Classical in
private theorem measureReal_uniform_eq_sum (E : Set (V → P)) :
    (Occupancy.uniformRows V P).real E =
      (1 / (Fintype.card P : ℝ)) ^ Fintype.card V * ∑ x : V → P, (if x ∈ E then 1 else 0 : ℝ) := by
  let m := Occupancy.uniformRows V P
  let fiber := (Finset.univ : Finset (V → P)).filter fun x => x ∈ E
  have hUnion : E = ⋃ x ∈ fiber, ({x} : Set (V → P)) := by
    ext x
    simp [fiber]
  have hPair : (fiber : Set (V → P)).PairwiseDisjoint (fun x => ({x} : Set (V → P))) := by
    intro x _ y _ hne
    exact Set.disjoint_singleton.mpr hne
  have hMass (x : V → P) : m.real {x} = (1 / (Fintype.card P : ℝ)) ^ Fintype.card V := by
    change (Measure.pi (fun _ : V => (PMF.uniformOfFintype P).toMeasure)).real {x} = _
    rw [Measure.real, Measure.pi_singleton]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
    simp [one_div]
  have hSum : m.real E = ∑ x ∈ fiber, m.real {x} := by
    rw [hUnion, measureReal_biUnion_finset hPair (fun _ _ => measurableSet_singleton _)]
  change m.real E = _
  rw [hSum]
  simp_rw [hMass]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  exact mul_comm _ _

private theorem measureReal_adaptive_tail_le (fixed group : Finset V) (known : V → P)
    (choices : V → (V → P) → Finset P) (apart : Disjoint fixed group)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (z β cut : ℝ) (hz : 0 ≤ z) (hβ : 0 ≤ β) (hCut : 0 < cut)
    (meanBound : ∀ v ∈ group, ∀ x, x ∈ exposedColors fixed known →
      (Fintype.card P : ℝ) + (z - 1) * (choices v x).card ≤ (Fintype.card P : ℝ) * β)
    (E : Set (V → P)) (weight : ∀ x ∈ E, cut ≤ z ^ adaptiveHits group choices x) :
    (Occupancy.uniformRows V P).real (exposedColors fixed known ∩ E) ≤
      (Occupancy.uniformRows V P).real (exposedColors fixed known) * (β ^ group.card / cut) := by
  classical
  have hSum : cut * (∑ x : V → P, @ite ℝ (x ∈ exposedColors fixed known ∩ E)
        (Classical.propDecidable _) 1 0) ≤
      ∑ x : V → P, (if x ∈ exposedColors fixed known then z ^ adaptiveHits group choices x else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hAE : x ∈ exposedColors fixed known ∩ E
    · simpa only [if_pos hAE, if_pos hAE.1, mul_one] using weight x hAE.2
    · simp only [if_neg hAE, mul_zero]
      split <;> positivity
  have hMoment := sum_screen_weights_le fixed group known choices apart locality z β hz hβ meanBound
  have hResult := hSum.trans hMoment
  rw [measureReal_uniform_eq_sum, measureReal_uniform_eq_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hCut).mpr (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hResult)

/-- A lower bound on the fraction of admissible colors at each reveal
controls the probability of too few hits. -/
theorem measureReal_adaptive_few_le (fixed group : Finset V) (known : V → P)
    (choices : V → (V → P) → Finset P) (apart : Disjoint fixed group)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (α : ℝ) (hα : α ≤ 1) (k : ℕ)
    (cardBound : ∀ v ∈ group, ∀ x, x ∈ exposedColors fixed known →
      α * Fintype.card P ≤ (choices v x).card) :
    (Occupancy.uniformRows V P).real
      (exposedColors fixed known ∩ {x | adaptiveHits group choices x ≤ k}) ≤
      (Occupancy.uniformRows V P).real (exposedColors fixed known) *
        ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ k) := by
  apply measureReal_adaptive_tail_le fixed group known choices apart locality
    (1 / 2) (1 - α / 2) ((1 / 2 : ℝ) ^ k) (by norm_num) (by linarith) (by positivity)
  · intro v hv x hx
    have h := cardBound v hv x hx
    linarith
  · intro x hx
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hx

/-- An upper bound on the fraction of marked colors at each reveal
controls the probability of too many hits. -/
theorem measureReal_adaptive_many_le (fixed group : Finset V) (known : V → P)
    (choices : V → (V → P) → Finset P) (apart : Disjoint fixed group)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ)
    (cardBound : ∀ v ∈ group, ∀ x, x ∈ exposedColors fixed known →
      ((choices v x).card : ℝ) ≤ ρ * Fintype.card P) :
    (Occupancy.uniformRows V P).real
      (exposedColors fixed known ∩ {x | k ≤ adaptiveHits group choices x}) ≤
      (Occupancy.uniformRows V P).real (exposedColors fixed known) * ((1 + ρ) ^ group.card / (2 : ℝ) ^ k) := by
  apply measureReal_adaptive_tail_le fixed group known choices apart locality
    2 (1 + ρ) ((2 : ℝ) ^ k) (by norm_num) (by positivity) (by positivity)
  · intro v hv x hx
    have h := cardBound v hv x hx
    linarith
  · intro x hx
    exact pow_le_pow_right₀ (by norm_num) hx

omit [DecidableEq P] in
private theorem measureReal_exposed_inter_fill (past : Finset V) (known : V → P) (E : Set (V → P)) :
    (Occupancy.uniformRows V P).real (exposedColors past known ∩ E) =
      (Occupancy.uniformRows V P).real (exposedColors past known) *
        (Occupancy.uniformRows V P).real (fillTrials past known ⁻¹' E) := by
  let μ := Occupancy.uniformRows V P
  let A := exposedColors past known
  let B := fillTrials past known ⁻¹' E
  let X (i : V) (x : V → P) := x i
  have hX : iIndepFun X μ := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hDependentA : DependsOn (fun x => x ∈ A) (past : Set V) := by
    intro x y hxy
    apply propext
    exact ⟨fun hx w hw => (hxy w hw).symm.trans (hx w hw),
      fun hy w hw => (hxy w hw).trans (hy w hw)⟩
  have hDependentB : DependsOn (fun x => x ∈ B) ((pastᶜ : Finset V) : Set V) := by
    intro x y hxy
    have hFill : fillTrials past known x = fillTrials past known y := by
      funext w
      by_cases hw : w ∈ past
      · simp [fillTrials, hw]
      · simpa only [fillTrials, if_neg hw] using hxy w (Finset.mem_compl.mpr hw)
    change (fillTrials past known x ∈ E) = (fillTrials past known y ∈ E)
    rw [hFill]
  have hInd : IndepSet A B μ :=
    indepSet_of_dependsOn X hX (fun i => measurable_pi_apply i)
      past pastᶜ disjoint_compl_right A B hDependentA hDependentB
  have hSame : A ∩ E = A ∩ B := by
    ext x
    change (x ∈ A ∧ x ∈ E) ↔ (x ∈ A ∧ fillTrials past known x ∈ E)
    have hFill (hx : x ∈ A) : fillTrials past known x = x := by
      funext w
      by_cases hw : w ∈ past
      · exact (if_pos hw).trans (hx w hw).symm
      · exact if_neg hw
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, by simpa only [hFill hx] using he⟩,
      fun ⟨hx, he⟩ => ⟨hx, by simpa only [hFill hx] using he⟩⟩
  change μ.real (A ∩ E) = μ.real A * μ.real B
  rw [hSame]
  simp only [Measure.real, hInd.measure_inter_eq_mul, ENNReal.toReal_mul]

omit [DecidableEq P] in
/-- Integrate a uniform bound on the unseen trials over all qualifying
values of the exposed trials. -/
theorem measureReal_inter_le_of_exposure (past : Finset V) (good E : Set (V → P)) (q : ℝ)
    (locality : DependsOn (fun x => x ∈ good) (past : Set V))
    (outsideBound : ∀ known ∈ good,
      (Occupancy.uniformRows V P).real (fillTrials past known ⁻¹' E) ≤ q) :
    (Occupancy.uniformRows V P).real (good ∩ E) ≤ (Occupancy.uniformRows V P).real good * q := by
  classical
  let μ := Occupancy.uniformRows V P
  let Values := past → P
  let extend (a : Values) (v : V) : P :=
    if h : v ∈ past then a ⟨v, h⟩ else Classical.choice ‹Nonempty P›
  let cell (a : Values) := exposedColors past (extend a)
  let qualifying : Finset Values := Finset.univ.filter fun a => extend a ∈ good
  have hEval (a : Values) (v : past) : extend a v = a v := dif_pos v.property
  have hGood : good = ⋃ a ∈ qualifying, cell a := by
    ext x
    constructor
    · intro hx
      let a : Values := fun v => x v
      have ha : x ∈ cell a := fun w hw => (hEval a ⟨w, hw⟩).symm
      have hMember : extend a ∈ good := Eq.mp (locality ha) hx
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMember⟩, ha⟩⟩
    · intro hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hQ, hCell⟩ := Set.mem_iUnion.mp ha
      exact Eq.mp (locality hCell).symm (Finset.mem_filter.mp hQ).2
  have hPair : (qualifying : Set Values).PairwiseDisjoint cell := by
    intro a _ b _ hne
    refine Set.disjoint_left.mpr fun x hA hB => hne ?_
    funext v
    exact (hEval a v).symm.trans (((hA v v.property).symm.trans (hB v v.property)).trans (hEval b v))
  have hEvent : good ∩ E = ⋃ a ∈ qualifying, cell a ∩ E := by
    rw [hGood]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_and_right]
  have hPairEvent : (qualifying : Set Values).PairwiseDisjoint (fun a => cell a ∩ E) :=
    fun _ ha _ hb hne => (hPair ha hb hne).mono Set.inter_subset_left Set.inter_subset_left
  change μ.real (good ∩ E) ≤ μ.real good * q
  rw [hEvent, hGood,
    measureReal_biUnion_finset hPairEvent (fun _ _ => (Set.to_countable _).measurableSet),
    measureReal_biUnion_finset hPair (fun _ _ => (Set.to_countable _).measurableSet), Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  change μ.real (exposedColors past (extend a) ∩ E) ≤ μ.real (cell a) * q
  rw [measureReal_exposed_inter_fill]
  exact mul_le_mul_of_nonneg_left (outsideBound _ (Finset.mem_filter.mp ha).2) measureReal_nonneg

open SimpleGraph in
/-- Probability that a waiting group produces too few fresh candidates
after accounting for later repetitions. -/
theorem measureReal_too_few_screenable_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (label : V → V → Fin (d + 1)) (seed c : V → Option (Fin (d + 1)))
    (fixed group : Finset V) (known : V → Fin (d + 1)) (critical knownBudget m kFresh kRepeat : ℕ)
    (apart : Disjoint fixed group) (α ρ : ℝ) (hα : α ≤ 1) (hρ : 0 ≤ ρ)
    (positiveBudget : 0 < knownBudget) (lower reserve cap : ℕ)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (available : ∀ v ∈ group, reserve ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ∀ v ∈ group, ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ cap)
    (slack : lower + 2 * fixed.card + cap + 2 * group.card ≤ reserve)
    (freshRate : α * (d + 1 : ℝ) ≤ lower) (repeatRate : 2 * (group.card : ℝ) ≤ ρ * (d + 1 : ℝ))
    (enough : m + 2 * kRepeat ≤ kFresh + 1) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | (group.filter fun v => x v ∈ freshChoices G label seed c fixed group x critical knownBudget v).card <
        m + 2 * (group.filter fun v => x v ∈ repeatedChoices G label group x v).card}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
        ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ kFresh + (1 + ρ) ^ group.card / (2 : ℝ) ^ kRepeat) := by
  let fresh (v : V) (x : V → Fin (d + 1)) := freshChoices G label seed c fixed group x critical knownBudget v
  let repeated (v : V) (x : V → Fin (d + 1)) := repeatedChoices G label group x v
  let μ := Occupancy.uniformRows V (Fin (d + 1))
  let A := exposedColors fixed known
  let F : Set (V → Fin (d + 1)) := {x | adaptiveHits group fresh x ≤ kFresh}
  let R : Set (V → Fin (d + 1)) := {x | kRepeat ≤ adaptiveHits group repeated x}
  have hF : μ.real (A ∩ F) ≤ μ.real A * ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ kFresh) := by
    refine measureReal_adaptive_few_le fixed group known fresh apart ?_ α hα kFresh ?_
    · exact fun v _ x y => freshChoices_congr G label seed c fixed group x y critical knownBudget v
    · intro v hv x _
      have hCard := freshChoices_card_ge_of_caps G label seed c fixed group x critical knownBudget
        v lower reserve cap positiveBudget uniqueLabel (available v hv) (saturated v hv) slack
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact freshRate.trans (by exact_mod_cast hCard)
  have hR : μ.real (A ∩ R) ≤ μ.real A * ((1 + ρ) ^ group.card / (2 : ℝ) ^ kRepeat) := by
    refine measureReal_adaptive_many_le fixed group known repeated apart ?_ ρ hρ kRepeat ?_
    · exact fun v _ x y h => repeatedChoices_congr G label group x y v
        (fun u hu => h u (Finset.mem_union_right _ hu))
    · intro v _ x _
      have hPrior : (earlierVertices group v).card ≤ group.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hCard := (repeatedChoices_card_le G label group x v).trans (Nat.mul_le_mul_left _ hPrior)
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact (by exact_mod_cast hCard : ((repeated v x).card : ℝ) ≤ 2 * group.card).trans repeatRate
  have hSub : (A ∩ {x | adaptiveHits group fresh x < m + 2 * adaptiveHits group repeated x}) ⊆
      (A ∩ F) ∪ (A ∩ R) := by
    rintro x ⟨hA, hx⟩
    by_cases hFew : x ∈ F
    · exact Or.inl ⟨hA, hFew⟩
    · by_cases hMany : x ∈ R
      · exact Or.inr ⟨hA, hMany⟩
      · exfalso
        change ¬ adaptiveHits group fresh x ≤ kFresh at hFew
        change ¬ kRepeat ≤ adaptiveHits group repeated x at hMany
        change adaptiveHits group fresh x < m + 2 * adaptiveHits group repeated x at hx
        omega
  exact (measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hF hR).trans_eq (by rw [mul_add])))

omit [Fintype V] [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem adaptiveHits_congr (fixed group : Finset V)
    (choices : V → (V → P) → Finset P)
    (locality : ∀ v ∈ group, ∀ x y, (∀ w ∈ fixed ∪ earlierVertices group v, x w = y w) →
      choices v x = choices v y)
    (x y : V → P) (agree : ∀ w ∈ fixed ∪ group, x w = y w) :
    adaptiveHits group choices x = adaptiveHits group choices y := by
  unfold adaptiveHits
  congr 1
  ext v
  by_cases hv : v ∈ group
  · have hEq := locality v hv x y (fun w hw =>
      agree w (Finset.union_subset_union (fun _ h => h) (Finset.filter_subset _ _) hw))
    simp [hv, hEq, agree v (Finset.mem_union_right _ hv)]
  · simp [hv]

open SimpleGraph in
/-- With the listed bounds on the current reserve and saturated neighbors,
the survival probability of a prescribed waiting group is controlled even
after fixing another set of trial colors in that round. -/
theorem measureReal_waiting_group_uncolored_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (label : V → V → Fin (d + 1)) (seed c : V → Option (Fin (d + 1)))
    (fixed group : Finset V) (known : V → Fin (d + 1)) (critical knownBudget batch m kFresh kRepeat : ℕ)
    (apart : Disjoint fixed group) (α ρ : ℝ) (hα : α ≤ 1) (hρ : 0 ≤ ρ)
    (positiveBudget : 0 < knownBudget) (budget : knownBudget + 10 ≤ batch + 1)
    (lower reserve cap : ℕ) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (uncolored : ∀ v ∈ group, c v = none)
    (available : ∀ v ∈ group, reserve ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ∀ v ∈ group, ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ cap)
    (slack : lower + 2 * fixed.card + cap + 2 * group.card ≤ reserve)
    (freshRate : α * (d + 1 : ℝ) ≤ lower) (repeatRate : 2 * (group.card : ℝ) ≤ ρ * (d + 1 : ℝ))
    (enough : m + 2 * kRepeat ≤ kFresh + 1) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | ∀ v ∈ group, round G label seed c x critical batch v = none}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
      ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ kFresh +
        (1 + ρ) ^ group.card / (2 : ℝ) ^ kRepeat + 2 * (49 / 50 : ℝ) ^ m) := by
  let μ := Occupancy.uniformRows V (Fin (d + 1))
  let A := exposedColors fixed known
  let fresh (v : V) (x : V → Fin (d + 1)) := freshChoices G label seed c fixed group x critical knownBudget v
  let repeated (v : V) (x : V → Fin (d + 1)) := repeatedChoices G label group x v
  let good : Set (V → Fin (d + 1)) :=
    {x | x ∈ A ∧ m + 2 * adaptiveHits group repeated x ≤ adaptiveHits group fresh x}
  let bad : Set (V → Fin (d + 1)) :=
    {x | x ∈ A ∧ adaptiveHits group fresh x < m + 2 * adaptiveHits group repeated x}
  let E : Set (V → Fin (d + 1)) := {x | ∀ v ∈ group, round G label seed c x critical batch v = none}
  let q : ℝ := 2 * (49 / 50 : ℝ) ^ m
  have hBad := measureReal_too_few_screenable_le G d label seed c fixed group known critical knownBudget
    m kFresh kRepeat apart α ρ hα hρ positiveBudget lower reserve cap uniqueLabel available saturated
    slack freshRate repeatRate enough
  have hLocal : DependsOn (fun x => x ∈ good) ((fixed ∪ group : Finset V) : Set V) := by
    intro x y hAgree
    have hA : (x ∈ A) = (y ∈ A) := by
      apply propext
      exact ⟨fun hx w hw => (hAgree w (Finset.mem_union_left _ hw)).symm.trans (hx w hw),
        fun hy w hw => (hAgree w (Finset.mem_union_left _ hw)).trans (hy w hw)⟩
    have hFresh := adaptiveHits_congr fixed group fresh
      (fun v _ a b => freshChoices_congr G label seed c fixed group a b critical knownBudget v)
      x y hAgree
    have hRepeated := adaptiveHits_congr fixed group repeated
      (fun v _ a b h => repeatedChoices_congr G label group a b v
        (fun w hw => h w (Finset.mem_union_right _ hw))) x y hAgree
    change (x ∈ A ∧ m + 2 * adaptiveHits group repeated x ≤ adaptiveHits group fresh x) =
      (y ∈ A ∧ m + 2 * adaptiveHits group repeated y ≤ adaptiveHits group fresh y)
    rw [hA, hFresh, hRepeated]
  have hGood : μ.real (good ∩ E) ≤ μ.real good * q := by
    refine measureReal_inter_le_of_exposure (fixed ∪ group) good E q hLocal ?_
    intro x hx
    have hFresh : m + 2 * adaptiveHits group repeated x ≤ adaptiveHits group fresh x := hx.2
    have hLoss := repeatCounts_le_twice_repetitionTrials G label group x uniqueLabel
    have hEnough : m + repeatCount group (some ∘ x) +
        repeatCount group (fun v => trialTarget G label v (x v)) ≤
        (group.filter fun v => x v ∈ freshChoices G label seed c fixed group x critical knownBudget v).card := by
      change _ ≤ adaptiveHits group fresh x
      change _ ≤ 2 * adaptiveHits group repeated x at hLoss
      omega
    exact measureReal_all_group_remain_uncolored_le_of_fresh G d label seed c fixed group x
      critical knownBudget batch m uncolored budget maxDegree uniqueLabel hEnough
  have hSub : A ∩ E ⊆ bad ∪ (good ∩ E) := by
    rintro x ⟨hFixed, he⟩
    by_cases h : m + 2 * adaptiveHits group repeated x ≤ adaptiveHits group fresh x
    · exact Or.inr ⟨⟨hFixed, h⟩, he⟩
    · exact Or.inl ⟨hFixed, lt_of_not_ge h⟩
  have hGoodA : μ.real good ≤ μ.real A := measureReal_mono
    (fun _ (h : _ ∈ good) => h.1) (measure_ne_top _ _)
  calc
    μ.real (A ∩ E) ≤ μ.real (bad ∪ (good ∩ E)) := measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ μ.real bad + μ.real (good ∩ E) := measureReal_union_le _ _
    _ ≤ μ.real A * ((1 - α / 2) ^ group.card / (1 / 2 : ℝ) ^ kFresh +
          (1 + ρ) ^ group.card / (2 : ℝ) ^ kRepeat) + μ.real A * q :=
      add_le_add hBad (hGood.trans (mul_le_mul_of_nonneg_right hGoodA (by positivity)))
    _ = _ := by
      dsimp only [q, A, μ]
      ring

end MolloyReed.Sparsification

/- Explicit constants for the one-round survival estimate. -/

namespace MolloyReed.Sparsification

open MeasureTheory SimpleGraph

/-- The per-vertex decay factor in the waiting-group estimate. -/
noncomputable def waitingDecay : ℝ := 1 - 1 / 8388608

theorem waitingDecay_pos : 0 < waitingDecay := by norm_num [waitingDecay]
theorem waitingDecay_lt_one : waitingDecay < 1 := by norm_num [waitingDecay]

private theorem sub_pow_le_reciprocal (a : ℝ) (n : ℕ) (ha : 0 ≤ a) (ha₁ : a < 1) :
    (1 - a) ^ n ≤ 1 / (1 + (n : ℝ) * a) := by
  have hPos : 0 < 1 - a := sub_pos.mpr ha₁
  have hDen : 0 < 1 + (n : ℝ) * a := by positivity
  have hBase : 1 + a ≤ 1 / (1 - a) := (le_div_iff₀ hPos).mpr (by nlinarith [sq_nonneg a])
  have hInv : 1 + (n : ℝ) * a ≤ (1 / (1 - a)) ^ n :=
    (one_add_mul_le_pow (by linarith : -2 ≤ a) n).trans
      (pow_le_pow_left₀ (by positivity) hBase n)
  rw [one_div_pow] at hInv
  apply (le_div_iff₀ hDen).mpr
  simpa only [mul_comm] using (le_div_iff₀ (pow_pos hPos n)).mp hInv

private theorem fresh_block_le :
    (1 - 1 / 8192 : ℝ) ^ 65536 ≤ 1 / 9 :=
  (sub_pow_le_reciprocal (1 / 8192) 65536 (by norm_num) (by norm_num)).trans_eq (by norm_num)

private theorem repetition_block_le :
    (1 + 1 / 16777216 : ℝ) ^ 65536 ≤ 3 / 2 := by
  let a : ℝ := 1 / 16777216
  have hBern : (255 / 256 : ℝ) ≤ (1 - a) ^ 65536 := calc
    (255 / 256 : ℝ) = 1 + (↑(65536 : ℕ) : ℝ) * (-a) := by norm_num [a]
    _ ≤ (1 + -a) ^ 65536 := one_add_mul_le_pow (by norm_num [a]) _
    _ = (1 - a) ^ 65536 := by rw [sub_eq_add_neg]
  have hInv : 1 + a ≤ 1 / (1 - a) := by norm_num [a]
  change (1 + a) ^ 65536 ≤ 3 / 2
  calc
    (1 + a) ^ 65536 ≤ (1 / (1 - a)) ^ 65536 := pow_le_pow_left₀ (by norm_num [a]) hInv _
    _ = 1 / (1 - a) ^ 65536 := by rw [one_div_pow]
    _ ≤ 1 / (255 / 256 : ℝ) := one_div_le_one_div_of_le (by norm_num) hBern
    _ ≤ 3 / 2 := by norm_num

private theorem decay_block_ge : (49 / 50 : ℝ) ≤ waitingDecay ^ 65536 := by
  calc
    (49 / 50 : ℝ) ≤ 1 + (↑(65536 : ℕ) : ℝ) * (-(1 / 8388608)) := by norm_num
    _ ≤ (1 + -(1 / 8388608 : ℝ)) ^ 65536 := one_add_mul_le_pow (by norm_num) _
    _ = waitingDecay ^ 65536 := by rw [waitingDecay, sub_eq_add_neg]

private theorem waiting_terms_le (n : ℕ) :
    (1 - (1 / 4096 : ℝ) / 2) ^ n / (1 / 2 : ℝ) ^ (3 * (n / 65536)) +
        (1 + (1 / 16777216 : ℝ)) ^ n / (2 : ℝ) ^ (n / 65536) +
        2 * (49 / 50 : ℝ) ^ (n / 65536) ≤ 6 * waitingDecay ^ n := by
  let q := n / 65536
  have hlo : 65536 * q ≤ n := by dsimp [q]; omega
  have hhi : n ≤ 65536 * (q + 1) := by dsimp [q]; omega
  let a : ℝ := 1 - 1 / 8192
  let b : ℝ := 1 + 1 / 16777216
  have hFresh : a ^ n / (1 / 2 : ℝ) ^ (3 * q) ≤ (8 / 9 : ℝ) ^ q := by
    apply (div_le_iff₀ (by positivity : 0 < (1 / 2 : ℝ) ^ (3 * q))).mpr
    calc
      a ^ n ≤ a ^ (65536 * q) :=
        pow_le_pow_of_le_one (by norm_num [a]) (by norm_num [a]) hlo
      _ = (a ^ 65536) ^ q := pow_mul _ _ _
      _ ≤ (1 / 9 : ℝ) ^ q := pow_le_pow_left₀ (by positivity) fresh_block_le _
      _ = (8 / 9 : ℝ) ^ q * (1 / 2 : ℝ) ^ (3 * q) := by
        rw [pow_mul _ 3, ← mul_pow]
        norm_num
  have hRepeated : b ^ n / (2 : ℝ) ^ q ≤ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ q := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ q)).mpr
    calc
      b ^ n ≤ b ^ (65536 * (q + 1)) := pow_le_pow_right₀ (by norm_num [b]) hhi
      _ = (b ^ 65536) ^ (q + 1) := pow_mul _ _ _
      _ ≤ (3 / 2 : ℝ) ^ (q + 1) := pow_le_pow_left₀ (by positivity) repetition_block_le _
      _ = (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ q * (2 : ℝ) ^ q := by
        rw [mul_assoc, ← mul_pow, pow_succ']
        norm_num
  have hFresh' : a ^ n / (1 / 2 : ℝ) ^ (3 * q) ≤ (49 / 50 : ℝ) ^ q :=
    hFresh.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hRepeated' : b ^ n / (2 : ℝ) ^ q ≤ (3 / 2 : ℝ) * (49 / 50 : ℝ) ^ q :=
    hRepeated.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num))
  have hScaled : (49 / 50 : ℝ) ^ q * (49 / 50) ≤ waitingDecay ^ n := calc
    (49 / 50 : ℝ) ^ q * (49 / 50) = (49 / 50 : ℝ) ^ (q + 1) := (pow_succ _ _).symm
    _ ≤ (waitingDecay ^ 65536) ^ (q + 1) := pow_le_pow_left₀ (by norm_num) decay_block_ge _
    _ = waitingDecay ^ (65536 * (q + 1)) := (pow_mul _ _ _).symm
    _ ≤ waitingDecay ^ n := pow_le_pow_of_le_one waitingDecay_pos.le waitingDecay_lt_one.le hhi
  rw [show (1 - (1 / 4096 : ℝ) / 2) = a by norm_num [a]]
  change a ^ n / (1 / 2 : ℝ) ^ (3 * q) + b ^ n / (2 : ℝ) ^ q +
    2 * (49 / 50 : ℝ) ^ q ≤ 6 * waitingDecay ^ n
  nlinarith only [hFresh', hRepeated', hScaled, pow_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 50) q]

/-- A degree-independent geometric bound for one round, with the prescribed
trial colors and the local number of saturated neighbors exposed. -/
theorem measureReal_waiting_group_uncolored_le_geometric {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (label : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (fixed group : Finset V) (known : V → Fin (d + 1))
    (critical batch : ℕ) (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch)
    (apart : Disjoint fixed group) (fewFixed : fixed.card ≤ d / 1073741824)
    (smallGroup : group.card ≤ d / 1073741824) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (uncolored : ∀ v ∈ group, c v = none)
    (available : ∀ v ∈ group, d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (saturated : ∀ v ∈ group, ((G.neighborFinset v).filter
      fun u => critical ≤ (newRejects G label seed c u).card).card ≤ d / 1073741824) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | ∀ v ∈ group, round G label seed c x critical batch v = none}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
      (6 * waitingDecay ^ group.card) := by
  have hSlack : d / 2048 + 2 * fixed.card + d / 1073741824 + 2 * group.card ≤ d / 1024 := by omega
  have hFreshNat : d + 1 ≤ 4096 * (d / 2048) := by omega
  have hFreshCast : (d : ℝ) + 1 ≤ 4096 * ((d / 2048 : ℕ) : ℝ) := by exact_mod_cast hFreshNat
  have hFresh : (1 / 4096 : ℝ) * (d + 1 : ℝ) ≤ (d / 2048 : ℕ) := by linarith
  have hRepeatNat : 33554432 * group.card ≤ d + 1 := by omega
  have hRepeatCast : (33554432 : ℝ) * group.card ≤ (d : ℝ) + 1 := by exact_mod_cast hRepeatNat
  have hRepeat : 2 * (group.card : ℝ) ≤ (1 / 16777216 : ℝ) * (d + 1 : ℝ) := by linarith
  let q := group.card / 65536
  refine (measureReal_waiting_group_uncolored_le G d label seed c fixed group known critical 1 batch
    q (3 * q) q apart (1 / 4096) (1 / 16777216) (by norm_num) (by norm_num)
    (by decide) (by omega) (d / 2048) (d / 1024) (d / 1073741824)
    maxDegree uniqueLabel uncolored available saturated hSlack hFresh hRepeat (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_left (waiting_terms_le group.card) measureReal_nonneg

end MolloyReed.Sparsification

/- Rounds that leave an uncolored vertex fixed when too many of its
neighbors have reached their reject budget. A vertex that later contributes
a reject must have stayed below the threshold throughout its wait. -/

namespace MolloyReed.Sparsification

open SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- The neighbors which have reached the cumulative reject threshold. -/
def saturatedNeighbors (seed c : V → Option P) (critical : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => critical ≤ (newRejects G label seed c u).card

theorem newRejects_mono (seed c p : V → Option P) (ext : Extends c p) (u : V) :
    newRejects G label seed c u ⊆ newRejects G label seed p u := by
  intro v hv
  obtain ⟨hit, hSeed⟩ := Finset.mem_filter.mp hv
  obtain ⟨adj, color⟩ := Finset.mem_filter.mp hit
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨adj, ext v _ color⟩, hSeed⟩

theorem saturatedNeighbors_mono (seed c p : V → Option P) (ext : Extends c p)
    (critical : ℕ) (v : V) :
    saturatedNeighbors G label seed c critical v ⊆ saturatedNeighbors G label seed p critical v := by
  intro u hu
  obtain ⟨adj, count⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨adj, count.trans (Finset.card_le_card (newRejects_mono G label seed c p ext u))⟩

noncomputable def freezeRound (seed c : V → Option P) (trial : V → P)
    (critical batch cap : ℕ) (v : V) : Option P :=
  if cap < (saturatedNeighbors G label seed c critical v).card then c v
  else round G label seed c trial critical batch v

theorem freezeRound_eq_round (seed c : V → Option P) (trial : V → P)
    (critical batch cap : ℕ) (v : V)
    (safe : (saturatedNeighbors G label seed c critical v).card ≤ cap) :
    freezeRound G label seed c trial critical batch cap v = round G label seed c trial critical batch v := by
  exact if_neg safe.not_gt

theorem freezeRound_extends (seed c : V → Option P) (trial : V → P) (critical batch cap : ℕ) :
    Extends c (freezeRound G label seed c trial critical batch cap) := by
  intro v a color
  by_cases hv : cap < (saturatedNeighbors G label seed c critical v).card
  · simpa [freezeRound, hv] using color
  · simpa [freezeRound, hv] using round_extends G label seed c trial critical batch v a color

private theorem round_extends_freezeRound (seed c : V → Option P) (trial : V → P)
    (critical batch cap : ℕ) :
    Extends (freezeRound G label seed c trial critical batch cap) (round G label seed c trial critical batch) := by
  intro v a color
  by_cases hv : cap < (saturatedNeighbors G label seed c critical v).card
  · exact round_extends G label seed c trial critical batch v a (by simpa [freezeRound, hv] using color)
  · simpa [freezeRound, hv] using color

theorem freezeRound_proper (seed c : V → Option P) (trial : V → P) (critical batch cap : ℕ)
    (proper : Proper G c) : Proper G (freezeRound G label seed c trial critical batch cap) := by
  intro v w a adj hv hw
  have hExt := round_extends_freezeRound G label seed c trial critical batch cap
  exact round_proper G label seed c trial critical batch proper v w a adj (hExt v a hv) (hExt w a hw)

noncomputable def freezeRun (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) : V → Option P :=
  trials.foldl (fun state trial => freezeRound G label seed state trial critical batch cap) c

theorem freezeRun_extends (seed c : V → Option P) (trials : List (V → P)) (critical batch cap : ℕ) :
    Extends c (freezeRun G label seed c trials critical batch cap) := by
  induction trials generalizing c with
  | nil => exact fun _ _ h => h
  | cons trial trials ih =>
    exact fun v a h => ih _ v a (freezeRound_extends G label seed c trial critical batch cap v a h)

theorem freezeRun_append (seed c : V → Option P) (before after : List (V → P))
    (critical batch cap : ℕ) :
    freezeRun G label seed c (before ++ after) critical batch cap =
      freezeRun G label seed (freezeRun G label seed c before critical batch cap) after critical batch cap := by
  simp only [freezeRun, List.foldl_append]

theorem freezeRun_proper (seed c : V → Option P) (trials : List (V → P)) (critical batch cap : ℕ)
    (proper : Proper G c) : Proper G (freezeRun G label seed c trials critical batch cap) := by
  induction trials generalizing c with
  | nil => exact proper
  | cons trial trials ih =>
    exact ih _ (freezeRound_proper G label seed c trial critical batch cap proper)

theorem freezeRun_newRejects_card_le (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) (u : V) (initial : (newRejects G label seed c u).card ≤ critical + batch) :
    (newRejects G label seed (freezeRun G label seed c trials critical batch cap) u).card ≤ critical + batch := by
  induction trials generalizing c with
  | nil => exact initial
  | cons trial trials ih =>
    apply ih
    refine (Finset.card_le_card (newRejects_mono G label seed _ _
      (round_extends_freezeRound G label seed c trial critical batch cap) u)).trans ?_
    exact (newRejects_round_card_le G label seed c trial critical batch u).trans (max_le initial le_rfl)

theorem freezeRun_incomingRejects_card_le (seed : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) (u : V) :
    (incomingRejects G label (freezeRun G label seed seed trials critical batch cap) u).card ≤
      (incomingRejects G label seed u).card + (critical + batch) := by
  classical
  let final := freezeRun G label seed seed trials critical batch cap
  have hEmpty : newRejects G label seed seed u = ∅ := by
    ext v
    cases hv : seed v <;> simp [newRejects, incomingRejects, hv]
  have hNew : (newRejects G label seed final u).card ≤ critical + batch :=
    freezeRun_newRejects_card_le G label seed seed trials critical batch cap u (by simp [hEmpty])
  have hSub : incomingRejects G label final u ⊆
      incomingRejects G label seed u ∪ newRejects G label seed final u := by
    intro v hv
    obtain ⟨adj, hColor⟩ := Finset.mem_filter.mp hv
    cases hSeed : seed v with
    | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hSeed⟩)
    | some a =>
      have hExt := freezeRun_extends G label seed seed trials critical batch cap v a hSeed
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨adj, hSeed.trans (hExt.symm.trans hColor)⟩)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hNew _))

/-- A frozen uncolored vertex can never acquire a color, because its set
of saturated neighbors only grows. -/
theorem freezeRun_none_of_frozen (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) (v : V) (uncolored : c v = none)
    (frozen : cap < (saturatedNeighbors G label seed c critical v).card) :
    freezeRun G label seed c trials critical batch cap v = none := by
  induction trials generalizing c with
  | nil => exact uncolored
  | cons trial trials ih =>
    apply ih
    · simpa [freezeRound, frozen] using uncolored
    · exact frozen.trans_le (Finset.card_le_card (saturatedNeighbors_mono G label seed c _
        (freezeRound_extends G label seed c trial critical batch cap) critical v))

/-- Any vertex that gets a color later was below the frozen threshold at
every prefix where it was still uncolored. -/
theorem safe_of_later_color (seed c : V → Option P) (before after : List (V → P))
    (critical batch cap : ℕ) (v : V) (a : P)
    (uncolored : freezeRun G label seed c before critical batch cap v = none)
    (colored : freezeRun G label seed c (before ++ after) critical batch cap v = some a) :
    (saturatedNeighbors G label seed (freezeRun G label seed c before critical batch cap) critical v).card ≤ cap := by
  apply le_of_not_gt
  intro frozen
  rw [freezeRun_append, freezeRun_none_of_frozen G label _ _ _ _ _ _ _ uncolored frozen] at colored
  cases colored

/-- Every new color has a witness at the round in which it was retained. -/
theorem exists_round_of_new_color (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap : ℕ) (v : V) (a : P) (initial : c v = none)
    (final : freezeRun G label seed c trials critical batch cap v = some a) :
    ∃ (before : List (V → P)) (trial : V → P) (after : List (V → P)),
      trials = before ++ trial :: after ∧
      Retains G label seed (freezeRun G label seed c before critical batch cap) trial critical batch v ∧
      trial v = a ∧
      (saturatedNeighbors G label seed (freezeRun G label seed c before critical batch cap) critical v).card ≤ cap := by
  classical
  induction trials generalizing c with
  | nil =>
    change c v = some a at final
    simp [initial] at final
  | cons trial after ih =>
    let next := freezeRound G label seed c trial critical batch cap
    change freezeRun G label seed next after critical batch cap v = some a at final
    cases hNext : next v with
    | none =>
      obtain ⟨before, used, later, hList, hRetained, hColor, hSafe⟩ := ih next hNext final
      exact ⟨trial :: before, used, later, congrArg (List.cons trial) hList, hRetained, hColor, hSafe⟩
    | some b =>
      have hEq : b = a := Option.some.inj
        ((freezeRun_extends G label seed next after critical batch cap v b hNext).symm.trans final)
      have hSafe : (saturatedNeighbors G label seed c critical v).card ≤ cap := by
        apply le_of_not_gt
        intro hFrozen
        simp [next, freezeRound, hFrozen, initial] at hNext
      have hRound : round G label seed c trial critical batch v = some b :=
        (freezeRound_eq_round G label seed c trial critical batch cap v hSafe).symm.trans hNext
      have hKeep : Retains G label seed c trial critical batch v := by
        by_contra h
        simp [round, h, initial] at hRound
      have hColor : trial v = b := by simpa [round, hKeep] using hRound
      exact ⟨[], trial, after, rfl, hKeep, hColor.trans hEq, hSafe⟩

private theorem saturatedNeighbors_local (seed c₁ c₂ : V → Option P) (critical : ℕ) (v : V)
    (agree : ∀ w, G.edist v w ≤ 2 → c₁ w = c₂ w) :
    saturatedNeighbors G label seed c₁ critical v = saturatedNeighbors G label seed c₂ critical v := by
  ext u
  by_cases hu : G.Adj v u
  · have hCount : newRejects G label seed c₁ u = newRejects G label seed c₂ u := by
      ext w
      by_cases hw : G.Adj u w
      · have near : G.edist v w ≤ 2 := by
          simpa [G.edist_eq_one_iff_adj.mpr hu, G.edist_eq_one_iff_adj.mpr hw, one_add_one_eq_two] using
            (G.edist_triangle (u := v) (v := u) (w := w))
        simp [newRejects, incomingRejects, hw, agree w near]
      · simp [newRejects, incomingRejects, hw]
    simp [saturatedNeighbors, hu, hCount]
  · simp [saturatedNeighbors, hu]

/-- A freeze round still has locality radius two. -/
theorem freezeRound_local (seed c₁ c₂ : V → Option P) (trial₁ trial₂ : V → P)
    (critical batch cap : ℕ) (v : V)
    (agree : ∀ w, G.edist v w ≤ 2 → c₁ w = c₂ w)
    (trials : ∀ w, G.edist v w ≤ 2 → trial₁ w = trial₂ w) :
    freezeRound G label seed c₁ trial₁ critical batch cap v =
      freezeRound G label seed c₂ trial₂ critical batch cap v := by
  unfold freezeRound
  rw [saturatedNeighbors_local G label seed c₁ c₂ critical v agree, agree v (by simp),
    round_local G label seed seed c₁ c₂ trial₁ trial₂ critical batch v (fun _ _ => rfl) agree trials]

/-- After `t` freeze rounds, the final color is determined by trials
within distance `2t`. -/
theorem freezeRun_local (seed c₁ c₂ : V → Option P) (trials₁ trials₂ : List (V → P))
    (critical batch cap : ℕ) (v : V)
    (hColor : ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → c₁ w = c₂ w)
    (hTrials : List.Forall₂
      (fun f g => ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) → f w = g w) trials₁ trials₂) :
    freezeRun G label seed c₁ trials₁ critical batch cap v =
      freezeRun G label seed c₂ trials₂ critical batch cap v := by
  induction trials₁ generalizing trials₂ c₁ c₂ with
  | nil =>
    cases hTrials
    exact hColor v (by simp)
  | cons f fs ih =>
    cases hTrials with
    | @cons _ g _ gs hfg hRest =>
      have narrow (w : V) (hw : G.edist v w ≤ (↑(2 * fs.length) : ℕ∞)) :
          G.edist v w ≤ (↑(2 * (f :: fs).length) : ℕ∞) :=
        hw.trans (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_succ fs.length))
      change freezeRun G label seed (freezeRound G label seed c₁ f critical batch cap)
        fs critical batch cap v =
        freezeRun G label seed (freezeRound G label seed c₂ g critical batch cap)
          gs critical batch cap v
      apply ih
      · intro w hw
        have around (x : V) (hx : G.edist w x ≤ 2) :
            G.edist v x ≤ (↑(2 * (f :: fs).length) : ℕ∞) := by
          have hDist := (G.edist_triangle (u := v) (v := w) (w := x)).trans (add_le_add hw hx)
          simpa [List.length_cons, Nat.mul_succ, Nat.cast_add] using hDist
        exact freezeRound_local G label seed c₁ c₂ f g critical batch cap w
          (fun x hx => hColor x (around x hx)) (fun x hx => hfg x (around x hx))
      · exact hRest.imp (fun _ _ h w hw => h w (narrow w hw))

/-- The two final events used in the local lemma both read only trials
within distance `2t + 2` of the center. -/
theorem freezeRun_neighborhood_local (seed : V → Option P)
    (trials₁ trials₂ : List (V → P)) (critical batch cap : ℕ) (v : V)
    (hTrials : List.Forall₂
      (fun f g => ∀ w, G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) + 2 → f w = g w)
      trials₁ trials₂) :
    uncoloredNear G (freezeRun G label seed seed trials₁ critical batch cap) v =
      uncoloredNear G (freezeRun G label seed seed trials₂ critical batch cap) v ∧
    saturatedNeighbors G label seed (freezeRun G label seed seed trials₁ critical batch cap) critical v =
      saturatedNeighbors G label seed (freezeRun G label seed seed trials₂ critical batch cap) critical v := by
  have hAgree (w : V) (hw : G.edist v w ≤ 2) :
      freezeRun G label seed seed trials₁ critical batch cap w =
        freezeRun G label seed seed trials₂ critical batch cap w := by
    apply freezeRun_local G label seed seed seed trials₁ trials₂ critical batch cap w
      (fun _ _ => rfl)
    refine hTrials.imp (fun _ _ h x hx => h x ?_)
    exact (G.edist_triangle (u := v) (v := w) (w := x)).trans
      ((add_le_add hw hx).trans_eq (add_comm _ _))
  refine ⟨?_, saturatedNeighbors_local G label seed _ _ critical v hAgree⟩
  ext w
  by_cases hw : G.edist v w ≤ 2
  · simp [uncoloredNear, hw, hAgree w hw]
  · simp [uncoloredNear, hw]

end MolloyReed.Sparsification

/- The product law by rounds and the one-round estimate for the freezing
process. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph

/-- The joint trial law can be read in round order. -/
theorem map_uniformTrials_transpose {V P : Type*} [Fintype V] [Fintype P] [Nonempty P]
    [MeasurableSpace P] [MeasurableSingletonClass P] (t : ℕ) :
    (uniformTrials V P t).map (fun x (i : Fin t) v => x v i) =
      Measure.pi (fun _ : Fin t => Occupancy.uniformRows V P) := by
  apply Measure.ext_of_singleton
  intro y
  have hMeas : Measurable (fun (x : V → Fin t → P) (i : Fin t) (v : V) => x v i) :=
    measurable_pi_lambda _ fun i =>
      measurable_pi_lambda _ fun v => (measurable_pi_apply i).comp (measurable_pi_apply v)
  have hPre : (fun (x : V → Fin t → P) (i : Fin t) (v : V) => x v i) ⁻¹' {y} =
      {fun v i => y i v} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact funext fun v => funext fun i => congrFun (congrFun h i) v
    · intro h
      exact funext fun i => funext fun v => congrFun (congrFun h v) i
  rw [Measure.map_apply hMeas (measurableSet_singleton _), hPre]
  unfold uniformTrials Occupancy.uniformRows
  simp_rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, ← pow_mul]
  rw [Nat.mul_comm]

/-- The ordinary one-round estimate also applies to the waiting group in
the freezing process whenever its vertices are below the threshold. -/
theorem measureReal_freeze_waiting_group_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (label : V → V → Fin (d + 1))
    (seed c : V → Option (Fin (d + 1))) (fixed group : Finset V) (known : V → Fin (d + 1))
    (critical batch cap : ℕ) (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch)
    (apart : Disjoint fixed group) (fewFixed : fixed.card ≤ d / 1073741824)
    (smallGroup : group.card ≤ d / 1073741824) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (uncolored : ∀ v ∈ group, c v = none)
    (available : ∀ v ∈ group, d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (smallCap : cap ≤ d / 1073741824)
    (safe : ∀ v ∈ group, (saturatedNeighbors G label seed c critical v).card ≤ cap) :
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known ∩
      {x | ∀ v ∈ group, freezeRound G label seed c x critical batch cap v = none}) ≤
    (Occupancy.uniformRows V (Fin (d + 1))).real (exposedColors fixed known) *
      (6 * waitingDecay ^ group.card) := by
  have hEvent : {x | ∀ v ∈ group, freezeRound G label seed c x critical batch cap v = none} =
      {x | ∀ v ∈ group, round G label seed c x critical batch v = none} := by
    ext x
    constructor <;> intro h v hv
    · exact (freezeRound_eq_round G label seed c x critical batch cap v (safe v hv)).symm.trans (h v hv)
    · exact (freezeRound_eq_round G label seed c x critical batch cap v (safe v hv)).trans (h v hv)
  rw [hEvent]
  exact measureReal_waiting_group_uncolored_le_geometric G d label seed c fixed group known
    critical batch large enoughBatch apart fewFixed smallGroup maxDegree uniqueLabel uncolored
    available (fun v hv => (safe v hv).trans smallCap)

end MolloyReed.Sparsification

/- Multiplying conditional bounds along a sequence of independent rounds. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators

private theorem measureReal_prod_le_of_sections {A B : Type*} [Fintype A] [Finite B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (allowed : Set A) (E : Set (A × B)) (q : ℝ)
    (first : ∀ z ∈ E, z.1 ∈ allowed)
    (sectionBound : ∀ a ∈ allowed, ν.real {b | (a, b) ∈ E} ≤ q) :
    (μ.prod ν).real E ≤ μ.real allowed * q := by
  classical
  let supported : Finset A := Finset.univ.filter fun a => a ∈ allowed
  let slice (a : A) : Set (A × B) := {a} ×ˢ {b | (a, b) ∈ E}
  have hE : E = ⋃ a ∈ supported, slice a := by
    ext ⟨a, b⟩
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, first _ hz⟩, by simp [slice, hz]⟩⟩
    · intro hz
      obtain ⟨a', hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨_, hz⟩ := Set.mem_iUnion.mp hz
      have ha : a = a' := Set.mem_singleton_iff.mp hz.1
      exact ha ▸ hz.2
  have hAllowed : allowed = ⋃ a ∈ supported, ({a} : Set A) := by
    ext a
    simp [supported]
  have hDisjoint : (supported : Set A).PairwiseDisjoint fun a => ({a} : Set A) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  have hSlices : (supported : Set A).PairwiseDisjoint slice := by
    intro a _ a' _ h
    refine Set.disjoint_left.mpr fun ⟨b, c⟩ h₁ h₂ => h ?_
    have ha : b = a := Set.mem_singleton_iff.mp h₁.1
    have ha' : b = a' := Set.mem_singleton_iff.mp h₂.1
    exact ha.symm.trans ha'
  rw [hE, hAllowed,
    measureReal_biUnion_finset hSlices (fun _ _ => (Set.to_countable _).measurableSet),
    measureReal_biUnion_finset hDisjoint (fun _ _ => measurableSet_singleton _), Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  change (μ.prod ν).real ({a} ×ˢ {b | (a, b) ∈ E}) ≤ μ.real {a} * q
  rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (sectionBound a (Finset.mem_filter.mp ha).2) measureReal_nonneg

/-- Execute the checks against the state built from the preceding draws. -/
def checkedTrace {S Ω : Type*} (step : S → Ω → S) :
    (t : ℕ) → (Fin t → S → Ω → Prop) → S → (Fin t → Ω) → Prop
  | 0, _, _, _ => True
  | t + 1, check, state, x =>
    check 0 state (x 0) ∧
      checkedTrace step t (fun i => check i.succ) (step state (x 0)) (fun i => x i.succ)

theorem checkedTrace_iff {S Ω : Type*} (step : S → Ω → S)
    (t : ℕ) (check : Fin t → S → Ω → Prop) (state : S) (x : Fin t → Ω) :
    checkedTrace step t check state x ↔
      ∀ i : Fin t, check i (((List.ofFn x).take i.val).foldl step state) (x i) := by
  induction t generalizing state with
  | zero => simp [checkedTrace]
  | succ t ih =>
    rw [checkedTrace, ih, List.ofFn_succ]
    constructor
    · rintro ⟨head, tail⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact head
      · exact tail j
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

/-- Bounds that hold for the next draw from every state multiply along a
sequence of independent draws. -/
theorem measureReal_checkedTrace_le {S Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (law : Measure Ω) [IsProbabilityMeasure law]
    (step : S → Ω → S) (t : ℕ) (check : Fin t → S → Ω → Prop) (bound : Fin t → ℝ) (state : S)
    (hStep : ∀ i s, law.real {x | check i s x} ≤ bound i) :
    (Measure.pi (fun _ : Fin t => law)).real {x | checkedTrace step t check state x} ≤
      ∏ i, bound i := by
  induction t generalizing state with
  | zero => simp [checkedTrace]
  | succ t ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => Ω) 0
    let tailLaw := Measure.pi (fun _ : Fin t => law)
    let H : Set (Ω × (Fin t → Ω)) := {z | check 0 state z.1 ∧
      checkedTrace step t (fun i => check i.succ) (step state z.1) z.2}
    have hLaw : (Measure.pi (fun _ : Fin (t + 1) => law)).map e = law.prod tailLaw :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => law) 0).map_eq
    have hEvent : {x | checkedTrace step (t + 1) check state x} = e ⁻¹' H := rfl
    rw [hEvent, Measure.real, ← Measure.map_apply e.measurable (Set.to_countable H).measurableSet,
      hLaw, Fin.prod_univ_succ]
    change (law.prod tailLaw).real H ≤ bound 0 * ∏ i : Fin t, bound i.succ
    have hTailNonneg : 0 ≤ ∏ i : Fin t, bound i.succ :=
      Finset.prod_nonneg fun i _ => measureReal_nonneg.trans (hStep i.succ state)
    have hFiber (a : Ω) (ha : check 0 state a) :
        tailLaw.real {b | (a, b) ∈ H} ≤ ∏ i : Fin t, bound i.succ := by
      have hEq : {b | (a, b) ∈ H} =
          {b | checkedTrace step t (fun i => check i.succ) (step state a) b} := by
        ext b
        simp [H, ha]
      rw [hEq]
      exact ih _ _ _ (fun i s => hStep i.succ s)
    exact (measureReal_prod_le_of_sections law tailLaw {a | check 0 state a} H _
      (fun _ hz => hz.1) hFiber).trans (mul_le_mul_of_nonneg_right (hStep 0 state) hTailNonneg)

section Freeze

variable {V P : Type*} [Fintype V] [LinearOrder V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- Trials prescribed at this step and vertices required to keep waiting. -/
structure WaitingRound (V P : Type*) where
  prescribed : Finset V
  colors : V → P
  waiting : Finset V

def waitingCheck (seed : V → Option P) (critical batch cap : ℕ)
    (r : WaitingRound V P) (c : V → Option P) (trial : V → P) : Prop :=
  Extends seed c ∧
    (∀ v ∈ r.waiting, c v = none ∧ (saturatedNeighbors G label seed c critical v).card ≤ cap) ∧
    trial ∈ exposedColors r.prescribed r.colors ∧
    ∀ v ∈ r.waiting, freezeRound G label seed c trial critical batch cap v = none

omit [LinearOrder V] in
theorem freezeRun_take_extends (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap n : ℕ) :
    Extends (freezeRun G label seed c (trials.take n) critical batch cap)
      (freezeRun G label seed c trials critical batch cap) := by
  have hFull : freezeRun G label seed c trials critical batch cap =
      freezeRun G label seed (freezeRun G label seed c (trials.take n) critical batch cap)
        (trials.drop n) critical batch cap := by
    rw [← freezeRun_append, List.take_append_drop]
  rw [hFull]
  exact freezeRun_extends G label seed _ _ critical batch cap

omit [LinearOrder V] in
theorem freezeRun_take_succ (seed c : V → Option P) {t : ℕ} (x : Fin t → V → P) (i : Fin t)
    (critical batch cap : ℕ) :
    freezeRun G label seed c ((List.ofFn x).take (i.val + 1)) critical batch cap =
      freezeRound G label seed (freezeRun G label seed c ((List.ofFn x).take i.val) critical batch cap)
        (x i) critical batch cap := by
  have hi : i.val < (List.ofFn x).length := by simp
  rw [List.take_succ_eq_append_getElem hi, List.getElem_ofFn, freezeRun_append]
  rfl

omit [Fintype V] [LinearOrder V] [DecidableEq P] in
theorem uncolored_of_extends {c p : V → Option P} (hExt : Extends c p) (v : V)
    (hNone : p v = none) : c v = none := by
  cases h : c v with
  | none => rfl
  | some a =>
    have hSome := hExt v a h
    rw [hNone] at hSome
    cases hSome

omit [LinearOrder V] [DecidableEq P] in
theorem measureReal_exposedColors {P : Type*} [Fintype P] [Nonempty P] [MeasurableSpace P]
    [MeasurableSingletonClass P] (fixed : Finset V) (known : V → P) :
    (Occupancy.uniformRows V P).real (exposedColors fixed known) =
      (1 / (Fintype.card P : ℝ)) ^ fixed.card := by
  have hSet : exposedColors fixed known = (fixed : Set V).pi (fun v => ({known v} : Set P)) := by
    ext x
    simp [exposedColors, Set.mem_pi]
  rw [hSet, Measure.real, Occupancy.uniformRows, Measure.pi_pi_finset]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
    Finset.prod_const, ENNReal.toReal_pow]
  simp [one_div]

end Freeze

section Coloring

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A sequence of prescribed trials and waiting conditions costs the
product of their one-round probability bounds. -/
theorem measureReal_freezeTrace_le (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ)
    (requirements : Fin t → WaitingRound V (Fin (d + 1)))
    (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / 1073741824)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (apart : ∀ i, Disjoint (requirements i).prescribed (requirements i).waiting)
    (fewFixed : ∀ i, (requirements i).prescribed.card ≤ d / 1073741824)
    (smallGroup : ∀ i, (requirements i).waiting.card ≤ d / 1073741824) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      checkedTrace (fun c trial => freezeRound G label seed c trial critical batch cap) t
        (fun i => waitingCheck G label seed critical batch cap (requirements i)) seed
        (fun i v => x v i)} ≤
    ∏ i, (1 / (d + 1 : ℝ)) ^ (requirements i).prescribed.card *
      (6 * waitingDecay ^ (requirements i).waiting.card) := by
  let law := Occupancy.uniformRows V (Fin (d + 1))
  let step (c : V → Option (Fin (d + 1))) (trial : V → Fin (d + 1)) :=
    freezeRound G label seed c trial critical batch cap
  let check (i : Fin t) := waitingCheck G label seed critical batch cap (requirements i)
  let bound (i : Fin t) : ℝ := (1 / (d + 1 : ℝ)) ^ (requirements i).prescribed.card *
    (6 * waitingDecay ^ (requirements i).waiting.card)
  have hStep (i : Fin t) (c : V → Option (Fin (d + 1))) :
      law.real {x | check i c x} ≤ bound i := by
    classical
    let r := requirements i
    by_cases h : Extends seed c ∧
        ∀ v ∈ r.waiting, c v = none ∧ (saturatedNeighbors G label seed c critical v).card ≤ cap
    · have hSub : {x | check i c x} ⊆ exposedColors r.prescribed r.colors ∩
          {x | ∀ v ∈ r.waiting, freezeRound G label seed c x critical batch cap v = none} :=
        fun _ hx => ⟨hx.2.2.1, hx.2.2.2⟩
      have hBound := measureReal_freeze_waiting_group_le G d label seed c r.prescribed r.waiting
        r.colors critical batch cap large enoughBatch (apart i) (fewFixed i) (smallGroup i) maxDegree
        uniqueLabel (fun v hv => (h.2 v hv).1)
        (fun v hv => reserve c h.1 v (h.2 v hv).1) smallCap (fun v hv => (h.2 v hv).2)
      rw [measureReal_exposedColors, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hBound
      exact (measureReal_mono hSub (measure_ne_top _ _)).trans hBound
    · have hEmpty : {x | check i c x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hx => h ⟨hx.1, hx.2.1⟩
      rw [hEmpty, measureReal_empty]
      dsimp [bound]
      exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (pow_nonneg waitingDecay_pos.le _))
  let E : Set (Fin t → V → Fin (d + 1)) := {x | checkedTrace step t check seed x}
  have hMeas : Measurable (fun (x : V → Fin t → Fin (d + 1)) (i : Fin t) (v : V) => x v i) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun v =>
      (measurable_pi_apply i).comp (measurable_pi_apply v)
  change (uniformTrials V (Fin (d + 1)) t).real ((fun x i v => x v i) ⁻¹' E) ≤ ∏ i, bound i
  rw [Measure.real, ← Measure.map_apply hMeas (Set.to_countable E).measurableSet,
    map_uniformTrials_transpose]
  exact measureReal_checkedTrace_le law step t check bound seed hStep

/-- A fixed group that remains uncolored and unfrozen has met the waiting
condition during every round. -/
theorem measureReal_fixed_group_survives_unfrozen_le (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ) (group : Finset V)
    (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / 1073741824)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (smallGroup : group.card ≤ d / 1073741824) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G label seed seed (List.ofFn fun i v => x v i) critical batch cap
      ∀ v ∈ group, final v = none ∧ (saturatedNeighbors G label seed final critical v).card ≤ cap} ≤
      (6 * waitingDecay ^ group.card) ^ t := by
  let r : WaitingRound V (Fin (d + 1)) := ⟨∅, fun _ => 0, group⟩
  let step (c : V → Option (Fin (d + 1))) (trial : V → Fin (d + 1)) :=
    freezeRound G label seed c trial critical batch cap
  let check (_ : Fin t) := waitingCheck G label seed critical batch cap r
  have hTrace := measureReal_freezeTrace_le G d label seed critical batch cap t (fun _ => r)
    large enoughBatch smallCap maxDegree uniqueLabel reserve (fun _ => by simp [r])
    (fun _ => by simp [r]) (fun _ => smallGroup)
  have hSub : {x : V → Fin t → Fin (d + 1) |
        let final := freezeRun G label seed seed (List.ofFn fun i v => x v i) critical batch cap
        ∀ v ∈ group, final v = none ∧ (saturatedNeighbors G label seed final critical v).card ≤ cap} ⊆
      {x | checkedTrace step t check seed (fun i v => x v i)} := by
    intro x hx
    let seq (i : Fin t) (v : V) := x v i
    let trials := List.ofFn seq
    let final := freezeRun G label seed seed trials critical batch cap
    change ∀ v ∈ group, final v = none ∧ _ at hx
    change checkedTrace step t check seed seq
    rw [checkedTrace_iff]
    intro i
    let before := freezeRun G label seed seed (trials.take i.val) critical batch cap
    change waitingCheck G label seed critical batch cap r before (seq i)
    have hBefore : Extends before final :=
      freezeRun_take_extends G label seed seed trials critical batch cap i.val
    have hNext : Extends (step before (seq i)) final := by
      change Extends (freezeRound G label seed
        (freezeRun G label seed seed ((List.ofFn seq).take i.val) critical batch cap)
        (seq i) critical batch cap) final
      rw [← freezeRun_take_succ G label seed seed seq i critical batch cap]
      exact freezeRun_take_extends G label seed seed trials critical batch cap (i.val + 1)
    refine ⟨freezeRun_extends G label seed seed _ critical batch cap, ?_, by simp [r, exposedColors], ?_⟩
    · intro v hv
      exact ⟨uncolored_of_extends hBefore v (hx v hv).1,
        (Finset.card_le_card (saturatedNeighbors_mono G label seed before final hBefore critical v)).trans
          (hx v hv).2⟩
    · exact fun v hv => uncolored_of_extends hNext v (hx v hv).1
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  simpa [r, check, step] using hTrace

/-- Count uncolored vertices that have not frozen in a distance-two
neighborhood. -/
noncomputable def uncoloredUnfrozenNear (d : ℕ) (label : V → V → Fin (d + 1))
    (seed final : V → Option (Fin (d + 1))) (critical cap : ℕ) (v : V) : Finset V :=
  (uncoloredNear G final v).filter fun w =>
    (saturatedNeighbors G label seed final critical w).card ≤ cap

/-- Checking whether the nearby uncolored vertices are unfrozen takes
two more steps of locality than counting the uncolored vertices alone. -/
theorem uncoloredUnfrozenNear_local (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap : ℕ) (v : V)
    (trials₁ trials₂ : List (V → Fin (d + 1)))
    (agree : List.Forall₂ (fun f g => ∀ w,
      G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) + 4 → f w = g w) trials₁ trials₂) :
    uncoloredUnfrozenNear G d label seed
        (freezeRun G label seed seed trials₁ critical batch cap) critical cap v =
      uncoloredUnfrozenNear G d label seed
        (freezeRun G label seed seed trials₂ critical batch cap) critical cap v := by
  let r : ℕ∞ := ↑(2 * trials₁.length)
  let final₁ := freezeRun G label seed seed trials₁ critical batch cap
  let final₂ := freezeRun G label seed seed trials₂ critical batch cap
  have hNear : uncoloredNear G final₁ v = uncoloredNear G final₂ v :=
    (freezeRun_neighborhood_local G label seed trials₁ trials₂ critical batch cap v
      (agree.imp fun _ _ h w hw =>
        h w (hw.trans (add_le_add_right (show (2 : ℕ∞) ≤ 4 by decide) r)))).1
  have hSat (w : V) (hw : G.edist v w ≤ 2) :
      saturatedNeighbors G label seed final₁ critical w = saturatedNeighbors G label seed final₂ critical w := by
    apply (freezeRun_neighborhood_local G label seed trials₁ trials₂ critical batch cap w ?_).2
    refine agree.imp fun _ _ h z hz => h z ?_
    have hDist := (G.edist_triangle (u := v) (v := w) (w := z)).trans (add_le_add hw hz)
    have hSum : (2 : ℕ∞) + (r + 2) = r + 4 := by
      rw [add_left_comm]
      rfl
    exact hDist.trans_eq hSum
  ext w
  change w ∈ uncoloredUnfrozenNear G d label seed final₁ critical cap v ↔
    w ∈ uncoloredUnfrozenNear G d label seed final₂ critical cap v
  simp only [uncoloredUnfrozenNear, Finset.mem_filter, hNear]
  by_cases hw : G.edist v w ≤ 2
  · rw [hSat w hw]
  · have hNot : w ∉ uncoloredNear G final₂ v := by simp [uncoloredNear, hw]
    simp [hNot]

/-- Union over the possible waiting groups inside one neighborhood. -/
theorem measureReal_many_uncoloredUnfrozenNear_le (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t k : ℕ) (v : V)
    (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / 1073741824)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (smallGroup : k ≤ d / 1073741824) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
      k ≤ (uncoloredUnfrozenNear G d label seed final critical cap v).card} ≤
      (((d + 1) ^ 2).choose k : ℝ) * (6 * waitingDecay ^ k) ^ t := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let final (x : V → Fin t → Fin (d + 1)) :=
    freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
  let witnesses := (closedBall G 2 v).powersetCard k
  let E (s : Finset V) : Set (V → Fin t → Fin (d + 1)) :=
    {x | ∀ w ∈ s, final x w = none ∧ (saturatedNeighbors G label seed (final x) critical w).card ≤ cap}
  have hSub : {x | k ≤ (uncoloredUnfrozenNear G d label seed (final x) critical cap v).card} ⊆
      ⋃ s ∈ witnesses, E s := by
    intro x hx
    obtain ⟨s, hSub, hCard⟩ := Finset.exists_subset_card_eq hx
    have hBall w (hw : w ∈ s) : w ∈ closedBall G 2 v := by
      have h := (Finset.mem_filter.mp (hSub hw)).1
      have hNear : final x w = none ∧ w ≠ v ∧ G.edist v w ≤ 2 := by simpa [uncoloredNear] using h
      exact (mem_closedBall G).mpr hNear.2.2
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨hBall, hCard⟩, ?_⟩⟩
    intro w hw
    obtain ⟨hNear, hSafe⟩ := Finset.mem_filter.mp (hSub hw)
    have hState : final x w = none ∧ w ≠ v ∧ G.edist v w ≤ 2 := by simpa [uncoloredNear] using hNear
    exact ⟨hState.1, hSafe⟩
  have hCount : (witnesses.card : ℝ) ≤ (((d + 1) ^ 2).choose k : ℝ) := by
    dsimp only [witnesses]
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_choose k (closedBall_card_le G d maxDegree 2 v)
  refine (measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le witnesses E).trans ?_)
  calc
    ∑ s ∈ witnesses, μ.real (E s) ≤ ∑ _ ∈ witnesses, (6 * waitingDecay ^ k) ^ t := by
      apply Finset.sum_le_sum
      intro s hs
      have hSize := (Finset.mem_powersetCard.mp hs).2
      rw [← hSize]
      exact measureReal_fixed_group_survives_unfrozen_le G d label seed critical batch cap t s
        large enoughBatch smallCap maxDegree uniqueLabel reserve (hSize ▸ smallGroup)
    _ = (witnesses.card : ℝ) * (6 * waitingDecay ^ k) ^ t := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount
      (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg waitingDecay_pos.le _)) _)

end Coloring

end MolloyReed.Sparsification

/- Bounds for the histories of vertices witnessing cumulative rejects. -/

namespace MolloyReed.Sparsification

open MeasureTheory SimpleGraph
open scoped BigOperators

variable {V P : Type*} [Fintype V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

private theorem freezeRun_prefix_extends (seed : V → Option P) (trials : List (V → P))
    (critical batch cap i j : ℕ) (h : i ≤ j) :
    Extends (freezeRun G label seed seed (trials.take i) critical batch cap)
      (freezeRun G label seed seed (trials.take j) critical batch cap) := by
  have hExt := freezeRun_take_extends G label seed seed (trials.take j) critical batch cap i
  rwa [List.take_take, min_eq_left h] at hExt

/-- At its designated step a witness is available to receive the trial. -/
def scheduledTrial (seed : V → Option P) (critical batch cap : ℕ) {t : ℕ} (x : Fin t → V → P)
    (v : V) (i : Fin t) (a : P) : Prop :=
  let before := freezeRun G label seed seed ((List.ofFn x).take i.val) critical batch cap
  before v = none ∧ (saturatedNeighbors G label seed before critical v).card ≤ cap ∧ x i v = a

/-- Any new color in the final state has a scheduled trial witness. -/
theorem exists_scheduledTrial_of_new_color (seed : V → Option P) (critical batch cap : ℕ) {t : ℕ}
    (x : Fin t → V → P) (v : V) (a : P) (initial : seed v = none)
    (final : freezeRun G label seed seed (List.ofFn x) critical batch cap v = some a) :
    ∃ i : Fin t, scheduledTrial G label seed critical batch cap x v i a := by
  obtain ⟨before, trial, after, hList, hRetained, hColor, hSafe⟩ :=
    exists_round_of_new_color G label seed seed (List.ofFn x) critical batch cap v a initial final
  have hLength := congrArg List.length hList
  simp only [List.length_ofFn, List.length_append, List.length_cons] at hLength
  have hIndex : before.length < t := by omega
  let i : Fin t := ⟨before.length, hIndex⟩
  have hBefore : (List.ofFn x).take i.val = before := by
    change (List.ofFn x).take before.length = before
    rw [hList, List.take_left]
  have hAt := congrArg (fun l : List (V → P) => l[before.length]?) hList
  change (List.ofFn x)[before.length]? = (before ++ trial :: after)[before.length]? at hAt
  rw [List.getElem?_ofFn, dif_pos hIndex, List.getElem?_append_right le_rfl, Nat.sub_self] at hAt
  have hTrial : x i = trial := Option.some.inj hAt
  refine ⟨i, ?_⟩
  unfold scheduledTrial
  rw [hBefore, hTrial]
  exact ⟨hRetained.1, hSafe, hColor⟩

section Probability

variable [LinearOrder V]

/-- A fixed schedule for the trial witnesses gives a product bound with
one factor for each round that a witness was still waiting. -/
theorem measureReal_scheduledTrials_le (d : ℕ) (edgeColor : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ)
    (witnesses : Finset V) (schedule : V → Fin t) (known : V → Fin (d + 1))
    (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / 1073741824)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → edgeColor u v ≠ edgeColor w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (small : witnesses.card ≤ d / 1073741824) :
    (uniformTrials V (Fin (d + 1)) t).real {x | ∀ v ∈ witnesses,
      scheduledTrial G edgeColor seed critical batch cap (fun i w => x w i) v (schedule v) (known v)} ≤
      6 ^ t * (1 / (d + 1 : ℝ)) ^ witnesses.card *
        waitingDecay ^ (∑ v ∈ witnesses, (schedule v).val) := by
  let hit (i : Fin t) := witnesses.filter fun v => schedule v = i
  let wait (i : Fin t) := witnesses.filter fun v => i < schedule v
  let requirements (i : Fin t) : WaitingRound V (Fin (d + 1)) := ⟨hit i, known, wait i⟩
  let step (c : V → Option (Fin (d + 1))) (trial : V → Fin (d + 1)) :=
    freezeRound G edgeColor seed c trial critical batch cap
  let check (i : Fin t) := waitingCheck G edgeColor seed critical batch cap (requirements i)
  let μ := uniformTrials V (Fin (d + 1)) t
  have hApart (i : Fin t) : Disjoint (hit i) (wait i) := by
    refine Finset.disjoint_left.mpr fun v hh hw => ?_
    have hEq := (Finset.mem_filter.mp hh).2
    exact (lt_irrefl i) (hEq ▸ (Finset.mem_filter.mp hw).2)
  have hHit (i : Fin t) : (hit i).card ≤ d / 1073741824 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans small
  have hWait (i : Fin t) : (wait i).card ≤ d / 1073741824 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans small
  have hBound := measureReal_freezeTrace_le G d edgeColor seed critical batch cap t requirements
    large enoughBatch smallCap maxDegree uniqueLabel reserve hApart hHit hWait
  have hSub : {x : V → Fin t → Fin (d + 1) | ∀ v ∈ witnesses,
      scheduledTrial G edgeColor seed critical batch cap (fun i w => x w i) v (schedule v) (known v)} ⊆
    {x | checkedTrace step t check seed (fun i v => x v i)} := by
    intro x hx
    let seq (i : Fin t) (v : V) := x v i
    let trials := List.ofFn seq
    let before (i : Fin t) := freezeRun G edgeColor seed seed (trials.take i.val) critical batch cap
    change checkedTrace step t check seed seq
    rw [checkedTrace_iff]
    intro i
    change waitingCheck G edgeColor seed critical batch cap (requirements i) (before i) (seq i)
    refine ⟨freezeRun_extends G edgeColor seed seed _ critical batch cap, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨hw, hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨hNone, hSafe, _⟩ := hx v hw
      have hExt : Extends (before i) (before (schedule v)) :=
        freezeRun_prefix_extends G edgeColor seed trials critical batch cap _ _ hlt.le
      exact ⟨uncolored_of_extends hExt v hNone,
        (Finset.card_le_card (saturatedNeighbors_mono G edgeColor seed _ _ hExt critical v)).trans hSafe⟩
    · intro v hv
      obtain ⟨hw, heq⟩ := Finset.mem_filter.mp hv
      have hColor := (hx v hw).2.2
      change x v i = known v
      rwa [heq] at hColor
    · intro v hv
      obtain ⟨hw, hlt⟩ := Finset.mem_filter.mp hv
      have hNone := (hx v hw).1
      have hExt := freezeRun_prefix_extends G edgeColor seed trials critical batch cap
        (i.val + 1) (schedule v).val hlt
      rw [freezeRun_take_succ G edgeColor seed seed seq i critical batch cap] at hExt
      exact uncolored_of_extends hExt v hNone
  have hHits : ∑ i : Fin t, (hit i).card = witnesses.card := by
    exact (Finset.card_eq_sum_card_fiberwise (s := witnesses) (t := Finset.univ) (f := schedule)
      (fun _ _ => Finset.mem_univ _)).symm
  have hWaits : ∑ i : Fin t, (wait i).card = ∑ v ∈ witnesses, (schedule v).val := by
    have hCount (i : Fin t) : (wait i).card = ∑ v ∈ witnesses, if i < schedule v then 1 else 0 :=
      (Finset.sum_boole (R := ℕ) (fun v => i < schedule v) witnesses).symm
    simp_rw [hCount]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_boole]
    have hSet : ((Finset.univ : Finset (Fin t)).filter fun i => i < schedule v) =
        Finset.Iio (schedule v) := by ext i; simp
    rw [hSet, Fin.card_Iio]
    norm_cast
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans hBound).trans_eq ?_
  change (∏ i : Fin t, (1 / (d + 1 : ℝ)) ^ (hit i).card * (6 * waitingDecay ^ (wait i).card)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hHits, hWaits]
  ring

/-- Sum the scheduled estimates over all possible retention times. The
cost per witness is bounded by the geometric series in its waiting time. -/
theorem measureReal_final_witnesses_colored_le (d : ℕ) (edgeColor : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ) (positiveTime : 0 < t)
    (witnesses : Finset V) (known : V → Fin (d + 1))
    (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / 1073741824)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → edgeColor u v ≠ edgeColor w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (small : witnesses.card ≤ d / 1073741824) (initial : ∀ v ∈ witnesses, seed v = none) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G edgeColor seed seed (List.ofFn fun i v => x v i) critical batch cap
      ∀ v ∈ witnesses, final v = some (known v)} ≤
      6 ^ t * (1 / (d + 1 : ℝ)) ^ witnesses.card * (1 / (1 - waitingDecay)) ^ witnesses.card := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let Timing := witnesses → Fin t
  let extend (s : Timing) (v : V) : Fin t := if h : v ∈ witnesses then s ⟨v, h⟩ else ⟨0, positiveTime⟩
  let E (s : Timing) : Set (V → Fin t → Fin (d + 1)) := {x | ∀ v ∈ witnesses,
    scheduledTrial G edgeColor seed critical batch cap (fun i w => x w i) v (extend s v) (known v)}
  have hSub : {x : V → Fin t → Fin (d + 1) |
      let final := freezeRun G edgeColor seed seed (List.ofFn fun i v => x v i) critical batch cap
      ∀ v ∈ witnesses, final v = some (known v)} ⊆ ⋃ s ∈ (Finset.univ : Finset Timing), E s := by
    intro x hx
    have hExists (v : witnesses) : ∃ i : Fin t,
        scheduledTrial G edgeColor seed critical batch cap (fun i w => x w i) v i (known v) :=
      exists_scheduledTrial_of_new_color G edgeColor seed critical batch cap _
        v (known v) (initial v v.property) (hx v v.property)
    choose s hs using hExists
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro v hv
    simpa only [extend, dif_pos hv] using hs ⟨v, hv⟩
  let base : ℝ := 6 ^ t * (1 / (d + 1 : ℝ)) ^ witnesses.card
  have hTerm (s : Timing) : μ.real (E s) ≤ base * waitingDecay ^ (∑ v : witnesses, (s v).val) := by
    have hTime : (∑ v ∈ witnesses, (extend s v).val) = ∑ v : witnesses, (s v).val := by
      calc
        (∑ v ∈ witnesses, (extend s v).val) =
            ∑ v ∈ witnesses.attach, (extend s v).val := (Finset.sum_attach _ _).symm
        _ = _ := by simp [extend]
    have h := measureReal_scheduledTrials_le G d edgeColor seed critical batch cap t
      witnesses (extend s) known large enoughBatch smallCap maxDegree uniqueLabel reserve small
    rw [hTime] at h
    exact h
  have hSeries : (∑ i : Fin t, waitingDecay ^ i.val) ≤ 1 / (1 - waitingDecay) := by
    rw [Fin.sum_univ_eq_sum_range]
    apply (le_div_iff₀ (sub_pos.mpr waitingDecay_lt_one)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg waitingDecay_pos.le _)
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ E)).trans ?_
  calc
    ∑ s : Timing, μ.real (E s) ≤ ∑ s : Timing, base * waitingDecay ^ (∑ v : witnesses, (s v).val) :=
      Finset.sum_le_sum fun s _ => hTerm s
    _ = base * (∑ i : Fin t, waitingDecay ^ i.val) ^ witnesses.card := by
      rw [← Finset.mul_sum]
      simp_rw [← Finset.prod_pow_eq_pow_sum]
      rw [← Fintype.prod_sum (fun (_ : witnesses) (i : Fin t) => waitingDecay ^ i.val),
        Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg waitingDecay_pos.le _) hSeries _)
      (by positivity)

end Probability

end MolloyReed.Sparsification

/- Count the witnesses for neighbors that have reached the cumulative
reject threshold. -/

namespace MolloyReed.Sparsification

open MeasureTheory SimpleGraph
open scoped BigOperators

/-- The probability factor per specified saturated center. -/
noncomputable def rejectWitnessCost (critical : ℕ) : ℝ :=
  (1 / (1 - waitingDecay)) ^ critical / (critical.factorial : ℝ)

theorem rejectWitnessCost_nonneg (critical : ℕ) : 0 ≤ rejectWitnessCost critical := by
  unfold rejectWitnessCost
  have := sub_pos.mpr waitingDecay_lt_one
  positivity

private theorem choose_mul_uniformPow_le (d k : ℕ) :
    (d.choose k : ℝ) * (1 / (d + 1 : ℝ)) ^ k ≤ 1 / (k.factorial : ℝ) := by
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  calc
    (d.choose k : ℝ) * (1 / (d + 1 : ℝ)) ^ k ≤
        (((d + 1 : ℝ) ^ k / (k.factorial : ℝ)) * (1 / (d + 1 : ℝ)) ^ k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (Nat.choose_le_pow_div k d).trans ?_
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _) (by positivity)
    _ = _ := by
      rw [one_div_pow]
      field_simp

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every specified saturated center needs its own set of reject
witnesses. The sets for different centers are disjoint. -/
theorem measureReal_all_centers_saturated_le (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ) (centers : Finset V)
    (positiveTime : 0 < t) (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch)
    (smallCap : cap ≤ d / 1073741824) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (small : centers.card * critical ≤ d / 1073741824) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G label seed seed (List.ofFn fun i v => x v i) critical batch cap
      ∀ u ∈ centers, critical ≤ (newRejects G label seed final u).card} ≤
      6 ^ t * rejectWitnessCost critical ^ centers.card := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let final (x : V → Fin t → Fin (d + 1)) :=
    freezeRun G label seed seed (List.ofFn fun i v => x v i) critical batch cap
  let choices (u : centers) := (G.neighborFinset u).powersetCard critical
  let Family := (u : centers) → ↥(choices u)
  let parts (f : Family) (u : centers) := (f u).val
  let support (f : Family) := Finset.univ.biUnion (parts f)
  let families : Finset Family := Finset.univ.filter fun f =>
    Pairwise (fun u v => Disjoint (parts f u) (parts f v)) ∧ ∀ v ∈ support f, seed v = none
  let color (f : Family) (v : V) : Fin (d + 1) :=
    if h : ∃ u, v ∈ parts f u then label ↑(Classical.choose h) v else 0
  let E (f : Family) : Set (V → Fin t → Fin (d + 1)) :=
    {x | ∀ v ∈ support f, final x v = some (color f v)}
  have hSupport (f : Family) (hf : f ∈ families) : (support f).card = centers.card * critical := by
    have hPair := (Finset.mem_filter.mp hf).2.1
    have hPart (u : centers) : (parts f u).card = critical :=
      (Finset.mem_powersetCard.mp (f u).property).2
    change (Finset.univ.biUnion (parts f)).card = _
    rw [Finset.card_biUnion (fun u _ v _ hne => hPair hne)]
    simp [hPart]
  have hCount : (families.card : ℝ) ≤ (d.choose critical : ℝ) ^ centers.card := by
    have hCard : Fintype.card Family = ∏ u : centers, (G.degree u).choose critical := by
      change Fintype.card ((u : centers) → ↥(choices u)) = _
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe, choices, Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    have hProduct : (∏ u : centers, (G.degree u).choose critical) ≤ (d.choose critical) ^ centers.card := by
      calc
        (∏ u : centers, (G.degree u).choose critical) ≤ ∏ _ : centers, d.choose critical :=
          Finset.prod_le_prod' (fun u _ => Nat.choose_le_choose _ (maxDegree u))
        _ = _ := by simp
    exact_mod_cast (Finset.card_le_univ families).trans (hCard ▸ hProduct)
  have hSub : {x | ∀ u ∈ centers, critical ≤ (newRejects G label seed (final x) u).card} ⊆
      ⋃ f ∈ families, E f := by
    intro x hx
    have hPick (u : centers) : ∃ a : ↥(choices u), a.val ⊆ newRejects G label seed (final x) u := by
      obtain ⟨a, ha, hSize⟩ := Finset.exists_subset_card_eq (hx u u.property)
      exact ⟨⟨a, Finset.mem_powersetCard.mpr
        ⟨ha.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), hSize⟩⟩, ha⟩
    choose chosen hChosen using hPick
    let f : Family := chosen
    have hHit (u : centers) (v : V) (hv : v ∈ parts f u) :
        seed v = none ∧ G.Adj u v ∧ final x v = some (label u v) := by
      obtain ⟨hit, initial⟩ := Finset.mem_filter.mp (hChosen u hv)
      obtain ⟨adj, color⟩ := Finset.mem_filter.mp hit
      exact ⟨initial, (G.mem_neighborFinset _ _).mp adj, color⟩
    have hPair : Pairwise (fun u v => Disjoint (parts f u) (parts f v)) := by
      intro u w hne
      refine Finset.disjoint_left.mpr fun v hu hw => ?_
      obtain ⟨_, adjU, colorU⟩ := hHit u v hu
      obtain ⟨_, adjW, colorW⟩ := hHit w v hw
      exact uniqueLabel v u w adjU adjW (fun heq => hne (Subtype.ext heq))
        (Option.some.inj (colorU.symm.trans colorW))
    have hInitial (v : V) (hv : v ∈ support f) : seed v = none := by
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
      exact (hHit u v hu).1
    refine Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPair, hInitial⟩, ?_⟩⟩
    intro v hv
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
    have hFound : ∃ u, v ∈ parts f u := ⟨u, hu⟩
    change final x v = some (color f v)
    dsimp only [color]
    rw [dif_pos hFound]
    exact (hHit _ v (Classical.choose_spec hFound)).2.2
  let base : ℝ := 6 ^ t * (1 / (d + 1 : ℝ)) ^ (centers.card * critical) *
    (1 / (1 - waitingDecay)) ^ (centers.card * critical)
  have hBase : 0 ≤ base := by
    have := sub_pos.mpr waitingDecay_lt_one
    dsimp [base]
    positivity
  have hTerm (f : Family) (hf : f ∈ families) : μ.real (E f) ≤ base := by
    have hSize := hSupport f hf
    have h := measureReal_final_witnesses_colored_le G d label seed critical batch cap t positiveTime
      (support f) (color f) large enoughBatch smallCap maxDegree uniqueLabel reserve
      (hSize ▸ small) (Finset.mem_filter.mp hf).2.2
    rwa [hSize] at h
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le families E)).trans ?_
  calc
    ∑ f ∈ families, μ.real (E f) ≤ ∑ _ ∈ families, base := Finset.sum_le_sum hTerm
    _ = (families.card : ℝ) * base := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d.choose critical : ℝ) ^ centers.card * base := mul_le_mul_of_nonneg_right hCount hBase
    _ = 6 ^ t * ((d.choose critical : ℝ) * (1 / (d + 1 : ℝ)) ^ critical *
          (1 / (1 - waitingDecay)) ^ critical) ^ centers.card := by
      dsimp [base]
      rw [Nat.mul_comm centers.card critical, pow_mul, pow_mul, mul_pow, mul_pow]
      ring
    _ ≤ _ := by
      have hDecay : 0 < 1 - waitingDecay := sub_pos.mpr waitingDecay_lt_one
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have hCost : rejectWitnessCost critical =
          1 / (critical.factorial : ℝ) * (1 / (1 - waitingDecay)) ^ critical := by
        rw [rejectWitnessCost, one_div_mul_eq_div]
      rw [hCost]
      exact mul_le_mul_of_nonneg_right (choose_mul_uniformPow_le d critical)
        (pow_nonneg (one_div_pos.mpr hDecay).le _)

/-- The tail for the number of saturated neighbors of one vertex. -/
theorem measureReal_many_saturatedNeighbors_le (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ) (v : V)
    (positiveTime : 0 < t) (large : 4096 ≤ d) (enoughBatch : 10 ≤ batch)
    (smallCap : cap ≤ d / 1073741824) (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / 1024 ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (small : (cap + 1) * critical ≤ d / 1073741824) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
      cap < (saturatedNeighbors G label seed final critical v).card} ≤
      (d.choose (cap + 1) : ℝ) * (6 ^ t * rejectWitnessCost critical ^ (cap + 1)) := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let final (x : V → Fin t → Fin (d + 1)) :=
    freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
  let witnesses := (G.neighborFinset v).powersetCard (cap + 1)
  let E (s : Finset V) : Set (V → Fin t → Fin (d + 1)) :=
    {x | ∀ u ∈ s, critical ≤ (newRejects G label seed (final x) u).card}
  let q : ℝ := 6 ^ t * rejectWitnessCost critical ^ (cap + 1)
  have hSub : {x | cap < (saturatedNeighbors G label seed (final x) critical v).card} ⊆
      ⋃ s ∈ witnesses, E s := by
    intro x hx
    obtain ⟨s, hs, hSize⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hx)
    have hWitness : s ∈ witnesses := Finset.mem_powersetCard.mpr
      ⟨hs.trans (Finset.filter_subset _ _), hSize⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨hWitness, fun u hu => (Finset.mem_filter.mp (hs hu)).2⟩⟩
  have hCount : (witnesses.card : ℝ) ≤ (d.choose (cap + 1) : ℝ) := by
    dsimp only [witnesses]
    rw [Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    exact_mod_cast Nat.choose_le_choose _ (maxDegree v)
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le witnesses E)).trans ?_
  calc
    ∑ s ∈ witnesses, μ.real (E s) ≤ ∑ _ ∈ witnesses, q := by
      apply Finset.sum_le_sum
      intro s hs
      have hSize := (Finset.mem_powersetCard.mp hs).2
      have h := measureReal_all_centers_saturated_le G d label seed critical batch cap t s positiveTime
        large enoughBatch smallCap maxDegree uniqueLabel reserve (hSize ▸ small)
      rwa [hSize] at h
    _ = (witnesses.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount
      (mul_nonneg (by positivity) (pow_nonneg (rejectWitnessCost_nonneg critical) _))

end MolloyReed.Sparsification

/- Degree-independent choices for the cumulative threshold and the
eventual probability bounds used in Phase 4. -/

namespace MolloyReed.Sparsification

open Filter Topology
open scoped BigOperators

private theorem choose_le_pow_of_le_mul (d s Q : ℕ) (hQ : 0 < Q) (h : d ≤ Q * s) :
    (d.choose s : ℝ) ≤ (3 * (Q : ℝ)) ^ s := by
  let q : ℝ := (Q : ℝ)
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast hQ
  have hTilt : (d.choose s : ℝ) * (1 / q) ^ s ≤ (1 / q + 1) ^ d := by
    by_cases hs : s ≤ d
    · rw [add_pow]
      simpa only [one_pow, mul_one, one_mul, mul_comm] using
        (Finset.single_le_sum (s := Finset.range (d + 1))
          (f := fun j => (1 / q) ^ j * (1 : ℝ) ^ (d - j) * (d.choose j : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hs)))
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hs), Nat.cast_zero, zero_mul]
      positivity
  have hBlock : (1 / q + 1) ^ Q ≤ 3 := calc
    (1 / q + 1) ^ Q ≤ (Real.exp (1 / q)) ^ Q :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div, div_self hq.ne']
    _ ≤ 3 := Real.exp_one_lt_three.le
  have hUpper : (1 / q + 1) ^ d ≤ (3 : ℝ) ^ s := calc
    (1 / q + 1) ^ d ≤ (1 / q + 1) ^ (Q * s) := pow_le_pow_right₀ (by linarith [one_div_pos.mpr hq]) h
    _ = ((1 / q + 1) ^ Q) ^ s := pow_mul _ _ _
    _ ≤ 3 ^ s := pow_le_pow_left₀ (by positivity) hBlock _
  calc
    (d.choose s : ℝ) = ((d.choose s : ℝ) * (1 / q) ^ s) * q ^ s := by
      rw [mul_assoc, ← mul_pow, one_div_mul_cancel hq.ne', one_pow, mul_one]
    _ ≤ 3 ^ s * q ^ s := mul_le_mul_of_nonneg_right (hTilt.trans hUpper) (by positivity)
    _ = _ := by rw [mul_pow]

private theorem exists_critical_cost_small (L : ℕ) : ∃ r : ℕ, 0 < r ∧
    (3 * (2 * L * (r + 1) : ℕ) : ℝ) * rejectWitnessCost r ≤ 1 / 2 := by
  let C : ℝ := 1 / (1 - waitingDecay)
  have hC : 0 < C := one_div_pos.mpr (sub_pos.mpr waitingDecay_lt_one)
  let K : ℝ := 3 * (2 * (L : ℝ))
  have hLim : Tendsto (fun n : ℕ => K * ((2 * C) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * C)).const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  let r := max 1 N
  refine ⟨r, (show 1 ≤ r from le_max_left _ _), ?_⟩
  have hPowNat : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
  have hPow : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by exact_mod_cast hPowNat
  have hCost : (3 * (2 * L * (r + 1) : ℕ) : ℝ) * rejectWitnessCost r =
      K * (((r : ℝ) + 1) * (C ^ r / (r.factorial : ℝ))) := by
    simp only [rejectWitnessCost, C, K, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [hCost]
  calc
    K * (((r : ℝ) + 1) * (C ^ r / (r.factorial : ℝ))) ≤
        K * ((2 : ℝ) ^ r * (C ^ r / (r.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity)
    _ = K * ((2 * C) ^ r / (r.factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]
    _ ≤ 1 / 2 := (hN _ (le_max_right _ _)).le

private theorem eventually_poly_geom_le_half (q : ℝ) (hq : 0 < q) (hq₁ : q < 1) (A : ℝ) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, A * ((n : ℝ) + 1) ^ m * q ^ n ≤ 1 / 2 := by
  let u (n : ℕ) : ℝ := (↑(n + 1 : ℕ) : ℝ)
  have hU : Tendsto u atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hPos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq₁)
  have hLim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (-Real.log q) hPos).comp hU).const_mul (A / q)
  have hFun (n : ℕ) : (A / q) * (u n ^ (m : ℝ) * Real.exp (-(-Real.log q) * u n)) =
      A * ((n : ℝ) + 1) ^ m * q ^ n := by
    have he : Real.exp (-(-Real.log q) * u n) = q ^ (n + 1) := by
      dsimp only [u]
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hq]
    rw [he, Real.rpow_natCast, pow_succ]
    simp only [u, Nat.cast_add, Nat.cast_one]
    field_simp
  have hLimit : Tendsto (fun n : ℕ => A * ((n : ℝ) + 1) ^ m * q ^ n) atTop (𝓝 0) := by
    exact (by simpa only [mul_zero, Function.comp_apply] using hLim : Tendsto
      (fun n : ℕ => (A / q) * (u n ^ (m : ℝ) * Real.exp (-(-Real.log q) * u n))) atTop (𝓝 0)).congr hFun
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLimit.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  exact ⟨N, fun _ hn => (hN _ hn).le⟩

def freezeDependencyCount (d t : ℕ) : ℕ :=
  (d + 1) ^ ((2 * t + 4) + (2 * t + 4))

noncomputable def freezeSurvivorBound (d t : ℕ) : ℝ :=
  (((d + 1) ^ 2).choose (d.sqrt + 1) : ℝ) * (6 * waitingDecay ^ (d.sqrt + 1)) ^ t

noncomputable def freezeSaturationBound (d critical t cap : ℕ) : ℝ :=
  (d.choose (cap + 1) : ℝ) * (6 ^ t * rejectWitnessCost critical ^ (cap + 1))

private theorem survivor_dependency_le (d : ℕ) (ht : 8 ≤ d.sqrt)
    (smallBase : 6 * ((d.sqrt : ℝ) + 1) ^ 18 * waitingDecay ^ d.sqrt ≤ 1 / 2) :
    (freezeDependencyCount d d.sqrt : ℝ) * freezeSurvivorBound d d.sqrt ≤ 1 / 16 := by
  let t := d.sqrt
  let x : ℝ := (d : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hUpper : x ≤ ((t : ℝ) + 1) ^ 2 := by
    dsimp only [x, t]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' d))
  have hDep : (freezeDependencyCount d t : ℝ) ≤ x ^ (5 * t) := by
    rw [freezeDependencyCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_right₀ hx (by change 8 ≤ t at ht; omega)
  have hChoose : (((d + 1) ^ 2).choose (t + 1) : ℝ) ≤ x ^ (4 * t) := by
    have hNatural := Nat.choose_le_pow ((d + 1) ^ 2) (t + 1)
    have hChoose' : (((d + 1) ^ 2).choose (t + 1) : ℝ) ≤ (x ^ 2) ^ (t + 1) := by
      dsimp only [x]
      exact_mod_cast hNatural
    rw [← pow_mul] at hChoose'
    exact hChoose'.trans (pow_le_pow_right₀ hx (by change 8 ≤ t at ht; omega))
  have hWait : (6 * waitingDecay ^ (t + 1)) ^ t ≤ (6 * waitingDecay ^ t) ^ t :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg waitingDecay_pos.le _))
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one waitingDecay_pos.le waitingDecay_lt_one.le (Nat.le_succ _)) (by norm_num)) _
  have hBase : 6 * x ^ 9 * waitingDecay ^ t ≤ 1 / 2 := by
    have hPow := pow_le_pow_left₀ (by positivity) hUpper 9
    rw [← pow_mul] at hPow
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num))
      (pow_nonneg waitingDecay_pos.le _)).trans smallBase
  have hSmall : (1 / 2 : ℝ) ^ t ≤ 1 / 16 := by
    calc
      (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by change 8 ≤ t at ht; omega)
      _ = 1 / 16 := by norm_num
  change (freezeDependencyCount d t : ℝ) * freezeSurvivorBound d t ≤ _
  calc
    _ ≤ x ^ (5 * t) * (x ^ (4 * t) * (6 * waitingDecay ^ t) ^ t) := by
      refine mul_le_mul hDep ?_ ?_ (by positivity)
      · change (((d + 1) ^ 2).choose (t + 1) : ℝ) * (6 * waitingDecay ^ (t + 1)) ^ t ≤ _
        exact mul_le_mul hChoose hWait (pow_nonneg (mul_nonneg (by norm_num)
          (pow_nonneg waitingDecay_pos.le _)) _) (by positivity)
      · unfold freezeSurvivorBound
        exact mul_nonneg (by positivity)
          (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg waitingDecay_pos.le _)) _)
    _ = (6 * x ^ 9 * waitingDecay ^ t) ^ t := by
      rw [pow_mul _ 5, pow_mul _ 4, ← mul_pow, ← mul_pow]
      ring
    _ ≤ _ := (pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg waitingDecay_pos.le _)) hBase _).trans hSmall

private theorem saturation_dependency_le (d critical Q : ℕ) (hQ : 0 < Q) (ht : 8 ≤ d.sqrt)
    (cost : (3 * (Q : ℝ)) * rejectWitnessCost critical ≤ 1 / 2)
    (smallBase : 6 * (Q : ℝ) ^ 10 * (((d.sqrt / Q : ℕ) : ℝ) + 1) ^ 10 *
      (1 / 2 : ℝ) ^ (d.sqrt / Q) ≤ 1 / 2) :
    (freezeDependencyCount d d.sqrt : ℝ) * freezeSaturationBound d critical d.sqrt (d / Q) ≤ 1 / 16 := by
  let t := d.sqrt
  let s := d / Q + 1
  let m := t / Q
  let x : ℝ := (d : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hUpper : x ≤ ((t : ℝ) + 1) ^ 2 := by
    dsimp only [x, t]
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' d)
  have hDep : (freezeDependencyCount d t : ℝ) ≤ x ^ (5 * t) := by
    rw [freezeDependencyCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_right₀ hx (by change 8 ≤ t at ht; omega)
  have hDs : d ≤ Q * s := by
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (d / Q))).le
  have hMs : m * t ≤ s := by
    have hM : m * Q ≤ t := Nat.div_mul_le_self _ _
    have hD : (m * t) * Q ≤ d := calc
      (m * t) * Q = t * (m * Q) := by ac_rfl
      _ ≤ t * t := Nat.mul_le_mul_left t hM
      _ ≤ d := Nat.sqrt_le d
    exact ((Nat.le_div_iff_mul_le hQ).mpr hD).trans (Nat.le_succ _)
  have hQm : t + 1 ≤ Q * (m + 1) := by
    rw [Nat.mul_comm]
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (t / Q)))
  have hQm' : (t : ℝ) + 1 ≤ (Q : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hQm
  have hChoose := choose_le_pow_of_le_mul d s Q hQ hDs
  have hSat : freezeSaturationBound d critical t (d / Q) ≤ 6 ^ t * (1 / 2 : ℝ) ^ s := by
    have hCost := rejectWitnessCost_nonneg critical
    change (d.choose s : ℝ) * (6 ^ t * rejectWitnessCost critical ^ s) ≤ _
    calc
      _ ≤ (3 * (Q : ℝ)) ^ s * (6 ^ t * rejectWitnessCost critical ^ s) :=
        mul_le_mul_of_nonneg_right hChoose (mul_nonneg (by positivity) (pow_nonneg hCost _))
      _ = 6 ^ t * ((3 * (Q : ℝ)) * rejectWitnessCost critical) ^ s := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) hCost) cost _)
        (by positivity)
  have hExp : (1 / 2 : ℝ) ^ s ≤ ((1 / 2 : ℝ) ^ m) ^ t := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hMs
  have hPow : x ^ 5 ≤ (Q : ℝ) ^ 10 * ((m : ℝ) + 1) ^ 10 := by
    calc
      x ^ 5 ≤ (((t : ℝ) + 1) ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hUpper _
      _ = ((t : ℝ) + 1) ^ 10 := (pow_mul _ 2 5).symm
      _ ≤ ((Q : ℝ) * ((m : ℝ) + 1)) ^ 10 := pow_le_pow_left₀ (by positivity) hQm' _
      _ = _ := mul_pow _ _ _
  have hBase : 6 * x ^ 5 * (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num))
      (by positivity)).trans ?_
    simpa only [mul_assoc] using smallBase
  have hSmall : (1 / 2 : ℝ) ^ t ≤ 1 / 16 := by
    calc
      (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by change 8 ≤ t at ht; omega)
      _ = 1 / 16 := by norm_num
  change (freezeDependencyCount d t : ℝ) * freezeSaturationBound d critical t (d / Q) ≤ _
  calc
    _ ≤ x ^ (5 * t) * (6 ^ t * ((1 / 2 : ℝ) ^ m) ^ t) := by
      refine mul_le_mul hDep (hSat.trans (mul_le_mul_of_nonneg_left hExp (by positivity))) ?_
        (by positivity)
      unfold freezeSaturationBound
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (pow_nonneg (rejectWitnessCost_nonneg _) _))
    _ = (6 * x ^ 5 * (1 / 2 : ℝ) ^ m) ^ t := by
      rw [pow_mul _ 5, ← mul_pow, ← mul_pow]
      ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hBase _).trans hSmall

/-- The size and probability bounds needed for the freezing process. -/
structure FreezeNumericalBoundsAt (L d critical t cap : ℕ) : Prop where
  degree_large : 4096 ≤ d
  positive_time : 0 < t
  small_cap : cap ≤ d / L
  small_witnesses : (cap + 1) * critical ≤ d / L
  small_group : d.sqrt + 1 ≤ d / L
  probability_bound : freezeSurvivorBound d t + freezeSaturationBound d critical t cap ≤
    1 / (4 * ((freezeDependencyCount d t : ℝ) + 1))

/-- The bounds at the scale used in the one-round estimate. -/
abbrev FreezeNumericalBounds := FreezeNumericalBoundsAt 1073741824

private theorem exists_freezeNumericalBounds_aux (L : ℕ) (largeL : 4096 ≤ L) :
    ∃ critical D : ℕ, ∀ d ≥ D, ∃ cap : ℕ, FreezeNumericalBoundsAt L d critical d.sqrt cap := by
  obtain ⟨r, hr, hCost⟩ := exists_critical_cost_small L
  have hL : 0 < L := (by decide : 0 < 4096).trans_le largeL
  let Q : ℕ := 2 * L * (r + 1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨N₁, hN₁⟩ := eventually_poly_geom_le_half waitingDecay waitingDecay_pos waitingDecay_lt_one 6 18
  obtain ⟨N₂, hN₂⟩ := eventually_poly_geom_le_half (1 / 2) (by norm_num) (by norm_num)
    (6 * (Q : ℝ) ^ 10) 10
  let T : ℕ := N₁ + (Q * (N₂ + 1) + (Q + (2 * L + 8)))
  refine ⟨r, T ^ 2, ?_⟩
  intro d hDegree
  let t := d.sqrt
  let cap := d / Q
  have hT : T ≤ t := Nat.le_sqrt'.mpr hDegree
  have hT₁ : Q * (N₂ + 1) + (Q + (2 * L + 8)) ≤ t := (Nat.le_add_left _ _).trans hT
  have hT₂ : Q + (2 * L + 8) ≤ t := (Nat.le_add_left _ _).trans hT₁
  have hT₃ : 2 * L + 8 ≤ t := (Nat.le_add_left _ _).trans hT₂
  have ht₀ : 8 ≤ t := (Nat.le_add_left _ _).trans hT₃
  have ht₁ : N₁ ≤ t := (Nat.le_add_right _ _).trans hT
  have ht₂ : N₂ ≤ t / Q := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    calc
      N₂ * Q ≤ (N₂ + 1) * Q := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = Q * (N₂ + 1) := Nat.mul_comm _ _
      _ ≤ t := (Nat.le_add_right _ _).trans hT₁
  have htLarge : 2 * L ≤ t := (Nat.le_add_right _ _).trans hT₃
  have htQ : Q ≤ t := (Nat.le_add_right _ _).trans hT₂
  have hQd : Q ≤ d := htQ.trans (Nat.sqrt_le_self d)
  have hCapPos : 1 ≤ cap := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    simpa using hQd
  have h₂ : L ≤ 2 * L := by rw [two_mul]; exact Nat.le_add_right _ _
  have hLarge : 4096 ≤ d := by
    have htSize : 4096 ≤ t := largeL.trans (h₂.trans htLarge)
    exact htSize.trans (Nat.sqrt_le_self d)
  have hQL : L ≤ Q := by
    exact h₂.trans (Nat.le_mul_of_pos_right (2 * L) (Nat.succ_pos r))
  have hCap : cap ≤ d / L := (Nat.le_div_iff_mul_le hL).mpr <|
    (Nat.mul_le_mul_left _ hQL).trans (Nat.div_mul_le_self d Q)
  have hWitness : (cap + 1) * r ≤ d / L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    calc
      (cap + 1) * r * L ≤ (2 * cap) * r * L := by
        rw [two_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hCapPos _))
      _ = cap * (2 * L * r) := by ring
      _ ≤ cap * Q := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2 * L) (Nat.le_succ r))
      _ ≤ d := Nat.div_mul_le_self d Q
  have hGroup : t + 1 ≤ d / L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    calc
      (t + 1) * L ≤ (t + t) * L := Nat.mul_le_mul_right _
        (Nat.add_le_add_left ((by decide : 1 ≤ 8).trans ht₀) _)
      _ = t * (2 * L) := by ring
      _ ≤ t * t := Nat.mul_le_mul_left _ htLarge
      _ ≤ d := Nat.sqrt_le d
  have hs := survivor_dependency_le d ht₀ (hN₁ t ht₁)
  have hc := saturation_dependency_le d r Q hQ ht₀ hCost (hN₂ (t / Q) ht₂)
  refine ⟨cap, hLarge, (by decide : 0 < 8).trans_le ht₀, hCap, hWitness, hGroup, ?_⟩
  let dep : ℝ := (freezeDependencyCount d t : ℝ)
  let total := freezeSurvivorBound d t + freezeSaturationBound d r t cap
  have hDep : 1 ≤ dep := by
    have hNat : 1 ≤ freezeDependencyCount d t := Nat.one_le_pow _ _ (Nat.succ_pos d)
    dsimp only [dep]
    exact_mod_cast hNat
  have hTotal : 0 ≤ total := by
    unfold total freezeSaturationBound freezeSurvivorBound
    exact add_nonneg
      (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg waitingDecay_pos.le _)) _))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg (rejectWitnessCost_nonneg _) _)))
  have hSum : total * dep ≤ 1 / 8 := by
    dsimp only [total, dep]
    rw [add_mul, mul_comm (freezeSurvivorBound d t), mul_comm (freezeSaturationBound d r t cap)]
    change (freezeDependencyCount d t : ℝ) * freezeSurvivorBound d t +
      (freezeDependencyCount d t : ℝ) * freezeSaturationBound d r t cap ≤ _
    linarith [add_le_add hs hc]
  change total ≤ 1 / (4 * (dep + 1))
  apply (le_div_iff₀ (by linarith : 0 < 4 * (dep + 1))).mpr
  calc
    total * (4 * (dep + 1)) ≤ total * (8 * dep) := mul_le_mul_of_nonneg_left (by linarith) hTotal
    _ = 8 * (total * dep) := by ring
    _ ≤ 1 := by linarith

/-- The same cumulative reject threshold works for all sufficiently large
degrees. We can use the square root of the degree as the number of rounds. -/
theorem exists_freezeNumericalBounds :
    ∃ critical D : ℕ, ∀ d ≥ D, ∃ cap : ℕ, FreezeNumericalBounds d critical d.sqrt cap :=
  exists_freezeNumericalBounds_aux _ (by norm_num)

end MolloyReed.Sparsification

/- The local lemma applied to the two final events of the freezing
process. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A center is bad if it sees too many unfrozen survivors or too many
saturated neighbors. -/
def freezeBad (d : ℕ) (label : V → V → Fin (d + 1)) (seed : V → Option (Fin (d + 1)))
    (t critical batch cap : ℕ) (v : V) : Set (V → Fin t → Fin (d + 1)) :=
  {x | let final := freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
       d.sqrt < (uncoloredUnfrozenNear G d label seed final critical cap v).card ∨
         cap < (saturatedNeighbors G label seed final critical v).card}

theorem freezeBad_dependsOn (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (t critical batch cap : ℕ) (v : V) :
    DependsOn (fun x => x ∈ freezeBad G d label seed t critical batch cap v)
      (closedBall G (2 * t + 4) v : Set V) := by
  intro x y hxy
  let xs := List.ofFn fun (i : Fin t) w => x w i
  let ys := List.ofFn fun (i : Fin t) w => y w i
  have hLists : List.Forall₂ (fun f g : V → Fin (d + 1) => ∀ w,
      G.edist v w ≤ (↑(2 * t) : ℕ∞) + 4 → f w = g w) xs ys := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [xs, ys], ?_⟩
    intro i hi₁ hi₂ w hw
    simp only [xs, ys, List.get_eq_getElem, List.getElem_ofFn]
    have hEq := hxy w ((mem_closedBall G).mpr (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hw))
    exact congrFun hEq ⟨i, by simpa [xs] using hi₁⟩
  have hSurvive := uncoloredUnfrozenNear_local G d label seed critical batch cap v xs ys
    (by simpa only [xs, List.length_ofFn] using hLists)
  have hLists' : List.Forall₂ (fun f g : V → Fin (d + 1) => ∀ w,
      G.edist v w ≤ (↑(2 * t) : ℕ∞) + 2 → f w = g w) xs ys :=
    hLists.imp (fun _ _ h w hw => h w (hw.trans (add_le_add_right (show (2 : ℕ∞) ≤ 4 by decide) _)))
  have hSat := (freezeRun_neighborhood_local G label seed xs ys critical batch cap v
    (by simpa only [xs, List.length_ofFn] using hLists')).2
  change (d.sqrt < (uncoloredUnfrozenNear G d label seed
      (freezeRun G label seed seed xs critical batch cap) critical cap v).card ∨
    cap < (saturatedNeighbors G label seed (freezeRun G label seed seed xs critical batch cap) critical v).card) =
    (d.sqrt < (uncoloredUnfrozenNear G d label seed
      (freezeRun G label seed seed ys critical batch cap) critical cap v).card ∨
    cap < (saturatedNeighbors G label seed (freezeRun G label seed seed ys critical batch cap) critical v).card)
  rw [hSurvive, hSat]

private theorem localLemma_parameter (D : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 1 / (4 * ((D : ℝ) + 1)) ≤ a * (1 - a) ^ D := by
  let a : ℝ := 1 / (2 * ((D : ℝ) + 1))
  have hDen : 0 < 2 * ((D : ℝ) + 1) := by positivity
  have ha : 0 < a := one_div_pos.mpr hDen
  have ha₁ : a < 1 := by
    apply (div_lt_iff₀ hDen).mpr
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hDa : (D : ℝ) * a ≤ 1 / 2 := by
    dsimp only [a]
    rw [mul_one_div]
    apply (div_le_iff₀ hDen).mpr
    linarith
  have hBern : 1 + (D : ℝ) * (-a) ≤ (1 + (-a)) ^ D := one_add_mul_le_pow (by linarith) D
  have hPow : 1 / 2 ≤ (1 - a) ^ D := by rw [sub_eq_add_neg]; linarith
  have hCoeff : 1 / (4 * ((D : ℝ) + 1)) = a * (1 / 2) := by
    dsimp [a]
    have hD : (D : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨a, ha, ha₁, hCoeff.le.trans (mul_le_mul_of_nonneg_left hPow ha.le)⟩

/-- Small per-center failure probabilities supply a trial sequence that
is sparse and has no frozen vertices. -/
theorem exists_sparse_freezeRun_of_bound (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (t critical batch cap : ℕ) (maxDegree : ∀ v, G.degree v ≤ d)
    (prob : ∀ v, (uniformTrials V (Fin (d + 1)) t).real (freezeBad G d label seed t critical batch cap v) ≤
      1 / (4 * ((((d + 1) ^ ((2 * t + 4) + (2 * t + 4)) : ℕ) : ℝ) + 1))) :
    ∃ trials : List (V → Fin (d + 1)), ∀ v,
      (uncoloredNear G (freezeRun G label seed seed trials critical batch cap) v).card ≤ d.sqrt := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let A := freezeBad G d label seed t critical batch cap
  let r := 2 * t + 4
  let ball := closedBall G r
  let X (v : V) (x : V → Fin t → Fin (d + 1)) := x v
  have hX : iIndepFun X μ := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hIndep (v : V) (s : Finset V) (_ : v ∉ s) (far : Disjoint s (closedBall G (r + r) v)) :
      IndepSet (A v) (avoidEvents A s) μ := by
    let region := s.biUnion ball
    have hSep : Disjoint (ball v) region := by
      refine Finset.disjoint_left.mpr fun w hv hw => ?_
      obtain ⟨u, hu, huw⟩ := Finset.mem_biUnion.mp hw
      have hFar : (↑(r + r) : ℕ∞) < G.edist v u :=
        lt_of_not_ge (fun h => Finset.disjoint_left.mp far hu ((mem_closedBall G).mpr h))
      exact Finset.disjoint_left.mp (closedBall_disjoint G hFar) hv huw
    have hAvoid : DependsOn (fun x => x ∈ avoidEvents A s) (region : Set V) := by
      intro x y hxy
      have hLocal u (hu : u ∈ s) :=
        freezeBad_dependsOn G d label seed t critical batch cap u
          (x := x) (y := y) (fun w hw => hxy w (Finset.mem_biUnion.mpr ⟨u, hu, hw⟩))
      apply propext
      exact ⟨fun h u hu => Eq.mp (congrArg Not (hLocal u hu)) (h u hu),
        fun h u hu => Eq.mp (congrArg Not (hLocal u hu)).symm (h u hu)⟩
    exact indepSet_of_dependsOn X hX (fun v => measurable_pi_apply v) (ball v) region hSep
      (A v) (avoidEvents A s) (freezeBad_dependsOn G d label seed t critical batch cap v) hAvoid
  let D := (d + 1) ^ (r + r)
  obtain ⟨p, hp, hp₁, hParam⟩ := localLemma_parameter D
  obtain ⟨x, hx⟩ := exists_avoid_of_local_lemma (μ := μ) A (closedBall G (r + r))
    (fun v => (Set.to_countable (A v)).measurableSet) D (closedBall_card_le G d maxDegree (r + r))
    p hp hp₁ (fun v => (prob v).trans hParam) hIndep
  let trials := List.ofFn fun i w => x w i
  let final := freezeRun G label seed seed trials critical batch cap
  have hSafe (v : V) : (saturatedNeighbors G label seed final critical v).card ≤ cap :=
    le_of_not_gt (fun h => hx v (Or.inr h))
  refine ⟨trials, fun v => ?_⟩
  have hEq : uncoloredUnfrozenNear G d label seed final critical cap v = uncoloredNear G final v := by
    ext w
    simp [uncoloredUnfrozenNear, hSafe w]
  have hSurvive : (uncoloredUnfrozenNear G d label seed final critical cap v).card ≤ d.sqrt :=
    le_of_not_gt (fun h => hx v (Or.inl h))
  rwa [hEq] at hSurvive

end MolloyReed.Sparsification

/- A sparse sequence of trials supplies the Phase 4 hypothesis in the
Molloy–Reed reduction. The color reserve is the input to finding such a
sequence. The round invariants handle its effect on incoming rejects. -/

namespace MolloyReed.Sparsification

open SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

def edgeLabel (e : G.edgeSet → Fin (d + 1)) (u v : V) : Fin (d + 1) :=
  if h : G.Adj u v then e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩ else default

theorem edgeLabel_ne_of_common_neighbor (e : G.edgeSet → Fin (d + 1))
    (proper : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b)
    (v u w : V) (hu : G.Adj u v) (hw : G.Adj w v) (hne : u ≠ w) :
    edgeLabel G e u v ≠ edgeLabel G e w v := by
  simp only [edgeLabel, hu, hw, dite_true]
  exact proper _ _ (fun h => hne (Sym2.congr_left.mp (congrArg Subtype.val h)))
    ⟨v, by simp, by simp⟩

theorem incomingRejects_edge_card [Fintype V] (e : G.edgeSet → Fin (d + 1))
    (p : V → Option (Fin (d + 1))) (u : V) :
    (incomingRejects G (edgeLabel G e) p u).card =
      {v | ∃ h : G.Adj u v, p v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}.ncard := by
  have hSet : (incomingRejects G (edgeLabel G e) p u : Set V) =
      {v | ∃ h : G.Adj u v, p v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)} := by
    ext v
    by_cases h : G.Adj u v <;> simp [incomingRejects, edgeLabel, G.mem_neighborFinset, h]
  rw [← hSet, Set.ncard_coe_finset]

/-- The remaining existence claim for a sequence of trials. It uses the
reserve of available colors and asks for a square-root bound on survivors. -/
def HasSparseTrials (D critical batch : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
    (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
    ∀ c : V → Option (Fin (d + 1)), Proper G c →
      (∀ p : V → Option (Fin (d + 1)), Extends c p →
        ∀ v, p v = none → d / 1024 ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard) →
      ∃ trials : List (V → Fin (d + 1)), ∀ v,
        (uncoloredNear G (run G (edgeLabel G e) c c trials critical batch) v).card ≤ d.sqrt

theorem phase4_of_sparse_trials (D critical batch : ℕ) (hSparse : HasSparseTrials D critical batch) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 := by
  refine ⟨max D (2049 ^ 2), critical + batch, ?_⟩
  intro V _ _ G _ d hDegree hRegular e hEdge c hProper hReserve
  obtain ⟨trials, hTrials⟩ :=
    hSparse G d ((le_max_left _ _).trans hDegree) hRegular e hEdge c hProper hReserve
  let label := edgeLabel G e
  let p := run G label c c trials critical batch
  refine ⟨p, run_extends G label c c trials critical batch,
    run_proper G label c c trials critical batch hProper, ?_, ?_⟩
  · intro u
    rw [← incomingRejects_edge_card G e p u, ← incomingRejects_edge_card G e c u]
    exact run_incomingRejects_card_le G label c trials critical batch u
  · intro v _
    rw [← uncoloredNear_card_eq G p v]
    exact sparse_neighborhood_below_reserve ((le_max_right _ _).trans hDegree) (hTrials v)

/-- A per-vertex probability bound for the uniform process suffices for the
exact Phase 4 statement in the reduction. -/
theorem phase4_of_uniform_bound (D critical batch : ℕ)
    (hProb : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
      (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) → e a ≠ e b) →
      ∀ c : V → Option (Fin (d + 1)), Proper G c →
        (∀ p : V → Option (Fin (d + 1)), Extends c p →
          ∀ v, p v = none → d / 1024 ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard) →
        ∃ t : ℕ, ∀ v, (uniformTrials V (Fin (d + 1)) t).real
          (badSparsification G (edgeLabel G e) c t critical batch d.sqrt v) ≤
          1 / (4 * (((d + 1 : ℕ) : ℝ) ^ ((2 * t + 2) + (2 * t + 2)) + 1))) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 := by
  apply phase4_of_sparse_trials D critical batch
  intro V _ _ G _ d hDegree hRegular e hEdge c hProper hReserve
  obtain ⟨t, hSmall⟩ := hProb G d hDegree hRegular e hEdge c hProper hReserve
  obtain ⟨trials, _, hSparse⟩ := exists_sparse_trials_of_uniform_bound G (edgeLabel G e)
    c t critical batch d.sqrt d (fun v => (hRegular.degree_eq v).le) hSmall
  exact ⟨trials, hSparse⟩

end MolloyReed.Sparsification

/- Assembly of the freezing argument for the exact Phase 4 statement. -/

namespace MolloyReed.Sparsification

open MeasureTheory SimpleGraph

theorem phase4_of_freeze_bounds
    (bounds : ∃ critical D : ℕ, ∀ d ≥ D, ∃ cap : ℕ, FreezeNumericalBounds d critical d.sqrt cap) :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 := by
  classical
  obtain ⟨critical, D, hd⟩ := bounds
  refine ⟨max D (2049 ^ 2), critical + 10, ?_⟩
  intro V _ _ G _ d hDegree hRegular e he seed hProper hReserve
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let label := edgeLabel G e
  let t := d.sqrt
  let μ := uniformTrials V (Fin (d + 1)) t
  obtain ⟨cap, h⟩ := hd d ((le_max_left _ _).trans hDegree)
  have degreeBound (v : V) : G.degree v ≤ d := (hRegular.degree_eq v).le
  have labels : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v :=
    edgeLabel_ne_of_common_neighbor G e he
  let final (x : V → Fin t → Fin (d + 1)) :=
    freezeRun G label seed seed (List.ofFn fun i w => x w i) critical 10 cap
  have hProb (v : V) : μ.real (freezeBad G d label seed t critical 10 cap v) ≤
      1 / (4 * ((freezeDependencyCount d t : ℝ) + 1)) := by
    let survivors : Set (V → Fin t → Fin (d + 1)) :=
      {x | d.sqrt < (uncoloredUnfrozenNear G d label seed (final x) critical cap v).card}
    let saturated : Set (V → Fin t → Fin (d + 1)) :=
      {x | cap < (saturatedNeighbors G label seed (final x) critical v).card}
    have hSurvive : μ.real survivors ≤ freezeSurvivorBound d t := by
      have hEq : survivors = {x | d.sqrt + 1 ≤
          (uncoloredUnfrozenNear G d label seed (final x) critical cap v).card} := by
        ext x
        exact Nat.succ_le_iff.symm
      rw [hEq]
      exact measureReal_many_uncoloredUnfrozenNear_le G d label seed critical 10 cap t (d.sqrt + 1) v
        h.degree_large (by decide) h.small_cap degreeBound labels hReserve h.small_group
    have hSat : μ.real saturated ≤ freezeSaturationBound d critical t cap :=
      measureReal_many_saturatedNeighbors_le G d label seed critical 10 cap t v h.positive_time
        h.degree_large (by decide) h.small_cap degreeBound labels hReserve h.small_witnesses
    change μ.real (survivors ∪ saturated) ≤ _
    exact (measureReal_union_le _ _).trans ((add_le_add hSurvive hSat).trans h.probability_bound)
  obtain ⟨trials, hSmall⟩ := exists_sparse_freezeRun_of_bound G d label seed t critical 10 cap degreeBound hProb
  let p := freezeRun G label seed seed trials critical 10 cap
  refine ⟨p, freezeRun_extends G label seed seed trials critical 10 cap,
    freezeRun_proper G label seed seed trials critical 10 cap hProper, ?_, ?_⟩
  · intro u
    rw [← incomingRejects_edge_card G e p u, ← incomingRejects_edge_card G e seed u]
    exact freezeRun_incomingRejects_card_le G label seed trials critical 10 cap u
  · intro v _
    rw [← uncoloredNear_card_eq G p v]
    exact sparse_neighborhood_below_reserve ((le_max_right _ _).trans hDegree) (hSmall v)

theorem phase4_freeze :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 :=
  phase4_of_freeze_bounds exists_freezeNumericalBounds

end MolloyReed.Sparsification

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 :=
  MolloyReed.Sparsification.phase4_freeze
