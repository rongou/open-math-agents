import OMAReductions.R_mo_407222_R1
import Mathlib
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.RootsOfUnity.Complex

section MO407222_Finite

namespace MO407222

open Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

private noncomputable def coloredEdges {V : Type} [Fintype V] {k : ℕ}
    (G : SimpleGraph V) (c : V → Fin k) : Finset (Sym2 V) :=
  (monoGraph G c).edgeSet.toFinite.toFinset

private theorem mem_coloredEdges {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V)
    (c : V → Fin k) (e : Sym2 V) : e ∈ coloredEdges G c ↔ e ∈ (monoGraph G c).edgeSet :=
  Set.Finite.mem_toFinset _

private def componentColorEquiv {V : Type} {k : ℕ} (H : SimpleGraph V) :
    {c : V → Fin k // ∀ v w, H.Adj v w → c v = c w} ≃ (H.ConnectedComponent → Fin k) where
  toFun c := Quot.lift c.val (fun _ _ h => by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons e _ ih => exact (c.property _ _ e).trans ih)
  invFun f := ⟨fun v => f (H.connectedComponentMk v), fun _ _ h =>
    congrArg f (ConnectedComponent.sound h.reachable)⟩
  left_inv c := Subtype.ext rfl
  right_inv f := funext (ConnectedComponent.ind fun _ => rfl)

private theorem containing_count {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (B : Finset (Sym2 V)) (hB : (B : Set (Sym2 V)) ⊆ G.edgeSet) :
    (∑ c : V → Fin k, if B ⊆ coloredEdges G c then (1 : ℤ) else 0) =
      (k : ℤ) ^ Nat.card (fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent := by
  let H := fromEdgeSet (B : Set (Sym2 V))
  have compatible (c : V → Fin k) : B ⊆ coloredEdges G c ↔ ∀ v w, H.Adj v w → c v = c w := by
    constructor
    · intro hc v w hvw
      have hm := ((fromEdgeSet_adj (s := (B : Set (Sym2 V)))).mp hvw).1
      exact ((monoGraph G c).mem_edgeSet.mp ((mem_coloredEdges G c _).mp (hc hm))).2
    · intro hc e he
      induction e using Sym2.ind with
      | h v w =>
        have adj := G.mem_edgeSet.mp (hB he)
        apply (mem_coloredEdges G c _).mpr
        exact (monoGraph G c).mem_edgeSet.mpr
          ⟨adj,hc v w ((fromEdgeSet_adj (s := (B : Set (Sym2 V)))).mpr ⟨he,adj.ne⟩)⟩
  let eqv := (Equiv.subtypeEquivRight compatible).trans (componentColorEquiv H)
  let := Fintype.ofFinite H.ConnectedComponent
  have hcard : Fintype.card {c : V → Fin k // B ⊆ coloredEdges G c} =
      k ^ Nat.card H.ConnectedComponent := by
    rw [Fintype.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp
  rw [sum_boole, ← Fintype.card_subtype]
  exact_mod_cast hcard

private theorem interval_alternating_sum {α : Type} [DecidableEq α] (E A M : Finset α) (hM : M ⊆ E) :
    (∑ B ∈ E.powerset, if A ⊆ B ∧ B ⊆ M then (-1 : ℤ) ^ (B.card - A.card) else 0) =
      if A = M then 1 else 0 := by
  by_cases ham : A ⊆ M
  · rw [← sum_filter]
    have bij : (∑ B ∈ E.powerset.filter (fun B => A ⊆ B ∧ B ⊆ M),
        (-1 : ℤ) ^ (B.card - A.card)) = ∑ C ∈ (M \ A).powerset, (-1 : ℤ) ^ C.card := by
      apply sum_bij (fun B _ => B \ A)
      · intro B hB
        have hBM := ((mem_filter.mp hB).2).2
        exact mem_powerset.mpr (sdiff_subset_sdiff hBM (Subset.rfl))
      · intro B hB C hC h
        have haB := ((mem_filter.mp hB).2).1
        have haC := ((mem_filter.mp hC).2).1
        simpa only [sdiff_union_of_subset haB, sdiff_union_of_subset haC] using congrArg (· ∪ A) h
      · intro C hC
        have hc := mem_powerset.mp hC
        have hCM : C ⊆ M := hc.trans sdiff_subset
        refine ⟨A ∪ C, mem_filter.mpr ⟨mem_powerset.mpr ((union_subset ham hCM).trans hM),
          subset_union_left, union_subset ham hCM⟩, ?_⟩
        exact union_sdiff_cancel_left (disjoint_sdiff.mono_right hc)
      · intro B hB
        rw [card_sdiff_of_subset ((mem_filter.mp hB).2).1]
    rw [bij, sum_powerset_neg_one_pow_card]
    congr 1
    exact propext (sdiff_eq_empty_iff_subset.trans ⟨fun h => le_antisymm ham h, fun h => h ▸ Subset.rfl⟩)
  · have hne : A ≠ M := fun h => ham (h ▸ Subset.rfl)
    rw [if_neg hne]
    exact sum_eq_zero fun B _ => if_neg (fun h => ham (h.1.trans h.2))

private theorem exact_count {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (A : Finset (Sym2 V)) :
    exactEdgeCount G.edgeSet.toFinite.toFinset A k =
      ∑ c : V → Fin k, if A = coloredEdges G c then (1 : ℤ) else 0 := by
  let E := G.edgeSet.toFinite.toFinset
  have memE (e : Sym2 V) : e ∈ E ↔ e ∈ G.edgeSet := Set.Finite.mem_toFinset _
  have colored_subset (c : V → Fin k) : coloredEdges G c ⊆ E := by
    have hmono : monoGraph G c ≤ G := fun _ _ h => h.1
    intro e h
    exact (memE e).mpr (edgeSet_mono hmono ((mem_coloredEdges G c e).mp h))
  unfold exactEdgeCount
  change (∑ B ∈ E.powerset, if A ⊆ B then (-1 : ℤ) ^ (B.card - A.card) *
    (k : ℤ) ^ Nat.card (fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent else 0) = _
  calc
    _ = ∑ B ∈ E.powerset, ∑ c : V → Fin k,
        if A ⊆ B ∧ B ⊆ coloredEdges G c then (-1 : ℤ) ^ (B.card - A.card) else 0 := by
      apply sum_congr rfl
      intro B hB
      by_cases h : A ⊆ B
      · rw [if_pos h, ← containing_count G k B (fun _ he =>
          (memE _).mp ((mem_powerset.mp hB) he)), mul_sum]
        exact sum_congr rfl fun c _ => by simp [h, mul_ite]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      exact interval_alternating_sum E A (coloredEdges G c) (colored_subset c)

theorem finite_edge_average {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (statistic : SimpleGraph V → ℚ) :
    (∑ c : V → Fin k, statistic (monoGraph G c)) / (k : ℚ)^Fintype.card V =
      edgeAverage G k statistic := by
  unfold edgeAverage
  congr 1
  let E := G.edgeSet.toFinite.toFinset
  change _ = ∑ A ∈ E.powerset, _
  have hmem (c : V → Fin k) : coloredEdges G c ∈ E.powerset := by
    have hmono : monoGraph G c ≤ G := fun _ _ h => h.1
    apply mem_powerset.mpr
    intro e h
    exact (Set.Finite.mem_toFinset _).mpr (edgeSet_mono hmono ((mem_coloredEdges G c e).mp h))
  have hgraph (c : V → Fin k) : fromEdgeSet (coloredEdges G c : Set (Sym2 V)) = monoGraph G c := by
    rw [show (coloredEdges G c : Set (Sym2 V)) = (monoGraph G c).edgeSet from
      Set.ext (mem_coloredEdges G c), fromEdgeSet_edgeSet]
  symm
  calc
    _ = ∑ A ∈ E.powerset, ∑ c : V → Fin k,
        if A = coloredEdges G c then statistic (fromEdgeSet (A : Set (Sym2 V))) else 0 := by
      apply sum_congr rfl
      intro A _
      rw [exact_count, Int.cast_sum, sum_mul]
      exact sum_congr rfl fun c _ => by split <;> simp_all
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_ite_eq', if_pos (hmem c), hgraph]

theorem meanOverColors_eq_edgeAverage {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (s : Sampling) : meanOverColors s G k = edgeAverage G k (meanInGraph s) :=
  finite_edge_average G k (meanInGraph s)

theorem hasMean_spatialAnswer_of_hasMean (T : PlaneTiling) (s : Sampling) (k : ℕ)
    {m : ℝ≥0∞} (h : HasMean T s k m) : HasMean T s k (spatialAnswer T s k) := by
  have eq : spatialAnswer T s k = m := by
    unfold spatialAnswer
    have h' := h
    unfold HasMean at h'
    simp only [meanOverColors_eq_edgeAverage] at h'
    exact h'.liminf_eq
  rw [eq]
  exact h

end MO407222
end MO407222_Finite
section MO407222_PathLaw

namespace MO407222

open Finset MeasureTheory OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

noncomputable def colorLaw (V : Type) (k : ℕ) [NeZero k] : Measure (V → Fin k) :=
  Measure.infinitePi fun _ : V => (PMF.uniformOfFintype (Fin k)).toMeasure

theorem measure_common_color_avoided {V : Type} (k : ℕ) [NeZero k] (s t : Finset V)
    (hs : s.Nonempty) (hd : Disjoint s t) :
    colorLaw V k {c | ∃ a : Fin k, (∀ v ∈ s, c v = a) ∧ (∀ v ∈ t, c v ≠ a)} =
      ((k : ℝ≥0∞)⁻¹) ^ (s.card - 1) * (1 - (k : ℝ≥0∞)⁻¹) ^ t.card := by
  let colorAt (a : Fin k) (v : V) := if v ∈ s then ({a} : Set (Fin k)) else {a}ᶜ
  let colorClass (a : Fin k) := Set.pi (↑(s ∪ t) : Set V) (colorAt a)
  have agree (a : Fin k) (c : V → Fin k) : c ∈ colorClass a ↔
      (∀ v ∈ s, c v = a) ∧ (∀ v ∈ t, c v ≠ a) := by
    constructor
    · intro h
      exact ⟨fun v hv => by simpa [colorAt, hv] using h v (mem_union_left t hv),
        fun v hv => by
          have hv' : v ∉ s := fun hvs => Finset.disjoint_left.mp hd hvs hv
          simpa [colorAt, hv'] using h v (mem_union_right s hv)⟩
    · rintro ⟨he,hn⟩ v hv
      by_cases h : v ∈ s
      · simpa [colorAt, h] using he v h
      · simpa [colorAt, h] using hn v ((mem_union.mp hv).resolve_left h)
  have partition : {c : V → Fin k | ∃ a : Fin k, (∀ v ∈ s, c v = a) ∧ (∀ v ∈ t, c v ≠ a)} =
      ⋃ a, colorClass a := Set.ext fun _ => by simp [agree]
  obtain ⟨v,hv⟩ := hs
  have disjointClasses : Pairwise (fun a b => Disjoint (colorClass a) (colorClass b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun c ha hb => hab ?_
    exact (((agree a c).mp ha).1 v hv).symm.trans (((agree b c).mp hb).1 v hv)
  have measurableAt (a : Fin k) (v : V) : MeasurableSet (colorAt a v) := by
    unfold colorAt
    split_ifs
    · exact measurableSet_singleton _
    · exact (measurableSet_singleton _).compl
  have measurableClass (a : Fin k) : MeasurableSet (colorClass a) :=
    MeasurableSet.pi (s ∪ t).countable_toSet (fun v _ => measurableAt a v)
  rw [partition, measure_iUnion disjointClasses measurableClass, tsum_fintype]
  let p : ℝ≥0∞ := (k : ℝ≥0∞)⁻¹
  have singletonMass (a : Fin k) : (PMF.uniformOfFintype (Fin k)).toMeasure {a} = p := by
    simp only [PMF.toMeasure_apply_singleton, measurableSet_singleton, PMF.uniformOfFintype_apply,
      Fintype.card_fin, p]
  have classMass (a : Fin k) : colorLaw V k (colorClass a) = p ^ s.card * (1-p) ^ t.card := by
    unfold colorLaw colorClass
    rw [Measure.infinitePi_pi _ (fun v _ => measurableAt a v), prod_union hd]
    congr 1
    · rw [← prod_const]
      exact prod_congr rfl fun v hv => by simp [colorAt, hv, singletonMass]
    · rw [← prod_const]
      apply prod_congr rfl
      intro v hv
      have hv' : v ∉ s := fun hvs => Finset.disjoint_left.mp hd hvs hv
      simp only [colorAt, if_neg hv']
      rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, singletonMass]
  simp only [classMass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  nth_rw 1 [show s.card = 1 + (s.card - 1) by have := card_pos.mpr ⟨v,hv⟩; omega]
  rw [pow_add, pow_one, mul_assoc, show p = (k : ℝ≥0∞)⁻¹ from rfl,
    ENNReal.mul_inv_cancel_left (by simp [NeZero.ne k]) (by simp)]

theorem measure_constant_color {V : Type} (k : ℕ) [NeZero k] (s : Finset V) (hs : s.Nonempty) :
    colorLaw V k {c | ∃ a : Fin k, ∀ v ∈ s, c v = a} = ((k : ℝ≥0∞)⁻¹) ^ (s.card - 1) := by
  simpa using measure_common_color_avoided k s ∅ hs (disjoint_empty_right s)

theorem measure_color_agreement {V : Type} (k : ℕ) [NeZero k] {v w : V} (hvw : v ≠ w) :
    colorLaw V k {c | c v = c w} = (k : ℝ≥0∞)⁻¹ := by
  let s : Finset V := {v,w}
  have eventEq : {c : V → Fin k | c v = c w} = {c | ∃ a : Fin k, ∀ u ∈ s, c u = a} := by
    ext c
    simp only [Set.mem_ofPred_eq, s, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun h => ⟨c w,h,rfl⟩, fun ⟨_,hv,hw⟩ => hv.trans hw.symm⟩
  rw [eventEq, measure_constant_color k s ⟨v,mem_insert_self _ _⟩]
  simp [s, hvw]

theorem measure_color_agreement_via_some {V : Type} (k : ℕ) [NeZero k] {v w : V}
    (hvw : v ≠ w) (s : Finset V) (hv : v ∉ s) (hw : w ∉ s) :
    colorLaw V k {c | c v = c w ∧ ∃ u ∈ s, c u = c v} =
      (k : ℝ≥0∞)⁻¹ * (1 - (1 - (k : ℝ≥0∞)⁻¹) ^ s.card) := by
  let E : Set (V → Fin k) := {c | c v = c w}
  let F : Set (V → Fin k) := {c | c v = c w ∧ ∀ u ∈ s, c u ≠ c v}
  have hEF : F ⊆ E := fun _ h => h.1
  have hMeasE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply v) (measurable_pi_apply w)
  have hMeasF : MeasurableSet F := by
    have eq : F = E ∩ ⋂ u : s, {c : V → Fin k | c u.val ≠ c v} := by ext c; simp [F,E]
    rw [eq]
    exact hMeasE.inter (MeasurableSet.iInter fun u =>
      (measurableSet_eq_fun (measurable_pi_apply u.val) (measurable_pi_apply v)).compl)
  have hF : F = {c | ∃ a : Fin k, (∀ u ∈ ({v,w} : Finset V), c u = a) ∧ (∀ u ∈ s, c u ≠ a)} := by
    ext c
    simp only [F, Set.mem_ofPred_eq, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨c v,⟨rfl,h.symm⟩,h'⟩
    · rintro ⟨a,⟨h,h'⟩,hn⟩
      exact ⟨h.trans h'.symm,fun u hu => h.symm ▸ hn u hu⟩
  let p : ℝ≥0∞ := (k : ℝ≥0∞)⁻¹
  have hMass : colorLaw V k F = p * (1-p) ^ s.card := by
    rw [hF, measure_common_color_avoided k {v,w} s ⟨v,mem_insert_self _ _⟩ (by simp [hv,hw])]
    simp [p, hvw]
  have hDiff : {c : V → Fin k | c v = c w ∧ ∃ u ∈ s, c u = c v} = E \ F := by
    ext c
    simp [E,F,and_comm]
    tauto
  rw [hDiff, measure_sdiff hEF hMeasF.nullMeasurableSet (by
    rw [hMass]
    apply ENNReal.mul_ne_top (by simp [p, NeZero.ne k])
    exact ne_top_of_le_ne_top (by simp) (pow_le_one₀ (zero_le) tsub_le_self)),
    show colorLaw V k E = p from measure_color_agreement k hvw, hMass]
  change p - p * (1-p) ^ s.card = p * (1 - (1-p) ^ s.card)
  rw [ENNReal.mul_sub (fun _ _ => by simp [p, NeZero.ne k]), mul_one]

theorem measure_monochromatic_path {V : Type} (k : ℕ) [NeZero k] (G : SimpleGraph V)
    {v w : V} (p : G.Walk v w) (hp : p.IsPath) :
    colorLaw V k {c | ∀ u ∈ p.support, c u = c v} = ((k : ℝ≥0∞)⁻¹) ^ p.length := by
  let s := p.support.toFinset
  have hv : v ∈ s := List.mem_toFinset.mpr p.start_mem_support
  have eventEq : {c : V → Fin k | ∀ u ∈ p.support, c u = c v} =
      {c | ∃ a : Fin k, ∀ u ∈ s, c u = a} := by
    ext c
    constructor
    · intro h
      exact ⟨c v,fun u hu => h u (List.mem_toFinset.mp hu)⟩
    · intro h u hu
      obtain ⟨a,ha⟩ := h
      exact (ha u (List.mem_toFinset.mpr hu)).trans (ha v hv).symm
  rw [eventEq, measure_constant_color k s ⟨v,hv⟩]
  simp [s, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

private def WalkCode {V : Type} (G : SimpleGraph V) : ℕ → V → Type
  | 0, _ => PUnit
  | n+1, v => Σ u : G.neighborSet v, WalkCode G n u.val

private noncomputable abbrev walkCodeFintype {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] : ∀ n v, Fintype (WalkCode G n v)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | n+1, v => by
    letI (u : G.neighborSet v) := walkCodeFintype G n u.val
    exact inferInstanceAs (Fintype (Σ u : G.neighborSet v, WalkCode G n u.val))

noncomputable local instance {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (v : V) : Fintype (WalkCode G n v) := walkCodeFintype G n v

private def codedWalk {V : Type} (G : SimpleGraph V) : ∀ {n v}, WalkCode G n v → Σ w, G.Walk v w
  | 0, v, _ => ⟨v,.nil⟩
  | _+1, _, ⟨u,j⟩ => let q := codedWalk G j; ⟨q.1,q.2.cons u.property⟩

private theorem coded_length {V : Type} (G : SimpleGraph V) {n v} (j : WalkCode G n v) :
    (codedWalk G j).2.length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rcases j with ⟨u,j⟩
    exact congrArg Nat.succ (ih j)

private theorem exists_code {V : Type} (G : SimpleGraph V) {v w : V} (q : G.Walk v w) :
    ∃ j : WalkCode G q.length v, codedWalk G j = ⟨w,q⟩ := by
  induction q with
  | nil => exact ⟨PUnit.unit,rfl⟩
  | cons h q ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨⟨⟨_,h⟩,j⟩,?_⟩
    change (⟨(codedWalk G j).1,(codedWalk G j).2.cons h⟩ : Σ w, G.Walk _ w) = _
    rw [hj]

private theorem card_walkCode_le {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d) (n : ℕ) (v : V) :
    Fintype.card (WalkCode G n v) ≤ d ^ n := by
  induction n generalizing v with
  | zero => change Fintype.card PUnit ≤ d ^ 0; simp
  | succ n ih =>
    change Fintype.card (Σ u : G.neighborSet v, WalkCode G n u.val) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _u : G.neighborSet v, d ^ n := sum_le_sum (fun u _ => ih u.val)
      _ = G.degree v * d ^ n := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, card_neighborSet_eq_degree]
      _ ≤ d ^ (n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (degreeBound v)

private def codedEvent {V : Type} (G : SimpleGraph V) (k : ℕ) {n : ℕ} {v : V}
    (j : WalkCode G n v) : Set (V → Fin k) :=
  {c | (codedWalk G j).2.IsPath ∧ ∀ u ∈ (codedWalk G j).2.support, c u = c v}

private theorem path_exists_eq_iUnion {V : Type} (G : SimpleGraph V) (k n : ℕ) (v : V) :
    {c : V → Fin k | ∃ (w : V) (p : G.Walk v w), p.length = n ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v} =
      ⋃ j : WalkCode G n v, codedEvent G k j := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, codedEvent]
  constructor
  · rintro ⟨w,p,rfl,hp,hc⟩
    obtain ⟨j,hj⟩ := exists_code G p
    exact ⟨j,by rw [hj]; exact ⟨hp,hc⟩⟩
  · rintro ⟨j,hp,hc⟩
    exact ⟨_,(codedWalk G j).2,coded_length G j,hp,hc⟩

private theorem sum_codedEvent_le {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    (∑' j : WalkCode G n v, colorLaw V k (codedEvent G k j)) ≤ ((d : ℝ≥0∞) / k) ^ n := by
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _j : WalkCode G n v, ((k : ℝ≥0∞)⁻¹) ^ n := by
      apply sum_le_sum
      intro j _
      by_cases hp : (codedWalk G j).2.IsPath
      · simp only [codedEvent, hp, true_and]
        rw [measure_monochromatic_path k G _ hp, coded_length]
      · simp [codedEvent, hp]
    _ = (Fintype.card (WalkCode G n v) : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹) ^ n := by
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_walkCode_le G d degreeBound n v) zero_le

theorem measure_exists_monochromatic_path_le {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    colorLaw V k {c | ∃ (w : V) (p : G.Walk v w), p.length = n ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v} ≤
      ((d : ℝ≥0∞) / k) ^ n := by
  rw [path_exists_eq_iUnion]
  exact (measure_iUnion_le _).trans (sum_codedEvent_le G d degreeBound k n v)

def endpointEvent {V : Type} (G : SimpleGraph V) (k n : ℕ) (v w : V) : Set (V → Fin k) :=
  {c | ∃ p : G.Walk v w, p.length = n ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v}

private theorem endpoint_eq_iUnion {V : Type} (G : SimpleGraph V) (k n : ℕ) (v w : V) :
    endpointEvent G k n v w = ⋃ j : WalkCode G n v,
      if (codedWalk G j).1 = w then codedEvent G k j else ∅ := by
  ext c
  simp only [Set.mem_iUnion, endpointEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p,rfl,hp,hc⟩
    obtain ⟨j,hj⟩ := exists_code G p
    have hw : (codedWalk G j).1 = w := congrArg Sigma.fst hj
    refine ⟨j,?_⟩
    rw [if_pos hw]
    simp only [codedEvent, Set.mem_ofPred_eq]
    rw [hj]
    exact ⟨hp,hc⟩
  · rintro ⟨j,h⟩
    split_ifs at h with hj
    · have hc := h
      simp only [codedEvent, Set.mem_ofPred_eq] at hc
      subst w
      exact ⟨_,coded_length G j,hc⟩
    · exact h.elim

theorem endpointEvent_measurable {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (k n : ℕ) (v w : V) : MeasurableSet (endpointEvent G k n v w) := by
  rw [endpoint_eq_iUnion]
  apply MeasurableSet.iUnion
  intro j
  by_cases h : (codedWalk G j).1 = w
  · rw [if_pos h]
    by_cases hp : (codedWalk G j).2.IsPath
    · simp only [codedEvent, hp, true_and]
      let s := (codedWalk G j).2.support.toFinset
      classical
      have eq_set : {c : V → Fin k | ∀ u ∈ (codedWalk G j).2.support, c u = c v} =
          ⋂ u : s, {c | c u.val = c v} := by
        ext c
        simp [s]
      rw [eq_set]
      exact MeasurableSet.iInter (fun _ => measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))
    · simp [codedEvent, hp]
  · simp [h]

private theorem sum_endpoint_le {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    (∑' w : V, colorLaw V k (endpointEvent G k n v w)) ≤ ((d : ℝ≥0∞) / k) ^ n := by
  calc
    _ ≤ ∑' w : V, ∑' j : WalkCode G n v, if (codedWalk G j).1 = w then colorLaw V k (codedEvent G k j) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro w
      rw [endpoint_eq_iUnion]
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
      split_ifs <;> simp
    _ = ∑' j : WalkCode G n v, colorLaw V k (codedEvent G k j) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun j => tsum_ite_eq' _ _
    _ ≤ _ := sum_codedEvent_le G d degreeBound k n v

theorem sum_long_path_endpoint_probabilities_le {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    (∑' w : V, colorLaw V k
      {c | ∃ p : G.Walk v w, n ≤ p.length ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v}) ≤
        ((d : ℝ≥0∞) / k) ^ n * (1 - (d : ℝ≥0∞) / k)⁻¹ := by
  have unionEq (w : V) : {c : V → Fin k | ∃ p : G.Walk v w, n ≤ p.length ∧ p.IsPath ∧
        ∀ u ∈ p.support, c u = c v} = ⋃ a : ℕ, endpointEvent G k (n+a) v w := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, endpointEvent]
    constructor
    · rintro ⟨p,hl,hp,hc⟩
      exact ⟨p.length-n,p,by omega,hp,hc⟩
    · rintro ⟨a,p,hl,hp,hc⟩
      exact ⟨p,by omega,hp,hc⟩
  simp only [unionEq]
  calc
    _ ≤ ∑' w : V, ∑' a : ℕ, colorLaw V k (endpointEvent G k (n+a) v w) :=
      ENNReal.tsum_le_tsum (fun _ => measure_iUnion_le _)
    _ ≤ ∑' a : ℕ, ((d : ℝ≥0∞) / k) ^ (n+a) := by
      rw [ENNReal.tsum_comm]
      exact ENNReal.tsum_le_tsum (fun a => sum_endpoint_le G d degreeBound k (n+a) v)
    _ = _ := by simp only [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem reachable_iff_constant_color_path {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (v w : V) : (monoGraph G c).Reachable v w ↔
      ∃ p : G.Walk v w, p.IsPath ∧ ∀ u ∈ p.support, c u = c v := by
  have hmono : monoGraph G c ≤ G := fun _ _ h => h.1
  let embed := Hom.ofLE hmono
  constructor
  · intro hr
    apply hr.elim_path
    rintro ⟨p,hp⟩
    refine ⟨p.map embed, hp.map (fun _ _ h => h), ?_⟩
    have sameSupport (p' : (monoGraph G c).Walk v w) : (p'.map embed).support = p'.support := by
      rw [Walk.support_map]
      exact List.map_id _
    rw [sameSupport]
    clear hr hp sameSupport embed hmono
    induction p with
    | nil => intro u hu; exact congrArg c (List.mem_singleton.mp hu)
    | cons h q ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rfl
      · exact (ih u hu).trans h.2.symm
  · rintro ⟨p,hp,hc⟩
    clear hp
    suffices (monoGraph G c).Walk v w from this.reachable
    induction p with
    | nil => exact .nil
    | cons h q ih =>
      have root_eq := hc _ (List.mem_cons.mpr (Or.inr q.start_mem_support))
      exact .cons ⟨h,root_eq.symm⟩ (ih fun u hu =>
        (hc u (List.mem_cons.mpr (Or.inr hu))).trans root_eq.symm)

theorem reachable_event_eq_iUnion {V : Type} (G : SimpleGraph V) (k : ℕ) (v w : V) :
    {c : V → Fin k | (monoGraph G c).Reachable v w} = ⋃ n : ℕ, endpointEvent G k n v w := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, endpointEvent, reachable_iff_constant_color_path]
  exact ⟨fun ⟨p,hp,hc⟩ => ⟨p.length,p,rfl,hp,hc⟩, fun ⟨_,p,_,hp,hc⟩ => ⟨p,hp,hc⟩⟩

noncomputable def shortPathMean {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k]
    (n : ℕ) (v : V) : ℝ≥0∞ :=
  ∑' w : V, colorLaw V k (⋃ a : Fin n, endpointEvent G k a.val v w)

theorem reachability_mass_short_bounds {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) (degreeBound : ∀ v, G.degree v ≤ d)
    (k : ℕ) [NeZero k] (n : ℕ) (v : V) :
    let mass := ∑' w : V, colorLaw V k {c | (monoGraph G c).Reachable v w}
    shortPathMean G k n v ≤ mass ∧ mass ≤ shortPathMean G k n v +
        ((d : ℝ≥0∞) / k) ^ n * (1 - (d : ℝ≥0∞) / k)⁻¹ := by
  dsimp only
  constructor
  · apply ENNReal.tsum_le_tsum
    intro w
    apply measure_mono
    intro c hc
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hc
    obtain ⟨p,_,hp,hcolor⟩ := ha
    exact (reachable_iff_constant_color_path G c v w).mpr ⟨p,hp,hcolor⟩
  · let tail (w : V) := {c : V → Fin k | ∃ p : G.Walk v w,
      n ≤ p.length ∧ p.IsPath ∧ ∀ u ∈ p.support, c u = c v}
    have bound (w : V) : colorLaw V k {c | (monoGraph G c).Reachable v w} ≤
        colorLaw V k (⋃ a : Fin n, endpointEvent G k a.val v w) + colorLaw V k (tail w) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro c hc
      obtain ⟨p,hp,hcolor⟩ := (reachable_iff_constant_color_path G c v w).mp hc
      by_cases h : p.length < n
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨p.length,h⟩,p,rfl,hp,hcolor⟩)
      · exact Or.inr ⟨p,Nat.le_of_not_gt h,hp,hcolor⟩
    refine (ENNReal.tsum_le_tsum bound).trans ?_
    rw [ENNReal.tsum_add]
    exact add_le_add le_rfl (sum_long_path_endpoint_probabilities_le G d degreeBound k n v)

end MO407222
end MO407222_PathLaw
section MO407222_Root

namespace MO407222

open Finset MeasureTheory OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

theorem window_mono (T : PlaneTiling) : Monotone T.window := by
  intro r s hrs i hi
  unfold PlaneTiling.window at hi ⊢
  obtain ⟨p,hp,hw⟩ := (Set.Finite.mem_toFinset _).mp hi
  refine (Set.Finite.mem_toFinset _).mpr ⟨p,hp,?_⟩
  have hrs' : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  have hl : ((-(s : ℝ), -(s : ℝ)) : Plane) ≤ (-(r : ℝ), -(r : ℝ)) :=
    ⟨neg_le_neg hrs',neg_le_neg hrs'⟩
  have hu : (((r : ℝ), (r : ℝ)) : Plane) ≤ ((s : ℝ), (s : ℝ)) := ⟨hrs',hrs'⟩
  exact Set.Icc_subset_Icc hl hu hw

theorem exists_window (T : PlaneTiling) (i : T.Cell) : ∃ r, i ∈ T.window r := by
  obtain ⟨e⟩ := (T.tile i).closedDisk

  have hzero : (0 : Plane) ∈ windowBox 1 := by norm_num [windowBox, Set.mem_Icc, Prod.le_def]
  let v := e.symm ⟨0,hzero⟩
  obtain ⟨r,hr⟩ := exists_nat_ge (max |v.val.1| |v.val.2|)
  refine ⟨r,(Set.Finite.mem_toFinset _).mpr ⟨v.val,v.property,?_⟩⟩
  have h₁ := abs_le.mp ((le_max_left _ _).trans hr)
  have h₂ := abs_le.mp ((le_max_right _ _).trans hr)
  exact ⟨⟨h₁.1,h₂.1⟩,h₁.2,h₂.2⟩

private theorem exists_window_for_finset (T : PlaneTiling) (s : Finset T.Cell) : ∃ r, s ⊆ T.window r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | insert i s _ ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s',hs'⟩ := exists_window T i
    exact ⟨max r s', insert_subset_iff.mpr ⟨window_mono T (le_max_right _ _) hs',
      hr.trans (window_mono T (le_max_left _ _))⟩⟩

private def reachedAt (T : PlaneTiling) {k : ℕ} (c : T.Cell → Fin k) (r : ℕ) (v w : T.Cell) : Prop :=
  ∃ (hv : v ∈ T.window r) (hw : w ∈ T.window r),
    (monoGraph (T.patch r) ((T.window r).restrict c)).Reachable ⟨v,hv⟩ ⟨w,hw⟩

private theorem reachedAt_mono (T : PlaneTiling) {k : ℕ} (c : T.Cell → Fin k)
    (v w : T.Cell) {r s : ℕ} (hrs : r ≤ s) : reachedAt T c r v w → reachedAt T c s v w := by
  rintro ⟨hv,hw,reach⟩
  let e : (monoGraph (T.patch r) ((T.window r).restrict c)) →g
      (monoGraph (T.patch s) ((T.window s).restrict c)) :=
    ⟨fun x => ⟨x.val, window_mono T hrs x.property⟩, fun h => h⟩
  exact ⟨window_mono T hrs hv, window_mono T hrs hw, reach.map e⟩

private theorem exists_reachedAt (T : PlaneTiling) {k : ℕ} (c : T.Cell → Fin k) (v w : T.Cell) :
    (∃ r, reachedAt T c r v w) ↔ (monoGraph T.dual c).Reachable v w := by
  constructor
  · rintro ⟨r,hv,hw,reach⟩
    let e : (monoGraph (T.patch r) ((T.window r).restrict c)) →g monoGraph T.dual c :=
      ⟨Subtype.val, fun h => h⟩
    exact reach.map e
  · rintro ⟨p⟩
    obtain ⟨r,hr⟩ := exists_window_for_finset T p.support.toFinset
    have hp : ∀ x ∈ p.support, x ∈ (↑(T.window r) : Set T.Cell) := fun x hx => hr (List.mem_toFinset.mpr hx)
    exact ⟨r,hp _ p.start_mem_support,hp _ p.end_mem_support,(p.induce _ hp).reachable⟩

private noncomputable def windowClusterSize (T : PlaneTiling) {k : ℕ} (v : T.Cell) (r : ℕ)
    (c : T.window r → Fin k) : ℝ≥0∞ :=
  if hv : v ∈ T.window r then (↑((monoGraph (T.patch r) c).connectedComponentMk ⟨v,hv⟩).supp.ncard : ℝ≥0∞)
  else 0

private theorem size_eq_tsum (T : PlaneTiling) {k : ℕ} (v : T.Cell) (r : ℕ) (c : T.Cell → Fin k) :
    windowClusterSize T v r ((T.window r).restrict c) =
      ∑' w : T.Cell, if reachedAt T c r v w then (1 : ℝ≥0∞) else 0 := by
  unfold windowClusterSize
  by_cases hv : v ∈ T.window r
  · rw [dif_pos hv, tsum_eq_sum (s := T.window r)]
    · let H := monoGraph (T.patch r) ((T.window r).restrict c)
      let D := (H.connectedComponentMk ⟨v,hv⟩).supp
      change (D.ncard : ℝ≥0∞) = _
      rw [Set.ncard_eq_toFinset_card D, ← Finset.tsum_subtype, tsum_fintype, sum_boole]
      congr 2
      ext w
      simp only [mem_filter, mem_univ, true_and, Set.Finite.mem_toFinset, D, H,
        ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact ⟨fun h => ⟨hv,w.property,h.symm⟩, fun ⟨_,_,h⟩ => h.symm⟩
    · exact fun w hw => if_neg (fun ⟨_,hw',_⟩ => hw hw')
  · simp [hv, reachedAt]

private theorem size_mono (T : PlaneTiling) {k : ℕ} (v : T.Cell) :
    Monotone (fun (r : ℕ) (c : T.Cell → Fin k) => windowClusterSize T v r ((T.window r).restrict c)) := by
  intro r s hrs c
  change windowClusterSize T v r ((T.window r).restrict c) ≤
    windowClusterSize T v s ((T.window s).restrict c)
  rw [size_eq_tsum, size_eq_tsum]
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases h : reachedAt T c r v w
  · rw [if_pos h, if_pos (reachedAt_mono T c v w hrs h)]
  · rw [if_neg h]
    exact bot_le

private theorem root_size_eq_sup (T : PlaneTiling) {k : ℕ} (v : T.Cell) (c : T.Cell → Fin k) :
    (∑' w : T.Cell, if (monoGraph T.dual c).Reachable v w then (1 : ℝ≥0∞) else 0) =
      ⨆ r, windowClusterSize T v r ((T.window r).restrict c) := by
  refine le_antisymm ?_ (iSup_le fun r => ?_)
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have existsBound (w : T.Cell) : ∃ r, (monoGraph T.dual c).Reachable v w → reachedAt T c r v w := by
      by_cases h : (monoGraph T.dual c).Reachable v w
      · obtain ⟨r,hr⟩ := (exists_reachedAt T c v w).mpr h
        exact ⟨r,fun _ => hr⟩
      · exact ⟨0,fun h' => (h h').elim⟩
    choose radius bounds using existsBound
    let r := s.sup radius
    apply le_iSup_of_le r
    rw [size_eq_tsum]
    apply le_trans (sum_le_sum (g := fun w => if reachedAt T c r v w then (1 : ℝ≥0∞) else 0) ?_)
      (ENNReal.sum_le_tsum s)
    intro w hw
    split_ifs with h h'
    · exact le_rfl
    · exact (h' (reachedAt_mono T c v w (le_sup hw) (bounds w h))).elim
    · exact bot_le
    · exact le_rfl
  · rw [size_eq_tsum]
    apply ENNReal.tsum_le_tsum
    intro w
    by_cases h : reachedAt T c r v w
    · rw [if_pos h, if_pos ((exists_reachedAt T c v w).mp ⟨r,h⟩)]
    · rw [if_neg h]
      exact bot_le

private theorem windowClusterSize_measurable (T : PlaneTiling) {k : ℕ} (v : T.Cell) (r : ℕ) :
    Measurable (windowClusterSize (k := k) T v r) :=
  measurable_of_countable _

private theorem window_integral (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell) (r : ℕ) :
    (∫⁻ c, windowClusterSize T v r ((T.window r).restrict c)
      ∂Measure.infinitePi (fun _ : T.Cell => (PMF.uniformOfFintype (Fin k)).toMeasure)) =
    rootWindowSum T k v r := by
  rw [lintegral_restrict_infinitePi _ (windowClusterSize_measurable T v r), lintegral_fintype]
  unfold rootWindowSum
  by_cases hv : v ∈ T.window r
  · rw [dif_pos hv, ← finite_edge_average]
    have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    push_cast
    rw [ENNReal.ofReal_div_of_pos (pow_pos hk _), ENNReal.ofReal_sum_of_nonneg (by
      intro c _
      unfold cellsInCluster
      positivity)]
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr (by ext x; simp)
    intro c _
    congr 1
    · rw [windowClusterSize, dif_pos hv]
      simp [cellsInCluster]
    · rw [Measure.pi_singleton]
      simp only [PMF.toMeasure_apply_singleton, measurableSet_singleton, PMF.uniformOfFintype_apply,
        Fintype.card_fin, prod_const, card_univ, ← Nat.cast_pow, ENNReal.ofReal_natCast]
      rw [← ENNReal.inv_pow, Nat.cast_pow]
  · rw [dif_neg hv]
    simp [windowClusterSize, hv]

theorem rootMean_eq_iSup_rootWindowSum (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell) :
    rootMean T k v = ⨆ r : ℕ, rootWindowSum T k v r := by
  unfold rootMean
  simp only [root_size_eq_sup T v]
  have hMeas (r : ℕ) : Measurable (fun c : T.Cell → Fin k =>
      windowClusterSize T v r ((T.window r).restrict c)) :=
    (windowClusterSize_measurable T v r).comp (Finset.measurable_restrict _)
  rw [lintegral_iSup hMeas (size_mono T v)]
  exact iSup_congr fun r => window_integral T k v r

set_option maxHeartbeats 600000 in

theorem cell_window_mean_eq_average (T : PlaneTiling) (k : ℕ) [NeZero k] (r : ℕ)
    (hr : (T.window r).Nonempty) :
    ENNReal.ofReal (meanOverColors .cell (T.patch r) k : ℝ) =
      (∑ v ∈ T.window r, rootWindowSum T k v r) / ((T.window r).card : ℝ≥0∞) := by
  let S := T.window r
  let := Classical.decEq (↥S)
  let G := T.patch r
  let n := Fintype.card S
  let K : ℝ := k ^ n
  let f (c : S → Fin k) (v : S) : ℝ := cellsInCluster (monoGraph G c) v
  have hn : n = S.card := Fintype.card_coe _
  have hN : (0 : ℝ) < n := by exact_mod_cast hn ▸ hr.card_pos
  have hK : 0 < K := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)) _
  have hf (c : S → Fin k) (v : S) : 0 ≤ f c v := by unfold f cellsInCluster; positivity
  rw [← Finset.tsum_subtype, tsum_fintype]
  have hroot (v : S) : rootWindowSum T k v.val r = ENNReal.ofReal ((∑ c, f c v) / K) := by
    unfold rootWindowSum
    rw [dif_pos v.property, ← finite_edge_average]
    push_cast
    congr 2
  change ENNReal.ofReal (meanOverColors .cell G k : ℝ) =
    (∑ v : S, rootWindowSum T k v.val r) / (S.card : ℝ≥0∞)
  simp_rw [hroot]
  rw [← hn, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    div_nonneg (sum_nonneg fun c _ => hf c _) hK.le), ← ENNReal.ofReal_div_of_pos hN]
  congr 1
  unfold meanOverColors meanInGraph
  push_cast
  change ((∑ c, (∑ v, f c v) / (n : ℝ)) / K) = ((∑ v, (∑ c, f c v) / K) / (n : ℝ))
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (s := (univ : Finset (S → Fin k))) (t := (univ : Finset S))]
  ring

theorem rootMean_eq_reachability_mass (T : PlaneTiling) [∀ v, Fintype (T.dual.neighborSet v)]
    (k : ℕ) [NeZero k] (v : T.Cell) :
    rootMean T k v = ∑' w : T.Cell, colorLaw T.Cell k {c | (monoGraph T.dual c).Reachable v w} := by
  have coverage : (⋃ r : ℕ, (↑(T.window r) : Set T.Cell)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_window T x
  have : Countable T.Cell := Set.countable_univ_iff.mp
    (coverage ▸ Set.countable_iUnion fun r => (T.window r).countable_toSet)
  have hMeas (w : T.Cell) : MeasurableSet {c : T.Cell → Fin k | (monoGraph T.dual c).Reachable v w} := by
    rw [reachable_event_eq_iUnion]
    exact MeasurableSet.iUnion fun n => endpointEvent_measurable T.dual k n v w
  unfold rootMean
  change (∫⁻ c, ∑' w : T.Cell, if (monoGraph T.dual c).Reachable v w then (1 : ℝ≥0∞) else 0
    ∂colorLaw T.Cell k) = _
  have measIndicator (w : T.Cell) : Measurable (fun c => if (monoGraph T.dual c).Reachable v w
      then (1 : ℝ≥0∞) else 0) := Measurable.ite (hMeas w) measurable_const measurable_const
  rw [lintegral_tsum (fun w => (measIndicator w).aemeasurable)]
  apply tsum_congr
  intro w
  rw [← lintegral_indicator_one (hMeas w)]
  rfl

end MO407222
end MO407222_Root
section MO407222_TwoStep

namespace MO407222

open Finset MeasureTheory OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

private theorem short_event_cases {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (v w : V) :
    c ∈ (⋃ a : Fin 3, endpointEvent G k a.val v w) ↔ w = v ∨
      (G.Adj v w ∧ c w = c v) ∨
        (v ≠ w ∧ c w = c v ∧ ∃ u, G.Adj v u ∧ G.Adj u w ∧ c u = c v) := by
  simp only [Set.mem_iUnion, endpointEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,p,hlen,_,hcolor⟩
    have hw := hcolor _ p.end_mem_support
    have hlt := a.isLt
    cases p with
    | nil => exact Or.inl rfl
    | cons e q =>
      cases q with
      | nil => exact Or.inr (Or.inl ⟨e,hw⟩)
      | cons e' q' =>
        cases q' with
        | nil =>
          by_cases hvw : v = w
          · exact Or.inl hvw.symm
          · exact Or.inr (Or.inr ⟨hvw,hw,_,e,e',hcolor _ (by simp)⟩)
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  · rintro (rfl | ⟨hvw,hcolor⟩ | ⟨hne,hw,u,hvu,huw,hu⟩)
    · exact ⟨0,.nil,rfl,by simp,by simp⟩
    · refine ⟨1,.cons hvw .nil,rfl,?_,?_⟩
      · simp [Walk.isPath_def, hvw.ne]
      · simp [hcolor]
    · refine ⟨2,.cons hvu (.cons huw .nil),rfl,?_,?_⟩
      · simp [Walk.isPath_def, hvu.ne, huw.ne, hne]
      · simp [hw,hu]

noncomputable def secondNeighbors {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (v : V) : Finset V :=
  (G.neighborFinset v).biUnion (fun u => G.neighborFinset u) \ insert v (G.neighborFinset v)

noncomputable def commonNeighbors {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (v w : V) : Finset V :=
  G.neighborFinset v ∩ G.neighborFinset w

private theorem mass_short_self {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k] (v : V) :
    colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v v) = 1 := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v v) = Set.univ := by
    ext c
    simp only [short_event_cases, true_or, Set.mem_univ]
  rw [eq, colorLaw, measure_univ]

private theorem mass_short_neighbor {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k]
    {v w : V} (h : G.Adj v w) :
    colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w) = (k : ℝ≥0∞)⁻¹ := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v w) = {c | c v = c w} := by
    ext c
    simp only [short_event_cases, h, h.ne.symm, false_or, true_and, Set.mem_ofPred_eq]
    exact ⟨fun hc => (hc.elim id (fun h' => h'.2.1)).symm, fun hc => Or.inl hc.symm⟩
  rw [eq, measure_color_agreement k h.ne]

private theorem mass_short_nonneighbor {V : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (k : ℕ) [NeZero k] {v w : V} (hne : v ≠ w)
    (h : ¬ G.Adj v w) : colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w) =
      (k : ℝ≥0∞)⁻¹ * (1 - (1 - (k : ℝ≥0∞)⁻¹) ^ (commonNeighbors G v w).card) := by
  have eq : (⋃ a : Fin 3, endpointEvent G k a.val v w) =
      {c | c v = c w ∧ ∃ u ∈ commonNeighbors G v w, c u = c v} := by
    ext c
    simp only [short_event_cases, h, hne.symm, false_or, false_and, Set.mem_ofPred_eq,
      commonNeighbors, mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨_,hw,u,hvu,huw,hu⟩ => ⟨hw.symm,u,⟨hvu,huw.symm⟩,hu⟩,
      fun ⟨hw,u,⟨hvu,hwu⟩,hu⟩ => ⟨hne,hw.symm,u,hvu,hwu.symm,hu⟩⟩
  rw [eq, measure_color_agreement_via_some k hne _ (by simp [commonNeighbors]) (by simp [commonNeighbors])]

theorem shortPathMean_three {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (k : ℕ) [NeZero k] (v : V) : shortPathMean G k 3 v =
      1 + (G.degree v : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ +
        ∑ w ∈ secondNeighbors G v, (k : ℝ≥0∞)⁻¹ *
          (1 - (1 - (k : ℝ≥0∞)⁻¹) ^ (commonNeighbors G v w).card) := by
  let D := secondNeighbors G v
  let N := G.neighborFinset v
  let f (w : V) := colorLaw V k (⋃ a : Fin 3, endpointEvent G k a.val v w)
  have noRoot : v ∉ N := by simp [N]
  have distant (w : V) (hw : w ∈ D) : w ≠ v ∧ ¬ G.Adj v w := by
    simpa only [D, secondNeighbors, mem_sdiff, mem_insert, mem_neighborFinset, not_or] using (mem_sdiff.mp hw).2
  have separated : Disjoint (insert v N) D :=
    disjoint_left.mpr fun _ hw hi => (mem_sdiff.mp hi).2 hw
  have hfv : f v = 1 := mass_short_self G k v
  unfold shortPathMean
  change (∑' w, f w) = 1 + _ + _
  rw [tsum_eq_sum (s := insert v N ∪ D)]
  · rw [sum_union separated, sum_insert noRoot, hfv]
    congr 1
    · congr 1
      calc
        _ = ∑ _w ∈ N, (k : ℝ≥0∞)⁻¹ := sum_congr rfl fun w hw =>
          mass_short_neighbor G k ((mem_neighborFinset G v w).mp hw)
        _ = _ := by simp [N, card_neighborFinset_eq_degree, nsmul_eq_mul]
    · exact sum_congr rfl fun w hw =>
        mass_short_nonneighbor G k (distant w hw).1.symm (distant w hw).2
  · intro w hw
    have hnot : w ∉ insert v N := fun h => hw (mem_union_left _ h)
    have hne : w ≠ v := fun h => hnot (h ▸ mem_insert_self _ _)
    have hnon : ¬ G.Adj v w := fun h => hnot (mem_insert_of_mem ((mem_neighborFinset G v w).mpr h))
    have hempty : commonNeighbors G v w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hvu,hwu⟩ := mem_inter.mp hu
      exact hw (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hvu,
        (mem_neighborFinset G u w).mpr ((mem_neighborFinset G w u).mp hwu).symm⟩,hnot⟩))
    unfold f
    rw [mass_short_nonneighbor G k hne.symm hnon, hempty]
    simp

end MO407222
end MO407222_TwoStep
section MO407222_Geometry

namespace MO407222.Geometry

abbrev Point := ℝ × ℝ
abbrev Site := ℤ × ℤ

def hex (x y : ℝ) : Prop :=
  |2*x + y| ≤ 3 ∧ |x + 2*y| ≤ 3 ∧ |x - y| ≤ 3

def cutHex (x y : ℝ) : Prop :=
  hex x y ∧ |x| ≤ 7/4 ∧ |y| ≤ 7/4 ∧ |x+y| ≤ 7/4

def lowerTriangle (x y : ℝ) : Prop :=
  x ≤ 5/4 ∧ y ≤ 5/4 ∧ 7/4 ≤ x + y

def upperTriangle (x y : ℝ) : Prop := lowerTriangle (3-x) (3-y)

def hexAt (i : Site) (p : Point) : Prop :=
  hex (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

def cutAt (i : Site) (p : Point) : Prop :=
  cutHex (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

def triangleAt (i : Site) (upper : Bool) (p : Point) : Prop :=
  if upper then upperTriangle (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))
  else lowerTriangle (p.1 - 3*(i.1 : ℝ)) (p.2 - 3*(i.2 : ℝ))

private theorem hex_swap (x y : ℝ) : hex x y ↔ hex y x := by
  simp only [hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem cut_swap (x y : ℝ) : cutHex x y ↔ cutHex y x := by
  simp only [cutHex, hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem hex_neg (x y : ℝ) : hex (-x) (-y) ↔ hex x y := by
  simp only [hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem cut_neg (x y : ℝ) : cutHex (-x) (-y) ↔ cutHex x y := by
  simp only [cutHex, hex, abs_le]
  constructor <;> intro h <;> and_intros <;> linarith

private theorem box_lower_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 3) :
    cutHex x y ∨ cutHex (x-3) y ∨ cutHex x (y-3) ∨ lowerTriangle x y := by
  by_cases ha : 2*x+y ≤ 3
  · by_cases hb : x+2*y ≤ 3
    · by_cases hc : x+y ≤ 7/4
      · left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
    · by_cases hc : 5/4 ≤ y
      · right; right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
  · by_cases hb : y ≤ x
    · by_cases hc : 5/4 ≤ x
      · right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith
    · by_cases hc : 5/4 ≤ y
      · right; right; left
        simp only [cutHex, hex, abs_le]
        and_intros <;> linarith
      · right; right; right
        unfold lowerTriangle
        and_intros <;> linarith

private theorem box_cover (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3) (hy : 0 ≤ y) (hy' : y ≤ 3) :
    cutHex x y ∨ cutHex (x-3) y ∨ cutHex x (y-3) ∨ cutHex (x-3) (y-3) ∨
    lowerTriangle x y ∨ upperTriangle x y := by
  by_cases h : x+y ≤ 3
  · rcases box_lower_cover x y hx hy h with h₀ | h₁ | h₂ | h₃
    · exact .inl h₀
    · exact .inr (.inl h₁)
    · exact .inr (.inr (.inl h₂))
    · exact .inr (.inr (.inr (.inr (.inl h₃))))
  · rcases box_lower_cover (3-x) (3-y) (by linarith) (by linarith) (by linarith) with
        h₀ | h₁ | h₂ | h₃
    · right; right; right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub] using h₀
    · right; right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub, sub_sub_cancel_left] using h₁
    · right; left
      apply (cut_neg _ _).mp
      simpa only [neg_sub, sub_sub_cancel_left] using h₂
    · exact .inr (.inr (.inr (.inr (.inr h₃))))

private theorem residual_bounds (x : ℝ) :
    0 ≤ x - 3*(⌊x/3⌋ : ℤ) ∧ x - 3*(⌊x/3⌋ : ℤ) ≤ 3 := by
  have h₁ := Int.floor_le (x/3)
  have h₂ := Int.lt_floor_add_one (x/3)
  constructor <;> linarith

theorem truncated_plane_coverage (p : Point) :
    (∃ i, cutAt i p) ∨ ∃ i upper, triangleAt i upper p := by
  let i := ⌊p.1/3⌋
  let j := ⌊p.2/3⌋
  let x := p.1 - 3*(i : ℝ)
  let y := p.2 - 3*(j : ℝ)
  have hx : 0 ≤ x ∧ x ≤ 3 := residual_bounds p.1
  have hy : 0 ≤ y ∧ y ≤ 3 := residual_bounds p.2
  rcases box_cover x y hx.1 hx.2 hy.1 hy.2 with h₀ | h₁ | h₂ | h₃ | h₄ | h₅
  · exact .inl ⟨(i,j), h₀⟩
  · left; refine ⟨(i+1,j), ?_⟩
    have he : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    simpa only [cutAt, he] using h₁
  · left; refine ⟨(i,j+1), ?_⟩
    have he : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    simpa only [cutAt, he] using h₂
  · left; refine ⟨(i+1,j+1), ?_⟩
    have he₁ : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    have he₂ : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    simpa only [cutAt, he₁, he₂] using h₃
  · exact .inr ⟨(i,j), false, h₄⟩
  · exact .inr ⟨(i,j), true, h₅⟩

theorem lower_triangle_in_hexagons (x y : ℝ) (h : lowerTriangle x y) :
    hex x y ∨ hex (x-3) y ∨ hex x (y-3) := by
  rcases h with ⟨hx,hy,hs⟩
  by_cases ha : 2*x+y ≤ 3
  · by_cases hb : x+2*y ≤ 3
    · left
      simp only [hex, abs_le]
      and_intros <;> linarith
    · right; right
      simp only [hex, abs_le]
      and_intros <;> linarith
  · by_cases hb : y ≤ x
    · right; left
      simp only [hex, abs_le]
      and_intros <;> linarith
    · right; right
      simp only [hex, abs_le]
      and_intros <;> linarith

theorem hex_plane_coverage (p : Point) : ∃ i, hexAt i p := by
  rcases truncated_plane_coverage p with ⟨i, hi⟩ | ⟨⟨i,j⟩, u, hu⟩
  · exact ⟨i, hi.1⟩
  · let x := p.1 - 3*(i : ℝ)
    let y := p.2 - 3*(j : ℝ)
    have hx : p.1 - 3*((i+1 : ℤ) : ℝ) = x-3 := by simp [x]; linarith
    have hy : p.2 - 3*((j+1 : ℤ) : ℝ) = y-3 := by simp [y]; linarith
    cases u
    · rcases lower_triangle_in_hexagons x y hu with h | h | h
      · exact ⟨(i,j), h⟩
      · exact ⟨(i+1,j), by simpa only [hexAt, hx] using h⟩
      · exact ⟨(i,j+1), by simpa only [hexAt, hy] using h⟩
    · rcases lower_triangle_in_hexagons (3-x) (3-y) hu with h | h | h
      · refine ⟨(i+1,j+1), ?_⟩
        have he := (hex_neg (x-3) (y-3)).mp (by simpa only [neg_sub] using h)
        simpa only [hexAt, hx, hy] using he
      · refine ⟨(i,j+1), ?_⟩
        have he := (hex_neg x (y-3)).mp (by simpa only [neg_sub, sub_sub_cancel_left] using h)
        simpa only [hexAt, hy] using he
      · refine ⟨(i+1,j), ?_⟩
        have he := (hex_neg (x-3) y).mp (by simpa only [neg_sub, sub_sub_cancel_left] using h)
        simpa only [hexAt, hx] using he

def latticeNeighbors (i j : Site) : Prop :=
  (j.1-i.1 = 1 ∧ j.2-i.2 = 0) ∨ (j.1-i.1 = -1 ∧ j.2-i.2 = 0) ∨
  (j.1-i.1 = 0 ∧ j.2-i.2 = 1) ∨ (j.1-i.1 = 0 ∧ j.2-i.2 = -1) ∨
  (j.1-i.1 = 1 ∧ j.2-i.2 = -1) ∨ (j.1-i.1 = -1 ∧ j.2-i.2 = 1)

theorem hex_coordinate_bounds {x y : ℝ} (h : hex x y) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 ∧ -2 ≤ x+y ∧ x+y ≤ 2 := by
  simp only [hex, abs_le] at h
  and_intros <;> linarith

theorem hex_intersection_neighbors {i j : Site} (hij : i ≠ j) {p : Point}
    (hi : hexAt i p) (hj : hexAt j p) : latticeNeighbors i j := by
  have h₁ := hex_coordinate_bounds hi
  have h₂ := hex_coordinate_bounds hj
  have hx : -4 ≤ 3*((j.1-i.1 : ℤ) : ℝ) ∧ 3*((j.1-i.1 : ℤ) : ℝ) ≤ 4 := by
    push_cast
    constructor <;> linarith
  have hy : -4 ≤ 3*((j.2-i.2 : ℤ) : ℝ) ∧ 3*((j.2-i.2 : ℤ) : ℝ) ≤ 4 := by
    push_cast
    constructor <;> linarith
  have hs : -4 ≤ 3*((j.1-i.1+(j.2-i.2) : ℤ) : ℝ) ∧
      3*((j.1-i.1+(j.2-i.2) : ℤ) : ℝ) ≤ 4 := by
    push_cast
    constructor <;> linarith
  have hx' : (-4 : ℤ) ≤ 3*(j.1-i.1) ∧ 3*(j.1-i.1) ≤ 4 := by exact_mod_cast hx
  have hy' : (-4 : ℤ) ≤ 3*(j.2-i.2) ∧ 3*(j.2-i.2) ≤ 4 := by exact_mod_cast hy
  have hs' : (-4 : ℤ) ≤ 3*(j.1-i.1+(j.2-i.2)) ∧ 3*(j.1-i.1+(j.2-i.2)) ≤ 4 := by
    exact_mod_cast hs
  have hn : j.1-i.1 ≠ 0 ∨ j.2-i.2 ≠ 0 := by
    by_contra! h
    exact hij (Prod.ext (by omega) (by omega))
  unfold latticeNeighbors
  omega

private theorem convex_band (m n a b : ℝ) :
    Convex ℝ {p : Point | a ≤ m*p.1+n*p.2 ∧ m*p.1+n*p.2 ≤ b} := by
  intro p hp q hq s t hs ht hst
  change _ ≤ _ ∧ _ ≤ _ at hp hq ⊢
  have he : m*(s • p + t • q).1+n*(s • p + t • q).2 =
      s*(m*p.1+n*p.2) + t*(m*q.1+n*q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he]
  constructor
  · calc a = s*a+t*a := by rw [← add_mul, hst, one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp.1 hs) (mul_le_mul_of_nonneg_left hq.1 ht)
  · calc _ ≤ s*b+t*b := add_le_add (mul_le_mul_of_nonneg_left hp.2 hs) (mul_le_mul_of_nonneg_left hq.2 ht)
         _ = b := by rw [← add_mul, hst, one_mul]

private theorem hex_convex (i : Site) : Convex ℝ {p | hexAt i p} := by
  let x : ℝ := 3*(i.1 : ℝ)
  let y : ℝ := 3*(i.2 : ℝ)
  convert ((convex_band 2 1 (2*x+y-3) (2*x+y+3)).inter
    (convex_band 1 2 (x+2*y-3) (x+2*y+3))).inter
      (convex_band 1 (-1) (x-y-3) (x-y+3)) using 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hexAt, hex, abs_le]
  change ((-3 ≤ 2*(p.1-x)+(p.2-y) ∧ _) ∧ _) ↔ _
  constructor <;> intro h <;> and_intros <;> linarith

private theorem cut_convex (i : Site) : Convex ℝ {p | cutAt i p} := by
  let x : ℝ := 3*(i.1 : ℝ)
  let y : ℝ := 3*(i.2 : ℝ)
  convert (((hex_convex i).inter (convex_band 1 0 (x-7/4) (x+7/4))).inter
    (convex_band 0 1 (y-7/4) (y+7/4))).inter (convex_band 1 1 (x+y-7/4) (x+y+7/4)) using 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cutAt, cutHex, abs_le, hexAt, hex, x, y]
  constructor <;> intro h <;> and_intros <;> linarith

def sharesSegment (a b : Set Point) : Prop :=
  ∃ p q : Point, p ≠ q ∧ segment ℝ p q ⊆ a ∩ b

private theorem shares_of_two_points {a b : Set Point} (ha : Convex ℝ a) (hb : Convex ℝ b)
    {p q : Point} (hp : p ∈ a ∩ b) (hq : q ∈ a ∩ b) (hne : p ≠ q) : sharesSegment a b :=
  ⟨p, q, hne, (ha.inter hb).segment_subset hp hq⟩

private theorem local_contact {dx dy : ℤ}
    (h : latticeNeighbors (0,0) (dx,dy)) :
    ∃ p q : Point, p ≠ q ∧ cutHex p.1 p.2 ∧ cutHex q.1 q.2 ∧
      cutHex (p.1-3*(dx : ℝ)) (p.2-3*(dy : ℝ)) ∧
      cutHex (q.1-3*(dx : ℝ)) (q.2-3*(dy : ℝ)) := by
  simp only [latticeNeighbors, sub_zero] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(3/2,0), (8/5,-1/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(-3/2,0), (-8/5,1/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(0,3/2), (-1/5,8/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(0,-3/2), (1/5,-8/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(3/2,-3/2), (8/5,-7/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(-3/2,3/2), (-8/5,7/5), by norm_num, by norm_num [cutHex, hex],
      by norm_num [cutHex, hex], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩

theorem cut_shared_segment (i j : Site) (hij : i ≠ j) :
    sharesSegment {p | cutAt i p} {p | cutAt j p} ↔ latticeNeighbors i j := by
  constructor
  · rintro ⟨p, q, _, h⟩
    have hp := h (left_mem_segment ℝ p q)
    exact hex_intersection_neighbors hij hp.1.1 hp.2.1
  · intro h
    obtain ⟨p,q,hne, hp,hq,hp',hq'⟩ := local_contact (dx := j.1-i.1) (dy := j.2-i.2)
      (by simpa only [latticeNeighbors, sub_zero] using h)
    let place (p : Point) : Point := (3*(i.1 : ℝ)+p.1, 3*(i.2 : ℝ)+p.2)
    have place_i (p : Point) : cutAt i (place p) ↔ cutHex p.1 p.2 := by
      simp only [cutAt, place, add_sub_cancel_left]
    have place_j (p : Point) : cutAt j (place p) ↔
        cutHex (p.1-3*((j.1-i.1 : ℤ) : ℝ)) (p.2-3*((j.2-i.2 : ℤ) : ℝ)) := by
      have hx : (place p).1-3*(j.1 : ℝ) = p.1-3*((j.1-i.1 : ℤ) : ℝ) := by
        simp only [place, Int.cast_sub]
        ring
      have hy : (place p).2-3*(j.2 : ℝ) = p.2-3*((j.2-i.2 : ℤ) : ℝ) := by
        simp only [place, Int.cast_sub]
        ring
      rw [cutAt, hx, hy]
    apply shares_of_two_points (cut_convex i) (cut_convex j) (p := place p) (q := place q)
    · exact ⟨(place_i _).mpr hp, (place_j _).mpr hp'⟩
    · exact ⟨(place_i _).mpr hq, (place_j _).mpr hq'⟩
    · intro he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      exact hne (Prod.ext (by dsimp [place] at hx; linarith) (by dsimp [place] at hy; linarith))

theorem hex_shared_segment (i j : Site) (hij : i ≠ j) :
    sharesSegment {p | hexAt i p} {p | hexAt j p} ↔ latticeNeighbors i j := by
  constructor
  · rintro ⟨p, q, _, h⟩
    have hp := h (left_mem_segment ℝ p q)
    exact hex_intersection_neighbors hij hp.1 hp.2
  · intro h
    obtain ⟨p, q, hne, hsegment⟩ := (cut_shared_segment i j hij).mpr h
    exact ⟨p, q, hne, fun z hz => ⟨(hsegment hz).1.1, (hsegment hz).2.1⟩⟩

private def triangleOffset (i j : Site) (upper : Bool) : Site :=
  if upper then (i.1+1-j.1,i.2+1-j.2) else (j.1-i.1,j.2-i.2)

private def isTriangleCorner (d : Site) : Prop :=
  d = (0,0) ∨ d = (1,0) ∨ d = (0,1)

def triangleNeighbors (i j : Site) (upper : Bool) : Prop :=
  isTriangleCorner (triangleOffset i j upper)

theorem triangleNeighbors_false (i j : Site) :
    triangleNeighbors i j false ↔ j = i ∨ j = i + (1,0) ∨ j = i + (0,1) := by
  simp only [triangleNeighbors, triangleOffset, Bool.false_eq_true, if_false, isTriangleCorner,
    Prod.eq_iff_fst_eq_snd_eq, Prod.fst_add, Prod.snd_add]
  omega

theorem triangleNeighbors_true (i j : Site) :
    triangleNeighbors i j true ↔ j = i + (1,1) ∨ j = i + (0,1) ∨ j = i + (1,0) := by
  simp only [triangleNeighbors, triangleOffset, if_true, isTriangleCorner,
    Prod.eq_iff_fst_eq_snd_eq, Prod.fst_add, Prod.snd_add]
  omega

private def chart (i : Site) (upper : Bool) (p : Point) : Point :=
  if upper then (3-(p.1-3*(i.1 : ℝ)),3-(p.2-3*(i.2 : ℝ)))
  else (p.1-3*(i.1 : ℝ),p.2-3*(i.2 : ℝ))

private def unchart (i : Site) (upper : Bool) (p : Point) : Point :=
  if upper then (3*(i.1 : ℝ)+3-p.1,3*(i.2 : ℝ)+3-p.2)
  else (p.1+3*(i.1 : ℝ),p.2+3*(i.2 : ℝ))

private theorem chart_inverse (i : Site) (upper : Bool) (p : Point) :
    chart i upper (unchart i upper p) = p := by
  cases upper
  · simp [chart, unchart]
  · simp only [chart, unchart, if_true]
    ext <;> ring

private theorem triangle_chart (i : Site) (upper : Bool) (p : Point) :
    triangleAt i upper p ↔ lowerTriangle (chart i upper p).1 (chart i upper p).2 := by
  cases upper <;> rfl

private theorem cut_chart (i j : Site) (upper : Bool) (p : Point) :
    cutAt j p ↔ cutHex ((chart i upper p).1-3*((triangleOffset i j upper).1 : ℝ))
      ((chart i upper p).2-3*((triangleOffset i j upper).2 : ℝ)) := by
  cases upper
  · have hx : (chart i false p).1-3*((triangleOffset i j false).1 : ℝ) =
        p.1-3*(j.1 : ℝ) := by
      simp only [chart, triangleOffset, Bool.false_eq_true, if_false, Int.cast_sub]
      ring
    have hy : (chart i false p).2-3*((triangleOffset i j false).2 : ℝ) =
        p.2-3*(j.2 : ℝ) := by
      simp only [chart, triangleOffset, Bool.false_eq_true, if_false, Int.cast_sub]
      ring
    rw [cutAt, hx, hy]
  · have hx : (chart i true p).1-3*((triangleOffset i j true).1 : ℝ) =
        -(p.1-3*(j.1 : ℝ)) := by
      simp only [chart, triangleOffset, if_true, Int.cast_sub, Int.cast_add, Int.cast_one]
      ring
    have hy : (chart i true p).2-3*((triangleOffset i j true).2 : ℝ) =
        -(p.2-3*(j.2 : ℝ)) := by
      simp only [chart, triangleOffset, if_true, Int.cast_sub, Int.cast_add, Int.cast_one]
      ring
    rw [cutAt, hx, hy, cut_neg]

private theorem triangle_convex (i : Site) (upper : Bool) :
    Convex ℝ {p | triangleAt i upper p} := by
  let x : ℝ := 3*(i.1 : ℝ)
  let y : ℝ := 3*(i.2 : ℝ)
  cases upper
  · convert ((convex_band 1 0 (x+1/2) (x+5/4)).inter
      (convex_band 0 1 (y+1/2) (y+5/4))).inter
        (convex_band 1 1 (x+y+7/4) (x+y+5/2)) using 1
    ext p
    simp only [triangleAt, Bool.false_eq_true, if_false, lowerTriangle,
      Set.mem_inter_iff, Set.mem_ofPred_eq, x, y]
    constructor <;> intro h <;> and_intros <;> linarith
  · convert ((convex_band 1 0 (x+7/4) (x+5/2)).inter
      (convex_band 0 1 (y+7/4) (y+5/2))).inter
        (convex_band 1 1 (x+y+7/2) (x+y+17/4)) using 1
    ext p
    simp only [triangleAt, if_true, upperTriangle, lowerTriangle,
      Set.mem_inter_iff, Set.mem_ofPred_eq, x, y]
    constructor <;> intro h <;> and_intros <;> linarith

private theorem lower_contact_only {d : Site} {x y : ℝ} (h : lowerTriangle x y)
    (hc : cutHex (x-3*(d.1 : ℝ)) (y-3*(d.2 : ℝ))) : isTriangleCorner d := by
  have hb := hex_coordinate_bounds hc.1
  unfold lowerTriangle at h
  have hx : (-2 : ℝ) ≤ 3*(d.1 : ℝ) ∧ 3*(d.1 : ℝ) ≤ 4 := by constructor <;> linarith
  have hy : (-2 : ℝ) ≤ 3*(d.2 : ℝ) ∧ 3*(d.2 : ℝ) ≤ 4 := by constructor <;> linarith
  have hs : 3*((d.1+d.2 : ℤ) : ℝ) ≤ 5 := by push_cast; linarith
  have hxi : (-2 : ℤ) ≤ 3*d.1 ∧ 3*d.1 ≤ 4 := by exact_mod_cast hx
  have hyi : (-2 : ℤ) ≤ 3*d.2 ∧ 3*d.2 ≤ 4 := by exact_mod_cast hy
  have hsi : 3*(d.1+d.2) ≤ (5 : ℤ) := by exact_mod_cast hs
  unfold isTriangleCorner
  rw [Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq, Prod.eq_iff_fst_eq_snd_eq]
  dsimp
  omega

private theorem lower_contact {d : Site} (h : isTriangleCorner d) :
    ∃ p q : Point, p ≠ q ∧ lowerTriangle p.1 p.2 ∧ lowerTriangle q.1 q.2 ∧
      cutHex (p.1-3*(d.1 : ℝ)) (p.2-3*(d.2 : ℝ)) ∧
      cutHex (q.1-3*(d.1 : ℝ)) (q.2-3*(d.2 : ℝ)) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨(5/4,1/2), (1/2,5/4), by norm_num, by norm_num [lowerTriangle],
      by norm_num [lowerTriangle], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(5/4,1/2), (5/4,5/4), by norm_num, by norm_num [lowerTriangle],
      by norm_num [lowerTriangle], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩
  · exact ⟨(1/2,5/4), (5/4,5/4), by norm_num, by norm_num [lowerTriangle],
      by norm_num [lowerTriangle], by norm_num [cutHex, hex], by norm_num [cutHex, hex]⟩

theorem triangle_shared_segment (i j : Site) (upper : Bool) :
    sharesSegment {p | triangleAt i upper p} {p | cutAt j p} ↔ triangleNeighbors i j upper := by
  constructor
  · rintro ⟨p,q,_,h⟩
    have hp := h (left_mem_segment ℝ p q)
    exact lower_contact_only ((triangle_chart i upper p).mp hp.1) ((cut_chart i j upper p).mp hp.2)
  · intro h
    obtain ⟨p,q,hne,hp,hq,hp',hq'⟩ := lower_contact h
    let place := unchart i upper
    have triangle_place (p : Point) : triangleAt i upper (place p) ↔ lowerTriangle p.1 p.2 := by
      rw [triangle_chart, show chart i upper (place p) = p from chart_inverse i upper p]
    have cut_place (p : Point) : cutAt j (place p) ↔
        cutHex (p.1-3*((triangleOffset i j upper).1 : ℝ))
          (p.2-3*((triangleOffset i j upper).2 : ℝ)) := by
      rw [cut_chart, show chart i upper (place p) = p from chart_inverse i upper p]
    apply shares_of_two_points (triangle_convex i upper) (cut_convex j) (p := place p) (q := place q)
    · exact ⟨(triangle_place _).mpr hp, (cut_place _).mpr hp'⟩
    · exact ⟨(triangle_place _).mpr hq, (cut_place _).mpr hq'⟩
    · intro he
      apply hne
      simpa only [place, chart_inverse] using congrArg (chart i upper) he

theorem triangle_disjoint {i j : Site} {u v : Bool} (hne : (i,u) ≠ (j,v)) :
    Disjoint {p | triangleAt i u p} {p | triangleAt j v p} := by
  rw [Set.disjoint_left]
  intro p hp hq
  have inside (i : Site) (u : Bool) (h : triangleAt i u p) :
      0 < p.1-3*(i.1 : ℝ) ∧ p.1-3*(i.1 : ℝ) < 3 ∧
      0 < p.2-3*(i.2 : ℝ) ∧ p.2-3*(i.2 : ℝ) < 3 := by
    cases u <;> simp [triangleAt, upperTriangle, lowerTriangle] at h <;>
      and_intros <;> linarith
  have hpi := inside i u hp
  have hpj := inside j v hq
  have eq₁ : i.1 = j.1 := by
    have hx : (-3 : ℝ) < 3*((i.1-j.1 : ℤ) : ℝ) ∧ 3*((i.1-j.1 : ℤ) : ℝ) < 3 := by
      push_cast
      constructor <;> linarith
    have hx' : (-3 : ℤ) < 3*(i.1-j.1) ∧ 3*(i.1-j.1) < 3 := by exact_mod_cast hx
    omega
  have eq₂ : i.2 = j.2 := by
    have hy : (-3 : ℝ) < 3*((i.2-j.2 : ℤ) : ℝ) ∧ 3*((i.2-j.2 : ℤ) : ℝ) < 3 := by
      push_cast
      constructor <;> linarith
    have hy' : (-3 : ℤ) < 3*(i.2-j.2) ∧ 3*(i.2-j.2) < 3 := by exact_mod_cast hy
    omega
  have e : i = j := Prod.ext eq₁ eq₂
  subst j
  cases u <;> cases v
  all_goals first | exact hne rfl | (simp [triangleAt, upperTriangle, lowerTriangle] at hp hq; linarith)

end MO407222.Geometry
end MO407222_Geometry
section MO407222_TileHex
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.HexTile

abbrev Pt := ℝ × ℝ

def hexV : Fin 6 → Pt := ![⟨1,1⟩, ⟨2,-1⟩, ⟨1,-2⟩, ⟨-1,-1⟩, ⟨-2,1⟩, ⟨-1,2⟩]

def hexPoly : Polygon Pt 6 := ⟨hexV⟩

lemma hexV_injective : Function.Injective hexV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hexV] <;> norm_num at h

private lemma collinear_det_zero {a b c : Pt} (h : Collinear ℝ ({a,b,c} : Set Pt)) :
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨ra, ha⟩ := hv a (by simp)
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  have ha1 : a.1 = ra * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst ha
  have ha2 : a.2 = ra * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd ha
  have hb1 : b.1 = rb * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hb
  have hb2 : b.2 = rb * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hb
  have hc1 : c.1 = rc * v.1 + p₀.1 := by
    simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hc
  have hc2 : c.2 = rc * v.2 + p₀.2 := by
    simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hc
  rw [show b.1 - a.1 = (rb-ra) * v.1 from by rw [hb1, ha1]; ring,
      show b.2 - a.2 = (rb-ra) * v.2 from by rw [hb2, ha2]; ring,
      show c.1 - a.1 = (rc-ra) * v.1 from by rw [hc1, ha1]; ring,
      show c.2 - a.2 = (rc-ra) * v.2 from by rw [hc2, ha2]; ring]
  ring

lemma hexV_genuine : ∀ i : Fin 6, ¬ Collinear ℝ
    ({hexV i, hexV (finRotate 6 i), hexV (finRotate 6 (finRotate 6 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [hexV] at this; norm_num at this)

def hexReg : Set Pt := {p | |2*p.1 + p.2| ≤ 3 ∧ |p.1 + 2*p.2| ≤ 3 ∧ |p.1 - p.2| ≤ 3}

def hexRegOpen : Set Pt := {p | |2*p.1 + p.2| < 3 ∧ |p.1 + 2*p.2| < 3 ∧ |p.1 - p.2| < 3}

theorem convex_band (m n a b : ℝ) : Convex ℝ {p : Pt | a ≤ m*p.1+n*p.2 ∧ m*p.1+n*p.2 ≤ b} := by
  intro p hp q hq s t hs ht hst
  change _ ≤ _ ∧ _ ≤ _ at hp hq ⊢
  have he : m*(s • p + t • q).1+n*(s • p + t • q).2 =
      s*(m*p.1+n*p.2) + t*(m*q.1+n*q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he]
  constructor
  · calc a = s*a+t*a := by rw [← add_mul, hst, one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp.1 hs) (mul_le_mul_of_nonneg_left hq.1 ht)
  · calc _ ≤ s*b+t*b := add_le_add (mul_le_mul_of_nonneg_left hp.2 hs) (mul_le_mul_of_nonneg_left hq.2 ht)
         _ = b := by rw [← add_mul, hst, one_mul]

theorem hexReg_convex : Convex ℝ hexReg := by
  have h1 := convex_band 2 1 (-3) 3
  have h2 := convex_band 1 2 (-3) 3
  have h3 := convex_band 1 (-1) (-3) 3
  have h : hexReg = ({p : Pt | -3 ≤ 2*p.1+1*p.2 ∧ 2*p.1+1*p.2 ≤ 3} ∩
      {p : Pt | -3 ≤ 1*p.1+2*p.2 ∧ 1*p.1+2*p.2 ≤ 3}) ∩
      {p : Pt | -3 ≤ 1*p.1+(-1)*p.2 ∧ 1*p.1+(-1)*p.2 ≤ 3} := by
    ext p
    simp only [hexReg, mem_inter_iff, mem_ofPred_eq, abs_le, one_mul, neg_one_mul,
      sub_eq_add_neg]
    tauto
  rw [h]
  exact (h1.inter h2).inter h3

theorem hexReg_closed : IsClosed hexReg := by
  have h : hexReg = ({p : Pt | |2*p.1+p.2| ≤ 3} ∩ {p : Pt | |p.1+2*p.2| ≤ 3}) ∩
      {p : Pt | |p.1-p.2| ≤ 3} := by
    ext p; simp only [hexReg, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [h]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

private lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

theorem hexReg_bounded : Bornology.IsBounded hexReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 3)).subset ?_
  intro p hp
  simp only [hexReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : |p.1| ≤ 2 := by
    have e : 3*p.1 = (2*p.1+p.2) + (p.1-p.2) := by ring
    have h3x : |3*p.1| ≤ 6 := by
      rw [e]
      calc |(2*p.1+p.2) + (p.1-p.2)| ≤ |2*p.1+p.2| + |p.1-p.2| := abs_add_le _ _
        _ ≤ 6 := by linarith
    have h3 : |3*p.1| = 3*|p.1| := by rw [abs_mul]; norm_num
    rw [h3] at h3x; linarith
  have hy : |p.2| ≤ 2 := by
    have e : 3*p.2 = (p.1+2*p.2) - (p.1-p.2) := by ring
    have h3y : |3*p.2| ≤ 6 := by
      rw [e]
      calc |(p.1+2*p.2) - (p.1-p.2)| ≤ |p.1+2*p.2| + |p.1-p.2| := abs_sub_le_add _ _
        _ ≤ 6 := by linarith
    have h3 : |3*p.2| = 3*|p.2| := by rw [abs_mul]; norm_num
    rw [h3] at h3y; linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma push_out {c : ℝ} (hc : 0 < c) {m n : ℝ} {S : Set Pt}
    (hS : S ⊆ {q : Pt | |m*q.1 + n*q.2| ≤ c}) {p : Pt} (hint : p ∈ interior S)
    {v : Pt} (hv : m*v.1 + n*v.2 = 1) (heq : |m*p.1 + n*p.2| = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  have hεpos : 0 < ε := hε
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → m*p.1 + n*p.2 = s*c → False := by
    intro s hs hLc
    have hsabs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    set q : Pt := (p.1 + s*δ*v.1, p.2 + s*δ*v.2) with hq
    have hmem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have e1 : q.1 - p.1 = s*δ*v.1 := by simp only [hq]; ring
      have e2 : q.2 - p.2 = s*δ*v.2 := by simp only [hq]; ring
      rw [e1, e2]
      refine max_lt ?_ ?_
      · have hh : |s * δ * v.1| = δ * |v.1| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
      · have hh : |s * δ * v.2| = δ * |v.2| := by
          rw [abs_mul, abs_mul, hsabs, abs_of_pos hδpos]; ring
        rw [hh]; nlinarith
    have hb : |m*q.1 + n*q.2| ≤ c := hS (interior_subset (hball hmem))
    have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + s*δ*(m*v.1 + n*v.2) := by
      simp only [hq]; ring
    rw [eL, hv, mul_one] at hb
    rw [hLc, show s*c + s*δ = s*(c+δ) by ring, abs_mul,
      abs_of_pos (by linarith : (0:ℝ) < c + δ), hsabs, one_mul] at hb
    linarith
  rcases abs_eq (le_of_lt hc) |>.1 heq with h | h
  · exact key 1 (Or.inl rfl) (by simpa using h)
  · exact key (-1) (Or.inr rfl) (by rw [h]; ring)

theorem hexReg_interior : interior hexReg = hexRegOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ hexReg := interior_subset hp
    simp only [hexReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out (c := 3) (m := 2) (n := 1) (by norm_num) (S := hexReg) ?_ hp
        (v := (1/2, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := 2) (by norm_num) (S := hexReg) ?_ hp
        (v := (0, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := -1) (by norm_num) (S := hexReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 3 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2.2
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 3 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h3 (not_lt.1 hlt)
        exact h'
  · intro p hp
    simp only [hexRegOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (3 - |2*p.1+p.2|) (min (3 - |p.1+2*p.2|) (3 - |p.1-p.2|)) with hδdef
    have hδ1 : 0 < 3 - |2*p.1+p.2| := by linarith
    have hδ2 : 0 < 3 - |p.1+2*p.2| := by linarith
    have hδ3 : 0 < 3 - |p.1-p.2| := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ 3 - |2*p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 3 - |p.1+2*p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 3 - |p.1-p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ hexReg := by
      intro q hq
      simp only [hexReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      refine ⟨?_, ?_, ?_⟩
      · have e : 2*q.1 + q.2 = (2*p.1+p.2) + (2*(q.1-p.1) + (q.2-p.2)) := by ring
        rw [e]
        calc |(2*p.1+p.2) + (2*(q.1-p.1) + (q.2-p.2))|
            ≤ |2*p.1+p.2| + |2*(q.1-p.1) + (q.2-p.2)| := abs_add_le _ _
          _ ≤ |2*p.1+p.2| + (2*|q.1-p.1| + |q.2-p.2|) := by
              have h2' : |2*(q.1-p.1) + (q.2-p.2)| ≤ 2*|q.1-p.1| + |q.2-p.2| := by
                refine (abs_add_le _ _).trans (le_of_eq ?_)
                rw [abs_mul]; norm_num
              linarith
          _ ≤ |2*p.1+p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 + 2*q.2 = (p.1+2*p.2) + ((q.1-p.1) + 2*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+2*p.2) + ((q.1-p.1) + 2*(q.2-p.2))|
            ≤ |p.1+2*p.2| + |(q.1-p.1) + 2*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+2*p.2| + (|q.1-p.1| + 2*|q.2-p.2|) := by
              have h2' : |(q.1-p.1) + 2*(q.2-p.2)| ≤ |q.1-p.1| + 2*|q.2-p.2| := by
                refine (abs_add_le _ _).trans (le_of_eq ?_)
                rw [abs_mul]; norm_num
              linarith
          _ ≤ |p.1+2*p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + ((q.1-p.1) - (q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + ((q.1-p.1) - (q.2-p.2))|
            ≤ |p.1-p.2| + |(q.1-p.1) - (q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + (|q.1-p.1| + |q.2-p.2|) := by
              have := abs_sub_le_add (q.1-p.1) (q.2-p.2); linarith
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 3 := by linarith
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds p (by linarith)) hsub)

theorem hexReg_frontier : frontier hexReg = hexReg \ hexRegOpen := by
  rw [frontier, hexReg_closed.closure_eq, hexReg_interior]

theorem hexReg_zero_mem_interior : (0 : Pt) ∈ interior hexReg := by
  rw [hexReg_interior]
  simp only [hexRegOpen, mem_ofPred_eq]
  norm_num

theorem hexReg_closure_interior : closure (interior hexReg) = hexReg := by
  rw [hexReg_convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, hexReg_zero_mem_interior⟩,
    hexReg_closed.closure_eq]

theorem windowBox_convex : Convex ℝ (windowBox 1 : Set Pt) := convex_Icc _ _

theorem windowBox_interior_nonempty : (interior (windowBox 1 : Set Pt)).Nonempty := by
  refine ⟨0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Metric.ball_mem_nhds (0 : Pt) one_pos) ?_)⟩
  intro p hp
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff] at hp
  have h1 := abs_lt.1 hp.1
  have h2 := abs_lt.1 hp.2
  simp only [windowBox, mem_Icc, Prod.le_def]
  norm_num
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem windowBox_bounded : Bornology.IsBounded (windowBox 1 : Set Pt) := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 2)).subset ?_
  intro p hp
  simp only [windowBox, mem_Icc, Prod.le_def] at hp
  norm_num at hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

theorem hexReg_closedDisk : Nonempty (hexReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := hexReg) (t := (windowBox 1 : Set Pt))
    hexReg_convex ⟨0, hexReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hexReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' hexReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [hexReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥hexReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ hexReg := by
    intro y
    have hy : (y : Pt) ∈ e '' hexReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  refine ⟨{ toFun := fun x => ⟨e x, hf x⟩
            invFun := fun y => ⟨e.symm y, hg y⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun y => Subtype.ext (by simp)
            continuous_toFun := Continuous.subtype_mk
              (e.continuous.comp continuous_subtype_val) hf
            continuous_invFun := Continuous.subtype_mk
              (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma finRotate_six : ∀ i : Fin 6, finRotate 6 i = i + 1 := by decide

lemma hexV_rot (i : Fin 6) : hexV (finRotate 6 i) = hexV (i + 1) := by rw [finRotate_six]

lemma mem_segment_iff (a b p : Pt) :
    p ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1, (1-t) • a + t • b = p := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module, h]⟩

lemma hexV_mem (i : Fin 6) : hexV i ∈ hexReg := by
  fin_cases i <;> simp only [hexV, hexReg, mem_ofPred_eq] <;> norm_num

lemma edge_subset_frontier (i : Fin 6) :
    segment ℝ (hexV i) (hexV (i + 1)) ⊆ hexReg \ hexRegOpen := by
  intro p hp
  refine ⟨hexReg_convex.segment_subset (hexV_mem i) (hexV_mem (i+1)) hp, ?_⟩
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  fin_cases i
  · have hx : p.1 = 1 + t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 1 - 2*t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show 2*p.1 + p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = 2 - t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -1 - t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 - p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = 1 - 2*t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -2 + t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 + 2*p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -1 - t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = -1 + 2*t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show 2*p.1 + p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -2 + t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 1 + t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 - p.2 = -3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen
  · have hx : p.1 = -1 + 2*t := by
      rw [← hpt]; simp [hexV]; ring
    have hy : p.2 = 2 - t := by
      rw [← hpt]; simp [hexV]; ring
    intro hopen
    simp only [hexRegOpen, mem_ofPred_eq] at hopen
    rw [show p.1 + 2*p.2 = 3 by rw [hx, hy]; ring] at hopen
    norm_num at hopen

lemma frontier_subset_edges :
    hexReg \ hexRegOpen ⊆ ⋃ i : Fin 6, segment ℝ (hexV i) (hexV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [hexReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [hexRegOpen, mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  have hcases : |2*p.1 + p.2| = 3 ∨ |p.1 + 2*p.2| = 3 ∨ |p.1 - p.2| = 3 := by
    by_contra h
    simp only [not_or] at h
    exact hnopen ⟨lt_of_le_of_ne h1 h.1, lt_of_le_of_ne h2 h.2.1,
      lt_of_le_of_ne h3 h.2.2⟩
  rcases hcases with hL1 | hL2 | hL3
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL1 with h | h
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 - 1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-1 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL2 with h | h
    · refine mem_iUnion.2 ⟨⟨5, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(p.1 + 1)/2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(1 - p.1)/2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL3 with h | h
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith
    · refine mem_iUnion.2 ⟨⟨4, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 + 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext <;> simp [hexV, smul_eq_mul] <;> linarith

theorem hexReg_boundary : frontier hexReg = hexPoly.boundary ℝ := by
  rw [hexReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, hexPoly,
      affineSegment_eq_segment, hexV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, hexPoly,
      affineSegment_eq_segment, hexV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact edge_subset_frontier i hi

def hexTile : Tile where
  sideCount := 6
  atLeastThree := by norm_num
  polygon := hexPoly
  distinctCorners := hexV_injective
  genuineCorners := hexV_genuine
  region := hexReg
  closedDisk := hexReg_closedDisk
  regularRegion := hexReg_closure_interior
  boundaryEq := hexReg_boundary

def dodecVq : Fin 12 → ℚ × ℚ :=
  ![(-5/4,-1/2), (-1/2,-5/4), (1/2,-7/4), (5/4,-7/4), (7/4,-5/4), (7/4,-1/2),
    (5/4,1/2), (1/2,5/4), (-1/2,7/4), (-5/4,7/4), (-7/4,5/4), (-7/4,1/2)]

def dodecV (i : Fin 12) : Pt := ((dodecVq i).1, (dodecVq i).2)

def dodecPoly : Polygon Pt 12 := ⟨dodecV⟩

lemma dodecVq_injective : Function.Injective dodecVq := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [dodecVq] <;> norm_num at h

lemma dodecV_injective : Function.Injective dodecV := by
  intro i j h
  have h1 : (dodecVq i).1 = (dodecVq j).1 := by
    have hh := congrArg Prod.fst h
    simp only [dodecV] at hh
    exact_mod_cast hh
  have h2 : (dodecVq i).2 = (dodecVq j).2 := by
    have hh := congrArg Prod.snd h
    simp only [dodecV] at hh
    exact_mod_cast hh
  exact dodecVq_injective (Prod.ext h1 h2)

lemma finRotate_twelve : ∀ i : Fin 12, finRotate 12 i = i + 1 := by decide

lemma dodecV_rot (i : Fin 12) : dodecV (finRotate 12 i) = dodecV (i + 1) := by
  rw [finRotate_twelve]

lemma dodecV_genuine : ∀ i : Fin 12, ¬ Collinear ℝ
    ({dodecV i, dodecV (finRotate 12 i), dodecV (finRotate 12 (finRotate 12 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [dodecV, dodecVq] at this; norm_num at this)

def dodecReg : Set Pt := {p | |2*p.1 + p.2| ≤ 3 ∧ |p.1 + 2*p.2| ≤ 3 ∧ |p.1 - p.2| ≤ 3 ∧
  |p.1| ≤ 7/4 ∧ |p.2| ≤ 7/4 ∧ |p.1 + p.2| ≤ 7/4}

def dodecOpen : Set Pt := {p | |2*p.1 + p.2| < 3 ∧ |p.1 + 2*p.2| < 3 ∧ |p.1 - p.2| < 3 ∧
  |p.1| < 7/4 ∧ |p.2| < 7/4 ∧ |p.1 + p.2| < 7/4}

theorem dodecReg_convex : Convex ℝ dodecReg := by
  intro p hp q hq s t hs ht hst
  simp only [dodecReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := hq
  have hsp : ∀ x : ℝ, s * |x| = |s * x| := by
    intro x; rw [abs_mul, abs_of_nonneg hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : 2*(s • p + t • q).1 + (s • p + t • q).2 = s*(2*p.1+p.2) + t*(2*q.1+q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(2*p.1+p.2) + t*(2*q.1+q.2)|
        ≤ |s*(2*p.1+p.2)| + |t*(2*q.1+q.2)| := abs_add_le _ _
      _ = s * |2*p.1+p.2| + t * |2*q.1+q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp1 hs
          · exact mul_le_mul_of_nonneg_left hq1 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 + 2*(s • p + t • q).2 = s*(p.1+2*p.2) + t*(q.1+2*q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1+2*p.2) + t*(q.1+2*q.2)|
        ≤ |s*(p.1+2*p.2)| + |t*(q.1+2*q.2)| := abs_add_le _ _
      _ = s * |p.1+2*p.2| + t * |q.1+2*q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp2 hs
          · exact mul_le_mul_of_nonneg_left hq2 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 - (s • p + t • q).2 = s*(p.1-p.2) + t*(q.1-q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1-p.2) + t*(q.1-q.2)|
        ≤ |s*(p.1-p.2)| + |t*(q.1-q.2)| := abs_add_le _ _
      _ = s * |p.1-p.2| + t * |q.1-q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * 3 + t * 3 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp3 hs
          · exact mul_le_mul_of_nonneg_left hq3 ht
      _ = 3 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 = s*(p.1) + t*(q.1) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [e]
    calc |s*(p.1) + t*(q.1)|
        ≤ |s*(p.1)| + |t*(q.1)| := abs_add_le _ _
      _ = s * |p.1| + t * |q.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp4 hs
          · exact mul_le_mul_of_nonneg_left hq4 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).2 = s*(p.2) + t*(q.2) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [e]
    calc |s*(p.2) + t*(q.2)|
        ≤ |s*(p.2)| + |t*(q.2)| := abs_add_le _ _
      _ = s * |p.2| + t * |q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp5 hs
          · exact mul_le_mul_of_nonneg_left hq5 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]
  · have e : (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]
    calc |s*(p.1+p.2) + t*(q.1+q.2)|
        ≤ |s*(p.1+p.2)| + |t*(q.1+q.2)| := abs_add_le _ _
      _ = s * |p.1+p.2| + t * |q.1+q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (7/4) + t * (7/4) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp6 hs
          · exact mul_le_mul_of_nonneg_left hq6 ht
      _ = 7/4 := by rw [← add_mul, hst, one_mul]

theorem dodecReg_closed : IsClosed dodecReg := by
  have hcont : Continuous fun p : Pt =>
      (|2*p.1+p.2|, |p.1+2*p.2|, |p.1-p.2|, |p.1|, |p.2|, |p.1+p.2|) := by fun_prop
  have h : dodecReg = (fun p : Pt =>
      (|2*p.1+p.2|, |p.1+2*p.2|, |p.1-p.2|, |p.1|, |p.2|, |p.1+p.2|)) ⁻¹'
      Set.Iic (3, 3, 3, 7/4, 7/4, 7/4) := by
    ext p
    simp only [dodecReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem dodecReg_bounded : Bornology.IsBounded dodecReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 7/4)).subset ?_
  intro p hp
  simp only [dodecReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨h4a, h4b⟩ := abs_le.1 h4
  obtain ⟨h5a, h5b⟩ := abs_le.1 h5
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma shift_bound {m n δ : ℝ} (hmn : |m| + |n| ≤ 3) {a b : ℝ}
    (ha : |a| < δ/3) (hb : |b| < δ/3) (hδ : 0 ≤ δ) : |m*a + n*b| ≤ δ := by
  have h1 : |m*a| ≤ |m| * (δ/3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt ha) (abs_nonneg m)
  have h2 : |n*b| ≤ |n| * (δ/3) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hb) (abs_nonneg n)
  calc |m*a + n*b| ≤ |m*a| + |n*b| := abs_add_le _ _
    _ ≤ |m| * (δ/3) + |n| * (δ/3) := add_le_add h1 h2
    _ = (|m|+|n|) * (δ/3) := by ring
    _ ≤ 3 * (δ/3) := by
        apply mul_le_mul_of_nonneg_right hmn; linarith
    _ = δ := by ring

theorem dodecReg_interior : interior dodecReg = dodecOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ dodecReg := interior_subset hp
    simp only [dodecReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out (c := 3) (m := 2) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1/2, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := 2) (by norm_num) (S := dodecReg) ?_ hp
        (v := (0, 1/2)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 3) (m := 1) (n := -1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq
        have h' : |(1:ℝ)*q.1 + (-1)*q.2| ≤ 3 := by
          rw [show (1:ℝ)*q.1 + (-1)*q.2 = q.1 - q.2 by ring]; exact hq.2.2.1
        exact h'
      · have h' : |(1:ℝ)*p.1 + (-1)*p.2| = 3 := by
          rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring]
          exact le_antisymm h3 (not_lt.1 hlt)
        exact h'
    · by_contra hlt
      refine push_out (c := 7/4) (m := 1) (n := 0) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.1
      · simpa using (le_antisymm h4 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 7/4) (m := 0) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (0, 1)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.2.1
      · simpa using (le_antisymm h5 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out (c := 7/4) (m := 1) (n := 1) (by norm_num) (S := dodecReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2.2.2.2
      · simpa using (le_antisymm h6 (not_lt.1 hlt))
  · intro p hp
    simp only [dodecOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    set δ : ℝ := min (3 - |2*p.1+p.2|) (min (3 - |p.1+2*p.2|)
      (min (3 - |p.1-p.2|) (min (7/4 - |p.1|) (min (7/4 - |p.2|) (7/4 - |p.1+p.2|)))))
      with hδdef
    have hδ1 : 0 < 3 - |2*p.1+p.2| := by linarith
    have hδ2 : 0 < 3 - |p.1+2*p.2| := by linarith
    have hδ3 : 0 < 3 - |p.1-p.2| := by linarith
    have hδ4 : 0 < 7/4 - |p.1| := by linarith
    have hδ5 : 0 < 7/4 - |p.2| := by linarith
    have hδ6 : 0 < 7/4 - |p.1+p.2| := by linarith
    have hδ : 0 < δ := by
      simp only [hδdef]
      exact lt_min hδ1 (lt_min hδ2 (lt_min hδ3 (lt_min hδ4 (lt_min hδ5 hδ6))))
    have hδA : δ ≤ 3 - |2*p.1+p.2| := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 3 - |p.1+2*p.2| := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 3 - |p.1-p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδD : δ ≤ 7/4 - |p.1| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hδE : δ ≤ 7/4 - |p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hδF : δ ≤ 7/4 - |p.1+p.2| := by
      simp only [hδdef]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    have hsub : Metric.ball p (δ/3) ⊆ dodecReg := by
      intro q hq
      simp only [dodecReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      have s21 : |2*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s12 : |1*(q.1-p.1) + 2*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s1m1 : |1*(q.1-p.1) + (-1)*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s10 : |1*(q.1-p.1) + 0*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s01 : |0*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      have s11 : |1*(q.1-p.1) + 1*(q.2-p.2)| ≤ δ := shift_bound (by norm_num) hd1 hd2 hδ.le
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e : 2*q.1 + q.2 = (2*p.1+p.2) + (2*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |(2*p.1+p.2) + (2*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |2*p.1+p.2| + |2*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |2*p.1+p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 + 2*q.2 = (p.1+2*p.2) + (1*(q.1-p.1) + 2*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+2*p.2) + (1*(q.1-p.1) + 2*(q.2-p.2))|
            ≤ |p.1+2*p.2| + |1*(q.1-p.1) + 2*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+2*p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 - q.2 = (p.1-p.2) + (1*(q.1-p.1) + (-1)*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1-p.2) + (1*(q.1-p.1) + (-1)*(q.2-p.2))|
            ≤ |p.1-p.2| + |1*(q.1-p.1) + (-1)*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1-p.2| + δ := by linarith
          _ ≤ 3 := by linarith
      · have e : q.1 = p.1 + (1*(q.1-p.1) + 0*(q.2-p.2)) := by ring
        rw [e]
        calc |p.1 + (1*(q.1-p.1) + 0*(q.2-p.2))|
            ≤ |p.1| + |1*(q.1-p.1) + 0*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1| + δ := by linarith
          _ ≤ 7/4 := by linarith
      · have e : q.2 = p.2 + (0*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |p.2 + (0*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |p.2| + |0*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.2| + δ := by linarith
          _ ≤ 7/4 := by linarith
      · have e : q.1 + q.2 = (p.1+p.2) + (1*(q.1-p.1) + 1*(q.2-p.2)) := by ring
        rw [e]
        calc |(p.1+p.2) + (1*(q.1-p.1) + 1*(q.2-p.2))|
            ≤ |p.1+p.2| + |1*(q.1-p.1) + 1*(q.2-p.2)| := abs_add_le _ _
          _ ≤ |p.1+p.2| + δ := by linarith
          _ ≤ 7/4 := by linarith
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds p (by linarith)) hsub)

theorem dodecReg_frontier : frontier dodecReg = dodecReg \ dodecOpen := by
  rw [frontier, dodecReg_closed.closure_eq, dodecReg_interior]

theorem dodecReg_zero_mem_interior : (0 : Pt) ∈ interior dodecReg := by
  rw [dodecReg_interior]
  simp only [dodecOpen, mem_ofPred_eq]
  norm_num

theorem dodecReg_closure_interior : closure (interior dodecReg) = dodecReg := by
  rw [dodecReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨0, dodecReg_zero_mem_interior⟩, dodecReg_closed.closure_eq]

theorem dodecReg_closedDisk : Nonempty (dodecReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := dodecReg) (t := (windowBox 1 : Set Pt))
    dodecReg_convex ⟨0, dodecReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr dodecReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' dodecReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [dodecReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥dodecReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ dodecReg := by
    intro y
    have hy : (y : Pt) ∈ e '' dodecReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

private lemma affine_const_on_seg {m n c : ℝ} {a b : Pt}
    (ha : m*a.1 + n*a.2 = c) (hb : m*b.1 + n*b.2 = c) :
    ∀ p ∈ segment ℝ a b, m*p.1 + n*p.2 = c := by
  intro p hp
  rw [mem_segment_iff] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  rw [← hpt]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e : m*((1-t)*a.1 + t*b.1) + n*((1-t)*a.2 + t*b.2)
      = (1-t)*(m*a.1 + n*a.2) + t*(m*b.1 + n*b.2) := by ring
  rw [e, ha, hb]; ring

lemma dodecV_mem (i : Fin 12) : dodecV i ∈ dodecReg := by
  fin_cases i <;> simp [dodecV, dodecVq, dodecReg] <;> norm_num

lemma dodec_edge_subset_frontier (i : Fin 12) :
    segment ℝ (dodecV i) (dodecV (i + 1)) ⊆ dodecReg \ dodecOpen := by
  fin_cases i
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 0) (dodecV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := -7/4)
      (a := dodecV 0) (b := dodecV (0+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.2
    have hE : p.1 + p.2 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 1) (dodecV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 2) (c := -3)
      (a := dodecV 1) (b := dodecV (1+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.1 + 2*p.2 = -3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 2) (dodecV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := -7/4)
      (a := dodecV 2) (b := dodecV (2+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.1
    have hE : p.2 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 3) (dodecV_mem (3+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := -1) (c := 3)
      (a := dodecV 3) (b := dodecV (3+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.1
    have hE : p.1 - p.2 = 3 := by
      have h := hL p hp
      rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring] at h
      exact h
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 4) (dodecV_mem (4+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 7/4)
      (a := dodecV 4) (b := dodecV (4+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.1
    have hE : p.1 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 5) (dodecV_mem (5+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 2) (n := 1) (c := 3)
      (a := dodecV 5) (b := dodecV (5+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : 2*p.1 + p.2 = 3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 6) (dodecV_mem (6+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 7/4)
      (a := dodecV 6) (b := dodecV (6+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.2
    have hE : p.1 + p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 7) (dodecV_mem (7+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 2) (c := 3)
      (a := dodecV 7) (b := dodecV (7+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.1 + 2*p.2 = 3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 8) (dodecV_mem (8+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 7/4)
      (a := dodecV 8) (b := dodecV (8+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.2.1
    have hE : p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 9) (dodecV_mem (9+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := -1) (c := -3)
      (a := dodecV 9) (b := dodecV (9+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.1
    have hE : p.1 - p.2 = -3 := by
      have h := hL p hp
      rw [show (1:ℝ)*p.1 + (-1)*p.2 = p.1 - p.2 by ring] at h
      exact h
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 10) (dodecV_mem (10+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := -7/4)
      (a := dodecV 10) (b := dodecV (10+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2.2.1
    have hE : p.1 = -7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨dodecReg_convex.segment_subset (dodecV_mem 11) (dodecV_mem (11+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 2) (n := 1) (c := -3)
      (a := dodecV 11) (b := dodecV (11+1))
      (by simp [dodecV, dodecVq]; try norm_num) (by simp [dodecV, dodecVq]; try norm_num)
    intro hopen
    simp only [dodecOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : 2*p.1 + p.2 = -3 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma dodec_frontier_subset_edges :
    dodecReg \ dodecOpen ⊆ ⋃ i : Fin 12, segment ℝ (dodecV i) (dodecV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [dodecReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp only [dodecOpen, mem_ofPred_eq] at hnopen
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  obtain ⟨h3a, h3b⟩ := abs_le.1 h3
  obtain ⟨h4a, h4b⟩ := abs_le.1 h4
  obtain ⟨h5a, h5b⟩ := abs_le.1 h5
  obtain ⟨h6a, h6b⟩ := abs_le.1 h6
  have hcases : |2*p.1 + p.2| = 3 ∨ |p.1 + 2*p.2| = 3 ∨ |p.1 - p.2| = 3 ∨
      |p.1| = 7/4 ∨ |p.2| = 7/4 ∨ |p.1 + p.2| = 7/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2.1,
      lt_of_le_of_ne h3 hh.2.2.1, lt_of_le_of_ne h4 hh.2.2.2.1,
      lt_of_le_of_ne h5 hh.2.2.2.2.1, lt_of_le_of_ne h6 hh.2.2.2.2.2⟩
  rcases hcases with hL1 | hL2 | hL3 | hL4 | hL5 | hL6
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL1 with h | h
    · refine mem_iUnion.2 ⟨⟨5, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-2*p.1 + 7/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨11, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2*p.1 + 7/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL2 with h | h
    · refine mem_iUnion.2 ⟨⟨7, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-p.1 + 1/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨p.1 + 1/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 3)).1 hL3 with h | h
    · refine mem_iUnion.2 ⟨⟨3, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨2*p.1 - 5/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨9, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨-2*p.1 - 5/2, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL4 with h | h
    · refine mem_iUnion.2 ⟨⟨4, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.2 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨10, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.2 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL5 with h | h
    · refine mem_iUnion.2 ⟨⟨8, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.1 - 2/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.1 - 2/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/4)).1 hL6 with h | h
    · refine mem_iUnion.2 ⟨⟨6, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(-4/3)*p.1 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith
    · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
      rw [mem_segment_iff]
      refine ⟨(4/3)*p.1 + 5/3, ?_, ?_⟩
      · constructor <;> linarith
      · ext <;> simp [dodecV, dodecVq] <;> linarith

theorem dodecReg_boundary : frontier dodecReg = dodecPoly.boundary ℝ := by
  rw [dodecReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := dodec_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, dodecPoly,
      affineSegment_eq_segment, dodecV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, dodecPoly,
      affineSegment_eq_segment, dodecV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact dodec_edge_subset_frontier i hi

def dodecTile : Tile where
  sideCount := 12
  atLeastThree := by norm_num
  polygon := dodecPoly
  distinctCorners := dodecV_injective
  genuineCorners := dodecV_genuine
  region := dodecReg
  closedDisk := dodecReg_closedDisk
  regularRegion := dodecReg_closure_interior
  boundaryEq := dodecReg_boundary

private lemma push_out_le {c m n : ℝ} {S : Set Pt}
    (hS : S ⊆ {q : Pt | m*q.1 + n*q.2 ≤ c}) {p : Pt} (hint : p ∈ interior S)
    {v : Pt} (hv : 0 < m*v.1 + n*v.2) (heq : m*p.1 + n*p.2 = c) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  set K : ℝ := |v.1| + |v.2| + 1 with hK
  have hKpos : 0 < K := by have a := abs_nonneg v.1; have b := abs_nonneg v.2; simp only [hK]; linarith
  have hvK1 : |v.1| ≤ K := by simp only [hK]; linarith [abs_nonneg v.2]
  have hvK2 : |v.2| ≤ K := by simp only [hK]; linarith [abs_nonneg v.1]
  set δ : ℝ := ε / (2*K) with hδ
  have hδpos : 0 < δ := by simp only [hδ]; positivity
  have hδK : δ * K = ε/2 := by simp only [hδ]; field_simp
  set q : Pt := (p.1 + δ*v.1, p.2 + δ*v.2) with hq
  have hmem : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have e1 : q.1 - p.1 = δ*v.1 := by simp only [hq]; ring
    have e2 : q.2 - p.2 = δ*v.2 := by simp only [hq]; ring
    rw [e1, e2]
    refine max_lt ?_ ?_
    · have hh : |δ * v.1| = δ * |v.1| := by rw [abs_mul, abs_of_pos hδpos]
      rw [hh]; nlinarith
    · have hh : |δ * v.2| = δ * |v.2| := by rw [abs_mul, abs_of_pos hδpos]
      rw [hh]; nlinarith
  have hb : m*q.1 + n*q.2 ≤ c := hS (interior_subset (hball hmem))
  have eL : m*q.1 + n*q.2 = (m*p.1 + n*p.2) + δ*(m*v.1 + n*v.2) := by
    simp only [hq]; ring
  rw [eL, heq] at hb
  have : 0 < δ*(m*v.1 + n*v.2) := by nlinarith
  linarith

noncomputable def triV : Fin 3 → Pt := ![⟨5/4,1/2⟩, ⟨5/4,5/4⟩, ⟨1/2,5/4⟩]

noncomputable def triPoly : Polygon Pt 3 := ⟨triV⟩

lemma triV_injective : Function.Injective triV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [triV] <;> norm_num at h

lemma triV_genuine : ∀ i : Fin 3, ¬ Collinear ℝ
    ({triV i, triV (finRotate 3 i), triV (finRotate 3 (finRotate 3 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [triV] at this; norm_num at this)

def triReg : Set Pt := {p | p.1 ≤ 5/4 ∧ p.2 ≤ 5/4 ∧ 7/4 ≤ p.1 + p.2}

def triOpen : Set Pt := {p | p.1 < 5/4 ∧ p.2 < 5/4 ∧ 7/4 < p.1 + p.2}

theorem triReg_convex : Convex ℝ triReg := by
  intro p hp q hq s t hs ht hst
  simp only [triReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have e1 : (s • p + t • q).1 = s*p.1 + t*q.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have e2 : (s • p + t • q).2 = s*p.2 + t*q.2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [show (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) by
      rw [e1, e2]; ring]
    nlinarith

theorem triReg_closed : IsClosed triReg := by
  have hcont : Continuous fun p : Pt => (p.1, p.2, -(p.1 + p.2)) := by fun_prop
  have h : triReg = (fun p : Pt => (p.1, p.2, -(p.1 + p.2))) ⁻¹' Set.Iic (5/4, 5/4, -7/4) := by
    ext p
    simp only [triReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
    constructor <;> intro hp <;> refine ⟨hp.1, hp.2.1, ?_⟩ <;> linarith [hp.2.2]
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem triReg_bounded : Bornology.IsBounded triReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 2)).subset ?_
  intro p hp
  simp only [triReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : 1/2 ≤ p.1 := by linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem triReg_interior : interior triReg = triOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ triReg := interior_subset hp
    simp only [triReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out_le (c := 5/4) (m := 1) (n := 0) (S := triReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.1
      · simpa using (le_antisymm h1 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out_le (c := 5/4) (m := 0) (n := 1) (S := triReg) ?_ hp
        (v := (0, 1)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.1
      · simpa using (le_antisymm h2 (not_lt.1 hlt))
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := -1) (n := -1) (S := triReg) ?_ hp
        (v := (-1, 0)) (by norm_num) ?_
      · intro q hq
        have h := hq.2.2
        simpa using (show -1*q.1 + -1*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.1 + p.2 := le_antisymm h3 (not_lt.1 hlt)
        simpa using (show -1*p.1 + -1*p.2 = (-7/4 : ℝ) by linarith)
  · intro p hp
    simp only [triOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (5/4 - p.1) (min (5/4 - p.2) (p.1 + p.2 - 7/4)) with hδdef
    have hδ1 : 0 < 5/4 - p.1 := by linarith
    have hδ2 : 0 < 5/4 - p.2 := by linarith
    have hδ3 : 0 < p.1 + p.2 - 7/4 := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ 5/4 - p.1 := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ 5/4 - p.2 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ p.1 + p.2 - 7/4 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ triReg := by
      intro q hq
      simp only [triReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      obtain ⟨hd1a, hd1b⟩ := abs_lt.1 hd1
      obtain ⟨hd2a, hd2b⟩ := abs_lt.1 hd2
      have e1 : q.1 = p.1 + (q.1 - p.1) := by ring
      have e2 : q.2 = p.2 + (q.2 - p.2) := by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [show q.1 + q.2 = (p.1 + p.2) + ((q.1 - p.1) + (q.2 - p.2)) by ring]
        linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

theorem triReg_frontier : frontier triReg = triReg \ triOpen := by
  rw [frontier, triReg_closed.closure_eq, triReg_interior]

theorem triReg_zero_mem_interior : (⟨1,1⟩ : Pt) ∈ interior triReg := by
  rw [triReg_interior]
  simp only [triOpen, mem_ofPred_eq]
  norm_num

theorem triReg_closure_interior : closure (interior triReg) = triReg := by
  rw [triReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨⟨1,1⟩, triReg_zero_mem_interior⟩, triReg_closed.closure_eq]

theorem triReg_closedDisk : Nonempty (triReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := triReg) (t := (windowBox 1 : Set Pt))
    triReg_convex ⟨⟨1,1⟩, triReg_zero_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr triReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' triReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [triReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥triReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ triReg := by
    intro y
    have hy : (y : Pt) ∈ e '' triReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma finRotate_three : ∀ i : Fin 3, finRotate 3 i = i + 1 := by decide

lemma triV_rot (i : Fin 3) : triV (finRotate 3 i) = triV (i + 1) := by rw [finRotate_three]

lemma triV_mem (i : Fin 3) : triV i ∈ triReg := by
  fin_cases i <;> simp [triV, triReg] <;> norm_num

lemma tri_edge_subset_frontier (i : Fin 3) :
    segment ℝ (triV i) (triV (i + 1)) ⊆ triReg \ triOpen := by
  fin_cases i
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 0) (triV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 5/4)
      (a := triV 0) (b := triV (0+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : p.1 = 5/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 1) (triV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 5/4)
      (a := triV 1) (b := triV (1+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.2 = 5/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨triReg_convex.segment_subset (triV_mem 2) (triV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 7/4)
      (a := triV 2) (b := triV (2+1))
      (by simp [triV]; try norm_num) (by simp [triV]; try norm_num)
    intro hopen
    simp only [triOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2
    have hE : p.1 + p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma tri_frontier_subset_edges :
    triReg \ triOpen ⊆ ⋃ i : Fin 3, segment ℝ (triV i) (triV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [triReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [triOpen, mem_ofPred_eq] at hnopen
  have hcases : p.1 = 5/4 ∨ p.2 = 5/4 ∨ p.1 + p.2 = 7/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 hh.1, lt_of_le_of_ne h2 hh.2.1,
      lt_of_le_of_ne h3 (Ne.symm hh.2.2)⟩
  rcases hcases with hc | hc | hc
  · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.2 - 2/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(5 - 4*p.1)/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.1 - 2/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [triV] <;> linarith

theorem triReg_boundary : frontier triReg = triPoly.boundary ℝ := by
  rw [triReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := tri_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, triPoly,
      affineSegment_eq_segment, triV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, triPoly,
      affineSegment_eq_segment, triV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact tri_edge_subset_frontier i hi

noncomputable def triTile : Tile where
  sideCount := 3
  atLeastThree := by norm_num
  polygon := triPoly
  distinctCorners := triV_injective
  genuineCorners := triV_genuine
  region := triReg
  closedDisk := triReg_closedDisk
  regularRegion := triReg_closure_interior
  boundaryEq := triReg_boundary

noncomputable def utriV : Fin 3 → Pt := ![⟨7/4,7/4⟩, ⟨7/4,5/2⟩, ⟨5/2,7/4⟩]

noncomputable def utriPoly : Polygon Pt 3 := ⟨utriV⟩

lemma utriV_injective : Function.Injective utriV := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [utriV] <;> norm_num at h

lemma utriV_genuine : ∀ i : Fin 3, ¬ Collinear ℝ
    ({utriV i, utriV (finRotate 3 i), utriV (finRotate 3 (finRotate 3 i))} : Set Pt) := by
  intro i
  fin_cases i <;>
    (intro h; have := collinear_det_zero h; simp [utriV] at this; norm_num at this)

def utriReg : Set Pt := {p | 7/4 ≤ p.1 ∧ 7/4 ≤ p.2 ∧ p.1 + p.2 ≤ 17/4}

def utriOpen : Set Pt := {p | 7/4 < p.1 ∧ 7/4 < p.2 ∧ p.1 + p.2 < 17/4}

theorem utriReg_convex : Convex ℝ utriReg := by
  intro p hp q hq s t hs ht hst
  simp only [utriReg, mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have e1 : (s • p + t • q).1 = s*p.1 + t*q.1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have e2 : (s • p + t • q).2 = s*p.2 + t*q.2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [show (s • p + t • q).1 + (s • p + t • q).2 = s*(p.1+p.2) + t*(q.1+q.2) by
      rw [e1, e2]; ring]
    nlinarith

theorem utriReg_closed : IsClosed utriReg := by
  have hcont : Continuous fun p : Pt => (-p.1, -p.2, p.1 + p.2) := by fun_prop
  have h : utriReg = (fun p : Pt => (-p.1, -p.2, p.1 + p.2)) ⁻¹' Set.Iic (-7/4, -7/4, 17/4) := by
    ext p
    simp only [utriReg, mem_ofPred_eq, mem_preimage, mem_Iic, Prod.le_def]
    constructor
    · intro hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
    · intro hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
  rw [h]
  exact isClosed_Iic.preimage hcont

theorem utriReg_bounded : Bornology.IsBounded utriReg := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 5/2)).subset ?_
  intro p hp
  simp only [utriReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hx : p.1 ≤ 5/2 := by linarith
  have hy : p.2 ≤ 5/2 := by linarith
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem utriReg_interior : interior utriReg = utriOpen := by
  apply Subset.antisymm
  · intro p hp
    have hpR : p ∈ utriReg := interior_subset hp
    simp only [utriReg, mem_ofPred_eq] at hpR
    obtain ⟨h1, h2, h3⟩ := hpR
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := -1) (n := 0) (S := utriReg) ?_ hp
        (v := (-1, 0)) (by norm_num) ?_
      · intro q hq
        have h := hq.1
        simpa using (show -1*q.1 + 0*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.1 := le_antisymm h1 (not_lt.1 hlt)
        simpa using (show -1*p.1 + 0*p.2 = (-7/4 : ℝ) by linarith)
    · by_contra hlt
      refine push_out_le (c := -7/4) (m := 0) (n := -1) (S := utriReg) ?_ hp
        (v := (0, -1)) (by norm_num) ?_
      · intro q hq
        have h := hq.2.1
        simpa using (show 0*q.1 + -1*q.2 ≤ (-7/4 : ℝ) by linarith)
      · have h4 : 7/4 = p.2 := le_antisymm h2 (not_lt.1 hlt)
        simpa using (show 0*p.1 + -1*p.2 = (-7/4 : ℝ) by linarith)
    · by_contra hlt
      refine push_out_le (c := 17/4) (m := 1) (n := 1) (S := utriReg) ?_ hp
        (v := (1, 0)) (by norm_num) ?_
      · intro q hq; simpa using hq.2.2
      · simpa using (le_antisymm h3 (not_lt.1 hlt))
  · intro p hp
    simp only [utriOpen, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    set δ : ℝ := min (p.1 - 7/4) (min (p.2 - 7/4) (17/4 - (p.1 + p.2))) with hδdef
    have hδ1 : 0 < p.1 - 7/4 := by linarith
    have hδ2 : 0 < p.2 - 7/4 := by linarith
    have hδ3 : 0 < 17/4 - (p.1 + p.2) := by linarith
    have hδ : 0 < δ := by simp only [hδdef]; exact lt_min hδ1 (lt_min hδ2 hδ3)
    have hδA : δ ≤ p.1 - 7/4 := by simp only [hδdef]; exact min_le_left _ _
    have hδB : δ ≤ p.2 - 7/4 := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC : δ ≤ 17/4 - (p.1 + p.2) := by
      simp only [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Metric.ball p (δ/3) ⊆ utriReg := by
      intro q hq
      simp only [utriReg, mem_ofPred_eq]
      have hd : max |q.1 - p.1| |q.2 - p.2| < δ/3 := by
        simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq
      have hd1 : |q.1 - p.1| < δ/3 := lt_of_le_of_lt (le_max_left _ _) hd
      have hd2 : |q.2 - p.2| < δ/3 := lt_of_le_of_lt (le_max_right _ _) hd
      obtain ⟨hd1a, hd1b⟩ := abs_lt.1 hd1
      obtain ⟨hd2a, hd2b⟩ := abs_lt.1 hd2
      have e1 : q.1 = p.1 + (q.1 - p.1) := by ring
      have e2 : q.2 = p.2 + (q.2 - p.2) := by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [show q.1 + q.2 = (p.1 + p.2) + ((q.1 - p.1) + (q.2 - p.2)) by ring]
        linarith
    have hball_nhds : Metric.ball p (δ/3) ∈ nhds p := Metric.ball_mem_nhds p (by linarith)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hball_nhds hsub)

theorem utriReg_frontier : frontier utriReg = utriReg \ utriOpen := by
  rw [frontier, utriReg_closed.closure_eq, utriReg_interior]

theorem utriReg_point_mem_interior : (⟨2,2⟩ : Pt) ∈ interior utriReg := by
  rw [utriReg_interior]
  simp only [utriOpen, mem_ofPred_eq]
  norm_num

theorem utriReg_closure_interior : closure (interior utriReg) = utriReg := by
  rw [utriReg_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨⟨2,2⟩, utriReg_point_mem_interior⟩, utriReg_closed.closure_eq]

theorem utriReg_closedDisk : Nonempty (utriReg ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := utriReg) (t := (windowBox 1 : Set Pt))
    utriReg_convex ⟨⟨2,2⟩, utriReg_point_mem_interior⟩
    ((NormedSpace.isVonNBounded_iff ℝ).mpr utriReg_bounded)
    windowBox_convex windowBox_interior_nonempty
    ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' utriReg = (windowBox 1 : Set Pt) := by
    have h := h2
    simp only [windowBox] at h ⊢
    rwa [utriReg_closed.closure_eq, isClosed_Icc.closure_eq] at h
  have hf : ∀ x : ↥utriReg, e (x : Pt) ∈ (windowBox 1 : Set Pt) := by
    intro x
    rw [← himg]
    exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm (y : Pt) ∈ utriReg := by
    intro y
    have hy : (y : Pt) ∈ e '' utriReg := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]
    simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x, hf x⟩
           invFun := fun y => ⟨e.symm y, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk
             (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk
             (e.symm.continuous.comp continuous_subtype_val) hg }⟩

lemma utriV_rot (i : Fin 3) : utriV (finRotate 3 i) = utriV (i + 1) := by rw [finRotate_three]

lemma utriV_mem (i : Fin 3) : utriV i ∈ utriReg := by
  fin_cases i <;> simp [utriV, utriReg] <;> norm_num

lemma utri_edge_subset_frontier (i : Fin 3) :
    segment ℝ (utriV i) (utriV (i + 1)) ⊆ utriReg \ utriOpen := by
  fin_cases i
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 0) (utriV_mem (0+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 0) (c := 7/4)
      (a := utriV 0) (b := utriV (0+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.1
    have hE : p.1 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 1) (utriV_mem (1+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 1) (n := 1) (c := 17/4)
      (a := utriV 1) (b := utriV (1+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.2
    have hE : p.1 + p.2 = 17/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt
  · intro p hp
    refine ⟨utriReg_convex.segment_subset (utriV_mem 2) (utriV_mem (2+1)) hp, ?_⟩
    have hL := affine_const_on_seg (m := 0) (n := 1) (c := 7/4)
      (a := utriV 2) (b := utriV (2+1))
      (by simp [utriV]; try norm_num) (by simp [utriV]; try norm_num)
    intro hopen
    simp only [utriOpen, mem_ofPred_eq] at hopen
    have hlt := hopen.2.1
    have hE : p.2 = 7/4 := by simpa using hL p hp
    rw [hE] at hlt
    norm_num at hlt

lemma utri_frontier_subset_edges :
    utriReg \ utriOpen ⊆ ⋃ i : Fin 3, segment ℝ (utriV i) (utriV (i + 1)) := by
  rintro p ⟨hp, hnopen⟩
  simp only [utriReg, mem_ofPred_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [utriOpen, mem_ofPred_eq] at hnopen
  have hcases : p.1 = 7/4 ∨ p.2 = 7/4 ∨ p.1 + p.2 = 17/4 := by
    by_contra hh
    simp only [not_or] at hh
    exact hnopen ⟨lt_of_le_of_ne h1 (Ne.symm hh.1), lt_of_le_of_ne h2 (Ne.symm hh.2.1),
      lt_of_le_of_ne h3 hh.2.2⟩
  rcases hcases with hc | hc | hc
  · refine mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.2 - 7/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨2, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(10 - 4*p.1)/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith
  · refine mem_iUnion.2 ⟨⟨1, by norm_num⟩, ?_⟩
    rw [mem_segment_iff]
    refine ⟨(4/3)*p.1 - 7/3, ?_, ?_⟩
    · constructor <;> linarith
    · ext <;> simp [utriV] <;> linarith

theorem utriReg_boundary : frontier utriReg = utriPoly.boundary ℝ := by
  rw [utriReg_frontier]
  apply Subset.antisymm
  · intro p hp
    have h := utri_frontier_subset_edges hp
    simpa only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, utriPoly,
      affineSegment_eq_segment, utriV_rot] using h
  · intro p hp
    simp only [mem_iUnion, Polygon.boundary, Polygon.edgeSet, utriPoly,
      affineSegment_eq_segment, utriV_rot] at hp
    obtain ⟨i, hi⟩ := hp
    exact utri_edge_subset_frontier i hi

noncomputable def utriTile : Tile where
  sideCount := 3
  atLeastThree := by norm_num
  polygon := utriPoly
  distinctCorners := utriV_injective
  genuineCorners := utriV_genuine
  region := utriReg
  closedDisk := utriReg_closedDisk
  regularRegion := utriReg_closure_interior
  boundaryEq := utriReg_boundary

end MO407222.HexTile
end MO407222_TileHex
section MO407222_TileShift
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace OMA.S_mo_407222

abbrev Pt := Plane

noncomputable def shiftHomeo (v : Pt) : Pt ≃ₜ Pt where
  toFun := fun x => v + x
  invFun := fun x => x - v
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma shiftHomeo_apply (v x : Pt) : shiftHomeo v x = v + x := rfl

lemma image_frontier_shift (v : Pt) (s : Set Pt) :
    shiftHomeo v '' frontier s = frontier (shiftHomeo v '' s) := by
  unfold frontier
  rw [Set.image_sdiff (shiftHomeo v).injective, (shiftHomeo v).image_closure,
    (shiftHomeo v).image_interior]

lemma collinear_shift_iff (v : Pt) (s : Set Pt) :
    Collinear ℝ (shiftHomeo v '' s) ↔ Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd, collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨q₀, w, hw⟩
    refine ⟨q₀ - v, w, ?_⟩
    intro p hp
    have hmem : shiftHomeo v p ∈ shiftHomeo v '' s := ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := hw (shiftHomeo v p) hmem
    refine ⟨r, ?_⟩
    have h1 : p = shiftHomeo v p - v := by simp [shiftHomeo_apply]
    rw [h1, hr]
    simp only [vadd_eq_add]
    abel
  · rintro ⟨p₀, w, hw⟩
    refine ⟨v + p₀, w, ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨r, hr⟩ := hw p hp
    refine ⟨r, ?_⟩
    rw [hr]
    simp only [vadd_eq_add, shiftHomeo_apply]
    abel

noncomputable def shiftSubtype (v : Pt) (s : Set Pt) :
    ↥(shiftHomeo v '' s) ≃ₜ ↥s := by
  have hsub : ∀ x : ↥(shiftHomeo v '' s), (x : Pt) - v ∈ s := by
    intro x
    obtain ⟨y, hy, hyx⟩ := x.2
    have hx : (x : Pt) = v + y := hyx.symm
    rw [hx]; simp [hy]
  have hpre : ∀ y : ↥s, v + (y : Pt) ∈ shiftHomeo v '' s := by
    intro y
    exact ⟨(y : Pt), y.2, rfl⟩
  exact { toFun := fun x => ⟨(x : Pt) - v, hsub x⟩
          invFun := fun y => ⟨v + (y : Pt), hpre y⟩
          left_inv := by intro x; apply Subtype.ext; simp
          right_inv := by intro y; apply Subtype.ext; simp
          continuous_toFun := Continuous.subtype_mk (by fun_prop) hsub
          continuous_invFun := Continuous.subtype_mk (by fun_prop) hpre }

noncomputable def Tile.translate (t : Tile) (v : Pt) : Tile where
  sideCount := t.sideCount
  atLeastThree := t.atLeastThree
  polygon := ⟨fun i => v + t.polygon i⟩
  distinctCorners := by
    intro i j h
    exact t.distinctCorners (add_left_cancel h)
  genuineCorners := by
    intro i h
    apply t.genuineCorners i
    have himg : ({v + t.polygon i, v + t.polygon (finRotate t.sideCount i),
        v + t.polygon (finRotate t.sideCount (finRotate t.sideCount i))} : Set Pt) =
        shiftHomeo v '' ({t.polygon i, t.polygon (finRotate t.sideCount i),
          t.polygon (finRotate t.sideCount (finRotate t.sideCount i))} : Set Pt) := by
      ext x
      simp only [mem_insert_iff, mem_singleton_iff, mem_image, shiftHomeo_apply]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rcases hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rw [himg] at h
    exact (collinear_shift_iff v _).mp h
  region := shiftHomeo v '' t.region
  closedDisk := by
    obtain ⟨e⟩ := t.closedDisk
    exact ⟨(shiftSubtype v t.region).trans e⟩
  regularRegion := by
    rw [← (shiftHomeo v).image_interior, ← (shiftHomeo v).image_closure, t.regularRegion]
  boundaryEq := by
    rw [← image_frontier_shift, t.boundaryEq]
    simp only [Polygon.boundary, Polygon.edgeSet, Set.image_iUnion, affineSegment_eq_segment]
    apply Set.iUnion_congr
    intro i
    show (fun x : Pt => v + x) '' segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i))
      = segment ℝ (v + t.polygon i) (v + t.polygon (finRotate t.sideCount i))
    rw [show (fun x : Pt => v + x) '' segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i))
        = v +ᵥ segment ℝ (t.polygon i) (t.polygon (finRotate t.sideCount i)) from rfl]
    simp

end OMA.S_mo_407222
end MO407222_TileShift
section MO407222_Tiling
open Set OMA.S_mo_407222
open scoped Topology Pointwise

namespace MO407222.Tiling

abbrev Pt := ℝ × ℝ

def hexShift (i : ℤ × ℤ) : Pt := (3*(i.1 : ℝ), 3*(i.2 : ℝ))

lemma hexShift_injective : Function.Injective hexShift := by
  intro i j h
  simp only [hexShift, Prod.mk.injEq] at h
  have h1 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith [h.1]
  have h2 : (i.2 : ℝ) = (j.2 : ℝ) := by linarith [h.2]
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma hexShift_fst (i : ℤ × ℤ) : (hexShift i).1 = 3*(i.1 : ℝ) := rfl
lemma hexShift_snd (i : ℤ × ℤ) : (hexShift i).2 = 3*(i.2 : ℝ) := rfl

lemma mem_translated_hexReg (v p : Pt) :
    p ∈ (shiftHomeo v '' MO407222.HexTile.hexReg) ↔
      |2*(p.1 - v.1) + (p.2 - v.2)| ≤ 3 ∧ |(p.1 - v.1) + 2*(p.2 - v.2)| ≤ 3 ∧
      |(p.1 - v.1) - (p.2 - v.2)| ≤ 3 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [shiftHomeo_apply, MO407222.HexTile.hexReg] using hq
  · intro h
    exact ⟨p - v, by simpa [MO407222.HexTile.hexReg] using h, by simp [shiftHomeo_apply]⟩

lemma mem_translated_hexRegOpen (v p : Pt) :
    p ∈ (shiftHomeo v '' MO407222.HexTile.hexRegOpen) ↔
      |2*(p.1 - v.1) + (p.2 - v.2)| < 3 ∧ |(p.1 - v.1) + 2*(p.2 - v.2)| < 3 ∧
      |(p.1 - v.1) - (p.2 - v.2)| < 3 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [shiftHomeo_apply, MO407222.HexTile.hexRegOpen] using hq
  · intro h
    exact ⟨p - v, by simpa [MO407222.HexTile.hexRegOpen] using h, by simp [shiftHomeo_apply]⟩

lemma hexReg_bounds {p : Pt} (hp : p ∈ MO407222.HexTile.hexReg) : |p.1| ≤ 2 ∧ |p.2| ≤ 2 := by
  have h1 : |2*p.1+p.2| ≤ 3 := hp.1
  have h2 : |p.1+2*p.2| ≤ 3 := hp.2.1
  have h3 : |p.1-p.2| ≤ 3 := hp.2.2
  constructor
  · have e : 3*p.1 = (2*p.1+p.2) + (p.1-p.2) := by ring
    have h6 : |3*p.1| ≤ 6 := by
      rw [e]
      calc |(2*p.1+p.2) + (p.1-p.2)| ≤ |2*p.1+p.2| + |p.1-p.2| := abs_add_le _ _
        _ ≤ 6 := by linarith
    have h3' : |3*p.1| = 3*|p.1| := by rw [abs_mul]; norm_num
    rw [h3'] at h6; linarith
  · have e : 3*p.2 = (p.1+2*p.2) - (p.1-p.2) := by ring
    have hsub : |(p.1+2*p.2) - (p.1-p.2)| ≤ |p.1+2*p.2| + |p.1-p.2| := by
      calc |(p.1+2*p.2) - (p.1-p.2)| = |(p.1+2*p.2) + -(p.1-p.2)| := by rw [sub_eq_add_neg]
        _ ≤ |p.1+2*p.2| + |-(p.1-p.2)| := abs_add_le _ _
        _ = |p.1+2*p.2| + |p.1-p.2| := by rw [abs_neg]
    have h6 : |3*p.2| ≤ 6 := by
      rw [e]
      calc |(p.1+2*p.2) - (p.1-p.2)| ≤ |p.1+2*p.2| + |p.1-p.2| := hsub
        _ ≤ 6 := by linarith
    have h3' : |3*p.2| = 3*|p.2| := by rw [abs_mul]; norm_num
    rw [h3'] at h6; linarith

lemma int_zero_of_three (k1 k2 : ℤ)
    (h1 : |2*(k1:ℝ) + (k2:ℝ)| < 2) (h2 : |(k1:ℝ) + 2*(k2:ℝ)| < 2)
    (h3 : |(k1:ℝ) - (k2:ℝ)| < 2) : k1 = 0 ∧ k2 = 0 := by
  have p1 : (2*k1 + k2 : ℤ) < 2 := by exact_mod_cast (abs_lt.1 h1).2
  have p1' : (-2 : ℤ) < 2*k1 + k2 := by exact_mod_cast (abs_lt.1 h1).1
  have p2 : (k1 + 2*k2 : ℤ) < 2 := by exact_mod_cast (abs_lt.1 h2).2
  have p2' : (-2 : ℤ) < k1 + 2*k2 := by exact_mod_cast (abs_lt.1 h2).1
  have p3 : (k1 - k2 : ℤ) < 2 := by exact_mod_cast (abs_lt.1 h3).2
  have p3' : (-2 : ℤ) < k1 - k2 := by exact_mod_cast (abs_lt.1 h3).1
  constructor <;> omega

noncomputable def hexRegion (i : ℤ × ℤ) : Set Pt :=
  shiftHomeo (hexShift i) '' MO407222.HexTile.hexReg

lemma hexRegion_interior (i : ℤ × ℤ) :
    interior (hexRegion i) = shiftHomeo (hexShift i) '' MO407222.HexTile.hexRegOpen := by
  rw [hexRegion, ← (shiftHomeo (hexShift i)).image_interior, MO407222.HexTile.hexReg_interior]

lemma disjoint_interiors (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (interior (hexRegion i)) (interior (hexRegion j)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [hexRegion_interior] at hp hq
  obtain ⟨a, ha, hpa⟩ := hp
  obtain ⟨b, hb, hpb⟩ := hq
  simp only [MO407222.HexTile.hexRegOpen, mem_ofPred_eq] at ha hb
  have hab : hexShift i + a = hexShift j + b := by
    have h1 : hexShift i + a = p := by rw [← shiftHomeo_apply]; exact hpa
    have h2 : hexShift j + b = p := by rw [← shiftHomeo_apply]; exact hpb
    rw [h1, h2]
  have ha1 : a.1 - b.1 = 3*((j.1 : ℝ) - (i.1 : ℝ)) := by
    have h := congrArg Prod.fst hab
    simp only [hexShift, Prod.fst_add] at h
    linarith
  have ha2 : a.2 - b.2 = 3*((j.2 : ℝ) - (i.2 : ℝ)) := by
    have h := congrArg Prod.snd hab
    simp only [hexShift, Prod.snd_add] at h
    linarith
  set k1 : ℤ := j.1 - i.1 with hk1
  set k2 : ℤ := j.2 - i.2 with hk2
  have e1 : 3*(2*(k1:ℝ) + (k2:ℝ)) = (2*a.1 + a.2) - (2*b.1 + b.2) := by
    rw [hk1, hk2]; push_cast; linarith
  have e2 : 3*((k1:ℝ) + 2*(k2:ℝ)) = (a.1 + 2*a.2) - (b.1 + 2*b.2) := by
    rw [hk1, hk2]; push_cast; linarith
  have e3 : 3*((k1:ℝ) - (k2:ℝ)) = (a.1 - a.2) - (b.1 - b.2) := by
    rw [hk1, hk2]; push_cast; linarith
  have key : ∀ (x y : ℝ), |x| < 3 → |y| < 3 → |x - y| < 6 := by
    intro x y hx hy
    have h : |x - y| ≤ |x| + |y| := by
      calc |x - y| = |x + -y| := by rw [sub_eq_add_neg]
        _ ≤ |x| + |-y| := abs_add_le _ _
        _ = |x| + |y| := by rw [abs_neg]
    linarith
  have h1 : |2*(k1:ℝ) + (k2:ℝ)| < 2 := by
    have h := key (2*a.1 + a.2) (2*b.1 + b.2) ha.1 hb.1
    rw [← e1] at h
    have h3 : |3*(2*(k1:ℝ) + (k2:ℝ))| = 3*|2*(k1:ℝ) + (k2:ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at h; linarith
  have h2 : |(k1:ℝ) + 2*(k2:ℝ)| < 2 := by
    have h := key (a.1 + 2*a.2) (b.1 + 2*b.2) ha.2.1 hb.2.1
    rw [← e2] at h
    have h3 : |3*((k1:ℝ) + 2*(k2:ℝ))| = 3*|(k1:ℝ) + 2*(k2:ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at h; linarith
  have h3 : |(k1:ℝ) - (k2:ℝ)| < 2 := by
    have h := key (a.1 - a.2) (b.1 - b.2) ha.2.2 hb.2.2
    rw [← e3] at h
    have h4 : |3*((k1:ℝ) - (k2:ℝ))| = 3*|(k1:ℝ) - (k2:ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h4] at h; linarith
  obtain ⟨hz1, hz2⟩ := int_zero_of_three k1 k2 h1 h2 h3
  apply hne
  have h1' : j.1 = i.1 := by
    have : k1 = 0 := hz1
    simp only [hk1] at this
    omega
  have h2' : j.2 = i.2 := by
    have : k2 = 0 := hz2
    simp only [hk2] at this
    omega
  exact Prod.ext h1'.symm h2'.symm

private lemma abs_sub_le_add' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

lemma hexTiling_covers : (⋃ i : ℤ × ℤ, hexRegion i) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨i, hi⟩ := MO407222.Geometry.hex_plane_coverage p
  refine ⟨i, ?_⟩
  rw [hexRegion, mem_translated_hexReg]
  simpa [MO407222.Geometry.hexAt, MO407222.Geometry.hex, hexShift] using hi

lemma hexTiling_finiteWindows (r : ℕ) :
    {i : ℤ × ℤ | ((hexRegion i ∩ windowBox r).Nonempty)}.Finite := by
  have hfin : ((Finset.Icc (-((r : ℤ) + 2)) ((r : ℤ) + 2) ×ˢ
      Finset.Icc (-((r : ℤ) + 2)) ((r : ℤ) + 2) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).Finite :=
    Finset.finite_toSet _
  refine hfin.subset ?_
  rintro ⟨i1, i2⟩ hi
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  obtain ⟨p, hp1, hp2⟩ := hi
  rw [hexRegion] at hp1
  obtain ⟨q, hq, hqp⟩ := hp1
  have hmem : p - hexShift (i1, i2) ∈ MO407222.HexTile.hexReg := by
    rw [← hqp]
    simpa [shiftHomeo_apply] using hq
  obtain ⟨hx, hy⟩ := hexReg_bounds hmem
  have hx' : |p.1 - 3*(i1 : ℝ)| ≤ 2 := by simpa [hexShift] using hx
  have hy' : |p.2 - 3*(i2 : ℝ)| ≤ 2 := by simpa [hexShift] using hy
  simp only [windowBox, Set.mem_Icc, Prod.le_def] at hp2
  have hp1r : |p.1| ≤ (r : ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩
  have hp2r : |p.2| ≤ (r : ℝ) := by
    rw [abs_le]; exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
  have h3i1 : 3 * |(i1 : ℝ)| ≤ (r : ℝ) + 2 := by
    have e : 3*(i1:ℝ) = p.1 - (p.1 - 3*(i1:ℝ)) := by ring
    have hb : |3*(i1:ℝ)| ≤ (r : ℝ) + 2 := by
      rw [e]
      calc |p.1 - (p.1 - 3*(i1:ℝ))| ≤ |p.1| + |p.1 - 3*(i1:ℝ)| := abs_sub_le_add' _ _
        _ ≤ (r:ℝ) + 2 := by linarith
    have h3 : |3*(i1:ℝ)| = 3*|(i1:ℝ)| := by rw [abs_mul]; norm_num
    rwa [h3] at hb
  have h3i2 : 3 * |(i2 : ℝ)| ≤ (r : ℝ) + 2 := by
    have e : 3*(i2:ℝ) = p.2 - (p.2 - 3*(i2:ℝ)) := by ring
    have hb : |3*(i2:ℝ)| ≤ (r : ℝ) + 2 := by
      rw [e]
      calc |p.2 - (p.2 - 3*(i2:ℝ))| ≤ |p.2| + |p.2 - 3*(i2:ℝ)| := abs_sub_le_add' _ _
        _ ≤ (r:ℝ) + 2 := by linarith
    have h3 : |3*(i2:ℝ)| = 3*|(i2:ℝ)| := by rw [abs_mul]; norm_num
    rwa [h3] at hb
  have hi1 : |i1| ≤ (r : ℤ) + 2 := by
    have hr : (0:ℝ) ≤ (r:ℝ) + 2 := by positivity
    have h : |(i1:ℝ)| ≤ ((r : ℤ) + 2 : ℝ) := by
      have hcast : ((r : ℤ) + 2 : ℝ) = (r : ℝ) + 2 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h
  have hi2 : |i2| ≤ (r : ℤ) + 2 := by
    have hr : (0:ℝ) ≤ (r:ℝ) + 2 := by positivity
    have h : |(i2:ℝ)| ≤ ((r : ℤ) + 2 : ℝ) := by
      have hcast : ((r : ℤ) + 2 : ℝ) = (r : ℝ) + 2 := by push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast h
  rw [abs_le] at hi1 hi2
  exact ⟨⟨hi1.1, hi1.2⟩, ⟨hi2.1, hi2.2⟩⟩

noncomputable def hexTiling : PlaneTiling where
  Cell := ℤ × ℤ
  tile i := MO407222.HexTile.hexTile.translate (hexShift i)
  disjointInteriors := by
    intro i j hne
    exact disjoint_interiors i j hne
  covers := hexTiling_covers
  finiteWindows := hexTiling_finiteWindows

abbrev TruncCell := (ℤ × ℤ) ⊕ ((ℤ × ℤ) × Bool)

lemma mem_shift_image {S : Set Pt} {v p : Pt} :
    p ∈ (shiftHomeo v '' S) ↔ p - v ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [shiftHomeo_apply] using hq
  · intro h
    exact ⟨p - v, by simpa [shiftHomeo_apply] using h, by simp [shiftHomeo_apply]⟩

lemma dodecReg_iff_cutHex (x y : ℝ) :
    ((x, y) : Pt) ∈ MO407222.HexTile.dodecReg ↔ MO407222.Geometry.cutHex x y := by
  simp only [MO407222.HexTile.dodecReg, MO407222.Geometry.cutHex, MO407222.Geometry.hex,
    mem_ofPred_eq]
  tauto

lemma triReg_iff_lower (x y : ℝ) :
    ((x, y) : Pt) ∈ MO407222.HexTile.triReg ↔ MO407222.Geometry.lowerTriangle x y := by
  simp only [MO407222.HexTile.triReg, MO407222.Geometry.lowerTriangle, mem_ofPred_eq]

lemma utriReg_iff_upper (x y : ℝ) :
    ((x, y) : Pt) ∈ MO407222.HexTile.utriReg ↔ MO407222.Geometry.upperTriangle x y := by
  simp only [MO407222.HexTile.utriReg, MO407222.Geometry.upperTriangle,
    MO407222.Geometry.lowerTriangle, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

noncomputable def truncTile (c : TruncCell) : Tile :=
  match c with
  | Sum.inl i => MO407222.HexTile.dodecTile.translate (hexShift i)
  | Sum.inr ib =>
      (if ib.2 then MO407222.HexTile.utriTile else MO407222.HexTile.triTile).translate
        (hexShift ib.1)

noncomputable def truncRegion (c : TruncCell) : Set Pt := (truncTile c).region

lemma truncRegion_inl (i : ℤ × ℤ) :
    truncRegion (Sum.inl i) = shiftHomeo (hexShift i) '' MO407222.HexTile.dodecReg := rfl

lemma truncRegion_inr (i : ℤ × ℤ) (b : Bool) :
    truncRegion (Sum.inr (i, b)) = shiftHomeo (hexShift i) ''
      (if b then MO407222.HexTile.utriReg else MO407222.HexTile.triReg) := by
  cases b <;> rfl

lemma truncTiling_covers : (⋃ c : TruncCell, truncRegion c) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases MO407222.Geometry.truncated_plane_coverage p with ⟨i, hi⟩ | ⟨i, u, hi⟩
  · refine ⟨Sum.inl i, ?_⟩
    rw [truncRegion_inl, mem_shift_image]
    exact (dodecReg_iff_cutHex _ _).mpr hi
  · refine ⟨Sum.inr (i, u), ?_⟩
    rw [truncRegion_inr, mem_shift_image]
    cases u
    · exact (triReg_iff_lower _ _).mpr hi
    · exact (utriReg_iff_upper _ _).mpr hi

lemma dodecReg_bound {q : Pt} (hq : q ∈ MO407222.HexTile.dodecReg) :
    |q.1| ≤ 7/4 ∧ |q.2| ≤ 7/4 := by
  simp only [MO407222.HexTile.dodecReg, mem_ofPred_eq] at hq
  exact ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩

lemma triReg_bound {q : Pt} (hq : q ∈ MO407222.HexTile.triReg) :
    |q.1| ≤ 5/4 ∧ |q.2| ≤ 5/4 := by
  simp only [MO407222.HexTile.triReg, mem_ofPred_eq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hx : (1/2 : ℝ) ≤ q.1 := by linarith
  constructor
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩

lemma utriReg_bound {q : Pt} (hq : q ∈ MO407222.HexTile.utriReg) :
    |q.1| ≤ 5/2 ∧ |q.2| ≤ 5/2 := by
  simp only [MO407222.HexTile.utriReg, mem_ofPred_eq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hx : q.1 ≤ 5/2 := by linarith
  have hy : q.2 ≤ 5/2 := by linarith
  constructor
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [abs_le]; exact ⟨by linarith, by linarith⟩

lemma shift_bound_of_mem {S : Set Pt} {R : ℝ} (hS : ∀ q ∈ S, |q.1| ≤ R ∧ |q.2| ≤ R)
    {r : ℕ} {v p : Pt} (hp : p ∈ shiftHomeo v '' S) (hp2 : p ∈ windowBox r) :
    |v.1| ≤ (r : ℝ) + R ∧ |v.2| ≤ (r : ℝ) + R := by
  rw [mem_shift_image] at hp
  simp only [windowBox, Set.mem_Icc, Prod.le_def] at hp2
  obtain ⟨hq1, hq2⟩ := hS (p - v) hp
  constructor
  · have h1 : |p.1| ≤ (r : ℝ) := by
      rw [abs_le]; exact ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩
    have e : p.1 - (p - v).1 = v.1 := by simp
    calc |v.1| = |p.1 - (p - v).1| := by rw [e]
      _ ≤ |p.1| + |(p - v).1| := abs_sub_le_add' _ _
      _ ≤ (r : ℝ) + R := by linarith
  · have h2 : |p.2| ≤ (r : ℝ) := by
      rw [abs_le]; exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
    have e : p.2 - (p - v).2 = v.2 := by simp
    calc |v.2| = |p.2 - (p - v).2| := by rw [e]
      _ ≤ |p.2| + |(p - v).2| := abs_sub_le_add' _ _
      _ ≤ (r : ℝ) + R := by linarith

lemma int_bound {k : ℤ} {r : ℕ} (h : |3*(k:ℝ)| ≤ (r:ℝ) + 5/2) : |k| ≤ (r:ℤ) + 2 := by
  have h3 : |3*(k:ℝ)| = 3*|(k:ℝ)| := by rw [abs_mul]; norm_num
  rw [h3] at h
  have h' : |(k:ℝ)| ≤ ((r:ℤ) + 2 : ℝ) := by
    have hcast : ((r:ℤ) + 2 : ℝ) = (r:ℝ) + 2 := by push_cast; ring
    rw [hcast]; linarith
  exact_mod_cast h'

lemma truncTiling_finiteWindows (r : ℕ) :
    {c : TruncCell | ((truncRegion c ∩ windowBox r).Nonempty)}.Finite := by
  set N : ℤ := (r : ℤ) + 2 with hN
  have hA : ((Sum.inl '' ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N : Finset (ℤ × ℤ)) :
      Set (ℤ × ℤ))) : Set TruncCell).Finite := (Finset.finite_toSet _).image Sum.inl
  have hB : ((Sum.inr '' ((((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N) ×ˢ
      (Finset.univ : Finset Bool)) : Finset ((ℤ × ℤ) × Bool)) :
      Set ((ℤ × ℤ) × Bool))) : Set TruncCell).Finite := (Finset.finite_toSet _).image Sum.inr
  refine (hA.union hB).subset ?_
  rintro c hc
  rcases c with i | ib
  · left
    obtain ⟨p, hp1, hp2⟩ := hc
    rw [truncRegion_inl] at hp1
    obtain ⟨h1, h2⟩ := shift_bound_of_mem (S := MO407222.HexTile.dodecReg) (R := 7/4)
      (by intro q hq; exact dodecReg_bound hq) hp1 hp2
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    have hb1 : |3*(i.1:ℝ)| ≤ (r:ℝ) + 5/2 := by
      have e : (hexShift i).1 = 3*(i.1:ℝ) := rfl
      rw [e] at h1; linarith
    have hb2 : |3*(i.2:ℝ)| ≤ (r:ℝ) + 5/2 := by
      have e : (hexShift i).2 = 3*(i.2:ℝ) := rfl
      rw [e] at h2; linarith
    have i1 := int_bound hb1
    have i2 := int_bound hb2
    rw [abs_le] at i1 i2
    exact ⟨⟨i1.1, i1.2⟩, ⟨i2.1, i2.2⟩⟩
  · right
    obtain ⟨p, hp1, hp2⟩ := hc
    have hb : ib.2 = true ∨ ib.2 = false := by cases ib.2 <;> simp
    rcases hb with hbt | hbf
    · rw [truncRegion_inr, hbt] at hp1
      simp only [if_true] at hp1
      obtain ⟨h1, h2⟩ := shift_bound_of_mem (S := MO407222.HexTile.utriReg) (R := 5/2)
        (by intro q hq; exact utriReg_bound hq) hp1 hp2
      refine ⟨ib, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      have hb1 : |3*(ib.1.1:ℝ)| ≤ (r:ℝ) + 5/2 := by
        have e : (hexShift ib.1).1 = 3*(ib.1.1:ℝ) := rfl
        rw [e] at h1; linarith
      have hb2 : |3*(ib.1.2:ℝ)| ≤ (r:ℝ) + 5/2 := by
        have e : (hexShift ib.1).2 = 3*(ib.1.2:ℝ) := rfl
        rw [e] at h2; linarith
      have i1 := int_bound hb1
      have i2 := int_bound hb2
      rw [abs_le] at i1 i2
      exact ⟨⟨i1.1, i1.2⟩, ⟨i2.1, i2.2⟩⟩
    · rw [truncRegion_inr, hbf] at hp1
      simp only [Bool.false_eq_true, if_false] at hp1
      obtain ⟨h1, h2⟩ := shift_bound_of_mem (S := MO407222.HexTile.triReg) (R := 5/4)
        (by intro q hq; exact triReg_bound hq) hp1 hp2
      refine ⟨ib, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      have hb1 : |3*(ib.1.1:ℝ)| ≤ (r:ℝ) + 5/2 := by
        have e : (hexShift ib.1).1 = 3*(ib.1.1:ℝ) := rfl
        rw [e] at h1; linarith
      have hb2 : |3*(ib.1.2:ℝ)| ≤ (r:ℝ) + 5/2 := by
        have e : (hexShift ib.1).2 = 3*(ib.1.2:ℝ) := rfl
        rw [e] at h2; linarith
      have i1 := int_bound hb1
      have i2 := int_bound hb2
      rw [abs_le] at i1 i2
      exact ⟨⟨i1.1, i1.2⟩, ⟨i2.1, i2.2⟩⟩

lemma truncRegion_inl_interior (i : ℤ × ℤ) :
    interior (truncRegion (Sum.inl i)) =
      shiftHomeo (hexShift i) '' MO407222.HexTile.dodecOpen := by
  rw [truncRegion_inl, ← (shiftHomeo (hexShift i)).image_interior,
    MO407222.HexTile.dodecReg_interior]

lemma truncRegion_inr_interior (i : ℤ × ℤ) (b : Bool) :
    interior (truncRegion (Sum.inr (i, b))) = shiftHomeo (hexShift i) ''
      (if b then MO407222.HexTile.utriOpen else MO407222.HexTile.triOpen) := by
  rw [truncRegion_inr]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [← (shiftHomeo (hexShift i)).image_interior, MO407222.HexTile.triReg_interior]
  · simp only [if_true]
    rw [← (shiftHomeo (hexShift i)).image_interior, MO407222.HexTile.utriReg_interior]

lemma dodecOpen_bounds {q : Pt} (hq : q ∈ MO407222.HexTile.dodecOpen) :
    |q.1| < 7/4 ∧ |q.2| < 7/4 ∧ |q.1 + q.2| < 7/4 := by
  simp only [MO407222.HexTile.dodecOpen, mem_ofPred_eq] at hq
  exact ⟨hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩

lemma triOpen_bounds {q : Pt} (hq : q ∈ MO407222.HexTile.triOpen) :
    (1/2 < q.1 ∧ q.1 < 5/4) ∧ (1/2 < q.2 ∧ q.2 < 5/4) := by
  simp only [MO407222.HexTile.triOpen, mem_ofPred_eq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  exact ⟨⟨by linarith, h1⟩, ⟨by linarith, h2⟩⟩

lemma utriOpen_bounds {q : Pt} (hq : q ∈ MO407222.HexTile.utriOpen) :
    (7/4 < q.1 ∧ q.1 < 5/2) ∧ (7/4 < q.2 ∧ q.2 < 5/2) := by
  simp only [MO407222.HexTile.utriOpen, mem_ofPred_eq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

lemma shift_sub_eq (p : Pt) (i j : ℤ × ℤ) :
    (p - hexShift i) - (p - hexShift j) = (3*((j.1 - i.1 : ℤ) : ℝ), 3*((j.2 - i.2 : ℤ) : ℝ)) := by
  ext <;> simp [hexShift, Int.cast_sub] <;> ring

lemma dd_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (interior (truncRegion (Sum.inl i))) (interior (truncRegion (Sum.inl j))) := by
  refine (disjoint_interiors i j hne).mono ?_ ?_
  · rw [truncRegion_inl_interior, hexRegion_interior]
    exact Set.image_mono (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩)
  · rw [truncRegion_inl_interior, hexRegion_interior]
    exact Set.image_mono (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩)

lemma ll_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (interior (truncRegion (Sum.inr (i, false))))
      (interior (truncRegion (Sum.inr (j, false)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inr_interior] at hp hq
  simp only [Bool.false_eq_true, if_false, mem_shift_image] at hp hq
  obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩ := triOpen_bounds hp
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := triOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have e2 : (3*((j.2 - i.2 : ℤ) : ℝ)) = (p - hexShift i).2 - (p - hexShift j).2 := by
    have h := congrArg Prod.snd hs
    simpa using h.symm
  have hk1 : (j.1 - i.1 : ℤ) = 0 := by
    have habs : |3*((j.1 - i.1 : ℤ) : ℝ)| < 3/4 := by
      rw [e1, abs_lt]; constructor <;> linarith
    have h3 : |3*((j.1 - i.1 : ℤ) : ℝ)| = 3*|((j.1 - i.1 : ℤ) : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at habs
    have h1 : ((j.1 - i.1 : ℤ) : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) := by linarith
    have h1' : (j.1 - i.1 : ℤ) ≤ 0 := by
      have hr : ((j.1 - i.1 : ℤ) : ℝ) < 1 := by linarith
      have hz : (j.1 - i.1 : ℤ) < 1 := by exact_mod_cast hr
      omega
    have h2' : (0 : ℤ) ≤ j.1 - i.1 := by
      exact_mod_cast (show (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) by linarith)
    omega
  have hk2 : (j.2 - i.2 : ℤ) = 0 := by
    have habs : |3*((j.2 - i.2 : ℤ) : ℝ)| < 3/4 := by
      rw [e2, abs_lt]; constructor <;> linarith
    have h3 : |3*((j.2 - i.2 : ℤ) : ℝ)| = 3*|((j.2 - i.2 : ℤ) : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at habs
    have h1' : (j.2 - i.2 : ℤ) ≤ 0 := by
      have hr : ((j.2 - i.2 : ℤ) : ℝ) < 1 := by linarith
      have hz : (j.2 - i.2 : ℤ) < 1 := by exact_mod_cast hr
      omega
    have h2' : (0 : ℤ) ≤ j.2 - i.2 := by
      exact_mod_cast (show (-1 : ℝ) < ((j.2 - i.2 : ℤ) : ℝ) by linarith)
    omega
  exact hne (Prod.ext (by omega) (by omega))

lemma uu_disjoint (i j : ℤ × ℤ) (hne : i ≠ j) :
    Disjoint (interior (truncRegion (Sum.inr (i, true))))
      (interior (truncRegion (Sum.inr (j, true)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inr_interior] at hp hq
  simp only [if_true, mem_shift_image] at hp hq
  obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩ := utriOpen_bounds hp
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := utriOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have e2 : (3*((j.2 - i.2 : ℤ) : ℝ)) = (p - hexShift i).2 - (p - hexShift j).2 := by
    have h := congrArg Prod.snd hs
    simpa using h.symm
  have hk1 : (j.1 - i.1 : ℤ) = 0 := by
    have habs : |3*((j.1 - i.1 : ℤ) : ℝ)| < 3/4 := by
      rw [e1, abs_lt]; constructor <;> linarith
    have h3 : |3*((j.1 - i.1 : ℤ) : ℝ)| = 3*|((j.1 - i.1 : ℤ) : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at habs
    have h1' : (j.1 - i.1 : ℤ) ≤ 0 := by
      have hr : ((j.1 - i.1 : ℤ) : ℝ) < 1 := by linarith
      have hz : (j.1 - i.1 : ℤ) < 1 := by exact_mod_cast hr
      omega
    have h2' : (0 : ℤ) ≤ j.1 - i.1 := by
      exact_mod_cast (show (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) by linarith)
    omega
  have hk2 : (j.2 - i.2 : ℤ) = 0 := by
    have habs : |3*((j.2 - i.2 : ℤ) : ℝ)| < 3/4 := by
      rw [e2, abs_lt]; constructor <;> linarith
    have h3 : |3*((j.2 - i.2 : ℤ) : ℝ)| = 3*|((j.2 - i.2 : ℤ) : ℝ)| := by
      rw [abs_mul]; norm_num
    rw [h3] at habs
    have h1' : (j.2 - i.2 : ℤ) ≤ 0 := by
      have hr : ((j.2 - i.2 : ℤ) : ℝ) < 1 := by linarith
      have hz : (j.2 - i.2 : ℤ) < 1 := by exact_mod_cast hr
      omega
    have h2' : (0 : ℤ) ≤ j.2 - i.2 := by
      exact_mod_cast (show (-1 : ℝ) < ((j.2 - i.2 : ℤ) : ℝ) by linarith)
    omega
  exact hne (Prod.ext (by omega) (by omega))

lemma triOpen_sum {q : Pt} (hq : q ∈ MO407222.HexTile.triOpen) : 7/4 < q.1 + q.2 := by
  simp only [MO407222.HexTile.triOpen, mem_ofPred_eq] at hq
  exact hq.2.2

lemma utriOpen_sum {q : Pt} (hq : q ∈ MO407222.HexTile.utriOpen) : q.1 + q.2 < 17/4 := by
  simp only [MO407222.HexTile.utriOpen, mem_ofPred_eq] at hq
  exact hq.2.2

lemma lu_disjoint (i j : ℤ × ℤ) :
    Disjoint (interior (truncRegion (Sum.inr (i, false))))
      (interior (truncRegion (Sum.inr (j, true)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inr_interior] at hp hq
  simp only [Bool.false_eq_true, if_false, if_true, mem_shift_image] at hp hq
  obtain ⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩ := triOpen_bounds hp
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := utriOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have hA : (3*((j.1 - i.1 : ℤ) : ℝ)) < -(1/2) := by rw [e1]; linarith
  have hB : -(2:ℝ) < 3*((j.1 - i.1 : ℤ) : ℝ) := by rw [e1]; linarith
  have hk1 : (j.1 - i.1 : ℤ) ≤ -1 := by
    have hr : ((j.1 - i.1 : ℤ) : ℝ) < 0 := by linarith
    have hz : (j.1 - i.1 : ℤ) < 0 := by exact_mod_cast hr
    omega
  have hk1' : (0 : ℤ) ≤ j.1 - i.1 := by
    have hr : (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) := by linarith
    have hz : (-1 : ℤ) < j.1 - i.1 := by exact_mod_cast hr
    omega
  omega

lemma dl_disjoint (i j : ℤ × ℤ) :
    Disjoint (interior (truncRegion (Sum.inl i)))
      (interior (truncRegion (Sum.inr (j, false)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inl_interior] at hp
  rw [truncRegion_inr_interior] at hq
  simp only [Bool.false_eq_true, if_false, mem_shift_image] at hp hq
  obtain ⟨ha1, ha2, ha3⟩ := dodecOpen_bounds hp
  obtain ⟨ha1a, ha1b⟩ := abs_lt.1 ha1
  obtain ⟨ha2a, ha2b⟩ := abs_lt.1 ha2
  obtain ⟨ha3a, ha3b⟩ := abs_lt.1 ha3
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := triOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have e2 : (3*((j.2 - i.2 : ℤ) : ℝ)) = (p - hexShift i).2 - (p - hexShift j).2 := by
    have h := congrArg Prod.snd hs
    simpa using h.symm
  have es : ((p - hexShift i).1 + (p - hexShift i).2) - ((p - hexShift j).1 + (p - hexShift j).2)
      = 3*(((j.1 - i.1) + (j.2 - i.2) : ℤ) : ℝ) := by
    have ea1 : (p - hexShift i).1 = (p - hexShift j).1 + 3*((j.1 - i.1 : ℤ) : ℝ) := by linarith [e1]
    have ea2 : (p - hexShift i).2 = (p - hexShift j).2 + 3*((j.2 - i.2 : ℤ) : ℝ) := by linarith [e2]
    rw [ea1, ea2]; push_cast; ring
  have hk1 : (j.1 - i.1 : ℤ) = 0 := by
    have hA : (3*((j.1 - i.1 : ℤ) : ℝ)) < 5/4 := by rw [e1]; linarith
    have hB : (-3:ℝ) < 3*((j.1 - i.1 : ℤ) : ℝ) := by rw [e1]; linarith
    have h1 : ((j.1 - i.1 : ℤ) : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) := by linarith
    have h1' : (j.1 - i.1 : ℤ) ≤ 0 := by
      have hz : (j.1 - i.1 : ℤ) < 1 := by exact_mod_cast h1
      omega
    have h2' : (0 : ℤ) ≤ j.1 - i.1 := by
      have hz : (-1 : ℤ) < j.1 - i.1 := by exact_mod_cast h2
      omega
    omega
  have hk2 : (j.2 - i.2 : ℤ) = 0 := by
    have hA : (3*((j.2 - i.2 : ℤ) : ℝ)) < 5/4 := by rw [e2]; linarith
    have hB : (-3:ℝ) < 3*((j.2 - i.2 : ℤ) : ℝ) := by rw [e2]; linarith
    have h1 : ((j.2 - i.2 : ℤ) : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < ((j.2 - i.2 : ℤ) : ℝ) := by linarith
    have h1' : (j.2 - i.2 : ℤ) ≤ 0 := by
      have hz : (j.2 - i.2 : ℤ) < 1 := by exact_mod_cast h1
      omega
    have h2' : (0 : ℤ) ≤ j.2 - i.2 := by
      have hz : (-1 : ℤ) < j.2 - i.2 := by exact_mod_cast h2
      omega
    omega
  have hsum : (p - hexShift i).1 + (p - hexShift i).2
      = (p - hexShift j).1 + (p - hexShift j).2 := by
    have h := es
    rw [show ((j.1 - i.1) + (j.2 - i.2) : ℤ) = 0 from by omega] at h
    push_cast at h
    linarith
  have hlt : (p - hexShift i).1 + (p - hexShift i).2 < 7/4 := by linarith [ha3b]
  have hgt : 7/4 < (p - hexShift j).1 + (p - hexShift j).2 := triOpen_sum hq
  linarith

lemma du_disjoint (i j : ℤ × ℤ) :
    Disjoint (interior (truncRegion (Sum.inl i)))
      (interior (truncRegion (Sum.inr (j, true)))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [truncRegion_inl_interior] at hp
  rw [truncRegion_inr_interior] at hq
  simp only [if_true, mem_shift_image] at hp hq
  obtain ⟨ha1, ha2, ha3⟩ := dodecOpen_bounds hp
  obtain ⟨ha1a, ha1b⟩ := abs_lt.1 ha1
  obtain ⟨ha2a, ha2b⟩ := abs_lt.1 ha2
  obtain ⟨ha3a, ha3b⟩ := abs_lt.1 ha3
  obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := utriOpen_bounds hq
  have hs := shift_sub_eq p i j
  have e1 : (3*((j.1 - i.1 : ℤ) : ℝ)) = (p - hexShift i).1 - (p - hexShift j).1 := by
    have h := congrArg Prod.fst hs
    simpa using h.symm
  have e2 : (3*((j.2 - i.2 : ℤ) : ℝ)) = (p - hexShift i).2 - (p - hexShift j).2 := by
    have h := congrArg Prod.snd hs
    simpa using h.symm
  have es : ((p - hexShift i).1 + (p - hexShift i).2) - ((p - hexShift j).1 + (p - hexShift j).2)
      = 3*(((j.1 - i.1) + (j.2 - i.2) : ℤ) : ℝ) := by
    have ea1 : (p - hexShift i).1 = (p - hexShift j).1 + 3*((j.1 - i.1 : ℤ) : ℝ) := by linarith [e1]
    have ea2 : (p - hexShift i).2 = (p - hexShift j).2 + 3*((j.2 - i.2 : ℤ) : ℝ) := by linarith [e2]
    rw [ea1, ea2]; push_cast; ring
  have hk1 : (j.1 - i.1 : ℤ) = -1 := by
    have hA : (3*((j.1 - i.1 : ℤ) : ℝ)) < 0 := by rw [e1]; linarith
    have hB : (-17/4:ℝ) < 3*((j.1 - i.1 : ℤ) : ℝ) := by rw [e1]; linarith
    have h1 : ((j.1 - i.1 : ℤ) : ℝ) < 0 := by linarith
    have h2 : (-2 : ℝ) < ((j.1 - i.1 : ℤ) : ℝ) := by linarith
    have h1' : (j.1 - i.1 : ℤ) ≤ -1 := by
      have hz : (j.1 - i.1 : ℤ) < 0 := by exact_mod_cast h1
      omega
    have h2' : (-2 : ℤ) < j.1 - i.1 := by exact_mod_cast h2
    omega
  have hk2 : (j.2 - i.2 : ℤ) = -1 := by
    have hA : (3*((j.2 - i.2 : ℤ) : ℝ)) < 0 := by rw [e2]; linarith
    have hB : (-17/4:ℝ) < 3*((j.2 - i.2 : ℤ) : ℝ) := by rw [e2]; linarith
    have h1 : ((j.2 - i.2 : ℤ) : ℝ) < 0 := by linarith
    have h2 : (-2 : ℝ) < ((j.2 - i.2 : ℤ) : ℝ) := by linarith
    have h1' : (j.2 - i.2 : ℤ) ≤ -1 := by
      have hz : (j.2 - i.2 : ℤ) < 0 := by exact_mod_cast h1
      omega
    have h2' : (-2 : ℤ) < j.2 - i.2 := by exact_mod_cast h2
    omega
  have hsum : (p - hexShift i).1 + (p - hexShift i).2
      = (p - hexShift j).1 + (p - hexShift j).2 - 6 := by
    have h := es
    rw [show ((j.1 - i.1) + (j.2 - i.2) : ℤ) = -2 from by omega] at h
    push_cast at h
    linarith
  have hgt : -7/4 < (p - hexShift i).1 + (p - hexShift i).2 := by linarith [ha3a]
  have hlt : (p - hexShift j).1 + (p - hexShift j).2 < 17/4 := utriOpen_sum hq
  linarith

noncomputable def truncTiling : PlaneTiling where
  Cell := TruncCell
  tile := truncTile
  disjointInteriors := by
    intro c c' hne
    rcases c with i | ⟨i, b⟩
    · rcases c' with j | ⟨j, b'⟩
      · exact dd_disjoint i j (by intro h; exact hne (by rw [h]))
      · cases b'
        · exact dl_disjoint i j
        · exact du_disjoint i j
    · rcases c' with j | ⟨j, b'⟩
      · cases b
        · exact (dl_disjoint j i).symm
        · exact (du_disjoint j i).symm
      · cases b <;> cases b'
        · exact ll_disjoint i j (by intro h; exact hne (by rw [h]))
        · exact lu_disjoint i j
        · exact (lu_disjoint j i).symm
        · exact uu_disjoint i j (by intro h; exact hne (by rw [h]))
  covers := truncTiling_covers
  finiteWindows := truncTiling_finiteWindows

end MO407222.Tiling
end MO407222_Tiling
section MO407222_Honeycomb

namespace MO407222

open scoped BigOperators
open SimpleGraph

noncomputable section

def monochromatic {V K : Type*} (G : SimpleGraph V) (color : V → K) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ color a = color b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

def addVertices {V I : Type*} (G : SimpleGraph V) (neighbor : I → V → Prop) :
    SimpleGraph (V ⊕ I) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr i, .inl a => neighbor i a
    | .inl a, .inr i => neighbor i a
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact G.loopless.irrefl a h
    · exact h⟩

theorem componentCount_addVertices {V I : Type*} [Finite V] [Finite I]
    (G : SimpleGraph V) (neighbor : I → V → Prop)
    (clique : ∀ i a b, neighbor i a → neighbor i b → a ≠ b → G.Adj a b) :
    Nat.card (addVertices G neighbor).ConnectedComponent =
      Nat.card G.ConnectedComponent + Nat.card {i : I // ¬ ∃ a, neighbor i a} := by
  classical
  let H := addVertices G neighbor
  let Z := {i : I // ¬ ∃ a, neighbor i a}
  let incl : G →g H := ⟨Sum.inl, fun h => h⟩
  let code : V ⊕ I → G.ConnectedComponent ⊕ Z :=
    fun v => match v with
    | .inl a => .inl (G.connectedComponentMk a)
    | .inr i => if h : ∃ a, neighbor i a then .inl (G.connectedComponentMk h.choose)
               else .inr ⟨i, h⟩
  have code_neighbor (i a) (ha : neighbor i a) : code (.inr i) = code (.inl a) := by
    have h : ∃ b, neighbor i b := ⟨a, ha⟩
    change (if ht : ∃ b, neighbor i b then Sum.inl (G.connectedComponentMk ht.choose)
      else Sum.inr (⟨i, ht⟩ : Z)) = Sum.inl (G.connectedComponentMk a)
    rw [dif_pos h]
    congr 1
    by_cases e : h.choose = a
    · rw [e]
    · exact ConnectedComponent.sound (clique i _ _ h.choose_spec ha e).reachable
  have code_adj (u v) (h : H.Adj u v) : code u = code v := by
    rcases u with a | i <;> rcases v with b | j
    · exact congrArg Sum.inl (ConnectedComponent.sound (show G.Adj a b from h).reachable)
    · exact (code_neighbor j a h).symm
    · exact code_neighbor i b h
    · exact False.elim h
  have code_walk {u v} (w : H.Walk u v) : code u = code v := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (code_adj _ _ h).trans ih
  let f : H.ConnectedComponent → G.ConnectedComponent ⊕ Z :=
    fun c => c.lift code (fun _ _ w _ => code_walk w)
  let g : G.ConnectedComponent ⊕ Z → H.ConnectedComponent :=
    Sum.elim (fun c => c.map incl) (fun i => H.connectedComponentMk (.inr i.val))
  have gf (c : H.ConnectedComponent) : g (f c) = c := by
    refine c.ind ?_
    rintro (a | i)
    · rfl
    · change g (code (.inr i)) = _
      by_cases h : ∃ a, neighbor i a
      · change g (if ht : ∃ a, neighbor i a then Sum.inl (G.connectedComponentMk ht.choose)
                     else Sum.inr (⟨i, ht⟩ : Z)) = _
        rw [dif_pos h]
        exact ConnectedComponent.sound (show H.Adj (.inl h.choose) (.inr i) from
          h.choose_spec).reachable
      · change g (if ht : ∃ a, neighbor i a then Sum.inl (G.connectedComponentMk ht.choose)
                     else Sum.inr (⟨i, ht⟩ : Z)) = _
        rw [dif_neg h]
        rfl
  have fg (c : G.ConnectedComponent ⊕ Z) : f (g c) = c := by
    rcases c with c | i
    · exact c.ind (fun _ => rfl)
    · change code (.inr i.val) = .inr i
      change (if ht : ∃ a, neighbor i.val a then Sum.inl (G.connectedComponentMk ht.choose)
                  else Sum.inr (⟨i.val, ht⟩ : Z)) = _
      rw [dif_neg i.property]
  calc
    Nat.card H.ConnectedComponent = Nat.card (G.ConnectedComponent ⊕ Z) :=
      Nat.card_congr ⟨f, g, gf, fg⟩
    _ = _ := Nat.card_sum

def firstCandidate {V : Type*} (G : SimpleGraph V) (rank : V → ℤ) (v : V) : Prop :=
  ∀ w, rank w < rank v → ¬ G.Adj v w

theorem componentCount_add_extra_le {V I : Type*} [Finite V] [Finite I]
    (G : SimpleGraph V) (rank : V → ℤ) (center left right : I → V)
    (leftFirst : ∀ i, firstCandidate G rank (left i))
    (rightFirst : ∀ i, firstCandidate G rank (right i))
    (distinct : ∀ i, left i ≠ right i)
    (leftConnected : ∀ i, G.Reachable (left i) (center i))
    (rightConnected : ∀ i, G.Reachable (right i) (center i))
    (differentComponents : Function.Injective (G.connectedComponentMk ∘ center)) :
    Nat.card G.ConnectedComponent + Nat.card I ≤
      Nat.card {v : V // firstCandidate G rank v} := by
  classical
  let C := {v : V // firstCandidate G rank v}
  let comp : C → G.ConnectedComponent := fun v => G.connectedComponentMk v.1
  have hcomp : Function.Surjective comp := by
    intro c
    have hex : ∃ v : V, G.connectedComponentMk v = c :=
      c.ind (fun v => ⟨v, rfl⟩)
    let := Fintype.ofFinite V
    let s := Finset.univ.filter (fun v => G.connectedComponentMk v = c)
    have hs : s.Nonempty := by
      rcases hex with ⟨v, hv⟩
      exact ⟨v, by simp [s, hv]⟩
    obtain ⟨v, hv, minRank⟩ := Finset.exists_min_image s rank hs
    have hvc : G.connectedComponentMk v = c := (Finset.mem_filter.mp hv).2
    refine ⟨⟨v, ?_⟩, hvc⟩
    intro w earlier adj
    have hwc : G.connectedComponentMk w = c :=
      (ConnectedComponent.sound adj.symm.reachable).trans hvc
    exact (not_lt_of_ge (minRank w (by simp [s, hwc]))) earlier
  let pick (c : G.ConnectedComponent) : C := (hcomp c).choose
  have hpick (c) : comp (pick c) = c := (hcomp c).choose_spec
  let lc (i : I) : C := ⟨left i, leftFirst i⟩
  let rc (i : I) : C := ⟨right i, rightFirst i⟩
  let target (i : I) := G.connectedComponentMk (center i)
  let extra (i : I) : C := if lc i = pick (target i) then rc i else lc i
  have htarget (i) : comp (extra i) = target i := by
    dsimp only [extra]
    split_ifs
    · exact ConnectedComponent.sound (rightConnected i)
    · exact ConnectedComponent.sound (leftConnected i)
  have hne (i) : extra i ≠ pick (target i) := by
    dsimp only [extra]
    split_ifs with h
    · rw [← h]
      exact fun e => distinct i (congrArg Subtype.val e.symm)
    · exact h
  let inject : G.ConnectedComponent ⊕ I → C := Sum.elim pick extra
  have hinj : Function.Injective inject := by
    rintro (a | a) (b | b) h
    · have hab := congrArg comp h
      change comp (pick a) = comp (pick b) at hab
      simpa only [hpick, Sum.inl.injEq] using hab
    · change pick a = extra b at h
      have hab := congrArg comp h
      rw [hpick, htarget] at hab
      rw [hab] at h
      exact (hne b h.symm).elim
    · change extra a = pick b at h
      have hab := congrArg comp h
      rw [htarget, hpick] at hab
      rw [← hab] at h
      exact (hne a h).elim
    · change extra a = extra b at h
      have hab := congrArg comp h
      rw [htarget, htarget] at hab
      exact congrArg Sum.inr (differentComponents hab)
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective inject hinj

section Expectation

open Finset Fintype

theorem expect_color_restrictions {V K : Type*} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
    (allowed : V → Finset K) :
    (𝔼 c : V → K, if ∀ v, c v ∈ allowed v then (1 : ℚ) else 0) =
      ∏ v, ((allowed v).card : ℚ) / Fintype.card K := by
  classical
  have hf : (univ.filter fun c : V → K => ∀ v, c v ∈ allowed v) = piFinset allowed := by
    ext c
    simp
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, hf, sum_const, nsmul_one,
    Fintype.card_piFinset, Fintype.card_fun, Nat.cast_prod, Nat.cast_pow]
  rw [prod_div_distrib, prod_const, card_univ]

def relativeColors {V K : Type*} [DecidableEq V] [AddGroup K] (anchor : V) :
    (V → K) ≃ (V → K) where
  toFun c v := if v = anchor then c v else c v - c anchor
  invFun c v := if v = anchor then c v else c v + c anchor
  left_inv c := by
    funext v
    by_cases h : v = anchor <;> simp [h]
  right_inv c := by
    funext v
    by_cases h : v = anchor <;> simp [h]

theorem expect_relative_pattern {V K : Type*} [DecidableEq V] [DecidableEq K]
    [Fintype V] [Fintype K] [AddGroup K]
    (anchor : V) (same different : Finset V)
    (hs : anchor ∉ same) (hd : anchor ∉ different) (hdisj : Disjoint same different) :
    (𝔼 c : V → K, if (∀ v ∈ same, c v = c anchor) ∧
      (∀ v ∈ different, c v ≠ c anchor) then (1 : ℚ) else 0) =
    (1 / (Fintype.card K : ℚ)) ^ same.card *
      (1 - 1 / (Fintype.card K : ℚ)) ^ different.card := by
  classical
  let allowed (v : V) : Finset K :=
    if v ∈ same then {0} else if v ∈ different then univ.erase 0 else univ
  have hne : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have color_iff (c : V → K) :
      ((∀ v ∈ same, c v = c anchor) ∧ (∀ v ∈ different, c v ≠ c anchor)) ↔
        ∀ v, relativeColors anchor c v ∈ allowed v := by
    constructor
    · intro h v
      by_cases hvs : v ∈ same
      · have hv : v ≠ anchor := fun e => hs (e ▸ hvs)
        simp [allowed, relativeColors, hv, hvs, h.1 v hvs]
      · by_cases hvd : v ∈ different
        · have hv : v ≠ anchor := fun e => hd (e ▸ hvd)
          simp [allowed, relativeColors, hv, hvs, hvd, sub_eq_zero, h.2 v hvd]
        · simp [allowed, hvs, hvd]
    · intro h
      constructor
      · intro v hvs
        have hv : v ≠ anchor := fun e => hs (e ▸ hvs)
        simpa [allowed, relativeColors, hv, hvs, sub_eq_zero] using h v
      · intro v hvd
        have hv : v ≠ anchor := fun e => hd (e ▸ hvd)
        have hvs : v ∉ same := fun he => (Finset.disjoint_left.mp hdisj) he hvd
        simpa [allowed, relativeColors, hv, hvs, hvd, sub_eq_zero] using h v
  calc
    _ = 𝔼 c : V → K, if ∀ v, c v ∈ allowed v then (1 : ℚ) else 0 := by
      apply Fintype.expect_equiv (relativeColors anchor)
      intro c
      exact if_congr (color_iff c) rfl rfl
    _ = ∏ v, ((allowed v).card : ℚ) / Fintype.card K := expect_color_restrictions _
    _ = _ := by
      let p : ℚ := 1 / Fintype.card K
      have factor (v : V) : ((allowed v).card : ℚ) / Fintype.card K =
          (if v ∈ same then p else 1) * (if v ∈ different then 1 - p else 1) := by
        by_cases hvs : v ∈ same
        · have hvd : v ∉ different := fun he => (Finset.disjoint_left.mp hdisj) hvs he
          simp [allowed, p, hvs, hvd]
        · by_cases hvd : v ∈ different
          · have he : (univ.erase (0 : K)).card = Fintype.card K - 1 := by simp
            have hk : 1 ≤ Fintype.card K := Fintype.card_pos
            simp only [allowed, hvs, hvd, if_false, if_true, he, Nat.cast_sub hk, Nat.cast_one,
              one_mul, p]
            rw [sub_div, div_self hne]
          · simp [allowed, hvs, hvd, hne]
      simp only [factor, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
      simp [p]

end Expectation

section Grid

open Finset

abbrev LatticePoint := ℤ × ℤ
abbrev Box (n : ℕ) := Fin n × Fin n

def position {n : ℕ} (a : Box n) : LatticePoint := (a.1.val, a.2.val)

def displacement {n : ℕ} (a b : Box n) : LatticePoint := position b - position a

theorem displacement_injective {n : ℕ} (a : Box n) : Function.Injective (displacement a) := by
  intro b c h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> apply Fin.ext
  · simpa [displacement, position] using hx
  · simpa [displacement, position] using hy

@[simp] theorem displacement_self {n : ℕ} (a : Box n) : displacement a a = 0 := by
  simp [displacement]

theorem displacement_add {n : ℕ} (a b c : Box n) :
    displacement a b + displacement b c = displacement a c := by
  ext <;> simp [displacement, position]

theorem displacement_reverse {n : ℕ} (a b : Box n) : displacement b a = -displacement a b := by
  ext <;> simp [displacement, position]

def directions : Finset LatticePoint := {(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)}

def triangularBox (n : ℕ) : SimpleGraph (Box n) where
  Adj a b := displacement a b ∈ directions
  symm := ⟨by
    intro a b h
    rw [displacement_reverse a b]
    simp only [directions, mem_insert, mem_singleton] at h ⊢
    rcases h with h | h | h | h | h | h <;> rw [h] <;> decide⟩
  loopless := ⟨by intro a h; rw [displacement_self] at h; exact (by decide : 0 ∉ directions) h⟩

def translated {n : ℕ} (a : Box n) (offsets : Finset LatticePoint) : Finset (Box n) :=
  univ.filter (fun b => displacement a b ∈ offsets)

@[simp] theorem mem_translated {n : ℕ} (a b : Box n) (offsets : Finset LatticePoint) :
    b ∈ translated a offsets ↔ displacement a b ∈ offsets := by simp [translated]

def Fits {n : ℕ} (a : Box n) (d : LatticePoint) : Prop :=
  0 ≤ (position a + d).1 ∧ (position a + d).1 < n ∧
  0 ≤ (position a + d).2 ∧ (position a + d).2 < n

theorem exists_displacement {n : ℕ} (a : Box n) (d : LatticePoint) (h : Fits a d) :
    ∃ b : Box n, displacement a b = d := by
  rcases h with ⟨hx, hx', hy, hy'⟩
  let x := (position a + d).1
  let y := (position a + d).2
  have hxn : x.toNat < n := by omega
  have hyn : y.toNat < n := by omega
  refine ⟨(⟨x.toNat, hxn⟩, ⟨y.toNat, hyn⟩), ?_⟩
  ext
  · change (x.toNat : ℤ) - (position a).1 = d.1
    rw [Int.toNat_of_nonneg hx]
    simp
  · change (y.toNat : ℤ) - (position a).2 = d.2
    rw [Int.toNat_of_nonneg hy]
    simp

theorem card_translated {n : ℕ} (a : Box n) (offsets : Finset LatticePoint)
    (h : ∀ d ∈ offsets, Fits a d) : (translated a offsets).card = offsets.card := by
  refine card_bij (fun b _ => displacement a b) ?_ ?_ ?_
  · intro b hb; exact (mem_translated _ _ _).mp hb
  · intro b _ c _ he; exact displacement_injective a he
  · intro d hd
    obtain ⟨b, hb⟩ := exists_displacement a d (h d hd)
    exact ⟨b, (mem_translated _ _ _).mpr (hb ▸ hd), hb⟩

def interior {n : ℕ} (a : Box (n + 4)) : Prop :=
  2 ≤ a.1.val ∧ a.1.val < n + 2 ∧ 2 ≤ a.2.val ∧ a.2.val < n + 2

instance interiorDecidable {n : ℕ} (a : Box (n + 4)) : Decidable (interior a) := by
  unfold interior
  infer_instance

theorem fits_of_interior {n : ℕ} (a : Box (n + 4)) (ha : interior a)
    (d : LatticePoint) (hx : -2 ≤ d.1 ∧ d.1 ≤ 2) (hy : -2 ≤ d.2 ∧ d.2 ≤ 2) : Fits a d := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := ha
  simp only [Fits, position, Prod.fst_add, Prod.snd_add]
  omega

theorem card_interior (n : ℕ) : (univ.filter (interior (n := n))).card = n ^ 2 := by
  let move : Box n → Box (n + 4) := fun a => (⟨a.1.val + 2, by omega⟩, ⟨a.2.val + 2, by omega⟩)
  have hcard : (univ : Finset (Box n)).card = (univ.filter (interior (n := n))).card := by
    refine card_bij (fun a _ => move a) ?_ ?_ ?_
    · intro a _; have hx := a.1.isLt; have hy := a.2.isLt
      simp only [mem_filter, mem_univ, true_and, interior, move]
      omega
    · intro a _ b _ h
      have hx := congrArg (fun v : Box (n + 4) => v.1.val) h
      have hy := congrArg (fun v : Box (n + 4) => v.2.val) h
      apply Prod.ext <;> apply Fin.ext
      · change a.1.val + 2 = b.1.val + 2 at hx; omega
      · change a.2.val + 2 = b.2.val + 2 at hy; omega
    · intro b hb
      obtain ⟨hx, hx', hy, hy'⟩ := (mem_filter.mp hb).2
      refine ⟨(⟨b.1.val - 2, by omega⟩, ⟨b.2.val - 2, by omega⟩), mem_univ _, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> simp [move] <;> omega
  rw [← hcard]
  simp [pow_two]

def earlierDirections : Finset LatticePoint := {(-1,0), (0,-1), (1,-1)}

def scanRank {n : ℕ} (a : Box n) : ℤ := (n : ℤ) * (position a).2 + (position a).1

theorem adjacent_earlier_iff {n : ℕ} (hn : 2 ≤ n) (a b : Box n) :
    ((triangularBox n).Adj a b ∧ scanRank b < scanRank a) ↔
      displacement a b ∈ earlierDirections := by
  have hr : scanRank b - scanRank a =
      (n : ℤ) * (displacement a b).2 + (displacement a b).1 := by
    simp [scanRank, displacement, mul_sub]
    ring
  change (displacement a b ∈ directions ∧ scanRank b < scanRank a) ↔ _
  rw [← sub_neg, hr]
  simp only [directions, earlierDirections, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hlt⟩
    rcases h with h | h | h | h | h | h
    all_goals rw [h] at hlt ⊢
    all_goals first | decide | (simp at hlt <;> omega)
  · intro h
    rcases h with h | h | h <;> rw [h] <;> constructor
    all_goals first | decide | (simp <;> omega)

def wedgeEnds : Finset LatticePoint := {(-1,0), (1,-1)}

def wedge : Finset LatticePoint := insert 0 wedgeEnds

def wedgeBoundary : Finset LatticePoint :=
  (wedge.biUnion (fun a => directions.image (a + ·))) \ wedge

theorem wedgeBoundary_list : wedgeBoundary =
    {(-2,0), (-2,1), (-1,-1), (-1,1), (0,-1), (0,1), (1,-2), (1,0), (2,-2), (2,-1)} := by
  decide

theorem wedgeBoundary_card : wedgeBoundary.card = 10 := by decide

def shift {n : ℕ} (a : Box n) (d : LatticePoint) (h : Fits a d) : Box n :=
  (exists_displacement a d h).choose

@[simp] theorem displacement_shift {n : ℕ} (a : Box n) (d : LatticePoint) (h : Fits a d) :
    displacement a (shift a d h) = d := (exists_displacement a d h).choose_spec

def wedgeOccurs {n : ℕ} {K : Type*} (color : Box n → K) (a : Box n) : Prop :=
  (∀ b ∈ translated a wedgeEnds, color b = color a) ∧
  (∀ b ∈ translated a wedgeBoundary, color b ≠ color a)

theorem wedge_isolated {n : ℕ} {K : Type*} {color : Box n → K} {v : Box n}
    (event : wedgeOccurs color v) {a b : Box n}
    (ha : displacement v a ∈ wedge)
    (hab : (monochromatic (triangularBox n) color).Adj a b) : displacement v b ∈ wedge := by
  by_contra hb
  have hcolor : color a = color v := by
    rcases mem_insert.mp ha with h | h
    · have hva : a = v := displacement_injective v (h.trans (displacement_self v).symm)
      rw [hva]
    · exact event.1 a ((mem_translated _ _ _).2 h)
  have hboundary : displacement v b ∈ wedgeBoundary := by
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨displacement v a, ha, ?_⟩, hb⟩
    exact mem_image.mpr ⟨displacement a b, hab.1, displacement_add _ _ _⟩
  exact event.2 b ((mem_translated _ _ _).2 hboundary) (hab.2.symm.trans hcolor)

theorem wedge_reachable_inside {n : ℕ} {K : Type*} {color : Box n → K} {v b : Box n}
    (event : wedgeOccurs color v)
    (h : (monochromatic (triangularBox n) color).Reachable v b) : displacement v b ∈ wedge := by
  have stay {a b' : Box n} (path : (monochromatic (triangularBox n) color).Walk a b') :
      displacement v a ∈ wedge → displacement v b' ∈ wedge := by
    induction path with
    | nil => exact id
    | cons adj _ ih => exact fun h => ih (wedge_isolated event h adj)
  obtain ⟨path⟩ := h
  exact stay path (by simp [wedge])

theorem wedge_end_candidates {n : ℕ} (hn : 2 ≤ n) {K : Type*} {color : Box n → K} {v a : Box n}
    (event : wedgeOccurs color v) (ha : displacement v a ∈ wedgeEnds) :
    firstCandidate (monochromatic (triangularBox n) color) scanRank a := by
  intro b earlier hadj
  have hinside := wedge_isolated event (mem_insert_of_mem ha) hadj
  rcases mem_insert.mp hinside with hb | hb
  · have hvc : b = v := displacement_injective v (hb.trans (displacement_self v).symm)
    subst b
    have hprior : displacement v a ∈ earlierDirections := by
      simp only [wedgeEnds, mem_insert, mem_singleton] at ha
      rcases ha with h | h <;> rw [h] <;> decide
    exact (not_lt_of_ge ((adjacent_earlier_iff hn v a).mpr hprior).2.le) earlier
  · have hdiff : displacement a b = displacement v b - displacement v a := by
      rw [← displacement_add v a b, add_sub_cancel_left]
    have htri : displacement a b ∈ directions := hadj.1
    rw [hdiff] at htri
    simp only [wedgeEnds, mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at htri
    all_goals exact (by decide : _ ∉ directions) htri

theorem wedge_center_not_candidate {n : ℕ} {K : Type*} {color : Box (n + 4) → K} {v : Box (n + 4)}
    (hv : interior v) (event : wedgeOccurs color v) :
    ¬ firstCandidate (monochromatic (triangularBox (n + 4)) color) scanRank v := by
  let a := shift v (-1,0) (fits_of_interior v hv _ (by decide) (by decide))
  have ha : displacement v a = (-1,0) := displacement_shift ..
  have hprior : displacement v a ∈ earlierDirections := by rw [ha]; decide
  obtain ⟨hG, hearlier⟩ := (adjacent_earlier_iff (by omega) v a).mpr hprior
  intro hc
  apply hc a hearlier
  exact ⟨hG, (event.1 a (by rw [mem_translated, ha]; decide)).symm⟩

theorem grid_scan_deficit {n : ℕ} {K : Type*} (color : Box (n + 4) → K) :
    Nat.card (monochromatic (triangularBox (n + 4)) color).ConnectedComponent +
        Nat.card {v : Box (n + 4) // interior v ∧ wedgeOccurs color v} ≤
      Nat.card {v : Box (n + 4) //
        firstCandidate (monochromatic (triangularBox (n + 4)) color) scanRank v} := by
  let I := {v : Box (n + 4) // interior v ∧ wedgeOccurs color v}
  let G := monochromatic (triangularBox (n + 4)) color
  let l (v : I) := shift v.val (-1,0) (fits_of_interior v.val v.property.1 _ (by decide) (by decide))
  let r (v : I) := shift v.val (1,-1) (fits_of_interior v.val v.property.1 _ (by decide) (by decide))
  have hl (v : I) : displacement v.val (l v) = (-1,0) := displacement_shift ..
  have hr (v : I) : displacement v.val (r v) = (1,-1) := displacement_shift ..
  have hle (v : I) : displacement v.val (l v) ∈ wedgeEnds := by rw [hl]; decide
  have hre (v : I) : displacement v.val (r v) ∈ wedgeEnds := by rw [hr]; decide
  have neighbor (v : I) (a : Box (n + 4)) (ha : displacement v.val a ∈ wedgeEnds) :
      G.Adj v.val a := by
    refine ⟨?_, (v.property.2.1 a ((mem_translated _ _ _).mpr ha)).symm⟩
    change displacement v.val a ∈ directions
    simp only [wedgeEnds, mem_insert, mem_singleton] at ha
    rcases ha with h | h <;> rw [h] <;> decide
  refine componentCount_add_extra_le G scanRank Subtype.val l r ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun v => wedge_end_candidates (by omega) v.property.2 (hle v)
  · exact fun v => wedge_end_candidates (by omega) v.property.2 (hre v)
  · intro v e
    have h := hl v
    rw [e, hr] at h
    exact (by decide : ((1,-1) : LatticePoint) ≠ (-1,0)) h
  · exact fun v => (neighbor v (l v) (hle v)).reachable.symm
  · exact fun v => (neighbor v (r v) (hre v)).reachable.symm
  · intro v w e
    have hw := wedge_reachable_inside v.property.2 (ConnectedComponent.exact e)
    rcases mem_insert.mp hw with hw | hw
    · exact Subtype.ext ((displacement_injective v.val (hw.trans (displacement_self v.val).symm)).symm)
    · exact (wedge_center_not_candidate w.property.1 w.property.2
        (wedge_end_candidates (by omega) v.property.2 hw)).elim

end Grid

section BoxExpectations

open Finset Fintype

open Classical in

def indicator (P : Prop) : ℚ := if P then 1 else 0

theorem expect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℚ} (h : ∀ c, f c ≤ g c) :
    (𝔼 c, f c) ≤ 𝔼 c, g c := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun c _ => h c)) (by positivity)

theorem expect_mono_count {Ω V : Type*} [Fintype Ω] [Fintype V] (P : Ω → V → Prop) :
    (𝔼 c, (Nat.card {v : V // P c v} : ℚ)) = ∑ v, 𝔼 c, indicator (P c v) := by
  classical
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro c _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  rfl

theorem candidate_iff {n : ℕ} (hn : 2 ≤ n) {K : Type*} (color : Box n → K) (v : Box n) :
    firstCandidate (monochromatic (triangularBox n) color) scanRank v ↔
      ∀ a ∈ translated v earlierDirections, color a ≠ color v := by
  constructor
  · intro h a ha hc
    obtain ⟨hG, he⟩ := (adjacent_earlier_iff hn v a).mpr ((mem_translated _ _ _).mp ha)
    exact h a he ⟨hG, hc.symm⟩
  · intro h a he hadj
    exact h a ((mem_translated _ _ _).mpr ((adjacent_earlier_iff hn _ _).mp ⟨hadj.1, he⟩))
      hadj.2.symm

def scanProbability : ℚ := (2 / 3) ^ 3
def wedgeProbability : ℚ := (1 / 3) ^ 2 * (2 / 3) ^ 10

theorem expect_candidate {n : ℕ} (v : Box (n + 4)) (hv : interior v) :
    (𝔼 c : Box (n + 4) → ZMod 3,
      indicator (firstCandidate (monochromatic (triangularBox (n + 4)) c) scanRank v)) =
      scanProbability := by
  classical
  let b := translated v earlierDirections
  have h₀ : v ∉ b := by
    simp only [b, mem_translated, displacement_self]
    decide
  have h₃ : b.card = 3 := by
    rw [card_translated]
    · decide
    · intro d hd
      apply fits_of_interior v hv
      all_goals
        simp only [earlierDirections, mem_insert, mem_singleton] at hd
        rcases hd with h | h | h <;> rw [h] <;> decide
  have h := expect_relative_pattern (K := ZMod 3) v ∅ b (notMem_empty _) h₀ (disjoint_empty_left _)
  calc
    _ = 𝔼 c : Box (n + 4) → ZMod 3, if (∀ a ∈ (∅ : Finset (Box (n + 4))), c a = c v) ∧
        (∀ a ∈ b, c a ≠ c v) then (1 : ℚ) else 0 := by
      apply Finset.expect_congr rfl
      intro c _
      unfold indicator
      apply if_congr _ rfl rfl
      simpa [b] using (candidate_iff (by omega) c v)
    _ = scanProbability := by
      rw [h, h₃]
      norm_num [scanProbability, ZMod.card]

theorem expect_wedge {n : ℕ} (v : Box (n + 4)) (hv : interior v) :
    (𝔼 c : Box (n + 4) → ZMod 3, indicator (wedgeOccurs c v)) = wedgeProbability := by
  classical
  let a := translated v wedgeEnds
  let b := translated v wedgeBoundary
  have ha : v ∉ a := by
    simp only [a, mem_translated, displacement_self]
    decide
  have hb : v ∉ b := by
    simp only [b, mem_translated, displacement_self]
    decide
  have hd : Disjoint a b := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hoff : Disjoint wedgeEnds wedgeBoundary := by decide
    exact (Finset.disjoint_left.mp hoff) ((mem_translated _ _ _).mp hx) ((mem_translated _ _ _).mp hy)
  have h₂ : a.card = 2 := by
    rw [card_translated]
    · decide
    · intro d h
      apply fits_of_interior v hv
      all_goals
        simp only [wedgeEnds, mem_insert, mem_singleton] at h
        rcases h with h | h <;> rw [h] <;> decide
  have h₁₀ : b.card = 10 := by
    rw [card_translated]
    · exact wedgeBoundary_card
    · intro d h
      apply fits_of_interior v hv
      all_goals
        rw [wedgeBoundary_list] at h
        simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have h := expect_relative_pattern (K := ZMod 3) v a b ha hb hd
  calc
    _ = 𝔼 c : Box (n + 4) → ZMod 3, if (∀ w ∈ a, c w = c v) ∧
          (∀ w ∈ b, c w ≠ c v) then (1 : ℚ) else 0 := by
      apply Finset.expect_congr rfl
      intro c _
      simp [indicator, wedgeOccurs, a, b]
    _ = wedgeProbability := by
      rw [h, h₂, h₁₀]
      norm_num [wedgeProbability, ZMod.card]

def baseCount (n : ℕ) : ℚ :=
  𝔼 c : Box (n + 4) → ZMod 3,
    (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ)

theorem baseCount_bound (n : ℕ) : baseCount n ≤
    (n : ℚ) ^ 2 * (scanProbability - wedgeProbability) + ((n : ℚ) + 4) ^ 2 - (n : ℚ) ^ 2 := by
  classical
  let C := ZMod 3
  let I := (univ : Finset (Box (n + 4))).filter (interior (n := n))
  let b : (Box (n + 4) → C) → Box (n + 4) → Prop := fun color v => interior v ∧ wedgeOccurs color v
  let z : (Box (n + 4) → C) → Box (n + 4) → Prop := fun color v =>
    firstCandidate (monochromatic (triangularBox (n + 4)) color) scanRank v
  have hb : (𝔼 c, (Nat.card {v // b c v} : ℚ)) = (n : ℚ) ^ 2 * wedgeProbability := by
    rw [expect_mono_count]
    have h (v : Box (n + 4)) : (𝔼 c, indicator (b c v)) =
        if v ∈ I then wedgeProbability else 0 := by
      by_cases hv : interior v
      · simpa [b, I, hv] using (expect_wedge v hv)
      · simp [b, I, hv, indicator]
    simp only [h, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul]
    simp [I, card_interior]
  have hz : (𝔼 c, (Nat.card {v // z c v} : ℚ)) ≤
      (n : ℚ) ^ 2 * scanProbability + (((n : ℚ) + 4) ^ 2 - (n : ℚ) ^ 2) := by
    rw [expect_mono_count]
    calc
      _ ≤ ∑ v, if v ∈ I then scanProbability else 1 := by
        apply sum_le_sum
        intro v _
        by_cases hv : interior v
        · simpa [z, I, hv] using (expect_candidate v hv).le
        · have h := expect_mono (f := fun c => indicator (z c v)) (g := fun _ => (1 : ℚ))
              (by intro c; unfold indicator; split_ifs <;> norm_num)
          simpa [I, hv] using h
      _ = _ := by
        rw [sum_ite, sum_const, sum_const]
        simp only [nsmul_eq_mul, mul_one]
        have he : (univ.filter (· ∈ I)).card = n ^ 2 := by simpa [I] using card_interior n
        have hc : (univ : Finset (Box (n + 4))).card = (n + 4) ^ 2 := by simp [pow_two]
        have he' : (univ.filter (· ∉ I)).card = (n + 4) ^ 2 - n ^ 2 := by
          have hf : univ.filter (· ∉ I) = univ \ I := by ext v; simp
          rw [hf, card_sdiff_of_subset (subset_univ I), hc, show I.card = n ^ 2 from card_interior n]
        have hle : n ^ 2 ≤ (n + 4) ^ 2 := Nat.pow_le_pow_left (by omega) _
        rw [he, he', Nat.cast_sub hle]
        push_cast
        rfl
  have h := expect_mono (f := fun c : Box (n + 4) → C =>
      (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ) +
        (Nat.card {v // b c v} : ℚ))
      (g := fun c => (Nat.card {v // z c v} : ℚ)) (by
        intro c
        exact_mod_cast grid_scan_deficit c)
  rw [expect_add_distrib, ← baseCount, hb] at h
  linarith

theorem isolated_count_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card {v : V // ∀ w, ¬ G.Adj v w} ≤ Nat.card G.ConnectedComponent := by
  refine Nat.card_le_card_of_injective (fun v => G.connectedComponentMk v.val) ?_
  rintro ⟨a, ha⟩ ⟨b, _⟩ h
  apply Subtype.ext
  change G.connectedComponentMk a = G.connectedComponentMk b at h
  obtain ⟨w⟩ := ConnectedComponent.exact h
  cases w with
  | nil => rfl
  | cons adj _ => exact (ha _ adj).elim

theorem expect_isolatedVertex_lower {n : ℕ} (v : Box n) :
    ((2 : ℚ) / 3)^6 ≤ 𝔼 c : Box n → ZMod 3,
      indicator (∀ w, ¬ (monochromatic (triangularBox n) c).Adj v w) := by
  classical
  let b := translated v directions
  have h₀ : v ∉ b := by
    simp only [b, mem_translated, displacement_self]
    decide
  have hn : b.card ≤ 6 := by
    have hs : b.image (displacement v) ⊆ directions := by
      intro d hd
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
      exact (mem_translated _ _ _).mp hw
    have hc : directions.card = 6 := by decide
    simpa [card_image_of_injective _ (displacement_injective v), hc] using card_le_card hs
  have h := expect_relative_pattern (K := ZMod 3) v ∅ b (notMem_empty _) h₀ (disjoint_empty_left _)
  have he : (𝔼 c : Box n → ZMod 3,
      indicator (∀ w, ¬ (monochromatic (triangularBox n) c).Adj v w)) = ((2 : ℚ) / 3) ^ b.card := by
    calc
      _ = 𝔼 c : Box n → ZMod 3, if (∀ a ∈ (∅ : Finset (Box n)), c a = c v) ∧
          (∀ a ∈ b, c a ≠ c v) then (1 : ℚ) else 0 := by
        apply Finset.expect_congr rfl
        intro c _
        have hf : (∀ w, ¬ (monochromatic (triangularBox n) c).Adj v w) ↔
            (∀ a ∈ (∅ : Finset (Box n)), c a = c v) ∧ (∀ a ∈ b, c a ≠ c v) := by
          simp [b, monochromatic, triangularBox, not_and, eq_comm]
        by_cases hlocal : ∀ w, ¬ (monochromatic (triangularBox n) c).Adj v w
        · rw [indicator, if_pos hlocal, if_pos (hf.mp hlocal)]
        · rw [indicator, if_neg hlocal, if_neg (fun h => hlocal (hf.mpr h))]
      _ = _ := by rw [h]; norm_num [ZMod.card]
  rw [he]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

theorem baseCount_lower (n : ℕ) : ((n : ℚ) + 4)^2 * ((2 : ℚ)/3)^6 ≤ baseCount n := by
  let isolated (c : Box (n + 4) → ZMod 3) (v : Box (n + 4)) : Prop :=
    ∀ w, ¬ (monochromatic (triangularBox (n + 4)) c).Adj v w
  have h := expect_mono (f := fun c => (Nat.card {v // isolated c v} : ℚ))
    (g := fun c => (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ))
    (by intro c; exact_mod_cast isolated_count_le (monochromatic (triangularBox (n + 4)) c))
  rw [expect_mono_count, ← baseCount] at h
  refine le_trans ?_ h
  have hs := sum_le_sum (s := (univ : Finset (Box (n + 4))))
    (fun v _ => expect_isolatedVertex_lower v : ∀ v ∈ _, _)
  simpa [isolated, pow_two, nsmul_eq_mul] using hs

end BoxExpectations

section Truncation

open Finset Fintype

abbrev Face (n : ℕ) := Box (n + 3) × Bool

def cornerOffset (i : Bool × Bool) : LatticePoint :=
  (if i.1 then 1 else 0, if i.2 then 1 else 0)

def corner {n : ℕ} (a : Box (n + 3)) (i : Bool × Bool) : Box (n + 4) :=
  (if i.1 then a.1.succ else a.1.castSucc, if i.2 then a.2.succ else a.2.castSucc)

theorem position_corner {n : ℕ} (a : Box (n + 3)) (i : Bool × Bool) :
    position (corner a i) = position a + cornerOffset i := by
  rcases i with ⟨x, y⟩
  cases x <;> cases y <;> simp [corner, position, cornerOffset]

theorem cornerOffset_injective : Function.Injective cornerOffset := by decide

theorem corner_injective {n : ℕ} (a : Box (n + 3)) : Function.Injective (corner a) := by
  intro i j h
  apply cornerOffset_injective
  have hpos := congrArg position h
  simpa only [position_corner, add_right_inj] using hpos

def faceCorners : Bool → Finset (Bool × Bool)
  | false => {(false,false), (true,false), (false,true)}
  | true => {(true,false), (false,true), (true,true)}

theorem faceCorners_card (b : Bool) : (faceCorners b).card = 3 := by cases b <;> decide

theorem faceCorners_clique :
    ∀ (t : Bool) (i j : Bool × Bool), i ∈ faceCorners t → j ∈ faceCorners t → i ≠ j →
      cornerOffset j - cornerOffset i ∈ directions := by decide

def faceTiles {n : ℕ} (f : Face n) : Finset (Box (n + 4)) :=
  (faceCorners f.2).image (corner f.1)

theorem faceTiles_card {n : ℕ} (f : Face n) : (faceTiles f).card = 3 := by
  rw [faceTiles, card_image_of_injective _ (corner_injective _), faceCorners_card]

theorem faceTiles_clique {n : ℕ} (f : Face n) {a b : Box (n + 4)}
    (ha : a ∈ faceTiles f) (hb : b ∈ faceTiles f) (hn : a ≠ b) :
    (triangularBox (n + 4)).Adj a b := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  change position (corner f.1 j) - position (corner f.1 i) ∈ directions
  rw [position_corner, position_corner, add_sub_add_left_eq_sub]
  exact faceCorners_clique f.2 i j hi hj (fun h => hn (congrArg (corner f.1) h))

def truncatedBox (n : ℕ) : SimpleGraph (Box (n + 4) ⊕ Face n) :=
  addVertices (triangularBox (n + 4)) (fun f a => a ∈ faceTiles f)

def isolatedFace {n : ℕ} {K : Type*} (c : Box (n + 4) ⊕ Face n → K) (f : Face n) : Prop :=
  ∀ a ∈ faceTiles f, c (.inl a) ≠ c (.inr f)

theorem truncated_count {n : ℕ} {K : Type*} (c : Box (n + 4) ⊕ Face n → K) :
    Nat.card (monochromatic (truncatedBox n) c).ConnectedComponent =
      Nat.card (monochromatic (triangularBox (n + 4)) (c ∘ Sum.inl)).ConnectedComponent +
      Nat.card {f : Face n // isolatedFace c f} := by
  let base := monochromatic (triangularBox (n + 4)) (c ∘ Sum.inl)
  let adj (f : Face n) (a : Box (n + 4)) := a ∈ faceTiles f ∧ c (.inl a) = c (.inr f)
  have hG : monochromatic (truncatedBox n) c = addVertices base adj := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · rfl
    · change (_ ∧ c (.inr a) = c (.inl b)) ↔ (_ ∧ c (.inl b) = c (.inr a))
      rw [eq_comm (a := c (.inr a))]
      rfl
    · simp [monochromatic, truncatedBox, addVertices]
  have hcl (i a b) (ha : adj i a) (hb : adj i b) (he : a ≠ b) : base.Adj a b :=
    ⟨faceTiles_clique i ha.1 hb.1 he, ha.2.trans hb.2.symm⟩
  have hi : {i : Face n // ¬ ∃ a, adj i a} = {i : Face n // isolatedFace c i} := by
    congr 1
    funext i
    simp [adj, isolatedFace, not_exists, not_and]
  rw [hG, componentCount_addVertices base adj hcl, hi]

theorem expect_restrict_sum {V W K : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [Fintype K] [Nonempty K] (f : (V → K) → ℚ) :
    (𝔼 c : V ⊕ W → K, f (c ∘ Sum.inl)) = 𝔼 c : V → K, f c := by
  calc
    _ = 𝔼 c : (V → K) × (W → K), f c.1 := by
      exact Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow V W K) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ, Finset.expect_product]; simp

theorem expect_isolatedFace {n : ℕ} (f : Face n) :
    (𝔼 c : Box (n + 4) ⊕ Face n → ZMod 3, indicator (isolatedFace c f)) = scanProbability := by
  classical
  let b : Finset (Box (n + 4) ⊕ Face n) := (faceTiles f).image Sum.inl
  have h₀ : Sum.inr f ∉ b := by simp [b]
  have h₃ : b.card = 3 := by
    change ((faceTiles f).image (Sum.inl : Box (n + 4) → Box (n + 4) ⊕ Face n)).card = 3
    rw [card_image_of_injective _ Sum.inl_injective, faceTiles_card]
  have h := expect_relative_pattern (K := ZMod 3) (.inr f) ∅ b (notMem_empty _) h₀
    (disjoint_empty_left _)
  calc
    _ = 𝔼 c : Box (n + 4) ⊕ Face n → ZMod 3,
        if (∀ a ∈ (∅ : Finset (Box (n + 4) ⊕ Face n)), c a = c (.inr f)) ∧
          (∀ a ∈ b, c a ≠ c (.inr f)) then (1 : ℚ) else 0 := by
      apply Finset.expect_congr rfl
      intro c _
      unfold indicator
      apply if_congr _ rfl rfl
      have hnone : ∀ a ∈ (∅ : Finset (Box (n + 4) ⊕ Face n)), c a = c (.inr f) := by simp
      rw [and_iff_right hnone]
      constructor
      · intro h a ha
        obtain ⟨tile, ht, rfl⟩ := mem_image.mp ha
        exact h tile ht
      · intro h a ha
        exact h (.inl a) (mem_image_of_mem _ ha)
    _ = scanProbability := by
      rw [h, h₃]
      norm_num [scanProbability, ZMod.card]

def truncatedCount (n : ℕ) : ℚ :=
  𝔼 c : Box (n + 4) ⊕ Face n → ZMod 3,
    (Nat.card (monochromatic (truncatedBox n) c).ConnectedComponent : ℚ)

theorem truncatedCount_exact (n : ℕ) : truncatedCount n =
    baseCount n + 2 * ((n : ℚ) + 3) ^ 2 * scanProbability := by
  have h (c : Box (n + 4) ⊕ Face n → ZMod 3) := truncated_count c
  have hr := expect_restrict_sum (V := Box (n + 4)) (W := Face n) (K := ZMod 3)
    (fun c => (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ))
  unfold truncatedCount
  simp_rw [h, Nat.cast_add, expect_add_distrib]
  rw [hr, ← baseCount, expect_mono_count]
  simp only [expect_isolatedFace, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

def baseDensity (n : ℕ) : ℚ := baseCount n / ((n : ℚ) + 4)^2
def truncatedDensity (n : ℕ) : ℚ := truncatedCount n / (((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2)

theorem density_deficit (n : ℕ) : scanProbability - baseDensity n ≥
    ((n : ℚ) ^ 2 * wedgeProbability - (8 * n + 16) * (1 - scanProbability)) /
      ((n : ℚ) + 4) ^ 2 := by
  have hd : 0 < ((n : ℚ) + 4) ^ 2 := by positivity
  have h := baseCount_bound n
  change _ / _ ≤ scanProbability - baseCount n / _
  calc
    _ ≤ (scanProbability * ((n : ℚ) + 4)^2 - baseCount n) / ((n : ℚ) + 4)^2 := by
      apply div_le_div_of_nonneg_right _ hd.le
      have hnum : (n : ℚ)^2 * wedgeProbability - (8 * n + 16) * (1 - scanProbability) =
          scanProbability * ((n : ℚ) + 4)^2 -
            ((n : ℚ)^2 * (scanProbability - wedgeProbability) + ((n : ℚ) + 4)^2 - (n : ℚ)^2) := by
        ring
      rw [hnum]
      exact sub_le_sub_left h _
    _ = _ := by field_simp [hd.ne']

theorem density_gap_exact (n : ℕ) : truncatedDensity n - baseDensity n =
    (2 * ((n : ℚ) + 3)^2) / (((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2) *
      (scanProbability - baseDensity n) := by
  unfold truncatedDensity baseDensity
  rw [truncatedCount_exact]
  have h₁ : ((n : ℚ) + 4)^2 ≠ 0 := by positivity
  have h₂ : ((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2 ≠ 0 := by positivity
  field_simp [h₁, h₂]
  ring

theorem density_gap_of_large_box (n : ℕ) (hn : 10000 ≤ n) :
    (1 : ℚ) / 2000 ≤ truncatedDensity n - baseDensity n := by
  have dpos : 0 < ((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2 := by positivity
  have hw : (1 : ℚ) / 2 ≤
      (2 * ((n : ℚ) + 3)^2) / (((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2) := by
    rw [le_div_iff₀ dpos]
    nlinarith [show (0 : ℚ) ≤ n by positivity, sq_nonneg (n : ℚ)]
  have hs : (1 : ℚ) / 1000 ≤ scanProbability - baseDensity n := by
    refine le_trans ?_ (density_deficit n)
    rw [le_div_iff₀ (by positivity)]
    have hx : (10000 : ℚ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℚ) ≤ n := by positivity
    have hmul := mul_nonneg (sub_nonneg.mpr hx) hn₀
    have hsq : (10000 : ℚ) * n ≤ (n : ℚ)^2 := by linarith only [hmul]
    norm_num [wedgeProbability, scanProbability]
    linarith only [hsq, hx]
  rw [density_gap_exact]
  calc
    (1 : ℚ) / 2000 = (1 / 2) * (1 / 1000) := by norm_num
    _ ≤ _ := mul_le_mul hw hs (by norm_num) (by positivity)

theorem reciprocal_density_gap_of_large_box (n : ℕ) (hn : 10000 ≤ n) :
    (1 : ℚ) / 2000 ≤ (baseDensity n)⁻¹ - (truncatedDensity n)⁻¹ := by
  have hd : 0 < ((n : ℚ) + 4)^2 := by positivity
  have hbasePos : 0 < baseDensity n := by
    unfold baseDensity
    exact div_pos (lt_of_lt_of_le (by positivity) (baseCount_lower n)) hd
  have count_le (G : SimpleGraph (Box (n + 4))) :
      Nat.card G.ConnectedComponent ≤ Nat.card (Box (n + 4)) :=
    Nat.card_le_card_of_surjective G.connectedComponentMk (fun c => c.ind (fun v => ⟨v, rfl⟩))
  have hbaseLe : baseDensity n ≤ 1 := by
    unfold baseDensity
    apply (div_le_iff₀ hd).2
    have h := expect_mono
      (f := fun c : Box (n + 4) → ZMod 3 =>
        (Nat.card (monochromatic (triangularBox (n + 4)) c).ConnectedComponent : ℚ))
      (g := fun _ => (Nat.card (Box (n + 4)) : ℚ)) (by
        intro c
        exact_mod_cast count_le (monochromatic (triangularBox (n + 4)) c))
    simpa [baseCount, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, pow_two] using h
  have hcutLe : truncatedDensity n ≤ 1 := by
    unfold truncatedDensity
    have hden : 0 < ((n : ℚ) + 4)^2 + 2 * ((n : ℚ) + 3)^2 := by positivity
    apply (div_le_iff₀ hden).2
    rw [one_mul, truncatedCount_exact]
    have hbc := (div_le_iff₀ hd).1 hbaseLe
    have hsc : scanProbability ≤ 1 := by norm_num [scanProbability]
    linarith [mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2 * ((n : ℚ) + 3)^2 by positivity)]
  have hg := density_gap_of_large_box n hn
  have hcutPos : 0 < truncatedDensity n := by linarith
  have hp : 0 < baseDensity n * truncatedDensity n := mul_pos hbasePos hcutPos
  have hprod := mul_le_mul hbaseLe hcutLe hcutPos.le (show (0 : ℚ) ≤ 1 by norm_num)
  have heq : (baseDensity n)⁻¹ - (truncatedDensity n)⁻¹ =
      (truncatedDensity n - baseDensity n) / (baseDensity n * truncatedDensity n) := by
    field_simp [hbasePos.ne', hcutPos.ne']
  rw [heq, le_div_iff₀ hp]
  have hscaled : (1 : ℚ) / 2000 * (baseDensity n * truncatedDensity n) ≤ 1 / 2000 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (show (0 : ℚ) ≤ 1 / 2000 by norm_num)
  exact hscaled.trans hg

end Truncation

section BoxPartition

open Finset Fintype

theorem expect_restrict_embedding {V W K : Type} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W]
    [Fintype K] [Nonempty K] (e : V ↪ W) (f : (V → K) → ℚ) :
    (𝔼 c : W → K, f (c ∘ e)) = 𝔼 c : V → K, f c := by
  classical
  let U := {w : W // w ∉ Set.range e}
  let := Fintype.ofFinite U
  let equiv : V ⊕ U ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl U)).trans
      (Equiv.sumCompl (fun w => w ∈ Set.range e))
  calc
    _ = 𝔼 c : V ⊕ U → K, f (c ∘ Sum.inl) :=
      Fintype.expect_equiv (Equiv.arrowCongr equiv.symm (Equiv.refl K)) _ _ (fun _ => rfl)
    _ = _ := expect_restrict_sum f

theorem componentCount_cover {V I : Type} {W : I → Type} [Finite V] [∀ i, Finite (W i)] [Fintype I]
    (G : SimpleGraph V) (subgraphs : ∀ i, SimpleGraph (W i)) (hom : ∀ i, subgraphs i →g G)
    (uncovered : V → Prop) (cover : ∀ v, ¬ uncovered v → ∃ i w, hom i w = v) :
    Nat.card G.ConnectedComponent ≤
      (∑ i, Nat.card (subgraphs i).ConnectedComponent) + Nat.card {v // uncovered v} := by
  classical
  let := fun i : I => Fintype.ofFinite (subgraphs i).ConnectedComponent
  let := Fintype.ofFinite {v // uncovered v}
  let f : (Σ i, (subgraphs i).ConnectedComponent) ⊕ {v // uncovered v} → G.ConnectedComponent :=
    Sum.elim (fun c => c.2.map (hom c.1)) (fun v => G.connectedComponentMk v.1)
  have h : Function.Surjective f := by
    intro c
    refine c.ind fun v => ?_
    by_cases hu : uncovered v
    · exact ⟨.inr ⟨v, hu⟩, rfl⟩
    · obtain ⟨i, w, hw⟩ := cover v hu
      exact ⟨.inl ⟨i, (subgraphs i).connectedComponentMk w⟩, congrArg G.connectedComponentMk hw⟩
  simpa only [Nat.card_sum, Nat.card_sigma] using Nat.card_le_card_of_surjective f h

private def blockCoordinate {m n : ℕ} (i : Fin (n / m)) (a : Fin m) : Fin n :=
  ⟨i.val * m + a.val, by
    calc
      i.val * m + a.val < (i.val + 1) * m := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ (n / m) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      _ ≤ n := Nat.div_mul_le_self _ _⟩

private def blockEmbedding {m n : ℕ} (i : Box (n / m)) : Box m ↪ Box n where
  toFun a := (blockCoordinate i.1 a.1, blockCoordinate i.2 a.2)
  inj' := by
    intro a b h
    have hx := congrArg (fun v : Box n => v.1.val) h
    have hy := congrArg (fun v : Box n => v.2.val) h
    apply Prod.ext <;> apply Fin.ext
    · change i.1.val * m + a.1.val = i.1.val * m + b.1.val at hx
      omega
    · change i.2.val * m + a.2.val = i.2.val * m + b.2.val at hy
      omega

private theorem block_displacement {m n : ℕ} (i : Box (n / m)) (a b : Box m) :
    displacement (blockEmbedding i a) (blockEmbedding i b) = displacement a b := by
  ext <;> simp [displacement, position, blockEmbedding, blockCoordinate, Nat.cast_add]

private def inFullBlock {n : ℕ} (m : ℕ) (v : Box n) : Prop :=
  v.1.val < (n / m) * m ∧ v.2.val < (n / m) * m

private theorem block_cover {m n : ℕ} (hm : 0 < m) (v : Box n) (hv : inFullBlock m v) :
    ∃ (i : Box (n / m)) (a : Box m), blockEmbedding i a = v := by
  refine ⟨(⟨v.1.val / m, (Nat.div_lt_iff_lt_mul hm).2 hv.1⟩,
           ⟨v.2.val / m, (Nat.div_lt_iff_lt_mul hm).2 hv.2⟩),
          (⟨v.1.val % m, Nat.mod_lt _ hm⟩, ⟨v.2.val % m, Nat.mod_lt _ hm⟩), ?_⟩
  apply Prod.ext <;> apply Fin.ext
  · change v.1.val / m * m + v.1.val % m = v.1.val
    rw [Nat.mul_comm (v.1.val / m), Nat.div_add_mod]
  · change v.2.val / m * m + v.2.val % m = v.2.val
    rw [Nat.mul_comm (v.2.val / m), Nat.div_add_mod]

private theorem card_uncovered (m n : ℕ) :
    Nat.card {v : Box n // ¬ inFullBlock m v} = n^2 - ((n / m) * m)^2 := by
  classical
  let w := (n / m) * m
  let equiv : {v : Box n // inFullBlock m v} ≃ Box w :=
    { toFun := fun v => (⟨v.val.1.val, v.property.1⟩, ⟨v.val.2.val, v.property.2⟩)
      invFun := fun a => ⟨(⟨a.1.val, a.1.isLt.trans_le (Nat.div_mul_le_self _ _)⟩,
                           ⟨a.2.val, a.2.isLt.trans_le (Nat.div_mul_le_self _ _)⟩), a.1.isLt, a.2.isLt⟩
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by rintro ⟨_, _⟩; rfl }
  have h : Fintype.card {v : Box n // inFullBlock m v} = w^2 := by
    rw [Fintype.card_congr equiv]
    simp [pow_two]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, h]
  simp [pow_two, w]

private theorem baseCount_partition (l n : ℕ) :
    baseCount n ≤ (((n + 4) / (l + 4) : ℕ) : ℚ)^2 * baseCount l +
      ((n : ℚ) + 4)^2 - (((((n + 4) / (l + 4)) * (l + 4)) : ℕ) : ℚ)^2 := by
  classical
  let m := l + 4
  let N := n + 4
  let B := Box (N / m)
  let leftover := {v : Box N // ¬ inFullBlock m v}
  let whole (c : Box N → ZMod 3) := monochromatic (triangularBox N) c
  let block (c : Box N → ZMod 3) (i : B) :=
    monochromatic (triangularBox m) (c ∘ blockEmbedding i)
  have h (c : Box N → ZMod 3) : Nat.card (whole c).ConnectedComponent ≤
      (∑ i, Nat.card (block c i).ConnectedComponent) + Nat.card leftover := by
    let φ (i : B) : block c i →g whole c := ⟨blockEmbedding i, by
      intro a b hab
      exact ⟨by change displacement (blockEmbedding i a) (blockEmbedding i b) ∈ directions
                rw [block_displacement]
                exact hab.1, hab.2⟩⟩
    exact componentCount_cover (whole c) (block c) φ (fun v => ¬ inFullBlock m v)
      (fun v hv => block_cover (by dsimp [m]; omega) v (not_not.mp hv))
  have he := expect_mono (f := fun c => (Nat.card (whole c).ConnectedComponent : ℚ))
    (g := fun c => (∑ i, (Nat.card (block c i).ConnectedComponent : ℚ)) + (Nat.card leftover : ℚ))
    (by intro c; exact_mod_cast h c)
  rw [expect_add_distrib, Finset.expect_sum_comm, Fintype.expect_const] at he
  have hblock (i : B) : (𝔼 c, (Nat.card (block c i).ConnectedComponent : ℚ)) = baseCount l := by
    simpa only [block, baseCount] using (expect_restrict_embedding (blockEmbedding i)
      (fun c : Box m → ZMod 3 => (Nat.card (monochromatic (triangularBox m) c).ConnectedComponent : ℚ)))
  have hB : Fintype.card B = (N / m)^2 := by simp [B, pow_two]
  simp only [hblock, sum_const, card_univ, nsmul_eq_mul, hB] at he
  have hr : ((N / m) * m)^2 ≤ N^2 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
  change baseCount n ≤ _ at he
  rw [show Nat.card leftover = _ from card_uncovered m N, Nat.cast_sub hr] at he
  push_cast [N, m] at he ⊢
  convert he using 1
  ring

private theorem baseDensity_partition (l n : ℕ) :
    baseDensity n ≤ baseDensity l + 2 * ((l : ℚ) + 4) / ((n : ℚ) + 4) := by
  let M : ℚ := (l : ℚ) + 4
  let N : ℚ := (n : ℚ) + 4
  let q : ℚ := (((n + 4) / (l + 4) : ℕ) : ℚ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcovered : q * M ≤ N := by
    dsimp [q, M, N]
    exact_mod_cast Nat.div_mul_le_self (n + 4) (l + 4)
  have hrest : N < q * M + M := by
    dsimp [q, M, N]
    have hmod := Nat.mod_lt (n + 4) (show 0 < l + 4 by omega)
    have hdecomp := Nat.div_add_mod (n + 4) (l + 4)
    rw [Nat.mul_comm (l + 4)] at hdecomp
    have ht : n + 4 < (n + 4) / (l + 4) * (l + 4) + (l + 4) := by omega
    exact_mod_cast ht
  have hnon : 0 ≤ baseDensity l := by
    apply div_nonneg _ (by positivity)
    exact le_trans (by positivity) (baseCount_lower l)
  have hcount : baseCount l = baseDensity l * M^2 := (div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')).symm
  have hpart : baseCount n ≤ q^2 * baseCount l + N^2 - (q * M)^2 := by
    simpa [q, M, N, Nat.cast_mul, Nat.cast_add] using baseCount_partition l n
  change baseCount n / N^2 ≤ baseDensity l + 2 * M / N
  rw [div_le_iff₀ (pow_pos hN _)]
  calc
    _ ≤ q^2 * baseCount l + N^2 - (q * M)^2 := hpart
    _ = (q*M)^2 * baseDensity l + (N - q*M) * (N + q*M) := by rw [hcount]; ring
    _ ≤ N^2 * baseDensity l + M * (2*N) :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hq hM.le) hcovered _) hnon)
        (mul_le_mul (by linarith only [hrest]) (by linarith only [hcovered])
          (by positivity) hM.le)
    _ = _ := by field_simp [hN.ne']

end BoxPartition

section Limits

open Filter
open scoped Topology

private def reciprocalSide (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

private theorem reciprocalSide_tendsto : Tendsto reciprocalSide atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => n + 4) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 4) tendsto_id
  unfold reciprocalSide
  simpa [Function.comp_def] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h

theorem baseDensity_converges : ∃ ρ : ℝ, Tendsto (fun n => (baseDensity n : ℝ)) atTop (𝓝 ρ) := by
  let d (n : ℕ) : ℝ := baseDensity n
  let ρ := sInf (Set.range d)
  have hb : BddBelow (Set.range d) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h : 0 ≤ baseDensity n := by
      apply div_nonneg _ (by positivity)
      exact le_trans (by positivity) (baseCount_lower n)
    change (0 : ℝ) ≤ (baseDensity n : ℝ)
    exact_mod_cast h
  refine ⟨ρ, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (csInf_le hb ⟨n, rfl⟩)
  · intro b hb'
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := exists_lt_of_csInf_lt (Set.range_nonempty d) hb'
    have he : Tendsto (fun n => d l + (2 * ((l : ℝ) + 4)) * reciprocalSide n) atTop (𝓝 (d l)) := by
      simpa using ((reciprocalSide_tendsto.const_mul (2 * ((l : ℝ) + 4))).const_add (d l))
    refine (he.eventually (Iio_mem_nhds hl)).mono fun n hn => lt_of_le_of_lt ?_ hn
    have h := Rat.cast_mono (K := ℝ) (baseDensity_partition l n)
    push_cast at h
    simpa [d, reciprocalSide, div_eq_mul_inv] using h

private def limitDeficit (n : ℕ) : ℝ :=
  (1 - 4 * reciprocalSide n)^2 * (wedgeProbability : ℝ) -
    (8 * reciprocalSide n - 16 * (reciprocalSide n)^2) * (1 - (scanProbability : ℝ))

private theorem limitDeficit_le (n : ℕ) :
    limitDeficit n ≤ (scanProbability : ℝ) - (baseDensity n : ℝ) := by
  have h : ((n : ℝ)^2 * (wedgeProbability : ℝ) - (8 * n + 16) * (1 - (scanProbability : ℝ))) /
      ((n : ℝ) + 4)^2 ≤ (scanProbability : ℝ) - (baseDensity n : ℝ) := by
    exact_mod_cast density_deficit n
  refine le_trans (le_of_eq ?_) h
  unfold limitDeficit reciprocalSide
  have hd : (n : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hd]
  ring

private theorem limitDeficit_tendsto : Tendsto limitDeficit atTop (𝓝 (wedgeProbability : ℝ)) := by
  have hu := reciprocalSide_tendsto
  unfold limitDeficit
  simpa using
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hu.const_mul (4 : ℝ))).pow 2).mul_const (wedgeProbability : ℝ)).sub
      (((hu.const_mul (8 : ℝ)).sub ((hu.pow 2).const_mul (16 : ℝ))).mul_const
        (1 - (scanProbability : ℝ)))

private def faceWeight (n : ℕ) : ℝ :=
  2 * (1 - reciprocalSide n)^2 / (1 + 2 * (1 - reciprocalSide n)^2)

private theorem faceWeight_tendsto : Tendsto faceWeight atTop (𝓝 (2 / 3 : ℝ)) := by
  have hu := reciprocalSide_tendsto
  have hv : Tendsto (fun n => 2 * (1 - reciprocalSide n)^2) atTop (𝓝 (2 : ℝ)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hu).pow 2).const_mul (2 : ℝ)
  unfold faceWeight
  have hdiv : Tendsto
      (fun n => 2 * (1 - reciprocalSide n)^2 / (1 + 2 * (1 - reciprocalSide n)^2))
      atTop (𝓝 ((2 : ℝ) / (1 + 2))) :=
    hv.div ((tendsto_const_nhds (x := (1 : ℝ))).add hv) (by norm_num)
  convert hdiv using 2
  norm_num

private theorem faceWeight_identity (n : ℕ) : faceWeight n =
    2 * ((n : ℝ) + 3)^2 / (((n : ℝ) + 4)^2 + 2 * ((n : ℝ) + 3)^2) := by
  unfold faceWeight reciprocalSide
  have hd : (n : ℝ) + 4 ≠ 0 := by positivity
  have h₁ : 1 + 2 * (1 - 1 / ((n : ℝ) + 4)) ^ 2 ≠ 0 := by positivity
  have h₂ : ((n : ℝ) + 4)^2 + 2 * ((n : ℝ) + 3)^2 ≠ 0 := by positivity
  field_simp [hd, h₁, h₂]
  ring

theorem reciprocal_density_limit_gap {ρ : ℝ}
    (hbase : Tendsto (fun n => (baseDensity n : ℝ)) atTop (𝓝 ρ)) :
    let ρ' := (ρ + 2 * (scanProbability : ℝ)) / 3
    Tendsto (fun n => (truncatedDensity n : ℝ)) atTop (𝓝 ρ') ∧
      0 < ρ ∧ 0 < ρ' ∧ (32 : ℝ) / 2187 ≤ ρ⁻¹ - ρ'⁻¹ := by
  dsimp only
  let s : ℝ := scanProbability
  let t : ℝ := wedgeProbability
  let ρ' := (ρ + 2 * s) / 3
  have hdef : t ≤ s - ρ := le_of_tendsto_of_tendsto' limitDeficit_tendsto
    (tendsto_const_nhds.sub hbase) limitDeficit_le
  have heq (n : ℕ) : (truncatedDensity n : ℝ) = (baseDensity n : ℝ) +
      faceWeight n * (s - (baseDensity n : ℝ)) := by
    have h : (truncatedDensity n : ℝ) - (baseDensity n : ℝ) =
        (2 * ((n : ℝ) + 3)^2) / (((n : ℝ) + 4)^2 + 2 * ((n : ℝ) + 3)^2) *
          (s - (baseDensity n : ℝ)) := by
      have hc := congrArg (fun x : ℚ => (x : ℝ)) (density_gap_exact n)
      push_cast at hc
      exact hc
    rw [← faceWeight_identity] at h
    linarith
  have hcut : Tendsto (fun n => (truncatedDensity n : ℝ)) atTop (𝓝 ρ') := by
    have h := hbase.add (faceWeight_tendsto.mul ((tendsto_const_nhds (x := s)).sub hbase))
    have hid : ρ + 2 / 3 * (s - ρ) = ρ' := by unfold ρ'; ring
    rw [← hid]
    exact h.congr (fun n => (heq n).symm)
  have hlow (n : ℕ) : ((2 : ℝ) / 3)^6 ≤ (baseDensity n : ℝ) := by
    have h : ((2 : ℚ) / 3)^6 ≤ baseDensity n := by
      unfold baseDensity
      exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using baseCount_lower n)
    have hc : ((((2 : ℚ) / 3)^6 : ℚ) : ℝ) ≤ (baseDensity n : ℝ) := Rat.cast_mono h
    push_cast at hc
    exact hc
  have hlo := ge_of_tendsto' hbase hlow
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hlo
  have ht : 0 < t := by norm_num [t, wedgeProbability]
  have hs : 0 < s := by norm_num [s, scanProbability]
  have hgap : (2 : ℝ) / 3 * t ≤ ρ' - ρ := by unfold ρ'; linarith
  have hρ' : 0 < ρ' := by unfold ρ'; positivity
  have hprod : ρ * ρ' ≤ s^2 := by
    have h₁ : ρ ≤ s := by linarith
    have h₂ : ρ' ≤ s := by unfold ρ'; linarith
    calc
      ρ * ρ' ≤ s * s := mul_le_mul h₁ h₂ hρ'.le hs.le
      _ = s^2 := by ring
  refine ⟨hcut, hρ, hρ', ?_⟩
  have hidentity : (32 : ℝ) / 2187 * s^2 = (2 / 3) * t := by
    norm_num [s, t, scanProbability, wedgeProbability]
  have hrewrite : ρ⁻¹ - ρ'⁻¹ = (ρ' - ρ) / (ρ * ρ') := by
    field_simp [hρ.ne', hρ'.ne']
  rw [hrewrite, le_div_iff₀ (mul_pos hρ hρ')]
  calc
    _ ≤ (32 : ℝ) / 2187 * s^2 := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := hidentity
    _ ≤ _ := hgap

theorem three_color_asymptotic_reciprocal_gap : ∃ ρ ρ' : ℝ,
    Tendsto (fun n => (baseDensity n : ℝ)) atTop (𝓝 ρ) ∧
    Tendsto (fun n => (truncatedDensity n : ℝ)) atTop (𝓝 ρ') ∧
    0 < ρ ∧ 0 < ρ' ∧ (32 : ℝ) / 2187 ≤ ρ⁻¹ - ρ'⁻¹ := by
  obtain ⟨ρ, hρ⟩ := baseDensity_converges
  exact ⟨ρ, (ρ + 2 * (scanProbability : ℝ)) / 3, hρ, reciprocal_density_limit_gap hρ⟩

end Limits

section TileSampling

open Finset

inductive TruncatedTile where
  | original (site : LatticePoint)
  | inserted (square : LatticePoint) (orientation : Bool)
  deriving DecidableEq

def baseNeighbors (v : LatticePoint) : Finset LatticePoint := directions.image (v + ·)

def cutNeighbors : TruncatedTile → Finset TruncatedTile
  | .original v => (baseNeighbors v).image TruncatedTile.original ∪
      (univ : Finset Bool).biUnion fun t =>
        (faceCorners t).image fun i => .inserted (v - cornerOffset i) t
  | .inserted a t => (faceCorners t).image fun i => .original (a + cornerOffset i)

def twoEdgeWalks {V : Type*} [DecidableEq V] (nbr : V → Finset V) (v : V) : ℕ :=
  ∑ a ∈ nbr v, ((nbr a) \ insert v (nbr v)).card

theorem local_path_counts :
    (baseNeighbors 0).card = 6 ∧ twoEdgeWalks baseNeighbors 0 = 18 ∧
    (cutNeighbors (.original 0)).card = 12 ∧ twoEdgeWalks cutNeighbors (.original 0) = 42 ∧
    (cutNeighbors (.inserted 0 false)).card = 3 ∧ twoEdgeWalks cutNeighbors (.inserted 0 false) = 27 ∧
    (cutNeighbors (.inserted 0 true)).card = 3 ∧ twoEdgeWalks cutNeighbors (.inserted 0 true) = 27 := by
  decide

theorem thirty_color_gap_from_path_bounds (base cut : ℚ)
    (hbase : base ≤ 1 + 6 * (1 / 30) + 18 * (1 / 30)^2 + 150 * (1 / 30)^3 / (1 - 5 * (1 / 30)))
    (hcut : 1 + 6 * (1 / 30) + 32 * (1 / 30)^2 - 176 * (1 / 30)^3 ≤ cut) :
    (64 : ℚ) / 27000 ≤ cut - base := by
  norm_num at hbase hcut ⊢
  linarith

end TileSampling

section Concentration

open Finset Fintype

private theorem real_expect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : (𝔼 x, f x) ≤ 𝔼 x, g x := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

private theorem expect_abs_diff_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {f g : Ω → ℝ} {d : ℝ} (h : ∀ x, |f x - g x| ≤ d) :
    |(𝔼 x, f x) - (𝔼 x, g x)| ≤ d := by
  rw [abs_le, ← expect_sub_distrib]
  constructor
  · simpa only [Fintype.expect_const] using
      (real_expect_mono (f := fun _ => -d) (fun x => (abs_le.mp (h x)).1))
  · simpa only [Fintype.expect_const] using
      (real_expect_mono (g := fun _ => d) (fun x => (abs_le.mp (h x)).2))

private theorem expect_cons {K : Type*} [Fintype K] {n : ℕ} (f : (Fin (n + 1) → K) → ℝ) :
    (𝔼 w, f w) = 𝔼 c : Fin n → K, 𝔼 a : K, f (Fin.cons a c) := by
  let e : ((Fin n → K) × K) ≃ (Fin (n + 1) → K) :=
    (Equiv.prodComm (Fin n → K) K).trans (Fin.consEquiv fun _ => K)
  calc
    _ = 𝔼 p : (Fin n → K) × K, f (Fin.cons p.2 p.1) :=
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by rw [← univ_product_univ, Finset.expect_product]

def CoordinateBound {I K : Type*} (f : (I → K) → ℝ) (d : ℝ) : Prop :=
  ∀ (i : I) (a b : I → K), (∀ j ≠ i, a j = b j) → |f a - f b| ≤ d

private theorem conditional_second_moment {K : Type*} [Fintype K] [Nonempty K]
    (u d : ℝ) (v : K → ℝ) (hmean : (𝔼 a, v a) = 0) (hbound : ∀ a, |v a| ≤ d) :
    (𝔼 a, (u + v a)^2) ≤ u^2 + d^2 := by
  have hsq (a : K) : (v a)^2 ≤ d^2 := sq_le_sq' (abs_le.mp (hbound a)).1 (abs_le.mp (hbound a)).2
  have heq (a : K) : (u + v a)^2 = u^2 + (2*u)*v a + (v a)^2 := by ring
  simp_rw [heq, expect_add_distrib, ← mul_expect, Fintype.expect_const, hmean, mul_zero, add_zero]
  exact add_le_add (le_refl _) (by simpa only [Fintype.expect_const] using
    (real_expect_mono (g := fun _ => d^2) hsq))

private theorem conditional_fourth_moment {K : Type*} [Fintype K] [Nonempty K]
    (u d : ℝ) (v : K → ℝ) (hmean : (𝔼 a, v a) = 0) (hbound : ∀ a, |v a| ≤ d) :
    (𝔼 a, (u + v a)^4) ≤ u^4 + 8*d^2*u^2 + 3*d^4 := by
  have hb (a : K) : (u + v a)^4 ≤ u^4 + (4*u^3)*v a + 8*d^2*u^2 + 3*d^4 := by
    have h₂ : v a ^ 2 ≤ d^2 := sq_le_sq' (abs_le.mp (hbound a)).1 (abs_le.mp (hbound a)).2
    have h₄ : (v a ^ 2)^2 ≤ (d^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h₂ _
    have hmul := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*u^2 by positivity)
    nlinarith only [h₄, hmul, sq_nonneg (v a * (u - v a))]
  have he := real_expect_mono hb
  simp_rw [expect_add_distrib, ← mul_expect, hmean, mul_zero, add_zero, Fintype.expect_const] at he
  exact he

theorem bounded_moments_fin {K : Type*} [Fintype K] [Nonempty K] (d : ℝ) (hd : 0 ≤ d)
    (n : ℕ) (f : (Fin n → K) → ℝ) (h : CoordinateBound f d) :
    let μ := 𝔼 c, f c
    (𝔼 c, (f c - μ)^2) ≤ (n : ℝ)*d^2 ∧
      (𝔼 c, (f c - μ)^4) ≤ 4*(n : ℝ)^2*d^4 := by
  induction n with
  | zero =>
    have he (c : Fin 0 → K) : f c = f Fin.elim0 := congrArg f (Subsingleton.elim c Fin.elim0)
    simp [he]
  | succ n ih =>
    let g (c : Fin n → K) := 𝔼 a : K, f (Fin.cons a c)
    let μ := 𝔼 c, g c
    let u (c : Fin n → K) := g c - μ
    let v (c : Fin n → K) (a : K) := f (Fin.cons a c) - g c
    have hμ : (𝔼 c, f c) = μ := expect_cons f
    have hgv : CoordinateBound g d := by
      intro i a b hsame
      apply expect_abs_diff_le (f := fun k : K => f (Fin.cons k a))
        (g := fun k : K => f (Fin.cons k b))
      intro k
      apply h i.succ
      intro j hj
      refine Fin.cases (by simp) (fun j' => ?_) j hj
      intro hne
      simpa only [Fin.cons_succ] using hsame j' (fun he => hne (congrArg Fin.succ he))
    have hm (c : Fin n → K) : (𝔼 a, v c a) = 0 := by
      simp [v, g, expect_sub_distrib]
    have hb (c : Fin n → K) (a : K) : |v c a| ≤ d := by
      have he := expect_abs_diff_le (f := fun _ : K => f (Fin.cons a c))
        (g := fun b : K => f (Fin.cons b c)) (d := d) (by
          intro b
          apply h 0
          intro j hj
          refine Fin.cases (fun h₀ => (h₀ rfl).elim) (fun _ _ => by simp) j hj)
      simpa only [Fintype.expect_const, v, g] using he
    have hsum (c : Fin n → K) (a : K) : f (Fin.cons a c) - μ = u c + v c a := by
      dsimp [u, v]
      ring
    obtain ⟨h₂, h₄⟩ := ih g hgv
    change (𝔼 c, (g c - μ)^2) ≤ (n : ℝ)*d^2 at h₂
    change (𝔼 c, (g c - μ)^4) ≤ 4*(n : ℝ)^2*d^4 at h₄
    dsimp only
    rw [hμ, expect_cons (fun c => (f c - μ)^2), expect_cons (fun c => (f c - μ)^4)]
    simp_rw [hsum]
    constructor
    · have hstep := real_expect_mono (fun c => conditional_second_moment (u c) d (v c) (hm c) (hb c))
      rw [expect_add_distrib, Fintype.expect_const] at hstep
      exact le_trans hstep (by
        change (𝔼 c, (g c - μ)^2) + d^2 ≤ _
        push_cast
        linarith only [h₂])
    · have hstep := real_expect_mono (fun c => conditional_fourth_moment (u c) d (v c) (hm c) (hb c))
      simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at hstep
      refine le_trans hstep ?_
      change (𝔼 c, (g c - μ)^4) + 8*d^2*(𝔼 c, (g c - μ)^2) + 3*d^4 ≤ _
      have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*d^2 by positivity)
      push_cast
      nlinarith only [h₂', h₄, pow_nonneg hd 4]

theorem bounded_fourth_moment {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [Nonempty K] {f : (I → K) → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : CoordinateBound f d) :
    (𝔼 c, (f c - (𝔼 w, f w))^4) ≤ 4*(Fintype.card I : ℝ)^2*d^4 := by
  let e := Fintype.equivFin I
  let f' (w : Fin (Fintype.card I) → K) := f (w ∘ e)
  let enc := Equiv.arrowCongr e (Equiv.refl K)
  have henc (c : I → K) : f' (enc c) = f c := by
    apply congrArg f
    funext i
    simp [enc, Equiv.arrowCongr_apply]
  have hb : CoordinateBound f' d := by
    intro i a b hsame
    refine h (e.symm i) (a ∘ e) (b ∘ e) ?_
    intro j hj
    exact hsame (e j) (fun he => hj (e.apply_eq_iff_eq.mp (he.trans (e.apply_symm_apply i).symm)))
  have hμ : (𝔼 c, f c) = 𝔼 w, f' w :=
    Fintype.expect_equiv enc _ _ (fun c => (henc c).symm)
  rw [hμ]
  have he :
      (𝔼 c, (f c - (𝔼 w, f' w))^4) = 𝔼 w, (f' w - (𝔼 z, f' z))^4 :=
    Fintype.expect_equiv enc _ _ (fun c => by rw [henc])
  exact he.trans_le (bounded_moments_fin d hd _ f' hb).2

end Concentration

section Recoloring

open Finset

theorem componentCount_le_of_incident_edges {V : Type*} [Finite V]
    {G H : SimpleGraph V} (hle : G ≤ H) (v : V) (s : Finset V)
    (hadj : ∀ a b, H.Adj a b → G.Adj a b ∨ (a = v ∧ b ∈ s) ∨ (b = v ∧ a ∈ s)) :
    Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent + s.card := by
  classical
  let := Fintype.ofFinite H.ConnectedComponent
  let := Fintype.ofFinite (↑s : Type _)
  let included : G →g H := Hom.ofLE hle
  let special (c : G.ConnectedComponent) := ∃ w ∈ s, G.connectedComponentMk w = c
  let label (c : G.ConnectedComponent) := if special c then G.connectedComponentMk v else c
  have label_v : label (G.connectedComponentMk v) = G.connectedComponentMk v := by
    simp [label]
  have label_mem (w : V) (hw : w ∈ s) : label (G.connectedComponentMk w) = G.connectedComponentMk v := by
    have h : special (G.connectedComponentMk w) := ⟨w, hw, rfl⟩
    exact if_pos h
  have label_eq {a b} (h : H.Adj a b) : label (G.connectedComponentMk a) = label (G.connectedComponentMk b) := by
    rcases hadj a b h with hg | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact congrArg label (ConnectedComponent.sound hg.reachable)
    · rw [label_v, label_mem _ hb]
    · rw [label_v, label_mem _ ha]
  have label_walk {a b} (p : H.Walk a b) : label (G.connectedComponentMk a) = label (G.connectedComponentMk b) := by
    induction p with
    | nil => rfl
    | cons adj _ ih => exact (label_eq adj).trans ih
  let collapse (c : H.ConnectedComponent) := c.lift
    (fun x => label (G.connectedComponentMk x)) (fun _ _ p _ => label_walk p)
  have hcollapse (c : G.ConnectedComponent) : collapse (c.map included) = label c :=
    c.ind (fun _ => rfl)
  let f (c : G.ConnectedComponent) : H.ConnectedComponent ⊕ (↑s : Type _) :=
    if hc : special c then .inr ⟨hc.choose, hc.choose_spec.1⟩ else .inl (c.map included)
  have hf : Function.Injective f := by
    intro a b hab
    by_cases ha : special a <;> by_cases hb : special b
    · have hw : ha.choose = hb.choose := by
        simpa only [f, dif_pos ha, dif_pos hb, Sum.inr.injEq, Subtype.mk.injEq] using hab
      exact ha.choose_spec.2.symm.trans ((congrArg G.connectedComponentMk hw).trans hb.choose_spec.2)
    · simp only [f, dif_pos ha, dif_neg hb, reduceCtorEq] at hab
    · simp only [f, dif_neg ha, dif_pos hb, reduceCtorEq] at hab
    · have hc : a.map included = b.map included := by
        simpa only [f, dif_neg ha, dif_neg hb, Sum.inl.injEq] using hab
      simpa only [hcollapse, label, if_neg ha, if_neg hb] using congrArg collapse hc
  simpa only [Nat.card_sum, Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f hf

theorem monochromatic_count_coordinateBound {V K : Type*} [Finite V] (G : SimpleGraph V)
    (s : V → Finset V) (hs : ∀ v w, G.Adj v w → w ∈ s v)
    {d : ℕ} (hd : ∀ v, (s v).card ≤ d) :
    CoordinateBound (fun c : V → K => (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) d := by
  intro v a b hsame
  let A := monochromatic G a
  let B := monochromatic G b
  let U := A ⊔ B
  let E : V → V → Prop := fun x y => (x = v ∧ y ∈ s v) ∨ (y = v ∧ x ∈ s v)
  have extra (M : SimpleGraph V) (hM : ∀ x y, x ≠ v → y ≠ v → U.Adj x y → M.Adj x y)
      (x y) (hxy : U.Adj x y) : M.Adj x y ∨ E x y := by
    have hg : G.Adj x y := (SimpleGraph.sup_adj A B x y).mp hxy |>.elim And.left And.left
    by_cases hx : x = v
    · exact Or.inr (Or.inl ⟨hx, hs v y (hx ▸ hg)⟩)
    · by_cases hy : y = v
      · exact Or.inr (Or.inr ⟨hy, hs v x (hy ▸ hg.symm)⟩)
      · exact Or.inl (hM x y hx hy hxy)
  have sameOff (x y) (hx : x ≠ v) (hy : y ≠ v) : A.Adj x y ↔ B.Adj x y := by
    change (G.Adj x y ∧ a x = a y) ↔ (G.Adj x y ∧ b x = b y)
    rw [hsame x hx, hsame y hy]
  have hA : Nat.card A.ConnectedComponent ≤ Nat.card U.ConnectedComponent + (s v).card :=
    componentCount_le_of_incident_edges le_sup_left v (s v) (extra A (fun x y hx hy he =>
      ((SimpleGraph.sup_adj A B x y).mp he).elim id (sameOff x y hx hy).mpr))
  have hB : Nat.card B.ConnectedComponent ≤ Nat.card U.ConnectedComponent + (s v).card :=
    componentCount_le_of_incident_edges le_sup_right v (s v) (extra B (fun x y hx hy he =>
      ((SimpleGraph.sup_adj A B x y).mp he).elim (sameOff x y hx hy).mp id))
  have hleA : Nat.card U.ConnectedComponent ≤ Nat.card A.ConnectedComponent :=
    Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE (le_sup_left : A ≤ U))
  have hleB : Nat.card U.ConnectedComponent ≤ Nat.card B.ConnectedComponent :=
    Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE (le_sup_right : B ≤ U))
  change |(Nat.card A.ConnectedComponent : ℝ) - (Nat.card B.ConnectedComponent : ℝ)| ≤ (d : ℝ)
  apply abs_le.mpr
  constructor
  · have hnat : Nat.card B.ConnectedComponent ≤ Nat.card A.ConnectedComponent + d := by
      have hh := hd v
      omega
    have hc : (Nat.card B.ConnectedComponent : ℝ) ≤ Nat.card A.ConnectedComponent + (d : ℝ) := by exact_mod_cast hnat
    linarith only [hc]
  · have hnat : Nat.card A.ConnectedComponent ≤ Nat.card B.ConnectedComponent + d := by
      have hh := hd v
      omega
    have hc : (Nat.card A.ConnectedComponent : ℝ) ≤ Nat.card B.ConnectedComponent + (d : ℝ) := by exact_mod_cast hnat
    linarith only [hc]

end Recoloring

section AverageSize

open Finset Fintype Filter
open scoped Topology

private theorem abs_expect_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (a : ℝ) : |(𝔼 x, f x) - a| ≤ 𝔼 x, |f x - a| := by
  apply abs_le.mpr
  constructor
  · have he := real_expect_mono (fun x => neg_abs_le (f x - a))
    simpa only [expect_neg_distrib, expect_sub_distrib, Fintype.expect_const] using he
  · have he := real_expect_mono (fun x => le_abs_self (f x - a))
    simpa only [expect_sub_distrib, Fintype.expect_const] using he

private theorem reciprocal_error_bound {N ρ μ x ε δ : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hμ : ρ/2 ≤ μ) (hx : N⁻¹ ≤ x)
    (hε : 0 < ε) (hδ : 0 < δ) (hδρ : δ ≤ ρ/4) (hδε : δ ≤ ε * ρ^2 / 16) :
    |x⁻¹ - μ⁻¹| ≤ ε/2 + ((N + 2/ρ)/δ^4) * (x - μ)^4 := by
  have hx₀ : 0 < x := (inv_pos.mpr hN).trans_le hx
  have hμ₀ : 0 < μ := (by positivity : (0 : ℝ) < ρ/2).trans_le hμ
  have hfactor : 0 ≤ (N + 2/ρ)/δ^4 := by positivity
  by_cases hclose : |x - μ| ≤ δ
  · have hxρ : ρ/4 ≤ x := by linarith only [(abs_le.mp hclose).1, hδρ, hμ]
    have hprod : ρ^2/8 ≤ x*μ := by
      calc
        _ = (ρ/4)*(ρ/2) := by ring
        _ ≤ _ := mul_le_mul hxρ hμ (by positivity) hx₀.le
    have heq : x⁻¹ - μ⁻¹ = (μ - x)/(x*μ) := by field_simp [hx₀.ne', hμ₀.ne']
    have hl : |x⁻¹ - μ⁻¹| ≤ ε/2 := by
      rw [heq, abs_div, abs_of_pos (mul_pos hx₀ hμ₀), abs_sub_comm, div_le_iff₀ (mul_pos hx₀ hμ₀)]
      calc
        _ ≤ δ := hclose
        _ ≤ ε * ρ^2 / 16 := hδε
        _ = (ε/2)*(ρ^2/8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    exact hl.trans (le_add_of_nonneg_right (mul_nonneg hfactor (by positivity)))
  · have hp : δ^4 ≤ (x - μ)^4 := by
      have h : δ^4 ≤ |x - μ|^4 := pow_le_pow_left₀ hδ.le (le_of_not_ge hclose) _
      simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ (x - μ)^4 by positivity)] using h
    have hxi : x⁻¹ ≤ N := by simpa using (inv_le_inv₀ hx₀ (inv_pos.mpr hN)).2 hx
    have hμi : μ⁻¹ ≤ 2/ρ := by
      simpa [div_eq_mul_inv, mul_comm] using (inv_le_inv₀ hμ₀ (show 0 < ρ/2 by positivity)).2 hμ
    calc
      |x⁻¹ - μ⁻¹| ≤ N + 2/ρ := by
        apply abs_le.mpr
        constructor <;> linarith only [hxi, hμi, inv_nonneg.mpr hx₀.le, inv_nonneg.mpr hμ₀.le, hN.le,
          show 0 ≤ 2/ρ by positivity]
      _ = ((N + 2/ρ)/δ^4) * δ^4 := by field_simp [hδ.ne']
      _ ≤ ((N + 2/ρ)/δ^4) * (x - μ)^4 := mul_le_mul_of_nonneg_left hp hfactor
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem expect_reciprocal_tendsto {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (x : (n : ℕ) → Ω n → ℝ) (N : ℕ → ℝ) (hN : ∀ n, 0 < N n)
    (hNlarge : Tendsto N atTop atTop) (hx : ∀ n c, (N n)⁻¹ ≤ x n c)
    {ρ D : ℝ} (hρ : 0 < ρ)
    (hm : Tendsto (fun n => 𝔼 c, x n c) atTop (𝓝 ρ))
    (hmoment : ∀ n, (𝔼 c, (x n c - (𝔼 w, x n w))^4) ≤ D/(N n)^2) :
    Tendsto (fun n => 𝔼 c, (x n c)⁻¹) atTop (𝓝 ρ⁻¹) := by
  let μ (n : ℕ) := 𝔼 c, x n c
  let A (n : ℕ) := 𝔼 c, (x n c)⁻¹
  have hdiff : Tendsto (fun n => A n - (μ n)⁻¹) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    let δ := min (ρ/4) (ε*ρ^2/16)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hρ₂ : ρ/2 < ρ := by linarith only [hρ]
    have hμhi : ∀ᶠ n in atTop, ρ/2 < μ n := hm.eventually (Ioi_mem_nhds hρ₂)
    have hInv : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hNlarge
    let err (n : ℕ) := ((N n + 2/ρ)/δ^4) * (D/(N n)^2)
    have herr : Tendsto err atTop (𝓝 0) := by
      have hp : Tendsto (fun n => (D/δ^4) * ((N n)⁻¹ + (2/ρ)*((N n)⁻¹)^2)) atTop (𝓝 (0 : ℝ)) := by
        simpa using (hInv.add ((hInv.pow 2).const_mul (2/ρ))).const_mul (D/δ^4)
      apply hp.congr
      intro n
      dsimp only [err]
      field_simp [(hN n).ne', hδ.ne', hρ.ne']
    have herrsmall : ∀ᶠ n in atTop, err n < ε/2 :=
      herr.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))
    filter_upwards [hμhi, herrsmall] with n hμ hsmall
    rw [Real.dist_eq, sub_zero]
    have he := real_expect_mono (fun c => reciprocal_error_bound (hN n) hρ hμ.le (hx n c)
      hε hδ (min_le_left _ _) (min_le_right _ _))
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at he
    have hpoint := (abs_expect_sub_le (fun c => (x n c)⁻¹) (μ n)⁻¹).trans he
    have hf : 0 ≤ (N n + 2/ρ)/δ^4 :=
      div_nonneg (add_nonneg (hN n).le (by positivity)) (by positivity)
    have hs : ((N n + 2/ρ)/δ^4) * (𝔼 c, (x n c - μ n)^4) ≤ err n :=
      mul_le_mul_of_nonneg_left (hmoment n) hf
    linarith only [hpoint, hs, hsmall]
  have hinv : Tendsto (fun n => (μ n)⁻¹) atTop (𝓝 ρ⁻¹) := hm.inv₀ hρ.ne'
  simpa only [sub_add_cancel, zero_add, A] using hdiff.add hinv

end AverageSize

section PeriodicDegrees

open Finset

private theorem position_injective {n : ℕ} : Function.Injective (position (n := n)) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · simpa [position] using congrArg Prod.fst h
  · simpa [position] using congrArg Prod.snd h

private theorem base_neighbor_iff (a b : LatticePoint) : b ∈ baseNeighbors a ↔ b - a ∈ directions := by
  constructor
  · rintro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    simpa using hd
  · intro h
    exact mem_image.mpr ⟨b - a, h, by simp⟩

private def cutBoxEmbedding (n : ℕ) : (Box (n + 4) ⊕ Face n) ↪ TruncatedTile where
  toFun := Sum.elim (fun a => .original (position a)) (fun b => .inserted (position b.1) b.2)
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (position_injective (TruncatedTile.original.inj h))
    · cases h
    · cases h
    · obtain ⟨h₁, h₂⟩ := TruncatedTile.inserted.inj h
      exact congrArg Sum.inr (Prod.ext (position_injective h₁) h₂)

private theorem cutBoxEmbedding_adj {n : ℕ} {v w : Box (n + 4) ⊕ Face n}
    (h : (truncatedBox n).Adj v w) : cutBoxEmbedding n w ∈ cutNeighbors (cutBoxEmbedding n v) := by
  rcases v with v | f <;> rcases w with w | g
  · change TruncatedTile.original (position w) ∈
      (baseNeighbors (position v)).image TruncatedTile.original ∪ _
    exact mem_union.mpr (Or.inl (mem_image_of_mem _ ((base_neighbor_iff _ _).mpr h)))
  · change v ∈ faceTiles g at h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    change TruncatedTile.inserted (position g.1) g.2 ∈
      (baseNeighbors (position (corner g.1 i))).image TruncatedTile.original ∪ _
    refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨g.2, mem_univ _, ?_⟩))
    exact mem_image.mpr ⟨i, hi, by simp [position_corner]⟩
  · change w ∈ faceTiles f at h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    change TruncatedTile.original (position (corner f.1 i)) ∈
      (faceCorners f.2).image (fun i => .original (position f.1 + cornerOffset i))
    exact mem_image.mpr ⟨i, hi, by rw [position_corner]⟩
  · exact False.elim h

theorem cutNeighbors_card_le (v : TruncatedTile) : (cutNeighbors v).card ≤ 12 := by
  have hdirs : directions.card = 6 := by decide
  cases v with
  | inserted a t =>
    exact (card_image_le.trans_eq (faceCorners_card t)).trans (by decide)
  | original a =>
    change ((baseNeighbors a).image TruncatedTile.original ∪
      (univ : Finset Bool).biUnion (fun t => (faceCorners t).image
        (fun i => TruncatedTile.inserted (a - cornerOffset i) t))).card ≤ 12
    have hfirst : ((baseNeighbors a).image TruncatedTile.original).card ≤ 6 :=
      card_image_le.trans (by simpa only [baseNeighbors, hdirs] using
        (card_image_le : ((directions.image (a + ·))).card ≤ directions.card))
    have hsecond : ((univ : Finset Bool).biUnion (fun t => (faceCorners t).image
        (fun i => TruncatedTile.inserted (a - cornerOffset i) t))).card ≤ 6 := by
      refine card_biUnion_le.trans ?_
      have hsum := sum_le_sum (s := (univ : Finset Bool)) (fun t _ =>
        (card_image_le : ((faceCorners t).image (fun i => TruncatedTile.inserted (a - cornerOffset i) t)).card ≤ _)
          |>.trans_eq (faceCorners_card t))
      exact hsum.trans_eq (by decide)
    exact (card_union_le _ _).trans (add_le_add hfirst hsecond)

private theorem triangular_coordinate_bound (n : ℕ) :
    CoordinateBound (fun c : Box n → ZMod 3 =>
      (Nat.card (monochromatic (triangularBox n) c).ConnectedComponent : ℝ)) (12 : ℕ) := by
  refine monochromatic_count_coordinateBound (triangularBox n) (fun v => translated v directions)
    (fun v w h => (mem_translated v w directions).mpr h) ?_
  intro v
  have hs : (translated v directions).image (displacement v) ⊆ directions := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    exact (mem_translated _ _ _).mp hw
  have h := card_le_card hs
  rw [card_image_of_injective _ (displacement_injective v)] at h
  exact h.trans (by decide)

private theorem truncated_coordinate_bound (n : ℕ) :
    CoordinateBound (fun c : Box (n + 4) ⊕ Face n → ZMod 3 =>
      (Nat.card (monochromatic (truncatedBox n) c).ConnectedComponent : ℝ)) (12 : ℕ) := by
  classical
  let S (v : Box (n + 4) ⊕ Face n) := univ.filter ((truncatedBox n).Adj v)
  refine monochromatic_count_coordinateBound (truncatedBox n) S
    (fun _ w h => mem_filter.mpr ⟨mem_univ w, h⟩) ?_
  intro v
  have hs : (S v).image (cutBoxEmbedding n) ⊆ cutNeighbors (cutBoxEmbedding n v) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact cutBoxEmbedding_adj (mem_filter.mp hu).2
  rw [← card_image_of_injective (S v) (cutBoxEmbedding n).injective]
  exact (card_le_card hs).trans (cutNeighbors_card_le _)

end PeriodicDegrees

section ClusterAverage

open Finset Fintype Filter
open scoped Topology

def densityAtColor {V K : Type*} [Fintype V] (G : SimpleGraph V) (c : V → K) : ℝ :=
  (Nat.card (monochromatic G c).ConnectedComponent : ℝ) / Fintype.card V

def expectedUniformComponentSize {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (G : SimpleGraph V) : ℝ :=
  𝔼 c : V → K, (Fintype.card V : ℝ) / Nat.card (monochromatic G c).ConnectedComponent

private theorem densityAtColor_fourth_moment {V K : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype K] [Nonempty K] (G : SimpleGraph V) {d : ℝ} (hd : 0 ≤ d)
    (hc : CoordinateBound (fun c : V → K => (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) d) :
    (𝔼 c : V → K, (densityAtColor G c - (𝔼 w : V → K, densityAtColor G w))^4) ≤
      (4*d^4)/(Fintype.card V : ℝ)^2 := by
  let N : ℝ := Fintype.card V
  let count (c : V → K) : ℝ := Nat.card (monochromatic G c).ConnectedComponent
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := V))
  have hm : (𝔼 c : V → K, densityAtColor G c) = (𝔼 c, count c)/N := by
    unfold densityAtColor
    exact (Finset.expect_div _ count N).symm
  have h := bounded_fourth_moment hd hc
  calc
    _ = (𝔼 c, (count c - (𝔼 w, count w))^4)/N^4 := by
      rw [hm]
      change (𝔼 c, (count c/N - (𝔼 w, count w)/N)^4) = _
      simp only [← sub_div, div_pow, ← expect_div]
    _ ≤ (4*N^2*d^4)/N^4 := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      change _ = (4*d^4)/N^2
      field_simp [hN.ne']

theorem graph_component_mean_tendsto {V : ℕ → Type*} {K : Type*} [Fintype K] [Nonempty K]
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ n, CoordinateBound
      (fun c : V n → K => (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ)) d)
    (hsize : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ) (hlim : Tendsto (fun n => 𝔼 c : V n → K, densityAtColor (G n) c) atTop (𝓝 ρ)) :
    Tendsto (fun n => expectedUniformComponentSize (K := K) (G n)) atTop (𝓝 ρ⁻¹) := by
  let N (n : ℕ) : ℝ := Fintype.card (V n)
  have hN (n : ℕ) : 0 < N n := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := V n))
  have hx (n : ℕ) (c : V n → K) : (N n)⁻¹ ≤ densityAtColor (G n) c := by
    have hcard : 1 ≤ Nat.card (monochromatic (G n) c).ConnectedComponent := Nat.card_pos
    change (N n)⁻¹ ≤ (Nat.card (monochromatic (G n) c).ConnectedComponent : ℝ) / N n
    simpa only [one_div] using div_le_div_of_nonneg_right
      (show (1 : ℝ) ≤ Nat.card (monochromatic (G n) c).ConnectedComponent by exact_mod_cast hcard) (hN n).le
  have hconv := expect_reciprocal_tendsto (fun n (c : V n → K) => densityAtColor (G n) c)
    N hN hsize hx hρ hlim (fun n => densityAtColor_fourth_moment (G n) hd (hbound n))
  simpa only [expectedUniformComponentSize, densityAtColor, inv_div] using hconv

theorem base_box_size (n : ℕ) : (Fintype.card (Box (n + 4)) : ℝ) = ((n : ℝ) + 4)^2 := by
  simp [Fintype.card_prod, Fintype.card_fin, pow_two]

theorem cut_box_size (n : ℕ) :
    (Fintype.card (Box (n + 4) ⊕ Face n) : ℝ) = ((n : ℝ) + 4)^2 + 2*((n : ℝ) + 3)^2 := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_two]
  ring

theorem base_density_cast (n : ℕ) :
    (𝔼 c : Box (n + 4) → ZMod 3, densityAtColor (triangularBox (n + 4)) c) = (baseDensity n : ℝ) := by
  simp only [densityAtColor, ← expect_div, base_box_size, baseDensity, baseCount,
    Fintype.expect_eq_sum_div_card]
  push_cast
  rfl

theorem cut_density_cast (n : ℕ) :
    (𝔼 c : Box (n + 4) ⊕ Face n → ZMod 3, densityAtColor (truncatedBox n) c) =
      (truncatedDensity n : ℝ) := by
  simp only [densityAtColor, ← expect_div, cut_box_size, truncatedDensity, truncatedCount,
    Fintype.expect_eq_sum_div_card]
  push_cast
  rfl

theorem three_color_cluster_sample_gap : ∃ base cut : ℝ,
    Tendsto (fun n => expectedUniformComponentSize (K := ZMod 3) (triangularBox (n + 4)))
      atTop (𝓝 base) ∧
    Tendsto (fun n => expectedUniformComponentSize (K := ZMod 3) (truncatedBox n))
      atTop (𝓝 cut) ∧
    (32 : ℝ)/2187 ≤ base - cut := by
  obtain ⟨ρ, σ, hbase, hcut, hρ, hσ, hgap⟩ := three_color_asymptotic_reciprocal_gap
  have hbaseSize : Tendsto (fun n => (Fintype.card (Box (n + 4)) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [base_box_size]
    nlinarith only [show (0 : ℝ) ≤ n by positivity, sq_nonneg (n : ℝ)]
  have hcutSize : Tendsto (fun n => (Fintype.card (Box (n + 4) ⊕ Face n) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      rw [base_box_size, cut_box_size]
      exact le_add_of_nonneg_right (by positivity)) hbaseSize
  refine ⟨ρ⁻¹, σ⁻¹, ?_, ?_, hgap⟩
  · apply graph_component_mean_tendsto (fun n => triangularBox (n + 4)) (by norm_num : (0 : ℝ) ≤ 12)
      (fun n => triangular_coordinate_bound (n + 4)) hbaseSize hρ
    exact hbase.congr (fun n => (base_density_cast n).symm)
  · apply graph_component_mean_tendsto truncatedBox (by norm_num : (0 : ℝ) ≤ 12)
      truncated_coordinate_bound hcutSize hσ
    exact hcut.congr (fun n => (cut_density_cast n).symm)

end ClusterAverage

section InducedPatch

open Finset Fintype

theorem componentCount_le_induced_add {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph W) (e : V ↪ W) :
    Nat.card G.ConnectedComponent ≤
      Nat.card (G.comap e).ConnectedComponent + (Fintype.card W - Fintype.card V) := by
  classical
  let incl (_ : Unit) : G.comap e →g G := ⟨e, fun h => h⟩
  have h := componentCount_cover G (fun _ : Unit => G.comap e) incl
    (fun w => w ∉ Set.range e) (by
      intro w hw
      obtain ⟨v, hv⟩ := not_not.mp hw
      exact ⟨(), v, hv⟩)
  have hc : Nat.card {w // w ∉ Set.range e} = Fintype.card W - Fintype.card V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_congr (Equiv.ofInjective e e.injective).symm]
  rw [hc] at h
  simpa using h

theorem expectedComponentCount_le_induced_add {V W K : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype K] [Nonempty K]
    (G : SimpleGraph W) (e : V ↪ W) :
    (𝔼 c : W → K, (Nat.card (monochromatic G c).ConnectedComponent : ℚ)) ≤
      (𝔼 c : V → K, (Nat.card (monochromatic (G.comap e) c).ConnectedComponent : ℚ)) +
        ((Fintype.card W : ℚ) - Fintype.card V) := by
  let small (c : V → K) : ℚ := Nat.card (monochromatic (G.comap e) c).ConnectedComponent
  have hcard : Fintype.card V ≤ Fintype.card W := Fintype.card_le_of_injective e e.injective
  have h (c : W → K) : (Nat.card (monochromatic G c).ConnectedComponent : ℚ) ≤
      small (c ∘ e) + ((Fintype.card W : ℚ) - Fintype.card V) := by
    have he : (monochromatic G c).comap e = monochromatic (G.comap e) (c ∘ e) := by
      ext
      rfl
    have hl := componentCount_le_induced_add (monochromatic G c) e
    rw [he] at hl
    have hr : (Nat.card (monochromatic G c).ConnectedComponent : ℚ) ≤
        small (c ∘ e) + ((Fintype.card W - Fintype.card V : ℕ) : ℚ) := by
      change _ ≤ (Nat.card (monochromatic (G.comap e) (c ∘ e)).ConnectedComponent : ℚ) + _
      exact_mod_cast hl
    simpa only [Nat.cast_sub hcard] using hr
  have he := expect_mono h
  rw [Finset.expect_add_distrib, Fintype.expect_const, expect_restrict_embedding e small] at he
  exact he

end InducedPatch

end

end MO407222
end MO407222_Honeycomb
section MO407222_Dual
open Finset OMA.S_mo_407222
open scoped BigOperators

namespace MO407222.Tiling

open MO407222.Geometry

theorem hex_region_eq (i : Geometry.Site) :
    (hexTiling.tile i).region = {p | hexAt i p} := by
  change hexRegion i = _
  ext p
  rw [hexRegion, mem_translated_hexReg]
  rfl

theorem cut_region_eq (i : Geometry.Site) :
    (truncTiling.tile (.inl i)).region = {p | cutAt i p} := by
  change truncRegion (.inl i) = _
  ext p
  rw [truncRegion_inl, mem_shift_image]
  exact dodecReg_iff_cutHex _ _

theorem triangle_region_eq (i : Geometry.Site) (b : Bool) :
    (truncTiling.tile (.inr (i,b))).region = {p | triangleAt i b p} := by
  change truncRegion (.inr (i,b)) = _
  ext p
  rw [truncRegion_inr, mem_shift_image]
  cases b
  · exact triReg_iff_lower _ _
  · exact utriReg_iff_upper _ _

private theorem neighbor_ne {i j : Geometry.Site} (h : latticeNeighbors i j) : i ≠ j := by
  intro e
  subst j
  simp [latticeNeighbors] at h

theorem hexTiling_dual_adj (i j : Geometry.Site) :
    hexTiling.dual.Adj i j ↔ latticeNeighbors i j := by
  change (i ≠ j ∧ sharesSegment (hexTiling.tile i).region (hexTiling.tile j).region) ↔ _
  rw [hex_region_eq, hex_region_eq]
  constructor
  · exact fun h => (hex_shared_segment i j h.1).mp h.2
  · exact fun h => ⟨neighbor_ne h, (hex_shared_segment i j (neighbor_ne h)).mpr h⟩

theorem cut_dual_original (i j : Geometry.Site) :
    truncTiling.dual.Adj (.inl i) (.inl j) ↔ latticeNeighbors i j := by
  change (Sum.inl i ≠ (Sum.inl j : TruncCell) ∧ sharesSegment
    (truncTiling.tile (.inl i)).region (truncTiling.tile (.inl j)).region) ↔ _
  rw [cut_region_eq, cut_region_eq]
  simp only [ne_eq, Sum.inl.injEq]
  constructor
  · exact fun h => (cut_shared_segment i j h.1).mp h.2
  · exact fun h => ⟨neighbor_ne h, (cut_shared_segment i j (neighbor_ne h)).mpr h⟩

theorem cut_dual_triangle_original (i j : Geometry.Site) (b : Bool) :
    truncTiling.dual.Adj (.inr (i,b)) (.inl j) ↔ triangleNeighbors i j b := by
  change (Sum.inr (i,b) ≠ (Sum.inl j : TruncCell) ∧ sharesSegment
    (truncTiling.tile (.inr (i,b))).region (truncTiling.tile (.inl j)).region) ↔ _
  rw [triangle_region_eq, cut_region_eq]
  simpa only [ne_eq, reduceCtorEq, not_false_eq_true, true_and] using triangle_shared_segment i j b

theorem cut_dual_no_triangles (i j : Geometry.Site) (b c : Bool) :
    ¬ truncTiling.dual.Adj (.inr (i,b)) (.inr (j,c)) := by
  change ¬ (Sum.inr (i,b) ≠ (Sum.inr (j,c) : TruncCell) ∧ sharesSegment
    (truncTiling.tile (.inr (i,b))).region (truncTiling.tile (.inr (j,c))).region)
  rw [triangle_region_eq, triangle_region_eq]
  rintro ⟨hne,p,q,_,h⟩
  exact Set.disjoint_left.mp (triangle_disjoint (fun he => hne (congrArg Sum.inr he)))
    (h (left_mem_segment ℝ p q)).1 (h (left_mem_segment ℝ p q)).2

theorem latticeNeighbors_iff_directions (i j : Geometry.Site) :
    latticeNeighbors i j ↔ j-i ∈ directions := by
  simp only [latticeNeighbors, directions, mem_insert, mem_singleton, Prod.eq_iff_fst_eq_snd_eq,
    Prod.fst_sub, Prod.snd_sub]

theorem base_neighbors_iff (i j : Geometry.Site) :
    j ∈ baseNeighbors i ↔ latticeNeighbors i j := by
  rw [latticeNeighbors_iff_directions]
  constructor
  · rintro h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    simpa using hd
  · intro h
    exact mem_image.mpr ⟨j-i,h,by simp⟩

theorem triangleNeighbors_iff_corners (i j : Geometry.Site) (b : Bool) :
    triangleNeighbors i j b ↔ ∃ o ∈ faceCorners b, i + cornerOffset o = j := by
  cases b
  · rw [triangleNeighbors_false]
    simp [faceCorners, cornerOffset]
    aesop
  · rw [triangleNeighbors_true]
    simp [faceCorners, cornerOffset]
    aesop

def tileIndex : TruncCell ≃ TruncatedTile where
  toFun
  | .inl i => .original i
  | .inr (i,b) => .inserted i b
  invFun
  | .original i => .inl i
  | .inserted i b => .inr (i,b)
  left_inv := by rintro (i | ⟨i,b⟩) <;> rfl
  right_inv := by intro t; cases t <;> rfl

private theorem neighbors_old_old (i j : Geometry.Site) :
    TruncatedTile.original j ∈ cutNeighbors (.original i) ↔ latticeNeighbors i j := by
  simpa [cutNeighbors] using base_neighbors_iff i j

private theorem neighbors_triangle_old (i j : Geometry.Site) (b : Bool) :
    TruncatedTile.original j ∈ cutNeighbors (.inserted i b) ↔ triangleNeighbors i j b := by
  rw [triangleNeighbors_iff_corners]
  simp [cutNeighbors]

private theorem neighbors_old_triangle (i j : Geometry.Site) (b : Bool) :
    TruncatedTile.inserted i b ∈ cutNeighbors (.original j) ↔ triangleNeighbors i j b := by
  rw [triangleNeighbors_iff_corners]
  change TruncatedTile.inserted i b ∈ (baseNeighbors j).image TruncatedTile.original ∪
    ((univ : Finset Bool).biUnion fun t => (faceCorners t).image
      fun o => TruncatedTile.inserted (j - cornerOffset o) t) ↔ _
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨_, _, he⟩ := mem_image.mp h
      cases he
    · obtain ⟨t, _, ht⟩ := mem_biUnion.mp h
      obtain ⟨o, ho, he⟩ := mem_image.mp ht
      obtain ⟨he', rfl⟩ := TruncatedTile.inserted.inj he
      exact ⟨o,ho, by rw [← he', sub_add_cancel]⟩
  · rintro ⟨o,ho,he⟩
    refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨b, mem_univ _, mem_image.mpr ⟨o,ho,?_⟩⟩))
    rw [← he, add_sub_cancel_right]

theorem truncTiling_dual_adj (v w : TruncCell) :
    truncTiling.dual.Adj v w ↔ tileIndex w ∈ cutNeighbors (tileIndex v) := by
  rcases v with i | ⟨i,b⟩ <;> rcases w with j | ⟨j,c⟩
  · exact (cut_dual_original i j).trans (neighbors_old_old i j).symm
  · exact (show _ ↔ truncTiling.dual.Adj (.inr (j,c)) (.inl i) from ⟨fun h => h.symm, fun h => h.symm⟩).trans
      ((cut_dual_triangle_original j i c).trans (neighbors_old_triangle j i c).symm)
  · exact (cut_dual_triangle_original i j b).trans (neighbors_triangle_old i j b).symm
  · exact iff_of_false (cut_dual_no_triangles i j b c) (by simp [tileIndex, cutNeighbors])

def squareSite (m : ℕ) (i : Geometry.Site) : Prop :=
  |i.1| ≤ (m : ℤ) ∧ |i.2| ≤ (m : ℤ)

def centeredCutSite (m : ℕ) : TruncCell → Prop
  | .inl i => squareSite m i
  | .inr (i,_) => -(m : ℤ) ≤ i.1 ∧ i.1 < (m : ℤ) ∧ -(m : ℤ) ≤ i.2 ∧ i.2 < (m : ℤ)

theorem mem_window_iff (T : PlaneTiling) (r : ℕ) (i : T.Cell) :
    i ∈ T.window r ↔ ∃ p, p ∈ (T.tile i).region ∧ p ∈ windowBox r := by
  unfold PlaneTiling.window
  exact (T.finiteWindows r).mem_toFinset

private theorem index_from_window_bound {r : ℕ} {k : ℤ} (h : |3*(k : ℝ)| ≤ (r : ℝ)+5/2) :
    |k| ≤ ((r / 3 : ℕ) : ℤ)+1 := by
  have hreal : 3*((|k| : ℤ) : ℝ) ≤ (r : ℝ)+3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h
    push_cast
    linarith
  have hint : 3*|k| ≤ (r : ℤ)+3 := by exact_mod_cast hreal
  omega

private theorem center_in_window {r : ℕ} {i : Geometry.Site} (h : squareSite (r/3) i) :
    hexShift i ∈ windowBox r := by
  have hr : (3 : ℝ)*((r/3 : ℕ) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.mul_div_le r 3
  have h₁ : |(i.1 : ℝ)| ≤ ((r/3 : ℕ) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le.mpr h.1 :
      ((|i.1| : ℤ) : ℝ) ≤ (((r/3 : ℕ) : ℤ) : ℝ))
  have h₂ : |(i.2 : ℝ)| ≤ ((r/3 : ℕ) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le.mpr h.2 :
      ((|i.2| : ℤ) : ℝ) ≤ (((r/3 : ℕ) : ℤ) : ℝ))
  rw [abs_le] at h₁ h₂
  simp only [windowBox, Set.mem_Icc, Prod.le_def, hexShift_fst, hexShift_snd]
  and_intros <;> linarith

theorem hex_window_sandwich (r : ℕ) (i : Geometry.Site) :
    (squareSite (r/3) i → i ∈ hexTiling.window r) ∧
    (i ∈ hexTiling.window r → squareSite (r/3+1) i) := by
  constructor
  · intro hi
    apply (mem_window_iff hexTiling r i).mpr
    refine ⟨hexShift i, ?_, center_in_window hi⟩
    rw [hex_region_eq]
    norm_num [hexAt, hex, hexShift]
  · intro hi
    obtain ⟨p,hp,hw⟩ := (mem_window_iff hexTiling r i).mp hi
    change p ∈ hexRegion i at hp
    unfold hexRegion at hp
    have hb := shift_bound_of_mem (R := (2 : ℝ)) (fun _ hq => hexReg_bounds hq) hp hw
    simp only [hexShift_fst, hexShift_snd] at hb
    exact ⟨index_from_window_bound (by linarith [hb.1]), index_from_window_bound (by linarith [hb.2])⟩

private theorem triangle_representative_in_window {r : ℕ} {i : Geometry.Site}
    {b : Bool} (hi : centeredCutSite (r/3) (.inr (i,b))) :
    ∃ p, triangleAt i b p ∧ p ∈ windowBox r := by
  let m : ℕ := r/3
  have h₁ : -(m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi.1
  have h₂ : (i.1 : ℝ)+1 ≤ (m : ℝ) := by
    exact_mod_cast (show i.1 + 1 ≤ (m : ℤ) by exact hi.2.1)
  have h₃ : -(m : ℝ) ≤ (i.2 : ℝ) := by exact_mod_cast hi.2.2.1
  have h₄ : (i.2 : ℝ)+1 ≤ (m : ℝ) := by
    exact_mod_cast (show i.2 + 1 ≤ (m : ℤ) by exact hi.2.2.2)
  have hr : (3 : ℝ)*(m : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.mul_div_le r 3
  let d : ℝ := if b then 2 else 1
  refine ⟨(3*(i.1 : ℝ)+d,3*(i.2 : ℝ)+d), ?_, ?_⟩
  · cases b <;> norm_num [triangleAt, lowerTriangle, upperTriangle, d]
  · have hd₀ : 0 ≤ d := by cases b <;> norm_num [d]
    have hd₃ : d ≤ 3 := by cases b <;> norm_num [d]
    simp only [windowBox, Set.mem_Icc, Prod.le_def]
    and_intros <;> linarith

private theorem trunc_shift_bound {r : ℕ} {v : TruncCell} {p : Pt}
    (hp : p ∈ (truncTiling.tile v).region) (hw : p ∈ windowBox r) :
    let i := v.elim id Prod.fst
    |(hexShift i).1| ≤ (r : ℝ)+5/2 ∧ |(hexShift i).2| ≤ (r : ℝ)+5/2 := by
  rcases v with i | ⟨i,b⟩
  · change p ∈ truncRegion (.inl i) at hp
    rw [truncRegion_inl] at hp
    have hb := shift_bound_of_mem (fun _ h => dodecReg_bound h) hp hw
    change |(hexShift i).1| ≤ (r : ℝ)+5/2 ∧ |(hexShift i).2| ≤ (r : ℝ)+5/2
    constructor <;> linarith
  · change p ∈ truncRegion (.inr (i,b)) at hp
    rw [truncRegion_inr] at hp
    cases b
    · have hb := shift_bound_of_mem (fun _ h => triReg_bound h) hp hw
      change |(hexShift i).1| ≤ (r : ℝ)+5/2 ∧ |(hexShift i).2| ≤ (r : ℝ)+5/2
      constructor <;> linarith
    · exact shift_bound_of_mem (fun _ h => utriReg_bound h) hp hw

theorem trunc_window_sandwich (r : ℕ) (v : TruncCell) :
    (centeredCutSite (r/3) v → v ∈ truncTiling.window r) ∧
    (v ∈ truncTiling.window r → centeredCutSite (r/3+2) v) := by
  constructor
  · intro hv
    apply (mem_window_iff truncTiling r v).mpr
    rcases v with i | ⟨i,b⟩
    · refine ⟨hexShift i, ?_, center_in_window hv⟩
      rw [cut_region_eq]
      norm_num [cutAt, cutHex, hex, hexShift]
    · obtain ⟨p,hp,hw⟩ := triangle_representative_in_window hv
      exact ⟨p,by rw [triangle_region_eq]; exact hp,hw⟩
  · intro hv
    obtain ⟨p,hp,hw⟩ := (mem_window_iff truncTiling r v).mp hv
    have hb := trunc_shift_bound hp hw
    rcases v with i | ⟨i,b⟩
    · dsimp [hexShift] at hb
      have hx := index_from_window_bound hb.1
      have hy := index_from_window_bound hb.2
      exact ⟨by omega, by omega⟩
    · dsimp [hexShift] at hb
      have hx := abs_le.mp (index_from_window_bound hb.1)
      have hy := abs_le.mp (index_from_window_bound hb.2)
      unfold centeredCutSite
      exact ⟨by omega, by omega, by omega, by omega⟩

theorem meanOverColors_three_cluster {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (meanOverColors .cluster G 3 : ℝ) = expectedUniformComponentSize (K := ZMod 3) G := by
  classical
  let colors : Fin 3 ≃ ZMod 3 := Fintype.equivOfCardEq (by simp [ZMod.card])
  let encode : (V → Fin 3) ≃ (V → ZMod 3) := Equiv.arrowCongr (Equiv.refl V) colors
  have he (c : V → Fin 3) : monoGraph G c = monochromatic G (encode c) := by
    ext a b
    simp [monoGraph, monochromatic, encode, Equiv.arrowCongr_apply]
  calc
    _ = 𝔼 c : V → Fin 3, (Fintype.card V : ℝ) / Nat.card (monoGraph G c).ConnectedComponent := by
      simp only [meanOverColors, meanInGraph, Fintype.expect_eq_sum_div_card,
        Fintype.card_fun, Fintype.card_fin]
      push_cast
      congr 1
      exact Finset.sum_congr (by ext c; simp) (fun _ _ => rfl)
    _ = _ := Fintype.expect_equiv encode _ _ (fun c => by rw [he c])

end MO407222.Tiling
end MO407222_Dual
section MO407222_Window

namespace MO407222.Tiling

open Finset OMA.S_mo_407222
open MO407222.Geometry
open Filter
open scoped BigOperators Topology

local instance : DecidableEq hexTiling.Cell := inferInstanceAs (DecidableEq Site)
local instance : DecidableEq truncTiling.Cell := inferInstanceAs (DecidableEq TruncCell)

private def latticeBox (m n : ℕ) : Box n ↪ Site where
  toFun a := ((a.1.val : ℤ) - m, (a.2.val : ℤ) - m)
  inj' := by
    intro a b h
    have h₁ : (a.1.val : ℤ) - m = (b.1.val : ℤ) - m := congrArg Prod.fst h
    have h₂ : (a.2.val : ℤ) - m = (b.2.val : ℤ) - m := congrArg Prod.snd h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

@[simp] private theorem latticeBox_apply {m n : ℕ} (a : Box n) :
    latticeBox m n a = ((a.1.val : ℤ)-m,(a.2.val : ℤ)-m) := rfl

private theorem latticeBox_diff {n : ℕ} (m : ℕ) (a b : Box n) :
    latticeBox m n b - latticeBox m n a = displacement a b := by
  ext <;> simp [displacement, position]

private def hexGridEmbedding (m n : ℕ) : triangularBox n ↪g hexTiling.dual where
  toFun := latticeBox m n
  inj' := (latticeBox m n).injective
  map_rel_iff' := by
    intro a b
    change hexTiling.dual.Adj (latticeBox m n a) (latticeBox m n b) ↔
      displacement a b ∈ directions
    rw [hexTiling_dual_adj, latticeNeighbors_iff_directions, latticeBox_diff]

private theorem latticeBox_corner {n : ℕ} (m : ℕ) (a : Box (n+3)) (i : Bool × Bool) :
    latticeBox m (n+4) (corner a i) = latticeBox m (n+3) a + cornerOffset i := by
  have h := position_corner a i
  ext
  · have h₁ := congrArg Prod.fst h
    simp only [position, Prod.fst_add] at h₁
    simp only [latticeBox_apply, Prod.fst_add]
    omega
  · have h₂ := congrArg Prod.snd h
    simp only [position, Prod.snd_add] at h₂
    simp only [latticeBox_apply, Prod.snd_add]
    omega

private theorem triangle_grid_adj {n : ℕ} (m : ℕ) (a : Box (n+4)) (f : Face n) :
    truncTiling.dual.Adj (.inr (latticeBox m (n+3) f.1,f.2)) (.inl (latticeBox m (n+4) a)) ↔
      a ∈ faceTiles f := by
  rw [cut_dual_triangle_original, triangleNeighbors_iff_corners]
  constructor
  · rintro ⟨o,ho,he⟩
    rw [← latticeBox_corner] at he
    exact mem_image.mpr ⟨o,ho,(latticeBox m (n+4)).injective he⟩
  · intro h
    obtain ⟨o,ho,rfl⟩ := mem_image.mp h
    exact ⟨o,ho,(latticeBox_corner _ _ _).symm⟩

private def cutBoxIndex (m n : ℕ) : Box (n+4) ⊕ Face n ↪ TruncCell where
  toFun
  | .inl a => .inl (latticeBox m (n+4) a)
  | .inr (a,b) => .inr (latticeBox m (n+3) a,b)
  inj' := by
    rintro (a | ⟨a,b⟩) (c | ⟨c,d⟩) h
    · exact congrArg Sum.inl ((latticeBox m (n+4)).injective (Sum.inl.inj h))
    · cases h
    · cases h
    · obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact congrArg Sum.inr (Prod.ext ((latticeBox m (n+3)).injective h₁) h₂)

private def cutGridEmbedding (m n : ℕ) : truncatedBox n ↪g truncTiling.dual where
  toFun := cutBoxIndex m n
  inj' := (cutBoxIndex m n).injective
  map_rel_iff' := by
    rintro (a | f) (b | g)
    · change truncTiling.dual.Adj (.inl (latticeBox m (n+4) a))
        (.inl (latticeBox m (n+4) b)) ↔ displacement a b ∈ directions
      rw [cut_dual_original, latticeNeighbors_iff_directions, latticeBox_diff]
    · change truncTiling.dual.Adj (.inl (latticeBox m (n+4) a))
        (.inr (latticeBox m (n+3) g.1,g.2)) ↔ a ∈ faceTiles g
      exact ⟨fun h => (triangle_grid_adj m a g).mp h.symm,
        fun h => ((triangle_grid_adj m a g).mpr h).symm⟩
    · exact triangle_grid_adj m b f
    · change truncTiling.dual.Adj (.inr (latticeBox m (n+3) f.1,f.2))
        (.inr (latticeBox m (n+3) g.1,g.2)) ↔ False
      exact iff_false_intro (cut_dual_no_triangles _ _ _ _)

private theorem range_latticeBox (m n : ℕ) (i : Site) :
    i ∈ Set.range (latticeBox m n) ↔
      -(m : ℤ) ≤ i.1 ∧ i.1 < (n : ℤ)-m ∧ -(m : ℤ) ≤ i.2 ∧ i.2 < (n : ℤ)-m := by
  constructor
  · rintro ⟨a,rfl⟩
    have h₁ := a.1.isLt
    have h₂ := a.2.isLt
    simp only [latticeBox_apply]
    omega
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨(⟨(i.1+(m : ℤ)).toNat, by omega⟩,⟨(i.2+(m : ℤ)).toNat, by omega⟩),?_⟩
    apply Prod.ext
    · change ((i.1+(m : ℤ)).toNat : ℤ)-m = i.1
      omega
    · change ((i.2+(m : ℤ)).toNat : ℤ)-m = i.2
      omega

private theorem hex_range {m n : ℕ} (hn : n = 2*m+1) (i : Site) :
    i ∈ Set.range (hexGridEmbedding m n) ↔ squareSite m i := by
  change i ∈ Set.range (latticeBox m n) ↔ _
  rw [range_latticeBox, squareSite, abs_le, abs_le, hn]
  omega

private theorem cut_range {m n : ℕ} (hn : n+4 = 2*m+1) (v : TruncCell) :
    v ∈ Set.range (cutGridEmbedding m n) ↔ centeredCutSite m v := by
  rcases v with i | ⟨i,b⟩
  · have hr : (Sum.inl i : TruncCell) ∈ Set.range (cutGridEmbedding m n) ↔
        i ∈ Set.range (hexGridEmbedding m (n+4)) := by
      constructor
      · rintro ⟨a | a, h⟩
        · exact ⟨a, Sum.inl.inj h⟩
        · cases h
      · rintro ⟨a,h⟩
        exact ⟨.inl a,congrArg Sum.inl h⟩
    exact hr.trans (hex_range hn i)
  · have hr : (Sum.inr (i,b) : TruncCell) ∈ Set.range (cutGridEmbedding m n) ↔
        i ∈ Set.range (latticeBox m (n+3)) := by
      constructor
      · rintro ⟨a | ⟨a,t⟩, h⟩
        · cases h
        · exact ⟨a, congrArg Prod.fst (Sum.inr.inj h)⟩
      · rintro ⟨a,h⟩
        exact ⟨.inr (a,b), congrArg (fun j => Sum.inr (j,b)) h⟩
    rw [hr, range_latticeBox]
    have he : n+3 = 2*m := by omega
    rw [he]
    unfold centeredCutSite
    omega

private def embedIntoWindow (T : PlaneTiling) (r : ℕ) {V : Type} {G : SimpleGraph V}
    (e : G ↪g T.dual) (h : ∀ a, e a ∈ T.window r) : G ↪g T.patch r where
  toFun a := ⟨e a,h a⟩
  inj' _ _ he := e.injective (congrArg Subtype.val he)
  map_rel_iff' := fun {_ _} => e.map_adj_iff

private noncomputable def embedOutOfWindow (T : PlaneTiling) (r : ℕ)
    {V : Type} {G : SimpleGraph V} (e : G ↪g T.dual)
    (h : ∀ a : ↥(T.window r), a.val ∈ Set.range e) : T.patch r ↪g G where
  toFun a := (h a).choose
  inj' := by
    intro a b he
    apply Subtype.ext
    exact ((h a).choose_spec.symm.trans (congrArg e he)).trans (h b).choose_spec
  map_rel_iff' := by
    intro a b
    change G.Adj (h a).choose (h b).choose ↔ T.dual.Adj a.val b.val
    rw [← e.map_adj_iff, (h a).choose_spec, (h b).choose_spec]

def windowBoxParameter (r : ℕ) : ℕ := 2*(r/3)-3

private theorem inner_width {r : ℕ} (hr : 6 ≤ r) :
    windowBoxParameter r + 4 = 2*(r/3)+1 := by unfold windowBoxParameter; omega

private theorem outer_width {r : ℕ} (hr : 6 ≤ r) :
    (windowBoxParameter r+4)+4 = 2*(r/3+2)+1 := by
  have h := inner_width hr
  omega

noncomputable def hexWindowInner (r : ℕ) (hr : 6 ≤ r) :
    triangularBox (windowBoxParameter r+4) ↪g hexTiling.patch r :=
  embedIntoWindow hexTiling r (hexGridEmbedding (r/3) _) fun a =>
    (hex_window_sandwich r _).1 ((hex_range (inner_width hr) _).mp ⟨a,rfl⟩)

noncomputable def hexWindowOuter (r : ℕ) (hr : 6 ≤ r) :
    hexTiling.patch r ↪g triangularBox ((windowBoxParameter r+4)+4) :=
  embedOutOfWindow hexTiling r (hexGridEmbedding (r/3+2) _) fun i =>
    (hex_range (outer_width hr) _).mpr (by
      have h := (hex_window_sandwich r i.val).2 i.property
      exact ⟨by have h₁ := h.1; omega, by have h₂ := h.2; omega⟩)

noncomputable def cutWindowInner (r : ℕ) (hr : 6 ≤ r) :
    truncatedBox (windowBoxParameter r) ↪g truncTiling.patch r :=
  embedIntoWindow truncTiling r (cutGridEmbedding (r/3) _) fun a =>
    (trunc_window_sandwich r _).1 ((cut_range (inner_width hr) _).mp ⟨a,rfl⟩)

noncomputable def cutWindowOuter (r : ℕ) (hr : 6 ≤ r) :
    truncTiling.patch r ↪g truncatedBox (windowBoxParameter r+4) :=
  embedOutOfWindow truncTiling r (cutGridEmbedding (r/3+2) _) fun i =>
    (cut_range (outer_width hr) _).mpr ((trunc_window_sandwich r i.val).2 i.property)

private noncomputable def meanDensity {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  𝔼 c : V → ZMod 3, densityAtColor G c

private theorem meanDensity_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    0 ≤ meanDensity G := by
  simp only [meanDensity, Fintype.expect_eq_sum_div_card, densityAtColor]
  positivity

private theorem card_mul_density {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hV : 0 < Fintype.card V) :
    meanDensity G * (Fintype.card V : ℝ) =
      𝔼 c : V → ZMod 3, (Nat.card (monochromatic G c).ConnectedComponent : ℝ) := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  simp only [meanDensity, densityAtColor, ← Finset.expect_div, div_mul_cancel₀ _ h]

private theorem meanCount_embedding {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) :
    (𝔼 c : W → ZMod 3, (Nat.card (monochromatic H c).ConnectedComponent : ℝ)) ≤
      (𝔼 c : V → ZMod 3, (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) +
        ((Fintype.card W : ℝ) - Fintype.card V) := by
  have he : H.comap e.toEmbedding = G := by ext a b; exact e.map_adj_iff
  have h := expectedComponentCount_le_induced_add (K := ZMod 3) H e.toEmbedding
  rw [he] at h
  have hc := Rat.cast_mono (K := ℝ) h
  simp only [Fintype.expect_eq_sum_div_card] at hc ⊢
  push_cast at hc
  exact hc

private theorem meanDensity_sandwich {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U]
    {G : SimpleGraph V} {H : SimpleGraph W} {J : SimpleGraph U}
    (e : G ↪g H) (f : H ↪g J) (hv : 0 < Fintype.card V) (δ : ℝ)
    (hδ : ((Fintype.card U : ℝ) - Fintype.card V) / Fintype.card V ≤ δ) :
    meanDensity J - δ ≤ meanDensity H ∧ meanDensity H ≤ meanDensity G + δ := by
  let a : ℝ := Fintype.card V
  let b : ℝ := Fintype.card W
  let c : ℝ := Fintype.card U
  have hab : Fintype.card V ≤ Fintype.card W := Fintype.card_le_of_injective e e.injective
  have hbc : Fintype.card W ≤ Fintype.card U := Fintype.card_le_of_injective f f.injective
  have hb := hv.trans_le hab
  have hc := hb.trans_le hbc
  have ha₀ : 0 < a := by change 0 < (Fintype.card V : ℝ); exact_mod_cast hv
  have hab' : a ≤ b := by
    change (Fintype.card V : ℝ) ≤ (Fintype.card W : ℝ)
    exact_mod_cast hab
  have hbc' : b ≤ c := by
    change (Fintype.card W : ℝ) ≤ (Fintype.card U : ℝ)
    exact_mod_cast hbc
  have hu := meanCount_embedding e
  have hl := meanCount_embedding f
  rw [← card_mul_density H hb, ← card_mul_density G hv] at hu
  rw [← card_mul_density J hc, ← card_mul_density H hb] at hl
  have hda : c-a ≤ δ*a := (div_le_iff₀ ha₀).mp hδ
  have hd₀ : 0 ≤ δ := by
    apply (le_of_mul_le_mul_right (a := a) ?_ ha₀)
    simpa using (sub_nonneg.mpr (hab'.trans hbc')).trans hda
  have hdb : c-a ≤ δ*b := hda.trans (mul_le_mul_of_nonneg_left hab' hd₀)
  have hJu := mul_le_mul_of_nonneg_left hbc' (meanDensity_nonneg J)
  have hGu := mul_le_mul_of_nonneg_left hab' (meanDensity_nonneg G)
  change meanDensity H*b ≤ meanDensity G*a+(b-a) at hu
  change meanDensity J*c ≤ meanDensity H*b+(c-b) at hl
  constructor
  · apply le_of_mul_le_mul_right _ (ha₀.trans_le hab')
    linarith only [hl, hJu, hdb, hab']
  · apply le_of_mul_le_mul_right _ (ha₀.trans_le hab')
    linarith only [hu, hGu, hdb, hbc']

theorem windowBoxParameter_tendsto : Tendsto windowBoxParameter atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (3*(n+3))] with r hr
  unfold windowBoxParameter
  omega

private theorem windowBoxParameter_add_tendsto : Tendsto (fun r => windowBoxParameter r+4) atTop atTop :=
  tendsto_atTop_mono (fun r => Nat.le_add_right (windowBoxParameter r) 4) windowBoxParameter_tendsto

private noncomputable def windowError (n : ℕ) : ℝ := 120 / ((n : ℝ)+4)

private theorem windowError_tendsto : Tendsto (fun r => windowError (windowBoxParameter r)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => n+4) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 4) tendsto_id
  have he : Tendsto windowError atTop (𝓝 0) := by
    unfold windowError
    simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (120 : ℝ)).comp h
  exact he.comp windowBoxParameter_tendsto

private theorem base_windowError (n : ℕ) :
    ((Fintype.card (Box ((n+4)+4)) : ℝ) - Fintype.card (Box (n+4))) /
      Fintype.card (Box (n+4)) ≤ windowError n := by
  rw [base_box_size (n+4), base_box_size n]
  push_cast
  unfold windowError
  have h : 0 < (n : ℝ) + 4 := by positivity
  apply (div_le_iff₀ (pow_pos h _)).2
  have H : 0 ≤ (n : ℝ) := by positivity
  have he : 120 / ((n : ℝ)+4) * ((n : ℝ)+4)^2 = 120*((n : ℝ)+4) := by
    field_simp [h.ne']
  rw [he]
  nlinarith only [H]

private theorem cut_windowError (n : ℕ) :
    ((Fintype.card (Box ((n+4)+4) ⊕ Face (n+4)) : ℝ) - Fintype.card (Box (n+4) ⊕ Face n)) /
      Fintype.card (Box (n+4) ⊕ Face n) ≤ windowError n := by
  rw [cut_box_size (n+4), cut_box_size n]
  push_cast
  unfold windowError
  have h : 0 < (n : ℝ) + 4 := by positivity
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ 120*((n : ℝ)+4) := by nlinarith only [show (0 : ℝ) ≤ n by positivity]
    _ = 120 / ((n : ℝ)+4) * ((n : ℝ)+4)^2 := by field_simp [h.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem hex_density_window_tendsto {ρ : ℝ}
    (h : Tendsto (fun n => (baseDensity n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun r => meanDensity (hexTiling.patch r)) atTop (𝓝 ρ) := by
  have hlo := (h.comp windowBoxParameter_add_tendsto).sub windowError_tendsto
  have hhi := (h.comp windowBoxParameter_tendsto).add windowError_tendsto
  have hb : ∀ᶠ r : ℕ in atTop,
      (baseDensity (windowBoxParameter r+4) : ℝ) - windowError (windowBoxParameter r) ≤
        meanDensity (hexTiling.patch r) ∧
      meanDensity (hexTiling.patch r) ≤ (baseDensity (windowBoxParameter r) : ℝ) + windowError (windowBoxParameter r) := by
    filter_upwards [eventually_ge_atTop 6] with r hr
    have he := meanDensity_sandwich (hexWindowInner r hr) (hexWindowOuter r hr)
      Fintype.card_pos _ (base_windowError (windowBoxParameter r))
    exact (by simpa only [meanDensity, base_density_cast] using he)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [Function.comp_def] using hlo)
    (by simpa [Function.comp_def] using hhi) (hb.mono fun _ g => g.1) (hb.mono fun _ g => g.2)

private theorem cut_density_window_tendsto {ρ : ℝ}
    (h : Tendsto (fun n => (truncatedDensity n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun r => meanDensity (truncTiling.patch r)) atTop (𝓝 ρ) := by
  have hlo := (h.comp windowBoxParameter_add_tendsto).sub windowError_tendsto
  have hhi := (h.comp windowBoxParameter_tendsto).add windowError_tendsto
  have hb : ∀ᶠ r : ℕ in atTop,
      (truncatedDensity (windowBoxParameter r+4) : ℝ) - windowError (windowBoxParameter r) ≤
        meanDensity (truncTiling.patch r) ∧ meanDensity (truncTiling.patch r) ≤
        (truncatedDensity (windowBoxParameter r) : ℝ) + windowError (windowBoxParameter r) := by
    filter_upwards [eventually_ge_atTop 6] with r hr
    have he := meanDensity_sandwich (cutWindowInner r hr) (cutWindowOuter r hr)
      Fintype.card_pos _ (cut_windowError (windowBoxParameter r))
    exact (by simpa only [meanDensity, cut_density_cast] using he)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [Function.comp_def] using hlo)
    (by simpa [Function.comp_def] using hhi) (hb.mono fun _ g => g.1) (hb.mono fun _ g => g.2)

private theorem coordinateBound_from_neighbors {V U : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : V ↪ U) (neighbors : U → Finset U)
    (h : ∀ v w, G.Adj v w → e w ∈ neighbors (e v)) (D : ℕ)
    (hd : ∀ u, (neighbors u).card ≤ D) :
    CoordinateBound (fun c : V → ZMod 3 =>
      (Nat.card (monochromatic G c).ConnectedComponent : ℝ)) D := by
  classical
  let s (v : V) := univ.filter fun w => e w ∈ neighbors (e v)
  refine monochromatic_count_coordinateBound G s
    (fun v w e' => mem_filter.mpr ⟨mem_univ _, h v w e'⟩) ?_
  intro v
  have hsub : (s v).image e ⊆ neighbors (e v) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hu).2
  have hc := card_le_card hsub
  rw [card_image_of_injective _ e.injective] at hc
  exact hc.trans (hd _)

private theorem hexWindowCoordinateBound (r : ℕ) :
    CoordinateBound (fun c : ↥(hexTiling.window r) → ZMod 3 =>
      (Nat.card (monochromatic (hexTiling.patch r) c).ConnectedComponent : ℝ)) (12 : ℕ) := by
  let e : ↥(hexTiling.window r) ↪ Site := ⟨Subtype.val, Subtype.val_injective⟩
  refine coordinateBound_from_neighbors (hexTiling.patch r) e baseNeighbors ?_ 12 ?_
  · intro v w h
    exact (base_neighbors_iff v.val w.val).mpr ((hexTiling_dual_adj v.val w.val).mp h)
  · intro v
    have hc : (baseNeighbors v).card ≤ directions.card := card_image_le
    exact hc.trans (by decide)

private theorem cutWindowCoordinateBound (r : ℕ) :
    CoordinateBound (fun c : ↥(truncTiling.window r) → ZMod 3 =>
      (Nat.card (monochromatic (truncTiling.patch r) c).ConnectedComponent : ℝ)) (12 : ℕ) := by
  let e : ↥(truncTiling.window r) ↪ TruncatedTile :=
    ⟨fun c => tileIndex c.val, tileIndex.injective.comp Subtype.val_injective⟩
  refine coordinateBound_from_neighbors (truncTiling.patch r) e cutNeighbors ?_ 12 cutNeighbors_card_le
  intro v w h
  exact (truncTiling_dual_adj v.val w.val).mp h

private theorem hexWindowNonempty (r : ℕ) : Nonempty ↥(hexTiling.window r) :=
  ⟨⟨(0,0), (hex_window_sandwich r (0,0)).1 (by
    change |(0 : ℤ)| ≤ ((r/3 : ℕ) : ℤ) ∧ |(0 : ℤ)| ≤ ((r/3 : ℕ) : ℤ)
    rw [abs_zero]
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩)⟩⟩

private theorem cutWindowNonempty (r : ℕ) : Nonempty ↥(truncTiling.window r) :=
  ⟨⟨.inl (0,0), (trunc_window_sandwich r (.inl (0,0))).1 (by
    change |(0 : ℤ)| ≤ ((r/3 : ℕ) : ℤ) ∧ |(0 : ℤ)| ≤ ((r/3 : ℕ) : ℤ)
    rw [abs_zero]
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩)⟩⟩

private theorem hexWindowSize_tendsto :
    Tendsto (fun r => (Fintype.card ↥(hexTiling.window r) : ℝ)) atTop atTop := by
  have hlarge : Tendsto (fun r => (windowBoxParameter r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp windowBoxParameter_tendsto
  refine tendsto_atTop_mono' atTop ?_ hlarge
  filter_upwards [eventually_ge_atTop 6] with r hr
  have hn : (windowBoxParameter r : ℝ) ≤ (Fintype.card (Box (windowBoxParameter r + 4)) : ℝ) := by
    rw [base_box_size]
    nlinarith only [sq_nonneg (windowBoxParameter r : ℝ), show (0 : ℝ) ≤ windowBoxParameter r by positivity]
  refine hn.trans ?_
  exact_mod_cast Fintype.card_le_of_injective _ (hexWindowInner r hr).injective

private theorem cutWindowSize_tendsto :
    Tendsto (fun r => (Fintype.card ↥(truncTiling.window r) : ℝ)) atTop atTop := by
  have hlarge : Tendsto (fun r => (windowBoxParameter r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp windowBoxParameter_tendsto
  refine tendsto_atTop_mono' atTop ?_ hlarge
  filter_upwards [eventually_ge_atTop 6] with r hr
  have hn : (windowBoxParameter r : ℝ) ≤
      (Fintype.card (Box (windowBoxParameter r + 4) ⊕ Face (windowBoxParameter r)) : ℝ) := by
    rw [cut_box_size]
    have h₀ : (0 : ℝ) ≤ windowBoxParameter r := by positivity
    nlinarith only [h₀, sq_nonneg (windowBoxParameter r : ℝ),
      sq_nonneg ((windowBoxParameter r : ℝ)+3)]
  refine hn.trans ?_
  exact_mod_cast Fintype.card_le_of_injective _ (cutWindowInner r hr).injective

theorem three_color_plane_cluster_gap : ∃ x y : ℝ,
    0 < x ∧ 0 < y ∧ HasMean hexTiling .cluster 3 (ENNReal.ofReal x) ∧
      HasMean truncTiling .cluster 3 (ENNReal.ofReal y) ∧ (32 : ℝ)/2187 ≤ x-y := by
  let := hexWindowNonempty
  let := cutWindowNonempty
  obtain ⟨ρ,σ,hρ,hσ,hlow,hlow',hgap⟩ := three_color_asymptotic_reciprocal_gap
  have h₁ := graph_component_mean_tendsto hexTiling.patch (d := (12 : ℕ)) (by positivity)
    hexWindowCoordinateBound hexWindowSize_tendsto hlow (hex_density_window_tendsto hρ)
  have h₂ := graph_component_mean_tendsto truncTiling.patch (d := (12 : ℕ)) (by positivity)
    cutWindowCoordinateBound cutWindowSize_tendsto hlow' (cut_density_window_tendsto hσ)
  refine ⟨ρ⁻¹,σ⁻¹,inv_pos.mpr hlow,inv_pos.mpr hlow',?_,?_,hgap⟩
  · simpa only [HasMean, meanOverColors_three_cluster, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto ρ⁻¹).comp h₁
  · simpa only [HasMean, meanOverColors_three_cluster, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto σ⁻¹).comp h₂

end MO407222.Tiling
end MO407222_Window
section MO407222_Corners

namespace MO407222.Tiling

open Filter Finset OMA.S_mo_407222 MO407222.HexTile
open MO407222.Geometry
open scoped BigOperators Topology

private noncomputable def scaled (p : Site) : Point := ((p.1 : ℝ)/4, (p.2 : ℝ)/4)

private def hexCode : Fin 6 → Site :=
  ![(4,4), (8,-4), (4,-8), (-4,-4), (-8,4), (-4,8)]

private def cutCode : Fin 12 → Site :=
  ![(-5,-2), (-2,-5), (2,-7), (5,-7), (7,-5), (7,-2),
    (5,2), (2,5), (-2,7), (-5,7), (-7,5), (-7,2)]

private def triCode : Bool → Fin 3 → Site
  | false => ![(5,2), (5,5), (2,5)]
  | true => ![(7,7), (7,10), (10,7)]

private theorem hex_vertex_code (j : Fin 6) : hexV j = scaled (hexCode j) := by
  fin_cases j <;> norm_num [hexV, scaled, hexCode]

private theorem cut_vertex_code (j : Fin 12) : dodecV j = scaled (cutCode j) := by
  fin_cases j <;> norm_num [dodecV, dodecVq, scaled, cutCode]

private theorem tri_vertex_code (b : Bool) (j : Fin 3) :
    (if b then utriV j else triV j) = scaled (triCode b j) := by
  cases b <;> fin_cases j <;> norm_num [utriV, triV, scaled, triCode]

private def hexI (p : Site) : Prop :=
  |2*p.1+p.2| ≤ 12 ∧ |p.1+2*p.2| ≤ 12 ∧ |p.1-p.2| ≤ 12

private def cutI (p : Site) : Prop :=
  hexI p ∧ |p.1| ≤ 7 ∧ |p.2| ≤ 7 ∧ |p.1+p.2| ≤ 7

private def triI (b : Bool) (p : Site) : Prop :=
  if b then 7 ≤ p.1 ∧ 7 ≤ p.2 ∧ p.1+p.2 ≤ 17
  else p.1 ≤ 5 ∧ p.2 ≤ 5 ∧ 7 ≤ p.1+p.2

private def localCode (p d : Site) : Site := (p.1-12*d.1,p.2-12*d.2)

private def hexHit (p d : Site) : Prop := hexI (localCode p d)

private def cutHit (p : Site) : TruncCell → Prop
  | .inl d => cutI (localCode p d)
  | .inr (d,b) => triI b (localCode p d)

private instance (p : Site) : DecidablePred (hexHit p) := by
  intro d
  unfold hexHit hexI
  infer_instance

private instance (p : Site) : DecidablePred (cutHit p) := by
  rintro (d | ⟨d,b⟩)
  · unfold cutHit cutI hexI
    infer_instance
  · cases b <;> simp only [cutHit, triI, if_true, if_false, Bool.false_eq_true] <;> infer_instance

private def axis : Finset ℤ := {-1,0,1}
private def nearby : Finset Site := axis ×ˢ axis
private def nearbyCut : Finset TruncCell := nearby.disjSum (nearby ×ˢ (univ : Finset Bool))

private def hexHits (p : Site) : Finset Site := nearby.filter (hexHit p)
private def cutHits (p : Site) : Finset TruncCell := nearbyCut.filter (cutHit p)

set_option maxRecDepth 10000 in
private theorem hex_counts (j : Fin 6) : (hexHits (hexCode j)).card = 3 := by
  fin_cases j <;> decide

set_option maxRecDepth 10000 in
private theorem cut_counts (j : Fin 12) : (cutHits (cutCode j)).card = 3 := by
  fin_cases j <;> decide

set_option maxRecDepth 10000 in
private theorem tri_counts (b : Bool) (j : Fin 3) : (cutHits (triCode b j)).card = 3 := by
  cases b <;> fin_cases j <;> decide

private theorem abs_quarter (a b : ℤ) :
    |(a : ℝ)/4| ≤ (b : ℝ)/4 ↔ |a| ≤ b := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4), ← Int.cast_abs, Int.cast_le]

private theorem le_quarter (a b : ℤ) :
    (a : ℝ)/4 ≤ (b : ℝ)/4 ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4), Int.cast_le]

private theorem scaled_hex_iff (p : Site) : hex (scaled p).1 (scaled p).2 ↔ hexI p := by
  have h₁ : 2*(scaled p).1+(scaled p).2 = ((2*p.1+p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  have h₂ : (scaled p).1+2*(scaled p).2 = ((p.1+2*p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  have h₃ : (scaled p).1-(scaled p).2 = ((p.1-p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_sub]
    ring
  unfold hex hexI
  rw [h₁,h₂,h₃]
  have h : (3 : ℝ) = ((12 : ℤ) : ℝ)/4 := by norm_num
  rw [h, abs_quarter, abs_quarter, abs_quarter]

private theorem scaled_cut_iff (p : Site) : cutHex (scaled p).1 (scaled p).2 ↔ cutI p := by
  have hsum : (scaled p).1+(scaled p).2 = ((p.1+p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_add]
    ring
  unfold cutHex cutI
  rw [scaled_hex_iff, hsum]
  change hexI p ∧ |(p.1 : ℝ)/4| ≤ ((7 : ℤ) : ℝ)/4 ∧
    |(p.2 : ℝ)/4| ≤ ((7 : ℤ) : ℝ)/4 ∧ |((p.1+p.2 : ℤ) : ℝ)/4| ≤ ((7 : ℤ) : ℝ)/4 ↔ _
  rw [abs_quarter, abs_quarter, abs_quarter]

private theorem scaled_tri_iff (p : Site) (b : Bool) :
    (if b then upperTriangle (scaled p).1 (scaled p).2 else lowerTriangle (scaled p).1 (scaled p).2) ↔
      triI b p := by
  have hsum : (scaled p).1+(scaled p).2 = ((p.1+p.2 : ℤ) : ℝ)/4 := by
    simp only [scaled, Int.cast_add]
    ring
  cases b
  · simp only [Bool.false_eq_true, if_false, lowerTriangle, triI, hsum]
    change (p.1 : ℝ)/4 ≤ ((5 : ℤ) : ℝ)/4 ∧ (p.2 : ℝ)/4 ≤ ((5 : ℤ) : ℝ)/4 ∧
      ((7 : ℤ) : ℝ)/4 ≤ ((p.1+p.2 : ℤ) : ℝ)/4 ↔ _
    rw [le_quarter, le_quarter, le_quarter]
  · simp only [if_true, upperTriangle, lowerTriangle, triI]
    constructor
    · intro h
      have ha : ((7 : ℤ) : ℝ)/4 ≤ (p.1 : ℝ)/4 := by dsimp [scaled] at h; linarith
      have hb : ((7 : ℤ) : ℝ)/4 ≤ (p.2 : ℝ)/4 := by dsimp [scaled] at h; linarith
      have hs : ((p.1+p.2 : ℤ) : ℝ)/4 ≤ ((17 : ℤ) : ℝ)/4 := by rw [← hsum]; linarith
      exact ⟨(le_quarter _ _).mp ha, (le_quarter _ _).mp hb, (le_quarter _ _).mp hs⟩
    · rintro ⟨ha,hb,hs⟩
      have ha' := (le_quarter _ _).mpr ha
      have hb' := (le_quarter _ _).mpr hb
      have hs' := (le_quarter _ _).mpr hs
      rw [← hsum] at hs'
      dsimp [scaled] at *
      exact ⟨by linarith, by linarith, by linarith⟩

private theorem shifted_code (i d : Site) (p : Site) :
    hexShift i + scaled p - hexShift (d+i) = scaled (localCode p d) := by
  ext
  · simp only [hexShift, scaled, localCode, Prod.fst_add, Prod.fst_sub, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat]
    ring
  · simp only [hexShift, scaled, localCode, Prod.snd_add, Prod.snd_sub, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat]
    ring

private theorem hex_region_code (i d : Site) (p : Site) :
    hexShift i + scaled p ∈ (hexTiling.tile (d+i)).region ↔ hexHit p d := by
  rw [hex_region_eq]
  change hexAt (d+i) (hexShift i+scaled p) ↔ hexHit p d
  change hex (hexShift i+scaled p-hexShift (d+i)).1 (hexShift i+scaled p-hexShift (d+i)).2 ↔ _
  rw [shifted_code, scaled_hex_iff]
  rfl

private def translateSite (i : Site) : Site ≃ Site :=
  ⟨fun d => d+i, fun d => d-i, fun d => add_sub_cancel_right d i, fun d => sub_add_cancel d i⟩

private def translateCut (i : Site) : TruncCell ≃ TruncCell :=
  Equiv.sumCongr (translateSite i) (Equiv.prodCongr (translateSite i) (Equiv.refl Bool))

private theorem trunc_region_code (i : Site) (d : TruncCell) (p : Site) :
    hexShift i + scaled p ∈ (truncTiling.tile (translateCut i d)).region ↔ cutHit p d := by
  rcases d with d | ⟨d,b⟩
  · change hexShift i + scaled p ∈ (truncTiling.tile (.inl (d+i))).region ↔ _
    rw [cut_region_eq]
    change cutHex (hexShift i+scaled p-hexShift (d+i)).1 (hexShift i+scaled p-hexShift (d+i)).2 ↔ _
    rw [shifted_code, scaled_cut_iff]
    rfl
  · change hexShift i + scaled p ∈ (truncTiling.tile (.inr (d+i,b))).region ↔ _
    rw [triangle_region_eq]
    change (if b then upperTriangle (hexShift i+scaled p-hexShift (d+i)).1
      (hexShift i+scaled p-hexShift (d+i)).2 else lowerTriangle
      (hexShift i+scaled p-hexShift (d+i)).1 (hexShift i+scaled p-hexShift (d+i)).2) ↔ _
    rw [shifted_code, scaled_tri_iff]
    rfl

private def smallCode (p : Site) : Prop := |p.1| ≤ 10 ∧ |p.2| ≤ 10

private theorem hexI_small {p : Site} (h : hexI p) : smallCode p := by
  simp only [hexI, abs_le] at h
  simp only [smallCode, abs_le]
  omega

private theorem cutI_small {p : Site} (h : cutI p) : smallCode p := hexI_small h.1

private theorem triI_small {p : Site} {b : Bool} (h : triI b p) : smallCode p := by
  cases b <;> simp only [triI, if_false, if_true, Bool.false_eq_true] at h <;>
    simp only [smallCode, abs_le] <;> omega

private theorem hexCode_small (j : Fin 6) : smallCode (hexCode j) := by unfold smallCode; fin_cases j <;> decide
private theorem cutCode_small (j : Fin 12) : smallCode (cutCode j) := by unfold smallCode; fin_cases j <;> decide
private theorem triCode_small (b : Bool) (j : Fin 3) : smallCode (triCode b j) := by
  unfold smallCode
  cases b <;> fin_cases j <;> decide

private theorem nearby_of_codes {p d : Site} (hp : smallCode p) (hd : smallCode (localCode p d)) :
    d ∈ nearby := by
  simp only [smallCode, localCode, abs_le] at hp hd
  simp only [nearby, mem_product, axis, mem_insert, mem_singleton]
  omega

private theorem hexHits_iff {p i : Site} (hp : smallCode p) :
    i ∈ hexHits p ↔ hexHit p i := by
  rw [hexHits, mem_filter]
  exact ⟨And.right, fun hi => ⟨nearby_of_codes hp (hexI_small hi),hi⟩⟩

private theorem cutHits_iff {p : Site} {d : TruncCell} (hp : smallCode p) :
    d ∈ cutHits p ↔ cutHit p d := by
  rw [cutHits, mem_filter]
  refine ⟨And.right, fun hi => ⟨?_,hi⟩⟩
  rcases d with d | ⟨d,b⟩
  · exact inl_mem_disjSum.mpr (nearby_of_codes hp (cutI_small hi))
  · exact inr_mem_disjSum.mpr (mem_product.mpr ⟨nearby_of_codes hp (triI_small hi),mem_univ _⟩)

private theorem card_incident_via_finset {α : Type} (e : α ≃ α) (s : Finset α) {P : α → Prop}
    (h : ∀ d, d ∈ s ↔ P (e d)) : Nat.card {a // P a} = s.card := by
  let f : (↑s : Type) ≃ {a // P a} :=
    { toFun := fun d => ⟨e d.val,(h _).mp d.property⟩
      invFun := fun a => ⟨e.symm a.val,(h _).mpr (by simpa using a.property)⟩
      left_inv := fun d => Subtype.ext (e.symm_apply_apply d.val)
      right_inv := fun a => Subtype.ext (e.apply_symm_apply a.val) }
  rw [Nat.card_congr f.symm, Nat.card_eq_finsetCard]

private theorem hex_incidence_count (i p : Site) (hp : smallCode p) :
    Nat.card {c : hexTiling.Cell // hexShift i + scaled p ∈ (hexTiling.tile c).region} = (hexHits p).card := by
  apply card_incident_via_finset (translateSite i)
  intro d
  exact (hexHits_iff hp).trans (hex_region_code i d p).symm

private theorem cut_incidence_count (i p : Site) (hp : smallCode p) :
    Nat.card {c : truncTiling.Cell // hexShift i + scaled p ∈ (truncTiling.tile c).region} = (cutHits p).card := by
  apply card_incident_via_finset (translateCut i)
  intro d
  exact (cutHits_iff hp).trans (trunc_region_code i d p).symm

private theorem hex_corner_incident (i : hexTiling.Cell) (j : Fin (hexTiling.tile i).sideCount) :
    Nat.card {c : hexTiling.Cell // (hexTiling.tile i).polygon j ∈ (hexTiling.tile c).region} = 3 := by
  exact (congrArg (fun p : Point => Nat.card {c : hexTiling.Cell //
    hexShift i + p ∈ (hexTiling.tile c).region}) (hex_vertex_code j)).trans
    ((hex_incidence_count i _ (hexCode_small j)).trans (hex_counts j))

private theorem cut_corner_incident (i : truncTiling.Cell) (j : Fin (truncTiling.tile i).sideCount) :
    Nat.card {c : truncTiling.Cell // (truncTiling.tile i).polygon j ∈ (truncTiling.tile c).region} = 3 := by
  rcases i with i | ⟨i,b⟩
  · exact (congrArg (fun p : Point => Nat.card {c : truncTiling.Cell //
      hexShift i + p ∈ (truncTiling.tile c).region}) (cut_vertex_code j)).trans
      ((cut_incidence_count i _ (cutCode_small j)).trans (cut_counts j))
  · cases b
    · exact (congrArg (fun p : Point => Nat.card {c : truncTiling.Cell //
        hexShift i + p ∈ (truncTiling.tile c).region}) (tri_vertex_code false j)).trans
        ((cut_incidence_count i _ (triCode_small false j)).trans (tri_counts false j))
    · exact (congrArg (fun p : Point => Nat.card {c : truncTiling.Cell //
        hexShift i + p ∈ (truncTiling.tile c).region}) (tri_vertex_code true j)).trans
        ((cut_incidence_count i _ (triCode_small true j)).trans (tri_counts true j))

private theorem cornerMean_eq_three (T : PlaneTiling) (r : ℕ)
    (incidence : ∀ (i : T.Cell) (j : Fin (T.tile i).sideCount),
      Nat.card {c : T.Cell // (T.tile i).polygon j ∈ (T.tile c).region} = 3)
    (existsCorner : ∃ i ∈ T.window r, ∃ j : Fin (T.tile i).sideCount,
      (T.tile i).polygon j ∈ windowBox r) : T.cornerMean r = 3 := by
  classical
  let cells := T.window r
  let corners := (cells.biUnion fun i => univ.image (T.tile i).polygon.vertices).filter
    (fun x => x ∈ windowBox r)
  have corner_iff (x : Plane) : x ∈ corners ↔ x ∈ windowBox r ∧
      ∃ i ∈ cells, ∃ j : Fin (T.tile i).sideCount, (T.tile i).polygon j = x := by
    simp only [corners, mem_filter, mem_biUnion, mem_image, mem_univ, true_and, and_comm]
  have nonempty : corners.Nonempty := by
    obtain ⟨i,hi,j,hj⟩ := existsCorner
    exact ⟨(T.tile i).polygon j,(corner_iff _).mpr ⟨hj,i,hi,j,rfl⟩⟩
  have count (x : Plane) (hx : x ∈ corners) :
      (cells.filter fun i => x ∈ (T.tile i).region).card = 3 := by
    obtain ⟨hxWindow,i,_,j,rfl⟩ := (corner_iff x).mp hx
    apply (card_incident_via_finset (Equiv.refl T.Cell) _ ?_).symm.trans (incidence i j)
    intro d
    rw [mem_filter]
    exact ⟨And.right, fun hd => ⟨(mem_window_iff T r d).mpr ⟨_,hd,hxWindow⟩,hd⟩⟩
  change (∑ x ∈ corners, (((cells.filter fun i => x ∈ (T.tile i).region).card : ℕ) : ℚ)) /
    (corners.card : ℚ) = 3
  have sum_eq : (∑ x ∈ corners, (((cells.filter fun i => x ∈ (T.tile i).region).card : ℕ) : ℚ)) =
      ∑ _x ∈ corners, (3 : ℚ) := by
    apply sum_congr rfl
    intro x hx
    rw [count x hx]
    norm_num
  have card_ne : (corners.card : ℚ) ≠ 0 := by exact_mod_cast nonempty.card_ne_zero
  rw [sum_eq, sum_const, nsmul_eq_mul]
  field_simp

private theorem origin_square (m : ℕ) : squareSite m (0 : Site) := by
  change |(0 : ℤ)| ≤ (m : ℤ) ∧ |(0 : ℤ)| ≤ (m : ℤ)
  simp

private theorem hex_cornerMean_eq (r : ℕ) (hr : 2 ≤ r) : hexTiling.cornerMean r = 3 := by
  apply cornerMean_eq_three _ _ hex_corner_incident
  refine ⟨(0 : Site),(hex_window_sandwich r 0).1 (origin_square _),(0 : Fin 6),?_⟩
  change hexShift 0 + hexV 0 ∈ windowBox r
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  norm_num [hexV, hexShift, windowBox, Set.mem_Icc, Prod.le_def]
  exact ⟨by linarith, by omega⟩

private theorem cut_cornerMean_eq (r : ℕ) (hr : 2 ≤ r) : truncTiling.cornerMean r = 3 := by
  apply cornerMean_eq_three _ _ cut_corner_incident
  refine ⟨.inl 0,(trunc_window_sandwich r (.inl 0)).1 (origin_square _),(0 : Fin 12),?_⟩
  change hexShift 0 + dodecV 0 ∈ windowBox r
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  norm_num [dodecV, dodecVq, hexShift, windowBox, Set.mem_Icc, Prod.le_def]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem hex_hasCornerMean : HasCornerMean hexTiling 3 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with r hr
  rw [hex_cornerMean_eq r hr]
  norm_num

theorem trunc_hasCornerMean : HasCornerMean truncTiling 3 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with r hr
  rw [cut_cornerMean_eq r hr]
  norm_num

theorem cluster_not_determined_by_corners : ¬ DeterminedByCorners .cluster := by
  intro determined
  obtain ⟨x,y,hx,hy,hHex,hCut,gap⟩ := three_color_plane_cluster_gap
  have equal := determined 3 (by decide) hexTiling truncTiling 3 _ _
    hex_hasCornerMean trunc_hasCornerMean hHex hCut
  have realEqual := congrArg ENNReal.toReal equal
  rw [ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal hy.le] at realEqual
  linarith

end MO407222.Tiling
end MO407222_Corners
section MO407222_Periodic

namespace MO407222

open Filter Finset OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal Topology

private theorem rooted_stat_le {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G →g H) (he : Function.Injective e) (v : V) :
    cellsInCluster G v ≤ cellsInCluster H (e v) := by
  unfold cellsInCluster
  exact_mod_cast calc
    ((G.connectedComponentMk v).supp).ncard = (e '' (G.connectedComponentMk v).supp).ncard :=
      (Set.ncard_image_of_injective _ he).symm
    _ ≤ ((H.connectedComponentMk (e v)).supp).ncard := by
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      rintro _ ⟨w,hw,rfl⟩
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw ⊢
      exact hw.map e

theorem finite_rootAverage_le_of_hom {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G →g H) (he : Function.Injective e)
    (k : ℕ) [NeZero k] (v : V) :
    edgeAverage G k (fun H' => cellsInCluster H' v) ≤
      edgeAverage H k (fun H' => cellsInCluster H' (e v)) := by
  let i : V ↪ W := ⟨e,he⟩
  rw [← finite_edge_average, ← finite_edge_average]
  have nPow (α : Type) [Fintype α] : Fintype.card (α → Fin k) = k ^ Fintype.card α := by
    rw [Fintype.card_pi]
    simp
  simp only [← Nat.cast_pow, ← nPow, ← Fintype.expect_eq_sum_div_card]
  rw [← expect_restrict_embedding i]
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro c _
  let e' : monoGraph G (c ∘ i) →g monoGraph H c := ⟨i,fun h => ⟨e.map_adj h.1,h.2⟩⟩
  exact rooted_stat_le e' he v

theorem rootWindowSum_le_of_embedding (T U : PlaneTiling) (k : ℕ) [NeZero k] {r s : ℕ}
    (e : T.patch r →g U.patch s) (he : Function.Injective e) (v : T.window r) :
    rootWindowSum T k v.val r ≤ rootWindowSum U k (e v).val s := by
  unfold rootWindowSum
  rw [dif_pos v.property, dif_pos (e v).property]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast finite_rootAverage_le_of_hom e he k v)

theorem rootWindowSum_le_of_window_subset (T U : PlaneTiling) (k : ℕ) [NeZero k] {r s : ℕ}
    (e : T.dual →g U.dual) (he : Function.Injective e)
    (hwin : ∀ v ∈ T.window r, e v ∈ U.window s) (v : T.Cell) :
    rootWindowSum T k v r ≤ rootWindowSum U k (e v) s := by
  by_cases hv : v ∈ T.window r
  · let f : T.patch r →g U.patch s := ⟨fun w => ⟨e w.val,hwin _ w.property⟩, fun h => e.map_adj h⟩
    exact rootWindowSum_le_of_embedding T U k f (fun _ _ h => Subtype.ext (he (congrArg Subtype.val h))) ⟨v,hv⟩
  · unfold rootWindowSum
    rw [dif_neg hv]
    exact zero_le

theorem rootWindowSum_mono (T : PlaneTiling) (k : ℕ) [NeZero k] (v : T.Cell) :
    Monotone (rootWindowSum T k v) :=
  fun _ _ h => rootWindowSum_le_of_window_subset T T k ⟨id, fun h' => h'⟩ Function.injective_id
    (fun _ hv => window_mono T h hv) v

noncomputable def latticeSquare (r : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(r : ℤ)) (r : ℤ) ×ˢ Icc (-(r : ℤ)) (r : ℤ)

@[simp] theorem mem_latticeSquare (r : ℕ) (v : ℤ × ℤ) : v ∈ latticeSquare r ↔
    |v.1| ≤ (r : ℤ) ∧ |v.2| ≤ (r : ℤ) := by
  simp only [latticeSquare, mem_product, mem_Icc, abs_le]

theorem card_latticeSquare (r : ℕ) : (latticeSquare r).card = (2*r+1)^2 := by
  have hc : (Icc (-(r : ℤ)) (r : ℤ)).card = 2*r+1 := by rw [Int.card_Icc]; omega
  rw [latticeSquare, card_product, hc, pow_two]

structure LatticeWindows (T : PlaneTiling) (A : Type) where
  index : ((ℤ × ℤ) × A) ≃ T.Cell
  adjTranslate : ∀ (u : ℤ × ℤ) (x y : (ℤ × ℤ) × A),
    T.dual.Adj (index x) (index y) → T.dual.Adj (index (x.1+u,x.2)) (index (y.1+u,y.2))
  inner : ∀ r : ℕ, 1 ≤ r/3 → ∀ x : (ℤ × ℤ) × A,
    x.1 ∈ latticeSquare (r/3-1) → index x ∈ T.window r
  outer : ∀ r : ℕ, ∀ x : (ℤ × ℤ) × A,
    index x ∈ T.window r → x.1 ∈ latticeSquare (r/3+2)

namespace LatticeWindows

variable {T : PlaneTiling} {A : Type} (P : LatticeWindows T A)

private def shiftHom (u : ℤ × ℤ) : T.dual →g T.dual :=
  ⟨fun x => P.index ((P.index.symm x).1+u,(P.index.symm x).2), fun {x y} h => by
    apply P.adjTranslate
    simpa using h⟩

private theorem shiftHom_injective (u : ℤ × ℤ) : Function.Injective (P.shiftHom u) := by
  intro x y h
  apply P.index.symm.injective
  have eq := P.index.injective h
  have hfst : (P.index.symm x).1 + u = (P.index.symm y).1 + u := congrArg Prod.fst eq
  have hsnd := congrArg (@Prod.snd (ℤ × ℤ) A) eq
  exact Prod.ext (add_right_cancel hfst) hsnd

private theorem shiftHom_index (u : ℤ × ℤ) (x : (ℤ × ℤ) × A) :
    P.shiftHom u (P.index x) = P.index (x.1+u,x.2) := by simp [shiftHom]

private theorem shift_win {r s : ℕ} {u : ℤ × ℤ} (hrs : r/3+3 ≤ s/3)
    (hu : u ∈ latticeSquare (s/3-(r/3+3))) (x : T.Cell) (hx : x ∈ T.window r) :
    P.shiftHom u x ∈ T.window s := by
  let z := P.index.symm x
  have hz := P.outer r z (by simpa [z] using hx)
  change P.index (z.1+u,z.2) ∈ T.window s
  apply P.inner s (by omega)
  simp only [mem_latticeSquare, abs_le] at hz hu ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem rootWindowSum_le_interior (k : ℕ) [NeZero k] {r s : ℕ} {u : ℤ × ℤ}
    (hrs : r/3+3 ≤ s/3) (hu : u ∈ latticeSquare (s/3-(r/3+3))) (a : A) :
    rootWindowSum T k (P.index (0,a)) r ≤ rootWindowSum T k (P.index (u,a)) s := by
  have h := rootWindowSum_le_of_window_subset T T k (P.shiftHom u) (P.shiftHom_injective u)
    (P.shift_win hrs hu) (P.index (0,a))
  simpa only [P.shiftHom_index, zero_add] using h

private theorem rootMean_le_shift (k : ℕ) [NeZero k] (x : (ℤ × ℤ) × A) (u : ℤ × ℤ) :
    rootMean T k (P.index x) ≤ rootMean T k (P.index (x.1+u,x.2)) := by
  rw [rootMean_eq_iSup_rootWindowSum, rootMean_eq_iSup_rootWindowSum]
  apply iSup_le
  intro r
  let m := u.1.natAbs + u.2.natAbs
  let s := 3*(r/3+3+m)
  have hs : s/3 = r/3+3+m := by simp [s]
  have hu : u ∈ latticeSquare (s/3-(r/3+3)) := by
    rw [hs, Nat.add_sub_cancel_left, mem_latticeSquare]
    exact ⟨by rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_add_right u.1.natAbs u.2.natAbs,
      by rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_add_left u.2.natAbs u.1.natAbs⟩
  apply le_iSup_of_le s
  have h := rootWindowSum_le_of_window_subset T T k (P.shiftHom u) (P.shiftHom_injective u)
    (P.shift_win (by omega) hu) (P.index x)
  simpa only [P.shiftHom_index] using h

theorem rootMean_eq_representative (k : ℕ) [NeZero k] (u : ℤ × ℤ) (a : A) :
    rootMean T k (P.index (u,a)) = rootMean T k (P.index (0,a)) := by
  refine le_antisymm ?_ ?_
  · simpa using P.rootMean_le_shift k (u,a) (-u)
  · simpa using P.rootMean_le_shift k (0,a) u

private theorem window_radius_tendsto : Tendsto (fun r : ℕ => r/3) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (3*b)] with r hr
  omega

private theorem lattice_ratio_tendsto (a b : ℕ) :
    Tendsto (fun r : ℕ => ((latticeSquare (r/3-a)).card : ℝ) / (latticeSquare (r/3+b)).card) atTop (𝓝 1) := by
  have hlarge : Tendsto (fun r : ℕ => 2*(r/3+b)+1) atTop atTop :=
    tendsto_atTop_mono (fun r => by omega) window_radius_tendsto
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (2*((a : ℝ)+b))).comp hlarge
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  have h' : Tendsto (fun r : ℕ => (1 - 2*((a : ℝ)+b)/((2*(r/3+b)+1 : ℕ) : ℝ))^2) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero, one_pow] using h.pow 2
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (3*a)] with r hr
  simp only [card_latticeSquare, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← div_pow]
  congr 1
  have hle : a ≤ r/3 := by omega
  rw [Nat.cast_sub hle]
  field_simp
  ring

private noncomputable def periodic_grid [Fintype A] (r : ℕ) : Finset T.Cell :=
  ((latticeSquare r) ×ˢ (univ : Finset A)).map P.index.toEmbedding

private theorem mem_grid [Fintype A] (r : ℕ) (v : T.Cell) : v ∈ P.periodic_grid r ↔
    (P.index.symm v).1 ∈ latticeSquare r := by
  simp [periodic_grid, mem_map_equiv, mem_product]

private theorem card_grid [Fintype A] (r : ℕ) : (P.periodic_grid r).card =
    (latticeSquare r).card * Fintype.card A := by simp [periodic_grid]

private theorem sum_grid [Fintype A] (r : ℕ) (f : A → ℝ) :
    (∑ v ∈ P.periodic_grid r, f (P.index.symm v).2) = ((latticeSquare r).card : ℝ) * ∑ a : A, f a := by
  rw [periodic_grid, sum_map, sum_product]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, sum_const, nsmul_eq_mul]

private theorem pos_card_square (r : ℕ) : (0 : ℝ) < (latticeSquare r).card := by
  rw [card_latticeSquare]
  positivity

private theorem inner_subset [Fintype A] {n r : ℕ} (hn : 1 ≤ n) (hr : n ≤ r/3) :
    P.periodic_grid (r/3-n) ⊆ T.window r := by
  intro v hv
  have hs := (P.mem_grid _ _).mp hv
  rw [mem_latticeSquare] at hs
  have hbd : ((r/3-n : ℕ) : ℤ) ≤ ((r/3-1 : ℕ) : ℤ) := by exact_mod_cast (show r/3-n ≤ r/3-1 by omega)
  have := P.inner r (by omega) (P.index.symm v) ((mem_latticeSquare _ _).mpr ⟨hs.1.trans hbd,hs.2.trans hbd⟩)
  simpa using this

private theorem subset_outer [Fintype A] (r : ℕ) : T.window r ⊆ P.periodic_grid (r/3+2) := by
  intro v hv
  apply (P.mem_grid _ _).mpr
  exact P.outer r (P.index.symm v) (by simpa using hv)

private theorem rootWindowSum_le_rootMean (k : ℕ) [NeZero k] (v : T.Cell) (r : ℕ) :
    rootWindowSum T k v r ≤ rootMean T k v := by
  rw [rootMean_eq_iSup_rootWindowSum]
  exact le_iSup (rootWindowSum T k v) r

private noncomputable def windowAverage (k : ℕ) (r : ℕ) : ℝ :=
  (∑ v ∈ T.window r, (rootWindowSum T k v r).toReal) / (T.window r).card

private theorem rootWindowSum_ne_top (k : ℕ) (v : T.Cell) (r : ℕ) :
    rootWindowSum T k v r ≠ ∞ := by unfold rootWindowSum; split <;> simp

private theorem grid_average_lower [Fintype A] [Nonempty A] (k : ℕ) [NeZero k]
    (l r : ℕ) (hr : l/3+3 ≤ r/3) :
    ((latticeSquare (r/3-(l/3+3))).card : ℝ) / (latticeSquare (r/3+2)).card *
      ((∑ a : A, (rootWindowSum T k (P.index (0,a)) l).toReal) / Fintype.card A) ≤ windowAverage (T := T) k r := by
  let S := T.window r
  let m := r/3-(l/3+3)
  let M := r/3+2
  let f (a : A) := (rootWindowSum T k (P.index (0,a)) l).toReal
  let h (v : T.Cell) := (rootWindowSum T k v r).toReal
  have hlow : P.periodic_grid m ⊆ S := P.inner_subset (by omega) hr
  have hhi : S ⊆ P.periodic_grid M := P.subset_outer r
  have hf (v : T.Cell) (hv : v ∈ P.periodic_grid m) : f (P.index.symm v).2 ≤ h v := by
    have h' := P.rootWindowSum_le_interior k hr ((P.mem_grid m v).mp hv) (P.index.symm v).2
    rw [Prod.eta, Equiv.apply_symm_apply] at h'
    exact ENNReal.toReal_mono (rootWindowSum_ne_top k v r) h'
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hlo : (0 : ℝ) < (latticeSquare m).card := pos_card_square m
  have hloCard : ((latticeSquare m).card : ℝ) * Fintype.card A ≤ (S.card : ℝ) := by
    exact_mod_cast (P.card_grid m ▸ card_le_card hlow)
  have hhiCard : (S.card : ℝ) ≤ ((latticeSquare M).card : ℝ) * Fintype.card A := by
    exact_mod_cast (P.card_grid M ▸ card_le_card hhi)
  have hSc : (0 : ℝ) < S.card := (mul_pos hlo hn).trans_le hloCard
  have hloSum : ((latticeSquare m).card : ℝ) * (∑ a, f a) ≤ ∑ v ∈ S, h v := by
    rw [← P.sum_grid]
    exact (sum_le_sum hf).trans (sum_le_sum_of_subset_of_nonneg hlow (fun _ _ _ => ENNReal.toReal_nonneg))
  change ((latticeSquare m).card : ℝ) / (latticeSquare M).card * ((∑ a, f a) / Fintype.card A) ≤
    (∑ v ∈ S, h v) / S.card
  rw [div_mul_div_comm]
  exact (div_le_div_of_nonneg_left (mul_nonneg hlo.le (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)) hSc
    hhiCard).trans (div_le_div_of_nonneg_right hloSum hSc.le)

private theorem grid_average_bounds [Fintype A] [Nonempty A] (k : ℕ) [NeZero k]
    (hfinite : ∀ a : A, rootMean T k (P.index (0,a)) ≠ ∞) (l r : ℕ) (hr : l/3+3 ≤ r/3) :
    let inner : ℝ := (latticeSquare (r/3-(l/3+3))).card
    let outer : ℝ := (latticeSquare (r/3+2)).card
    let lower := (∑ a : A, (rootWindowSum T k (P.index (0,a)) l).toReal) / Fintype.card A
    let upper := (∑ a : A, (rootMean T k (P.index (0,a))).toReal) / Fintype.card A
    inner / outer * lower ≤ windowAverage (T := T) k r ∧
      windowAverage (T := T) k r ≤ outer / inner * upper := by
  let S := T.window r
  let m := r/3-(l/3+3)
  let M := r/3+2
  let f (a : A) := (rootWindowSum T k (P.index (0,a)) l).toReal
  let g (a : A) := (rootMean T k (P.index (0,a))).toReal
  let h (v : T.Cell) := (rootWindowSum T k v r).toReal
  have hlow : P.periodic_grid m ⊆ S := P.inner_subset (by omega) hr
  have hhi : S ⊆ P.periodic_grid M := P.subset_outer r
  have hg (v : T.Cell) : h v ≤ g (P.index.symm v).2 := by
    have h' := P.rootMean_eq_representative k (P.index.symm v).1 (P.index.symm v).2
    rw [Prod.eta, Equiv.apply_symm_apply] at h'
    exact ENNReal.toReal_mono (hfinite _) ((rootWindowSum_le_rootMean k v r).trans_eq h')
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hlo : (0 : ℝ) < (latticeSquare m).card := pos_card_square m
  have hho : (0 : ℝ) < (latticeSquare M).card := pos_card_square M
  have hloCard : ((latticeSquare m).card : ℝ) * Fintype.card A ≤ (S.card : ℝ) := by
    exact_mod_cast (P.card_grid m ▸ card_le_card hlow)
  have hSc : (0 : ℝ) < S.card := (mul_pos hlo hn).trans_le hloCard
  change ((latticeSquare m).card : ℝ) / (latticeSquare M).card * ((∑ a, f a) / Fintype.card A) ≤
      (∑ v ∈ S, h v) / S.card ∧ (∑ v ∈ S, h v) / S.card ≤
      ((latticeSquare M).card : ℝ) / (latticeSquare m).card * ((∑ a, g a) / Fintype.card A)
  constructor
  · exact P.grid_average_lower k l r hr
  · have hhiSum : (∑ v ∈ S, h v) ≤ ((latticeSquare M).card : ℝ) * ∑ a, g a := by
      rw [← P.sum_grid]
      exact (sum_le_sum fun v _ => hg v).trans
        (sum_le_sum_of_subset_of_nonneg hhi (fun _ _ _ => ENNReal.toReal_nonneg))
    rw [div_mul_div_comm]
    exact (div_le_div_of_nonneg_right hhiSum hSc.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hho.le (sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
        (mul_pos hlo hn) hloCard)

include P in
private theorem ofReal_windowAverage_eq [Nonempty A] (k : ℕ) [NeZero k] (r : ℕ) (hr : 1 ≤ r/3) :
    ENNReal.ofReal (windowAverage (T := T) k r) = ENNReal.ofReal (meanOverColors .cell (T.patch r) k : ℝ) := by
  let S := T.window r
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have hS : S.Nonempty := ⟨P.index (0,a), P.inner r hr (0,a) (by simp)⟩
  have hCard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [windowAverage, ENNReal.ofReal_div_of_pos hCard, ENNReal.ofReal_sum_of_nonneg (by
    intro v _; exact ENNReal.toReal_nonneg), ENNReal.ofReal_natCast, cell_window_mean_eq_average T k r hS]
  simp only [ENNReal.ofReal_toReal (rootWindowSum_ne_top k _ r)]
  rfl

theorem hasMean_cell [Fintype A] [Nonempty A] (k : ℕ) [NeZero k]
    (hfinite : ∀ a : A, rootMean T k (P.index (0,a)) ≠ ∞) :
    HasMean T .cell k (ENNReal.ofReal ((∑ a : A, (rootMean T k (P.index (0,a))).toReal) / Fintype.card A)) := by
  let x := (∑ a : A, (rootMean T k (P.index (0,a))).toReal) / (Fintype.card A : ℝ)
  let repWindow (l : ℕ) := (∑ a : A, (rootWindowSum T k (P.index (0,a)) l).toReal) / (Fintype.card A : ℝ)
  have hRep (a : A) : Tendsto (fun l => (rootWindowSum T k (P.index (0,a)) l).toReal) atTop
      (𝓝 (rootMean T k (P.index (0,a))).toReal) := by
    apply (ENNReal.tendsto_toReal (hfinite a)).comp
    rw [rootMean_eq_iSup_rootWindowSum]
    exact tendsto_atTop_iSup (rootWindowSum_mono T k (P.index (0,a)))
  have hRepWindow : Tendsto repWindow atTop (𝓝 x) :=
    (tendsto_finsetSum univ (fun a _ => hRep a)).div_const _
  have hAvg : Tendsto (windowAverage (T := T) k) atTop (𝓝 x) := by
    apply tendsto_order.2
    constructor
    · intro y hy
      obtain ⟨l,hl⟩ := ((tendsto_order.mp hRepWindow).1 y hy).exists
      have ht : Tendsto (fun r : ℕ => ((latticeSquare (r/3-(l/3+3))).card : ℝ) /
          (latticeSquare (r/3+2)).card * repWindow l) atTop (𝓝 (repWindow l)) := by
        simpa only [one_mul] using (lattice_ratio_tendsto (l/3+3) 2).mul
          (tendsto_const_nhds (x := repWindow l))
      filter_upwards [(tendsto_order.mp ht).1 y hl, window_radius_tendsto.eventually_ge_atTop (l/3+3)]
        with r hy' hr
      exact hy'.trans_le (P.grid_average_bounds k hfinite l r hr).1
    · intro y hy
      have ht : Tendsto (fun r : ℕ => ((latticeSquare (r/3+2)).card : ℝ) /
          (latticeSquare (r/3-3)).card * x) atTop (𝓝 x) := by
        have hInv := (lattice_ratio_tendsto 3 2).inv₀ (by norm_num)
        simpa only [one_mul, inv_one, inv_div] using hInv.mul (tendsto_const_nhds (x := x))
      filter_upwards [(tendsto_order.mp ht).2 y hy, window_radius_tendsto.eventually_ge_atTop 3] with r hy' hr
      exact (P.grid_average_bounds k hfinite 0 r hr).2.trans_lt hy'
  have hlim := (ENNReal.continuous_ofReal.tendsto x).comp hAvg
  unfold HasMean
  apply hlim.congr'
  filter_upwards [window_radius_tendsto.eventually_ge_atTop 1] with r hr
  exact P.ofReal_windowAverage_eq k r hr

theorem hasMean_cell_top [Fintype A] [Nonempty A] (k : ℕ) [NeZero k] (a : A)
    (ha : rootMean T k (P.index (0,a)) = ∞) : HasMean T .cell k ∞ := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hAvg : Tendsto (windowAverage (T := T) k) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    let z := max x 0 + 1
    have hxz : x < z := by dsimp [z]; linarith [le_max_left x 0]
    have hz : 0 ≤ z := by dsimp [z]; linarith [le_max_right x 0]
    have hb : ENNReal.ofReal (z * Fintype.card A) < rootMean T k (P.index (0,a)) := by simp [ha]
    rw [rootMean_eq_iSup_rootWindowSum, lt_iSup_iff] at hb
    obtain ⟨l,hl⟩ := hb
    have hl' := ENNReal.toReal_strict_mono (rootWindowSum_ne_top k (P.index (0,a)) l) hl
    rw [ENNReal.toReal_ofReal (mul_nonneg hz hn.le)] at hl'
    let lower := (∑ b : A, (rootWindowSum T k (P.index (0,b)) l).toReal) / (Fintype.card A : ℝ)
    have hLower : x < lower := hxz.trans ((lt_div_iff₀ hn).mpr (hl'.trans_le
      (single_le_sum (f := fun b : A => (rootWindowSum T k (P.index (0,b)) l).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (mem_univ a))))
    have ht : Tendsto (fun r : ℕ => ((latticeSquare (r/3-(l/3+3))).card : ℝ) /
        (latticeSquare (r/3+2)).card * lower) atTop (𝓝 lower) := by
      simpa only [one_mul] using (lattice_ratio_tendsto (l/3+3) 2).mul (tendsto_const_nhds (x := lower))
    filter_upwards [(tendsto_order.mp ht).1 x hLower, window_radius_tendsto.eventually_ge_atTop (l/3+3)]
      with r hr' hr
    exact hr'.le.trans (P.grid_average_lower k l r hr)
  unfold HasMean
  apply (ENNReal.tendsto_ofReal_atTop.comp hAvg).congr'
  filter_upwards [window_radius_tendsto.eventually_ge_atTop 1] with r hr
  exact P.ofReal_windowAverage_eq k r hr

include P in

theorem hasMean_cell_spatialAnswer [Fintype A] [Nonempty A] (k : ℕ) [NeZero k] :
    HasMean T .cell k (spatialAnswer T .cell k) := by
  by_cases h : ∀ a, rootMean T k (P.index (0,a)) ≠ ∞
  · exact hasMean_spatialAnswer_of_hasMean T .cell k (P.hasMean_cell k h)
  · push Not at h
    obtain ⟨a,ha⟩ := h
    exact hasMean_spatialAnswer_of_hasMean T .cell k (P.hasMean_cell_top k a ha)

end LatticeWindows

end MO407222
end MO407222_Periodic
section MO407222_Cell

namespace MO407222.Tiling

open Finset MO407222.Geometry OMA.S_mo_407222 SimpleGraph
open scoped BigOperators Classical ENNReal

private abbrev neighborFintype {V U : Type} (G : SimpleGraph V) (e : V ≃ U) (nbr : U → Finset U)
    (h : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) : Fintype (G.neighborSet v) :=
  Fintype.ofFinset ((nbr (e v)).map e.symm.toEmbedding) (fun w => by
    simpa only [mem_map_equiv, Equiv.symm_symm, mem_neighborSet] using (h v w).symm)

noncomputable local instance hexNeighborFintype (v : hexTiling.Cell) :
    Fintype (hexTiling.dual.neighborSet v) :=
  neighborFintype hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm) v

noncomputable local instance cutNeighborFintype (v : truncTiling.Cell) :
    Fintype (truncTiling.dual.neighborSet v) :=
  neighborFintype truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj v

private theorem degree_eq_neighbors {V U : Type} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (e : V ≃ U) (nbr : U → Finset U)
    (adj : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) : G.degree v = (nbr (e v)).card := by
  rw [← card_neighborFinset_eq_degree, ← card_map e.toEmbedding]
  congr 1
  ext w
  simp only [mem_map_equiv, mem_neighborFinset, adj, Equiv.apply_symm_apply]

private def shortEstimate {U : Type} [DecidableEq U] (nbr : U → Finset U) (v : U) : ℚ :=
  1 + (nbr v).card * (30 : ℚ)⁻¹ +
    ∑ w ∈ (nbr v).biUnion nbr \ insert v (nbr v), (30 : ℚ)⁻¹ * (1 - (1 - (30 : ℚ)⁻¹) ^
      ((nbr v) ∩ (nbr w)).card)

private theorem short_eq_estimate {V U : Type} [DecidableEq U] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (e : V ≃ U) (nbr : U → Finset U)
    (adj : ∀ v w, G.Adj v w ↔ e w ∈ nbr (e v)) (v : V) :
    shortPathMean G 30 3 v = ENNReal.ofReal (shortEstimate nbr (e v) : ℝ) := by
  let S := (nbr (e v)).biUnion nbr \ insert (e v) (nbr (e v))
  have hSec : (secondNeighbors G v).map e.toEmbedding = S := by
    ext w
    simp only [secondNeighbors, S, mem_map_equiv, mem_sdiff, mem_insert, mem_biUnion,
      mem_neighborFinset, adj, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨⟨u,hvu,huw⟩,hn⟩
      exact ⟨⟨e u,hvu,huw⟩,fun h => hn (h.imp (fun hh => by simpa using congrArg e.symm hh) id)⟩
    · rintro ⟨⟨u,hvu,huw⟩,hn⟩
      refine ⟨⟨e.symm u, by simpa using hvu, by simpa using huw⟩,?_⟩
      exact fun h => hn (h.imp (fun h' => by simpa using congrArg e h') id)
  have hCom (w : V) : (commonNeighbors G v w).card = ((nbr (e v)) ∩ (nbr (e w))).card := by
    rw [← card_map e.toEmbedding]
    congr 1
    ext u
    simp only [commonNeighbors, mem_map_equiv, mem_inter, mem_neighborFinset, adj, Equiv.apply_symm_apply]
  have hPow (n : ℕ) : 0 ≤ (1 - (1 - (30 : ℝ)⁻¹) ^ n) := by
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hSum : ∀ w ∈ S, 0 ≤ (30 : ℝ)⁻¹ * (1 - (1 - (30 : ℝ)⁻¹) ^
      ((nbr (e v)) ∩ (nbr w)).card) := fun _ _ => mul_nonneg (by norm_num) (hPow _)
  rw [shortPathMean_three, degree_eq_neighbors G e nbr adj, shortEstimate]
  push_cast
  change _ = ENNReal.ofReal (1 + (nbr (e v)).card * (30 : ℝ)⁻¹ +
    ∑ w ∈ S, (30 : ℝ)⁻¹ * (1 - (1 - (30 : ℝ)⁻¹) ^ ((nbr (e v)) ∩ (nbr w)).card))
  rw [ENNReal.ofReal_add (by positivity) (sum_nonneg hSum),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_sum_of_nonneg hSum,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 30)]
  simp only [ENNReal.ofReal_ofNat]
  congr 1
  rw [← hSec, sum_map]
  apply sum_congr rfl
  intro w _
  rw [hCom, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 30), ENNReal.ofReal_ofNat]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem estimates_at_representatives :
    shortEstimate baseNeighbors 0 = 1 + 6/30 + 18/900 - 6/27000 ∧
    shortEstimate cutNeighbors (.original 0) = 1 + 12/30 + 42/900 - 12/27000 ∧
    shortEstimate cutNeighbors (.inserted 0 false) = 1 + 3/30 + 27/900 - 6/27000 ∧
    shortEstimate cutNeighbors (.inserted 0 true) = 1 + 3/30 + 27/900 - 6/27000 := by
  decide +kernel

private theorem hex_degree (v : hexTiling.Cell) : hexTiling.dual.degree v ≤ 6 := by
  rw [degree_eq_neighbors hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm)]
  exact card_image_le.trans (show directions.card ≤ 6 by decide)

private theorem cut_degree (v : truncTiling.Cell) : truncTiling.dual.degree v ≤ 12 := by
  rw [degree_eq_neighbors truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj]
  exact cutNeighbors_card_le _

theorem thirty_color_trunc_root_lower :
    (∑ b : Bool, rootMean truncTiling 30 (.inr (0,b))) + rootMean truncTiling 30 (.inl 0) ≥
      ENNReal.ofReal (3 + 18/30 + 96/900 - 24/27000) := by
  have lower (v : TruncCell) : ENNReal.ofReal ((shortEstimate cutNeighbors (tileIndex v)) : ℝ) ≤
      rootMean truncTiling 30 v := by
    exact le_of_eq_of_le (short_eq_estimate truncTiling.dual tileIndex cutNeighbors truncTiling_dual_adj v).symm
      ((reachability_mass_short_bounds truncTiling.dual 12 cut_degree 30 3 v).1.trans_eq
        (rootMean_eq_reachability_mass truncTiling 30 v).symm)
  rw [Fintype.sum_bool]
  refine le_trans ?_ (add_le_add (add_le_add (lower (.inr (0,true))) (lower (.inr (0,false)))) (lower (.inl 0)))
  change _ ≤ (ENNReal.ofReal ((shortEstimate cutNeighbors (.inserted 0 true)) : ℝ) +
    ENNReal.ofReal ((shortEstimate cutNeighbors (.inserted 0 false)) : ℝ)) +
    ENNReal.ofReal ((shortEstimate cutNeighbors (.original 0)) : ℝ)
  rw [estimates_at_representatives.2.2.2, estimates_at_representatives.2.2.1, estimates_at_representatives.2.1]
  push_cast
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem thirty_color_hex_root_upper :
    rootMean hexTiling 30 (0 : Site) ≤ ENNReal.ofReal (1 + 6/30 + 18/900 - 6/27000 + 1/100) := by
  refine le_of_eq_of_le (rootMean_eq_reachability_mass hexTiling 30 (0 : Site)) ?_
  refine le_trans (reachability_mass_short_bounds hexTiling.dual 6 hex_degree 30 3 (0 : Site)).2 ?_
  have hShort := short_eq_estimate hexTiling.dual (Equiv.refl Site) baseNeighbors
    (fun i j => (hexTiling_dual_adj i j).trans (base_neighbors_iff i j).symm) (0 : Site)
  refine le_of_eq_of_le (congrArg (· + ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹) hShort) ?_
  change ENNReal.ofReal ((shortEstimate baseNeighbors 0 : ℚ) : ℝ) +
    ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹ ≤ _
  rw [estimates_at_representatives.1]
  push_cast
  have htail : ((6 : ℝ≥0∞) / 30)^3 * (1 - (6 : ℝ≥0∞) / 30)⁻¹ = ENNReal.ofReal (1/100) := by
    have h : (6 : ℝ≥0∞) / 30 = ENNReal.ofReal (6/30) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 30)]
      simp
    rw [h, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
  rw [htail, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]

private theorem latticeNeighbors_translate (i j u : Site) (h : latticeNeighbors i j) :
    latticeNeighbors (i+u) (j+u) := by
  rw [latticeNeighbors_iff_directions] at h ⊢
  rwa [add_sub_add_right_eq_sub]

private theorem triangleNeighbors_translate (i j u : Site) (b : Bool) (h : triangleNeighbors i j b) :
    triangleNeighbors (i+u) (j+u) b := by
  obtain ⟨o,ho,he⟩ := (triangleNeighbors_iff_corners i j b).mp h
  apply (triangleNeighbors_iff_corners _ _ _).mpr
  exact ⟨o,ho,by rw [add_right_comm, he]⟩

private def hexIndex : (Site × Unit) ≃ hexTiling.Cell where
  toFun := Prod.fst
  invFun i := (i,())
  left_inv := by rintro ⟨i,⟨⟩⟩; rfl
  right_inv := fun _ => rfl

private def cutIndex : (Site × Option Bool) ≃ truncTiling.Cell where
  toFun
  | (i,none) => .inl i
  | (i,some b) => .inr (i,b)
  invFun
  | .inl i => (i,none)
  | .inr (i,b) => (i,some b)
  left_inv := by rintro ⟨i,a⟩; cases a <;> rfl
  right_inv := by rintro (i | ⟨i,b⟩) <;> rfl

private def hexWindows : LatticeWindows hexTiling Unit where
  index := hexIndex
  adjTranslate := fun u x y h => (hexTiling_dual_adj _ _).mpr
    (latticeNeighbors_translate x.1 y.1 u ((hexTiling_dual_adj _ _).mp h))
  inner := by
    intro r _ x hx
    have h := (mem_latticeSquare _ _).mp hx
    apply (hex_window_sandwich r x.1).1
    exact ⟨by omega, by omega⟩
  outer := by
    intro r x hx
    have h := (hex_window_sandwich r x.1).2 hx
    apply (mem_latticeSquare _ _).mpr
    obtain ⟨h₁,h₂⟩ := h
    exact ⟨by omega, by omega⟩

private def cutWindows : LatticeWindows truncTiling (Option Bool) where
  index := cutIndex
  adjTranslate := by
    rintro u ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · exact (cut_dual_original _ _).mpr (latticeNeighbors_translate i j u ((cut_dual_original i j).mp h))
    · exact ((cut_dual_triangle_original _ _ _).mpr
        (triangleNeighbors_translate j i u _ ((cut_dual_triangle_original j i _).mp h.symm))).symm
    · exact (cut_dual_triangle_original _ _ _).mpr
        (triangleNeighbors_translate i j u _ ((cut_dual_triangle_original i j _).mp h))
    · exact (cut_dual_no_triangles i j _ _ h).elim
  inner := by
    rintro r hr ⟨i,b⟩ hi
    change i ∈ latticeSquare (r/3-1) at hi
    obtain ⟨h₁,h₂⟩ := (mem_latticeSquare _ _).mp hi
    cases b
    · exact (trunc_window_sandwich r (.inl i)).1 ⟨by omega, by omega⟩
    · rw [abs_le] at h₁ h₂
      exact (trunc_window_sandwich r (.inr (i,_))).1 ⟨by omega, by omega, by omega, by omega⟩
  outer := by
    rintro r ⟨i,b⟩ hi
    change i ∈ latticeSquare (r/3+2)
    apply (mem_latticeSquare _ _).mpr
    cases b
    · exact (trunc_window_sandwich r (.inl i)).2 hi
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := (trunc_window_sandwich r (.inr (i,_))).2 hi
      exact ⟨abs_le.mpr ⟨h₁,by omega⟩,abs_le.mpr ⟨h₃,by omega⟩⟩

private theorem rootMean_ne_top_of_degree_lt (T : PlaneTiling) [∀ v, Fintype (T.dual.neighborSet v)]
    (d k : ℕ) [NeZero k] (hd : d < k) (degreeBound : ∀ v, T.dual.degree v ≤ d) (v : T.Cell) :
    rootMean T k v ≠ ∞ := by
  have hlt : (d : ℝ≥0∞) / k < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by simp [NeZero.ne k])) (Or.inl (by simp)), one_mul]
    exact_mod_cast hd
  apply ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne')
  rw [rootMean_eq_reachability_mass]
  simpa [shortPathMean] using (reachability_mass_short_bounds T.dual d degreeBound k 0 v).2

theorem hex_cell_spatialAnswer (k : ℕ) [NeZero k] : HasMean hexTiling .cell k (spatialAnswer hexTiling .cell k) :=
  hexWindows.hasMean_cell_spatialAnswer k

theorem trunc_cell_spatialAnswer (k : ℕ) [NeZero k] : HasMean truncTiling .cell k (spatialAnswer truncTiling .cell k) :=
  cutWindows.hasMean_cell_spatialAnswer k

theorem thirty_color_plane_cell_gap : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
    HasMean hexTiling .cell 30 (ENNReal.ofReal x) ∧ HasMean truncTiling .cell 30 (ENNReal.ofReal y) ∧
      (148 : ℝ)/27000 ≤ y-x := by
  have hHex := rootMean_ne_top_of_degree_lt hexTiling 6 30 (by decide) hex_degree
  have hCut := rootMean_ne_top_of_degree_lt truncTiling 12 30 (by decide) cut_degree
  let x := (∑ a : Unit, (rootMean hexTiling 30 (hexWindows.index (0,a))).toReal) / (Fintype.card Unit : ℝ)
  let y := (∑ a : Option Bool, (rootMean truncTiling 30 (cutWindows.index (0,a))).toReal) /
    (Fintype.card (Option Bool) : ℝ)
  refine ⟨x,y,by positivity,by positivity,hexWindows.hasMean_cell 30 (fun _ => hHex _),
    cutWindows.hasMean_cell 30 (fun _ => hCut _),?_⟩
  have hx : x ≤ 1 + 6/30 + 18/900 - 6/27000 + 1/100 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top thirty_color_hex_root_upper
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    dsimp only [x]
    rw [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one]
    exact h
  have hy : 1 + 6/30 + 32/900 - 8/27000 ≤ y := by
    let a := rootMean truncTiling 30 (.inr (0,true))
    let b := rootMean truncTiling 30 (.inr (0,false))
    let c := rootMean truncTiling 30 (.inl 0)
    have ha : a ≠ ∞ := hCut _
    have hb : b ≠ ∞ := hCut _
    have hc : c ≠ ∞ := hCut _
    have hab := ENNReal.add_ne_top.mpr ⟨ha,hb⟩
    have h : ENNReal.ofReal (3 + 18/30 + 96/900 - 24/27000) ≤ a+b+c := by
      simpa only [Fintype.sum_bool] using thirty_color_trunc_root_lower
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab,hc⟩) h
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_add hab hc, ENNReal.toReal_add ha hb] at h'
    dsimp only [y]
    rw [Fintype.sum_option, Fintype.sum_bool, show (Fintype.card (Option Bool) : ℝ) = 3 by simp]
    change _ ≤ (c.toReal + (a.toReal + b.toReal)) / 3
    linarith
  linarith

theorem cell_not_determined_by_corners : ¬ DeterminedByCorners .cell := by
  intro determined
  obtain ⟨x,y,hx,hy,hHex,hCut,gap⟩ := thirty_color_plane_cell_gap
  have equal := determined 30 (by decide) hexTiling truncTiling 3 _ _
    hex_hasCornerMean trunc_hasCornerMean hHex hCut
  have realEqual := congrArg ENNReal.toReal equal
  rw [ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] at realEqual
  linarith

end MO407222.Tiling
end MO407222_Cell

open OMA.S_mo_407222 MO407222

theorem OMA.solution : OMA.R_mo_407222_R1.H4 := by
  exact ⟨fun T cells _ k _ s => meanOverColors_eq_edgeAverage (T.onCells cells) k s,
    fun T k _ v => rootMean_eq_iSup_rootWindowSum T k v,
    Tiling.cluster_not_determined_by_corners, Tiling.cell_not_determined_by_corners⟩
