import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! Eliminate the sparse range by balanced star cuts, equality cases and two-walk counts. -/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1_H2_R1

/-! A four-cut bound for a triangle-free graph dominated by four vertices. -/

namespace Erdos23Four

open Finset SimpleGraph
open scoped BigOperators

private theorem orient_zero (r : Fin 4) :
  let orient (t : Fin 4) (r : Fin 4) : Bool :=
    if r = 0 then false else if r = 1 then decide (2 ≤ t.val) else if r = 2 then decide (t.val % 2 = 1) else decide (t.val = 1 ∨ t.val = 2)
  orient 0 r = false := by
  intro orient
  fin_cases r <;> decide

private theorem orient_count :
  let orient (t : Fin 4) (r : Fin 4) : Bool :=
    if r = 0 then false else if r = 1 then decide (2 ≤ t.val) else if r = 2 then decide (t.val % 2 = 1) else decide (t.val = 1 ∨ t.val = 2)
  ∀ r s : Fin 4, r ≠ s → ∀ a b : Bool,
      (∑ t : Fin 4,
        if (orient t r == a) = (orient t s == b) then (1 : ℕ) else 0) = 2 := by
  intro orient
  decide

private theorem even_loss (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (c : Fin 22 → Bool) :
    Even (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
  let H : SimpleGraph (Fin 22) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun i h => G.irrefl h.1⟩ }
  let _ : DecidableRel H.Adj := fun i j =>
    inferInstanceAs (Decidable (G.Adj i j ∧ c i = c j))
  have row (i : Fin 22) : (∑ j, if H.Adj i j then (1 : ℕ) else 0) = H.degree i := by
    rw [← Finset.sum_filter, ← H.neighborFinset_eq_filter]
    simp
  change Even (∑ i, ∑ j, if H.Adj i j then (1 : ℕ) else 0)
  simp only [row, H.sum_degrees_eq_twice_card_edges, even_two_mul]

theorem boundary_add_internal (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (D : Finset (Fin 22)) :
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  boundary D + (∑ i ∈ D, ∑ j, if j ∈ D ∧ G.Adj i j then 1 else 0) =
      ∑ i ∈ D, G.degree i := by
  intro boundary
  unfold boundary
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  have row : (∑ j, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
    simp
  rw [← row]
  exact sum_congr rfl fun j _ => by
    by_cases h : G.Adj i j <;> by_cases hj : j ∈ D <;> simp [h, hj]

theorem four_cut_of_boundary (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (D : Finset (Fin 22)) (hc : D.card = 4)
    (dom : ∀ i ∉ D, ∃ v ∈ D, G.Adj i v)
    (small : G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0) ≤ 89) :
    ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 := by
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  let orient (t : Fin 4) (r : Fin 4) : Bool :=
    if r = 0 then false else if r = 1 then decide (2 ≤ t.val) else if r = 2 then decide (t.val % 2 = 1) else decide (t.val = 1 ∨ t.val = 2)
  change G.edgeFinset.card + boundary D ≤ 89 at small
  have oz (r : Fin 4) : orient 0 r = false := orient_zero r
  classical
  let f (i : Fin 22) : Fin 22 := if h : i ∈ D then i else (dom i h).choose
  have fc (i : Fin 22) : f i ∈ D := by
    by_cases h : i ∈ D
    · simp [f, h]
    · simpa [f, h] using (dom i h).choose_spec.1
  have fe {i : Fin 22} (h : i ∈ D) : f i = i := by simp [f, h]
  have fa {i : Fin 22} (h : i ∉ D) : G.Adj i (f i) := by
    simpa [f, h] using (dom i h).choose_spec.2
  let e : {i // i ∈ D} ≃ Fin 4 := Finset.equivFinOfCardEq hc
  let r (i : Fin 22) : Fin 4 := e ⟨f i, fc i⟩
  let c (t : Fin 4) (i : Fin 22) := orient t (r i) == decide (i ∈ D)
  let bad (t : Fin 4) (i j : Fin 22) : ℕ :=
    if G.Adj i j ∧ c t i = c t j then 1 else 0
  let ext (i j : Fin 22) : ℕ := if G.Adj i j ∧ f i ≠ f j then 1 else 0
  have count (i j : Fin 22) : (∑ t, bad t i j) = 2 * ext i j := by
    by_cases edge : G.Adj i j
    · by_cases same : f i = f j
      · have opp : ¬(i ∈ D ↔ j ∈ D) := by
          intro h
          by_cases hi : i ∈ D
          · exact edge.ne ((fe hi).symm.trans (same.trans (fe (h.mp hi))))
          · have hj : j ∉ D := fun hj => hi (h.mpr hj)
            have ji : G.Adj j (f i) := same ▸ fa hj
            exact tri _ (is3Clique_triple_iff.mpr ⟨edge, fa hi, ji⟩)
        have ranks : r i = r j := congrArg e (Subtype.ext same)
        have never (t : Fin 4) : c t i ≠ c t j := by
          cases ht : orient t (r j) <;> by_cases hi : i ∈ D <;>
            by_cases hj : j ∈ D <;> simp_all [c]
        simp [bad, ext, same, never]
      · have ranks : r i ≠ r j := fun eq =>
          same (congrArg Subtype.val (e.injective eq))
        simpa [bad, ext, edge, same, c, orient] using
          orient_count (r i) (r j) ranks (decide (i ∈ D)) (decide (j ∈ D))
    · simp [bad, ext, edge]
  let mark (i j : Fin 22) : ℕ := if i ∉ D ∧ j = f i then 1 else 0
  have pay (i j : Fin 22) : ext i j + mark i j + mark j i ≤
      if G.Adj i j then 1 else 0 := by
    by_cases a : i ∉ D ∧ j = f i
    · obtain ⟨hi, rfl⟩ := a
      simp [ext, mark, hi, fc, fe (fc i), fa hi]
    by_cases b : j ∉ D ∧ i = f j
    · obtain ⟨hj, rfl⟩ := b
      simp [ext, mark, hj, fc, fe (fc j), (fa hj).symm]
    by_cases edge : G.Adj i j
    · simp [ext, mark, a, b, edge]
      split <;> decide
    · simp [ext, mark, a, b, edge]
  have marks : (∑ i, ∑ j, mark i j) = Dᶜ.card := by
    have single (i : Fin 22) : (∑ j, mark i j) = if i ∈ Dᶜ then 1 else 0 := by
      by_cases h : i ∈ D <;> simp [mark, h]
    simp only [single, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have row (i : Fin 22) : (∑ j, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
    simp
  have adjSum : (∑ i, ∑ j, if G.Adj i j then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
    simpa only [row] using G.sum_degrees_eq_twice_card_edges
  have outside : Dᶜ.card = 18 := by simp [Finset.card_compl, hc]
  have cap : (∑ i, ∑ j, ext i j) + 36 ≤ 2 * G.edgeFinset.card := by
    have h := sum_le_sum (s := (univ : Finset (Fin 22))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin 22))) (fun j _ => pay i j))
    have rev : (∑ i, ∑ j, mark j i) = Dᶜ.card := Finset.sum_comm.trans marks
    simp only [sum_add_distrib, marks, rev, adjSum, outside] at h
    omega
  let loss (t : Fin 4) : ℕ := ∑ i, ∑ j, bad t i j
  have total : (∑ t, loss t) = 2 * (∑ i, ∑ j, ext i j) := by
    change (∑ t, ∑ i, ∑ j, bad t i j) = _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact sum_congr rfl (fun i _ => Finset.sum_comm.trans (sum_congr rfl (fun j _ => count i j)))
  let incident (i j : Fin 22) : ℕ := if i ∈ D ∧ j ∉ D ∧ G.Adj i j then 1 else 0
  have aligned (i j : Fin 22) :
      (if G.Adj i j then (1 : ℕ) else 0) ≤ bad 0 i j + incident i j + incident j i := by
    by_cases he : G.Adj i j
    · have hr := he.symm
      by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;>
        simp [bad, c, oz, incident, he, hr, hi, hj]
    · simp [he]
  have incidentSum : (∑ i, ∑ j, incident i j) = boundary D := by
    have h (i : Fin 22) : (∑ j, incident i j) =
        if i ∈ D then (∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) else 0 := by
      by_cases hi : i ∈ D <;> simp [incident, hi]
    simp only [boundary, h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have lower : 2 * G.edgeFinset.card ≤ loss 0 + 2 * boundary D := by
    have h := sum_le_sum (s := (univ : Finset (Fin 22))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin 22))) (fun j _ => aligned i j))
    have rev : (∑ i, ∑ j, incident j i) = boundary D :=
      Finset.sum_comm.trans incidentSum
    simp only [sum_add_distrib, adjSum, incidentSum, rev] at h
    change 2 * G.edgeFinset.card ≤ loss 0 + boundary D + boundary D at h
    omega
  by_contra! none
  have high (t : Fin 4) : 36 ≤ loss t := by
    have h := none (c t)
    have ev := even_loss G (c t)
    change 34 < loss t at h
    change Even (loss t) at ev
    obtain ⟨k, hk⟩ := ev
    omega
  have h1 := high 1
  have h2 := high 2
  have h3 := high 3
  simp only [Fin.sum_univ_four] at total
  omega

end Erdos23Four
namespace CutImprovement
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exchange (S : Finset V) (hi : ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) (c : V → Bool) :
  let bad (c : V → Bool) (u v : V) : ℕ := if G.Adj u v ∧ c u = c v then 1 else 0
  let loss (c : V → Bool) := ∑ u, ∑ v, bad c u v
  let row (c : V → Bool) (u : V) := ∑ v, bad c u v
  let flip (S : Finset V) (c : V → Bool) (u : V) := if u ∈ S then !(c u) else c u
  loss (flip S c) + 4*(∑ u ∈ S, row c u) =
      loss c + 2*(∑ u ∈ S, G.degree u) := by
  intro bad loss row flip
  let B (u v : V) := if u ∈ S then bad c u v else 0
  let E (u v : V) := if u ∈ S ∧ G.Adj u v then 1 else 0
  have eq (u v : V) :
      bad (flip S c) u v + 2*B u v + 2*B v u =
        bad c u v + E u v + E v u := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [bad,B,E,hu,hv,hi u hu v hv,hi v hv u hu]
    all_goals
      cases h1 : c u <;> cases h2 : c v <;> by_cases he : G.Adj u v <;>
        simp [B,E,bad,flip,hu,hv,h1,h2,he,show G.Adj v u ↔ G.Adj u v from G.adj_comm v u]
  have hb : (∑ u, ∑ v, B u v) = ∑ u ∈ S, row c u := by
    simp [B,row]
  have hd (u : V) : (∑ v, E u v) = if u ∈ S then G.degree u else 0 := by
    by_cases h : u ∈ S
    · simp only [E,h,true_and,if_true,← Finset.sum_filter,← G.neighborFinset_eq_filter]
      simp
    · simp [E,h]
  have he : (∑ u, ∑ v, E u v) = ∑ u ∈ S, G.degree u := by
    simp [hd]
  have hh := Finset.sum_congr (s₁ := (univ : Finset V)) rfl
    (fun u _ => Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => eq u v))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  rw [show (∑ u, ∑ v, B v u) = ∑ u, ∑ v, B u v from sum_comm,
      show (∑ u, ∑ v, E v u) = ∑ u, ∑ v, E u v from sum_comm,hb,he] at hh
  unfold loss
  omega

end CutImprovement
namespace Erdos23Five

open Finset SimpleGraph
open scoped BigOperators

private theorem orient_zero (r : Fin 5) :
  let orient (t : Fin 12) (r : Fin 5) : Bool :=
    match t with
    | 0 | 1 => false
    | 2 => decide (r = 0 ∨ r = 1)
    | 3 => decide (r = 0 ∨ r = 2)
    | 4 => decide (r = 0 ∨ r = 3)
    | 5 => decide (r = 0 ∨ r = 4)
    | 6 => decide (r = 1 ∨ r = 2)
    | 7 => decide (r = 1 ∨ r = 3)
    | 8 => decide (r = 1 ∨ r = 4)
    | 9 => decide (r = 2 ∨ r = 3)
    | 10 => decide (r = 2 ∨ r = 4)
    | 11 => decide (r = 3 ∨ r = 4)
  orient 0 r = false := by
  intro orient
  fin_cases r <;> decide

set_option maxRecDepth 8192 in
private theorem orient_count :
  let orient (t : Fin 12) (r : Fin 5) : Bool :=
    match t with
    | 0 | 1 => false
    | 2 => decide (r = 0 ∨ r = 1)
    | 3 => decide (r = 0 ∨ r = 2)
    | 4 => decide (r = 0 ∨ r = 3)
    | 5 => decide (r = 0 ∨ r = 4)
    | 6 => decide (r = 1 ∨ r = 2)
    | 7 => decide (r = 1 ∨ r = 3)
    | 8 => decide (r = 1 ∨ r = 4)
    | 9 => decide (r = 2 ∨ r = 3)
    | 10 => decide (r = 2 ∨ r = 4)
    | 11 => decide (r = 3 ∨ r = 4)
  ∀ r s : Fin 5, r ≠ s → ∀ a b : Bool,
      (∑ t : Fin 12,
        if (orient t r == a) = (orient t s == b) then (1 : ℕ) else 0) = 6 := by
  intro orient
  decide

private theorem even_loss (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (c : Fin 22 → Bool) :
    Even (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
  let H : SimpleGraph (Fin 22) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun i h => G.irrefl h.1⟩ }
  let _ : DecidableRel H.Adj := fun i j =>
    inferInstanceAs (Decidable (G.Adj i j ∧ c i = c j))
  have row (i : Fin 22) : (∑ j, if H.Adj i j then (1 : ℕ) else 0) = H.degree i := by
    rw [← Finset.sum_filter, ← H.neighborFinset_eq_filter]
    simp
  change Even (∑ i, ∑ j, if H.Adj i j then (1 : ℕ) else 0)
  simp only [row, H.sum_degrees_eq_twice_card_edges, even_two_mul]

theorem boundary_add_internal (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (D : Finset (Fin 22)) :
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  boundary D + (∑ i ∈ D, ∑ j, if j ∈ D ∧ G.Adj i j then 1 else 0) =
      ∑ i ∈ D, G.degree i := by
  intro boundary
  unfold boundary
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  have row : (∑ j, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
    simp
  rw [← row]
  exact sum_congr rfl fun j _ => by
    by_cases h : G.Adj i j <;> by_cases hj : j ∈ D <;> simp [h, hj]

theorem five_cut_of_boundary (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (D : Finset (Fin 22)) (hc : D.card = 5) (v : Fin 22) (hd : D = G.neighborFinset v)
    (dom : ∀ i ∉ D, ∃ v ∈ D, G.Adj i v)
    (small : 2 * G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0) ≤ 142) :
    ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 := by
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  let orient (t : Fin 12) (r : Fin 5) : Bool :=
    match t with
    | 0 | 1 => false
    | 2 => decide (r = 0 ∨ r = 1)
    | 3 => decide (r = 0 ∨ r = 2)
    | 4 => decide (r = 0 ∨ r = 3)
    | 5 => decide (r = 0 ∨ r = 4)
    | 6 => decide (r = 1 ∨ r = 2)
    | 7 => decide (r = 1 ∨ r = 3)
    | 8 => decide (r = 1 ∨ r = 4)
    | 9 => decide (r = 2 ∨ r = 3)
    | 10 => decide (r = 2 ∨ r = 4)
    | 11 => decide (r = 3 ∨ r = 4)
  let fbad (c : Fin 22 → Bool) (u v : Fin 22) : ℕ := if G.Adj u v ∧ c u = c v then 1 else 0
  let floss (c : Fin 22 → Bool) := ∑ u, ∑ v, fbad c u v
  let frow (c : Fin 22 → Bool) (u : Fin 22) := ∑ v, fbad c u v
  let toggle (S : Finset (Fin 22)) (c : Fin 22 → Bool) (u : Fin 22) := if u ∈ S then !(c u) else c u
  change 2 * G.edgeFinset.card + boundary D ≤ 142 at small
  have oz (r : Fin 5) : orient 0 r = false := orient_zero r
  classical
  let f (i : Fin 22) : Fin 22 := if h : i ∈ D then i else (dom i h).choose
  have fc (i : Fin 22) : f i ∈ D := by
    by_cases h : i ∈ D
    · simp [f, h]
    · simpa [f, h] using (dom i h).choose_spec.1
  have fe {i : Fin 22} (h : i ∈ D) : f i = i := by simp [f, h]
  have fa {i : Fin 22} (h : i ∉ D) : G.Adj i (f i) := by
    simpa [f, h] using (dom i h).choose_spec.2
  let e : {i // i ∈ D} ≃ Fin 5 := Finset.equivFinOfCardEq hc
  let r (i : Fin 22) : Fin 5 := e ⟨f i, fc i⟩
  let c (t : Fin 12) (i : Fin 22) := orient t (r i) == decide (i ∈ D)
  let bad (t : Fin 12) (i j : Fin 22) : ℕ :=
    if G.Adj i j ∧ c t i = c t j then 1 else 0
  let ext (i j : Fin 22) : ℕ := if G.Adj i j ∧ f i ≠ f j then 1 else 0
  have count (i j : Fin 22) : (∑ t, bad t i j) = 6 * ext i j := by
    by_cases edge : G.Adj i j
    · by_cases same : f i = f j
      · have opp : ¬(i ∈ D ↔ j ∈ D) := by
          intro h
          by_cases hi : i ∈ D
          · exact edge.ne ((fe hi).symm.trans (same.trans (fe (h.mp hi))))
          · have hj : j ∉ D := fun hj => hi (h.mpr hj)
            have ji : G.Adj j (f i) := same ▸ fa hj
            exact tri _ (is3Clique_triple_iff.mpr ⟨edge, fa hi, ji⟩)
        have ranks : r i = r j := congrArg e (Subtype.ext same)
        have never (t : Fin 12) : c t i ≠ c t j := by
          cases ht : orient t (r j) <;> by_cases hi : i ∈ D <;>
            by_cases hj : j ∈ D <;> simp_all [c]
        simp [bad, ext, same, never]
      · have ranks : r i ≠ r j := fun eq =>
          same (congrArg Subtype.val (e.injective eq))
        simpa [bad, ext, edge, same, c, orient] using
          orient_count (r i) (r j) ranks (decide (i ∈ D)) (decide (j ∈ D))
    · simp [bad, ext, edge]
  let mark (i j : Fin 22) : ℕ := if i ∉ D ∧ j = f i then 1 else 0
  have pay (i j : Fin 22) : ext i j + mark i j + mark j i ≤
      if G.Adj i j then 1 else 0 := by
    by_cases a : i ∉ D ∧ j = f i
    · obtain ⟨hi, rfl⟩ := a
      simp [ext, mark, hi, fc, fe (fc i), fa hi]
    by_cases b : j ∉ D ∧ i = f j
    · obtain ⟨hj, rfl⟩ := b
      simp [ext, mark, hj, fc, fe (fc j), (fa hj).symm]
    by_cases edge : G.Adj i j
    · simp [ext, mark, a, b, edge]
      split <;> decide
    · simp [ext, mark, a, b, edge]
  have marks : (∑ i, ∑ j, mark i j) = Dᶜ.card := by
    have single (i : Fin 22) : (∑ j, mark i j) = if i ∈ Dᶜ then 1 else 0 := by
      by_cases h : i ∈ D <;> simp [mark, h]
    simp only [single, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have row (i : Fin 22) : (∑ j, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
    simp
  have adjSum : (∑ i, ∑ j, if G.Adj i j then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
    simpa only [row] using G.sum_degrees_eq_twice_card_edges
  have outside : Dᶜ.card = 17 := by simp [Finset.card_compl, hc]
  have cap : (∑ i, ∑ j, ext i j) + 34 ≤ 2 * G.edgeFinset.card := by
    have h := sum_le_sum (s := (univ : Finset (Fin 22))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin 22))) (fun j _ => pay i j))
    have rev : (∑ i, ∑ j, mark j i) = Dᶜ.card := Finset.sum_comm.trans marks
    simp only [sum_add_distrib, marks, rev, adjSum, outside] at h
    omega
  let loss (t : Fin 12) : ℕ := ∑ i, ∑ j, bad t i j
  have total : (∑ t, loss t) = 6 * (∑ i, ∑ j, ext i j) := by
    change (∑ t, ∑ i, ∑ j, bad t i j) = _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact sum_congr rfl (fun i _ => Finset.sum_comm.trans (sum_congr rfl (fun j _ => count i j)))
  let incident (i j : Fin 22) : ℕ := if i ∈ D ∧ j ∉ D ∧ G.Adj i j then 1 else 0
  have aligned (i j : Fin 22) :
      (if G.Adj i j then (1 : ℕ) else 0) ≤ bad 0 i j + incident i j + incident j i := by
    by_cases he : G.Adj i j
    · have hr := he.symm
      by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;>
        simp [bad, c, oz, incident, he, hr, hi, hj]
    · simp [he]
  have incidentSum : (∑ i, ∑ j, incident i j) = boundary D := by
    have h (i : Fin 22) : (∑ j, incident i j) =
        if i ∈ D then (∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) else 0 := by
      by_cases hi : i ∈ D <;> simp [incident, hi]
    simp only [boundary, h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have lower : 2 * G.edgeFinset.card ≤ loss 0 + 2 * boundary D := by
    have h := sum_le_sum (s := (univ : Finset (Fin 22))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin 22))) (fun j _ => aligned i j))
    have rev : (∑ i, ∑ j, incident j i) = boundary D :=
      Finset.sum_comm.trans incidentSum
    simp only [sum_add_distrib, adjSum, incidentSum, rev] at h
    change 2 * G.edgeFinset.card ≤ loss 0 + boundary D + boundary D at h
    omega
  by_contra! none
  have high (t : Fin 12) : 36 + (if orient t (r v) then 2 else 0) ≤ loss t := by
    by_cases hot : orient t (r v) = true
    · have hv : v ∉ D := by simp [hd]
      have hrow : frow (c t) v = 3 := by
        have CV : c t v = false := by simp [c,hot,hv]
        have ee : (∑ z : Fin 5, if orient t z = false then (1:ℕ) else 0) = 3 := by
          have aux : ∀ k : Fin 12, ∀ z : Fin 5, orient k z = true →
              (∑ i : Fin 5, if orient k i = false then (1:ℕ) else 0) = 3 := by decide
          exact aux t _ hot
        have roweq : frow (c t) v =
            ∑ j ∈ D, if c t j = false then (1:ℕ) else 0 := by
          unfold frow fbad
          rw [hd,G.neighborFinset_eq_filter,sum_filter]
          apply sum_congr rfl
          intro j _
          by_cases h : G.Adj v j <;> cases hj : c t j <;> simp [h,CV,hj]
        rw [roweq,← ee]
        apply sum_bij (fun j hj => e ⟨j,hj⟩)
        · intros; exact mem_univ _
        · intro i hi j hj he
          exact congrArg Subtype.val (e.injective he)
        · intro z _
          exact ⟨(e.symm z).val,(e.symm z).property,e.apply_symm_apply z⟩
        · intro j hj
          have hr : r j = e ⟨j,hj⟩ := congrArg e (Subtype.ext (fe hj))
          simp [c,hr,hj]
      have hdg : G.degree v = 5 := by simpa [hd] using hc
      have hx := CutImprovement.exchange G {v} (by simp) (c t)
      change floss (toggle {v} (c t)) + 4*(∑ u ∈ ({v} : Finset (Fin 22)), frow (c t) u) =
        floss (c t) + 2*(∑ u ∈ ({v} : Finset (Fin 22)), G.degree u) at hx
      simp only [sum_singleton,hrow,hdg] at hx
      let d := toggle {v} (c t)
      have hl : 34 < floss d := none d
      have ev : Even (floss d) := even_loss G d
      obtain ⟨k,hk⟩ := ev
      change floss d + _ = loss t + _ at hx
      rw [if_pos hot]
      omega
    rw [if_neg hot]
    have h := none (c t)
    have ev := even_loss G (c t)
    change 34 < loss t at h
    change Even (loss t) at ev
    obtain ⟨k, hk⟩ := ev
    omega
  have same : loss 1 = loss 0 := by
    have eq : c 1 = c 0 := by
      funext i
      have hh : orient 1 (r i) = orient 0 (r i) := by rfl
      simp only [c,hh]
    simp only [loss,bad,eq]
  let T := (univ : Finset (Fin 12)).erase 0
  have hs := sum_le_sum (s := T.erase 1) (fun i _ => high i)
  have sz : (T.erase 1).card = 10 := by decide
  have freq : ∀ z : Fin 5, (∑ i ∈ T.erase 1, if orient i z then (2:ℕ) else 0) = 8 := by
    unfold T
    decide
  rw [sum_add_distrib, freq, sum_const,sz,smul_eq_mul] at hs
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin 12))] at total
  have eq := sum_erase_add T loss (show (1 : Fin 12) ∈ T by decide)
  unfold T at *
  omega

private theorem tight (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (D : Finset (Fin 22)) (hc : D.card = 5) (v : Fin 22) (hd : D = G.neighborFinset v)
    (small : 2 * G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0) ≤ 143)
    (none : ∀ c : Fin 22 → Bool, 34 < ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0)
    (f : Fin 22 → Fin 22) (fc : ∀ i, f i ∈ D)
    (fe : ∀ {i}, i ∈ D → f i = i)
    (fa : ∀ {i}, i ∉ D → G.Adj i (f i))
    (t : Fin 12) (ht : t ∈ ((univ : Finset (Fin 12)).erase 0).erase 1) :
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  let orient (t : Fin 12) (r : Fin 5) : Bool :=
    match t with
    | 0 | 1 => false
    | 2 => decide (r = 0 ∨ r = 1)
    | 3 => decide (r = 0 ∨ r = 2)
    | 4 => decide (r = 0 ∨ r = 3)
    | 5 => decide (r = 0 ∨ r = 4)
    | 6 => decide (r = 1 ∨ r = 2)
    | 7 => decide (r = 1 ∨ r = 3)
    | 8 => decide (r = 1 ∨ r = 4)
    | 9 => decide (r = 2 ∨ r = 3)
    | 10 => decide (r = 2 ∨ r = 4)
    | 11 => decide (r = 3 ∨ r = 4)
  let fbad (c : Fin 22 → Bool) (u v : Fin 22) : ℕ := if G.Adj u v ∧ c u = c v then 1 else 0
  let floss (c : Fin 22 → Bool) := ∑ u, ∑ v, fbad c u v
  let frow (c : Fin 22 → Bool) (u : Fin 22) := ∑ v, fbad c u v
  let toggle (S : Finset (Fin 22)) (c : Fin 22 → Bool) (u : Fin 22) := if u ∈ S then !(c u) else c u
  let e := Finset.equivFinOfCardEq hc
    let r (i : Fin 22) := e ⟨f i, fc i⟩
    let c (i : Fin 22) := orient t (r i) == decide (i ∈ D)
    36 + (if orient t (r v) then 2 else 0) = floss c := by
  intro boundary orient fbad floss frow toggle
  change 2 * G.edgeFinset.card + boundary D ≤ 143 at small
  have oz (r : Fin 5) : orient 0 r = false := orient_zero r
  classical
  let e : {i // i ∈ D} ≃ Fin 5 := Finset.equivFinOfCardEq hc
  let r (i : Fin 22) : Fin 5 := e ⟨f i, fc i⟩
  let c (t : Fin 12) (i : Fin 22) := orient t (r i) == decide (i ∈ D)
  let bad (t : Fin 12) (i j : Fin 22) : ℕ :=
    if G.Adj i j ∧ c t i = c t j then 1 else 0
  let ext (i j : Fin 22) : ℕ := if G.Adj i j ∧ f i ≠ f j then 1 else 0
  have count (i j : Fin 22) : (∑ t, bad t i j) = 6 * ext i j := by
    by_cases edge : G.Adj i j
    · by_cases same : f i = f j
      · have opp : ¬(i ∈ D ↔ j ∈ D) := by
          intro h
          by_cases hi : i ∈ D
          · exact edge.ne ((fe hi).symm.trans (same.trans (fe (h.mp hi))))
          · have hj : j ∉ D := fun hj => hi (h.mpr hj)
            have ji : G.Adj j (f i) := same ▸ fa hj
            exact tri _ (is3Clique_triple_iff.mpr ⟨edge, fa hi, ji⟩)
        have ranks : r i = r j := congrArg e (Subtype.ext same)
        have never (t : Fin 12) : c t i ≠ c t j := by
          cases ht : orient t (r j) <;> by_cases hi : i ∈ D <;>
            by_cases hj : j ∈ D <;> simp_all [c]
        simp [bad, ext, same, never]
      · have ranks : r i ≠ r j := fun eq =>
          same (congrArg Subtype.val (e.injective eq))
        simpa [bad, ext, edge, same, c, orient] using
          orient_count (r i) (r j) ranks (decide (i ∈ D)) (decide (j ∈ D))
    · simp [bad, ext, edge]
  let mark (i j : Fin 22) : ℕ := if i ∉ D ∧ j = f i then 1 else 0
  have pay (i j : Fin 22) : ext i j + mark i j + mark j i ≤
      if G.Adj i j then 1 else 0 := by
    by_cases a : i ∉ D ∧ j = f i
    · obtain ⟨hi, rfl⟩ := a
      simp [ext, mark, hi, fc, fe (fc i), fa hi]
    by_cases b : j ∉ D ∧ i = f j
    · obtain ⟨hj, rfl⟩ := b
      simp [ext, mark, hj, fc, fe (fc j), (fa hj).symm]
    by_cases edge : G.Adj i j
    · simp [ext, mark, a, b, edge]
      split <;> decide
    · simp [ext, mark, a, b, edge]
  have marks : (∑ i, ∑ j, mark i j) = Dᶜ.card := by
    have single (i : Fin 22) : (∑ j, mark i j) = if i ∈ Dᶜ then 1 else 0 := by
      by_cases h : i ∈ D <;> simp [mark, h]
    simp only [single, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have row (i : Fin 22) : (∑ j, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
    simp
  have adjSum : (∑ i, ∑ j, if G.Adj i j then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
    simpa only [row] using G.sum_degrees_eq_twice_card_edges
  have outside : Dᶜ.card = 17 := by simp [Finset.card_compl, hc]
  have cap : (∑ i, ∑ j, ext i j) + 34 ≤ 2 * G.edgeFinset.card := by
    have h := sum_le_sum (s := (univ : Finset (Fin 22))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin 22))) (fun j _ => pay i j))
    have rev : (∑ i, ∑ j, mark j i) = Dᶜ.card := Finset.sum_comm.trans marks
    simp only [sum_add_distrib, marks, rev, adjSum, outside] at h
    omega
  let loss (t : Fin 12) : ℕ := ∑ i, ∑ j, bad t i j
  have total : (∑ t, loss t) = 6 * (∑ i, ∑ j, ext i j) := by
    change (∑ t, ∑ i, ∑ j, bad t i j) = _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact sum_congr rfl (fun i _ => Finset.sum_comm.trans (sum_congr rfl (fun j _ => count i j)))
  let incident (i j : Fin 22) : ℕ := if i ∈ D ∧ j ∉ D ∧ G.Adj i j then 1 else 0
  have aligned (i j : Fin 22) :
      (if G.Adj i j then (1 : ℕ) else 0) ≤ bad 0 i j + incident i j + incident j i := by
    by_cases he : G.Adj i j
    · have hr := he.symm
      by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;>
        simp [bad, c, oz, incident, he, hr, hi, hj]
    · simp [he]
  have incidentSum : (∑ i, ∑ j, incident i j) = boundary D := by
    have h (i : Fin 22) : (∑ j, incident i j) =
        if i ∈ D then (∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) else 0 := by
      by_cases hi : i ∈ D <;> simp [incident, hi]
    simp only [boundary, h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have lower : 2 * G.edgeFinset.card ≤ loss 0 + 2 * boundary D := by
    have h := sum_le_sum (s := (univ : Finset (Fin 22))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin 22))) (fun j _ => aligned i j))
    have rev : (∑ i, ∑ j, incident j i) = boundary D :=
      Finset.sum_comm.trans incidentSum
    simp only [sum_add_distrib, adjSum, incidentSum, rev] at h
    change 2 * G.edgeFinset.card ≤ loss 0 + boundary D + boundary D at h
    omega

  have high (t : Fin 12) : 36 + (if orient t (r v) then 2 else 0) ≤ loss t := by
    by_cases hot : orient t (r v) = true
    · have hv : v ∉ D := by simp [hd]
      have hrow : frow (c t) v = 3 := by
        have CV : c t v = false := by simp [c,hot,hv]
        have ee : (∑ z : Fin 5, if orient t z = false then (1:ℕ) else 0) = 3 := by
          have aux : ∀ k : Fin 12, ∀ z : Fin 5, orient k z = true →
              (∑ i : Fin 5, if orient k i = false then (1:ℕ) else 0) = 3 := by decide
          exact aux t _ hot
        have roweq : frow (c t) v =
            ∑ j ∈ D, if c t j = false then (1:ℕ) else 0 := by
          unfold frow fbad
          rw [hd,G.neighborFinset_eq_filter,sum_filter]
          apply sum_congr rfl
          intro j _
          by_cases h : G.Adj v j <;> cases hj : c t j <;> simp [h,CV,hj]
        rw [roweq,← ee]
        apply sum_bij (fun j hj => e ⟨j,hj⟩)
        · intros; exact mem_univ _
        · intro i hi j hj he
          exact congrArg Subtype.val (e.injective he)
        · intro z _
          exact ⟨(e.symm z).val,(e.symm z).property,e.apply_symm_apply z⟩
        · intro j hj
          have hr : r j = e ⟨j,hj⟩ := congrArg e (Subtype.ext (fe hj))
          simp [c,hr,hj]
      have hdg : G.degree v = 5 := by simpa [hd] using hc
      have hx := CutImprovement.exchange G {v} (by simp) (c t)
      change floss (toggle {v} (c t)) + 4*(∑ u ∈ ({v} : Finset (Fin 22)), frow (c t) u) =
        floss (c t) + 2*(∑ u ∈ ({v} : Finset (Fin 22)), G.degree u) at hx
      simp only [sum_singleton,hrow,hdg] at hx
      let d := toggle {v} (c t)
      have hl : 34 < floss d := none d
      have ev : Even (floss d) := even_loss G d
      obtain ⟨k,hk⟩ := ev
      change floss d + _ = loss t + _ at hx
      rw [if_pos hot]
      omega
    rw [if_neg hot]
    have h := none (c t)
    have ev := even_loss G (c t)
    change 34 < loss t at h
    change Even (loss t) at ev
    obtain ⟨k, hk⟩ := ev
    omega
  have same : loss 1 = loss 0 := by
    have eq : c 1 = c 0 := by
      funext i
      have hh : orient 1 (r i) = orient 0 (r i) := by rfl
      simp only [c,hh]
    simp only [loss,bad,eq]
  let T := (univ : Finset (Fin 12)).erase 0
  have hs := sum_le_sum (s := T.erase 1) (fun i _ => high i)
  have sz : (T.erase 1).card = 10 := by decide
  have freq : ∀ z : Fin 5, (∑ i ∈ T.erase 1, if orient i z then (2:ℕ) else 0) = 8 := by
    unfold T
    decide
  rw [sum_add_distrib, freq, sum_const,sz,smul_eq_mul] at hs
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin 12))] at total
  have eq := sum_erase_add T loss (show (1 : Fin 12) ∈ T by decide)
  have eqsum : (∑ i ∈ T.erase 1, (36 + (if orient i (r v) then 2 else 0))) =
      ∑ i ∈ T.erase 1, loss i := by
    rw [sum_add_distrib, freq, sum_const,sz,smul_eq_mul]
    unfold T at *
    omega
  exact (sum_eq_sum_iff_of_le (fun i _ => high i)).mp eqsum t ht

theorem tight_pair (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (D : Finset (Fin 22)) (hc : D.card = 5)
    (v : Fin 22) (hd : D = G.neighborFinset v)
    (dom : ∀ i ∉ D, ∃ j ∈ D, G.Adj i j)
    (small : 2 * G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0) ≤ 143)
    (none : ∀ c : Fin 22 → Bool, 34 < ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0)
    (w : Fin 22) (hw : G.degree w = 5) (ne : w ≠ v) :
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  let orient (t : Fin 12) (r : Fin 5) : Bool :=
    match t with
    | 0 | 1 => false
    | 2 => decide (r = 0 ∨ r = 1)
    | 3 => decide (r = 0 ∨ r = 2)
    | 4 => decide (r = 0 ∨ r = 3)
    | 5 => decide (r = 0 ∨ r = 4)
    | 6 => decide (r = 1 ∨ r = 2)
    | 7 => decide (r = 1 ∨ r = 3)
    | 8 => decide (r = 1 ∨ r = 4)
    | 9 => decide (r = 2 ∨ r = 3)
    | 10 => decide (r = 2 ∨ r = 4)
    | 11 => decide (r = 3 ∨ r = 4)
  let fbad (c : Fin 22 → Bool) (u v : Fin 22) : ℕ := if G.Adj u v ∧ c u = c v then 1 else 0
  let floss (c : Fin 22 → Bool) := ∑ u, ∑ v, fbad c u v
  let frow (c : Fin 22 → Bool) (u : Fin 22) := ∑ v, fbad c u v
  let toggle (S : Finset (Fin 22)) (c : Fin 22 → Bool) (u : Fin 22) := if u ∈ S then !(c u) else c u
  (D ∩ G.neighborFinset w).card ≤ 1 := by
  intro boundary orient fbad floss frow toggle
  classical
  by_contra! h
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
  obtain ⟨ad,aw⟩ := mem_inter.mp ha
  obtain ⟨bd,bw⟩ := mem_inter.mp hb
  have out : w ∉ D := by
    intro h
    rw [hd,mem_neighborFinset] at h ad
    rw [mem_neighborFinset] at aw
    exact tri _ (is3Clique_triple_iff.mpr ⟨h,ad,aw⟩)
  let f (x i : Fin 22) := if hi : i ∈ D then i else if i = w then x else (dom i hi).choose
  have fc (x) (hx : x ∈ D) (i) : f x i ∈ D := by
    by_cases hi : i ∈ D
    · simp [f,hi]
    by_cases he : i = w
    · simp [f,hi,he,out,hx]
    simpa [f,hi,he] using (dom i hi).choose_spec.1
  have fe (x) {i} (hi : i ∈ D) : f x i = i := by simp [f,hi]
  have fa (x) (hx : x ∈ G.neighborFinset w) {i} (hi : i ∉ D) : G.Adj i (f x i) := by
    by_cases he : i = w
    · simpa [f,he,out] using hx
    simpa [f,hi,he] using (dom i hi).choose_spec.2
  let e := Finset.equivFinOfCardEq hc
  let r (x) (hx : x ∈ D) (i) := e ⟨f x i,fc x hx i⟩
  have diff : r a ad w ≠ r b bd w := by
    intro he
    have he' := congrArg Subtype.val (e.injective he)
    exact ab (by simpa [f,out] using he')
  have sep : ∀ i j : Fin 5, i ≠ j → ∃ t ∈ ((univ : Finset (Fin 12)).erase 0).erase 1,
      orient t i ≠ orient t j := by decide
  obtain ⟨t,ht,ho⟩ := sep _ _ diff
  have same (i) (hi : i ≠ w) : r a ad i = r b bd i := by
    apply congrArg e
    apply Subtype.ext
    simp [f,hi]
  let c (x) (hx : x ∈ D) (i) := orient t (r x hx i) == decide (i ∈ D)
  have flip : toggle {w} (c a ad) = c b bd := by
    funext i
    by_cases hi : i = w
    · subst i
      cases h1 : orient t (r a ad w) <;> cases h2 : orient t (r b bd w) <;>
        simp [toggle,c,h1,h2,out,h1,h2] at ho ⊢
    simp [toggle,c,hi,same i hi]
  have eq (x) (hx : x ∈ D) (hwx : x ∈ G.neighborFinset w) :
      36 + (if orient t (r x hx v) then 2 else 0) = floss (c x hx) :=
    tight G tri D hc v hd small none (f x) (fc x hx) (fe x) (fa x hwx) t ht
  have ea := eq a ad aw
  have eb := eq b bd bw
  rw [same v ne.symm] at ea
  have ex := CutImprovement.exchange G {w} (by simp) (c a ad)
  change floss (toggle {w} (c a ad)) + 4*(∑ u ∈ ({w} : Finset (Fin 22)), frow (c a ad) u) =
    floss (c a ad) + 2*(∑ u ∈ ({w} : Finset (Fin 22)), G.degree u) at ex
  rw [flip,sum_singleton,sum_singleton,hw] at ex
  omega

end Erdos23Five
open Finset
namespace FourRows
theorem impossible (Q : Finset (Fin 22)) (r : ℕ) (z : Fin 22 → ℕ)
    (lo : 6 ≤ Q.card) (hi : 4*Q.card ≤ 40) (count : 24 ≤ r+2*Q.card)
    (total : ∑ x, z x = 5*r)
    (cross : ∑ x ∈ Q, z x ≤ (Q.card-8)*r)
    (cut : ∀ x, 4*Q.card + 5*z x ≤ 40 + 2*(Q.card-8)*z x) : False := by
  have bound (b : ℕ) (hb : ∀ x, z x ≤ b) :
      5*r ≤ (Q.card-8)*r + (22-Q.card)*b := by
    have h := sum_le_sum (s := univ \ Q) (fun x _ => hb x)
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset (subset_univ Q),card_univ,
      Fintype.card_fin] at h
    have eq := sum_sdiff (f := z) (subset_univ Q)
    omega
  have casesQ : Q.card = 6 ∨ Q.card = 7 ∨ Q.card = 8 ∨ Q.card = 9 ∨ Q.card = 10 := by omega
  rcases casesQ with e|e|e|e|e <;> rw [e] at cut bound
  · have := bound 3 (fun x => by have := cut x; omega)
    omega
  · have := bound 2 (fun x => by have := cut x; omega)
    omega
  · have := bound 1 (fun x => by have := cut x; omega)
    omega
  · have := bound 1 (fun x => by have := cut x; omega)
    omega
  · have := bound 0 (fun x => by have := cut x; omega)
    omega
end FourRows
namespace FourRows

theorem from_edges (A : (Fin 22) → (Fin 22) → ℕ) (symm : ∀ i j, A i j = A j i)
    (Q M : Finset (Fin 22)) (dis : Disjoint Q M)
    (four : ∀ i ∈ Q, ∑ j, A i j = 4)
    (five : ∀ i ∈ M, ∑ j, A i j = 5)
    (ind : ∀ i ∈ Q, ∀ j ∈ Q, A i j = 0)
    (tri : ∀ x i j, A x i ≠ 0 → A x j ≠ 0 → A i j = 0)
    (binary : ∀ i j, A i j ≠ 0 → A i j = 1)
    (lo : 6 ≤ Q.card) (count : 24 ≤ M.card + 2*Q.card)
    (cap : ∀ i ∈ M, ∑ j ∈ Q, A i j ≤ Q.card - 8)
    (bad : ∀ S : Finset (Fin 22), (∑ i ∈ S, ∑ j, A i j) ≤
      40 + ∑ i ∈ S, ∑ j ∈ S, A i j) : False := by
  have qdeg : (∑ i ∈ Q, ∑ j, A i j) = 4*Q.card := by
    rw [sum_congr rfl four, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have qq : (∑ i ∈ Q, ∑ j ∈ Q, A i j) = 0 :=
    sum_eq_zero (fun i hi => sum_eq_zero (ind i hi))
  have flip (S T : Finset (Fin 22)) : (∑ i ∈ S, ∑ j ∈ T, A i j) =
      ∑ j ∈ T, ∑ i ∈ S, A j i := by
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => symm i j))
  have hi := bad Q
  rw [qdeg, qq, Nat.add_zero] at hi
  apply impossible Q M.card (fun x => ∑ i ∈ M, A x i) lo hi count
  · rw [flip, sum_congr rfl five, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  · rw [flip]
    simpa only [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm M.card] using sum_le_sum cap
  intro x
  let T := M.filter (fun i => A x i ≠ 0)
  have sub : T ⊆ M := filter_subset _ _
  have dt := Disjoint.mono_right sub dis
  have sz : ∑ i ∈ M, A x i = T.card := by
    calc
      _ = ∑ i ∈ T, A x i := (sum_subset sub (by
        intro i hi hn
        by_contra h
        exact hn (mem_filter.mpr ⟨hi,h⟩))).symm
      _ = _ := by
        rw [sum_congr rfl (fun i hi => binary x i (mem_filter.mp hi).2)]
        simp [T]
  have tt : (∑ i ∈ T, ∑ j ∈ T, A i j) = 0 :=
    sum_eq_zero (fun i hi => sum_eq_zero (fun j hj =>
      tri x i j (mem_filter.mp hi).2 (mem_filter.mp hj).2))
  have td : (∑ i ∈ T, ∑ j, A i j) = 5*T.card := by
    rw [sum_congr rfl (fun i hi => five i (sub hi)), sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have b := bad (Q ∪ T)
  simp only [sum_union dt, sum_add_distrib, qq, tt, qdeg, td, flip Q T] at b
  have c := sum_le_sum (s := T) (fun i hi => cap i (sub hi))
  rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] at c
  rw [sz, Nat.mul_assoc]
  omega
end FourRows
namespace FourRows
theorem local_bounds (N : (Fin 22) → Finset (Fin 22)) (Q M : Finset (Fin 22)) (e : (Fin 22) → ℕ)
    (total : ∑ i, e i = Q.card + 6)
    (four : ∀ i ∈ Q, (N i).card = 4)
    (hit : ∀ i ∈ Q, 12 ≤ ∑ j ∈ N i, e j)
    (hit5 : ∀ i ∈ M, 2 + (N i ∩ Q).card ≤ ∑ j ∈ N i, e j)
    (tri : ∀ i j, j ∈ N i → Disjoint (N i) (N j))
    (pos : ∀ i, i ∉ Q → i ∉ M → 1 ≤ e i)
    (size : Q.card ≤ 17) (hne : Q.Nonempty) :
    6 ≤ Q.card ∧ 24 ≤ M.card + 2*Q.card ∧
    (∀ i ∈ Q, ∀ j ∈ Q, j ∉ N i) ∧
    (∀ i ∈ M, (N i ∩ Q).card ≤ Q.card - 8) := by
  have pair (i j : (Fin 22)) (h : j ∈ N i) :
      (∑ k ∈ N i, e k) + (∑ k ∈ N j, e k) ≤ Q.card + 6 := by
    rw [← sum_union (tri i j h), ← total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  obtain ⟨v,hv⟩ := hne
  have h := hit v hv
  have rem := sum_sdiff (f := e) (subset_univ (N v))
  rw [total] at rem
  refine ⟨by omega, ?_, ?_, ?_⟩
  · let R := univ \ N v
    have bound (i : (Fin 22)) (hi : i ∈ R) :
        1 ≤ e i + (if i ∈ Q then 1 else 0) + (if i ∈ M then 1 else 0) := by
      by_cases hq : i ∈ Q
      · simp [hq]; omega
      by_cases hm : i ∈ M
      · simp [hm]
      simpa [hq,hm] using pos i hq hm
    have b := sum_le_sum bound
    simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_one,
      filter_mem_eq_inter] at b
    have rq := card_le_card (inter_subset_right (s₁ := R) (s₂ := Q))
    have rm := card_le_card (inter_subset_right (s₁ := R) (s₂ := M))
    have rc : R.card = 18 := by
      unfold R
      rw [card_sdiff_of_subset (subset_univ _),card_univ,four v hv]
      rfl
    change (∑ i ∈ R, e i) + _ = _ at rem
    omega
  · intro i hi j hj hij
    have := pair i j hij
    have := hit i hi
    have := hit j hj
    omega
  · intro i hi
    by_cases hn : (N i ∩ Q).Nonempty
    · obtain ⟨j,hj⟩ := hn
      have := pair i j (mem_inter.mp hj).1
      have := hit j (mem_inter.mp hj).2
      have := hit5 i hi
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      omega
end FourRows

namespace FourRows
open SimpleGraph
set_option maxHeartbeats 1200000 in
theorem four58 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (lo : ∀ v, 4 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 10)
    (dom : ∀ v, ∀ i ∉ G.neighborFinset v, ∃ j ∈ G.neighborFinset v, G.Adj i j)
    (hm : G.edgeFinset.card = 58) (ex : ∃ v, G.degree v = 4) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  by_contra fail
  let Q := univ.filter fun v => G.degree v = 4
  let M := univ.filter fun v => G.degree v = 5
  have mq (v) : v ∈ Q ↔ G.degree v = 4 := by simp [Q]
  have mm (v) : v ∈ M ↔ G.degree v = 5 := by simp [M]
  let e (u : Fin 22) := G.degree u - 5
  have ht (u : Fin 22) : G.degree u + (if u ∈ Q then 1 else 0) = 5 + e u := by
    have := lo u
    simp only [mq]; unfold e; split <;> omega
  have hs := sum_congr (s₁ := univ) rfl (fun u _ => ht u)
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,hm,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hs
  have total : ∑ i, e i = Q.card + 6 := by omega
  have size : Q.card ≤ 17 := by
    have b := sum_le_sum (s := univ) (fun i _ =>
      show G.degree i + (if i ∈ Q then 6 else 0) ≤ 10 by
        have := hi i; simp only [mq]; split <;> omega)
    simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,hm,← sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
    omega
  have eq (v : (Fin 22)) := sum_congr (s₁ := G.neighborFinset v) rfl (fun i _ => ht i)
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one] at eq
  have hit (v) (hv : v ∈ Q) : 12 ≤ ∑ i ∈ G.neighborFinset v, e i := by
    have hc : (G.neighborFinset v).card = 4 := by simpa using (mq v).mp hv
    have hb := Erdos23Four.boundary_add_internal G (G.neighborFinset v)
    dsimp only at hb
    have a := eq v
    rw [hc] at a
    by_contra! h
    exact fail (Erdos23Four.four_cut_of_boundary G tri _ hc (dom v) (by omega))
  have hit5 (v) (hv : v ∈ M) :
      2 + (G.neighborFinset v ∩ Q).card ≤ ∑ i ∈ G.neighborFinset v, e i := by
    have hc : (G.neighborFinset v).card = 5 := by simpa using (mm v).mp hv
    have hb := Erdos23Five.boundary_add_internal G (G.neighborFinset v)
    dsimp only at hb
    have a := eq v
    rw [hc] at a
    by_contra! h
    exact fail (Erdos23Five.five_cut_of_boundary G tri _ hc v rfl (dom v) (by omega))
  have dn (i j) (h : j ∈ G.neighborFinset i) :
      Disjoint (G.neighborFinset i) (G.neighborFinset j) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    simp only [mem_neighborFinset] at h hk hk'
    exact tri _ (is3Clique_triple_iff.mpr ⟨h,hk,hk'⟩)
  obtain ⟨v,hv⟩ := ex
  obtain ⟨l,cnt,ind,cap⟩ := local_bounds (fun i => G.neighborFinset i) Q M e total
    (fun i h => by simpa using (mq i).mp h) hit hit5 dn
    (fun i a b => by rw [mq] at a; rw [mm] at b; have := lo i; unfold e; omega)
    size ⟨v,(mq v).mpr hv⟩
  let A (i j : (Fin 22)) := if G.Adj i j then (1:ℕ) else 0
  have row (i : (Fin 22)) : (∑ j, A i j) = G.degree i := by
    unfold A
    rw [← sum_filter,← G.neighborFinset_eq_filter]
    simp
  apply from_edges A (fun i j => by simp [A,G.adj_comm i j]) Q M
    (disjoint_left.mpr (fun i a b => by rw [mq] at a; rw [mm] at b; omega))
    (fun i h => (row i).trans ((mq i).mp h)) (fun i h => (row i).trans ((mm i).mp h))
    _ _ _ l cnt
  · intro i h
    have b := cap i h
    rw [inter_comm, G.neighborFinset_eq_filter] at b
    simpa [A, ← sum_filter, ← filter_mem_eq_inter, filter_filter] using b
  · intro S
    have hb := Erdos23Four.boundary_add_internal G S
    dsimp only at hb
    have internal (i : (Fin 22)) : (∑ j, if j ∈ S ∧ G.Adj i j then (1:ℕ) else 0) =
        ∑ j ∈ S, A i j := by
      rw [← univ_inter S, ← filter_mem_eq_inter, sum_filter]
      simp [A,ite_and]
    simp only [internal] at hb
    simp only [row]
    by_contra! h
    let c (i : (Fin 22)) := decide (i ∈ S)
    let w (i j : (Fin 22)) := if i ∈ S then (if j ∉ S ∧ G.Adj i j then (1:ℕ) else 0) else 0
    have part (i j : (Fin 22)) :
        (if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) + w i j + w j i = A i j := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [c,w,A,hi,hj,G.adj_comm j i]
    have hh := sum_congr (s₁ := univ) rfl (fun i _ =>
      sum_congr (s₁ := univ) rfl (fun j _ => part i j))
    simp only [sum_add_distrib,row,G.sum_degrees_eq_twice_card_edges] at hh
    rw [show (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j from sum_comm] at hh
    have ww : (∑ i, ∑ j, w i j) = boundary S := by
      unfold boundary
      rw [← univ_inter S, ← filter_mem_eq_inter, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases a : i ∈ S <;> simp [w,a]
    have big : 41 ≤ boundary S := by
      have h' : 40 + (∑ i ∈ S, ∑ j ∈ S, A i j) < ∑ i ∈ S, G.degree i := h
      have arith (a b d : ℕ) (eq : a+b=d) (gt : 40+b<d) : 41 ≤ a := by omega
      exact arith _ _ _ hb h'
    have big' : 41 ≤ ∑ i, ∑ j, w i j := ww.symm ▸ big
    apply fail
    refine ⟨c, ?_⟩
    change (∑ i : (Fin 22), ∑ j : (Fin 22), if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34
    omega
  · intro i a j b
    have := ind i a j b
    simpa [A] using this
  · intro x i j a b
    simp [A] at a b ⊢
    intro h
    exact tri _ (is3Clique_triple_iff.mpr ⟨a,b,h⟩)
  · intro i j; simp [A]
end FourRows

open Finset SimpleGraph
namespace Paths58

theorem square (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (L : Finset (Fin 22)) :
  let A (i j : Fin 22) : ℕ := if G.Adj i j then 1 else 0
  let z (L : Finset (Fin 22)) (x : Fin 22) := ∑ j ∈ L, A x j
  let common (i j : Fin 22) := (G.neighborFinset i ∩ G.neighborFinset j).card
  (∑ i ∈ L, ∑ j ∈ L, common i j) = ∑ x, z L x * z L x := by
  intro A z common
  have eq (i j : (Fin 22)) : common i j = ∑ x, A x i * A x j := by
    unfold common
    rw [show G.neighborFinset i ∩ G.neighborFinset j =
        univ.filter (fun x => G.Adj x i ∧ G.Adj x j) by
          ext x; simp [G.adj_comm i x,G.adj_comm j x]]
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    by_cases a : G.Adj x i <;> by_cases b : G.Adj x j <;>
      simp [A,a,b,G.adj_comm i x,G.adj_comm j x]
  simp only [eq]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [z, sum_mul, mul_sum]
  exact sum_comm

theorem upper (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (L K : Finset (Fin 22)) (sub : K ⊆ L)
    (deg : ∀ i ∈ L, G.degree i = 5) :
  let A (i j : Fin 22) : ℕ := if G.Adj i j then 1 else 0
  let z (L : Finset (Fin 22)) (x : Fin 22) := ∑ j ∈ L, A x j
  let common (i j : Fin 22) := (G.neighborFinset i ∩ G.neighborFinset j).card
  ∀ (tri : ∀ i j, G.Adj i j → common i j = 0)
    (tight : ∀ i ∈ L, i ∉ K → ∀ j ∈ L, j ≠ i → common i j ≤ 1), 
    (∑ x, z L x * z L x) + (∑ i ∈ L, z L i) ≤
      L.card*(L.card+4) + K.card*(K.card-1)*4 := by
  intro A z common tri tight
  have pt (i) (hi : i ∈ L) (j) (hj : j ∈ L) :
      common i j + A i j ≤ 1 + (if j = i then 4 else 0) +
        (if j ∈ K.erase i ∧ i ∈ K then 4 else 0) := by
    by_cases a : G.Adj i j
    · rw [tri i j a]; simp [A,a]; omega
    have b : common i j ≤ 5 := by
      unfold common
      exact le_trans (card_le_card inter_subset_left) (by simpa using (deg i hi).le)
    simp only [A, if_neg a, add_zero]
    by_cases e : j = i
    · rw [if_pos e]; omega
    rw [if_neg e]
    by_cases ik : i ∈ K
    · by_cases jk : j ∈ K
      · rw [if_pos ⟨mem_erase.mpr ⟨e,jk⟩,ik⟩]; omega
      have h := tight j hj jk i hi (Ne.symm e)
      unfold common at h ⊢
      rw [inter_comm] at h
      omega
    have := tight i hi ik j hj e
    omega
  have row (i) (hi : i ∈ L) :
      (∑ j ∈ L, common i j) + z L i ≤ L.card+4 +
        (if i ∈ K then (K.card-1)*4 else 0) := by
    have h := sum_le_sum (pt i hi)
    have u : (∑ j ∈ L, if j ∈ K.erase i ∧ i ∈ K then (4:ℕ) else 0) =
        if i ∈ K then (K.card-1)*4 else 0 := by
      by_cases ik : i ∈ K
      · simp only [ik,and_true,if_true,← sum_filter,filter_mem_eq_inter,
          inter_eq_right.mpr (Subset.trans (erase_subset i K) sub),
          sum_const,smul_eq_mul,card_erase_of_mem ik]
      simp [ik]
    simp only [sum_add_distrib,u,sum_const,smul_eq_mul,mul_one,sum_ite_eq',hi,if_true] at h
    exact h
  have h := sum_le_sum row
  rw [← square]
  simpa only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,smul_eq_mul,mul_assoc,mul_add] using h

theorem contradiction (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (L K : Finset (Fin 22)) (sub : K ⊆ L)
    (deg : ∀ i ∈ L, G.degree i = 5) :
  let A (i j : Fin 22) : ℕ := if G.Adj i j then 1 else 0
  let z (L : Finset (Fin 22)) (x : Fin 22) := ∑ j ∈ L, A x j
  let common (i j : Fin 22) := (G.neighborFinset i ∩ G.neighborFinset j).card
  ∀ (tri : ∀ i j, G.Adj i j → common i j = 0)
    (tight : ∀ i ∈ L, i ∉ K → ∀ j ∈ L, j ≠ i → common i j ≤ 1)
    (sz : L.card = 16 ∨ L.card = 17)
    (k : K.card ≤ 4)
    (cross : 5*Lᶜ.card + 6 + K.card ≤ (∑ x ∈ Lᶜ, z L x) + 4),  False := by
  intro A z common tri tight sz k cross
  have ub : (∑ x, z L x * z L x) + (∑ i ∈ L, z L i) ≤
      L.card*(L.card+4) + K.card*(K.card-1)*4 := upper G L K sub deg tri tight
  have tot : (∑ x, z L x) = L.card*5 := by
    unfold z
    rw [sum_comm]
    have row (i) (hi : i ∈ L) : (∑ x, A x i) = 5 := by
      simp only [A,G.adj_comm _ i,← sum_filter,← G.neighborFinset_eq_filter]
      simpa using deg i hi
    rw [sum_congr rfl row,sum_const,smul_eq_mul]
  have m (x) : z L x ≤ 22 := by
    simp only [z,A,← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact le_trans (card_le_univ _) (by rfl)
  have a := sum_le_sum (s := L) (fun x _ => show 7*z L x ≤ z L x*z L x + 12 by
    have := m x; generalize z L x = n at *; interval_cases n <;> decide)
  have b := sum_le_sum (s := Lᶜ) (fun x _ => show 11*z L x ≤ z L x*z L x + 30 by
    have := m x; generalize z L x = n at *; interval_cases n <;> decide)
  simp only [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at a b
  have s := sum_add_sum_compl L (z L)
  have t := sum_add_sum_compl L (fun x => z L x * z L x)
  have kk : K.card*(K.card-1)*4 ≤ 12*K.card := by
    generalize K.card = n at *; interval_cases n <;> decide
  have hc : Lᶜ.card = 22-L.card := by rw [card_compl]; rfl
  rcases sz with h|h <;> rw [h] at ub <;> omega
end Paths58

namespace Paths58
open Finset SimpleGraph
set_option maxHeartbeats 1200000 in
theorem five58 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (lo : ∀ i, 5 ≤ G.degree i)
    (dom : ∀ v, ∀ i ∉ G.neighborFinset v, ∃ j ∈ G.neighborFinset v, G.Adj i j)
    (hm : G.edgeFinset.card = 58) :
    ∃ c : (Fin 22) → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  let A (i j : Fin 22) : ℕ := if G.Adj i j then 1 else 0
  let z (L : Finset (Fin 22)) (x : Fin 22) := ∑ j ∈ L, A x j
  let common (i j : Fin 22) := (G.neighborFinset i ∩ G.neighborFinset j).card
  by_contra! none
  let L := univ.filter (fun i => G.degree i = 5)
  let e (i : (Fin 22)) := G.degree i - 5
  let p (i : (Fin 22)) := ∑ j ∈ G.neighborFinset i, e j
  let K := L.filter (fun i => 2 < p i)
  have deg (i) (hi : i ∈ L) : G.degree i = 5 := (mem_filter.mp hi).2
  have d (i) : G.degree i = 5 + e i := by have := lo i; unfold e; omega
  have pos (i) (hi : i ∈ Lᶜ) : 1 ≤ e i := by
    simp [L] at hi
    have := d i; omega
  have zero (i) (hi : i ∈ L) : e i = 0 := by simp [e,deg i hi]
  have tot : ∑ i, e i = 6 := by
    have h := sum_congr (s₁ := univ) rfl (fun i _ => d i)
    rw [G.sum_degrees_eq_twice_card_edges,hm,sum_add_distrib,sum_const,smul_eq_mul] at h
    have : (univ : Finset (Fin 22)).card = 22 := rfl
    omega
  have totH : ∑ i ∈ Lᶜ, e i = 6 := by
    have h := sum_add_sum_compl L e
    rw [sum_eq_zero zero,tot] at h
    omega
  have bound (i) : boundary (G.neighborFinset i) ≤
      (G.neighborFinset i).card * 5 + p i := by
    have b := Erdos23Five.boundary_add_internal G (G.neighborFinset i)
    dsimp only at b
    rw [sum_congr rfl (fun j _ => d j),sum_add_distrib,sum_const,smul_eq_mul] at b
    unfold p boundary; omega
  have hit (i) (hi : i ∈ L) : 2 ≤ p i := by
    have hc : (G.neighborFinset i).card = 5 := by simpa using deg i hi
    have b := bound i
    unfold boundary at b
    rw [hc] at b
    by_contra! h
    obtain ⟨c,hc⟩ := Erdos23Five.five_cut_of_boundary G tri _ hc i rfl (dom i) (by omega)
    exact (none c).not_ge hc
  have hmin : 5 ≤ Lᶜ.card := by
    by_contra! h
    obtain ⟨D,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ Lᶜ)
      (show Lᶜ.card ≤ 4 by omega) (show 4 ≤ (univ : Finset (Fin 22)).card by decide)
    have domD (i) (hi : i ∉ D) : ∃ j ∈ D, G.Adj i j := by
      have il : i ∈ L := by by_contra hn; exact hi (sub (mem_compl.mpr hn))
      by_contra! hn
      have z0 : p i = 0 := by
        apply sum_eq_zero
        intro j hj
        apply zero
        by_contra h
        exact hn j (sub (mem_compl.mpr h)) ((G.mem_neighborFinset _ _).mp hj)
      have := hit i il; omega
    have b := Erdos23Four.boundary_add_internal G D
    dsimp only at b
    rw [sum_congr rfl (fun j _ => d j),sum_add_distrib,sum_const,smul_eq_mul,sz] at b
    have et := sum_le_sum_of_subset (f := e) (subset_univ D)
    obtain ⟨c,hc⟩ := Erdos23Four.four_cut_of_boundary G tri D sz domD (by omega)
    exact (none c).not_ge hc
  have hmax := sum_le_sum pos
  rw [sum_const,smul_eq_mul,mul_one,totH] at hmax
  have lc : Lᶜ.card = 22-L.card := by rw [card_compl]; rfl
  have small (i) (hi : i ∈ Lᶜ) : e i ≤ 2 := by
    have a := sum_le_sum (s := Lᶜ.erase i) (fun j hj => pos j (mem_erase.mp hj).2)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hi] at a
    have b := sum_erase_add Lᶜ e hi
    omega
  have reach (i) : z L i ≤ G.degree i := by
    unfold z A
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have top := sum_le_sum (s := Lᶜ) (fun i _ => reach i)
  rw [sum_congr rfl (fun i _ => d i),sum_add_distrib,sum_const,smul_eq_mul,totH] at top
  have cross : 5*Lᶜ.card + 6 + K.card ≤ (∑ i ∈ Lᶜ, z L i) + 4 := by
    have lower := sum_le_sum (s := L) (fun i hi =>
      show 2 + (if i ∈ K then 1 else 0) ≤ p i by
        have := hit i hi; simp only [K,mem_filter,hi,true_and]; split <;> omega)
    have sub : K ⊆ L := filter_subset _ _
    simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
      sum_const,smul_eq_mul,mul_one] at lower
    have eq : (∑ i ∈ L, p i) = ∑ j ∈ Lᶜ, z L j * e j := by
      have row (i) : p i = ∑ j, A j i * e j := by
        unfold p
        rw [G.neighborFinset_eq_filter,sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases h : G.Adj i j <;> simp [A,G.adj_comm j i,h]
      simp only [row]
      rw [sum_comm,← sum_add_sum_compl L]
      rw [sum_eq_zero (s := L) (fun i hi => by simp [zero i hi]),zero_add]
      simp only [z,sum_mul]
    have up := sum_le_sum (s := Lᶜ) (fun i hi =>
      show z L i * e i + 7 ≤ z L i + 7 * e i by
        have := small i hi; have := pos i hi
        have := reach i; have := d i
        rcases (show e i = 1 ∨ e i = 2 by omega) with h|h <;> rw [h] <;> omega)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,totH,sum_const,smul_eq_mul] at up
    omega
  apply contradiction G L K (filter_subset _ _) deg _ _ (by omega) (by omega) cross
  · intro i j h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    simp only [mem_inter,mem_neighborFinset] at hx
    exact tri _ (is3Clique_triple_iff.mpr ⟨h,hx.1,hx.2⟩)
  · intro i hi hk j hj ne
    have hc : (G.neighborFinset i).card = 5 := by simpa using deg i hi
    have b := bound i
    unfold boundary at b
    rw [hc] at b
    simp [K,hi] at hk
    exact Erdos23Five.tight_pair G tri _ hc i rfl (dom i) (by omega) none j (deg j hj) ne
end Paths58
open SimpleGraph Finset
theorem all58 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (lo : ∀ i, 4 ≤ G.degree i) (hi : ∀ i, G.degree i ≤ 10)
    (dom : ∀ v, ∀ i ∉ G.neighborFinset v, ∃ j ∈ G.neighborFinset v, G.Adj i j)
    (hm : G.edgeFinset.card = 58) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  by_cases ex : ∃ v, G.degree v = 4
  · exact FourRows.four58 G tri lo hi dom hm ex
  push Not at ex
  exact Paths58.five58 G tri (fun i => by have := lo i; have := ex i; omega) dom hm

namespace SmallCut
open Finset SimpleGraph
open scoped Classical
theorem gain_double_count (K : SimpleGraph (Fin 22)) [DecidableRel K.Adj]
    (p : Fin 22 → ℕ) :
    (∑ v, ∑ u ∈ K.neighborFinset v, p u) = ∑ u, K.degree u * p u := by
  have eq (v : Fin 22) : (∑ u ∈ K.neighborFinset v, p u) =
      ∑ u, if K.Adj u v then p u else 0 := by
    rw [← sum_filter]
    congr 1
    ext u
    simp [K.adj_comm v u]
  simp only [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← sum_filter, ← K.neighborFinset_eq_filter]
  simp

theorem independent_cut (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (S : Finset (Fin 22)) (ind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j)
    (h : G.edgeFinset.card ≤ 17 + ∑ i ∈ S, G.degree i) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  let c (i : Fin 22) := decide (i ∈ S)
  let w (i j : Fin 22) := if i ∈ S ∧ G.Adj i j then (1:ℕ) else 0
  have eq (i j : Fin 22) :
      (if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) + w i j + w j i =
        if G.Adj i j then 1 else 0 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [c,w,hi,hj,ind i hi j hj,ind j hj i hi]
    all_goals simp [c,w,hi,hj,G.adj_comm j i]
  have row (i : Fin 22) : (∑ j, if G.Adj i j then (1:ℕ) else 0) = G.degree i := by
    rw [← sum_filter,← G.neighborFinset_eq_filter]
    simp
  have hw (i : Fin 22) : (∑ j,w i j) = if i ∈ S then G.degree i else 0 := by
    by_cases hi : i ∈ S <;> simp [w,hi,row]
  have hh := sum_congr (s₁ := univ) rfl (fun i _ =>
    sum_congr (s₁ := univ) rfl (fun j _ => eq i j))
  simp only [sum_add_distrib,row,G.sum_degrees_eq_twice_card_edges] at hh
  rw [show (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j from sum_comm] at hh
  simp only [hw,← sum_filter,filter_mem_eq_inter,univ_inter] at hh
  exact ⟨c,by simp only [← sum_filter]; omega⟩

set_option maxHeartbeats 800000 in
theorem small_cut (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (lo : ∀ v, 4 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 10)
    (dom : ∀ v, ∀ i ∉ G.neighborFinset v, ∃ j ∈ G.neighborFinset v, G.Adj i j)
    (hm : G.edgeFinset.card ≤ 57) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  let boundary (D : Finset (Fin 22)) : ℕ :=
    ∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then 1 else 0
  by_contra fail
  let e (u : Fin 22) := G.degree u - 5
  let q (u : Fin 22) := if G.degree u = 4 then (1:ℕ) else 0
  have ht (u : Fin 22) : G.degree u + q u = 5 + e u := by
    have := lo u
    unfold q e
    split <;> omega
  have hs := sum_congr (s₁ := univ) rfl (fun u _ => ht u)
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at hs
  have lb (v : Fin 22) : 13 * q v ≤ ∑ u ∈ G.neighborFinset v, e u := by
    by_cases h : G.degree v = 4
    · have hc : (G.neighborFinset v).card = 4 := by simpa using h
      have hb := Erdos23Four.boundary_add_internal G (G.neighborFinset v)
      dsimp only at hb
      have hu := sum_le_sum (s := G.neighborFinset v)
        (fun u _ => show G.degree u ≤ 5 + e u by have := ht u; omega)
      rw [sum_add_distrib,sum_const,hc,smul_eq_mul] at hu
      have hh : 90 ≤ G.edgeFinset.card + (∑ i ∈ G.neighborFinset v, ∑ j, if j ∉ G.neighborFinset v ∧ G.Adj i j then 1 else 0) := by
        by_contra! he
        exact fail (Erdos23Four.four_cut_of_boundary G tri _ hc (dom v) (by omega))
      simp only [q,h,if_true]
      omega
    · simp [q,h]
  have l := sum_le_sum (s := univ) (fun v _ => lb v)
  rw [← mul_sum,gain_double_count G e] at l
  have u := sum_le_sum (s := univ) (fun v _ => Nat.mul_le_mul_right (e v) (hi v))
  rw [← mul_sum] at u
  have ge (i : Fin 22) : 5 ≤ G.degree i := by
    have qi := lb i
    have le := sum_le_sum_of_subset (f := e) (subset_univ (G.neighborFinset i))
    have := lo i
    by_contra! h
    have eq : G.degree i = 4 := by omega
    simp only [q,eq,if_true] at qi
    let Q := univ.filter fun v => G.degree v = 4
    have mem (v) : v ∈ Q ↔ G.degree v = 4 := by simp [Q]
    have card : Q.card = ∑ v, q v := by simp only [Q,q,card_filter]
    have hlow (v) (hv : v ∈ Q) : 13 ≤ ∑ w ∈ G.neighborFinset v, e w := by
      simpa [q,(mem v).mp hv] using lb v
    have ind : ∀ v ∈ Q, ∀ w ∈ Q, ¬G.Adj v w := by
      intro v hv w hw edge
      have dis : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        exact tri _ (is3Clique_triple_iff.mpr
          ⟨edge,(G.mem_neighborFinset _ _).mp hz,(G.mem_neighborFinset _ _).mp hz'⟩)
      have he := sum_le_sum_of_subset (f := e)
        (subset_univ (G.neighborFinset v ∪ G.neighborFinset w))
      rw [sum_union dis] at he
      have := hlow v hv
      have := hlow w hw
      omega
    have sumQ : (∑ v ∈ Q, G.degree v) = Q.card * 4 := by
      calc
        _ = ∑ _v ∈ Q, (4:ℕ) := sum_congr rfl (fun v hv => (mem v).mp hv)
        _ = _ := by simp
    have h9 : Q.card = 9 := by
      by_contra hn
      exact fail (independent_cut G Q ind (by omega))
    have sees (v) (hv : v ∈ Q) (w) (hw : 0 < e w) : G.Adj w v := by
      by_contra hn
      have hn' : w ∉ G.neighborFinset v := fun hh => hn ((G.mem_neighborFinset _ _).mp hh).symm
      have hsum := sum_le_sum_of_subset (f := e) (subset_univ (insert w (G.neighborFinset v)))
      rw [sum_insert hn'] at hsum
      have := hlow v hv
      omega
    let big (w : Fin 22) := if 0 < e w then (1:ℕ) else 0
    have count (w : Fin 22) : 1 + 8*big w ≤ q w + ∑ v ∈ G.neighborFinset w, q v := by
      by_cases hw : 0 < e w
      · have sub : Q ⊆ G.neighborFinset w := fun v hv =>
          (G.mem_neighborFinset _ _).mpr (sees v hv w hw)
        have hh := sum_le_sum_of_subset (f := q) sub
        have hq' : (∑ v ∈ Q, q v) = Q.card := by
          calc
            _ = ∑ _v ∈ Q, (1:ℕ) := sum_congr rfl (fun v hv => by simp [q,(mem v).mp hv])
            _ = _ := by simp
        simp only [big,hw,if_true]
        omega
      simp only [big,hw,if_false]
      by_cases h4 : G.degree w = 4
      · rw [show q w = 1 by simp [q,h4]]
        omega
      have hn : w ∉ Q := fun h => h4 ((mem w).mp h)
      by_cases hne : ∃ v ∈ Q, G.Adj w v
      · obtain ⟨v,hv,ha⟩ := hne
        have hh : q v ≤ ∑ z ∈ G.neighborFinset w, q z :=
          single_le_sum (fun _ _ => Nat.zero_le _) ((G.mem_neighborFinset _ _).mpr ha)
        rw [show q v = 1 by simp [q,(mem v).mp hv]] at hh
        omega
      push Not at hne
      have hind : ∀ v ∈ insert w Q, ∀ z ∈ insert w Q, ¬G.Adj v z := by
        intro v hv z hz
        rcases mem_insert.mp hv with ev | hvq <;> rcases mem_insert.mp hz with ez | hzq
        · rw [ev,ez]; exact G.irrefl
        · rw [ev]; exact hne _ hzq
        · rw [ez]; exact fun ha => hne _ hvq ha.symm
        · exact ind _ hvq _ hzq
      exact (fail (independent_cut G _ hind (by rw [sum_insert hn,sumQ]; have := lo w; omega))).elim
    have ct := sum_le_sum (s := univ) (fun w _ => count w)
    simp only [sum_add_distrib,← mul_sum, gain_double_count G q, sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul] at ct
    have prod (v) : G.degree v * q v = 4 * q v := by unfold q; split <;> simp [*]
    simp only [prod,← mul_sum] at ct
    have hp (v : Fin 22) : e v ≤ 5 * big v := by
      have h : e v ≤ 5 := by unfold e; have := hi v; omega
      unfold big
      split <;> omega
    have hc := sum_le_sum (s := univ) (fun v _ => hp v)
    rw [← mul_sum] at hc
    omega
  have hq : (∑ i, q i) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [q,show G.degree i ≠ 4 by have := ge i; omega]
  have cap (i : Fin 22) : G.degree i ≤ 9 := by
    have he : e i ≤ ∑ v, e v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := ht i
    omega
  have lb5 (v : Fin 22) : 2 ≤ (if G.degree v = 5 then 0 else 2) + ∑ i ∈ G.neighborFinset v, e i := by
    by_cases hv : G.degree v = 5
    · have hn : (G.neighborFinset v).card = 5 := by simpa using hv
      have hb := Erdos23Five.boundary_add_internal G (G.neighborFinset v)
      dsimp only at hb
      have hu := sum_le_sum (s := G.neighborFinset v)
        (fun i _ => show G.degree i ≤ 5 + e i by have := ht i; omega)
      rw [sum_add_distrib,sum_const,hn,smul_eq_mul] at hu
      by_contra! he
      exact fail (Erdos23Five.five_cut_of_boundary G tri _ hn v rfl (dom v) (by omega))
    · simp [hv]
  have ls := sum_le_sum (s := univ) (fun v _ => lb5 v)
  rw [sum_add_distrib,gain_double_count G e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ls
  have pt (v) : (if G.degree v = 5 then 0 else 2) + G.degree v * e v ≤ 10 * e v := by
    have h1 := ge v
    have h2 := cap v
    unfold e
    interval_cases G.degree v <;> decide
  have us := sum_le_sum (s := univ) (fun v _ => pt v)
  rw [sum_add_distrib,← mul_sum] at us
  omega

theorem common_neighbor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (maximal : Maximal (fun G : SimpleGraph V => G.CliqueFree 3) G)
    {u v : V} (ne : u ≠ v) (nonedge : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  classical
  obtain ⟨S, uNotS, vNotS, hu, hv⟩ :=
    SimpleGraph.exists_of_maximal_cliqueFree_not_adj (n := 2) maximal ne nonedge
  have rest : S.Nonempty := by
    by_contra h
    have empty : S = ∅ := not_nonempty_iff_eq_empty.mp h
    have card := hu.card_eq
    simp [empty] at card
  obtain ⟨w, hw⟩ := rest
  have uw : u ≠ w := fun eq => uNotS (eq ▸ hw)
  have vw : v ≠ w := fun eq => vNotS (eq ▸ hw)
  exact ⟨w, hu.isClique (by simp) (by simp [hw]) uw,
    hv.isClique (by simp) (by simp [hw]) vw⟩

lemma nb_dom (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (maxi : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G)
    (neigh : ∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card)
    (v : Fin 22) : ∀ i ∉ G.neighborFinset v, ∃ j ∈ G.neighborFinset v, G.Adj i j := by
  intro i hi
  by_cases h : i = v
  · subst i
    have hp := (neigh v).trans Finset.card_image_le
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by omega)
    exact ⟨j,hj,(G.mem_neighborFinset v j).mp hj⟩
  · have hn : ¬G.Adj v i := fun e => hi ((G.mem_neighborFinset v i).mpr e)
    obtain ⟨j,hj,he⟩ := common_neighbor maxi (Ne.symm h) hn
    exact ⟨j,(G.mem_neighborFinset v j).mpr hj,he⟩

theorem no_triple_57 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (maxi : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G)
    (neigh : ∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card)
    (hi : ∀ v, G.degree v ≤ 10)
    (no : ¬ ∃ D : Finset (Fin 22), D.card ≤ 3 ∧ ∀ i ∉ D, ∃ v ∈ D, G.Adj i v)
    (hm : G.edgeFinset.card ≤ 57) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  have dom := nb_dom G maxi neigh
  apply small_cut G maxi.1 _ hi dom hm
  intro v
  by_contra! h
  exact no ⟨G.neighborFinset v, by rw [G.card_neighborFinset_eq_degree]; omega, dom v⟩

end SmallCut

open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  11 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card) →
  59 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
  (∀ v, G.degree v ≤ 10) →
  (¬ ∃ u v : Fin 22, ∀ x, x=u ∨ x=v ∨ G.Adj u x ∨ G.Adj v x) →
  (∀ D : Finset (Fin 22), (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
    58 ≤ G.edgeFinset.card + D.card) →
  (¬ ∃ D : Finset (Fin 22), D.card ≤ 3 ∧ ∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
  (∀ i, G.degree i = 4 → 90 ≤ G.edgeFinset.card + ∑ j ∈ G.neighborFinset i, G.degree j) →
  (∀ i, G.degree i = 5 → 143 ≤ 2 * G.edgeFinset.card + ∑ j ∈ G.neighborFinset i, G.degree j) →
  (∃ i, G.degree i = 4) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

def H2 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  11 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card) →
  59 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
  (∀ v, G.degree v ≤ 10) →
  (¬ ∃ u v : Fin 22, ∀ x, x=u ∨ x=v ∨ G.Adj u x ∨ G.Adj v x) →
  (∀ D : Finset (Fin 22), (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
    58 ≤ G.edgeFinset.card + D.card) →
  (¬ ∃ D : Finset (Fin 22), D.card ≤ 3 ∧ ∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
  (∀ i, G.degree i = 4 → 90 ≤ G.edgeFinset.card + ∑ j ∈ G.neighborFinset i, G.degree j) →
  (∀ i, G.degree i = 5 → 143 ≤ 2 * G.edgeFinset.card + ∑ j ∈ G.neighborFinset i, G.degree j) →
  (∀ i, 5 ≤ G.degree i) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1.H2 := by
  intro h₁ h₂ G hm
  dsimp only
  intro extreme classes diversity _ upper degree pair bounds no
  have dom := SmallCut.nb_dom G hm diversity
  have lo (i) : 4 ≤ G.degree i := by
    by_contra! h
    exact no ⟨G.neighborFinset i, by rw [G.card_neighborFinset_eq_degree]; omega, dom i⟩
  by_contra bad
  have low : 59 ≤ G.edgeFinset.card := by
    by_contra! h
    by_cases he : G.edgeFinset.card = 58
    · exact bad (all58 G hm.1 lo degree dom he)
    exact bad (SmallCut.no_triple_57 G hm diversity degree no (by omega))
  have four (i) (hi : G.degree i = 4) :
      90 ≤ G.edgeFinset.card + ∑ j ∈ G.neighborFinset i, G.degree j := by
    by_contra! h
    have b := Erdos23Four.boundary_add_internal G (G.neighborFinset i)
    dsimp only at b
    exact bad (Erdos23Four.four_cut_of_boundary G hm.1 _ (by simpa using hi) (dom i) (by omega))
  have five (i) (hi : G.degree i = 5) :
      143 ≤ 2 * G.edgeFinset.card + ∑ j ∈ G.neighborFinset i, G.degree j := by
    by_contra! h
    have b := Erdos23Five.boundary_add_internal G (G.neighborFinset i)
    dsimp only at b
    exact bad (Erdos23Five.five_cut_of_boundary G hm.1 _ (by simpa using hi) i rfl (dom i) (by omega))
  by_cases ex : ∃ i, G.degree i = 4
  · exact bad (h₁ G hm extreme classes diversity low upper degree pair bounds no four five ex)
  push Not at ex
  exact bad (h₂ G hm extreme classes diversity low upper degree pair bounds no four five
    (fun i => by have := lo i; have := ex i; omega))

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1_H2_R1
