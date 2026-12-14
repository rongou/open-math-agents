import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! Four star orientations and two neighborhood cuts restrict dominating triples. -/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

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
    (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) + (∑ i ∈ D, ∑ j, if j ∈ D ∧ G.Adj i j then 1 else 0) =
      ∑ i ∈ D, G.degree i := by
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

theorem triple_cut_of_boundary (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (D : Finset (Fin 22)) (hc : D.card = 3)
    (dom : ∀ i ∉ D, ∃ v ∈ D, G.Adj i v)
    (small : G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) ≤ 91) :
    ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 := by
  classical
  let f (i : Fin 22) : Fin 22 := if h : i ∈ D then i else (dom i h).choose
  have fc (i : Fin 22) : f i ∈ D := by
    by_cases h : i ∈ D
    · simp [f, h]
    · simpa [f, h] using (dom i h).choose_spec.1
  have fe {i : Fin 22} (h : i ∈ D) : f i = i := by simp [f, h]
  have fa {i : Fin 22} (h : i ∉ D) : G.Adj i (f i) := by
    simpa [f, h] using (dom i h).choose_spec.2
  let e : {i // i ∈ D} ≃ Fin 3 := Finset.equivFinOfCardEq hc
  let r (i : Fin 22) : Fin 3 := e ⟨f i, fc i⟩
  let orient (t : Fin 4) (r : Fin 3) : Bool :=
    if r = 0 then false else if r = 1 then decide (2 ≤ t.val) else decide (t.val % 2 = 1)

  have orient_zero (r : Fin 3) : orient 0 r = false := by
    fin_cases r <;> decide

  have orient_count :
      ∀ r s : Fin 3, r ≠ s → ∀ a b : Bool,
        (∑ t : Fin 4,
          if (orient t r == a) = (orient t s == b) then (1 : ℕ) else 0) = 2 := by
    decide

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
        simpa [bad, ext, edge, same, c] using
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
  have outside : Dᶜ.card = 19 := by simp [Finset.card_compl, hc]
  have cap : (∑ i, ∑ j, ext i j) + 38 ≤ 2 * G.edgeFinset.card := by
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
        simp [bad, c, orient_zero, incident, he, hr, hi, hj]
    · simp [he]
  have incidentSum : (∑ i, ∑ j, incident i j) = (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) := by
    have h (i : Fin 22) : (∑ j, incident i j) =
        if i ∈ D then (∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) else 0 := by
      by_cases hi : i ∈ D <;> simp [incident, hi]
    simp only [h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have lower : 2 * G.edgeFinset.card ≤ loss 0 + 2 * (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) := by
    have h := sum_le_sum (s := (univ : Finset (Fin 22))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin 22))) (fun j _ => aligned i j))
    have rev : (∑ i, ∑ j, incident j i) = (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) :=
      Finset.sum_comm.trans incidentSum
    simp only [sum_add_distrib, adjSum, incidentSum, rev] at h
    change 2 * G.edgeFinset.card ≤ loss 0 + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) at h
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

theorem counterexample_thresholds (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (D : Finset (Fin 22)) (hc : D.card = 3)
    (dom : ∀ i ∉ D, ∃ v ∈ D, G.Adj i v) (deg : ∀ i ∈ D, G.degree i ≤ 10)
    (bad : ¬ ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34) :
    92 ≤ G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) ∧
      62 + (∑ i ∈ D, ∑ j, if j ∈ D ∧ G.Adj i j then 1 else 0) ≤ G.edgeFinset.card := by
  have lower : 92 ≤ G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) := by
    by_contra! h
    exact bad (triple_cut_of_boundary G tri D hc dom (by omega))
  have h := boundary_add_internal G D
  have d : (∑ i ∈ D, G.degree i) ≤ 30 := by
    calc
      _ ≤ ∑ _ ∈ D, (10 : ℕ) := sum_le_sum deg
      _ = _ := by simp [hc]
  exact ⟨lower, by omega⟩

private theorem card_of_no_dominating_pair (G : SimpleGraph (Fin 22))
    (pair : ¬ ∃ u v : Fin 22, ∀ x, x = u ∨ x = v ∨ G.Adj u x ∨ G.Adj v x)
    (D : Finset (Fin 22)) (small : D.card ≤ 3)
    (dom : ∀ i ∉ D, ∃ v ∈ D, G.Adj i v) : D.card = 3 := by
  classical
  have covers (u v : Fin 22) (bound : D ⊆ {u, v}) :
      ∀ x, x = u ∨ x = v ∨ G.Adj u x ∨ G.Adj v x := by
    intro x
    by_cases hx : x ∈ D
    · have hx' : x = u ∨ x = v := by simpa using bound hx
      exact hx'.elim Or.inl (Or.inr ∘ Or.inl)
    · obtain ⟨z, hz, edge⟩ := dom x hx
      have hz' : z = u ∨ z = v := by simpa using bound hz
      rcases hz' with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl edge.symm))
      · exact Or.inr (Or.inr (Or.inr edge.symm))
  by_contra h
  have size : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  rcases size with empty | single | double
  · have hD : D = ∅ := Finset.card_eq_zero.mp empty
    exact pair ⟨0, 0, covers 0 0 (by simp [hD])⟩
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp single
    exact pair ⟨u, u, covers u u (by simp)⟩
  · obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp double
    exact pair ⟨u, v, covers u v Subset.rfl⟩

theorem remainder_cut (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) {a b : Fin 22}
    (M : ℕ) (budget : (∑ i ∈ (G.neighborFinset a ∪ G.neighborFinset b)ᶜ, G.degree i) ≤ M) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ M := by
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let R := (A ∪ B)ᶜ
  let c (t : Bool) (i : Fin 22) := if i ∈ R then t else decide (i ∈ A)
  let bad (t : Bool) (i j : Fin 22) := if G.Adj i j ∧ c t i = c t j then (1:ℕ) else 0
  let inc (i j : Fin 22) := if i ∈ R ∧ G.Adj i j then (1:ℕ) else 0
  have point (i j : Fin 22) : bad true i j + bad false i j ≤ inc i j + inc j i := by
    by_cases he : G.Adj i j
    · have na : i ∈ A → j ∈ A → False := fun hi hj =>
        tri _ (is3Clique_triple_iff.mpr
          ⟨(G.mem_neighborFinset _ _).mp hi,(G.mem_neighborFinset _ _).mp hj,he⟩)
      have nb : i ∈ B → j ∈ B → False := fun hi hj =>
        tri _ (is3Clique_triple_iff.mpr
          ⟨(G.mem_neighborFinset _ _).mp hi,(G.mem_neighborFinset _ _).mp hj,he⟩)
      have ri : i ∈ R ↔ ¬(i ∈ A ∨ i ∈ B) := by simp [R]
      have rj : j ∈ R ↔ ¬(j ∈ A ∨ j ∈ B) := by simp [R]
      simp only [bad,inc,c,he,he.symm,true_and,and_true]
      grind
    · simp [bad,inc,he,show ¬G.Adj j i from fun h => he h.symm]
  have row (i : Fin 22) : (∑ j, inc i j) = if i ∈ R then G.degree i else 0 := by
    by_cases hi : i ∈ R
    · simp only [inc,hi,true_and,if_true,← sum_filter,← G.neighborFinset_eq_filter]
      simp
    · simp [inc,hi]
  have cap : (∑ i,∑ j,inc i j) ≤ M := by
    simp only [row]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter]
    exact budget
  have h := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => point i j))
  simp only [sum_add_distrib] at h
  rw [show (∑ i,∑ j,inc j i) = ∑ i,∑ j,inc i j from sum_comm] at h
  by_cases ht : (∑ i,∑ j,bad true i j) ≤ M
  · exact ⟨c true,ht⟩
  · refine ⟨c false,?_⟩
    change (∑ i,∑ j,bad false i j) ≤ M
    omega


-- Independent dominating triple.
def H1 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  11 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card) →
  62 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
  (∀ v, G.degree v ≤ 10) →
  (¬ ∃ u v : Fin 22, ∀ x, x=u ∨ x=v ∨ G.Adj u x ∨ G.Adj v x) →
  (∀ D : Finset (Fin 22), (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
    58 ≤ G.edgeFinset.card + D.card) →
  (∀ a b : Fin 22, 36 ≤ ∑ i ∈ (G.neighborFinset a ∪ G.neighborFinset b)ᶜ, G.degree i) →
  (∀ D : Finset (Fin 22), D.card = 3 → (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
    92 ≤ G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) ∧
    62 + (∑ i ∈ D, ∑ j, if j ∈ D ∧ G.Adj i j then 1 else 0) ≤ G.edgeFinset.card) →
  ∀ D : Finset (Fin 22), D.card = 3 → (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
  (∀ u ∈ D, ∀ v ∈ D, ¬G.Adj u v) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

-- A dominating triple with an internal edge.
def H2 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  11 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card) →
  62 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
  (∀ v, G.degree v ≤ 10) →
  (¬ ∃ u v : Fin 22, ∀ x, x=u ∨ x=v ∨ G.Adj u x ∨ G.Adj v x) →
  (∀ D : Finset (Fin 22), (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
    58 ≤ G.edgeFinset.card + D.card) →
  (∀ a b : Fin 22, 36 ≤ ∑ i ∈ (G.neighborFinset a ∪ G.neighborFinset b)ᶜ, G.degree i) →
  (∀ D : Finset (Fin 22), D.card = 3 → (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
    92 ≤ G.edgeFinset.card + (∑ i ∈ D, ∑ j, if j ∉ D ∧ G.Adj i j then (1 : ℕ) else 0) ∧
    62 + (∑ i ∈ D, ∑ j, if j ∈ D ∧ G.Adj i j then 1 else 0) ≤ G.edgeFinset.card) →
  ∀ D : Finset (Fin 22), D.card = 3 → (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
  (∃ u ∈ D, ∃ v ∈ D, G.Adj u v) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1.H1 := by
  intro h₁ h₂ G hm
  dsimp only
  intro extreme classes diversity _ upper degree pair bounds triple
  obtain ⟨D,small,dom⟩ := triple
  have card := card_of_no_dominating_pair G pair D small dom
  by_contra bad
  have thresholds := fun (S : Finset (Fin 22)) (hs : S.card = 3)
      (hd : ∀ i ∉ S, ∃ v ∈ S, G.Adj i v) =>
    counterexample_thresholds G hm.1 S hs hd (fun i _ => degree i) bad
  have low : 62 ≤ G.edgeFinset.card := by
    have := (thresholds D card dom).2
    omega
  have cover (a b : Fin 22) : 36 ≤ ∑ i ∈ (G.neighborFinset a ∪ G.neighborFinset b)ᶜ, G.degree i := by
    by_contra! h
    obtain ⟨c,hc⟩ := remainder_cut G hm.1 (a := a) (b := b) 35 (by omega)
    obtain ⟨k,hk⟩ := even_loss G c
    exact bad ⟨c,by omega⟩
  by_cases edge : ∃ u ∈ D, ∃ v ∈ D, G.Adj u v
  · exact bad (h₂ G hm extreme classes diversity low upper degree pair bounds cover thresholds D card dom edge)
  · push Not at edge
    exact bad (h₁ G hm extreme classes diversity low upper degree pair bounds cover thresholds D card dom edge)

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1_H1_R1
