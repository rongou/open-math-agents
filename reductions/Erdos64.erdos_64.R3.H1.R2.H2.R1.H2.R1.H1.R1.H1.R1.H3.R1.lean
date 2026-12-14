import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.Tactic
import Mathlib.Tactic.Push

namespace Erdos64NearSearch4.EdgeMinimal

open SimpleGraph

/-- A spanning subgraph can preserve arbitrary feasible lower degree quotas
while every surviving edge has at least one endpoint at its quota. -/
theorem exists_tight_spanning {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      ∀ a b, H.Adj a b →
        quota a = Nat.card (H.neighborSet a) ∨ quota b = Nat.card (H.neighborSet b) := by
  classical
  let admissible (K : SimpleGraph V) := K ≤ G ∧ ∀ v, quota v ≤ Nat.card (K.neighborSet v)
  obtain ⟨H, small⟩ := exists_minimalFor_of_wellFoundedLT admissible
    (fun K : SimpleGraph V => K.edgeSet.ncard) ⟨G, le_rfl, good⟩
  have hH : H ≤ G ∧ ∀ v, quota v ≤ Nat.card (H.neighborSet v) := small.prop
  refine ⟨H, hH.1, hH.2, ?_⟩
  intro a b hab
  by_contra failure
  have aSlack := lt_of_le_of_ne (hH.2 a) (fun h => failure (Or.inl h))
  have bSlack := lt_of_le_of_ne (hH.2 b) (fun h => failure (Or.inr h))
  let J := H.deleteEdges {s(a,b)}
  have sub : J ≤ H := H.deleteEdges_le _
  have gone : ¬ J.Adj a b := by simp [J]
  have less : J < H := lt_of_le_not_ge sub (fun reverse => gone (reverse hab))
  have lostOne (v x : V) (edge : H.Adj v x)
      (eq : J.neighborSet v = H.neighborSet v \ {x}) :
      Nat.card (J.neighborSet v) = Nat.card (H.neighborSet v) - 1 := by
    change (J.neighborSet v).ncard = (H.neighborSet v).ncard - 1
    rw [eq, Set.ncard_sdiff_singleton_of_mem ((H.mem_neighborSet v x).mpr edge)]
  have feasible : admissible J := by
    refine ⟨sub.trans hH.1, ?_⟩
    intro v
    by_cases va : v = a
    · subst v
      have left := lostOne a b hab (by ext z; simp [J, hab.ne, and_comm])
      omega
    by_cases vb : v = b
    · subst v
      have right := lostOne b a hab.symm (by ext z; simp [J, hab.ne.symm, and_comm])
      omega
    have eq : J.neighborSet v = H.neighborSet v := by
      ext z
      simp [J, va, vb]
    exact (hH.2 v).trans_eq (by rw [eq])
  exact small.not_lt feasible (Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono less))

/-- For quotas at most three, vertices of degree at least four form an
independent set in a suitable spanning subgraph with the same quotas. -/
theorem independent_high_vertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (bounded : ∀ v, quota v ≤ 3)
    (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      ∀ a b, H.Adj a b → 4 ≤ Nat.card (H.neighborSet a) → 4 ≤ Nat.card (H.neighborSet b) → False := by
  obtain ⟨H, sub, works, tight⟩ := exists_tight_spanning G quota good
  refine ⟨H, sub, works, ?_⟩
  intro a b edge aHigh bHigh
  rcases tight a b edge with aTight | bTight
  · have := bounded a
    omega
  · have := bounded b
    omega

end Erdos64NearSearch4.EdgeMinimal

namespace Erdos64NearSearch4.EdgeMinimal

open SimpleGraph

private theorem lift_short_walk {V : Type*} {G H : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (short : p.length ≤ 4)
    (keep : ∀ {x y}, G.Adj x y → (x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x) → H.Adj x y) :
    ∃ q : H.Walk a b, q.length = p.length := by
  cases p with
  | nil => exact ⟨.nil, rfl⟩
  | cons first tail =>
    cases tail with
    | nil => exact ⟨.cons (keep first (Or.inl rfl)) .nil, rfl⟩
    | cons second tail =>
      cases tail with
      | nil =>
        exact ⟨.cons (keep first (Or.inl rfl))
          (.cons (keep second (Or.inr (Or.inr (Or.inl first)))) .nil), rfl⟩
      | cons third tail =>
        cases tail with
        | nil =>
          exact ⟨.cons (keep first (Or.inl rfl))
            (.cons (keep second (Or.inr (Or.inr (Or.inl first))))
            (.cons (keep third.symm (Or.inr (Or.inl rfl))).symm .nil)), rfl⟩
        | cons fourth tail =>
          cases tail with
          | nil =>
            exact ⟨.cons (keep first (Or.inl rfl))
              (.cons (keep second (Or.inr (Or.inr (Or.inl first))))
              (.cons (keep third.symm (Or.inr (Or.inr (Or.inr fourth.symm)))).symm
              (.cons (keep fourth.symm (Or.inr (Or.inl rfl))).symm .nil))), rfl⟩
          | cons fifth tail =>
            simp only [Walk.length_cons] at short
            omega

/-- If the degree quota is met exactly at both endpoints and all their neighbors,
a quota-preserving spanning subgraph preserves every endpoint distance at most four. -/
theorem short_dist_of_quotas {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (sub : H ≤ G) (quota : V → ℕ) (a b : V)
    (lower : ∀ x, quota x ≤ Nat.card (H.neighborSet x))
    (shell : ∀ x, x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x →
      Nat.card (G.neighborSet x) = quota x)
    (reach : G.Reachable a b) (short : G.dist a b ≤ 4) :
    H.Reachable a b ∧ H.dist a b = G.dist a b := by
  obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := lift_short_walk (H := H) p (hp.le.trans short) (by
    intro x y edge hx
    have subset : H.neighborSet x ⊆ G.neighborSet x := fun _ adj => sub adj
    have card : (G.neighborSet x).ncard ≤ (H.neighborSet x).ncard := by
      change Nat.card (G.neighborSet x) ≤ Nat.card (H.neighborSet x)
      exact (shell x hx).le.trans (lower x)
    have eq := Set.eq_of_subset_of_ncard_le subset card
    change y ∈ H.neighborSet x
    rw [eq]
    exact edge)
  exact ⟨q.reachable, le_antisymm ((dist_le q).trans_eq (hq.trans hp))
    (Reachable.dist_anti sub q.reachable)⟩

/-- The graph at distance at most four can be thinned so that its high vertices
are independent, while preserving the distance and the prescribed degree bounds. -/
theorem independent_high_at_short_distance {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (a b : V) (bounded : ∀ x, quota x ≤ 3)
    (feasible : ∀ x, quota x ≤ Nat.card (G.neighborSet x))
    (shell : ∀ x, x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x →
      Nat.card (G.neighborSet x) = quota x)
    (reach : G.Reachable a b) (short : G.dist a b ≤ 4) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x, quota x ≤ Nat.card (H.neighborSet x)) ∧
      H.Reachable a b ∧ H.dist a b = G.dist a b ∧
      ∀ x y, H.Adj x y → 4 ≤ Nat.card (H.neighborSet x) →
        4 ≤ Nat.card (H.neighborSet y) → False := by
  obtain ⟨H, sub, keeps, independent⟩ := independent_high_vertices G quota bounded feasible
  have ⟨joined, distance⟩ := short_dist_of_quotas sub quota a b keeps shell reach short
  exact ⟨H, sub, keeps, joined, distance, independent⟩

end Erdos64NearSearch4.EdgeMinimal

namespace Erdos64Near4

open SimpleGraph

private theorem card_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : Nat.card (G.neighborSet x) = G.degree x := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- A direct distance-two, three or four search may use independent high vertices.
It only needs reachability of the two marks in its chosen spanning subgraph. -/
theorem original_short_case {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d : ℕ} (connected : G.Connected) (distance : G.dist a b = d)
    (short : d ≤ 4)
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ x, G.Adj a x ∨ G.Adj b x → G.degree x = 3)
    (hard : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.Reachable a b → K.dist a b = d → (∀ x, 2 ≤ K.degree x) →
      (∀ x, x ≠ a → x ≠ b → 3 ≤ K.degree x) → K.degree a ≤ 2 → K.degree b ≤ 2 →
      (∀ x, K.Adj a x ∨ K.Adj b x → K.degree x = 3) →
      (∀ x y, K.Adj x y → 4 ≤ K.degree x → 4 ≤ K.degree y → False) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K)) :
    (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let quota (x : V) := if x = a ∨ x = b then 2 else 3
  have bounded (x : V) : quota x ≤ 3 := by dsimp [quota]; split <;> decide
  have feasible (x : V) : quota x ≤ Nat.card (G.neighborSet x) := by
    rw [card_degree]
    by_cases mark : x = a ∨ x = b
    · simpa only [quota, if_pos mark] using floor x
    · have ha : x ≠ a := fun eq => mark (Or.inl eq)
      have hb : x ≠ b := fun eq => mark (Or.inr eq)
      simpa only [quota, if_neg mark] using ordinary x ha hb
  have shell (x : V) (around : x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x) :
      Nat.card (G.neighborSet x) = quota x := by
    rw [card_degree]
    by_cases mark : x = a ∨ x = b
    · rw [show quota x = 2 by exact if_pos mark]
      rcases mark with ha | hb
      · rw [ha]
        exact Nat.le_antisymm atA (floor a)
      · rw [hb]
        exact Nat.le_antisymm atB (floor b)
    · rw [show quota x = 3 by exact if_neg mark]
      rcases around with ha | hb | edge
      · exact (mark (Or.inl ha)).elim
      · exact (mark (Or.inr hb)).elim
      · exact near x edge
  obtain ⟨K, sub, keeps, joined, same, independent⟩ :=
    Erdos64NearSearch4.EdgeMinimal.independent_high_at_short_distance G quota a b bounded feasible shell
      (connected a b) (distance.le.trans short)
  have minK (x : V) : quota x ≤ K.degree x := by simpa only [card_degree] using keeps x
  have lowK (x : V) : 2 ≤ K.degree x := by
    apply le_trans _ (minK x)
    dsimp [quota]
    split <;> decide
  have outsideK (x : V) (ha : x ≠ a) (hb : x ≠ b) : 3 ≤ K.degree x := by
    simpa only [quota, if_neg (not_or.mpr ⟨ha,hb⟩)] using minK x
  have smallerDegree (x : V) : K.degree x ≤ G.degree x := degree_le_of_le sub
  have nearK (x : V) (edge : K.Adj a x ∨ K.Adj b x) : K.degree x = 3 := by
    have upper := near x (edge.imp (fun e => sub e) (fun e => sub e))
    have ha : x ≠ a := by
      intro eq
      rw [eq] at upper
      omega
    have hb : x ≠ b := by
      intro eq
      rw [eq] at upper
      omega
    exact le_antisymm ((smallerDegree x).trans_eq upper) (outsideK x ha hb)
  obtain ⟨k, hk, ring⟩ := hard K joined (same.trans distance) lowK outsideK
    ((smallerDegree a).trans atA) ((smallerDegree b).trans atB) nearK
    (by simpa only [card_degree] using independent)
  exact ⟨k, hk, ring.mono_right sub⟩

end Erdos64Near4

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

open SimpleGraph

/-- The specified marked subgraph occurs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Reachable a b → G.dist a b = 4 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The specified marked subgraph is absent in the current case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Reachable a b → G.dist a b = 4 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (¬ (∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro present absent V _ G _ a b connected distance cap floor ordinary atA atB near
  apply Erdos64Near4.original_short_case G connected distance (by decide) floor ordinary atA atB near
  intro K _ reachable same floorK ordinaryK atAK atBK nearK independent
  by_cases found : (∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6)] : List (ℕ × ℕ)), K.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))
  · exact present V K a b reachable same cap floorK ordinaryK atAK atBK nearK independent found
  · exact absent V K a b reachable same cap floorK ordinaryK atAK atBK nearK independent found

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
