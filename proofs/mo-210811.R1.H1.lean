import OMAReductions.R_mo_210811_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
A bounded degree spanning tree for a connected graph of minimum degree two.
Minimize the number of edges while keeping the total absolute deviation of
the degrees from two within budget. A high degree vertex would then have
only bridges, each forcing a separate contribution on its far side.
-/

namespace MO210811Tree

open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} {v u x : Fin n}

noncomputable def valence (H : SimpleGraph (Fin n)) (w : Fin n) :=
  Nat.card (H.neighborSet w)

lemma val_eq (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (w : Fin n) :
    valence H w = H.degree w := by
  rw [valence, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

noncomputable def cost (H : SimpleGraph (Fin n)) (w : Fin n) :=
  (valence H w - 2) + (2 - valence H w)

noncomputable def size (H : SimpleGraph (Fin n)) := Nat.card H.edgeSet

lemma drop_left (h : G.Adj v u) :
    valence (G.deleteEdges {s(v, u)}) v + 1 = valence G v := by
  classical
  have he : (G.deleteEdges {s(v, u)}).neighborFinset v = (G.neighborFinset v).erase u := by
    ext w
    simp [mem_neighborFinset, deleteEdges_adj, h.ne, and_comm]
  rw [val_eq, val_eq, ← card_neighborFinset_eq_degree, he,
    card_erase_add_one ((G.mem_neighborFinset v u).mpr h), card_neighborFinset_eq_degree]

lemma drop_other (hv : x ≠ v) (hu : x ≠ u) :
    valence (G.deleteEdges {s(v, u)}) x = valence G x := by
  have he : (G.deleteEdges {s(v, u)}).neighborSet x = G.neighborSet x := by
    ext w
    simp [mem_neighborSet, deleteEdges_adj, hv, hu]
  rw [valence, valence, he]

lemma drop_budget (h : G.Adj v u) (hv : 2 < valence G v) :
    ∑ x, cost (G.deleteEdges {s(v, u)}) x ≤ ∑ x, cost G x := by
  let H := G.deleteEdges {s(v, u)}
  have hl : valence H v + 1 = valence G v := drop_left h
  have hr : valence H u + 1 = valence G u := by
    unfold H
    rw [show s(v, u) = s(u, v) from Sym2.eq_swap]
    exact drop_left h.symm
  have hs : ∑ x, (cost H x + if x = v then 1 else 0) ≤
      ∑ x, (cost G x + if x = u then 1 else 0) := by
    apply sum_le_sum
    intro x _
    by_cases h₁ : x = v
    · subst x
      simp only [cost, h.ne, if_true, if_false]
      omega
    by_cases h₂ : x = u
    · subst x
      simp only [cost, h₁, if_true, if_false]
      omega
    simp [cost, H, drop_other h₁ h₂, h₁, h₂]
  simpa [sum_add_distrib, H] using hs

/-- A bridge forces a vertex of degree different from two on its far side. -/
lemma witness (h : G.Adj v u) (hb : G.IsBridge s(v, u)) :
    ∃ x, (G.deleteEdges {s(v, u)}).Reachable u x ∧ valence G x ≠ 2 := by
  classical
  by_cases hu : valence G u = 2
  · let H := G.deleteEdges {s(v, u)}
    let C : Set (Fin n) := {x | H.Reachable u x}
    let root : C := ⟨u, Reachable.rfl⟩
    have eq (y : C) : (H.induce C).degree y = valence H y.val := by
      rw [val_eq]
      apply degree_induce_of_neighborSet_subset
      intro z hz
      exact (show H.Reachable u y from y.property).trans
        (show H.Adj y.val z from hz).reachable
    have one : (H.induce C).degree root = 1 := by
      rw [eq]
      change valence H u = 1
      have hr : valence H u + 1 = valence G u := by
        unfold H
        rw [show s(v, u) = s(u, v) from Sym2.eq_swap]
        exact drop_left h.symm
      omega
    obtain ⟨y, hy, odd⟩ := (H.induce C).exists_ne_odd_degree_of_exists_odd_degree root
      (by rw [one]; exact odd_one)
    have hv : y.val ≠ v := by
      intro e
      have hy' : H.Reachable u y.val := y.property
      rw [e] at hy'
      exact (isBridge_iff.mp hb) hy'.symm
    have hne : y.val ≠ u := fun e => hy (Subtype.ext e)
    refine ⟨y.val, y.property, ?_⟩
    rw [eq, show valence H y.val = valence G y.val from drop_other hv hne] at odd
    obtain ⟨k, hk⟩ := odd
    omega
  · exact ⟨u, Reachable.rfl, hu⟩

/-- A walk on the far side never hits the central vertex, so it survives
deletion of any other edge at that vertex. -/
lemma avoid (hb : G.IsBridge s(v, u)) (hr : (G.deleteEdges {s(v, u)}).Reachable u x)
    (w : Fin n) : (G.deleteEdges {s(v, w)}).Reachable u x := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Reachable.rfl
  | @tail a b ha hab ih =>
    have ra := (reachable_iff_reflTransGen _ _).mpr ha
    have rb := ra.trans hab.reachable
    have av : a ≠ v := fun e => isBridge_iff.mp hb (e ▸ ra.symm)
    have bv : b ≠ v := fun e => isBridge_iff.mp hb (e ▸ rb.symm)
    apply ih.trans
    apply Adj.reachable
    exact deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hab).1, by simp [av, bv]⟩

lemma bound (hb : ∀ u, G.Adj v u → G.IsBridge s(v, u)) :
    valence G v + cost G v ≤ ∑ x, cost G x := by
  classical
  have pick : ∀ u, ∃ x, G.Adj v u →
      (G.deleteEdges {s(v, u)}).Reachable u x ∧ valence G x ≠ 2 := by
    intro u
    by_cases h : G.Adj v u
    · obtain ⟨x, hx⟩ := witness h (hb u h)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨u, fun e => (h e).elim⟩
  choose f hf using pick
  let S := G.neighborFinset v
  have adj {u} (hu : u ∈ S) : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  have inj : Set.InjOn f (S : Set (Fin n)) := by
    intro u hu w hw eq
    by_contra ne
    have ha := adj hu
    have ha' := adj hw
    have r := avoid (hb u ha) (hf u ha).1 w
    rw [eq] at r
    have vu : (G.deleteEdges {s(v, w)}).Adj v u := deleteEdges_adj.mpr ⟨ha, by simp [ne, ha'.ne]⟩
    exact isBridge_iff.mp (hb w ha') ((vu.reachable.trans r).trans (hf w ha').1.symm)
  have sub : S.image f ⊆ univ.erase v := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro e
    have r := (hf u (adj hu)).1
    rw [e] at r
    exact isBridge_iff.mp (hb u (adj hu)) r.symm
  have pay : valence G v ≤ ∑ x ∈ univ.erase v, cost G x := by
    calc
      valence G v = ∑ _x ∈ S.image f, 1 := by
        rw [sum_const, smul_eq_mul, mul_one, card_image_of_injOn inj, val_eq]
        exact (G.card_neighborFinset_eq_degree v).symm
      _ ≤ ∑ x ∈ S.image f, cost G x := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        have := (hf u (adj hu)).2
        unfold cost
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  exact (Nat.add_le_add_right pay _).trans_eq (sum_erase_add _ _ (mem_univ v))

lemma drop_size (h : G.Adj v u) : size (G.deleteEdges {s(v, u)}) < size G := by
  classical
  have ss : (G.deleteEdges {s(v, u)}).edgeFinset ⊂ G.edgeFinset := by
    refine ⟨edgeFinset_mono (deleteEdges_le _), fun bad => ?_⟩
    have he : s(v, u) ∈ (G.deleteEdges {s(v, u)}).edgeFinset :=
      bad (mem_edgeFinset.mpr ((G.mem_edgeSet).mpr h))
    simp [mem_edgeFinset, mem_edgeSet] at he
  rw [size, size, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet, card_edgeSet]
  exact card_lt_card ss

lemma shrink {G : SimpleGraph (Fin n)} {d : ℕ} (hd : 2 ≤ d) (hc : G.Connected)
    (budget : (∑ x, cost G x) + 2 ≤ 2 * d) :
    ∃ H ≤ G, H.Connected ∧ ∀ v, valence H v ≤ d := by
  classical
  by_cases good : ∀ v, valence G v ≤ d
  · exact ⟨G, le_rfl, hc, good⟩
  push Not at good
  obtain ⟨v, hv⟩ := good
  have hex : ∃ u, G.Adj v u ∧ ¬ G.IsBridge s(v, u) := by
    by_contra! h
    have b := bound h
    unfold cost at b budget
    omega
  obtain ⟨u, hu, hb⟩ := hex
  have less := drop_budget hu (by omega)
  obtain ⟨H, le, conn, deg⟩ := shrink hd (hc.connected_delete_edge_of_not_isBridge hb)
    ((Nat.add_le_add_right less 2).trans budget)
  exact ⟨H, le.trans (deleteEdges_le _), conn, deg⟩
termination_by size G
decreasing_by exact drop_size hu

lemma initial [DecidableRel G.Adj] {d : ℕ} (hm : ∀ v, 2 ≤ G.degree v)
    (he : G.edgeFinset.card + 1 ≤ n + d) : (∑ x, cost G x) + 2 ≤ 2 * d := by
  have e : (∑ x, cost G x) + 2 * n = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have c : ∑ _x : Fin n, (2 : ℕ) = 2 * n := by simp [mul_comm]
    rw [← c, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [cost, val_eq]
    have := hm x
    omega
  omega

end MO210811Tree

open MO210811Tree in
theorem OMA.solution : OMA.R_mo_210811_R1.H1 := by
  intro n d _ hd G _ hc hm he
  obtain ⟨H, hHG, con, deg⟩ := shrink hd hc (initial hm he)
  obtain ⟨T, hTH, tree⟩ := con.exists_isTree_le
  refine ⟨T, hTH.trans hHG, tree, fun v => ?_⟩
  classical
  change valence T v ≤ d
  apply le_trans _ (deg v)
  rw [val_eq, val_eq]
  exact SimpleGraph.degree_le_of_le hTH

