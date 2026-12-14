import OMAReductions.R_Erdos642_erdos_642_R2_H2_R1

-- Step Erdos642.erdos_642.R2.H2.R1.H1
-- Credit: @shingokmg
-- Method: a maximum cut keeps at least half of the edges (flipping one vertex is never an
-- improvement), and peeling vertices of degree ≤ d from the cut graph, which has more than d·n
-- edges, leaves a nonempty part of minimum degree > d; transport it to `Fin m`.

open Finset SimpleGraph
open scoped Classical

namespace OMA.P_Erdos642_erdos_642_R2_H2_R1_H1


variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def dg (B : SimpleGraph V) (U : Finset V) (v : V) : ℕ :=
  (U.filter (fun w => B.Adj v w)).card

noncomputable def P (B : SimpleGraph V) (U : Finset V) : ℕ := ∑ a ∈ U, dg B U a

lemma dg_erase (B : SimpleGraph V) (U : Finset V) (v a : V) (hv : v ∈ U) :
    dg B U a = dg B (U.erase v) a + if B.Adj a v then 1 else 0 := by
  unfold dg
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (by simp [hv, h])]
    have : 0 < (U.filter (fun w => B.Adj a w)).card := Finset.card_pos.mpr ⟨v, by simp [hv, h]⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]; simp

lemma P_erase (B : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U) :
    P B U = P B (U.erase v) + 2 * dg B U v := by
  unfold P
  rw [← Finset.add_sum_erase U _ hv]
  have h1 : ∑ a ∈ U.erase v, dg B U a =
      ∑ a ∈ U.erase v, dg B (U.erase v) a + ∑ a ∈ U.erase v, (if B.Adj a v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => dg_erase B U v a hv)
  have h2 : ∑ a ∈ U.erase v, (if B.Adj a v then 1 else 0) = dg B U v := by
    rw [Finset.sum_boole, dg, Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
    simp only [Nat.cast_id]
    congr 1
    ext w; simp [adj_comm]
  rw [h1, h2]; ring

lemma P_congr (B B' : SimpleGraph V) (U : Finset V) (h : ∀ a ∈ U, ∀ b ∈ U, B.Adj a b ↔ B'.Adj a b) :
    P B U = P B' U := by
  unfold P dg
  refine Finset.sum_congr rfl (fun a ha => ?_)
  congr 1
  exact Finset.filter_congr (fun b hb => h a ha b hb)

lemma peel (B : SimpleGraph V) (d : ℕ) : ∀ U : Finset V, 2 * d * U.card < P B U →
    ∃ W ⊆ U, W.Nonempty ∧ ∀ v ∈ W, d < dg B W v := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hU
    by_cases h : ∀ v ∈ U, d < dg B U v
    · refine ⟨U, subset_rfl, ?_, h⟩
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp [P] at hU
    · push Not at h
      obtain ⟨v, hv, hdv⟩ := h
      have he := P_erase B U v hv
      have hc := Finset.card_erase_add_one hv
      obtain ⟨W, hW, hne, hdeg⟩ := ih (U.erase v) (Finset.erase_ssubset hv) (by
        have : 2 * d * U.card = 2 * d * (U.erase v).card + 2 * d := by rw [← hc]; ring
        have : 2 * dg B U v ≤ 2 * d := by omega
        linarith)
      exact ⟨W, hW.trans (Finset.erase_subset _ _), hne, hdeg⟩

def crossG (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ S ↔ b ∉ S)
  symm := ⟨fun a b h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

@[simp] lemma crossG_adj (G : SimpleGraph V) (S : Finset V) (a b : V) :
    (crossG G S).Adj a b ↔ G.Adj a b ∧ (a ∈ S ↔ b ∉ S) := Iff.rfl

lemma flip_sum (G : SimpleGraph V) (S : Finset V) (v : V) :
    dg (crossG G (symmDiff S {v})) univ v + dg (crossG G S) univ v = dg G univ v := by
  unfold dg
  have e1 : univ.filter (fun w => (crossG G S).Adj v w) =
      (univ.filter (fun w => G.Adj v w)).filter (fun w => v ∈ S ↔ w ∉ S) := by
    ext w; simp
  have e2 : univ.filter (fun w => (crossG G (symmDiff S {v})).Adj v w) =
      (univ.filter (fun w => G.Adj v w)).filter (fun w => ¬ (v ∈ S ↔ w ∉ S)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, crossG_adj]
    refine and_congr_right (fun h1 => ?_)
    have hw : w ≠ v := (G.ne_of_adj h1).symm
    by_cases hvS : v ∈ S <;> by_cases hwS : w ∈ S <;> simp [Finset.mem_symmDiff, hw, hvS, hwS]
  rw [e1, e2, add_comm]
  exact Finset.card_filter_add_card_filter_not _

lemma flip_P (G : SimpleGraph V) (S : Finset V) (v : V) :
    P (crossG G (symmDiff S {v})) univ + 2 * dg (crossG G S) univ v =
      P (crossG G S) univ + 2 * dg (crossG G (symmDiff S {v})) univ v := by
  rw [P_erase _ univ v (mem_univ v), P_erase (crossG G S) univ v (mem_univ v),
    P_congr (crossG G (symmDiff S {v})) (crossG G S) (univ.erase v)]
  · ring
  · intro a ha b hb
    have ha' : a ≠ v := Finset.ne_of_mem_erase ha
    have hb' : b ≠ v := Finset.ne_of_mem_erase hb
    simp [crossG, Finset.mem_symmDiff, ha', hb']

lemma maxcut (G : SimpleGraph V) : ∃ S : Finset V, P G univ ≤ 2 * P (crossG G S) univ := by
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image (univ : Finset (Finset V))
    (fun S => P (crossG G S) univ) univ_nonempty
  refine ⟨S, ?_⟩
  have loc : ∀ v, dg G univ v ≤ 2 * dg (crossG G S) univ v := by
    intro v
    have h1 := flip_sum G S v
    have h2 := flip_P G S v
    have h3 := hS (symmDiff S {v}) (mem_univ _)
    omega
  unfold P
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun v _ => loc v)

lemma P_eq (G : SimpleGraph V) : P G univ = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  unfold P dg
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

end OMA.P_Erdos642_erdos_642_R2_H2_R1_H1

open OMA.P_Erdos642_erdos_642_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos642_erdos_642_R2_H2_R1.H1 := by
  intro d n G hE
  obtain ⟨S, hS⟩ := maxcut G
  have hE' : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hP := P_eq G
  obtain ⟨W, -, hne, hdeg⟩ := peel (crossG G S) d univ (by
    rw [Finset.card_univ, Fintype.card_fin]; omega)
  set g : Fin W.card → Fin n := fun i => (W.equivFin.symm i : Fin n) with hg
  have ginj : Function.Injective g := Subtype.val_injective.comp W.equivFin.symm.injective
  let H : SimpleGraph (Fin W.card) := (crossG G S).comap g
  refine ⟨W.card, H, ⟨g, fun h => ((crossG_adj _ _ _ _).mp h).1⟩, Finset.card_pos.mpr hne, ?_, ginj, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun i => if g i ∈ S then (0 : Fin 2) else 1) ?_⟩
    intro i j h
    have h2 := ((crossG_adj _ _ _ _).mp h).2
    split_ifs <;> simp_all
  · intro i
    have hgi : g i ∈ W := (W.equivFin.symm i).2
    have := hdeg (g i) hgi
    rw [← H.card_neighborFinset_eq_degree]
    unfold dg at this
    refine lt_of_lt_of_eq this ?_
    symm
    refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      exact Finset.mem_filter.mpr ⟨(W.equivFin.symm j).2, hj⟩
    · intro a _ b _ h; exact ginj h
    · intro w hw
      obtain ⟨hwW, hadj⟩ := Finset.mem_filter.mp hw
      refine ⟨W.equivFin ⟨w, hwW⟩, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        simp only [H, SimpleGraph.comap_adj, hg, Equiv.symm_apply_apply]
        exact hadj
      · simp [hg]
