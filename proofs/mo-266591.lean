import OMAStatements.S_mo_266591
import Mathlib

/-- Vertices reachable from `v` by a walk of length exactly `n` (as a superset). -/
def opus54_layer {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℕ → Finset V
  | 0 => {v}
  | n + 1 => (opus54_layer G v n).biUnion (fun u => G.neighborFinset u)

lemma opus54_layer_mem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    ∀ (u : V) (p : G.Walk u v), u ∈ opus54_layer G v p.length := by
  intro u p
  induction p with
  | nil => simp [opus54_layer]
  | @cons a b c h q ih =>
    simp only [SimpleGraph.Walk.length_cons, opus54_layer, Finset.mem_biUnion]
    exact ⟨b, ih, by rw [SimpleGraph.mem_neighborFinset]; exact h.symm⟩

lemma opus54_layer_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (h3 : ∀ w, G.degree w ≤ 3) :
    ∀ n, (opus54_layer G v n).card ≤ 3 ^ n := by
  intro n
  induction n with
  | zero => simp [opus54_layer]
  | succ n ih =>
    simp only [opus54_layer]
    calc ((opus54_layer G v n).biUnion (fun u => G.neighborFinset u)).card
        ≤ ∑ u ∈ opus54_layer G v n, (G.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ opus54_layer G v n, 3 := by
          apply Finset.sum_le_sum
          intro u _
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact h3 u
      _ = 3 * (opus54_layer G v n).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * 3 ^ n := by omega
      _ = 3 ^ (n + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v h3 hw
  have hsub : (Finset.univ : Finset V) ⊆
      (Finset.range (D + 1)).biUnion (fun i => opus54_layer G v i) := by
    intro w _
    obtain ⟨p, hp⟩ := hw w
    rw [Finset.mem_biUnion]
    refine ⟨p.reverse.length, ?_, ?_⟩
    · rw [Finset.mem_range, SimpleGraph.Walk.length_reverse]; omega
    · exact opus54_layer_mem G v w p.reverse
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ ((Finset.range (D + 1)).biUnion (fun i => opus54_layer G v i)).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (D + 1), (opus54_layer G v i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i :=
        Finset.sum_le_sum (fun i _ => opus54_layer_card G v h3 i)
