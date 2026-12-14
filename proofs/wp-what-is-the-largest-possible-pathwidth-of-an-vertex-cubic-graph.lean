import OMAStatements.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph
open OMA.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph
open Finset

def rel (m) (u v : Fin (m + m)) : Prop :=
  u.val + 1 = v.val ∨ (u.val = 0 ∧ v.val + 1 = m + m) ∨ v.val = u.val + m

def cub (m) : SimpleGraph (Fin (m + m)) := SimpleGraph.fromRel (rel m)

theorem cub_adj (m) (u v : Fin (m + m)) : (cub m).Adj u v ↔ u ≠ v ∧ (rel m u v ∨ rel m v u) :=
  SimpleGraph.fromRel_adj (rel m) u v

abbrev S n := {width | IsCubicPathwidth n width}

theorem univ_bag (G : SimpleGraph (Fin n)) : HasPathwidthAtMost G n :=
  ⟨0, fun _ => univ, fun _ => ⟨0, mem_univ _⟩, fun _ _ _ => ⟨0, mem_univ _, mem_univ _⟩,
    fun _ _ _ _ _ _ _ _ => mem_univ _, fun _ => by simp⟩

theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph.main := by
  classical
  refine ⟨fun n => sSup (S n), fun n hn he => ?_⟩
  have hbdd : BddAbove (S n) := ⟨n, by rintro w ⟨G, -, hG⟩; exact hG.2 (univ_bag G)⟩
  refine ⟨Nat.sSup_mem ?_ hbdd, fun w hw => le_csSup hbdd hw⟩
  obtain ⟨m, rfl⟩ := he
  have hex : ∃ w, HasPathwidthAtMost (cub m) w := ⟨m + m, univ_bag _⟩
  refine ⟨Nat.find hex, cub m, ?_, Nat.isLeast_find hex⟩
  intro u
  have hu := u.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_three]
  refine ⟨⟨if u.val + 1 < m + m then u.val + 1 else 0, by split_ifs <;> omega⟩,
    ⟨if u.val = 0 then m + m - 1 else u.val - 1, by split_ifs <;> omega⟩,
    ⟨if u.val < m then u.val + m else u.val - m, by split_ifs <;> omega⟩, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rw [Ne, Fin.ext_iff]; dsimp only; split_ifs <;> omega
    | ext w; have hw := w.2; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton,
        cub_adj, rel, Ne, Fin.ext_iff]; split_ifs <;> omega
