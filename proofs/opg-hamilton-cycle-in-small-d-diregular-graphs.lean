import OMAStatements.S_opg_hamilton_cycle_in_small_d_diregular_graphs

open OMA.S_opg_hamilton_cycle_in_small_d_diregular_graphs

abbrev V := Fin 12

def nb (u : V) : List V := [u + 2, u + 3, u + 8]

def graph : Digraph V := ⟨fun u v => v ∈ nb u⟩

instance : DecidableRel graph.Adj := fun u v => inferInstanceAs (Decidable (v ∈ nb u))

def closes (s : V) : Nat → V → List V → Bool
  | 0, u, _ => (nb u).contains s
  | k + 1, u, used => (nb u).any fun v => !(used.contains v) && closes s k v (v :: used)

theorem nc : closes 0 11 0 [0] = false := by decide +kernel

theorem fl (a : V ↪ V) (edge : ∀ i, a (finRotate 12 i) ∈ nb (a i))
    (k : ℕ) (i : V) (hi : ↑i + k = 11) (used : List V)
    (past : ∀ j, a j ∈ used → j ≤ i) :
    closes (a 0) k (a i) used := by
  induction k generalizing i used with
  | zero =>
    obtain rfl : i = Fin.last 11 := Fin.ext (by simp; omega)
    simpa [closes, finRotate_last] using edge (Fin.last 11)
  | succ k ih =>
    let j : V := ⟨↑i + 1, by omega⟩
    have hj : finRotate 12 i = j := finRotate_of_lt (by omega)
    have ji : i < j := Nat.lt_succ_self _
    have fresh : a j ∉ used := fun h => ji.not_ge (past j h)
    refine List.any_eq_true.2 ⟨a j, hj ▸ edge i, ?_⟩
    simpa [fresh] using ih j (by dsimp [j]; omega) (a j :: used) (fun v h => by
      rcases List.mem_cons.mp h with h | h
      · exact (a.injective h).le
      · exact (past v h).trans ji.le)

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_hamilton_cycle_in_small_d_diregular_graphs.main) := by
  intro claim
  obtain ⟨c, hc⟩ := claim V graph 3 (by decide) (by unfold IsOriented; decide +kernel)
    (by decide +kernel) (by decide)
  let a : V ↪ V := ⟨fun i => c i - c 0, fun _ _ h => c.injective (sub_left_inj.mp h)⟩
  have hmove (i) : a (finRotate 12 i) ∈ nb (a i) := by
    change c (finRotate 12 i) - c 0 ∈ nb (c i - c 0)
    have h : c (finRotate 12 i) ∈ nb (c i) := hc i
    simpa [nb, sub_add_eq_add_sub, sub_left_inj] using h
  have found := fl a hmove 11 0 rfl [a 0] fun j hj =>
    (a.injective (List.mem_singleton.mp hj)).le
  have e : a 0 = 0 := sub_self _
  simp [e, nc] at found
