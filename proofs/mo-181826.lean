import OMAStatements.S_mo_181826

open OMA.S_mo_181826

namespace OMA.P_mo_181826

lemma parity_append {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    parity a (u ++ v) = parity a u + parity a v := by
  simp [parity, List.count_append]

lemma parity_cons {α : Type*} [DecidableEq α] (a x : α) (u : List α) :
    parity a (x :: u) = parity a u + if x = a then 1 else 0 := by
  unfold parity
  rw [List.count_cons]
  split_ifs with h <;> simp_all

lemma crossing_append {α : Type*} [DecidableEq α] (a b : α) (u v : List α) :
    crossing a b (u ++ v) = crossing a b u + parity b u * parity a v + crossing a b v := by
  induction u with
  | nil => simp [crossing, parity]
  | cons x u ih =>
    simp only [List.cons_append, crossing, ih, parity_append, parity_cons]
    split_ifs <;> ring

lemma parity_double {α : Type*} [DecidableEq α] (a : α) (u : List α) :
    parity a (u ++ u) = 0 := by
  rw [parity_append]
  generalize parity a u = t
  revert t
  decide

lemma flatten_parity {α : Type*} [DecidableEq α] (L : List (List α))
    (h : ∀ u ∈ L, ∀ x, parity x u = 0) (x : α) : parity x L.flatten = 0 := by
  induction L with
  | nil => simp [parity]
  | cons u L ih =>
    rw [List.flatten_cons, parity_append, h u (by simp) x,
      ih (fun v hv => h v (by simp [hv])), add_zero]

lemma flatten_crossing {α : Type*} [DecidableEq α] (a b : α) (L : List (List α))
    (h : ∀ u ∈ L, ∀ x, parity x u = 0) :
    crossing a b L.flatten = (L.map (crossing a b)).sum := by
  induction L with
  | nil => simp [crossing]
  | cons u L ih =>
    rw [List.flatten_cons, crossing_append, h u (by simp) b,
      ih (fun v hv => h v (by simp [hv])), List.map_cons, List.sum_cons]
    ring

lemma vert_block {n : ℕ} (a b c : Fin n) (hab : a < b) :
    crossing a b ([c] ++ [c]) = 0 := by
  simp only [List.cons_append, List.nil_append, crossing, parity]
  by_cases hcb : c = b
  · subst hcb
    simp [List.count_cons, hab.ne']
  · simp [hcb]

lemma edge_block {n : ℕ} (a b c d : Fin n) (hab : a < b) (hcd : c < d) :
    crossing a b ([c, d] ++ [c, d]) = if (a, b) = (c, d) then 1 else 0 := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, hd⟩ := d
  simp only [Fin.mk_lt_mk] at hab hcd
  simp only [List.cons_append, List.nil_append, crossing, parity, List.count_cons,
    List.count_nil, beq_iff_eq, Prod.mk.injEq, Fin.mk.injEq]
  split_ifs <;> first | (exfalso; omega) | (push_cast; decide) | simp | rfl

end OMA.P_mo_181826

open OMA.P_mo_181826 in
theorem OMA.solution : type_of% @OMA.S_mo_181826.main := by
  intro n edges hE
  let V : List (List (Fin n)) := (List.finRange n).map (fun a => [a] ++ [a])
  let E : List (List (Fin n)) := edges.toList.map (fun e => [e.1, e.2] ++ [e.1, e.2])
  have hblk : ∀ u ∈ V ++ E, ∀ x, parity x u = 0 := by
    intro u hu x
    simp only [V, E, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨a, -, rfl⟩ | ⟨e, -, rfl⟩ <;> exact parity_double _ _
  refine ⟨(V ++ E).flatten, fun a => ⟨?_, flatten_parity _ hblk a⟩, ?_⟩
  · rw [List.mem_flatten]
    exact ⟨[a] ++ [a], by simp [V], by simp⟩
  · intro a b hab
    rw [flatten_crossing _ _ _ hblk, List.map_append, List.sum_append]
    have h1 : (V.map (crossing a b)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      simp only [V, List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact vert_block a b c hab
    have h2 : (E.map (crossing a b)).sum = if (a, b) ∈ edges then 1 else 0 := by
      simp only [E, List.map_map]
      rw [Finset.sum_map_toList]
      rw [Finset.sum_congr rfl (g := fun e => if (a, b) = e then (1 : ZMod 2) else 0)]
      · exact Finset.sum_ite_eq edges (a, b) (fun _ => 1)
      · intro e he
        simp only [Function.comp]
        exact edge_block a b e.1 e.2 hab (hE e he)
    rw [h1, h2, zero_add]
