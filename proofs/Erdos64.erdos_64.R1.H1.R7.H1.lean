import OMAReductions.R_Erdos64_erdos_64_R1_H1_R7
import Mathlib.Data.List.ChainOfFn

/-!
A ring of seven-vertex pieces contains a cycle of every length between
three and seven times the number of pieces. In each piece, choose a path
from port 1 to port 2 with three to seven vertices. The edges between
successive pieces join the chosen paths into one cycle.
-/

open SimpleGraph

private def portPath : Fin 5 → List (Fin 7) :=
  ![[1, 0, 2], [1, 4, 5, 2], [1, 4, 6, 5, 2],
    [1, 0, 3, 6, 5, 2], [1, 0, 3, 6, 4, 5, 2]]

private theorem port_length (k : Fin 5) : (portPath k).length = 3 + k.val := by
  fin_cases k <;> decide +kernel

private theorem port_nodup (k : Fin 5) : (portPath k).Nodup := by
  fin_cases k <;> decide +kernel

private theorem port_head (k : Fin 5) : (portPath k).head? = some 1 := by
  fin_cases k <;> decide +kernel

private theorem port_last (k : Fin 5) : (portPath k).getLast? = some 2 := by
  fin_cases k <;> decide +kernel

private theorem port_chain {V : Type} {G : SimpleGraph V} (v : Fin 7 ↪ V)
    (h : G.Adj (v 0) (v 1) ∧ G.Adj (v 0) (v 2) ∧ G.Adj (v 0) (v 3) ∧
      G.Adj (v 1) (v 4) ∧ G.Adj (v 2) (v 5) ∧ G.Adj (v 3) (v 6) ∧
      G.Adj (v 4) (v 5) ∧ G.Adj (v 5) (v 6) ∧ G.Adj (v 6) (v 4))
    (k : Fin 5) : ((portPath k).map v).IsChain G.Adj := by
  obtain ⟨h01, h02, h03, h14, h25, h36, h45, h56, h64⟩ := h
  fin_cases k <;> simp [portPath, List.isChain_cons_cons, h01.symm, h02, h03,
    h14, h25.symm, h36, h45, h56.symm, h64, h64.symm]

private theorem select_lengths (m n : ℕ) (lo : 3*m ≤ n) (hi : n ≤ 7*m) :
    ∃ len : Fin m → Fin 5, (∑ i, (3 + (len i).val)) = n := by
  induction m generalizing n with
  | zero =>
    exact ⟨Fin.elim0, by simp; omega⟩
  | succ m ih =>
    let first := min 7 (n - 3*m)
    have hlo : 3 ≤ first := by dsimp [first]; omega
    have hhi : first ≤ 7 := min_le_left ..
    have htail : n - first ≤ 7*m := by dsimp [first]; omega
    obtain ⟨len, hlen⟩ := ih (n - first) (by dsimp [first]; omega) htail
    refine ⟨Fin.cons ⟨first - 3, by omega⟩ len, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hlen]
    omega

private theorem copy_of_cycle_list {V : Type} {G : SimpleGraph V} (L : List V)
    (hsize : 3 ≤ L.length) (hnodup : L.Nodup) (hchain : L.IsChain G.Adj)
    (hclose : ∀ x ∈ L.getLast?, ∀ y ∈ L.head?, G.Adj x y) : cycleGraph L.length ⊑ G := by
  have ordered {i j : Fin L.length} (hij : i.val < j.val)
      (hadj : (cycleGraph L.length).Adj i j) : G.Adj (L.get i) (L.get j) := by
    rcases cycleGraph_adj'.mp hadj with hwrap | hsucc
    · rw [Fin.coe_sub_iff_lt.mpr hij] at hwrap
      have hj : L.length - 1 = j.val := by have := j.isLt; omega
      have hi : i.val = 0 := by have := j.isLt; omega
      have hl : L.get j ∈ L.getLast? := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [List.get_eq_getElem, hj]
      have hh : L.get i ∈ L.head? := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [List.get_eq_getElem, hi]
      exact (hclose _ hl _ hh).symm
    · rw [Fin.sub_val_of_le hij.le] at hsucc
      have hj : i.val + 1 < L.length := by have := j.isLt; omega
      have ej : j = ⟨i.val + 1, hj⟩ := by
        apply Fin.ext
        change j.val = i.val + 1
        omega
      rw [ej]
      exact (List.isChain_iff_getElem.mp hchain) i.val hj
  refine ⟨⟨⟨L.get, ?_⟩, List.nodup_iff_injective_get.mp hnodup⟩⟩
  intro i j hadj
  rcases lt_or_gt_of_ne (fun h => hadj.ne (Fin.ext h)) with hij | hji
  · exact ordered hij hadj
  · exact (ordered hji hadj.symm).symm

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R7.H1 := by
  intro V G m h n hlo hhi
  obtain ⟨v, hlocal, hdisjoint, hnext⟩ := h
  obtain ⟨len, hlen⟩ := select_lengths (m+1) n hlo hhi
  let block (i : Fin (m+1)) := (portPath (len i)).map (v i)
  let L := (List.finRange (m+1)).flatMap block
  have hsize : L.length = n := by
    dsimp [L]
    rw [List.length_flatMap, ← Fin.sum_univ_def, ← hlen]
    simp [block, port_length]
  have hd : L.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => (port_nodup (len i)).map (v i).injective, ?_⟩
    apply (List.nodup_finRange _).imp
    intro i j hij x hxi hxj
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hxi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hxj
    exact hdisjoint i j hij a b (ha.trans hb.symm)
  have headB (i : Fin (m+1)) : (block i).head? = some (v i 1) := by
    simp [block, port_head]
  have lastB (i : Fin (m+1)) : (block i).getLast? = some (v i 2) := by
    simp [block, port_last]
  have hchain : L.IsChain G.Adj := by
    have hnonempty : [] ∉ (List.finRange (m+1)).map block := by
      intro hb
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hb
      have hh := headB i
      rw [hi] at hh
      contradiction
    apply (List.isChain_flatten hnonempty).mpr
    refine ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      exact port_chain (v i) (hlocal i) (len i)
    · rw [List.isChain_map, List.isChain_iff_getElem]
      intro j hj x hx y hy
      simp only [List.getElem_finRange, lastB, headB, Fin.cast_mk, Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      have hj' : j+1 < m+1 := by simpa only [List.length_finRange] using hj
      let i : Fin (m+1) := ⟨j, by omega⟩
      have e : i + 1 = ⟨j+1, hj'⟩ := by
        apply Fin.ext
        exact Fin.val_add_one_of_lt (by change j < m; omega)
      simpa only [i, e] using hnext i
  have hhead : L.head? = some (v 0 1) := by
    change ((List.finRange (m+1)).flatMap block).head? = _
    rw [List.head?_flatMap, List.finRange_succ]
    simp [headB]
  have hlast : L.getLast? = some (v (Fin.last m) 2) := by
    change ((List.finRange (m+1)).flatMap block).getLast? = _
    rw [List.getLast?_flatMap, List.finRange_succ_last, List.reverse_append]
    simp [lastB]
  have hclose : ∀ x ∈ L.getLast?, ∀ y ∈ L.head?, G.Adj x y := by
    intro x hx y hy
    rw [hlast] at hx
    rw [hhead] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst x y
    have e : Fin.last m + 1 = 0 := by simp
    simpa only [e] using hnext (Fin.last m)
  have result := copy_of_cycle_list L (by omega) hd hchain hclose
  exact Eq.mp (congrArg (fun k => cycleGraph k ⊑ G) hsize) result
