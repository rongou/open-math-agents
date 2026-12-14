import OMAReductions.R_mo_251558_R1_H2_R1_H2_R1
import Mathlib

-- Step mo-251558.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-251558.R1.H2.R1.H2.R1
-- Credit: @YevhenDiachenko0

/-!
# Short reroutes (step `mo-251558.R1.H2.R1.H2.R1.H1`)

Write `v_j` for `P.getVert j`. Two local changes of the path `P` give a longer `s`-`t` path.

* `case1`: an outside vertex `o` adjacent to `v_i` and `v_(i+1)` is inserted between them:
  `P.take i`, then `o`, then `P.drop (i + 1)`. The support is `P.support` with `o` inserted,
  and the length grows by one.
* `case2`: with `a < y < x < z` and outside vertices `o1 ≠ o2`, `o1 ~ v_a, v_x` and
  `o2 ~ v_y, v_z`, the walk `v_0 .. v_a, o1, v_x, v_(x-1), .. v_y, o2, v_z .. v_end` is a path:
  its vertices of `P` form the sublist `take (a+1) ++ (segment y..x) ++ drop z` of `P.support`
  (with the middle segment reversed), and `o1`, `o2` are new and distinct. Its length is
  `P.length + 4 - (y - a) - (z - x)`, which is larger when at most one vertex is skipped.

Neither case uses connectedness, the degree condition or the bipartite condition.
-/

namespace OMA.ShortReroute_mo_251558

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem case1 {s t : V} (P : G.Walk s t) (hP : P.IsPath) (i : ℕ) (o : V)
    (hi : i < P.length) (ho : o ∉ P.support) (h1 : G.Adj (P.getVert i) o)
    (h2 : G.Adj o (P.getVert (i + 1))) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  refine ⟨(P.take i).append (Walk.cons h1 (Walk.cons h2 (P.drop (i + 1)))), ?_, ?_⟩
  · rw [Walk.isPath_def]
    have hL := hP.support_nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons,
      Walk.support_take, Walk.drop_support_eq_support_drop_min, min_eq_left (by omega)]
    rw [← List.take_append_drop (i + 1) P.support] at hL ho
    rw [List.nodup_append] at hL ⊢
    simp only [List.mem_append, not_or] at ho
    refine ⟨hL.1, List.nodup_cons.2 ⟨ho.2, hL.2.1⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · rintro rfl; exact ho.1 ha
    · exact hL.2.2 a ha b hb
  · simp only [Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
    omega

theorem case2 {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (a y x z : ℕ) (o1 o2 : V) (hay : a < y) (hyx : y < x) (hxz : x < z) (hz : z ≤ P.length)
    (hgap : (y - a - 1) + (z - x - 1) ≤ 1) (ho1 : o1 ∉ P.support) (ho2 : o2 ∉ P.support)
    (h12 : o1 ≠ o2) (ha1 : G.Adj (P.getVert a) o1) (h1x : G.Adj o1 (P.getVert x))
    (hy2 : G.Adj (P.getVert y) o2) (h2z : G.Adj o2 (P.getVert z)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have hend : (P.drop y).getVert (x - y) = P.getVert x := by
    rw [Walk.drop_getVert]; congr 1; omega
  let seg : G.Walk (P.getVert y) (P.getVert x) := ((P.drop y).take (x - y)).copy rfl hend
  have hseglen : seg.length = x - y := by
    simp only [seg, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega
  refine ⟨(P.take a).append (Walk.cons ha1 (Walk.cons h1x (seg.reverse.append
    (Walk.cons hy2 (Walk.cons h2z (P.drop z)))))), ?_, ?_⟩
  · rw [Walk.isPath_def]
    have hL := hP.support_nodup
    have hlen : P.support.length = P.length + 1 := Walk.length_support P
    have hseg : seg.support = (P.support.drop y).take (x - y + 1) := by
      simp only [seg, Walk.support_copy, Walk.support_take, Walk.drop_support_eq_support_drop_min]
      rw [min_eq_left (by omega)]
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons,
      Walk.support_append, Walk.support_reverse, hseg, Walk.support_cons, Walk.support_cons,
      List.tail_cons, Walk.support_take, Walk.drop_support_eq_support_drop_min, min_eq_left hz]
    set L := P.support with hLdef
    set A := L.take (a + 1)
    set M := (L.drop y).take (x - y + 1)
    set D := L.drop z
    have hsub : List.Sublist (A ++ (M ++ D)) L := by
      have e1 : L = A ++ L.drop (a + 1) := (List.take_append_drop _ _).symm
      have e2 : L.drop y = M ++ L.drop (x + 1) := by
        rw [← List.take_append_drop (x - y + 1) (L.drop y), List.drop_drop]
        congr 2; omega
      have s1 : List.Sublist (L.drop y) (L.drop (a + 1)) := List.drop_sublist_drop_left _ (by omega)
      have s2 : List.Sublist D (L.drop (x + 1)) := List.drop_sublist_drop_left _ (by omega)
      have s3 : List.Sublist (M ++ D) (L.drop (a + 1)) := by
        refine List.Sublist.trans ?_ s1
        rw [e2]
        exact List.Sublist.append_left s2 M
      conv_rhs => rw [e1]
      exact List.Sublist.append_left s3 A
    have hN : (A ++ (M ++ D)).Nodup := hsub.nodup hL
    have hmem : ∀ v, v ∈ A ++ (M ++ D) → v ∈ L := fun v hv => hsub.subset hv
    simp only [List.mem_append] at hmem
    have o1A : o1 ∉ A := fun h => ho1 (hmem _ (Or.inl h))
    have o1M : o1 ∉ M := fun h => ho1 (hmem _ (Or.inr (Or.inl h)))
    have o1D : o1 ∉ D := fun h => ho1 (hmem _ (Or.inr (Or.inr h)))
    have o2A : o2 ∉ A := fun h => ho2 (hmem _ (Or.inl h))
    have o2M : o2 ∉ M := fun h => ho2 (hmem _ (Or.inr (Or.inl h)))
    have o2D : o2 ∉ D := fun h => ho2 (hmem _ (Or.inr (Or.inr h)))
    simp only [List.nodup_append, List.nodup_cons, List.nodup_reverse, List.mem_append,
      List.mem_cons, List.mem_reverse] at hN ⊢
    clear_value A M D
    clear hmem hsub hseg
    obtain ⟨hA, ⟨hM, hD, hMD⟩, hAMD⟩ := hN
    refine ⟨hA, ⟨?_, hM, ⟨o2D, hD⟩, ?_⟩, ?_⟩
    · rintro (h | h | h)
      · exact o1M h
      · exact h12 h
      · exact o1D h
    · rintro u hu v (rfl | hv)
      · rintro rfl; exact o2M hu
      · exact hMD u hu v hv
    · rintro u hu v (rfl | hv | rfl | hv)
      · rintro rfl; exact o1A hu
      · exact hAMD u hu v (Or.inl hv)
      · rintro rfl; exact o2A hu
      · exact hAMD u hu v (Or.inr hv)
  · simp only [Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length,
      Walk.length_reverse, hseglen]
    omega

end OMA.ShortReroute_mo_251558

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ s t P _ _ hP _ hR
  rcases hR with ⟨i, o, hi, ho, h1, h2⟩ | ⟨a, y, x, z, o1, o2, hay, hyx, hxz, hz, hgap, ho1, ho2, h12,
      ha1, h1x, hy2, h2z⟩
  · exact OMA.ShortReroute_mo_251558.case1 P hP i o hi ho h1 h2
  · exact OMA.ShortReroute_mo_251558.case2 P hP a y x z o1 o2 hay hyx hxz hz hgap ho1 ho2 h12
      ha1 h1x hy2 h2z
