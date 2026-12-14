import FormalConjectures.Wikipedia.MeynielConjecture

/-! A finite tree has cop number 1: a single cop marches along the unique rooted path to the robber. -/

open SimpleGraph

theorem OMA.solution : type_of% @MeynielConjecture.meyniel_conjecture.variants.tree := by
  classical
  intro V _ instN G hc ha
  obtain ⟨c0⟩ := instN
  choose P hP using fun v => (hc c0 v).exists_isPath
  have uniq {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath) : p = q :=
    congrArg Subtype.val ((ha.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)
  let B := Finset.univ.sup fun x => (P x).length
  have hwins : ∀ n c r, c ∈ (P r).support → B ≤ n + (P c).length →
      MeynielConjecture.CopsCatchWithin G 1 n (fun _ => c) r := by
    intro n; induction n with
    | zero =>
      intro c r hmem hn
      have hB : (P r).length ≤ B := Finset.le_sup (f := fun x => (P x).length) (Finset.mem_univ r)
      have hdrop : ((P r).dropUntil c hmem).length = 0 := by
        have := congrArg Walk.length ((P r).take_spec hmem)
        rw [Walk.length_append, uniq _ (P c) ((hP r).takeUntil hmem) (hP c)] at this; omega
      exact ⟨0, Walk.eq_of_length_eq_zero hdrop⟩
    | succ n ih =>
      intro c r hmem hn
      by_cases hcr : c = r; · exact .inl ⟨0, hcr⟩
      have hspec := (P r).take_spec hmem
      have hp1 : (P r).takeUntil c hmem = P c := uniq _ _ ((hP r).takeUntil hmem) (hP c)
      cases hq : (P r).dropUntil c hmem with
      | nil => exact absurd rfl hcr
      | @cons _ c' _ hadj q =>
        have hc'P : P c' = (P c).concat hadj := uniq _ _ (hP c') ((hP c).concat (fun hm => by
          have hnd := (hP r).support_nodup
          rw [← hspec, hp1, hq, Walk.support_append] at hnd
          exact (List.nodup_append.1 hnd).2.2 c' hm c' (by simpa using Walk.start_mem_support q) rfl) hadj)
        have hc'mem : c' ∈ (P r).support := by
          rw [← hspec]; exact (Walk.mem_support_append_iff _ _).2 (.inr (by rw [hq]; simp))
        refine .inr ⟨fun _ => c', fun _ => .inr hadj, ?_⟩
        by_cases hc'r : c' = r; · exact .inl ⟨0, hc'r⟩
        refine .inr fun r' hs => ih c' r' ?_ (by rw [hc'P, Walk.length_concat]; omega)
        rcases hs with rfl | hrr; · exact hc'mem
        by_cases hr' : r' ∈ (P r).support
        · have heq : (P r).dropUntil r' hr' = Walk.cons hrr.symm .nil :=
            uniq _ _ ((hP r).dropUntil hr') (Walk.IsPath.cons Walk.IsPath.nil (by simp [hrr.ne.symm]))
          have hsup := congrArg Walk.support ((P r).take_spec hr')
          rw [Walk.support_append, heq, uniq ((P r).takeUntil r' hr') (P r') ((hP r).takeUntil hr') (hP r')] at hsup
          simp [← hsup, hc'r] at hc'mem; exact hc'mem
        · rw [uniq (P r') ((P r).concat hrr) (hP r') ((hP r).concat hr' hrr), Walk.support_concat]
          simp [hc'mem]
  have : Nonempty V := ⟨c0⟩
  exact le_antisymm (Nat.sInf_le ⟨fun _ => c0, fun r => ⟨B, hwins B c0 r (Walk.start_mem_support _) (Nat.le_add_right _ _)⟩⟩)
    (MeynielConjecture.one_le_copNumber G)

-- recheck
