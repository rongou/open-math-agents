import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1

/-! Turn cyclic vertex lists into walks, preserving their edge lists and lengths. -/

open SimpleGraph AlspachConjecture

namespace OMA.AlspachLists

variable {V : Type} {G : SimpleGraph V}

private def ringEdges (l : List V) : List (Sym2 V) :=
  (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)

private theorem makeWalk (t : List V) (a z : V)
    (adj : ∀ p ∈ (a :: t).zip (t ++ [z]), G.Adj p.1 p.2) :
    ∃ w : G.Walk a z, w.support = a :: (t ++ [z]) ∧
      w.edges = ((a :: t).zip (t ++ [z])).map (fun p => s(p.1, p.2)) := by
  induction t generalizing a with
  | nil =>
    exact ⟨.cons (adj (a,z) (by simp)) .nil, rfl, rfl⟩
  | cons b t ih =>
    have hab := adj (a,b) (by simp)
    obtain ⟨w, hs, he⟩ := ih b (fun p hp => adj p (by simpa using Or.inr hp))
    exact ⟨.cons hab w, by simp [hs], by simp [he]⟩

private theorem makeCycle (l : List V) (hlen : 3 ≤ l.length) (hn : l.Nodup)
    (ha : ∀ p ∈ l.zip (l.rotate 1), G.Adj p.1 p.2) (he : (ringEdges l).Nodup) :
    ∃ c : Cycle G, c.length = l.length ∧ c.edges = ringEdges l := by
  cases l with
  | nil => simp at hlen
  | cons a t =>
    obtain ⟨w, hs, hw⟩ := makeWalk t a a (by simpa using ha)
    have hed : w.edges = ringEdges (a :: t) := by simpa [ringEdges] using hw
    have hc : w.IsCycle := by
      rw [Walk.isCycle_def, Walk.isTrail_def]
      refine ⟨hed ▸ he, ?_, ?_⟩
      · intro hnw
        subst w
        simp at hs
      · rw [hs]
        simpa using (List.nodup_append_comm (l₁ := [a]) (l₂ := t)).mp (by simpa using hn)
    refine ⟨⟨a,w,hc⟩, ?_, hed⟩
    change w.length = _
    have := w.length_support
    simp only [hs, List.length_cons, List.length_append, List.length_nil] at this
    simp only [List.length_cons]
    omega

private theorem pack (L : List (List V))
    (good : ∀ l ∈ L, 3 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip (l.rotate 1), G.Adj p.1 p.2)
    (uniq : (L.flatMap ringEdges).Nodup) :
    ∃ C : List (Cycle G), C.map SimpleGraph.Cycle.length = L.map List.length ∧
      C.flatMap Cycle.edges = L.flatMap ringEdges := by
  induction L with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons l L ih =>
    obtain ⟨hlen,hn,ha⟩ := good l (by simp)
    have hd := List.nodup_append'.mp uniq
    obtain ⟨c,hc,he⟩ := makeCycle l hlen hn ha hd.1
    obtain ⟨C,hC,hE⟩ := ih (fun l hl => good l (List.mem_cons_of_mem _ hl)) hd.2.1
    exact ⟨c :: C, by simp [hc,hC], by simp [he,hE]⟩

private theorem countCycles [DecidableEq V] (C : List (Cycle G)) (e : Sym2 V) :
    ((C : Multiset (Cycle G)).filter (fun c => e ∈ c.edges)).card =
      (C.flatMap Cycle.edges).count e := by
  classical
  induction C with
  | nil => simp
  | cons c C ih =>
    simp at ih
    by_cases h : e ∈ c.edges
    · have hc : c.edges.count e = 1 := List.count_eq_one_of_mem c.isCycle.isTrail.edges_nodup h
      simp [h, List.count_append, hc, ih, Nat.add_comm]
    · simp [h, List.count_append, List.count_eq_zero_of_not_mem h, ih]

end OMA.AlspachLists

open OMA.AlspachLists
theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1.H2 := by
  classical
  intro n L hyp
  obtain ⟨good,uniq,cover⟩ := hyp
  let G : SimpleGraph (Fin n) :=
    { Adj := fun a b => a.val / 2 ≠ b.val / 2
      symm := ⟨fun _ _ h e => h e.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  obtain ⟨C,hlen,hed⟩ := pack (G := G) L good uniq
  refine ⟨(C : Multiset (Cycle G)), ?_, ?_⟩
  · intro e he
    rw [countCycles, hed]
    apply List.count_eq_one_of_mem uniq
    induction e using Sym2.inductionOn with
    | _ a b => exact cover a b (G.mem_edgeFinset.mp he)
  · exact congrArg (fun xs : List ℕ => (xs : Multiset ℕ)) hlen
