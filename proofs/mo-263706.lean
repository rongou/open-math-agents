import OMAStatements.S_mo_263706
import Mathlib

/-! Credit: @gearashi. We use the sixteen-vertex graph from the incumbent
proof. A depth-limited search with visited vertices characterizes closed
walks with distinct vertices after the start, and certifies all three lengths. -/

open SimpleGraph
private abbrev V := Fin 16

private def adjList : V → List V := ![
  [1,15,3],
  [2,0,4],
  [3,1,5],
  [4,2,0],
  [5,3,1],
  [6,4,2],
  [7,5,14],
  [8,6,15],
  [9,7,11],
  [10,8,12],
  [11,9,13],
  [12,10,8],
  [13,11,9],
  [14,12,10],
  [15,13,6],
  [0,14,7]]

private def G : SimpleGraph V where
  Adj x y := y ∈ adjList x
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def seek (t : V) : ℕ → V → List V → Bool
  | 0,x,_ => decide (x=t)
  | d+1,x,used => (adjList x).any fun y => decide (y ∉ used) && seek t d y (y::used)

private theorem spec (t : V) (d : ℕ) (x : V) (used : List V) :
    seek t d x used = true ↔ ∃ p : G.Walk x t, p.length = d ∧
      p.support.tail.Nodup ∧ ∀ y ∈ p.support.tail, y ∉ used := by
  induction d generalizing x used with
  | zero =>
    simp only [seek,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨.nil,by simp⟩
    · rintro ⟨p,h,_,_⟩
      cases p <;> simp_all
  | succ d ih =>
    simp only [seek,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨y,xy,fresh,next⟩
      obtain ⟨p,len,nd,dis⟩ := (ih y (y::used)).1 next
      have edge : G.Adj x y := xy
      refine ⟨.cons edge p,by simp [len],?_,?_⟩
      · change p.support.Nodup
        rw [← p.cons_tail_support,List.nodup_cons]
        exact ⟨fun h => dis y h (by simp),nd⟩
      · change ∀ z ∈ p.support, z ∉ used
        rw [← p.cons_tail_support]
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact fresh
        · exact fun h => dis z mem (List.mem_cons_of_mem _ h)
    · rintro ⟨p,len,nd,dis⟩
      cases p with
      | nil => simp at len
      | @cons a b c ab p =>
        change p.support.Nodup at nd
        change ∀ z ∈ p.support, z ∉ used at dis
        have full : (b::p.support.tail).Nodup := by simpa only [p.cons_tail_support] using nd
        have avoid : ∀ z ∈ b::p.support.tail, z ∉ used := by simpa only [p.cons_tail_support] using dis
        refine ⟨b,ab,avoid b (by simp),(ih b (b::used)).2 ⟨p,by simpa using len,(List.nodup_cons.mp full).2,?_⟩⟩
        intro z hz
        simpa using And.intro (fun e : z=b => (List.nodup_cons.mp full).1 (e ▸ hz))
          (avoid z (List.mem_cons_of_mem _ hz))

private theorem closed (v : V) (d : ℕ) (hd : 3 ≤ d) (h : seek v d v [] = true) :
    ∃ p : G.Walk v v, p.IsCycle ∧ p.length = d := by
  obtain ⟨p,len,nd,_⟩ := (spec ..).1 h
  refine ⟨p,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,len ▸ hd⟩,len⟩
  cases p with
  | nil => simp
  | cons a q => simpa using (Walk.IsPath.mk' (p := q) nd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem absent : seek 0 15 0 [] = false ∧ seek 1 15 1 [] = false := by decide

theorem OMA.solution : type_of% @OMA.S_mo_263706.main := by
  refine ⟨16,G,?_,?_,?_,?_⟩
  · have deg : ∀ v : V, (adjList v).toFinset.card = 3 := by decide
    intro v
    rw [show G.neighborSet v = ((adjList v).toFinset : Set V) by ext; simp [G],Set.ncard_coe_finset]
    exact deg v
  · intro _
    obtain ⟨p,cycle,len⟩ := closed 0 16 (by decide) (by decide)
    exact ⟨0,p,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨cycle,by simpa using len⟩⟩
  · intro v p cycle len
    have exclude (w : V) (hw : w ∈ p.support) (no : seek w 15 w [] = false) : False := by
      have yes := (spec w 15 w []).2 ⟨p.rotate w hw,by simpa using len,
        (cycle.rotate hw).support_nodup,by simp⟩
      simp [no] at yes
    by_cases h0 : (0 : V) ∈ p.support
    · exact exclude 0 h0 absent.1
    by_cases h1 : (1 : V) ∈ p.support
    · exact exclude 1 h1 absent.2
    let remaining := (Finset.univ.erase (0 : V)).erase 1
    have sub : p.support.tail.toFinset ⊆ remaining := by
      intro z hz
      have hz' := List.mem_of_mem_tail (List.mem_toFinset.mp hz)
      exact Finset.mem_erase.mpr ⟨fun e => h1 (e ▸ hz'),Finset.mem_erase.mpr ⟨fun e => h0 (e ▸ hz'),Finset.mem_univ _⟩⟩
    have h := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup cycle.support_nodup,List.length_tail,p.length_support,len,
      show remaining.card = 14 by decide] at h
    contradiction
  · rintro ⟨c⟩
    obtain ⟨p,_,len⟩ := closed 0 7 (by decide) (by decide)
    let coloring : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
    have h := (coloring.even_length_iff_congr p).2 Iff.rfl
    rw [len] at h
    exact (by decide : ¬ Even 7) h
