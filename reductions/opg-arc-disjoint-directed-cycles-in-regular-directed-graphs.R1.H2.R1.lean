import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1

/-!
A linear order of a regular digraph has at least the triangular number of
backward arcs. Equality determines the circulant with steps 1 through k:
forward arcs follow from saturated predecessor counts, and backward arcs
follow from saturated successor counts.

In the circulant, start with the digons of order k + 1. Inserting a new
vertex lengthens each cycle's closing gap or splits its closing arc through
the new vertex. A closing gap that is split has length k, so either end
determines the other and no two new arcs collide. The remaining cases have
strictly more backward arcs in every order and differ by whether any arcs
are reciprocal.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1

open Finset

lemma first_lt_last {n k : ℕ} (C : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < n) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        n + A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }) : (C.1.2 0) < (C.1.2 (Fin.last (C.1.1+1))) :=
  C.2.1 (by simp [Fin.lt_def])

lemma arcs_below {n k : ℕ} (C : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < n) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        n + A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }) {e : ℕ × ℕ}
    (h : e ∈ ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
      ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)})) : e.1 < n ∧ e.2 < n := by
  rcases h with ⟨i,rfl⟩ | h
  · exact ⟨C.2.2.1 _,C.2.2.1 _⟩
  · simp only [Set.mem_singleton_iff] at h
    subst e
    exact ⟨C.2.2.1 _,C.2.2.1 _⟩

/-- A tight closing arc is bisected through the new largest vertex. -/
lemma exists_split {n k : ℕ} (C : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < n) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        n + A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k })
    (h : n+(C.1.2 0) = (C.1.2 (Fin.last (C.1.1+1)))+k) :
    ∃ D : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < (n+1)) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        (n+1)+A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }, ((Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ))
          ∪ {(D.1.2 (Fin.last (D.1.1+1)),D.1.2 0)}) = (Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
          ∪ {((C.1.2 (Fin.last (C.1.1+1))),n),(n,(C.1.2 0))} := by
  let D : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < (n+1)) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        (n+1)+A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k } := by
    refine ⟨⟨(C.1.1)+1,Fin.snoc (α := fun _ => ℕ) (C.1.2) n⟩, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun a => ?_) i
      · intro ht
        have hb := Fin.le_last j
        exact (not_lt_of_ge hb ht).elim
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro _
          simpa only [Fin.snoc_castSucc,Fin.snoc_last] using C.2.2.1 a
        · intro ht
          simpa only [Fin.snoc_castSucc] using C.2.1 (Fin.castSucc_lt_castSucc_iff.mp ht)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simpa only [Fin.snoc_castSucc] using (C.2.2.1 j).trans (Nat.lt_succ_self _)
    · dsimp only
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc]
        exact Nat.le.intro h
      · rw [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.snoc_castSucc]
        exact C.2.2.2.1 j
    · dsimp only
      rw [Fin.snoc_apply_zero,Fin.snoc_last]
      have hlast : (C.1.2 (Fin.last (C.1.1+1))) < n := C.2.2.1 _
      change n+1+(C.1.2 0) ≤ n+k
      omega

  refine ⟨D,?_⟩
  have hf : (Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ)) = (Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
    ∪ {((C.1.2 (Fin.last (C.1.1+1))),n)} := by
    ext e
    constructor
    · rintro ⟨i,rfl⟩
      change Fin ((C.1.1)+2) at i
      refine Fin.lastCases ?_ (fun j : Fin ((C.1.1)+1) => ?_) i
      · right
        simp [D,Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc]
      · left
        refine ⟨j,?_⟩
        change ((C.1.2) j.castSucc,(C.1.2) j.succ) =
          (Fin.snoc (α := fun _ => ℕ) (C.1.2) n j.castSucc.castSucc,Fin.snoc (α := fun _ => ℕ) (C.1.2) n j.castSucc.succ)
        rw [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_castSucc]
    · rintro (⟨i,rfl⟩ | hpair)
      · refine ⟨i.castSucc,?_⟩
        change (Fin.snoc (α := fun _ => ℕ) (C.1.2) n i.castSucc.castSucc,Fin.snoc (α := fun _ => ℕ) (C.1.2) n i.castSucc.succ) =
          ((C.1.2) i.castSucc,(C.1.2) i.succ)
        rw [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_castSucc]
      · rw [Set.mem_singleton_iff] at hpair
        subst e
        refine ⟨Fin.last ((C.1.1)+1),?_⟩
        simp [D,Fin.succ_last]
  change (Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ))
    ∪ {((D.1.2 (Fin.last (D.1.1+1))),(D.1.2 0))} = _
  rw [hf,Set.union_assoc]
  have hfirst : (D.1.2 0) = (C.1.2 0) := by
    change Fin.snoc (α := fun _ => ℕ) (C.1.2) n (0 : Fin ((C.1.1)+3)) = (C.1.2) 0
    exact Fin.snoc_castSucc (α := fun _ => ℕ) n (C.1.2) (0 : Fin ((C.1.1)+2))
  have hlast : (D.1.2 (Fin.last (D.1.1+1))) = n := by
    change Fin.snoc (α := fun _ => ℕ) (C.1.2) n (Fin.last ((C.1.1)+2)) = n
    exact Fin.snoc_last (α := fun _ => ℕ) n (C.1.2)
  rw [hfirst,hlast]
  ext e
  simp
  tauto

lemma split_preserves_disjoint {n k : ℕ}
    {C D : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < n) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        n + A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }}
    (hCD : Disjoint ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
      ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)})
      ((Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ))
      ∪ {(D.1.2 (Fin.last (D.1.1+1)),D.1.2 0)})) (hC : n+(C.1.2 0) = (C.1.2 (Fin.last (C.1.1+1)))+k)
    (hD : n+(D.1.2 0) = (D.1.2 (Fin.last (D.1.1+1)))+k) :
    Disjoint ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
      ∪ {((C.1.2 (Fin.last (C.1.1+1))),n),(n,(C.1.2 0))})
      ((Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ))
        ∪ {((D.1.2 (Fin.last (D.1.1+1))),n),(n,(D.1.2 0))}) := by
  refine Set.disjoint_left.mpr ?_
  intro e he hf
  have hClo : (C.1.2 0) < n := C.2.2.1 _
  have hChi : (C.1.2 (Fin.last (C.1.1+1))) < n := C.2.2.1 _
  have hDlo : (D.1.2 0) < n := D.2.2.1 _
  have hDhi : (D.1.2 (Fin.last (D.1.1+1))) < n := D.2.2.1 _
  rcases he with he | he <;> rcases hf with hf | hf
  · exact Set.disjoint_left.mp hCD (Or.inl he) (Or.inl hf)
  · have hlt := arcs_below C (Or.inl he)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> omega
  · have hlt := arcs_below D (Or.inl hf)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> omega
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he hf
    rcases he with rfl | rfl <;> rcases hf with he | he
    · have hp := congrArg Prod.fst he
      dsimp at hp
      have hq : (C.1.2 0) = (D.1.2 0) := by omega
      exact Set.disjoint_left.mp hCD (show ((C.1.2 (Fin.last (C.1.1+1))),(C.1.2 0)) ∈ ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
        ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)}) from Or.inr rfl) (Or.inr (by rw [hp,hq]; rfl))
    · have hp := congrArg Prod.fst he
      dsimp at hp
      omega
    · have hp := congrArg Prod.fst he
      dsimp at hp
      omega
    · have hp := congrArg Prod.snd he
      dsimp at hp
      have hq : (C.1.2 (Fin.last (C.1.1+1))) = (D.1.2 (Fin.last (D.1.1+1))) := by omega
      exact Set.disjoint_left.mp hCD (show ((C.1.2 (Fin.last (C.1.1+1))),(C.1.2 0)) ∈ ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
        ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)}) from Or.inr rfl) (Or.inr (by rw [hp,hq]; rfl))

lemma exists_extension {n k : ℕ} (C : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < n) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        n + A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }) :
    ∃ D : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < (n+1)) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        (n+1)+A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k },
      ((Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ))
        ∪ {(D.1.2 (Fin.last (D.1.1+1)),D.1.2 0)}) = if n+(C.1.2 0) = (C.1.2 (Fin.last (C.1.1+1)))+k then (Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
        ∪ {((C.1.2 (Fin.last (C.1.1+1))),n),(n,(C.1.2 0))} else ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
        ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)}) := by
  by_cases h : n+(C.1.2 0) = (C.1.2 (Fin.last (C.1.1+1)))+k
  · rw [if_pos h]
    exact exists_split C h
  · rw [if_neg h]
    have hb := C.2.2.2.2
    have h' : n+1+(C.1.2 0) ≤ (C.1.2 (Fin.last (C.1.1+1)))+k := by omega
    let D : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < (n+1)) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        (n+1)+A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k } :=
      ⟨C.1,C.2.1,fun i => (C.2.2.1 i).trans (Nat.lt_succ_self _),C.2.2.2.1,h'⟩
    exact ⟨D,rfl⟩

lemma extensions_disjoint {n k : ℕ} {C D : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < n) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        n + A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }} {C' D' : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < (n+1)) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        (n+1)+A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }}
    (hCD : Disjoint ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
      ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)})
      ((Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ))
      ∪ {(D.1.2 (Fin.last (D.1.1+1)),D.1.2 0)}))
    (hC : ((Set.range fun ix : Fin ((C').1.1+1) => ((C').1.2 ix.castSucc,(C').1.2 ix.succ))
      ∪ {((C').1.2 (Fin.last ((C').1.1+1)),(C').1.2 0)}) = if n+(C.1.2 0) = (C.1.2 (Fin.last (C.1.1+1)))+k then (Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
      ∪ {((C.1.2 (Fin.last (C.1.1+1))),n),(n,(C.1.2 0))} else ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
      ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)}))
    (hD : ((Set.range fun ix : Fin ((D').1.1+1) => ((D').1.2 ix.castSucc,(D').1.2 ix.succ))
      ∪ {((D').1.2 (Fin.last ((D').1.1+1)),(D').1.2 0)}) = if n+(D.1.2 0) = (D.1.2 (Fin.last (D.1.1+1)))+k then (Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ))
      ∪ {((D.1.2 (Fin.last (D.1.1+1))),n),(n,(D.1.2 0))} else ((Set.range fun ix : Fin (D.1.1+1) => (D.1.2 ix.castSucc,D.1.2 ix.succ))
      ∪ {(D.1.2 (Fin.last (D.1.1+1)),D.1.2 0)})) :
    Disjoint ((Set.range fun ix : Fin ((C').1.1+1) => ((C').1.2 ix.castSucc,(C').1.2 ix.succ))
      ∪ {((C').1.2 (Fin.last ((C').1.1+1)),(C').1.2 0)})
      ((Set.range fun ix : Fin ((D').1.1+1) => ((D').1.2 ix.castSucc,(D').1.2 ix.succ))
      ∪ {((D').1.2 (Fin.last ((D').1.1+1)),(D').1.2 0)}) := by
  rw [hC,hD]
  split_ifs with hC hD
  · exact split_preserves_disjoint hCD hC hD
  · apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx
    · exact Set.disjoint_left.mp hCD (Or.inl hx) hy
    · have hb := arcs_below D hy
      rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> omega
  · apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hy with hy | hy
    · exact Set.disjoint_left.mp hCD hx (Or.inl hy)
    · have hb := arcs_below C hx
      rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> omega
  · exact hCD
lemma exists_pair_cycle {k : ℕ} (i j : Fin (k+1)) (h : i < j) :
    ∃ C : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < (k+1)) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        (k+1)+A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }, ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
          ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)}) = {(i.val,j.val),(j.val,i.val)} := by
  let C : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < (k+1)) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        (k+1)+A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k } := by
    refine ⟨⟨0,![i.val,j.val]⟩, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      change Fin 2 at a b
      have ha := a.isLt
      have hb := b.isLt
      change a.val < b.val at hab
      have ha' : a = 0 := Fin.ext (by change a.val = 0; omega)
      have hb' : b = 1 := Fin.ext (by change b.val = 1; omega)
      rw [ha',hb']
      exact h
    · intro a
      fin_cases a
      · exact i.isLt
      · exact j.isLt
    · intro a
      fin_cases a
      have hj := j.isLt
      change j.val ≤ i.val+k
      omega
    ·
      change k+1+i.val ≤ j.val+k
      have hh : i.val < j.val := h
      omega

  refine ⟨C,?_⟩
  have hf : (Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ)) = {(i.val,j.val)} := by
    ext e
    constructor
    · rintro ⟨a,rfl⟩
      change Fin 1 at a
      fin_cases a
      rfl
    · intro he
      rw [Set.mem_singleton_iff] at he
      subst e
      exact ⟨0,rfl⟩
  change (Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
    ∪ {((C.1.2 (Fin.last (C.1.1+1))),(C.1.2 0))} = _
  rw [hf]
  have he : ((C.1.2 (Fin.last (C.1.1+1))),(C.1.2 0)) = (j.val,i.val) := rfl
  rw [he]
  ext x
  simp [or_comm]

lemma packed_orders (n k : ℕ) (hk : k+1 ≤ n) :
    ∃ Cs : Fin ((k+1).choose 2) → { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < n) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        n + A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k },
      ∀ i j, i ≠ j → Disjoint ((Set.range fun ix : Fin ((Cs i).1.1+1) => ((Cs i).1.2 ix.castSucc,(Cs i).1.2 ix.succ))
        ∪ {((Cs i).1.2 (Fin.last ((Cs i).1.1+1)),(Cs i).1.2 0)})
        ((Set.range fun ix : Fin ((Cs j).1.1+1) => ((Cs j).1.2 ix.castSucc,(Cs j).1.2 ix.succ))
        ∪ {((Cs j).1.2 (Fin.last ((Cs j).1.1+1)),(Cs j).1.2 0)}) := by
  classical
  induction n, hk using Nat.le_induction with
  | base =>
    let B := Finset.univ.filter (fun e : Fin (k+1) × Fin (k+1) => e.1 < e.2)
    have hcard : Fintype.card B = (k+1).choose 2 := by
      rw [Fintype.card_coe]
      simpa [B] using (Fintype.card_product_filter_lt (α := Fin (k+1)))
    let equ : Fin ((k+1).choose 2) ≃ B := (Fintype.equivFinOfCardEq hcard).symm
    have hpair (i : Fin ((k+1).choose 2)) :
        ∃ C : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < (k+1)) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        (k+1)+A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }, ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
          ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)}) =
          {((equ i).val.1.val,(equ i).val.2.val),((equ i).val.2.val,(equ i).val.1.val)} :=
      exists_pair_cycle (equ i).val.1 (equ i).val.2 (mem_filter.mp (equ i).property).2
    choose C hC using hpair
    refine ⟨C,?_⟩
    intro i j hij
    rw [hC i,hC j]
    apply Set.disjoint_left.mpr
    intro e hi hj
    have hltI := (mem_filter.mp (equ i).property).2
    have hltJ := (mem_filter.mp (equ j).property).2
    change (equ i).val.1.val < (equ i).val.2.val at hltI
    change (equ j).val.1.val < (equ j).val.2.val at hltJ
    have heq : (equ i).val = (equ j).val := by
      rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with h | h
      · exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        omega
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        omega
      · exact Prod.ext (Fin.ext (congrArg Prod.snd h)) (Fin.ext (congrArg Prod.fst h))
    exact hij (equ.injective (Subtype.ext heq))
  | succ n hn ih =>
    obtain ⟨Cs,hCs⟩ := ih
    choose D hD using fun i => exists_extension (Cs i)
    exact ⟨D,fun i j hij => extensions_disjoint (hCs i j hij) (hD i) (hD j)⟩


open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs


lemma toWitness {n k : ℕ} (C : { A : (Σ r : ℕ, Fin (r+2) → ℕ) //
      StrictMono A.2 ∧ (∀ i, A.2 i < n) ∧
        (∀ i : Fin (A.1+1), A.2 i.succ ≤ A.2 i.castSucc + k) ∧
        n + A.2 0 ≤ A.2 (Fin.last (A.1+1)) + k }) :
    IsDirectedCycle ((Digraph.mk (fun (u v : Fin n) =>
    (u < v ∧ v.val ≤ u.val + k) ∨ (v < u ∧ n + v.val ≤ u.val + k)))) (fun i => (⟨(C.1.2) i,C.2.2.1 i⟩ : Fin n)) ∧
      ∀ i : Fin ((C.1.1)+2), ((C.1.2) i,(C.1.2) (finRotate _ i)) ∈ ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
        ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)}) := by
  let c (i : Fin ((C.1.1)+2)) : Fin n := ⟨(C.1.2) i,C.2.2.1 i⟩
  have hBoth (i : Fin ((C.1.1)+2)) :
      ((Digraph.mk (fun (u v : Fin n) =>
    (u < v ∧ v.val ≤ u.val + k) ∨ (v < u ∧ n + v.val ≤ u.val + k)))).Adj (c i) (c (finRotate _ i)) ∧
      ((C.1.2) i,(C.1.2) (finRotate _ i)) ∈ ((Set.range fun ix : Fin (C.1.1+1) => (C.1.2 ix.castSucc,C.1.2 ix.succ))
        ∪ {(C.1.2 (Fin.last (C.1.1+1)),C.1.2 0)}) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [finRotate_last]
      exact ⟨Or.inr ⟨first_lt_last C,C.2.2.2.2⟩,Or.inr rfl⟩
    · have hrot : finRotate ((C.1.1)+2) j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [hrot]
      have hlt : j.castSucc < j.succ := by simp [Fin.lt_def]
      exact ⟨Or.inl ⟨C.2.1 hlt,C.2.2.2.1 j⟩,Or.inl ⟨j,rfl⟩⟩
  refine ⟨⟨by omega, ?_, fun i => (hBoth i).1⟩,fun i => (hBoth i).2⟩
  intro i j hij
  exact C.2.1.injective (congrArg Fin.val hij)

/-- The step-1-through-k circulant has a packing of the conjectured size for
all permitted orders. -/
theorem circulant_packing (n k : ℕ) (hn : k+1 ≤ n) :
    ∃ (len : Fin ((k+1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → Fin n),
      (∀ j, IsDirectedCycle ((Digraph.mk (fun (u v : Fin n) =>
    (u < v ∧ v.val ≤ u.val + k) ∨ (v < u ∧ n + v.val ≤ u.val + k)))) (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  obtain ⟨C,hC⟩ := packed_orders n k hn
  let l (i : Fin ((k+1).choose 2)) := ((C i).1.1)+2
  let c (i : Fin ((k+1).choose 2)) (j : Fin (l i)) : Fin n :=
    ⟨((C i).1.2) j,(C i).2.2.1 j⟩
  refine ⟨l,c,fun i => (toWitness (C i)).1, ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e he hf
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := hf
  have hh : ∀ x : ℕ × ℕ, x ∈ ((Set.range fun ix : Fin ((C i).1.1+1) => ((C i).1.2 ix.castSucc,(C i).1.2 ix.succ))
    ∪ {((C i).1.2 (Fin.last ((C i).1.1+1)),(C i).1.2 0)}) → x ∈ ((Set.range fun ix : Fin ((C j).1.1+1) => ((C j).1.2 ix.castSucc,(C j).1.2 ix.succ))
    ∪ {((C j).1.2 (Fin.last ((C j).1.1+1)),(C j).1.2 0)}) → False :=
    fun x hx hy => Set.disjoint_left.mp (hC i j hij) hx hy
  apply hh (e.1.val,e.2.val)
  · rw [← ha]
    exact (toWitness (C i)).2 a
  · rw [← hb]
    exact (toWitness (C j)).2 b


/-- The positions in a half-open interval of vertex indices. -/
lemma card_window {n a b : ℕ} (hb : b ≤ n) :
    (univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b)).card = b-a := by
  rw [← Nat.card_Ico]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_Ico.mpr (mem_filter.mp hi).2
  · intro i _ j _ h
    exact Fin.ext h
  · intro x hx
    have hx' := Finset.mem_Ico.mp hx
    exact ⟨⟨x,hx'.2.trans_le hb⟩,mem_filter.mpr ⟨mem_univ _,hx'⟩,rfl⟩

lemma sum_triangular_tail (n k : ℕ) (hn : k+1 ≤ n) :
    (∑ j : Fin n, (k-j.val)) = (k+1).choose 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => k-j) hn
  have hz : (∑ j ∈ Finset.Ico (k+1) n, (k-j)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have h := (Finset.mem_Ico.mp hi).1
    omega
  rw [hz,add_zero] at hsplit
  rw [← hsplit]
  simpa [Nat.choose_two_right,Finset.sum_range_id] using
    (Finset.sum_range_reflect (fun j : ℕ => j) (k+1))

set_option maxHeartbeats 1200000 in
/-- Equality in the elementary lower bound on backward arcs forces the
step-1-through-k circulant. -/
theorem eq_circulant_of_min_backward {n k : ℕ} (hn : k+1 ≤ n)
    (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v)
    (hin : ∀ v, (univ.filter (fun u => G.Adj u v)).card = k)
    (hout : ∀ v, (univ.filter (fun u => G.Adj v u)).card = k)
    (hcount : (∑ v : Fin n, (univ.filter (fun u => v < u ∧ G.Adj u v)).card) ≤
        (k+1).choose 2) :
    G = (Digraph.mk (fun (u v : Fin n) =>
    (u < v ∧ v.val ≤ u.val + k) ∨ (v < u ∧ n + v.val ≤ u.val + k))) := by
  classical
  let F (v : Fin n) := univ.filter (fun u => u < v ∧ G.Adj u v)
  let B (v : Fin n) := univ.filter (fun u => v < u ∧ G.Adj u v)
  have hdecomp (v : Fin n) : (F v).card + (B v).card = k := by
    have hd : Disjoint (F v) (B v) := disjoint_left.mpr (fun u hu hbu =>
      (lt_asymm (mem_filter.mp hu).2.1 (mem_filter.mp hbu).2.1))
    have hu : F v ∪ B v = univ.filter (fun u => G.Adj u v) := by
      ext u
      simp only [F,B,mem_union,mem_filter,mem_univ,true_and]
      constructor
      · tauto
      · intro h
        rcases lt_trichotomy u v with hlt | heq | hgt
        · exact Or.inl ⟨hlt,h⟩
        · exact (hloop v (heq ▸ h)).elim
        · exact Or.inr ⟨hgt,h⟩
    rw [← card_union_of_disjoint hd,hu,hin]
  have hFle (v : Fin n) : (F v).card ≤ v.val := by
    have hs : F v ⊆ univ.filter (fun u => u.val < v.val) :=
      fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩
    have hh := card_le_card hs
    rwa [Fin.card_filter_val_lt,min_eq_right v.isLt.le] at hh
  have hBle (v : Fin n) : k-v.val ≤ (B v).card := by
    have hh := hdecomp v
    have hF := hFle v
    omega
  have hsum : (∑ v : Fin n, (k - v.val)) = (∑ v : Fin n, (B v).card) := by
    apply le_antisymm (sum_le_sum fun v _ => hBle v)
    rw [sum_triangular_tail n k hn]
    exact hcount
  have hB (v : Fin n) : (B v).card = k-v.val := by
    have hh := (Finset.sum_eq_sum_iff_of_le (fun j _ => hBle j)).mp hsum v (mem_univ _)
    exact hh.symm
  have hF (v : Fin n) : (F v).card = min k v.val := by
    have hd := hdecomp v
    rw [hB] at hd
    omega
  have hForward (v : Fin n) :
      ∀ u : Fin n, u < v → (G.Adj u v ↔ v.val ≤ u.val+k) := by
    let pred (j : ℕ) := ∀ v : Fin n, v.val = j →
      ∀ u : Fin n, u < v → (G.Adj u v ↔ v.val ≤ u.val+k)
    have hh (j : ℕ) : pred j := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro v hj
        let W := univ.filter (fun u : Fin n => v.val-k ≤ u.val ∧ u.val < v.val)
        have hs : F v ⊆ W := by
          intro u hu
          have huv := (mem_filter.mp hu).2
          refine mem_filter.mpr ⟨mem_univ _,?_,huv.1⟩
          by_contra! hfar
          let A := univ.filter (fun x : Fin n => u.val+1 ≤ x.val ∧ x.val < u.val+k+1)
          have hAcard : A.card = k := by
            rw [card_window (by omega : u.val+k+1 ≤ n)]
            omega
          have hAsub : A ⊆ univ.filter (fun x => G.Adj u x) := by
            intro x hx
            have hmem := (mem_filter.mp hx).2
            have hprev : x.val < j := by omega
            have hux : u < x := by change u.val < x.val; omega
            exact mem_filter.mpr ⟨mem_univ _,(ih _ hprev x rfl u hux).mpr (by omega)⟩
          have hfull := eq_of_subset_of_card_le hAsub (by rw [hAcard,hout])
          have hcontr : v ∈ A := by rw [hfull]; exact mem_filter.mpr ⟨mem_univ _,huv.2⟩
          have hmem := (mem_filter.mp hcontr).2
          omega
        have hfull := eq_of_subset_of_card_le hs (by rw [card_window v.isLt.le,hF]; omega)
        intro u huv
        have h : u.val < v.val := huv
        simp only [F,W,Finset.ext_iff,mem_filter,mem_univ,true_and] at hfull
        have hh := hfull u
        simp [huv,h] at hh
        omega
    exact hh v.val v rfl
  have hBackward (u : Fin n) :
      ∀ v : Fin n, v < u → (G.Adj u v ↔ n+v.val ≤ u.val+k) := by
    let pred (j : ℕ) := ∀ u : Fin n, n-1-u.val = j →
      ∀ v : Fin n, v < u → (G.Adj u v ↔ n+v.val ≤ u.val+k)
    have hh (j : ℕ) : pred j := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro u hu
        let R := univ.filter (fun v : Fin n => v < u ∧ G.Adj u v)
        let W := univ.filter (fun v : Fin n => v.val < u.val+k+1-n)
        have hR : R.card = u.val+k+1-n := by
          let Fout := univ.filter (fun v : Fin n => u < v ∧ G.Adj u v)
          have hFout : Fout = univ.filter (fun v : Fin n =>
              u.val+1 ≤ v.val ∧ v.val < min n (u.val+k+1)) := by
            ext v
            simp only [Fout,mem_filter,mem_univ,true_and,lt_min_iff]
            by_cases huv : u < v
            · rw [hForward v u huv]
              have hlt : u.val < v.val := huv
              have hv := v.isLt
              omega
            · have hnlt : ¬ u.val < v.val := huv
              omega
          have hd : Disjoint Fout R := disjoint_left.mpr (fun v hv hrv =>
            lt_asymm (mem_filter.mp hv).2.1 (mem_filter.mp hrv).2.1)
          have hU : Fout ∪ R = univ.filter (fun v => G.Adj u v) := by
            ext v
            simp only [Fout,R,mem_union,mem_filter,mem_univ,true_and]
            constructor
            · tauto
            · intro h
              rcases lt_trichotomy u v with hlt | heq | hgt
              · exact Or.inl ⟨hlt,h⟩
              · exact (hloop u (heq.symm ▸ h)).elim
              · exact Or.inr ⟨hgt,h⟩
          have hs := card_union_of_disjoint hd
          rw [hU,hout,hFout,card_window (min_le_left _ _)] at hs
          omega
        have hrsub : R ⊆ W := by
          intro v hv
          have huv := (mem_filter.mp hv).2
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          by_contra! hfar
          have hvk : v.val < k := by
            have hpos : 0 < (B v).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,huv⟩⟩
            rw [hB] at hpos
            omega
          let A := univ.filter (fun x : Fin n => n+v.val-k ≤ x.val ∧ x.val < n)
          have hAcard : A.card = k-v.val := by
            rw [card_window (le_refl n)]
            omega
          have hAsub : A ⊆ B v := by
            intro x hx
            have hmem := (mem_filter.mp hx).2
            have hux : u.val < x.val := by omega
            have hprev : n-1-x.val < j := by have hh := x.isLt; omega
            have hvx : v < x := by change v.val < x.val; omega
            exact mem_filter.mpr ⟨mem_univ _,hvx,(ih _ hprev x rfl v hvx).mpr (by omega)⟩
          have hfull := eq_of_subset_of_card_le hAsub (by rw [hB,hAcard])
          have huA : u ∈ A := by rw [hfull]; exact mem_filter.mpr ⟨mem_univ _,huv⟩
          have hcontra := (mem_filter.mp huA).2.1
          omega
        have hWcard : W.card = u.val+k+1-n := by
          have hlim : u.val+k+1-n ≤ n := by have hu' := u.isLt; omega
          exact (Fin.card_filter_val_lt (n := n) (m := u.val+k+1-n)).trans (min_eq_right hlim)
        have hfull := eq_of_subset_of_card_le hrsub (by rw [hR,hWcard])
        intro v hv
        constructor
        · intro ha
          have hmem : v ∈ R := mem_filter.mpr ⟨mem_univ _,hv,ha⟩
          rw [hfull] at hmem
          have hw : v.val < u.val+k+1-n := (mem_filter.mp hmem).2
          omega
        · intro ha
          have hmem : v ∈ W := mem_filter.mpr ⟨mem_univ _, (by omega : v.val < u.val+k+1-n)⟩
          rw [← hfull] at hmem
          exact (mem_filter.mp hmem).2.2
    exact hh _ u rfl
  ext u v
  show G.Adj u v ↔ _
  change G.Adj u v ↔
    (u < v ∧ v.val ≤ u.val+k) ∨ (v < u ∧ n+v.val ≤ u.val+k)
  rcases lt_trichotomy u v with hf | he | hb
  · simp [hf,not_lt_of_ge hf.le,hForward v u hf]
  · subst v
    simp [hloop]
  · simp [hb,not_lt_of_ge hb.le,hBackward u v hb]


/-- The remaining oriented regular digraphs with a strict backward-arc
bound in every vertex order. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ e : Fin (Fintype.card V) ≃ V, (k+1).choose 2 < (∑ v, (univ.filter (fun u => v < u ∧ G.Adj ((e) u) ((e) v))).card)) →
    ∃ (len : Fin ((k+1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The remaining regular digraphs with both reciprocal and asymmetric
arcs, and a strict bound in every vertex order. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∃ u v, G.Adj u v ∧ ¬ G.Adj v u) →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    (∀ e : Fin (Fintype.card V) ≃ V, (k+1).choose 2 < (∑ v, (univ.filter (fun u => v < u ∧ G.Adj ((e) u) ((e) v))).card)) →
    ∃ (len : Fin ((k+1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

lemma packed_of_order {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hl : ∀ v, ¬ G.Adj v v)
    (ho : ∀ v, (univ.filter (fun w => G.Adj v w)).card = k)
    (hi : ∀ v, (univ.filter (fun w => G.Adj w v)).card = k)
    (e : Fin (Fintype.card V) ≃ V)
    (h : (∑ v, (univ.filter (fun u => v < u ∧ G.Adj ((e) u) ((e) v))).card) ≤ (k+1).choose 2) :
    ∃ (len : Fin ((k+1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  classical
  let n := Fintype.card V
  let J : Digraph (Fin n) := ⟨fun a b => G.Adj (e a) (e b)⟩
  have hn : k+1 ≤ n := by
    let v : V := Classical.choice inferInstance
    have hs : (univ.filter (fun w => G.Adj v w)) ⊆ univ.erase v := by
      intro w hw
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro heq
      subst w
      exact hl v (mem_filter.mp hw).2
    have hh := card_le_card hs
    rw [ho,card_erase_of_mem (mem_univ _),card_univ] at hh
    have hpos : 0 < n := Fintype.card_pos
    omega
  have hcard (p : V → Prop) [DecidablePred p] :
      (univ.filter (fun a : Fin n => p (e a))).card = (univ.filter p).card := by
    apply card_bij (fun a _ => e a)
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
    · intro a _ b _ hab
      exact e.injective hab
    · intro v hv
      refine ⟨e.symm v, mem_filter.mpr ⟨mem_univ _,?_⟩, e.apply_symm_apply v⟩
      exact (e.apply_symm_apply v).symm ▸ (mem_filter.mp hv).2
  have hj : J = (Digraph.mk (fun (u v : Fin n) =>
    (u < v ∧ v.val ≤ u.val + k) ∨ (v < u ∧ n + v.val ≤ u.val + k))) := eq_circulant_of_min_backward hn J
    (fun a => hl (e a))
    (fun a => (hcard (fun v => G.Adj v (e a))).trans (hi (e a)))
    (fun a => (hcard (fun v => G.Adj (e a) v)).trans (ho (e a))) h
  obtain ⟨len,c,hC,hdis⟩ := circulant_packing n k hn
  have hjC (i) : IsDirectedCycle J (c i) := by rw [hj]; exact hC i
  refine ⟨len,fun i j => e (c i j), ?_, ?_⟩
  · intro i
    have hci := hjC i
    exact ⟨hci.1,e.injective.comp hci.2.1,hci.2.2⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro a ha hb
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    have hst := hs.trans ht.symm
    have hfst : c i s = c j t := e.injective (congrArg Prod.fst hst)
    have hsnd : c i (finRotate _ s) = c j (finRotate _ t) :=
      e.injective (congrArg Prod.snd hst)
    have hh : (c i s,c i (finRotate _ s)) ∈ arcSet (c j) := ⟨t,Prod.ext hfst.symm hsnd.symm⟩
    exact Set.disjoint_left.mp (hdis i j hij) ⟨s,rfl⟩ hh

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1.H2 := by
  intro h1 h2 V _ _ _ G _ k hl ho hi ha
  by_cases hs : ∀ e : Fin (Fintype.card V) ≃ V, (k+1).choose 2 < (∑ v, (univ.filter (fun u => v < u ∧ G.Adj ((e) u) ((e) v))).card)
  · by_cases ho' : ∃ u v, G.Adj u v ∧ G.Adj v u
    · exact h2 V G k hl ho hi ha ho' hs
    · have hno : ∀ u v, G.Adj u v → ¬ G.Adj v u :=
        fun u v huv hvu => ho' ⟨u,v,huv,hvu⟩
      exact h1 V G k hl ho hi hno hs
  · push Not at hs
    obtain ⟨e,he⟩ := hs
    exact packed_of_order G k hl ho hi e he

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1
