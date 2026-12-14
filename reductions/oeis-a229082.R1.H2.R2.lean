import OMAReductions.R_oeis_a229082_R1

/-!
For the prime paths on the nonmultiples of three, adjoining a multiple of
three leaves the vertex set unchanged. In the other two cases it suffices to
find a path with an edge into which the new vertex can be inserted.
-/

namespace OMA.R_oeis_a229082_R1_H2_R2

private def edge (x y : ℕ) : Prop := (2*(x^2+y)+1).Prime

private def vertices (m : ℕ) : Finset ℕ := (Finset.range (m+1)).filter fun x => ¬ 3 ∣ x

private def good (m : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ l.toFinset = vertices m ∧ l.IsChain edge ∧ l.head? = some 2 ∧ l.getLast? = some 1

private def fits (m : ℕ) : Prop := ∃ l, good m l

private def canInsert (m : ℕ) : Prop :=
  ∃ (L R : List ℕ) (x y : ℕ), good m (L ++ x :: y :: R) ∧ edge x (m+1) ∧ edge (m+1) y

private lemma mem_vertices (x m : ℕ) : x ∈ vertices m ↔ x ≤ m ∧ ¬ 3 ∣ x := by
  simp [vertices]

private lemma splice {m : ℕ} (hm : ¬ 3 ∣ m+1) (h : canInsert m) : fits (m+1) := by
  rcases h with ⟨L,R,x,y,⟨hn, hv, hc, hhead, hlast⟩, hx, hy⟩
  let k := m+1
  have mem (z : ℕ) : z ∈ L ++ x :: y :: R ↔ z ≤ m ∧ ¬ 3 ∣ z := by
    rw [← List.mem_toFinset, hv, mem_vertices]
  have fresh : k ∉ L ++ x :: y :: R := by
    intro hk
    have := (mem _).mp hk
    dsimp [k] at this
    omega
  refine ⟨L ++ x :: k :: y :: R, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hn ⊢
    simp only [List.mem_append, List.mem_cons, not_or] at fresh
    grind [List.disjoint_left]
  · ext z
    rw [List.mem_toFinset, mem_vertices]
    have hz := mem z
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    dsimp [k]
    by_cases eq : z = m+1 <;> grind [Nat.le_succ_iff]
  · rw [List.isChain_append_cons_cons] at hc ⊢
    exact ⟨hc.1,hx,List.isChain_cons_cons.mpr ⟨hy,hc.2.2⟩⟩
  · cases L <;> simpa using hhead
  · cases R <;> simpa using hlast

private lemma skip {m : ℕ} (hm : 3 ∣ m+1) (h : fits m) : fits (m+1) := by
  have hv : vertices (m+1) = vertices m := by
    ext z
    rw [mem_vertices,mem_vertices]
    omega
  simpa only [fits,good,hv] using h

private lemma lift_path {m : ℕ} (hm : 2 ≤ m) (h : fits m) :
    ∃ B : List (Fin (m+1)), B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
      B.IsChain (fun x y => (2*(x.val^2+y.val)+1).Prime) ∧
      B.head? = some ⟨2,by omega⟩ ∧ B.getLast? = some ⟨1,by omega⟩ := by
  obtain ⟨l,hn,hv,hc,hh,ht⟩ := h
  let f (x : ℕ) : Fin (m+1) := ⟨x%(m+1), Nat.mod_lt _ (by omega)⟩
  have mem (x : ℕ) : x ∈ l ↔ x ≤ m ∧ ¬ 3 ∣ x := by rw [← List.mem_toFinset,hv,mem_vertices]
  have val (x : ℕ) (hx : x ∈ l) : (f x).val = x := Nat.mod_eq_of_lt (by have := (mem x).mp hx; omega)
  refine ⟨l.map f, hn.map_on (fun x hx y hy e => (val x hx).symm.trans ((congrArg Fin.val e).trans (val y hy))), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [val j hj]
      exact ((mem j).mp hj).2
    · intro hx
      have hx' := (mem x.val).mpr ⟨by omega,hx⟩
      exact ⟨x.val,hx',Fin.ext (val x.val hx')⟩
  · rw [List.isChain_map]
    exact hc.imp_of_mem_imp (fun _ _ hx hy hxy => by simpa [val _ hx,val _ hy,edge] using hxy)
  · rw [List.head?_map,hh]
    exact congrArg some (Fin.ext (Nat.mod_eq_of_lt (by omega)))
  · rw [List.getLast?_map,ht]
    exact congrArg some (Fin.ext (Nat.mod_eq_of_lt (by omega)))

set_option maxHeartbeats 1000000 in
private lemma initial (m : ℕ) (hm : 2 ≤ m) (h4 : m ≠ 4) (h30 : m ≤ 30) : fits m := by
  interval_cases m
  · exact ⟨[2, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 1], by unfold good vertices edge; decide +kernel⟩
  · contradiction
  · exact ⟨[2, 4, 5, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 4, 5, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 5, 4, 7, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 4, 7, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 4, 7, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 10, 5, 8, 4, 7, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 10, 11, 4, 7, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 10, 11, 4, 7, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 7, 4, 10, 11, 13, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 7, 14, 4, 10, 11, 13, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 7, 14, 4, 10, 11, 13, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 14, 8, 10, 16, 5, 11, 4, 13, 7, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 14, 8, 5, 16, 17, 10, 11, 4, 13, 7, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 14, 8, 5, 16, 17, 10, 11, 4, 13, 7, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 14, 19, 17, 7, 16, 4, 10, 11, 13, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 16, 14, 19, 10, 5, 8, 17, 4, 20, 11, 13, 7, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 16, 14, 19, 10, 5, 8, 17, 4, 20, 11, 13, 7, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 14, 19, 17, 7, 16, 22, 11, 10, 13, 20, 4, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 16, 22, 7, 14, 23, 19, 17, 10, 13, 20, 11, 4, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 16, 22, 7, 14, 23, 19, 17, 10, 13, 20, 11, 4, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 16, 22, 7, 25, 23, 19, 14, 8, 10, 13, 17, 11, 20, 4, 5, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 26, 7, 16, 22, 25, 23, 19, 14, 8, 10, 13, 17, 11, 20, 4, 5, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 26, 7, 16, 22, 25, 23, 19, 14, 8, 10, 13, 17, 11, 20, 4, 5, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 26, 7, 16, 22, 25, 23, 19, 14, 28, 20, 10, 13, 17, 11, 4, 5, 8, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 26, 7, 29, 19, 17, 11, 20, 28, 22, 25, 16, 14, 8, 10, 13, 4, 5, 23, 1], by unfold good vertices edge; decide +kernel⟩
  · exact ⟨[2, 26, 7, 29, 19, 17, 11, 20, 28, 22, 25, 16, 14, 8, 10, 13, 4, 5, 23, 1], by unfold good vertices edge; decide +kernel⟩

/-- After a multiple of three, choose a path whose endpoints of one edge
admit the new vertex between them. -/
def H1 : Prop := ∀ m : ℕ, 30 ≤ m → m % 3 = 0 → fits m → canInsert m

/-- Make the same local choice when m leaves remainder one. -/
def H2 : Prop := ∀ m : ℕ, 30 ≤ m → m % 3 = 1 → fits m → canInsert m

theorem main : H1 → H2 → OMA.R_oeis_a229082_R1.H2 := by
  intro h1 h2 n hn h4
  apply lift_path hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn30 : n ≤ 30
    · exact initial n hn h4 hn30
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hfit := ih m (by omega) (by omega) (by omega)
    by_cases hz : m%3 = 0
    · exact splice (by omega) (h1 m (by omega) hz hfit)
    by_cases ho : m%3 = 1
    · exact splice (by omega) (h2 m (by omega) ho hfit)
    exact skip (by omega) hfit

end OMA.R_oeis_a229082_R1_H2_R2
