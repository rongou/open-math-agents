import OMAStatements.S_mo_419218
open OMA.S_mo_419218
abbrev X := Edge 6
def f : Finset X := {(0,2),(0,3),(0,4)}
def c : Finset X := {(0,2),(2,4),(0,4)}
def z : Finset X := {(0,2),(0,3),(3,5)}
def w : Finset X := {(1,3),(0,3),(0,4)}
def D : Finset X := {(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)}
def pools (T : Finset X) := (D.powerset.filter (fun A => ((orbit T).filter (· ⊆ A)).card = 1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem incompatible : pools c ∩ pools f ∩ pools z ∩ pools w = ∅ := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419218.main) := by
  intro h
  obtain ⟨A, ha, ht⟩ := h 6 (by decide)
  have sub : A ⊆ D := by
    have enum : ∀ e : X, diagonal e → e ∈ D := by decide
    exact fun e he => enum e (ha e he)
  have aux (T : Finset X) (hT : triangulation T) : A ∈ pools T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, ht T hT⟩
  have bad : A ∈ pools c ∩ pools f ∩ pools z ∩ pools w := by
    simp only [Finset.mem_inter]
    exact ⟨⟨⟨aux c (by simp [triangulation,c,diagonal,cross]), aux f (by simp [triangulation,f,diagonal,cross])⟩,aux z (by simp [triangulation,z,diagonal,cross])⟩,aux w (by simp [triangulation,w,diagonal,cross])⟩
  rw [incompatible] at bad
  exact Finset.notMem_empty A bad
