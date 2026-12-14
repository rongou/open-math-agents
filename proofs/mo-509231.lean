import OMAStatements.S_mo_509231
import Mathlib

open Set Filter Topology OMA.S_mo_509231

private theorem a (A : Set ℕ) : IsOpen {q : Ultrafilter ℕ | A ∈ q} := by
  constructor
  exact ⟨A, rfl⟩
private theorem b {p : Ultrafilter ℕ} {U : Set (Ultrafilter ℕ)} (d : IsOpen U) (c : p ∈ U) : (pure ⁻¹' U : Set ℕ) ∈ p := by
  induction d with
  | basic s e =>
    rcases e with ⟨A, rfl⟩
    exact c
  | univ => exact univ_mem
  | inter s t hs ht f g => exact inter_mem (f c.1) (g c.2)
  | sUnion S i j =>
    rcases c with ⟨s, k, l⟩
    exact mem_of_superset (j s k l) (fun _ m => ⟨s, k, m⟩)

theorem OMA.solution : type_of% @OMA.S_mo_509231.main := by
  ext p
  simp only [mem_setOf_eq, mem_iInter]
  constructor
  · intro x k
    rw [mem_closure_iff]
    intro V hVo hVp
    obtain ⟨I,u,y,t⟩ := isOpen_pi_iff.mp hVo (fun _ : Fin k => p) hVp
    let A : Set ℕ := ⋂ i ∈ I, pure ⁻¹' u i
    have s : A ∈ p := by
      exact Filter.iInter_mem.mpr fun i => Filter.iInter_mem.mpr fun hi => b (y i hi).1 (y i hi).2
    obtain ⟨a,d,w,v⟩ := x _ s k
    refine ⟨fun i => pure (a + i.val * d), t ?_, a,d,w, fun _ => rfl⟩
    intro i hi
    exact mem_iInter.mp (mem_iInter.mp (v i) i) hi
  · intro x A o k
    let V : Set (Fin k → Ultrafilter ℕ) := ⋂ i, (fun v => v i) ⁻¹' {q | A ∈ q}
    have n : IsOpen V := isOpen_iInter_of_finite fun i => (a A).preimage (continuous_apply i)
    obtain ⟨v,p,a,d,w,q⟩ := mem_closure_iff.mp (x k) V n (mem_iInter.mpr fun _ => o)
    refine ⟨a,d,w,fun i => ?_⟩
    have r : A ∈ v i := mem_iInter.mp p i
    rw [q i] at r
    exact r
