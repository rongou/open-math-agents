import OMAStatements.S_mo_66687
import Mathlib
open OMA.S_mo_66687 Set TopologicalSpace
private theorem a : usual.IsOpen Dᶜ := isClosed_Icc.isOpen_compl
private theorem c (b : D ≃ E) (s : Set ℝ) : Subtype.val ⁻¹' back b s = (fun x : D => (b x : ℝ)) ⁻¹' s := by
 ext x
 exact ⟨fun h => h x.property, fun h _ => h⟩
theorem OMA.solution : type_of% @OMA.S_mo_66687.main := by
  intro t
  constructor
  · rintro ⟨d,b,e⟩
    refine ⟨b,{s | t.IsOpen s},fun s hs => d s hs, le_antisymm ?_ ?_⟩
    · apply le_generateFrom
      rintro u ⟨s,hs,n,rfl⟩
      induction n with
      | zero => exact hs
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        generalize (back b)^[n] s = v at ih ⊢
        have f := e.isOpen_preimage (Subtype.val ⁻¹' v) (⟨v,ih,rfl⟩ : (t.induced Subtype.val).IsOpen _)
        obtain ⟨w,m,o⟩ := f
        have g : back b v = w ∪ Dᶜ := by
          ext x
          by_cases k : x ∈ D
          · have h := Set.ext_iff.mp o (⟨x,k⟩ : D)
            change x ∈ w ↔ (b ⟨x,k⟩ : ℝ) ∈ v at h
            exact ⟨fun f => Or.inl (h.mpr (f k)),fun p _ => h.mp (p.resolve_right (fun hn => hn k))⟩
          · exact ⟨fun _ => Or.inr k,fun _ hx' => (k hx').elim⟩
        rw [g]
        exact m.union (d _ a)
    · intro s hs
      exact GenerateOpen.basic _ ⟨s,hs,0,rfl⟩
  · rintro ⟨b,A,l,rfl⟩
    refine ⟨fun s hs => GenerateOpen.basic _ ⟨s,l s hs,0,rfl⟩,b,?_⟩
    apply continuous_iff_le_induced.mpr
    rw [induced_compose, induced_generateFrom_eq (f := Subtype.val ∘ (b : D → E))]
    apply le_generateFrom
    rintro _ ⟨v,⟨s,hs,n,rfl⟩,rfl⟩
    refine ⟨(back b)^[n+1] s, GenerateOpen.basic _ ⟨s,hs,n+1,rfl⟩,?_⟩
    rw [Function.iterate_succ_apply']
    exact c b _
