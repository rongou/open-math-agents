import OMAStatements.S_mo_37081

open OMA.S_mo_37081

theorem OMA.solution : type_of% @OMA.S_mo_37081.main := by
  intro P O rule
  refine ⟨fun U r => rfl, fun h k r => rfl, ?_⟩
  intro I U V h hcov hcmp r hr
  have key : ∀ i j (p : P) (hi : p ∈ V i) (hj : p ∈ V j),
      (r i).val ⟨p, hi⟩ = (r j).val ⟨p, hj⟩ := by
    intro i j p hi hj
    exact congrArg (fun x => x.val ⟨p, Set.mem_inter hi hj⟩) (hr i j)
  let idx : (p : U) → I := fun p => Classical.choose (hcov p.1 p.2)
  have idx_spec : ∀ p : U, p.1 ∈ V (idx p) := fun p => Classical.choose_spec (hcov p.1 p.2)
  let f : (p : U) → O p := fun p => (r (idx p)).val ⟨p.1, idx_spec p⟩
  have hf : ∀ i (p : U) (hp : p.1 ∈ V i), f p = (r i).val ⟨p.1, hp⟩ :=
    fun i p hp => key _ _ _ _ _
  have fprop : ∀ (T : Set P) (hT : T ⊆ U), rule T (fun p => f ⟨p, hT p.property⟩) := by
    intro T hT
    by_cases hbad : ∃ q, ¬ rule T q
    · obtain ⟨i, hi⟩ := hcmp T hT hbad
      have hri := (r i).property T hi
      have e : (fun p : T => f ⟨p, hT p.property⟩) =
          (fun p : T => (r i).val ⟨p, hi p.property⟩) := funext fun p => hf i _ _
      rw [e]
      exact hri
    · exact Classical.byContradiction fun hn => hbad ⟨_, hn⟩
  refine ⟨⟨f, fprop⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext p
    exact hf i ⟨p.1, h i p.2⟩ p.2
  · intro s hs
    apply Subtype.ext
    funext p
    obtain ⟨i, hi⟩ := hcov p.1 p.2
    have hsi := congrArg (fun x => x.val ⟨p.1, hi⟩) (hs i)
    exact ((hf i p hi).trans hsi.symm).symm
