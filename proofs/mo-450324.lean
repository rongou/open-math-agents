import OMAStatements.S_mo_450324
import Mathlib
open CategoryTheory Set OMA.S_mo_450324

theorem OMA.solution : type_of% @OMA.S_mo_450324.main := by
  classical
  intro C inst c B bar
  have hit (a : ℕ → Bool) : ∃ n, (B n (fun i => a i)).arrows (𝟙 c) := by
    obtain ⟨S, hS, h⟩ := bar (𝟙 c) a
    obtain rfl := GrothendieckTopology.bot_covering.mp hS
    simpa using h (𝟙 c) trivial
  let k (a : ℕ → Bool) := (hit a).choose
  let U (a : ℕ → Bool) : Set (ℕ → Bool) := ⋂ i : Fin (k a), {b | b i = a i}
  have ho (a) : IsOpen (U a) := by
    apply isOpen_iInter_of_finite
    intro i
    exact (continuous_apply (A := fun _ : ℕ => Bool) (i : ℕ)).isOpen_preimage _
      (isOpen_discrete ({a i} : Set Bool))
  have hc : univ ⊆ ⋃ a, U a := fun a _ => mem_iUnion.mpr ⟨a, mem_iInter.mpr fun _ => rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨⊤, by simp, ?_⟩
  intro d f _
  refine ⟨t.sup k, ?_⟩
  intro e g a
  obtain ⟨b, hb⟩ := mem_iUnion.mp (ht (mem_univ a))
  obtain ⟨hbt, hab⟩ := mem_iUnion.mp hb
  change a ∈ ⋂ i : Fin (k b), {x : ℕ → Bool | x i = b i} at hab
  have eqw : (fun i : Fin (k b) => a i) = (fun i : Fin (k b) => b i) :=
    funext fun i => mem_iInter.mp hab i
  refine ⟨⊤, by simp, ?_⟩
  intro z h _
  refine ⟨k b, Finset.le_sup hbt, ?_⟩
  rw [eqw]
  simpa using (B (k b) (fun i : Fin (k b) => b i)).downward_closed
    (hit b).choose_spec (h ≫ g ≫ f)
