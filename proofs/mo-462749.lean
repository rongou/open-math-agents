import OMAStatements.S_mo_462749

/-!
McShane extension F x = inf over a of dist x a + f a, bounded below via a fixed point a0 of A.
F a = f a by ciInf_le at a and le_ciInf; each half of the Lipschitz bound is sub_le_comm of a
le_ciInf with the triangle inequality; maximality is le_ciInf again.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462749.main := by
  intro X _ A ⟨a0, h0⟩ f hf
  have : Nonempty A := ⟨⟨a0, h0⟩⟩
  have hf' : ∀ a b : A, _ ≤ dist (a:X) b := fun a b => le_of_abs_le (hf a b)
  have B : ∀ x : X, BddBelow (Set.range fun a : A => dist x a - -f a) := fun x =>
    ⟨f ⟨a0, h0⟩ - dist x a0, Set.forall_mem_range.2 fun a => by linarith [hf' ⟨a0, h0⟩ a, dist_triangle_left a0 a x]⟩
  refine ⟨_, fun x => rfl, fun a => le_antisymm (by simpa using ciInf_le (B a) a) (le_ciInf fun b => by linarith [hf' a b]), fun x y => abs_sub_le_iff.2 ⟨?_, ?_⟩, fun G hG hGl x => le_ciInf fun a => by linarith [hG a, le_of_abs_le (hGl x a)]⟩ <;> exact sub_le_comm.1 (le_ciInf fun a => by linarith [ciInf_le (B x) a, ciInf_le (B y) a, dist_triangle x y a, dist_triangle_left y a x])
