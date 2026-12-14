import OMAStatements.S_mo_356036

/-
Crux: For every topological space X, every m : ℕ with 0 < m,
every b : SingularSimplex X 1 → ℤ and c : SingularSimplex X 2 → ℤ,
if ∀ s : SingularSimplex X 2, (m : ℤ) * c s = coboundaryOne b s,
then ∀ (s : SingularSimplex X 2) (t : ℝ),
  (t + (b (face 0 s) : ℝ) / (m : ℝ)) + (b (face 2 s) : ℝ) / (m : ℝ) =
    (t + (b (face 1 s) : ℝ) / (m : ℝ)) + (c s : ℝ).
-/

open OMA.S_mo_356036
open scoped ContDiff

private noncomputable def translationLift (a : ℝ) : CircleDiffeoLift where
  map :=
    { toFun := fun t => t + a
      invFun := fun t => t - a
      left_inv := fun t => add_sub_cancel_right t a
      right_inv := fun t => sub_add_cancel t a
      map_rel_iff' := by
        intro x y
        change x + a ≤ y + a ↔ x ≤ y
        exact add_le_add_iff_right a }
  smooth := contDiff_id.add contDiff_const
  smoothInverse := contDiff_id.sub contDiff_const
  commuteInt := by
    intro t k
    change (t + (k : ℝ)) + a = (t + a) + (k : ℝ)
    ring

theorem OMA.solution : type_of% @OMA.S_mo_356036.main := by
  intro n X _ _ _ _ _ _ c _ htorsion
  obtain ⟨m, b, hm, hb⟩ := htorsion
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  let transport (e : SingularSimplex X 1) := translationLift ((b e : ℝ) / (m : ℝ))
  have htriangle (s : SingularSimplex X 2) (t : ℝ) :
      (transport (face 2 s)).map ((transport (face 0 s)).map t) =
        (transport (face 1 s)).map t + (c s : ℝ) := by
    have h := hb s
    unfold coboundaryOne at h
    have hs : (m : ℝ) * (c s : ℝ) =
        (b (face 0 s) : ℝ) - (b (face 1 s) : ℝ) + (b (face 2 s) : ℝ) := by
      exact_mod_cast h
    have hdiv : ((b (face 0 s) : ℝ) - (b (face 1 s) : ℝ) + (b (face 2 s) : ℝ)) /
        (m : ℝ) = (c s : ℝ) := by
      apply (div_eq_iff hmR).2
      rw [mul_comm]
      exact hs.symm
    rw [add_div, sub_div] at hdiv
    change (t + (b (face 0 s) : ℝ) / (m : ℝ)) + (b (face 2 s) : ℝ) / (m : ℝ) =
      (t + (b (face 1 s) : ℝ) / (m : ℝ)) + (c s : ℝ)
    linarith only [hdiv]
  refine ⟨⟨transport, fun s => ⟨c s, htriangle s⟩⟩, ?_⟩
  refine ⟨fun _ => 0, ?_⟩
  intro s t
  simpa [coboundaryOne] using htriangle s t
