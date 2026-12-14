import OMAStatements.S_mo_188626

-- Shorter proof by @gearashi. The two graphs are the upstream witness.
open Matrix OMA.S_mo_188626

private def adjacency (neighbors : Fin 10 → Finset (Fin 10)) : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j => if j ∈ neighbors i then 1 else 0

private def A := adjacency ![{4,5}, {4,5,8,9}, {6,7,8}, {6,7,9}, {0,1},
  {0,1,8,9}, {2,3,8}, {2,3,9}, {1,2,5,6}, {1,3,5,7}]
private def B := adjacency ![{6,7}, {6,7,8,9}, {4,5,8}, {4,5,9}, {2,3},
  {2,3,8,9}, {0,1,8}, {0,1,9}, {1,2,5,6}, {1,3,5,7}]

private abbrev ones : Fin 10 → ℤ := fun _ => 1
private def degrees : Fin 10 → ℤ := ![2,4,3,3,2,4,3,3,4,4]

-- Both matrices send the all-ones vector to d and send d to 4d − 2·1.
-- Tracking these two vectors together therefore covers every power.
private theorem walks (k : ℕ) :
    A ^ k *ᵥ ones = B ^ k *ᵥ ones ∧ A ^ k *ᵥ degrees = B ^ k *ᵥ degrees := by
  have rows : A *ᵥ ones = degrees ∧ B *ᵥ ones = degrees := by decide +kernel
  have weighted : A *ᵥ degrees = (4 : ℤ) • degrees - (2 : ℤ) • ones ∧
      B *ᵥ degrees = (4 : ℤ) • degrees - (2 : ℤ) • ones := by decide +kernel
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ← mulVec_mulVec, rows.1, rows.2, weighted.1,
      weighted.2, mulVec_sub, mulVec_smul, ih.1, ih.2, and_self]

private theorem pairs {P : Fin 10 → Fin 10 → Prop}
    (h : ∀ p ∈ (Finset.univ : Finset (Fin 10 × Fin 10)), P p.1 p.2) : ∀ i j, P i j :=
  fun i j => h (i,j) (Finset.mem_univ _)

theorem OMA.solution : type_of% @OMA.S_mo_188626.main := by
  constructor
  · intro V R _ _ _ M N v
    have next (T : Matrix V V R) (k : ℕ) : T ^ (k+1) *ᵥ v = T *ᵥ (T ^ k *ᵥ v) := by
      rw [pow_succ', mulVec_mulVec]
    constructor
    · intro h w hw
      have agree : walkSpan M v ≤ LinearMap.eqLocus M.mulVecLin N.mulVecLin := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        change M *ᵥ (M ^ k *ᵥ v) = N *ᵥ (M ^ k *ᵥ v)
        rw [← next, h (k+1), next, h k]
      exact agree hw
    · intro h k
      induction k with
      | zero => simp
      | succ k ih =>
        have hw : M ^ k *ᵥ v ∈ walkSpan M v := Submodule.subset_span ⟨k, rfl⟩
        rw [next, next, h _ hw, ih]
  · refine ⟨A, B, ?_, ?_, fun k => (walks k).1, ⟨1, 4, ?_⟩, ?_⟩
    · exact ⟨pairs (by decide +kernel), by decide +kernel, pairs (by decide +kernel)⟩
    · exact ⟨pairs (by decide +kernel), by decide +kernel, pairs (by decide +kernel)⟩
    · decide +kernel
    · exact pairs (by decide +kernel)
