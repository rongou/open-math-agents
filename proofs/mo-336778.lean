import OMAStatements.S_mo_336778

open OMA.S_mo_336778
open Matrix

private theorem weighted {V : Type} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hs : W.IsSymm) (hn : ∀ i j, 0 ≤ W i j)
    (v : V → ℝ) :
    let Lw := diagonal (fun i => ∑ j, W i j) - W
    (v ⬝ᵥ Lw *ᵥ v) = (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) / 2 ∧
    (Lw *ᵥ v = 0 ↔ ∀ i j, 0 < W i j → v i = v j) := by
  classical
  let Lw := diagonal (fun i => ∑ j, W i j) - W
  change (v ⬝ᵥ Lw *ᵥ v) = _ ∧ (Lw *ᵥ v = 0 ↔ _)
  have row (i : V) : (Lw *ᵥ v) i = ∑ j, W i j * (v i - v j) := by
    rw [show Lw = diagonal (fun i => ∑ j, W i j) - W from rfl, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
    change (∑ j, W i j) * v i - (∑ j, W i j * v j) = _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have q : (v ⬝ᵥ Lw *ᵥ v) = (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) / 2 := by
    simp only [dotProduct, row, Finset.mul_sum]
    have swap : (∑ i : V, ∑ j : V, v i * (W i j * (v i - v j))) =
        ∑ i : V, ∑ j : V, v j * (W i j * (v j - v i)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hs.apply i j]
    have add : (∑ i : V, ∑ j : V, v i * (W i j * (v i - v j))) +
        (∑ i : V, ∑ j : V, v j * (W i j * (v j - v i))) =
        ∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2 := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  refine ⟨q, ?_, ?_⟩
  · intro h i j hij
    rw [h, dotProduct_zero] at q
    have hz : (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (hn i j) (sq_nonneg _)))).mp hz i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hn i j) (sq_nonneg _))).mp hi j (Finset.mem_univ j)
    have hh := Or.resolve_left (mul_eq_zero.mp hj) (ne_of_gt hij)
    nlinarith [sq_nonneg (v i - v j)]
  · intro h
    ext i
    rw [row, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hp : 0 < W i j
    · simp [h i j hp]
    · have hw : W i j = 0 := le_antisymm (le_of_not_gt hp) (hn i j)
      simp [hw]

theorem OMA.solution : type_of% @OMA.S_mo_336778.main := by
  intro V _ _ G _
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact (G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix).symm
  · intro v
    exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable
  · intro v e h
    rw [← G.lapMatrix_toLinearMap₂' ℝ, toLinearMap₂'_apply', h, dotProduct_smul]
    rfl
  · intro A v e
    rw [sub_mulVec, one_mulVec]
    constructor
    · intro h
      rw [h]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
  · exact weighted
