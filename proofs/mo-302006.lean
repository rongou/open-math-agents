import OMAStatements.S_mo_302006

namespace OMA.S_mo_302006

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype I]

private theorem twice (A : Module.End ℂ H) : A + A = 0 ↔ A = 0 := by
  rw [← two_smul ℂ A, smul_eq_zero]
  simp

private theorem trace_test (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = 0 ↔
      ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => X j i * X i j), twice]

private theorem vanish (X : Matrix I I (Module.End ℂ H))
    (h : ∀ i j, X i j * X j i + X j i * X i j = 0) :
    Matrix.trace (X * X) = 0 := by
  rw [trace_test]
  simp [h]

private theorem polar (S : Submodule ℂ (Module.End ℂ H)) :
    (∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔ ∀ A ∈ S, A * A = 0 := by
  constructor
  · exact fun h A ha => (twice _).mp (h A ha A ha)
  · intro h A ha B hb
    have e := h _ (S.add_mem ha hb)
    rw [add_mul, mul_add, mul_add, h A ha, h B hb, zero_add, add_zero] at e
    exact e

private theorem extend_left (s : Set (Module.End ℂ H)) (B : Module.End ℂ H)
    (h : ∀ A ∈ s, A * B + B * A = 0) :
    ∀ A ∈ Submodule.span ℂ s, A * B + B * A = 0 := by
  intro A ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul r x _ hx =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private theorem sum_left {P : Type*} (a : P → Module.End ℂ H) (A B : Module.End ℂ H)
    (hB : Compatible P B) (hs : ∀ v, HasSum (fun p => a p v) (A v))
    (h : ∀ p, a p * B + B * a p = 0) : A * B + B * A = 0 := by
  ext v
  have e : B (A v) = -(A (B v)) := by
    apply hB _ _ _ (hs v)
    have z : (fun p => B (a p v)) = fun p => -(a p (B v)) := by
      funext p
      exact eq_neg_of_add_eq_zero_right (DFunLike.congr_fun (h p) v)
    rw [z]
    exact (hs (B v)).neg
  change A (B v) + B (A v) = 0
  rw [e, add_neg_cancel]

end OMA.S_mo_302006

open OMA.S_mo_302006

theorem OMA.solution : type_of% @OMA.S_mo_302006.main := by
  intro H I P _ _ _ _
  classical
  refine ⟨?_, trace_test, fun S => ⟨polar S, ?_⟩, ?_, ?_⟩
  · intro B h f x y hf hg
    rcases h with hc | hfin
    · exact (hf.map B hc).unique hg
    · let := Fintype.ofFinite P
      rw [hf.unique (hasSum_fintype f), map_sum]
      exact (hasSum_fintype _).unique hg
  · constructor
    · intro h X hx
      exact vanish X fun i j => (polar S).mpr h _ (hx i j) _ (hx j i)
    · intro h A ha
      let k : I := Classical.arbitrary I
      let X : Matrix I I (Module.End ℂ H) := Matrix.of fun i j =>
        if i = k ∧ j = k then A else 0
      have hx : ∀ i j, X i j ∈ S := by
        intro i j
        simp only [X, Matrix.of_apply]
        split
        · exact ha
        · exact S.zero_mem
      have e := h X hx
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at e
      rw [Finset.sum_eq_single k] at e
      · rw [Finset.sum_eq_single k] at e
        · simpa [X] using e
        · intro j _ hj
          simp [X, hj]
        · simp
      · intro i _ hi
        simp [X, hi]
      · simp
  · intro a h
    constructor
    · intro A ha B hb
      apply extend_left _ B _ A ha
      rintro _ ⟨⟨p,i,j⟩, rfl⟩
      rw [add_comm]
      apply extend_left _ _ _ B hb
      rintro _ ⟨⟨q,k,l⟩, rfl⟩
      exact h q k l p i j
    · intro X hc hx hs
      have e : ∀ i j k l, X i j * X k l + X k l * X i j = 0 := by
        intro i j k l
        apply sum_left (fun p => a p i j) _ _ (hx k l) (hs i j)
        intro p
        rw [add_comm]
        exact sum_left (fun q => a q k l) _ _ (hc p i j) (hs k l) fun q => h q k l p i j
      exact ⟨e, vanish X fun i j => e i j j i⟩
  · let c : Module.End ℂ (H × H) := (LinearMap.snd ℂ H H).prod 0
    let d : Module.End ℂ (H × H) := (0 : H × H →ₗ[ℂ] H).prod (LinearMap.fst ℂ H H)
    refine ⟨c, d, ?_, ?_, ?_, fun T => ⟨T.prodMap T, fun x y => rfl, ?_, ?_⟩⟩ <;>
      ext <;> simp [c, d, Module.End.mul_apply]
