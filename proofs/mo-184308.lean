import OMAStatements.S_mo_184308

namespace OMA.P_mo_184308

open OMA.S_mo_184308

private theorem zPred_zSucc (x : ZIdx) : zPred (zSucc x) = x := by
  cases x with
  | zero => rfl
  | pos _ => rfl
  | neg n => cases n <;> rfl

private theorem zSucc_zPred (x : ZIdx) : zSucc (zPred x) = x := by
  cases x with
  | zero => rfl
  | pos n => cases n <;> rfl
  | neg _ => rfl

private theorem zAbs_pred_gt {k : ZIdx} {N : Nat} (hk : zAbs k > N + 1) :
    zAbs (zPred k) > N := by
  cases k with
  | zero =>
    exact False.elim (Nat.not_lt_zero _ hk)
  | pos n =>
    have hn : N < n := Nat.lt_of_succ_lt_succ hk
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ m => exact hn
  | neg n =>
    exact Nat.lt_trans (Nat.lt_succ_self N) (Nat.lt_trans hk (Nat.lt_succ_self _))

private theorem zAbs_succ_gt {k : ZIdx} {N : Nat} (hk : zAbs k > N + 1) :
    zAbs (zSucc k) > N := by
  cases k with
  | zero =>
    exact False.elim (Nat.not_lt_zero _ hk)
  | pos n =>
    exact Nat.lt_trans (Nat.lt_succ_self N) (Nat.lt_trans hk (Nat.lt_succ_self _))
  | neg n =>
    have hn : N < n := Nat.lt_of_succ_lt_succ hk
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ m => exact hn

private theorem zAddPos_zero (n : Nat) : zAddPos (n + 1) .zero = .pos n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change zSucc (zAddPos (m + 1) .zero) = .pos (m + 1)
    rw [ih]
    rfl

private theorem zAddNeg_zero (n : Nat) : zAddNeg (n + 1) .zero = .neg n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change zPred (zAddNeg (m + 1) .zero) = .neg (m + 1)
    rw [ih]
    rfl

private theorem zAdd_zero_left (k : ZIdx) : zAdd .zero k = k := by
  cases k with
  | zero => rfl
  | pos n => exact zAddPos_zero n
  | neg n => exact zAddNeg_zero n

private theorem zAddNeg_zSucc (m : Nat) (x : ZIdx) :
    zAddNeg m (zSucc x) = zSucc (zAddNeg m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [zAddNeg]
    rw [ih, zPred_zSucc, zSucc_zPred]

private theorem zAdd_pos_neg (n : Nat) : zAdd (.pos n) (.neg n) = .zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change zPred (zAddNeg (m + 1) (zSucc (.pos m))) = .zero
    rw [zAddNeg_zSucc, zPred_zSucc]
    exact ih

private theorem part1 (E : DerivedEmbedding) (k : ZIdx) (X Y : E.Obj0) :
    Nonempty (Equiv (E.Hom0 X (E.shift0 k Y)) (E.Hom1 (E.embed X) (E.shift1 k (E.embed Y)))) := by
  rw [← E.embed_shift k Y]
  exact ⟨E.isFullyFaithful_deg0 X (E.shift0 k Y)⟩

private theorem part2 (T : TriangHomModel) (G C X : T.Obj)
    (hgen : InThickGen T G C) (hbd : IsHomBoundedAt T G X) :
    IsHomBoundedAt T C X := by
  induction hgen with
  | base => exact hbd
  | shift_pos _ ih =>
    rcases ih with ⟨N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    rw [T.homZero_shift_pos]
    rw [← T.shift_pred]
    exact hN (zPred k) (zAbs_pred_gt hk)
  | shift_neg _ ih =>
    rcases ih with ⟨N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    rw [T.homZero_shift_neg]
    rw [← T.shift_succ]
    exact hN (zSucc k) (zAbs_succ_gt hk)
  | ext htri _ _ ihA ihC =>
    rcases ihA with ⟨N₁, hN₁⟩
    rcases ihC with ⟨N₂, hN₂⟩
    refine ⟨Nat.max N₁ N₂, fun k hk => ?_⟩
    have hk₁ : zAbs k > N₁ := Nat.lt_of_le_of_lt (Nat.le_max_left N₁ N₂) hk
    have hk₂ : zAbs k > N₂ := Nat.lt_of_le_of_lt (Nat.le_max_right N₁ N₂) hk
    exact T.homZero_of_triangle htri (hN₁ k hk₁) (hN₂ k hk₂)
  | summand hsub _ ihB =>
    rcases ihB with ⟨N, hN⟩
    exact ⟨N, fun k hk => T.homZero_of_summand hsub (hN k hk)⟩

private theorem part3 (T : TriangHomModel) (G₁ G₂ : T.Obj)
    (hmut : MutuallyGenerate T G₁ G₂) (X : T.Obj) :
    IsHomBoundedAt T G₁ X ↔ IsHomBoundedAt T G₂ X :=
  ⟨fun h => part2 T G₁ G₂ X hmut.1 h, fun h => part2 T G₂ G₁ X hmut.2 h⟩

private theorem part4 (T : TriangHomModel) (G X : T.Obj) :
    IsHomBoundedAt T G X ↔ ∀ C : T.Obj, InThickGen T G C → IsHomBoundedAt T C X :=
  ⟨fun h C hC => part2 T G C X hC h, fun h => h G InThickGen.base⟩

private theorem deg1_shift_neg : gradedShift (.neg 0) deg1Obj = deg0Obj := by
  funext i
  dsimp only [gradedShift, deg1Obj, zAdd, zAddPos, zAddNeg]
  rw [zSucc_zPred]

private theorem part5_mut : MutuallyGenerate GradedF2Derived deg0Obj deg1Obj := by
  refine ⟨?_, ?_⟩
  · exact InThickGen.shift_pos InThickGen.base
  · have h : InThickGen GradedF2Derived deg1Obj (gradedShift (.neg 0) deg1Obj) :=
      InThickGen.shift_neg InThickGen.base
    rw [deg1_shift_neg] at h
    exact h

private theorem part5_iff (X : GradedObj) :
    IsCohomBounded X ↔ IsHomBoundedAt GradedF2Derived deg0Obj X := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk i => ?_⟩
    cases i with
    | zero =>
      dsimp only [GradedF2Derived, DualNumbersDerived, deg0Obj, gradedShift]
      rw [zAdd_zero_left]
      exact hN k hk
    | pos _ => rfl
    | neg _ => rfl
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have h0 := hN k hk .zero
    dsimp only [GradedF2Derived, DualNumbersDerived, deg0Obj, gradedShift] at h0
    rw [zAdd_zero_left] at h0
    exact h0

private theorem part5_deg0_cohom : IsCohomBounded deg0Obj := by
  refine ⟨0, fun i hi => ?_⟩
  cases i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | pos _ => rfl
  | neg _ => rfl

private theorem part5_deg0_hom : IsHomBoundedAt GradedF2Derived deg0Obj deg0Obj :=
  (part5_iff deg0Obj).mp part5_deg0_cohom

private theorem part5_unbounded_not : ¬ IsHomBoundedAt GradedF2Derived deg0Obj unboundedObj := by
  rintro ⟨N, hN⟩
  have h := hN (.pos N) (Nat.lt_succ_self N) .zero
  dsimp only [GradedF2Derived, deg0Obj, gradedShift, unboundedObj] at h
  cases h

private theorem part5_dual_not : ¬ IsHomBoundedAt DualNumbersDerived deg0Obj deg0Obj := by
  rintro ⟨N, hN⟩
  have h := hN (.neg N) (Nat.lt_succ_self N) .zero (.pos N) trivial
  dsimp only [GradedF2Derived, DualNumbersDerived, deg0Obj, gradedShift] at h
  rw [zAdd_pos_neg] at h
  cases h

end OMA.P_mo_184308

theorem OMA.solution : type_of% @OMA.S_mo_184308.main :=
  ⟨OMA.P_mo_184308.part1,
   OMA.P_mo_184308.part2,
   OMA.P_mo_184308.part3,
   OMA.P_mo_184308.part4,
   ⟨OMA.P_mo_184308.part5_mut,
    OMA.P_mo_184308.part5_iff,
    OMA.P_mo_184308.part5_deg0_hom,
    OMA.P_mo_184308.part5_unbounded_not,
    OMA.P_mo_184308.part5_deg0_cohom,
    OMA.P_mo_184308.part5_dual_not⟩⟩
