import OMAStatements.S_mo_265370

/- Crux. For every n r k : ℕ, let g = xorValue (labels n r k).
For every x < 2^k the following conjunction holds.
  ∀ y < 2^k, g (x ^^^ y) = g x ^^^ g y
  and ∀ y < x, allowed n r (x ^^^ y) = true → g y ≠ g x
  and ∀ v < g x, ∃ y < x, allowed n r (x ^^^ y) = true ∧ g y = v.
The two halves at k+1 use the same lower bits. In the upper half a
smaller value can be reached by reducing one of the two XOR summands. -/

open OMA.S_mo_265370

namespace BitBlocks

private structure Valid (n r k : ℕ) (g : ℕ → ℕ) : Prop where
  linear : ∀ x < 2^k, ∀ y < 2^k, g (x ^^^ y) = g x ^^^ g y
  separate : ∀ x < 2^k, ∀ y < x, allowed n r (x ^^^ y) = true → g y ≠ g x
  reach : ∀ x < 2^k, ∀ v < g x, ∃ y < x, allowed n r (x ^^^ y) = true ∧ g y = v

private lemma topBit {k x : ℕ} (hx : x < 2^k) : 2^k ^^^ x = 2^k + x := by
  have hd : (2^k ^^^ x) / 2^k = 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos k), Nat.div_eq_of_lt hx,
      Nat.xor_zero]
  have hm : (2^k ^^^ x) % 2^k = x := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.mod_eq_of_lt hx, Nat.zero_xor]
  have h := Nat.mod_add_div (2^k ^^^ x) (2^k)
  rw [hd, hm, Nat.mul_one] at h
  exact h.symm.trans (Nat.add_comm _ _)

private lemma halves {k z : ℕ} (hz : z < 2^(k+1)) :
    z < 2^k ∨ ∃ x < 2^k, z = 2^k ^^^ x := by
  rw [pow_succ] at hz
  by_cases h : z < 2^k
  · exact Or.inl h
  · have hx : z - 2^k < 2^k := by omega
    exact Or.inr ⟨z - 2^k, hx, by rw [topBit hx]; omega⟩

private lemma pair (p x y : ℕ) :
    (p ^^^ x) ^^^ (p ^^^ y) = x ^^^ y := by
  rw [Nat.xor_assoc, Nat.xor_left_comm x p y, Nat.xor_xor_cancel_left]

-- The only new information needed is the mex property at the position 2^k.
private lemma extendBlock {n r k a : ℕ} {g G : ℕ → ℕ}
    (prev : Valid n r k g)
    (low : ∀ x < 2^k, G x = g x)
    (high : ∀ x < 2^k, G (2^k ^^^ x) = a ^^^ g x)
    (excluded : ∀ y < 2^k, allowed n r (2^k ^^^ y) = true → g y ≠ a)
    (cover : ∀ t < a, ∃ y < 2^k, allowed n r (2^k ^^^ y) = true ∧ g y = t) :
    Valid n r (k+1) G := by
  constructor
  · intro x hx y hy
    rcases halves hx with hx | ⟨u, hu, rfl⟩ <;>
      rcases halves hy with hy | ⟨v, hv, rfl⟩
    · rw [low _ (Nat.xor_lt_two_pow hx hy), low _ hx, low _ hy, prev.linear x hx y hy]
    · rw [Nat.xor_left_comm x, high _ (Nat.xor_lt_two_pow hx hv), low _ hx, high _ hv,
        prev.linear x hx v hv, Nat.xor_left_comm a]
    · rw [Nat.xor_assoc, high _ (Nat.xor_lt_two_pow hu hy), high _ hu, low _ hy,
        prev.linear u hu y hy, Nat.xor_assoc]
    · rw [pair, low _ (Nat.xor_lt_two_pow hu hv), high _ hu, high _ hv,
        prev.linear u hu v hv, pair]
  · intro x hx y hy hmove heq
    rcases halves hx with hx | ⟨u, hu, rfl⟩
    · rw [low _ (hy.trans hx), low _ hx] at heq
      exact prev.separate x hx y hy hmove heq
    · rcases halves (hy.trans hx) with hyl | ⟨v, hv, rfl⟩
      · -- Equal values across the halves would give the excluded value at u ^^^ y.
        rw [low _ hyl, high _ hu] at heq
        rw [Nat.xor_assoc] at hmove
        apply excluded _ (Nat.xor_lt_two_pow hu hyl) hmove
        rw [prev.linear u hu y hyl, heq, Nat.xor_left_comm, Nat.xor_self, Nat.xor_zero]
      · rw [topBit hu, topBit hv] at hy
        rw [pair] at hmove
        rw [high _ hv, high _ hu, Nat.xor_right_inj] at heq
        exact prev.separate u hu v (by omega) hmove heq
  · intro x hx t ht
    rcases halves hx with hx | ⟨u, hu, rfl⟩
    · rw [low _ hx] at ht
      obtain ⟨y, hy, hmove, heq⟩ := prev.reach x hx t ht
      exact ⟨y, hy, hmove, (low y (hy.trans hx)).trans heq⟩
    · rw [high _ hu] at ht
      rcases Nat.lt_xor_cases ht with ha | hg
      · -- Reduce a by toggling the top bit and translating the mex witness by u.
        obtain ⟨v, hv, hmove, heq⟩ := cover _ ha
        have huv := Nat.xor_lt_two_pow hu hv
        refine ⟨u ^^^ v, ?_, ?_, ?_⟩
        · rw [topBit hu]
          omega
        · rw [Nat.xor_assoc, Nat.xor_xor_cancel_left]
          exact hmove
        · rw [low _ huv, prev.linear u hu v hv, heq, Nat.xor_comm t, Nat.xor_xor_cancel_left]
      · -- Reduce g u by lifting an old move with the top bit unchanged.
        obtain ⟨v, hv, hmove, heq⟩ := prev.reach u hu _ hg
        refine ⟨2^k ^^^ v, ?_, ?_, ?_⟩
        · rw [topBit (hv.trans hu), topBit hu]
          omega
        · rw [pair]
          exact hmove
        · rw [high _ (hv.trans hu), heq, Nat.xor_comm t, Nat.xor_xor_cancel_left]

private lemma width (n r k : ℕ) : (labels n r k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private lemma allBlocks (n r k : ℕ) : Valid n r k (xorValue (labels n r k)) := by
  induction k with
  | zero =>
    constructor
    · intro x hx y hy
      simp [labels, xorValue]
    · intro x hx y hy
      rw [pow_zero] at hx
      omega
    · intro x hx t ht
      simp [labels, xorValue] at ht
  | succ k ih =>
    let g := xorValue (labels n r k)
    let S := ((Finset.range (2^k)).filter (fun y => allowed n r (2^k ^^^ y))).image g
    have mem (t : ℕ) : t ∈ S ↔
        ∃ y < 2^k, allowed n r (2^k ^^^ y) = true ∧ g y = t := by
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range, and_assoc]
    apply extendBlock (a := mex S) ih
    · intro x hx
      rw [labels, xorValue, width, if_pos hx]
    · intro x hx
      rw [labels, xorValue, width, topBit hx, if_neg (by omega), Nat.add_sub_cancel_left]
    · intro y hy hmove heq
      exact Nat.find_spec (Infinite.exists_notMem_finset S) ((mem _).mpr ⟨y, hy, hmove, heq⟩)
    · intro t ht
      apply (mem t).mp
      exact of_not_not (Nat.find_min (Infinite.exists_notMem_finset S) ht)

-- The image counted by the Boolean test is the range of the linear map over F₂.
private lemma rankTest (n r m : ℕ) :
    allowed n r m = true ↔ (board n m).rank ≤ r := by
  classical
  let B := board n m
  let U := B.mulVecLin.range
  have imageCard : Fintype.card U = (Finset.univ.image B.mulVec).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine Equiv.subtypeEquivRight (fun v => ?_)
    change (∃ w, B.mulVecLin w = v) ↔ v ∈ Finset.univ.image B.mulVec
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Matrix.mulVecLin_apply]
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card] at imageCard
  unfold allowed
  rw [decide_eq_true_eq, ← imageCard, Nat.pow_le_pow_iff_right (by omega : 1 < 2)]
  rfl

end BitBlocks

open BitBlocks

theorem OMA.solution : type_of% @OMA.S_mo_265370.main := by
  intro n r _ x hx
  have h := allBlocks n r (n*n)
  constructor
  · intro y hy hmove
    exact h.separate x hx y hy ((rankTest n r _).mpr hmove)
  · intro v hv
    obtain ⟨y, hy, hmove, heq⟩ := h.reach x hx v hv
    exact ⟨y, hy, (rankTest n r _).mp hmove, heq⟩
