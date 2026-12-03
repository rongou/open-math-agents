import OMAStatements.S_oeis_a228559

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a228559_R1

open OMA.S_oeis_a228559 Matrix

open Classical in
/-- The Hankel matrix for Sophie Germain primes along the progression 5 modulo 6. -/
private noncomputable def hankel (shift k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if SG (6 * (i.val + j.val + shift) + 5) then 1 else 0

private theorem sg_support {p : ℕ} (h : SG p) : p = 2 ∨ p = 3 ∨ p % 6 = 5 := by
  rcases h.1.eq_two_or_odd with h2 | hodd
  · exact Or.inl h2
  by_cases h3 : p = 3
  · exact Or.inr (Or.inl h3)
  have hdiv : ¬ 3 ∣ p := by
    intro hd
    rcases h.1.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  have hdiv' : ¬ 3 ∣ (2 * p + 1) := by
    intro hd
    have hp := h.1.two_le
    rcases h.2.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · omega
  refine Or.inr (Or.inr ?_)
  have hodd' : p % 6 % 2 = 1 :=
    (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).trans hodd
  have hcases : p % 6 = 1 ∨ p % 6 = 3 ∨ p % 6 = 5 := by omega
  rcases hcases with h₁ | h₃ | h₅
  · exact (hdiv' ⟨4 * (p / 6) + 1, by omega⟩).elim
  · exact (hdiv ⟨2 * (p / 6) + 1, by omega⟩).elim
  · exact h₅

-- There are three pairs of residue classes, in slots (0,5), (1,6), (2,7).
-- Slots 3 and 4 account for an extra first index in an unbalanced pair.
private def singletonSlot (b : Fin 8) : Bool := b == 3 || b == 4

private def extra (r : Fin 5) (b : Fin 8) : ℕ :=
  ![if r = 4 then 1 else 0, if 3 ≤ r.val then 1 else 0, 0,
    if 0 < r.val ∧ r.val < 4 then 1 else 0, if r = 2 then 1 else 0,
    if r = 4 then 1 else 0, if 3 ≤ r.val then 1 else 0, 0] b

private def blockSize (m : ℕ) (r : Fin 5) (b : Fin 8) : ℕ :=
  (if singletonSlot b then 0 else m) + extra r b

private def active (r : Fin 5) (b : Fin 8) : Bool :=
  !singletonSlot b || decide (0 < extra r b)

-- An index of local coordinate j in a slot starts at code + 6*j (zero-based).
-- Code 6 or 7 skips the exceptional first index of its residue class.
-- Each ordinary column slot takes the residue class paired with its row slot.
-- For an unbalanced pair, the earlier row slot takes the smaller class.
-- At r = 2, interchanging the two singleton columns makes those slots triangular.
private def code (r : Fin 5) (b : Fin 8) (col : Bool) : ℕ :=
  if r = 0 ∨ r = 4 then
    if col then ![3, 2, 5, 0, 1, 0, 1, 4] b else ![0, 1, 4, 0, 1, 3, 2, 5] b
  else if r = 2 then
    if col then ![6, 7, 5, 1, 0, 3, 2, 4] b else ![3, 2, 4, 0, 1, 6, 7, 5] b
  else
    if col then ![6, 2, 5, 0, 1, 3, 1, 4] b else ![3, 1, 4, 0, 1, 6, 2, 5] b

private def shift (r : Fin 5) (b : Fin 8) : ℕ :=
  ![if 0 < r.val ∧ r.val < 4 then 1 else 0, if r = 2 then 1 else 0, 1, 0, 0,
    if 0 < r.val ∧ r.val < 4 then 1 else 0, if r = 2 then 1 else 0, 1] b

set_option maxRecDepth 20000 in
private theorem singletonData :
    ∀ (r : Fin 5) (b : Fin 8) (col : Bool), singletonSlot b = true →
      extra r b ≤ 1 ∧ (active r b = true → code r b col < r.val) := by
  decide

set_option maxRecDepth 20000 in
private theorem ordinaryData :
    ∀ (r : Fin 5) (b : Fin 8) (col : Bool), singletonSlot b = false →
      code r b col / 6 + extra r b ≤ 1 ∧
      (code r b col / 6 + extra r b = 1 → code r b col % 6 < r.val) := by
  decide

set_option maxRecDepth 20000 in
private theorem sharedResidue :
    ∀ (r : Fin 5) (a b : Fin 8) (col : Bool),
      active r a = true → active r b = true → a ≠ b →
      code r a col % 6 = code r b col % 6 →
      (singletonSlot a = true ∧ code r a col / 6 < code r b col / 6) ∨
      (singletonSlot b = true ∧ code r b col / 6 < code r a col / 6) := by
  decide

set_option maxRecDepth 20000 in
private theorem lowerData :
    ∀ (r : Fin 5) (a b : Fin 8),
      active r a = true → active r b = true → b < a →
      4 ≤ code r a false + code r b true + 2 ∧
      (code r a false + code r b true + 2) % 6 ≠ 5 := by
  decide

set_option maxRecDepth 20000 in
private theorem diagonalData :
    ∀ (r : Fin 5) (b : Fin 8), singletonSlot b = false →
      code r b false + code r b true + 2 = 6 * shift r b + 5 ∧
      shift r b ≤ 1 ∧ (shift r b = 0 → 56 ≤ 54 + r.val → 0 < extra r b) := by
  decide

set_option maxRecDepth 20000 in
private theorem middleData :
    ∀ (r : Fin 5) (b : Fin 8), singletonSlot b = true → active r b = true →
      code r b false + code r b true + 2 = 2 ∨
      code r b false + code r b true + 2 = 3 := by
  decide

private theorem slot_active {m : ℕ} {r : Fin 5} {b : Fin 8} (j : Fin (blockSize m r b)) :
    active r b = true := by
  have hj := j.isLt
  cases hs : singletonSlot b
  · simp [active, hs]
  · simp_all [active, blockSize]
    omega

private theorem index_bound {m : ℕ} {r : Fin 5} {b : Fin 8}
    (j : Fin (blockSize m r b)) (col : Bool) :
    6 * j.val + code r b col < 6 * m + r.val := by
  have hj := j.isLt
  cases hs : singletonSlot b
  · obtain ⟨hd, ht⟩ := ordinaryData r b col hs
    simp only [blockSize, hs, Bool.false_eq_true, if_false] at hj
    omega
  · obtain ⟨hd, ht⟩ := singletonData r b col hs
    simp [blockSize, hs] at hj
    have hc := ht (slot_active j)
    omega

private def address (m : ℕ) (r : Fin 5) (col : Bool)
    (x : Σ b : Fin 8, Fin (blockSize m r b)) : Fin (6 * m + r.val) :=
  ⟨6 * x.2.val + code r x.1 col, index_bound x.2 col⟩

private theorem address_injective (m : ℕ) (r : Fin 5) (col : Bool) :
    Function.Injective (address m r col) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have he : 6 * i.val + code r a col = 6 * j.val + code r b col := congrArg Fin.val h
  by_cases hab : a = b
  · subst b
    have hij : i = j := Fin.ext (by omega)
    subst j
    rfl
  · have hr : code r a col % 6 = code r b col % 6 := by omega
    rcases sharedResidue r a b col (slot_active i) (slot_active j) hab hr with
      ⟨hs, hskip⟩ | ⟨hs, hskip⟩
    · have hi := i.isLt
      have hd := (singletonData r a col hs).1
      simp [blockSize, hs] at hi
      omega
    · have hj := j.isLt
      have hd := (singletonData r b col hs).1
      simp [blockSize, hs] at hj
      omega

private theorem address_card (m : ℕ) (r : Fin 5) :
    Fintype.card (Σ b : Fin 8, Fin (blockSize m r b)) = 6 * m + r.val := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  fin_cases r <;> simp [Fin.sum_univ_succ, blockSize, singletonSlot, extra] <;> omega

private noncomputable def indexEquiv (m : ℕ) (r : Fin 5) (col : Bool) :
    (Σ b : Fin 8, Fin (blockSize m r b)) ≃ Fin (6 * m + r.val) :=
  Equiv.ofBijective (address m r col)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨address_injective m r col, by rw [address_card, Fintype.card_fin]⟩)

open Classical in
private noncomputable def arranged (m : ℕ) (r : Fin 5) :
    Matrix (Σ b : Fin 8, Fin (blockSize m r b)) (Σ b : Fin 8, Fin (blockSize m r b)) ℤ :=
  (M (6 * m + r.val)).submatrix (indexEquiv m r false) (indexEquiv m r true)

open Classical in
private theorem arranged_entry {m : ℕ} {r : Fin 5} {a b : Fin 8}
    (i : Fin (blockSize m r a)) (j : Fin (blockSize m r b)) :
    arranged m r ⟨a, i⟩ ⟨b, j⟩ =
      if SG (6 * i.val + code r a false + 1 + (6 * j.val + code r b true + 1))
        then 1 else 0 := rfl

private theorem arranged_triangular (m : ℕ) (r : Fin 5) :
    (arranged m r).BlockTriangular (fun x => x.1) := by
  classical
  rintro ⟨a, i⟩ ⟨b, j⟩ hab
  rw [arranged_entry, if_neg]
  intro h
  obtain ⟨hmin, hmod⟩ := lowerData r a b (slot_active i) (slot_active j) hab
  rcases sg_support h with h' | h' | h' <;> omega

private theorem ordinary_size {m : ℕ} {r : Fin 5} {b : Fin 8}
    (hn : 55 < 6 * m + r.val) (hs : singletonSlot b = false) :
    9 ≤ blockSize m r b ∧ (shift r b = 0 → 10 ≤ blockSize m r b) := by
  have hr := r.isLt
  obtain ⟨_, _, hh⟩ := diagonalData r b hs
  simp only [blockSize, hs, Bool.false_eq_true, if_false]
  constructor
  · omega
  · intro hz
    by_cases hm : m = 9
    · have he := hh hz (by omega)
      omega
    · omega

private theorem block_det {m : ℕ} {r : Fin 5} (hn : 55 < 6 * m + r.val)
    (h₁ : ∀ k : ℕ, 10 ≤ k → (hankel 0 k).det ≠ 0)
    (h₂ : ∀ k : ℕ, 9 ≤ k → (hankel 1 k).det ≠ 0) (b : Fin 8) :
    ((arranged m r).submatrix (Sigma.mk b) (Sigma.mk b)).det ≠ 0 := by
  classical
  cases hs : singletonSlot b
  · obtain ⟨hd, ht, _⟩ := diagonalData r b hs
    have hEq : (arranged m r).submatrix (Sigma.mk b) (Sigma.mk b) =
        hankel (shift r b) (blockSize m r b) := by
      ext i j
      rw [submatrix_apply, arranged_entry]
      unfold hankel
      rw [of_apply]
      congr 2
      omega
    rw [hEq]
    have hsz := ordinary_size hn hs
    by_cases hz : shift r b = 0
    · rw [hz]
      exact h₁ _ (hsz.2 hz)
    · have ho : shift r b = 1 := by omega
      rw [ho]
      exact h₂ _ hsz.1
  · have hEq : (arranged m r).submatrix (Sigma.mk b) (Sigma.mk b) = 1 := by
      ext i j
      have hi := i.isLt
      have hj := j.isLt
      have he := (singletonData r b false hs).1
      simp [blockSize, hs] at hi hj
      have hi₀ : i.val = 0 := by omega
      have hj₀ : j.val = 0 := by omega
      have hij : i = j := Fin.ext (by omega)
      subst j
      rw [submatrix_apply, arranged_entry, Matrix.one_apply_eq, if_pos]
      rcases middleData r b hs (slot_active i) with h' | h'
      · have hsum : 6 * i.val + code r b false + 1 + (6 * i.val + code r b true + 1) = 2 := by omega
        rw [hsum]
        exact ⟨by decide, by decide⟩
      · have hsum : 6 * i.val + code r b false + 1 + (6 * i.val + code r b true + 1) = 3 := by omega
        rw [hsum]
        exact ⟨by decide, by decide⟩
    rw [hEq, det_one]
    exact one_ne_zero

/-- Nonsingularity of the unshifted Hankel matrices of order at least ten. -/
def H1 : Prop := ∀ k : ℕ, 10 ≤ k → (hankel 0 k).det ≠ 0

/-- Nonsingularity of the once-shifted Hankel matrices of order at least nine. -/
def H2 : Prop := ∀ k : ℕ, 9 ≤ k → (hankel 1 k).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228559.main := by
  classical
  intro h₁ h₂ n hn hnmod
  let m := n / 6
  let r : Fin 5 := ⟨n % 6, by omega⟩
  have he : 6 * m + r.val = n := by dsimp [m, r]; omega
  rw [← he] at hn ⊢
  have hd : (arranged m r).det ≠ 0 := by
    rw [(arranged_triangular m r).det_fintype]
    refine Finset.prod_ne_zero_iff.mpr fun b _ => ?_
    let e : Fin (blockSize m r b) ≃ {x : Σ c : Fin 8, Fin (blockSize m r c) // x.1 = b} :=
      { toFun := fun i => ⟨⟨b, i⟩, rfl⟩
        invFun := fun x => x.2 ▸ x.1.2
        left_inv := fun i => rfl
        right_inv := by
          rintro ⟨⟨c, i⟩, h⟩
          change c = b at h
          subst c
          rfl }
    rw [← det_submatrix_equiv_self e]
    exact block_det hn h₁ h₂ b
  intro hz
  apply hd
  apply abs_eq_zero.mp
  unfold arranged
  rw [abs_det_submatrix_equiv_equiv, hz, abs_zero]

end OMA.R_oeis_a228559_R1
