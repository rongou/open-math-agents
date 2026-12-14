import OMAReductions.R_OeisA228552_conjecture_R1
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Half-size Hankel determinants for the prime-sum tail

The parity block argument of Sun (https://oeis.org/A228591) splits the matrix into
two parities. One column permutation gives a square in even dimension. In odd
dimension the unique within-parity prime sum is 2 and contributes its cofactor.
The reduced determinants have different starting sums, 3 and 5.
-/

namespace PrimeSumMatrix
open Matrix

theorem abs_det_equal_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) : |(fromBlocks A B Bᵀ 0).det| = B.det ^ 2 := by
  let e : ι ⊕ ι ≃ ι ⊕ ι := Equiv.sumComm ι ι
  let M := fromBlocks A B Bᵀ 0
  have hswap : M.submatrix (Equiv.refl _) e = fromBlocks B A 0 Bᵀ := by
    ext i j
    cases i <;> cases j <;> rfl
  calc
    |M.det| = |(M.submatrix (Equiv.refl _) e).det| :=
      (abs_det_submatrix_equiv_equiv (Equiv.refl _) e M).symm
    _ = B.det ^ 2 := by
      rw [hswap, det_fromBlocks_zero₂₁, det_transpose, ← pow_two, abs_of_nonneg (sq_nonneg _)]

end PrimeSumMatrix


namespace PrimeSumMatrix

/-- An off-diagonal block matrix with a larger first block has zero determinant. -/
theorem det_fromBlocks_zero_of_card_lt {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ R) (C : Matrix κ ι R)
    (hcard : Fintype.card κ < Fintype.card ι) : (Matrix.fromBlocks 0 B C 0).det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hentry : ∃ a b : ι, σ (Sum.inl a) = Sum.inl b := by
    by_contra hn
    have hr (a : ι) : ∃ b : κ, σ (Sum.inl a) = Sum.inr b := by
      cases hs : σ (Sum.inl a) with
      | inl b => exact (hn ⟨a, b, hs⟩).elim
      | inr b => exact ⟨b, rfl⟩
    let f : ι → κ := fun a => Classical.choose (hr a)
    have hf (a : ι) : σ (Sum.inl a) = Sum.inr (f a) := Classical.choose_spec (hr a)
    have hinj : Function.Injective f := by
      intro a b hab
      apply Sum.inl.inj
      apply σ.injective
      rw [hf a, hf b, hab]
    exact hcard.not_ge (Fintype.card_le_of_injective f hinj)
  obtain ⟨a, b, hab⟩ := hentry
  rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) ?_, smul_zero]
  rw [hab, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]

end PrimeSumMatrix


namespace PrimeSumMatrix

open Matrix

/-- A single entry in the larger diagonal block contributes its cofactor. -/
theorem det_odd_blocks {R : Type*} [CommRing R] {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin k) R) :
    (fromBlocks (single 0 0 1) B Bᵀ 0).det =
      (fromBlocks 0 (B.submatrix Fin.succ id) (B.submatrix Fin.succ id)ᵀ 0).det := by
  classical
  let M := fromBlocks (single 0 0 1) B Bᵀ 0
  let N := fromBlocks 0 B Bᵀ 0
  let A := B.submatrix Fin.succ id
  let a : Fin (k + 1) ⊕ Fin k := Sum.inl 0
  let u : (Fin (k + 1) ⊕ Fin k) → R := fun j => if j = a then 1 else 0
  have hN : N.det = 0 := det_fromBlocks_zero_of_card_lt B Bᵀ (by simp)
  have hM : N.updateRow a (N a + u) = M := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [M, N, a, u, Matrix.updateRow_apply, hi, hj, eq_comm]
    · by_cases hi : i = 0 <;> simp [M, N, a, u, Matrix.updateRow_apply, hi]
    · simp [M, N, a, Matrix.updateRow_apply]
    · simp [M, N, a, Matrix.updateRow_apply]
  have hsplit : M.det = (N.updateRow a u).det := by
    rw [← hM, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hN, zero_add]
  let e : PUnit.{1} ⊕ (Fin k ⊕ Fin k) ≃ Fin (k + 1) ⊕ Fin k :=
    (Equiv.sumAssoc PUnit.{1} (Fin k) (Fin k)).symm.trans
      (((Equiv.sumComm PUnit.{1} (Fin k)).trans
        ((Equiv.optionEquivSumPUnit (Fin k)).symm.trans (finSuccEquiv k).symm)).sumCongr
        (Equiv.refl (Fin k)))
  have e0 (i : PUnit.{1}) : e (Sum.inl i) = a := by cases i; simp [e, a]
  have eL (i : Fin k) : e (Sum.inr (Sum.inl i)) = Sum.inl i.succ := by simp [e]
  have eR (i : Fin k) : e (Sum.inr (Sum.inr i)) = Sum.inr i := by simp [e]
  let C : Matrix (Fin k ⊕ Fin k) PUnit.{1} R := fun i _ => N (e (Sum.inr i)) a
  have hblocks : (N.updateRow a u).submatrix e e =
      fromBlocks (1 : Matrix PUnit.{1} PUnit.{1} R) 0 C (fromBlocks 0 A Aᵀ 0) := by
    ext i j
    rcases i with ⟨⟩ | i | i <;> rcases j with ⟨⟩ | j | j <;>
      simp [e0, eL, eR, C, A, N, a, u, Matrix.fromBlocks, Matrix.updateRow_apply]
  change M.det = _
  rw [hsplit, ← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]

/-- The odd block determinant reduces to the corresponding equal-block determinant. -/
theorem abs_det_odd_blocks {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℤ)
    (hEven : ∀ A B : Matrix (Fin k) (Fin k) ℤ, |(fromBlocks A B Bᵀ 0).det| = B.det ^ 2) :
    |(fromBlocks (single 0 0 1) B Bᵀ 0).det| = (B.submatrix Fin.succ id).det ^ 2 := by
  rw [det_odd_blocks]
  exact hEven 0 (B.submatrix Fin.succ id)

end PrimeSumMatrix

namespace PrimeSumMatrix

open Matrix

private theorem exists_parity_equiv (n l r : ℕ) (hl : l = (n + 1) / 2) (hr : r = n / 2) :
    ∃ e : Fin l ⊕ Fin r ≃ Fin n,
      (∀ i : Fin l, (e (.inl i)).val = 2 * i.val) ∧
      (∀ j : Fin r, (e (.inr j)).val = 2 * j.val + 1) := by
  let encode : Fin l ⊕ Fin r → Fin n := fun
    | .inl i => ⟨2 * i.val, by have hi := i.isLt; omega⟩
    | .inr j => ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩
  let decode : Fin n → Fin l ⊕ Fin r := fun i =>
    if h : i.val % 2 = 0 then .inl ⟨i.val / 2, by have hi := i.isLt; omega⟩
    else .inr ⟨i.val / 2, by have hi := i.isLt; omega⟩
  have hleft : Function.LeftInverse decode encode := by
    intro i
    cases i with
    | inl i =>
      dsimp only [decode, encode]
      rw [dif_pos (show (2 * i.val) % 2 = 0 by omega)]
      apply congrArg Sum.inl
      apply Fin.ext
      change (2 * i.val) / 2 = i.val
      omega
    | inr j =>
      dsimp only [decode, encode]
      rw [dif_neg (show (2 * j.val + 1) % 2 ≠ 0 by omega)]
      apply congrArg Sum.inr
      apply Fin.ext
      change (2 * j.val + 1) / 2 = j.val
      omega
  have hright : Function.RightInverse decode encode := by
    intro i
    dsimp only [decode, encode]
    split_ifs with h
    · apply Fin.ext
      change 2 * (i.val / 2) = i.val
      omega
    · apply Fin.ext
      change 2 * (i.val / 2) + 1 = i.val
      omega
  exact ⟨⟨encode, decode, hleft, hright⟩, fun _ => rfl, fun _ => rfl⟩

private theorem right_block_zero (i j : ℕ) : ¬ Nat.Prime ((2 * i + 1) + (2 * j + 1) + 2) := by
  intro hp
  rcases hp.eq_two_or_odd with heq | hodd <;> omega

theorem abs_det_even_of_entries (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ)
    (hB : ∀ i j, B i j = if Nat.Prime (2 * (i.val + j.val) + 3) then 1 else 0) :
    |(OeisA69191.primeMatrix ℤ (2 * k)).det| = B.det ^ 2 := by
  obtain ⟨e, he, ho⟩ := exists_parity_equiv (2 * k) k k (by omega) (by omega)
  let M := OeisA69191.primeMatrix ℤ (2 * k)
  let A : Matrix (Fin k) (Fin k) ℤ := fun i j => M (e (.inl i)) (e (.inl j))
  have hb : M.submatrix e e = fromBlocks A B Bᵀ 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · change (if Nat.Prime ((e (.inl i)).val + (e (.inr j)).val + 2) then (1 : ℤ) else 0) = B i j
      rw [he i, ho j, hB i j]
      rw [show 2 * i.val + (2 * j.val + 1) + 2 = 2 * (i.val + j.val) + 3 by omega]
    · change (if Nat.Prime ((e (.inr i)).val + (e (.inl j)).val + 2) then (1 : ℤ) else 0) = B j i
      rw [ho i, he j, hB j i]
      rw [show (2 * i.val + 1) + 2 * j.val + 2 = 2 * (j.val + i.val) + 3 by omega]
    · change (if Nat.Prime ((e (.inr i)).val + (e (.inr j)).val + 2) then (1 : ℤ) else 0) = 0
      rw [ho i, ho j, if_neg (right_block_zero i.val j.val)]
  calc
    |M.det| = |(M.submatrix e e).det| := congrArg abs (det_submatrix_equiv_self e M).symm
    _ = B.det ^ 2 := by rw [hb, abs_det_equal_blocks]

theorem abs_det_odd_of_entries (k : ℕ) (C : Matrix (Fin k) (Fin k) ℤ)
    (hC : ∀ i j, C i j = if Nat.Prime (2 * (i.val + j.val) + 5) then 1 else 0) :
    |(OeisA69191.primeMatrix ℤ (2 * k + 1)).det| = C.det ^ 2 := by
  obtain ⟨e, he, ho⟩ := exists_parity_equiv (2 * k + 1) (k + 1) k (by omega) (by omega)
  let M := OeisA69191.primeMatrix ℤ (2 * k + 1)
  let B : Matrix (Fin (k + 1)) (Fin k) ℤ := fun i j =>
    if Nat.Prime (2 * (i.val + j.val) + 3) then 1 else 0
  have hb : M.submatrix e e = fromBlocks (Matrix.single 0 0 1) B Bᵀ 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change (if Nat.Prime ((e (.inl i)).val + (e (.inl j)).val + 2) then (1 : ℤ) else 0) =
        Matrix.single 0 0 1 i j
      rw [he i, he j, Matrix.single_apply]
      have hprime : Nat.Prime (2 * i.val + 2 * j.val + 2) ↔ 0 = i ∧ 0 = j := by
        constructor
        · intro hp
          have ht := hp.eq_two_or_odd.resolve_right (by omega)
          constructor <;> apply Fin.ext <;> change 0 = _ <;> omega
        · rintro ⟨rfl, rfl⟩
          exact Nat.prime_two
      simp only [hprime]
    · change (if Nat.Prime ((e (.inl i)).val + (e (.inr j)).val + 2) then (1 : ℤ) else 0) =
        if Nat.Prime (2 * (i.val + j.val) + 3) then 1 else 0
      rw [he i, ho j]
      rw [show 2 * i.val + (2 * j.val + 1) + 2 = 2 * (i.val + j.val) + 3 by omega]
    · change (if Nat.Prime ((e (.inr i)).val + (e (.inl j)).val + 2) then (1 : ℤ) else 0) =
        if Nat.Prime (2 * (j.val + i.val) + 3) then 1 else 0
      rw [ho i, he j]
      rw [show (2 * i.val + 1) + 2 * j.val + 2 = 2 * (j.val + i.val) + 3 by omega]
    · change (if Nat.Prime ((e (.inr i)).val + (e (.inr j)).val + 2) then (1 : ℤ) else 0) = 0
      rw [ho i, ho j, if_neg (right_block_zero i.val j.val)]
  have hminor : B.submatrix Fin.succ id = C := by
    ext i j
    rw [hC]
    change (if Nat.Prime (2 * (i.val + 1 + j.val) + 3) then (1 : ℤ) else 0) = _
    rw [show 2 * (i.val + 1 + j.val) + 3 = 2 * (i.val + j.val) + 5 by omega]
  calc
    |M.det| = |(M.submatrix e e).det| := congrArg abs (det_submatrix_equiv_self e M).symm
    _ = C.det ^ 2 := by rw [hb, abs_det_odd_blocks B abs_det_equal_blocks, hminor]

theorem sequence_eq_natAbs_of_abs_det (n : ℕ) (d : ℤ)
    (hd : |(OeisA69191.primeMatrix ℤ n).det| = d ^ 2) : OeisA228552.a n = d.natAbs := by
  have h := congrArg Int.natAbs hd
  rw [Int.natAbs_abs, Int.natAbs_pow] at h
  rw [OeisA228552.a, OeisA69191.a, h, Nat.sqrt_eq']

end PrimeSumMatrix

namespace OMA.R_OeisA228552_conjecture_R1_H2_R1

open Matrix

/-- Even orders above 400 use the Hankel matrix starting at 3. -/
def H1 : Prop :=
  ∀ k : ℕ, 200 < k →
    Matrix.det (fun i j : Fin k => if Nat.Prime (2 * (i.val + j.val) + 3) then (1 : ℤ) else 0) ≠ 0

/-- Odd orders above 400 use the Hankel matrix starting at 5. -/
def H2 : Prop :=
  ∀ k : ℕ, 200 ≤ k →
    Matrix.det (fun i j : Fin k => if Nat.Prime (2 * (i.val + j.val) + 5) then (1 : ℤ) else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA228552_conjecture_R1.H2 := by
  intro he ho n hn
  let k := n / 2
  by_cases h : n % 2 = 0
  · have heq : n = 2 * k := by dsimp [k]; omega
    have hk : 200 < k := by omega
    let B : Matrix (Fin k) (Fin k) ℤ := fun i j =>
      if Nat.Prime (2 * (i.val + j.val) + 3) then 1 else 0
    have hdet := PrimeSumMatrix.abs_det_even_of_entries k B (fun _ _ => rfl)
    rw [heq, PrimeSumMatrix.sequence_eq_natAbs_of_abs_det _ _ hdet]
    exact Nat.pos_of_ne_zero (fun hz => he k hk (Int.natAbs_eq_zero.mp hz))
  · have heq : n = 2 * k + 1 := by dsimp [k]; omega
    have hk : 200 ≤ k := by omega
    let C : Matrix (Fin k) (Fin k) ℤ := fun i j =>
      if Nat.Prime (2 * (i.val + j.val) + 5) then 1 else 0
    have hdet := PrimeSumMatrix.abs_det_odd_of_entries k C (fun _ _ => rfl)
    rw [heq, PrimeSumMatrix.sequence_eq_natAbs_of_abs_det _ _ hdet]
    exact Nat.pos_of_ne_zero (fun hz => ho k hk (Int.natAbs_eq_zero.mp hz))

end OMA.R_OeisA228552_conjecture_R1_H2_R1
