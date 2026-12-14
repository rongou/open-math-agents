import OMAStatements.S_mo_469231
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

open OMA.S_mo_469231

-- ============================================================
-- Section 0: Transport of Frobenius property and Basis along AlgEquiv
-- ============================================================

private theorem isFrobeniusAlg_of_algEquiv {A B : Type*}
    [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (e : A ≃ₐ[ℚ] B) (hB : IsFrobeniusAlg B) : IsFrobeniusAlg A := by
  rcases hB with ⟨lamB, PhiB, hPhiB⟩
  let lamA : A →ₗ[ℚ] ℚ := lamB.comp e.toLinearMap
  let dualEquiv : (B →ₗ[ℚ] ℚ) ≃ₗ[ℚ] (A →ₗ[ℚ] ℚ) :=
    { toFun := fun f => f.comp e.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => g.comp e.symm.toLinearMap
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  let PhiA : A ≃ₗ[ℚ] (A →ₗ[ℚ] ℚ) := (e.toLinearEquiv.trans PhiB).trans dualEquiv
  refine ⟨lamA, PhiA, fun u v => ?_⟩
  change PhiB (e u) (e v) = lamB (e (u * v))
  rw [hPhiB, map_mul e]

private noncomputable def basis_of_algEquiv {ι A B : Type*}
    [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (e : A ≃ₐ[ℚ] B) (b : Module.Basis ι ℚ B) : Module.Basis ι ℚ A :=
  b.map e.symm.toLinearEquiv

-- ============================================================
-- Section 1: Dihedral family Q<x, y> / (x^2, y^2, (x + y)^m)
-- ============================================================

private inductive DihedralIdx (m : ℕ) : Type
  | one : DihedralIdx m
  | top : DihedralIdx m
  | word : Bool → Fin (m - 1) → DihedralIdx m
  deriving DecidableEq

private def dihedralIdxEquivFin (m : ℕ) (hm : 1 ≤ m) : DihedralIdx m ≃ Fin (2 * m) where
  toFun
    | .one => ⟨0, by omega⟩
    | .top => ⟨1, by omega⟩
    | .word false k => ⟨2 + k.1, by omega⟩
    | .word true k => ⟨2 + (m - 1) + k.1, by omega⟩
  invFun i :=
    if h0 : i.1 = 0 then .one
    else if h1 : i.1 = 1 then .top
    else if h2 : i.1 < 2 + (m - 1) then .word false ⟨i.1 - 2, by omega⟩
    else .word true ⟨i.1 - 2 - (m - 1), by omega⟩
  left_inv u := by
    cases u with
    | one => simp
    | top => simp
    | word s k =>
      cases s with
      | false =>
        have h0 : 2 + k.1 ≠ 0 := by omega
        have h1 : 2 + k.1 ≠ 1 := by omega
        have h2 : 2 + k.1 < 2 + (m - 1) := by omega
        simp [h1, h2]
      | true =>
        have h0 : 2 + (m - 1) + k.1 ≠ 0 := by omega
        have h1 : 2 + (m - 1) + k.1 ≠ 1 := by omega
        have h2 : ¬ (2 + (m - 1) + k.1 < 2 + (m - 1)) := by omega
        simp only [h0, h1, h2, ↓reduceDIte, DihedralIdx.word.injEq, true_and]
        ext; dsimp; omega
  right_inv i := by
    have hi := i.2
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte]; ext; exact h0.symm
    · by_cases h1 : i.1 = 1
      · simp only [h1, ↓reduceDIte]; ext; exact h1.symm
      · by_cases h2 : i.1 < 2 + (m - 1)
        · simp only [h0, h1, h2, ↓reduceDIte]; ext; dsimp; omega
        · simp only [h0, h1, h2, ↓reduceDIte]; ext; dsimp; omega

private instance instFintypeDihedralIdx (m : ℕ) : Fintype (DihedralIdx m) := by
  by_cases hm : 1 ≤ m
  · exact Fintype.ofEquiv (Fin (2 * m)) (dihedralIdxEquivFin m hm).symm
  · have hm0 : m = 0 := by omega
    subst hm0
    exact Fintype.ofEquiv (Fin 2)
      { toFun := fun i => if i.1 = 0 then .one else .top
        invFun := fun u => match u with
          | .one => ⟨0, by decide⟩
          | .top => ⟨1, by decide⟩
          | .word _ k => Fin.elim0 k
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun u => by cases u with
          | one => rfl
          | top => rfl
          | word _ k => exact Fin.elim0 k }

private def endLetter (s : Bool) (len : ℕ) : Bool :=
  if len % 2 = 1 then s else !s

private theorem endLetter_concat (s1 s2 : Bool) (l1 l2 : ℕ)
    (hne : endLetter s1 l1 ≠ s2) :
    endLetter s1 (l1 + l2) = endLetter s2 l2 := by
  unfold endLetter at hne ⊢
  cases s1 <;> cases s2 <;> by_cases h1 : l1 % 2 = 1 <;> by_cases h2 : l2 % 2 = 1 <;>
    simp [h1, h2] at hne ⊢ <;> omega

private structure DihedralModel (m : ℕ) where
  val : DihedralIdx m → ℚ

private lemma DihedralModel.ext {m : ℕ} {f g : DihedralModel m} (h : ∀ i, f.val i = g.val i) : f = g := by
  cases f; cases g; congr 1; exact funext h

private def dSingle (m : ℕ) (u : DihedralIdx m) (c : ℚ) : DihedralModel m :=
  ⟨fun v => if v = u then c else 0⟩

private instance instAddCommGroupDihedralModel (m : ℕ) : AddCommGroup (DihedralModel m) where
  add f g := ⟨f.val + g.val⟩
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul n f := ⟨n • f.val⟩
  add_assoc f g h := by apply DihedralModel.ext; intro i; exact add_assoc (f.val i) (g.val i) (h.val i)
  zero_add f := by apply DihedralModel.ext; intro i; exact zero_add (f.val i)
  add_zero f := by apply DihedralModel.ext; intro i; exact add_zero (f.val i)
  neg_add_cancel f := by apply DihedralModel.ext; intro i; exact neg_add_cancel (f.val i)
  add_comm f g := by apply DihedralModel.ext; intro i; exact add_comm (f.val i) (g.val i)
  sub_eq_add_neg f g := by apply DihedralModel.ext; intro i; exact sub_eq_add_neg (f.val i) (g.val i)
  nsmul_zero f := by apply DihedralModel.ext; intro i; exact zero_nsmul (f.val i)
  nsmul_succ n f := by apply DihedralModel.ext; intro i; exact succ_nsmul (f.val i) n
  zsmul_zero' f := by apply DihedralModel.ext; intro i; exact zero_zsmul (f.val i)
  zsmul_succ' n f := by apply DihedralModel.ext; intro i; change (↑(n + 1) : ℤ) • f.val i = (↑n : ℤ) • f.val i + f.val i; rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := by apply DihedralModel.ext; intro i; change Int.negSucc n • f.val i = -((↑(n + 1) : ℤ) • f.val i); rw [Int.negSucc_eq, neg_zsmul]; rfl

private instance instModuleDihedralModel (m : ℕ) : Module ℚ (DihedralModel m) where
  smul c f := ⟨c • f.val⟩
  one_smul f := by apply DihedralModel.ext; intro i; exact one_mul (f.val i)
  mul_smul c1 c2 f := by apply DihedralModel.ext; intro i; exact mul_assoc c1 c2 (f.val i)
  smul_zero c := by apply DihedralModel.ext; intro i; exact mul_zero c
  smul_add c f g := by apply DihedralModel.ext; intro i; exact mul_add c (f.val i) (g.val i)
  add_smul c1 c2 f := by apply DihedralModel.ext; intro i; exact add_mul c1 c2 (f.val i)
  zero_smul f := by apply DihedralModel.ext; intro i; exact zero_mul (f.val i)

private theorem dModel_val_sum {ι : Type*} (m : ℕ) (s : Finset ι) (F : ι → DihedralModel m)
    (idx : DihedralIdx m) :
    (∑ i ∈ s, F i).val idx = ∑ i ∈ s, (F i).val idx := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congr_arg ((F i).val idx + ·) ih

private theorem dModel_as_sum (m : ℕ) (f : DihedralModel m) :
    f = ∑ u : DihedralIdx m, f.val u • dSingle m u 1 := by
  apply DihedralModel.ext; intro idx
  rw [dModel_val_sum]
  change f.val idx = ∑ u : DihedralIdx m, f.val u * (if idx = u then (1 : ℚ) else 0)
  rw [Finset.sum_eq_single idx]
  · simp
  · intro u _ hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ idx)).elim

private def dBasisMul (m : ℕ) (u v : DihedralIdx m) : DihedralModel m :=
  match u, v with
  | .one, v => dSingle m v 1
  | u, .one => dSingle m u 1
  | .top, _ => 0
  | _, .top => 0
  | .word s1 k1, .word s2 k2 =>
    if endLetter s1 (k1.1 + 1) = s2 then 0
    else
      let len := (k1.1 + 1) + (k2.1 + 1)
      if hlt : len < m then
        dSingle m (.word s1 ⟨len - 1, by omega⟩) 1
      else if len = m then
        dSingle m .top (if s1 then -1 else 1)
      else 0

private def dMul (m : ℕ) (f g : DihedralModel m) : DihedralModel m :=
  ∑ u : DihedralIdx m, ∑ v : DihedralIdx m, (f.val u * g.val v) • dBasisMul m u v

private theorem dMul_single (m : ℕ) (u v : DihedralIdx m) (a b : ℚ) :
    dMul m (dSingle m u a) (dSingle m v b) = (a * b) • dBasisMul m u v := by
  unfold dMul dSingle
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ v)).elim
  · intro u' _ hne
    apply Finset.sum_eq_zero; intro v' _
    simp [hne]
  · intro h; exact (h (Finset.mem_univ u)).elim

private theorem dMul_add_left (m : ℕ) (f1 f2 g : DihedralModel m) :
    dMul m (f1 + f2) g = dMul m f1 g + dMul m f2 g := by
  unfold dMul
  simp only [show ∀ u, (f1 + f2).val u = f1.val u + f2.val u from fun _ => rfl,
    add_mul, add_smul, Finset.sum_add_distrib]

private theorem dMul_add_right (m : ℕ) (f g1 g2 : DihedralModel m) :
    dMul m f (g1 + g2) = dMul m f g1 + dMul m f g2 := by
  unfold dMul
  simp only [show ∀ v, (g1 + g2).val v = g1.val v + g2.val v from fun _ => rfl,
    mul_add, add_smul, Finset.sum_add_distrib]

private theorem dMul_zero_left (m : ℕ) (g : DihedralModel m) : dMul m 0 g = 0 := by
  unfold dMul
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro v _
  change (0 * g.val v) • dBasisMul m u v = 0
  simp

private theorem dMul_zero_right (m : ℕ) (f : DihedralModel m) : dMul m f 0 = 0 := by
  unfold dMul
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro v _
  change (f.val u * 0) • dBasisMul m u v = 0
  simp

private theorem dMul_smul_left (m : ℕ) (c : ℚ) (f g : DihedralModel m) :
    dMul m (c • f) g = c • dMul m f g := by
  unfold dMul
  simp only [show ∀ u, (c • f).val u = c * f.val u from fun _ => rfl,
    mul_assoc, ← smul_smul, ← Finset.smul_sum]

private theorem dMul_smul_right (m : ℕ) (c : ℚ) (f g : DihedralModel m) :
    dMul m f (c • g) = c • dMul m f g := by
  unfold dMul
  simp only [show ∀ v, (c • g).val v = c * g.val v from fun _ => rfl,
    mul_left_comm, ← smul_smul, ← Finset.smul_sum]

private theorem dMul_sum_left {ι : Type*} (m : ℕ) (s : Finset ι) (F : ι → DihedralModel m)
    (g : DihedralModel m) :
    dMul m (∑ i ∈ s, F i) g = ∑ i ∈ s, dMul m (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dMul_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dMul_add_left, ih]

private theorem dMul_sum_right {ι : Type*} (m : ℕ) (f : DihedralModel m) (s : Finset ι)
    (G : ι → DihedralModel m) :
    dMul m f (∑ i ∈ s, G i) = ∑ i ∈ s, dMul m f (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dMul_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dMul_add_right, ih]

private theorem dBasisMul_one_left (m : ℕ) (v : DihedralIdx m) :
    dBasisMul m .one v = dSingle m v 1 := by cases v <;> rfl

private theorem dBasisMul_one_right (m : ℕ) (u : DihedralIdx m) :
    dBasisMul m u .one = dSingle m u 1 := by cases u <;> rfl

private theorem dBasisMul_top_left (m : ℕ) (v : DihedralIdx m) (hv : v ≠ .one) :
    dBasisMul m .top v = 0 := by
  cases v with
  | one => exact (hv rfl).elim
  | top => rfl
  | word _ _ => rfl

private theorem dBasisMul_top_right (m : ℕ) (u : DihedralIdx m) (hu : u ≠ .one) :
    dBasisMul m u .top = 0 := by
  cases u with
  | one => exact (hu rfl).elim
  | top => rfl
  | word _ _ => rfl

private theorem dMul_one_left (m : ℕ) (f : DihedralModel m) :
    dMul m (dSingle m .one 1) f = f := by
  conv_lhs => rw [dModel_as_sum m f]
  rw [dMul_sum_right]
  conv_rhs => rw [dModel_as_sum m f]
  apply Finset.sum_congr rfl; intro u _
  rw [dMul_smul_right, dMul_single, one_mul, one_smul, dBasisMul_one_left]

private theorem dMul_one_right (m : ℕ) (f : DihedralModel m) :
    dMul m f (dSingle m .one 1) = f := by
  conv_lhs => rw [dModel_as_sum m f]
  rw [dMul_sum_left]
  conv_rhs => rw [dModel_as_sum m f]
  apply Finset.sum_congr rfl; intro u _
  rw [dMul_smul_left, dMul_single, mul_one, one_smul, dBasisMul_one_right]

private theorem dMul_basis_assoc (m : ℕ) (u v w : DihedralIdx m) :
    dMul m (dBasisMul m u v) (dSingle m w 1) =
      dMul m (dSingle m u 1) (dBasisMul m v w) := by
  cases u with
  | one =>
    rw [dBasisMul_one_left, dMul_single, one_mul, one_smul, dMul_one_left]
  | top =>
    cases v with
    | one =>
      rw [dBasisMul_one_right, dBasisMul_one_left, dMul_single]
    | top =>
      rw [dBasisMul_top_left m .top (by simp), dMul_zero_left]
      cases w with
      | one => rw [dBasisMul_one_right, dMul_single, dBasisMul_top_left m .top (by simp), smul_zero]
      | top => rw [dBasisMul_top_left m .top (by simp), dMul_zero_right]
      | word _ _ => rw [dBasisMul_top_left m _ (by simp), dMul_zero_right]
    | word s2 k2 =>
      rw [dBasisMul_top_left m _ (by simp), dMul_zero_left]
      cases w with
      | one => rw [dBasisMul_one_right, dMul_single, dBasisMul_top_left m _ (by simp), smul_zero]
      | top => rw [dBasisMul_top_right m _ (by simp), dMul_zero_right]
      | word s3 k3 =>
        dsimp only [dBasisMul]
        split_ifs <;> simp [dMul_single, dMul_zero_right, dBasisMul_top_left]
  | word s1 k1 =>
    cases v with
    | one =>
      rw [dBasisMul_one_right, dBasisMul_one_left, dMul_single]
    | top =>
      rw [dBasisMul_top_right m _ (by simp), dMul_zero_left]
      cases w with
      | one => rw [dBasisMul_one_right, dMul_single, dBasisMul_top_right m _ (by simp), smul_zero]
      | top => rw [dBasisMul_top_left m _ (by simp), dMul_zero_right]
      | word _ _ => rw [dBasisMul_top_left m _ (by simp), dMul_zero_right]
    | word s2 k2 =>
      cases w with
      | one =>
        rw [dBasisMul_one_right, dMul_one_right, dMul_single, one_mul, one_smul]
      | top =>
        rw [dBasisMul_top_right m _ (by simp), dMul_zero_right]
        dsimp only [dBasisMul]
        split_ifs <;> simp [dMul_single, dMul_zero_left, dBasisMul_top_right]
      | word s3 k3 =>
        dsimp only [dBasisMul]
        by_cases h12 : endLetter s1 (k1.1 + 1) = s2
        · simp only [h12, ↓reduceIte, dMul_zero_left]
          by_cases h23 : endLetter s2 (k2.1 + 1) = s3
          · simp only [h23, ↓reduceIte, dMul_zero_right]
          · simp only [h23, ↓reduceIte]
            by_cases hlt23 : k2.1 + 1 + (k3.1 + 1) < m
            · simp only [hlt23, ↓reduceDIte, dMul_single, one_mul, one_smul]
              dsimp only [dBasisMul]; simp [h12]
            · by_cases heq23 : k2.1 + 1 + (k3.1 + 1) = m
              · rw [dif_neg hlt23, if_pos heq23]
                cases s2 <;> simp [dMul_single, dBasisMul_top_right]
              · simp only [hlt23, heq23, ↓reduceDIte, ↓reduceIte, dMul_zero_right]
        · by_cases h23 : endLetter s2 (k2.1 + 1) = s3
          · simp only [h12, h23, ↓reduceIte, dMul_zero_right]
            by_cases hlt12 : k1.1 + 1 + (k2.1 + 1) < m
            · simp only [hlt12, ↓reduceDIte, dMul_single, one_mul, one_smul]
              dsimp only [dBasisMul]
              have he : endLetter s1 (k1.1 + 1 + k2.1 + 1) = s3 := by
                have : k1.1 + 1 + k2.1 + 1 = (k1.1 + 1) + (k2.1 + 1) := by omega
                rw [this, endLetter_concat s1 s2 (k1.1 + 1) (k2.1 + 1) h12, h23]
              simp [he]
            · by_cases heq12 : k1.1 + 1 + (k2.1 + 1) = m
              · rw [dif_neg hlt12, if_pos heq12]
                cases s1 <;> simp [dMul_single, dBasisMul_top_left]
              · simp only [hlt12, heq12, ↓reduceDIte, ↓reduceIte, dMul_zero_left]
          · simp only [h12, h23, ↓reduceIte]
            have hconcat : endLetter s1 ((k1.1 + 1) + (k2.1 + 1)) = endLetter s2 (k2.1 + 1) :=
              endLetter_concat s1 s2 (k1.1 + 1) (k2.1 + 1) h12
            by_cases hlt12 : k1.1 + 1 + (k2.1 + 1) < m
            · by_cases hlt23 : k2.1 + 1 + (k3.1 + 1) < m
              · simp only [hlt12, hlt23, ↓reduceDIte, dMul_single, one_mul, one_smul]
                dsimp only [dBasisMul]
                have hne123 : endLetter s1 (k1.1 + 1 + (k2.1 + 1) - 1 + 1) ≠ s3 := by
                  have : k1.1 + 1 + (k2.1 + 1) - 1 + 1 = (k1.1 + 1) + (k2.1 + 1) := by omega
                  rw [this, hconcat]; exact h23
                simp only [hne123, h12, ↓reduceIte]
                by_cases htot_lt : k1.1 + 1 + (k2.1 + 1) - 1 + 1 + (k3.1 + 1) < m
                · have htot_lt' : k1.1 + 1 + (k2.1 + 1 + (k3.1 + 1) - 1 + 1) < m := by omega
                  simp only [htot_lt, htot_lt', ↓reduceDIte]
                  congr 2; ext; dsimp; omega
                · by_cases htot_eq : k1.1 + 1 + (k2.1 + 1) - 1 + 1 + (k3.1 + 1) = m
                  · have htot_lt' : ¬ (k1.1 + 1 + (k2.1 + 1 + (k3.1 + 1) - 1 + 1) < m) := by omega
                    have htot_eq' : k1.1 + 1 + (k2.1 + 1 + (k3.1 + 1) - 1 + 1) = m := by omega
                    rw [dif_neg htot_lt, dif_neg htot_lt']; simp only [htot_eq, htot_eq', ↓reduceIte]
                  · have htot_lt' : ¬ (k1.1 + 1 + (k2.1 + 1 + (k3.1 + 1) - 1 + 1) < m) := by omega
                    have htot_eq' : ¬ (k1.1 + 1 + (k2.1 + 1 + (k3.1 + 1) - 1 + 1) = m) := by omega
                    rw [dif_neg htot_lt, dif_neg htot_lt']; simp only [htot_eq, htot_eq', ↓reduceIte]
              · simp only [hlt12, hlt23, ↓reduceDIte, dMul_single, one_mul, one_smul]
                have hgt : ¬ (k1.1 + 1 + (k2.1 + 1) - 1 + 1 + (k3.1 + 1) < m) ∧
                           ¬ (k1.1 + 1 + (k2.1 + 1) - 1 + 1 + (k3.1 + 1) = m) := by omega
                have hne123 : endLetter s1 (k1.1 + 1 + (k2.1 + 1) - 1 + 1) ≠ s3 := by
                  have : k1.1 + 1 + (k2.1 + 1) - 1 + 1 = (k1.1 + 1) + (k2.1 + 1) := by omega
                  rw [this, hconcat]; exact h23
                dsimp only [dBasisMul]
                simp only [hne123, hgt.1, hgt.2, ↓reduceIte, ↓reduceDIte]
                split_ifs <;> simp [dMul_single, dMul_zero_right, dBasisMul_top_right]
            · simp only [hlt12, ↓reduceDIte]
              have hleft0 : dMul m (if k1.1 + 1 + (k2.1 + 1) = m then dSingle m .top (if s1 then -1 else 1) else 0)
                  (dSingle m (.word s3 k3) 1) = 0 := by
                split_ifs <;> simp [dMul_single, dMul_zero_left, dBasisMul_top_left]
              rw [hleft0]
              by_cases hlt23 : k2.1 + 1 + (k3.1 + 1) < m
              · simp only [hlt23, ↓reduceDIte, dMul_single, one_mul, one_smul]
                dsimp only [dBasisMul]
                have hgt : ¬ (k1.1 + 1 + (k2.1 + 1 + (k3.1 + 1) - 1 + 1) < m) ∧
                           ¬ (k1.1 + 1 + (k2.1 + 1 + (k3.1 + 1) - 1 + 1) = m) := by omega
                simp only [h12, hgt.1, hgt.2, ↓reduceIte, ↓reduceDIte]
              · simp only [hlt23, ↓reduceDIte]
                split_ifs <;> simp [dMul_single, dMul_zero_right, dBasisMul_top_right]

private theorem dMul_assoc (m : ℕ) (f g h : DihedralModel m) :
    dMul m (dMul m f g) h = dMul m f (dMul m g h) := by
  conv_lhs => rw [dModel_as_sum m f, dModel_as_sum m g, dModel_as_sum m h]
  conv_rhs => rw [dModel_as_sum m f, dModel_as_sum m g, dModel_as_sum m h]
  simp only [dMul_sum_left, dMul_sum_right]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro w _
  simp only [dMul_smul_left, dMul_smul_right, dMul_single, one_mul, one_smul, smul_smul]
  rw [dMul_basis_assoc m w v u, mul_assoc]

private instance instRingDihedralModel (m : ℕ) : Ring (DihedralModel m) :=
  { (inferInstance : AddCommGroup (DihedralModel m)) with
    one := dSingle m .one 1
    mul := dMul m
    mul_assoc := dMul_assoc m
    one_mul := dMul_one_left m
    mul_one := dMul_one_right m
    left_distrib := dMul_add_right m
    right_distrib := dMul_add_left m
    zero_mul := dMul_zero_left m
    mul_zero := dMul_zero_right m }

private instance instAlgebraDihedralModel (m : ℕ) : Algebra ℚ (DihedralModel m) :=
  Algebra.ofModule (fun c f g => dMul_smul_left m c f g) (fun c f g => dMul_smul_right m c f g)

private def dGenX (m : ℕ) (_hm : 1 ≤ m) : DihedralModel m :=
  if h : 1 < m then dSingle m (.word false ⟨0, by omega⟩) 1 else dSingle m .top 1

private def dGenY (m : ℕ) (_hm : 1 ≤ m) : DihedralModel m :=
  if h : 1 < m then dSingle m (.word true ⟨0, by omega⟩) 1 else dSingle m .top (-1)

private theorem dGenX_sq (m : ℕ) (hm : 1 ≤ m) : dGenX m hm ^ 2 = 0 := by
  rw [sq]
  unfold dGenX
  split_ifs with h
  · change dMul m _ _ = 0
    rw [dMul_single, one_mul, one_smul]; rfl
  · change dMul m _ _ = 0
    rw [dMul_single, dBasisMul_top_left m .top (by simp), smul_zero]

private theorem dGenY_sq (m : ℕ) (hm : 1 ≤ m) : dGenY m hm ^ 2 = 0 := by
  rw [sq]
  unfold dGenY
  split_ifs with h
  · change dMul m _ _ = 0
    rw [dMul_single, one_mul, one_smul]; rfl
  · change dMul m _ _ = 0
    rw [dMul_single, dBasisMul_top_left m .top (by simp), smul_zero]

private def dAltWord (m : ℕ) (s : Bool) (r : ℕ) : DihedralModel m :=
  if hr0 : r = 0 then dSingle m .one 1
  else if hlt : r < m then dSingle m (.word s ⟨r - 1, by omega⟩) 1
  else if r = m then dSingle m .top (if s then -1 else 1)
  else 0

private theorem dGenX_mul_dAltWord (m : ℕ) (hm : 1 ≤ m) (s : Bool) (r : ℕ) (hr : 1 ≤ r) :
    dGenX m hm * dAltWord m s r = if s = false then 0 else dAltWord m false (r + 1) := by
  change dMul m (dGenX m hm) (dAltWord m s r) = _
  unfold dGenX dAltWord
  by_cases hm1 : 1 < m
  · simp only [hm1, ↓reduceDIte]
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ↓reduceDIte]
    by_cases hlt : r < m
    · simp only [hlt, ↓reduceDIte, dMul_single, one_mul, one_smul]
      dsimp only [dBasisMul, endLetter]
      cases s with
      | false => simp
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlt' : r + 1 < m
        · have hlt'' : 0 + 1 + (r - 1 + 1) < m := by omega
          simp only [hlt', hlt'', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          congr 1; congr 1; ext; dsimp; omega
        · have hlt'' : ¬ (0 + 1 + (r - 1 + 1) < m) := by omega
          have heq' : r + 1 = m := by omega
          have heq'' : 0 + 1 + (r - 1 + 1) = m := by omega
          rw [dif_neg hlt'', if_pos heq'']
          simp [heq']; omega
    · simp only [hlt, ↓reduceDIte]
      have hgt1 : ¬ (r + 1 < m) := by omega
      have hgt2 : ¬ (r + 1 = m) := by omega
      by_cases hrm : r = m
      · rw [if_pos hrm]
        cases s <;> simp [hgt1, hgt2, dMul_single, dBasisMul_top_right]
      · rw [if_neg hrm]
        cases s <;> simp [hgt1, hgt2, dMul_zero_right]
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have hr0 : r ≠ 0 := by omega
    have hlt : ¬ (r < 1) := by omega
    have hlt' : ¬ (r + 1 < 1) := by omega
    have heq' : ¬ (r + 1 = 1) := by omega
    simp only [lt_self_iff_false, hr0, hlt, hlt', heq', Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp [dMul_single, dMul_zero_right, dBasisMul_top_left]

private theorem dGenY_mul_dAltWord (m : ℕ) (hm : 1 ≤ m) (s : Bool) (r : ℕ) (hr : 1 ≤ r) :
    dGenY m hm * dAltWord m s r = if s = true then 0 else dAltWord m true (r + 1) := by
  change dMul m (dGenY m hm) (dAltWord m s r) = _
  unfold dGenY dAltWord
  by_cases hm1 : 1 < m
  · simp only [hm1, ↓reduceDIte]
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ↓reduceDIte]
    by_cases hlt : r < m
    · simp only [hlt, ↓reduceDIte, dMul_single, one_mul, one_smul]
      dsimp only [dBasisMul, endLetter]
      cases s with
      | true => simp
      | false =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        by_cases hlt' : r + 1 < m
        · have hlt'' : 0 + 1 + (r - 1 + 1) < m := by omega
          simp only [hlt', hlt'', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          congr 1; congr 1; ext; dsimp; omega
        · have hlt'' : ¬ (0 + 1 + (r - 1 + 1) < m) := by omega
          have heq' : r + 1 = m := by omega
          have heq'' : 0 + 1 + (r - 1 + 1) = m := by omega
          rw [dif_neg hlt'', if_pos heq'']
          simp [heq']; omega
    · simp only [hlt, ↓reduceDIte]
      have hgt1 : ¬ (r + 1 < m) := by omega
      have hgt2 : ¬ (r + 1 = m) := by omega
      by_cases hrm : r = m
      · rw [if_pos hrm]
        cases s <;> simp [hgt1, hgt2, dMul_single, dBasisMul_top_right]
      · rw [if_neg hrm]
        cases s <;> simp [hgt1, hgt2, dMul_zero_right]
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have hr0 : r ≠ 0 := by omega
    have hlt : ¬ (r < 1) := by omega
    have hlt' : ¬ (r + 1 < 1) := by omega
    have heq' : ¬ (r + 1 = 1) := by omega
    simp only [lt_self_iff_false, hr0, hlt, hlt', heq', Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp [dMul_single, dMul_zero_right, dBasisMul_top_left]

private theorem dGen_sum_pow (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : 1 ≤ r) :
    (dGenX m hm + dGenY m hm) ^ r = dAltWord m false r + dAltWord m true r := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one]
      unfold dGenX dGenY dAltWord
      by_cases hm1 : 1 < m
      · simp [hm1]
      · have hm_eq : m = 1 := by omega
        subst hm_eq; simp
    | succ k' =>
      rw [pow_succ', ih (by omega), add_mul, mul_add, mul_add,
          dGenX_mul_dAltWord m hm false (k' + 1) (by omega),
          dGenX_mul_dAltWord m hm true (k' + 1) (by omega),
          dGenY_mul_dAltWord m hm false (k' + 1) (by omega),
          dGenY_mul_dAltWord m hm true (k' + 1) (by omega)]
      simp

private theorem dGen_sum_pow_m (m : ℕ) (hm : 1 ≤ m) :
    (dGenX m hm + dGenY m hm) ^ m = 0 := by
  rw [dGen_sum_pow m hm m hm]
  unfold dAltWord
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
  apply DihedralModel.ext; intro idx
  change (if idx = (DihedralIdx.top : DihedralIdx m) then (1 : ℚ) else 0) +
    (if idx = (DihedralIdx.top : DihedralIdx m) then (-1 : ℚ) else 0) = 0
  split_ifs <;> ring

private noncomputable def qAltProd (m : ℕ) : Bool → ℕ → DihedralAlg m
  | _, 0 => 1
  | false, r + 1 => RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) * qAltProd m true r
  | true, r + 1 => RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1) * qAltProd m false r

private theorem qX_sq (m : ℕ) :
    (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0)) ^ 2 = 0 := by
  rw [← map_pow, ← map_zero (RingQuot.mkAlgHom ℚ (DihedralRel m))]
  exact RingQuot.mkAlgHom_rel ℚ DihedralRel.x_sq

private theorem qY_sq (m : ℕ) :
    (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1)) ^ 2 = 0 := by
  rw [← map_pow, ← map_zero (RingQuot.mkAlgHom ℚ (DihedralRel m))]
  exact RingQuot.mkAlgHom_rel ℚ DihedralRel.y_sq

private theorem qSum_pow (m : ℕ) :
    (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) +
      RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1)) ^ m = 0 := by
  rw [← map_add, ← map_pow, ← map_zero (RingQuot.mkAlgHom ℚ (DihedralRel m))]
  exact RingQuot.mkAlgHom_rel ℚ DihedralRel.sum_pow

private theorem qX_mul_qAltProd (m : ℕ) (s : Bool) (r : ℕ) (hr : 1 ≤ r) :
    RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) * qAltProd m s r =
      if s = false then 0 else qAltProd m false (r + 1) := by
  cases s with
  | false =>
    cases r with
    | zero => omega
    | succ r' =>
      simp only [↓reduceIte, qAltProd, ← mul_assoc, ← sq, qX_sq, zero_mul]
  | true =>
    simp [qAltProd]

private theorem qY_mul_qAltProd (m : ℕ) (s : Bool) (r : ℕ) (hr : 1 ≤ r) :
    RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1) * qAltProd m s r =
      if s = true then 0 else qAltProd m true (r + 1) := by
  cases s with
  | true =>
    cases r with
    | zero => omega
    | succ r' =>
      simp only [↓reduceIte, qAltProd, ← mul_assoc, ← sq, qY_sq, zero_mul]
  | false =>
    simp [qAltProd]

private theorem qSum_pow_eq (m : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) +
      RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1)) ^ r =
      qAltProd m false r + qAltProd m true r := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [qAltProd]
    | succ k' =>
      rw [pow_succ', ih (by omega), add_mul, mul_add, mul_add,
          qX_mul_qAltProd m false (k' + 1) (by omega),
          qX_mul_qAltProd m true (k' + 1) (by omega),
          qY_mul_qAltProd m false (k' + 1) (by omega),
          qY_mul_qAltProd m true (k' + 1) (by omega)]
      simp

private theorem qAltProd_top_rel (m : ℕ) (hm : 1 ≤ m) :
    qAltProd m true m = -qAltProd m false m := by
  have h := qSum_pow m
  rw [qSum_pow_eq m m hm] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem qAltProd_gt_m (m : ℕ) (hm : 1 ≤ m) (s : Bool) (r : ℕ) (hr : m < r) :
    qAltProd m s r = 0 := by
  induction r generalizing s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = m
    · rw [hk]
      cases s with
      | false =>
        change RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) * qAltProd m true m = 0
        rw [qAltProd_top_rel m hm]
        rw [mul_neg (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0)) (qAltProd m false m)]
        rw [qX_mul_qAltProd m false m hm]
        simp
      | true =>
        change RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1) * qAltProd m false m = 0
        have hrel : qAltProd m false m = -qAltProd m true m := by
          rw [qAltProd_top_rel m hm, neg_neg]
        rw [hrel]
        rw [mul_neg (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1)) (qAltProd m true m)]
        rw [qY_mul_qAltProd m true m hm]
        simp
    · cases s with
      | false =>
        change RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) * qAltProd m true k = 0
        rw [ih true (by omega), mul_zero]
      | true =>
        change RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1) * qAltProd m false k = 0
        rw [ih false (by omega), mul_zero]

private theorem qAltProd_mul (m : ℕ) (s1 s2 : Bool) (r1 r2 : ℕ) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) :
    qAltProd m s1 r1 * qAltProd m s2 r2 =
      if endLetter s1 r1 = s2 then 0 else qAltProd m s1 (r1 + r2) := by
  induction r1 generalizing s1 with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      cases s1 with
      | false =>
        have : qAltProd m false 1 = RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) := by
          simp [qAltProd]
        rw [this, qX_mul_qAltProd m s2 r2 hr2]
        simp [endLetter, Nat.add_comm]
      | true =>
        have : qAltProd m true 1 = RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1) := by
          simp [qAltProd]
        rw [this, qY_mul_qAltProd m s2 r2 hr2]
        simp [endLetter, Nat.add_comm]
    | succ k' =>
      have hend : endLetter s1 (k' + 1 + 1) = endLetter (!s1) (k' + 1) := by
        unfold endLetter
        cases s1 <;> by_cases h : (k' + 1) % 2 = 1 <;> simp [h] <;> omega
      cases s1 with
      | false =>
        change (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) * qAltProd m true (k' + 1)) *
          qAltProd m s2 r2 = _
        rw [mul_assoc, ih true (by omega), hend]
        by_cases h : endLetter true (k' + 1) = s2
        · simp [h]
        · simp only [Bool.not_false, h, ↓reduceIte]
          have hlen : k' + 1 + 1 + r2 = (k' + 1 + r2) + 1 := by omega
          conv_rhs => rw [hlen]
          rfl
      | true =>
        change (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1) * qAltProd m false (k' + 1)) *
          qAltProd m s2 r2 = _
        rw [mul_assoc, ih false (by omega), hend]
        by_cases h : endLetter false (k' + 1) = s2
        · simp [h]
        · simp only [Bool.not_true, h, ↓reduceIte]
          have hlen : k' + 1 + 1 + r2 = (k' + 1 + r2) + 1 := by omega
          conv_rhs => rw [hlen]
          rfl

private noncomputable def dihedralToModel (m : ℕ) (hm : 1 ≤ m) :
    DihedralAlg m →ₐ[ℚ] DihedralModel m :=
  RingQuot.liftAlgHom ℚ
    ⟨FreeAlgebra.lift ℚ ![dGenX m hm, dGenY m hm], by
      intro x y hrel
      cases hrel with
      | x_sq => simp [dGenX_sq m hm]
      | y_sq => simp [dGenY_sq m hm]
      | sum_pow => simp [dGen_sum_pow_m m hm]⟩

private theorem dihedralToModel_X (m : ℕ) (hm : 1 ≤ m) :
    dihedralToModel m hm (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0)) = dGenX m hm := by
  simp [dihedralToModel]

private theorem dihedralToModel_Y (m : ℕ) (hm : 1 ≤ m) :
    dihedralToModel m hm (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1)) = dGenY m hm := by
  simp [dihedralToModel]

private theorem dihedralToModel_qAltProd (m : ℕ) (hm : 1 ≤ m) (s : Bool) (r : ℕ) :
    dihedralToModel m hm (qAltProd m s r) = dAltWord m s r := by
  induction r generalizing s with
  | zero =>
    simp [qAltProd, dAltWord]; rfl
  | succ k ih =>
    cases k with
    | zero =>
      cases s with
      | false =>
        change dihedralToModel m hm (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) * 1) = _
        rw [mul_one, dihedralToModel_X]
        unfold dGenX dAltWord
        by_cases hm1 : 1 < m
        · simp [hm1]
        · have hm_eq : m = 1 := by omega
          subst hm_eq; simp
      | true =>
        change dihedralToModel m hm (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1) * 1) = _
        rw [mul_one, dihedralToModel_Y]
        unfold dGenY dAltWord
        by_cases hm1 : 1 < m
        · simp [hm1]
        · have hm_eq : m = 1 := by omega
          subst hm_eq; simp
    | succ k' =>
      cases s with
      | false =>
        change dihedralToModel m hm (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0) *
          qAltProd m true (k' + 1)) = _
        rw [map_mul, dihedralToModel_X, ih true, dGenX_mul_dAltWord m hm true (k' + 1) (by omega)]
        rfl
      | true =>
        change dihedralToModel m hm (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1) *
          qAltProd m false (k' + 1)) = _
        rw [map_mul, dihedralToModel_Y, ih false, dGenY_mul_dAltWord m hm false (k' + 1) (by omega)]
        rfl

private noncomputable def dihedralBasisElem (m : ℕ) : DihedralIdx m → DihedralAlg m
  | .one => 1
  | .top => qAltProd m false m
  | .word s k => qAltProd m s (k.1 + 1)

private noncomputable def dihedralFromModel (m : ℕ) (f : DihedralModel m) : DihedralAlg m :=
  ∑ u : DihedralIdx m, f.val u • dihedralBasisElem m u

private theorem dihedralToModel_fromModel (m : ℕ) (hm : 1 ≤ m) (f : DihedralModel m) :
    dihedralToModel m hm (dihedralFromModel m f) = f := by
  unfold dihedralFromModel
  rw [map_sum]
  conv_rhs => rw [dModel_as_sum m f]
  apply Finset.sum_congr rfl; intro u _
  rw [map_smul]
  congr 1
  cases u with
  | one => exact map_one _
  | top =>
    change dihedralToModel m hm (qAltProd m false m) = dSingle m .top 1
    rw [dihedralToModel_qAltProd m hm false m]
    unfold dAltWord
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  | word s k =>
    change dihedralToModel m hm (qAltProd m s (k.1 + 1)) = dSingle m (.word s k) 1
    rw [dihedralToModel_qAltProd m hm s (k.1 + 1)]
    unfold dAltWord
    have hlt : k.1 + 1 < m := by omega
    simp [hlt]

private theorem dihedralFromModel_dBasisMul (m : ℕ) (hm : 1 ≤ m) (u v : DihedralIdx m) :
    dihedralFromModel m (dBasisMul m u v) = dihedralBasisElem m u * dihedralBasisElem m v := by
  have hsingle : ∀ (w : DihedralIdx m) (c : ℚ),
      dihedralFromModel m (dSingle m w c) = c • dihedralBasisElem m w := fun w c => by
    unfold dihedralFromModel dSingle
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ w)).elim
  have hzero : dihedralFromModel m 0 = 0 := by
    unfold dihedralFromModel
    apply Finset.sum_eq_zero; intro w _; change (0 : ℚ) • _ = 0; simp
  cases u with
  | one => rw [dBasisMul_one_left, hsingle, one_smul]; simp [dihedralBasisElem]
  | top =>
    cases v with
    | one => rw [dBasisMul_one_right, hsingle, one_smul]; simp [dihedralBasisElem]
    | top =>
      rw [dBasisMul_top_left m .top (by simp), hzero]
      change 0 = qAltProd m false m * qAltProd m false m
      rw [qAltProd_mul m false false m m hm hm]
      split_ifs
      · rfl
      · exact (qAltProd_gt_m m hm false (m + m) (by omega)).symm
    | word s k =>
      rw [dBasisMul_top_left m _ (by simp), hzero]
      change 0 = qAltProd m false m * qAltProd m s (k.1 + 1)
      rw [qAltProd_mul m false s m (k.1 + 1) hm (by omega)]
      split_ifs
      · rfl
      · exact (qAltProd_gt_m m hm false (m + (k.1 + 1)) (by omega)).symm
  | word s1 k1 =>
    cases v with
    | one => rw [dBasisMul_one_right, hsingle, one_smul]; simp [dihedralBasisElem]
    | top =>
      rw [dBasisMul_top_right m _ (by simp), hzero]
      change 0 = qAltProd m s1 (k1.1 + 1) * qAltProd m false m
      rw [qAltProd_mul m s1 false (k1.1 + 1) m (by omega) hm]
      split_ifs
      · rfl
      · exact (qAltProd_gt_m m hm s1 (k1.1 + 1 + m) (by omega)).symm
    | word s2 k2 =>
      change dihedralFromModel m (dBasisMul m (.word s1 k1) (.word s2 k2)) =
        qAltProd m s1 (k1.1 + 1) * qAltProd m s2 (k2.1 + 1)
      rw [qAltProd_mul m s1 s2 (k1.1 + 1) (k2.1 + 1) (by omega) (by omega)]
      dsimp only [dBasisMul]
      by_cases h1 : endLetter s1 (k1.1 + 1) = s2
      · simp only [h1, ↓reduceIte]; exact hzero
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k1.1 + 1 + (k2.1 + 1) < m
        · simp only [h2, ↓reduceDIte]
          rw [hsingle, one_smul]
          change qAltProd m s1 (k1.1 + 1 + (k2.1 + 1) - 1 + 1) = qAltProd m s1 (k1.1 + 1 + (k2.1 + 1))
          exact congr_arg (qAltProd m s1) (by omega)
        · by_cases h3 : k1.1 + 1 + (k2.1 + 1) = m
          · rw [dif_neg h2, if_pos h3, h3]
            cases s1 with
            | false => simp [hsingle, dihedralBasisElem]
            | true =>
              simp only [↓reduceIte]
              rw [hsingle]
              change (-1 : ℚ) • qAltProd m false m = qAltProd m true m
              rw [Algebra.smul_def, map_neg, map_one, neg_mul (1 : DihedralAlg m) (qAltProd m false m), one_mul]
              exact (qAltProd_top_rel m hm).symm
          · simp only [h2, h3, ↓reduceDIte, ↓reduceIte]
            rw [hzero, qAltProd_gt_m m hm s1 (k1.1 + 1 + (k2.1 + 1)) (by omega)]

private theorem dihedralFromModel_mul (m : ℕ) (hm : 1 ≤ m) (f g : DihedralModel m) :
    dihedralFromModel m (f * g) = dihedralFromModel m f * dihedralFromModel m g := by
  have hlin : ∀ (h1 h2 : DihedralModel m),
      dihedralFromModel m (h1 + h2) = dihedralFromModel m h1 + dihedralFromModel m h2 := fun h1 h2 => by
    unfold dihedralFromModel
    simp only [show ∀ u, (h1 + h2).val u = h1.val u + h2.val u from fun _ => rfl,
      add_smul, Finset.sum_add_distrib]
  have hsmul : ∀ (c : ℚ) (h : DihedralModel m),
      dihedralFromModel m (c • h) = c • dihedralFromModel m h := fun c h => by
    unfold dihedralFromModel
    simp only [show ∀ u, (c • h).val u = c * h.val u from fun _ => rfl,
      ← smul_smul, ← Finset.smul_sum]
  have hsum : ∀ (s : Finset (DihedralIdx m)) (F : DihedralIdx m → DihedralModel m),
      dihedralFromModel m (∑ i ∈ s, F i) = ∑ i ∈ s, dihedralFromModel m (F i) := fun s F => by
    classical
    induction s using Finset.induction_on with
    | empty => unfold dihedralFromModel; apply Finset.sum_eq_zero; intro w _; change (0 : ℚ) • _ = 0; simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hlin, ih]
  change dihedralFromModel m (∑ u, ∑ v, (f.val u * g.val v) • dBasisMul m u v) = _
  rw [hsum]
  conv_lhs =>
    arg 2; ext u
    rw [hsum]
  conv_rhs => unfold dihedralFromModel
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _
  rw [hsmul, dihedralFromModel_dBasisMul m hm u v]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; rw [mul_comm (g.val v)]

private theorem dihedralFromModel_toModel (m : ℕ) (hm : 1 ≤ m) (a : DihedralAlg m) :
    dihedralFromModel m (dihedralToModel m hm a) = a := by
  rcases RingQuot.mkAlgHom_surjective ℚ (DihedralRel m) a with ⟨x, rfl⟩
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    have h1 : algebraMap ℚ (DihedralModel m) c = dSingle m .one c := by
      rw [Algebra.algebraMap_eq_smul_one]
      apply DihedralModel.ext; intro i
      change c * (if i = (DihedralIdx.one : DihedralIdx m) then (1 : ℚ) else 0) =
        if i = (DihedralIdx.one : DihedralIdx m) then c else 0
      split_ifs <;> ring
    rw [h1]
    unfold dihedralFromModel dSingle
    rw [Finset.sum_eq_single (DihedralIdx.one : DihedralIdx m)]
    · simp [dihedralBasisElem, Algebra.algebraMap_eq_smul_one]
    · intro w _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | grade1 i =>
    fin_cases i
    · change dihedralFromModel m (dihedralToModel m hm (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0))) =
        RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0)
      rw [dihedralToModel_X]
      unfold dGenX dihedralFromModel dSingle
      by_cases hm1 : 1 < m
      · simp only [hm1, ↓reduceDIte]
        rw [Finset.sum_eq_single (.word false ⟨0, by omega⟩)]
        · simp [dihedralBasisElem, qAltProd]
        · intro w _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        simp only [lt_self_iff_false, ↓reduceDIte]
        rw [Finset.sum_eq_single (DihedralIdx.top : DihedralIdx 1)]
        · simp [dihedralBasisElem, qAltProd]
        · intro w _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · change dihedralFromModel m (dihedralToModel m hm (RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1))) =
        RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1)
      rw [dihedralToModel_Y]
      unfold dGenY dihedralFromModel dSingle
      by_cases hm1 : 1 < m
      · simp only [hm1, ↓reduceDIte]
        rw [Finset.sum_eq_single (.word true ⟨0, by omega⟩)]
        · simp [dihedralBasisElem, qAltProd]
        · intro w _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        simp only [lt_self_iff_false, ↓reduceDIte]
        rw [Finset.sum_eq_single (DihedralIdx.top : DihedralIdx 1)]
        · simp only [↓reduceIte, dihedralBasisElem]
          change (-1 : ℚ) • qAltProd 1 false 1 = _
          rw [Algebra.smul_def, map_neg, map_one, neg_mul (1 : DihedralAlg 1) (qAltProd 1 false 1), one_mul]
          have hrel := qAltProd_top_rel 1 (by omega)
          have h1 : qAltProd 1 true 1 = RingQuot.mkAlgHom ℚ (DihedralRel 1) (FreeAlgebra.ι ℚ 1) := by
            simp [qAltProd]
          rw [← h1, hrel]
        · intro w _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
  | add x y ihx ihy =>
    rw [map_add, map_add]
    have hlin : ∀ h1 h2, dihedralFromModel m (h1 + h2) = dihedralFromModel m h1 + dihedralFromModel m h2 := by
      intro h1 h2; unfold dihedralFromModel
      simp only [show ∀ u, (h1 + h2).val u = h1.val u + h2.val u from fun _ => rfl,
        add_smul, Finset.sum_add_distrib]
    rw [hlin, ihx, ihy]
  | mul x y ihx ihy =>
    rw [map_mul, map_mul, dihedralFromModel_mul m hm, ihx, ihy]

private noncomputable def dihedralAlgEquiv (m : ℕ) (hm : 1 ≤ m) :
    DihedralAlg m ≃ₐ[ℚ] DihedralModel m :=
  AlgEquiv.ofBijective (dihedralToModel m hm)
    ⟨Function.LeftInverse.injective (dihedralFromModel_toModel m hm),
     Function.RightInverse.surjective (dihedralToModel_fromModel m hm)⟩

private def dDualIdx (m : ℕ) : DihedralIdx m → DihedralIdx m
  | .one => .top
  | .top => .one
  | .word s k => .word (!(endLetter s (k.1 + 1))) ⟨m - 1 - (k.1 + 1), by omega⟩

private def dDualSign (m : ℕ) : DihedralIdx m → ℚ
  | .one => 1
  | .top => 1
  | .word s _ => if s then -1 else 1

private theorem dBasisMul_top_coeff (m : ℕ) (u v : DihedralIdx m) :
    (dBasisMul m u v).val .top = if v = dDualIdx m u then dDualSign m u else 0 := by
  cases u with
  | one =>
    cases v <;> simp [dBasisMul, dSingle, dDualIdx, dDualSign]
  | top =>
    cases v with
    | one => simp [dBasisMul, dSingle, dDualIdx, dDualSign]
    | top => change (0 : ℚ) = _; simp [dDualIdx]
    | word _ _ => change (0 : ℚ) = _; simp [dDualIdx]
  | word s1 k1 =>
    cases v with
    | one => simp [dBasisMul, dSingle, dDualIdx]
    | top => change (0 : ℚ) = _; simp [dDualIdx]
    | word s2 k2 =>
      dsimp only [dBasisMul, dDualSign]
      by_cases hne : endLetter s1 (k1.1 + 1) = s2
      · simp only [hne, ↓reduceIte]
        have hnot : (DihedralIdx.word s2 k2 : DihedralIdx m) ≠ dDualIdx m (.word s1 k1) := by
          intro h; dsimp only [dDualIdx] at h; injection h with hs _
          rw [hne] at hs; cases s2 <;> simp at hs
        change (0 : ℚ) = _
        rw [if_neg hnot]
      · simp only [hne, ↓reduceIte]
        have hs2 : s2 = !(endLetter s1 (k1.1 + 1)) := by
          cases h : endLetter s1 (k1.1 + 1) <;> cases s2 <;> simp_all
        by_cases hlt : k1.1 + 1 + (k2.1 + 1) < m
        · rw [dif_pos hlt]
          dsimp only [dSingle]
          have hnot : (DihedralIdx.word s2 k2 : DihedralIdx m) ≠ dDualIdx m (.word s1 k1) := by
            intro h; dsimp only [dDualIdx] at h; injection h with _ hk
            have := congr_arg Fin.val hk; dsimp at this; omega
          rw [if_neg (by simp), if_neg hnot]
        · by_cases heq : k1.1 + 1 + (k2.1 + 1) = m
          · rw [dif_neg hlt, if_pos heq]
            have hidx : (DihedralIdx.word s2 k2 : DihedralIdx m) = dDualIdx m (.word s1 k1) := by
              dsimp only [dDualIdx]
              congr 1
              ext; dsimp; omega
            rw [if_pos hidx]
            cases s1 <;> simp [dSingle]
          · rw [dif_neg hlt, if_neg heq]
            have hnot : (DihedralIdx.word s2 k2 : DihedralIdx m) ≠ dDualIdx m (.word s1 k1) := by
              intro h; dsimp only [dDualIdx] at h; injection h with _ hk
              have := congr_arg Fin.val hk; dsimp at this; omega
            change (0 : ℚ) = _
            rw [if_neg hnot]

private theorem dDualIdx_bijective (m : ℕ) : Function.Bijective (dDualIdx m) := by
  have hinv : ∀ u v : DihedralIdx m, dDualIdx m u = dDualIdx m v → u = v := by
    intro u v h
    cases u with
    | one => cases v <;> simp [dDualIdx] at h ⊢
    | top => cases v <;> simp [dDualIdx] at h ⊢
    | word s1 k1 =>
      cases v with
      | one => simp [dDualIdx] at h
      | top => simp [dDualIdx] at h
      | word s2 k2 =>
        simp only [dDualIdx, DihedralIdx.word.injEq, Fin.mk.injEq] at h
        have hk : k1 = k2 := by ext; omega
        subst hk
        have hs : s1 = s2 := by
          unfold endLetter at h
          cases s1 <;> cases s2 <;> by_cases hp : (k1.1 + 1) % 2 = 1 <;> simp [hp] at h ⊢
        subst hs; rfl
  exact ⟨hinv, Finite.injective_iff_surjective.mp hinv⟩

private theorem dihedralModel_isFrobenius (m : ℕ) : IsFrobeniusAlg (DihedralModel m) := by
  let lam : DihedralModel m →ₗ[ℚ] ℚ :=
    { toFun := fun f => f.val .top
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hlam_single : ∀ (f : DihedralModel m) (u : DihedralIdx m),
      lam (f * dSingle m (dDualIdx m u) 1) = f.val u * dDualSign m u := by
    intro f u
    change (dMul m f (dSingle m (dDualIdx m u) 1)).val .top = f.val u * dDualSign m u
    unfold dMul dSingle
    rw [dModel_val_sum]
    simp only [dModel_val_sum, show ∀ (c : ℚ) (h : DihedralModel m), (c • h).val .top = c * h.val .top from fun _ _ => rfl]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single (dDualIdx m u)]
      · simp only [↓reduceIte, mul_one]; rw [dBasisMul_top_coeff, if_pos rfl]
      · intro v _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u' _ hne
      apply Finset.sum_eq_zero; intro v _
      by_cases hv : v = dDualIdx m u
      · subst hv
        simp only [↓reduceIte, mul_one]
        rw [dBasisMul_top_coeff m u' (dDualIdx m u), if_neg]
        · simp
        · intro heq; exact hne ((dDualIdx_bijective m).1 heq.symm)
      · simp [hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsign_sq : ∀ u : DihedralIdx m, dDualSign m u * dDualSign m u = 1 := by
    intro u; cases u with
    | one => norm_num [dDualSign]
    | top => norm_num [dDualSign]
    | word s _ => cases s <;> norm_num [dDualSign]
  let toFun : DihedralModel m → (DihedralModel m →ₗ[ℚ] ℚ) := fun u =>
    { toFun := fun v => lam (u * v)
      map_add' := fun v1 v2 => by rw [mul_add, map_add]
      map_smul' := fun c v => by rw [Algebra.mul_smul_comm, map_smul]; rfl }
  let invFun : (DihedralModel m →ₗ[ℚ] ℚ) → DihedralModel m := fun L =>
    ⟨fun u => dDualSign m u * L (dSingle m (dDualIdx m u) 1)⟩
  let Phi : DihedralModel m ≃ₗ[ℚ] (DihedralModel m →ₗ[ℚ] ℚ) :=
    { toFun := toFun
      map_add' := fun u1 u2 => by ext v; change lam ((u1 + u2) * v) = lam (u1 * v) + lam (u2 * v); rw [add_mul, map_add]
      map_smul' := fun c u => by
        ext v; change lam ((c • u) * v) = c * lam (u * v)
        rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      invFun := invFun
      left_inv := fun f => by
        apply DihedralModel.ext; intro u
        change dDualSign m u * lam (f * dSingle m (dDualIdx m u) 1) = f.val u
        rw [hlam_single]
        calc dDualSign m u * (f.val u * dDualSign m u)
            = f.val u * (dDualSign m u * dDualSign m u) := by ring
          _ = f.val u := by rw [hsign_sq u, mul_one]
      right_inv := fun L => by
        ext v
        conv_lhs => rw [dModel_as_sum m v]
        conv_rhs => rw [dModel_as_sum m v]
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl; intro w _
        rcases (dDualIdx_bijective m).2 w with ⟨u, rfl⟩
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        congr 1
        change lam (invFun L * dSingle m (dDualIdx m u) 1) = L (dSingle m (dDualIdx m u) 1)
        rw [hlam_single]
        change (dDualSign m u * L (dSingle m (dDualIdx m u) 1)) * dDualSign m u = _
        calc dDualSign m u * L (dSingle m (dDualIdx m u) 1) * dDualSign m u
            = L (dSingle m (dDualIdx m u) 1) * (dDualSign m u * dDualSign m u) := by ring
          _ = L (dSingle m (dDualIdx m u) 1) := by rw [hsign_sq u, mul_one] }
  exact ⟨lam, Phi, fun _ _ => rfl⟩

private theorem part1_dihedral :
    ∀ m : ℕ, 1 ≤ m →
      Nonempty (Module.Basis (Fin (2 * m)) ℚ (DihedralAlg m)) ∧
      IsFrobeniusAlg (DihedralAlg m) := by
  intro m hm
  let e := dihedralAlgEquiv m hm
  let eVal : DihedralModel m ≃ₗ[ℚ] (DihedralIdx m → ℚ) :=
    { toFun := fun f => f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let bModel : Module.Basis (DihedralIdx m) ℚ (DihedralModel m) :=
    (Pi.basisFun ℚ (DihedralIdx m)).map eVal.symm
  exact ⟨⟨(basis_of_algEquiv e bModel).reindex (dihedralIdxEquivFin m hm)⟩,
    isFrobeniusAlg_of_algEquiv e (dihedralModel_isFrobenius m)⟩

-- ============================================================
-- Section 2: Finite abelian group family Q[x_0, ..., x_{k-1}] / (x_i^{n_i})
-- ============================================================

private abbrev AbIdx {k : ℕ} (n : Fin k → ℕ) : Type := ∀ i : Fin k, Fin (n i)

private structure AbModel {k : ℕ} (n : Fin k → ℕ) where
  val : AbIdx n → ℚ

private lemma AbModel.ext {k : ℕ} {n : Fin k → ℕ} {f g : AbModel n} (h : ∀ i, f.val i = g.val i) : f = g := by
  cases f; cases g; congr 1; exact funext h

private def abSingle {k : ℕ} (n : Fin k → ℕ) (a : AbIdx n) (c : ℚ) : AbModel n :=
  ⟨fun b => if b = a then c else 0⟩

private instance instAddCommGroupAbModel {k : ℕ} (n : Fin k → ℕ) : AddCommGroup (AbModel n) where
  add f g := ⟨f.val + g.val⟩
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul n f := ⟨n • f.val⟩
  add_assoc f g h := by apply AbModel.ext; intro i; exact add_assoc (f.val i) (g.val i) (h.val i)
  zero_add f := by apply AbModel.ext; intro i; exact zero_add (f.val i)
  add_zero f := by apply AbModel.ext; intro i; exact add_zero (f.val i)
  neg_add_cancel f := by apply AbModel.ext; intro i; exact neg_add_cancel (f.val i)
  add_comm f g := by apply AbModel.ext; intro i; exact add_comm (f.val i) (g.val i)
  sub_eq_add_neg f g := by apply AbModel.ext; intro i; exact sub_eq_add_neg (f.val i) (g.val i)
  nsmul_zero f := by apply AbModel.ext; intro i; exact zero_nsmul (f.val i)
  nsmul_succ n f := by apply AbModel.ext; intro i; exact succ_nsmul (f.val i) n
  zsmul_zero' f := by apply AbModel.ext; intro i; exact zero_zsmul (f.val i)
  zsmul_succ' n f := by apply AbModel.ext; intro i; change (↑(n + 1) : ℤ) • f.val i = (↑n : ℤ) • f.val i + f.val i; rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := by apply AbModel.ext; intro i; change Int.negSucc n • f.val i = -((↑(n + 1) : ℤ) • f.val i); rw [Int.negSucc_eq, neg_zsmul]; rfl

private instance instModuleAbModel {k : ℕ} (n : Fin k → ℕ) : Module ℚ (AbModel n) where
  smul c f := ⟨c • f.val⟩
  one_smul f := by apply AbModel.ext; intro i; exact one_mul (f.val i)
  mul_smul c1 c2 f := by apply AbModel.ext; intro i; exact mul_assoc c1 c2 (f.val i)
  smul_zero c := by apply AbModel.ext; intro i; exact mul_zero c
  smul_add c f g := by apply AbModel.ext; intro i; exact mul_add c (f.val i) (g.val i)
  add_smul c1 c2 f := by apply AbModel.ext; intro i; exact add_mul c1 c2 (f.val i)
  zero_smul f := by apply AbModel.ext; intro i; exact zero_mul (f.val i)

private theorem abModel_val_sum {ι : Type*} {k : ℕ} (n : Fin k → ℕ) (s : Finset ι)
    (F : ι → AbModel n) (a : AbIdx n) :
    (∑ i ∈ s, F i).val a = ∑ i ∈ s, (F i).val a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congr_arg ((F i).val a + ·) ih

private def abMul {k : ℕ} (n : Fin k → ℕ) (f g : AbModel n) : AbModel n :=
  ⟨fun c => ∑ a : AbIdx n, ∑ b : AbIdx n,
    if ∀ i : Fin k, (a i).1 + (b i).1 = (c i).1 then f.val a * g.val b else 0⟩

private def abZeroIdx {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) : AbIdx n :=
  fun i => ⟨0, by have := hn i; omega⟩

private theorem abMul_assoc {k : ℕ} (n : Fin k → ℕ) (f g h : AbModel n) :
    abMul n (abMul n f g) h = abMul n f (abMul n g h) := by
  apply AbModel.ext; intro d
  change ∑ ab : AbIdx n, ∑ c : AbIdx n,
      (if ∀ i, (ab i).1 + (c i).1 = (d i).1 then
        (∑ a : AbIdx n, ∑ b : AbIdx n, if ∀ i, (a i).1 + (b i).1 = (ab i).1 then f.val a * g.val b else 0) * h.val c
      else 0) =
    ∑ a : AbIdx n, ∑ bc : AbIdx n,
      (if ∀ i, (a i).1 + (bc i).1 = (d i).1 then
        f.val a * (∑ b : AbIdx n, ∑ c : AbIdx n, if ∀ i, (b i).1 + (c i).1 = (bc i).1 then g.val b * h.val c else 0)
      else 0)
  have hL :
      ∑ ab : AbIdx n, ∑ c : AbIdx n,
        (if ∀ i, (ab i).1 + (c i).1 = (d i).1 then
          (∑ a : AbIdx n, ∑ b : AbIdx n, if ∀ i, (a i).1 + (b i).1 = (ab i).1 then f.val a * g.val b else 0) * h.val c
        else 0) =
      ∑ a : AbIdx n, ∑ b : AbIdx n, ∑ c : AbIdx n,
        if ∀ i, (a i).1 + (b i).1 + (c i).1 = (d i).1 then f.val a * g.val b * h.val c else 0 := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    trans ∑ c : AbIdx n, ∑ a : AbIdx n, ∑ b : AbIdx n,
        ∑ ab : AbIdx n,
          if (∀ i, (ab i).1 + (c i).1 = (d i).1) ∧ (∀ i, (a i).1 + (b i).1 = (ab i).1)
          then f.val a * g.val b * h.val c else 0
    · apply Finset.sum_congr rfl; intro c _
      trans ∑ ab : AbIdx n, ∑ a : AbIdx n, ∑ b : AbIdx n,
          if (∀ i, (ab i).1 + (c i).1 = (d i).1) ∧ (∀ i, (a i).1 + (b i).1 = (ab i).1)
          then f.val a * g.val b * h.val c else 0
      · apply Finset.sum_congr rfl; intro ab _
        by_cases h1 : ∀ i, (ab i).1 + (c i).1 = (d i).1
        · rw [if_pos h1]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          by_cases h2 : ∀ i, (a i).1 + (b i).1 = (ab i).1
          · rw [if_pos h2, if_pos ⟨h1, h2⟩]
          · rw [if_neg h2, if_neg (fun ⟨_, h⟩ => h2 h)]
        · rw [if_neg h1]; symm
          apply Finset.sum_eq_zero; intro a _
          apply Finset.sum_eq_zero; intro b _
          rw [if_neg (fun ⟨h, _⟩ => h1 h)]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      by_cases htot : ∀ i, (a i).1 + (b i).1 + (c i).1 = (d i).1
      · have hlt : ∀ i, (a i).1 + (b i).1 < n i := fun i => by
          have := htot i; have := (d i).2; omega
        let ab0 : AbIdx n := fun i => ⟨(a i).1 + (b i).1, hlt i⟩
        rw [if_pos htot, Finset.sum_eq_single ab0]
        · rw [if_pos ⟨fun i => htot i, fun _ => rfl⟩]
        · intro ab _ hne
          rw [if_neg]; intro ⟨_, h2⟩; apply hne; funext i; ext; exact (h2 i).symm
        · intro hnot; exact (hnot (Finset.mem_univ ab0)).elim
      · rw [if_neg htot]
        apply Finset.sum_eq_zero; intro ab _
        rw [if_neg]; intro ⟨h1, h2⟩; apply htot; intro i; rw [h2 i]; exact h1 i
  have hR :
      ∑ a : AbIdx n, ∑ bc : AbIdx n,
        (if ∀ i, (a i).1 + (bc i).1 = (d i).1 then
          f.val a * (∑ b : AbIdx n, ∑ c : AbIdx n, if ∀ i, (b i).1 + (c i).1 = (bc i).1 then g.val b * h.val c else 0)
        else 0) =
      ∑ a : AbIdx n, ∑ b : AbIdx n, ∑ c : AbIdx n,
        if ∀ i, (a i).1 + (b i).1 + (c i).1 = (d i).1 then f.val a * g.val b * h.val c else 0 := by
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl; intro a _
    trans ∑ b : AbIdx n, ∑ c : AbIdx n, ∑ bc : AbIdx n,
        if (∀ i, (a i).1 + (bc i).1 = (d i).1) ∧ (∀ i, (b i).1 + (c i).1 = (bc i).1)
        then f.val a * (g.val b * h.val c) else 0
    · trans ∑ bc : AbIdx n, ∑ b : AbIdx n, ∑ c : AbIdx n,
          if (∀ i, (a i).1 + (bc i).1 = (d i).1) ∧ (∀ i, (b i).1 + (c i).1 = (bc i).1)
          then f.val a * (g.val b * h.val c) else 0
      · apply Finset.sum_congr rfl; intro bc _
        by_cases h1 : ∀ i, (a i).1 + (bc i).1 = (d i).1
        · rw [if_pos h1]
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _
          by_cases h2 : ∀ i, (b i).1 + (c i).1 = (bc i).1
          · rw [if_pos h2, if_pos ⟨h1, h2⟩]
          · rw [if_neg h2, if_neg (fun ⟨_, h⟩ => h2 h)]
        · rw [if_neg h1]; symm
          apply Finset.sum_eq_zero; intro b _
          apply Finset.sum_eq_zero; intro c _
          rw [if_neg (fun ⟨h, _⟩ => h1 h)]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      by_cases htot : ∀ i, (a i).1 + (b i).1 + (c i).1 = (d i).1
      · have hlt : ∀ i, (b i).1 + (c i).1 < n i := fun i => by
          have := htot i; have := (d i).2; omega
        let bc0 : AbIdx n := fun i => ⟨(b i).1 + (c i).1, hlt i⟩
        rw [if_pos htot, Finset.sum_eq_single bc0]
        · rw [if_pos ⟨fun i => by have := htot i; dsimp [bc0]; omega, fun _ => rfl⟩]; ring
        · intro bc _ hne
          rw [if_neg]; intro ⟨_, h2⟩; apply hne; funext i; ext; exact (h2 i).symm
        · intro hnot; exact (hnot (Finset.mem_univ bc0)).elim
      · rw [if_neg htot]
        apply Finset.sum_eq_zero; intro bc _
        rw [if_neg]; intro ⟨h1, h2⟩; apply htot; intro i; have := h1 i; have := h2 i; omega
  rw [hL, hR]

private theorem abMul_comm {k : ℕ} (n : Fin k → ℕ) (f g : AbModel n) :
    abMul n f g = abMul n g f := by
  apply AbModel.ext; intro c
  change ∑ a : AbIdx n, ∑ b : AbIdx n, _ = ∑ a : AbIdx n, ∑ b : AbIdx n, _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  have : (∀ i, (a i).1 + (b i).1 = (c i).1) ↔ (∀ i, (b i).1 + (a i).1 = (c i).1) :=
    forall_congr' fun i => by rw [Nat.add_comm]
  simp [this, mul_comm]

private theorem abMul_one_left {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (f : AbModel n) :
    abMul n (abSingle n (abZeroIdx n hn) 1) f = f := by
  apply AbModel.ext; intro c
  change ∑ a : AbIdx n, ∑ b : AbIdx n,
    (if ∀ i, (a i).1 + (b i).1 = (c i).1 then (if a = abZeroIdx n hn then (1 : ℚ) else 0) * f.val b else 0) = f.val c
  rw [Finset.sum_eq_single (abZeroIdx n hn)]
  · rw [Finset.sum_eq_single c]
    · simp [abZeroIdx]
    · intro b _ hne
      rw [if_neg]; intro h; apply hne; funext i; ext; simpa [abZeroIdx] using h i
    · intro h; exact (h (Finset.mem_univ c)).elim
  · intro a _ hne
    apply Finset.sum_eq_zero; intro b _
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem abMul_add_left {k : ℕ} (n : Fin k → ℕ) (f1 f2 g : AbModel n) :
    abMul n (f1 + f2) g = abMul n f1 g + abMul n f2 g := by
  apply AbModel.ext; intro c
  change ∑ a : AbIdx n, ∑ b : AbIdx n,
      (if ∀ i, (a i).1 + (b i).1 = (c i).1 then (f1.val a + f2.val a) * g.val b else 0) =
    (∑ a : AbIdx n, ∑ b : AbIdx n, if ∀ i, (a i).1 + (b i).1 = (c i).1 then f1.val a * g.val b else 0) +
    (∑ a : AbIdx n, ∑ b : AbIdx n, if ∀ i, (a i).1 + (b i).1 = (c i).1 then f2.val a * g.val b else 0)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  split_ifs <;> ring

private theorem abMul_add_right {k : ℕ} (n : Fin k → ℕ) (f g1 g2 : AbModel n) :
    abMul n f (g1 + g2) = abMul n f g1 + abMul n f g2 := by
  rw [abMul_comm, abMul_add_left, abMul_comm, abMul_comm n g2 f]

private theorem abMul_zero_left {k : ℕ} (n : Fin k → ℕ) (g : AbModel n) :
    abMul n 0 g = 0 := by
  apply AbModel.ext; intro c
  change ∑ a : AbIdx n, ∑ b : AbIdx n, (if ∀ i, (a i).1 + (b i).1 = (c i).1 then (0 : ℚ) * g.val b else 0) = 0
  simp

private theorem abMul_zero_right {k : ℕ} (n : Fin k → ℕ) (f : AbModel n) :
    abMul n f 0 = 0 := by
  rw [abMul_comm, abMul_zero_left]

private theorem abMul_smul_left {k : ℕ} (n : Fin k → ℕ) (c : ℚ) (f g : AbModel n) :
    abMul n (c • f) g = c • abMul n f g := by
  apply AbModel.ext; intro d
  change ∑ a : AbIdx n, ∑ b : AbIdx n,
      (if ∀ i, (a i).1 + (b i).1 = (d i).1 then (c * f.val a) * g.val b else 0) =
    c * ∑ a : AbIdx n, ∑ b : AbIdx n,
      (if ∀ i, (a i).1 + (b i).1 = (d i).1 then f.val a * g.val b else 0)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  split_ifs <;> ring

private theorem abMul_smul_right {k : ℕ} (n : Fin k → ℕ) (c : ℚ) (f g : AbModel n) :
    abMul n f (c • g) = c • abMul n f g := by
  rw [abMul_comm, abMul_smul_left, abMul_comm]

private theorem abMul_single {k : ℕ} (n : Fin k → ℕ) (a b : AbIdx n) (r s : ℚ) :
    abMul n (abSingle n a r) (abSingle n b s) =
      if h : ∀ i, (a i).1 + (b i).1 < n i then
        abSingle n (fun i => ⟨(a i).1 + (b i).1, h i⟩) (r * s)
      else 0 := by
  apply AbModel.ext; intro c
  change ∑ a' : AbIdx n, ∑ b' : AbIdx n,
    (if ∀ i, (a' i).1 + (b' i).1 = (c i).1 then (if a' = a then r else 0) * (if b' = b then s else 0) else 0) = _
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      split_ifs with h1 h2 h2
      · change r * s = if c = (fun i => ⟨(a i).1 + (b i).1, h2 i⟩) then r * s else 0
        rw [if_pos]; funext i; ext; exact (h1 i).symm
      · exfalso; apply h2; intro i; rw [h1 i]; exact (c i).2
      · change 0 = if c = (fun i => ⟨(a i).1 + (b i).1, h2 i⟩) then r * s else 0
        rw [if_neg]
        intro heq; apply h1; intro i
        exact (congr_arg (fun g : AbIdx n => (g i).1) heq).symm
      · rfl
    · intro b' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · intro a' _ hne
    apply Finset.sum_eq_zero; intro b' _
    simp [hne]
  · intro h; exact (h (Finset.mem_univ a)).elim

private instance instCommRingAbModel {k : ℕ} (n : Fin k → ℕ) [h : Fact (∀ i, 1 ≤ n i)] :
    CommRing (AbModel n) :=
  { (inferInstance : AddCommGroup (AbModel n)) with
    one := abSingle n (abZeroIdx n h.out) 1
    mul := abMul n
    mul_assoc := abMul_assoc n
    mul_comm := abMul_comm n
    one_mul := abMul_one_left n h.out
    mul_one := fun f => by change abMul n f (abSingle n (abZeroIdx n h.out) 1) = f; rw [abMul_comm, abMul_one_left]
    left_distrib := abMul_add_right n
    right_distrib := abMul_add_left n
    zero_mul := abMul_zero_left n
    mul_zero := abMul_zero_right n }

private instance instAlgebraAbModel {k : ℕ} (n : Fin k → ℕ) [Fact (∀ i, 1 ≤ n i)] :
    Algebra ℚ (AbModel n) :=
  Algebra.ofModule (fun c f g => abMul_smul_left n c f g) (fun c f g => abMul_smul_right n c f g)

private theorem part2_abelian :
    ∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
      Nonempty (Module.Basis (∀ i : Fin k, Fin (n i)) ℚ (AbelianAlg n)) ∧
      IsFrobeniusAlg (AbelianAlg n) := by
  intro k n hn
  have : Fact (∀ i, 1 ≤ n i) := ⟨hn⟩
  let abGen : Fin k → AbModel n := fun i =>
    if h : 1 < n i then
      abSingle n (fun j => if hj : j = i then ⟨1, hj ▸ h⟩ else ⟨0, by have := hn j; omega⟩) 1
    else 0
  have habGen_pow : ∀ (i : Fin k) (r : ℕ),
      (abGen i) ^ r =
        if hr : r < n i then
          abSingle n (fun j => if hj : j = i then ⟨r, hj ▸ hr⟩ else ⟨0, by have := hn j; omega⟩) 1
        else 0 := by
    intro i r
    induction r with
    | zero =>
      have h0 : 0 < n i := by have := hn i; omega
      simp only [pow_zero, h0, ↓reduceDIte]
      change abSingle n (abZeroIdx n hn) 1 = _
      congr 1; funext j; by_cases hj : j = i <;> simp [hj, abZeroIdx]
    | succ r ih =>
      rw [pow_succ, ih]
      by_cases hlt : r < n i
      · simp only [hlt, ↓reduceDIte]
        by_cases h1 : 1 < n i
        · have hgen : abGen i = abSingle n (fun j => if hj : j = i then ⟨1, hj ▸ h1⟩ else ⟨0, by have := hn j; omega⟩) 1 := by
            simp [abGen, h1]
          rw [hgen]
          change abMul n _ _ = _
          rw [abMul_single, mul_one]
          by_cases hlt' : r + 1 < n i
          · have hall : ∀ j : Fin k,
                ((if hj : j = i then (⟨r, hj ▸ hlt⟩ : Fin (n j)) else ⟨0, by have := hn j; omega⟩).1 +
                 (if hj : j = i then (⟨1, hj ▸ h1⟩ : Fin (n j)) else ⟨0, by have := hn j; omega⟩).1) < n j := by
              intro j; by_cases hj : j = i
              · subst hj; simpa using hlt'
              · simp [hj]; have := hn j; omega
            rw [dif_pos hall, dif_pos hlt']
            congr 1; funext j; by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          · have hnot : ¬ ∀ j : Fin k,
                ((if hj : j = i then (⟨r, hj ▸ hlt⟩ : Fin (n j)) else ⟨0, by have := hn j; omega⟩).1 +
                 (if hj : j = i then (⟨1, hj ▸ h1⟩ : Fin (n j)) else ⟨0, by have := hn j; omega⟩).1) < n j := by
              intro hall; have := hall i; simp at this; omega
            rw [dif_neg hnot, dif_neg hlt']
        · have hlt' : ¬ (r + 1 < n i) := by have := hn i; omega
          have hgen : abGen i = 0 := by simp [abGen, h1]
          rw [hgen, mul_zero, dif_neg hlt']
      · have hlt' : ¬ (r + 1 < n i) := by omega
        rw [dif_neg hlt, zero_mul, dif_neg hlt']
  have habGen_nilp : ∀ i : Fin k, (abGen i) ^ (n i) = 0 := fun i => by
    rw [habGen_pow i (n i), dif_neg (lt_irrefl _)]
  have hprod_pow : ∀ (d : Fin k →₀ ℕ),
      (∏ i : Fin k, (abGen i) ^ (d i)) =
        if h : ∀ i, d i < n i then abSingle n (fun i => ⟨d i, h i⟩) 1 else 0 := by
    intro d
    have hfinset : ∀ (s : Finset (Fin k)),
        (∏ i ∈ s, (abGen i) ^ (d i)) =
          if h : ∀ i ∈ s, d i < n i then
            abSingle n (fun j => if hj : j ∈ s then ⟨d j, h j hj⟩ else ⟨0, by have := hn j; omega⟩) 1
          else 0 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
          ↓reduceDIte]
        change abSingle n (abZeroIdx n hn) 1 = _
        congr 1
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, ih, habGen_pow i (d i)]
        by_cases hdi : d i < n i
        · by_cases hds : ∀ j ∈ s, d j < n j
          · have htot : ∀ j ∈ insert i s, d j < n j := by
              intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact hdi
              · exact hds j hj'
            rw [dif_pos hdi, dif_pos hds, dif_pos htot]
            change abMul n _ _ = _
            rw [abMul_single, mul_one]
            have hall : ∀ j : Fin k,
                ((if hj : j = i then (⟨d i, hj ▸ hdi⟩ : Fin (n j)) else ⟨0, by have := hn j; omega⟩).1 +
                 (if hj : j ∈ s then (⟨d j, hds j hj⟩ : Fin (n j)) else ⟨0, by have := hn j; omega⟩).1) < n j := by
              intro j; by_cases hj1 : j = i
              · subst hj1; simp [hi, hdi]
              · by_cases hj2 : j ∈ s
                · simp [hj1, hj2, hds j hj2]
                · simp [hj1, hj2]; have := hn j; omega
            rw [dif_pos hall]
            congr 1; funext j; by_cases hj1 : j = i
            · subst hj1; simp [hi]
            · by_cases hj2 : j ∈ s <;> simp [hj1, hj2]
          · have hnot : ¬ ∀ j ∈ insert i s, d j < n j := fun h =>
              hds (fun j hj => h j (Finset.mem_insert_of_mem hj))
            rw [dif_pos hdi, dif_neg hds, dif_neg hnot, mul_zero]
        · have hnot : ¬ ∀ j ∈ insert i s, d j < n j := fun h =>
            hdi (h i (Finset.mem_insert_self i s))
          rw [dif_neg hdi, dif_neg hnot, zero_mul]
    rw [hfinset Finset.univ]
    by_cases h : ∀ i, d i < n i
    · have h' : ∀ i ∈ (Finset.univ : Finset (Fin k)), d i < n i := fun i _ => h i
      rw [dif_pos h', dif_pos h]
      congr 1; funext j; simp
    · have h' : ¬ ∀ i ∈ (Finset.univ : Finset (Fin k)), d i < n i := fun hf =>
        h (fun i => hf i (Finset.mem_univ i))
      rw [dif_neg h', dif_neg h]
  let I : Ideal (MvPolynomial (Fin k) ℚ) :=
    Ideal.span (Set.range fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ (n i))
  let ev : MvPolynomial (Fin k) ℚ →ₐ[ℚ] AbModel n := MvPolynomial.aeval abGen
  have hI_le : I ≤ RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change ev ((MvPolynomial.X i) ^ (n i)) = 0
    rw [map_pow, MvPolynomial.aeval_X]
    exact habGen_nilp i
  let toModel : AbelianAlg n →ₐ[ℚ] AbModel n := Ideal.Quotient.liftₐ I ev hI_le
  have htoModel_mon : ∀ (d : Fin k →₀ ℕ) (c : ℚ),
      toModel (Ideal.Quotient.mk I (MvPolynomial.monomial d c)) =
        if h : ∀ i, d i < n i then abSingle n (fun i => ⟨d i, h i⟩) c else 0 := by
    intro d c
    change MvPolynomial.aeval abGen (MvPolynomial.monomial d c) = _
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        hprod_pow d, Algebra.algebraMap_eq_smul_one]
    split_ifs with h
    · rw [Algebra.smul_mul_assoc, one_mul]
      apply AbModel.ext; intro a; change c * (if a = _ then (1 : ℚ) else 0) = if a = _ then c else 0; split_ifs <;> ring
    · rw [mul_zero]
  let fromModel : AbModel n → AbelianAlg n := fun f =>
    ∑ a : AbIdx n, f.val a • Ideal.Quotient.mk I
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (a i).1) (1 : ℚ))
  have hright : Function.RightInverse fromModel toModel := fun f => by
    unfold fromModel
    rw [map_sum]
    apply AbModel.ext; intro b
    rw [abModel_val_sum]
    rw [Finset.sum_eq_single b]
    · rw [map_smul, htoModel_mon]
      have hlt : ∀ i, (Finsupp.equivFunOnFinite.symm fun i => (b i).1) i < n i := fun i => (b i).2
      rw [dif_pos hlt]
      change f.val b * (if b = (fun i => ⟨(b i).1, hlt i⟩) then (1 : ℚ) else 0) = f.val b
      rw [if_pos (by funext i; rfl), mul_one]
    · intro a _ hne
      rw [map_smul, htoModel_mon]
      have hlt : ∀ i, (Finsupp.equivFunOnFinite.symm fun i => (a i).1) i < n i := fun i => (a i).2
      rw [dif_pos hlt]
      change f.val a * (if b = (fun i => ⟨(a i).1, hlt i⟩) then (1 : ℚ) else 0) = 0
      rw [if_neg]
      · ring
      · intro heq; apply hne; funext i; ext
        exact (congr_arg (fun g : AbIdx n => (g i).1) heq).symm
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hleft : Function.LeftInverse fromModel toModel := fun x => by
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    have hlin : ∀ h1 h2 : AbModel n, fromModel (h1 + h2) = fromModel h1 + fromModel h2 := by
      intro h1 h2; unfold fromModel
      simp only [show ∀ a, (h1 + h2).val a = h1.val a + h2.val a from fun _ => rfl,
        add_smul, Finset.sum_add_distrib]
    have hzero : fromModel 0 = 0 := by
      unfold fromModel; apply Finset.sum_eq_zero; intro a _; change (0 : ℚ) • _ = 0; simp
    induction p using MvPolynomial.induction_on' with
    | monomial d c =>
      change fromModel (toModel (Ideal.Quotient.mk I (MvPolynomial.monomial d c))) =
        Ideal.Quotient.mk I (MvPolynomial.monomial d c)
      rw [htoModel_mon]
      by_cases hlt : ∀ i, d i < n i
      · rw [dif_pos hlt]
        unfold fromModel abSingle
        let a0 : AbIdx n := fun i => ⟨d i, hlt i⟩
        rw [Finset.sum_eq_single a0]
        · change (if a0 = a0 then c else 0) • Ideal.Quotient.mk I _ = _
          rw [if_pos rfl]
          have hdeq : (Finsupp.equivFunOnFinite.symm fun i => (a0 i).1) = d := by
            ext i; rfl
          rw [hdeq]
          change c • Ideal.Quotient.mkₐ ℚ I (MvPolynomial.monomial d (1 : ℚ)) =
            Ideal.Quotient.mkₐ ℚ I (MvPolynomial.monomial d c)
          rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        · intro a _ hne
          change (if a = a0 then c else 0) • _ = 0
          rw [if_neg hne, zero_smul]
        · intro h; exact (h (Finset.mem_univ a0)).elim
      · rw [dif_neg hlt, hzero]
        push Not at hlt
        rcases hlt with ⟨i0, hi0⟩
        symm
        rw [Ideal.Quotient.eq_zero_iff_mem]
        let d' : Fin k →₀ ℕ := d - Finsupp.single i0 (n i0)
        have hfac : MvPolynomial.monomial d c =
            MvPolynomial.monomial d' c * (MvPolynomial.X i0) ^ (n i0) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
          refine congr_arg (fun e => MvPolynomial.monomial e c) ?_
          ext j
          by_cases hj : j = i0
          · subst hj; simp [d']; omega
          · simp [d', hj]
        rw [hfac]
        exact Ideal.mul_mem_left I _ (Ideal.subset_span ⟨i0, rfl⟩)
    | add p1 p2 ih1 ih2 =>
      rw [map_add, map_add, hlin, ih1, ih2]
  let e : AbelianAlg n ≃ₐ[ℚ] AbModel n :=
    AlgEquiv.ofBijective toModel
      ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  let eVal : AbModel n ≃ₗ[ℚ] (AbIdx n → ℚ) :=
    { toFun := fun f => f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let bModel : Module.Basis (AbIdx n) ℚ (AbModel n) :=
    (Pi.basisFun ℚ (AbIdx n)).map eVal.symm
  let topIdx : AbIdx n := fun i => ⟨n i - 1, by have := hn i; omega⟩
  let dualIdx : AbIdx n → AbIdx n := fun a i => ⟨n i - 1 - (a i).1, by have := hn i; omega⟩
  have hdual_invol : ∀ a : AbIdx n, dualIdx (dualIdx a) = a := fun a => by
    funext i; ext; dsimp [dualIdx]; have := (a i).2; omega
  let lam : AbModel n →ₗ[ℚ] ℚ :=
    { toFun := fun f => f.val topIdx
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hlam_single : ∀ (f : AbModel n) (a : AbIdx n),
      lam (f * abSingle n (dualIdx a) 1) = f.val a := by
    intro f a
    change (abMul n f (abSingle n (dualIdx a) 1)).val topIdx = f.val a
    unfold abMul abSingle
    dsimp only
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single (dualIdx a)]
      · rw [if_pos (fun i => by dsimp [dualIdx, topIdx]; have := (a i).2; omega)]
        simp
      · intro b _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a' _ hne
      apply Finset.sum_eq_zero; intro b _
      by_cases hb : b = dualIdx a
      · subst hb
        rw [if_neg]
        intro h; apply hne; funext i; ext
        have := h i; dsimp [dualIdx, topIdx] at this; have := (a i).2; omega
      · simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hFrobModel : IsFrobeniusAlg (AbModel n) := by
    let toFun : AbModel n → (AbModel n →ₗ[ℚ] ℚ) := fun u =>
      { toFun := fun v => lam (u * v)
        map_add' := fun v1 v2 => by rw [mul_add, map_add]
        map_smul' := fun c v => by rw [Algebra.mul_smul_comm, map_smul]; rfl }
    let invFun : (AbModel n →ₗ[ℚ] ℚ) → AbModel n := fun L =>
      ⟨fun a => L (abSingle n (dualIdx a) 1)⟩
    let Phi : AbModel n ≃ₗ[ℚ] (AbModel n →ₗ[ℚ] ℚ) :=
      { toFun := toFun
        map_add' := fun u1 u2 => by ext v; change lam ((u1 + u2) * v) = lam (u1 * v) + lam (u2 * v); rw [add_mul, map_add]
        map_smul' := fun c u => by
          ext v; change lam ((c • u) * v) = c * lam (u * v)
          rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
        invFun := invFun
        left_inv := fun f => by apply AbModel.ext; intro a; exact hlam_single f a
        right_inv := fun L => by
          ext v
          have hv : v = ∑ b : AbIdx n, v.val b • abSingle n b 1 := by
            apply AbModel.ext; intro c; rw [abModel_val_sum]
            change v.val c = ∑ b : AbIdx n, v.val b * (if c = b then (1 : ℚ) else 0)
            rw [Finset.sum_eq_single c]
            · simp
            · intro b _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ c)).elim
          conv_lhs => rw [hv]
          conv_rhs => rw [hv]
          rw [map_sum, map_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          congr 1
          have hb : b = dualIdx (dualIdx b) := (hdual_invol b).symm
          conv_lhs => rw [hb]
          change lam (invFun L * abSingle n (dualIdx (dualIdx b)) 1) = L (abSingle n b 1)
          rw [hlam_single]
          change L (abSingle n (dualIdx (dualIdx b)) 1) = L (abSingle n b 1)
          rw [hdual_invol b] }
    exact ⟨lam, Phi, fun _ _ => rfl⟩
  exact ⟨⟨basis_of_algEquiv e bModel⟩, isFrobeniusAlg_of_algEquiv e hFrobModel⟩

-- ============================================================
-- Section 3: Redundant V_4 presentation -> 3-dim non-Frobenius algebra
-- ============================================================

private structure V4Model where
  val : Fin 3 → ℚ

private lemma V4Model.ext {f g : V4Model} (h : ∀ i, f.val i = g.val i) : f = g := by
  cases f; cases g; congr 1; exact funext h

private instance instAddCommGroupV4Model : AddCommGroup V4Model where
  add f g := ⟨f.val + g.val⟩
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul n f := ⟨n • f.val⟩
  add_assoc f g h := by apply V4Model.ext; intro i; exact add_assoc (f.val i) (g.val i) (h.val i)
  zero_add f := by apply V4Model.ext; intro i; exact zero_add (f.val i)
  add_zero f := by apply V4Model.ext; intro i; exact add_zero (f.val i)
  neg_add_cancel f := by apply V4Model.ext; intro i; exact neg_add_cancel (f.val i)
  add_comm f g := by apply V4Model.ext; intro i; exact add_comm (f.val i) (g.val i)
  sub_eq_add_neg f g := by apply V4Model.ext; intro i; exact sub_eq_add_neg (f.val i) (g.val i)
  nsmul_zero f := by apply V4Model.ext; intro i; exact zero_nsmul (f.val i)
  nsmul_succ n f := by apply V4Model.ext; intro i; exact succ_nsmul (f.val i) n
  zsmul_zero' f := by apply V4Model.ext; intro i; exact zero_zsmul (f.val i)
  zsmul_succ' n f := by apply V4Model.ext; intro i; change (↑(n + 1) : ℤ) • f.val i = (↑n : ℤ) • f.val i + f.val i; rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := by apply V4Model.ext; intro i; change Int.negSucc n • f.val i = -((↑(n + 1) : ℤ) • f.val i); rw [Int.negSucc_eq, neg_zsmul]; rfl

private instance instModuleV4Model : Module ℚ V4Model where
  smul c f := ⟨c • f.val⟩
  one_smul f := by apply V4Model.ext; intro i; exact one_mul (f.val i)
  mul_smul c1 c2 f := by apply V4Model.ext; intro i; exact mul_assoc c1 c2 (f.val i)
  smul_zero c := by apply V4Model.ext; intro i; exact mul_zero c
  smul_add c f g := by apply V4Model.ext; intro i; exact mul_add c (f.val i) (g.val i)
  add_smul c1 c2 f := by apply V4Model.ext; intro i; exact add_mul c1 c2 (f.val i)
  zero_smul f := by apply V4Model.ext; intro i; exact zero_mul (f.val i)

private def v4Mul (f g : V4Model) : V4Model :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => f.val 0 * g.val 0
    | ⟨1, _⟩ => f.val 0 * g.val 1 + f.val 1 * g.val 0
    | ⟨2, _⟩ => f.val 0 * g.val 2 + f.val 2 * g.val 0⟩

private def v4One : V4Model := ⟨fun i => if i = 0 then 1 else 0⟩

private instance instCommRingV4Model : CommRing V4Model :=
  { (inferInstance : AddCommGroup V4Model) with
    one := v4One
    mul := v4Mul
    mul_assoc := fun f g h => by
      apply V4Model.ext; intro i; fin_cases i
      · change f.val 0 * g.val 0 * h.val 0 = f.val 0 * (g.val 0 * h.val 0); ring
      · change f.val 0 * g.val 0 * h.val 1 + (f.val 0 * g.val 1 + f.val 1 * g.val 0) * h.val 0 =
          f.val 0 * (g.val 0 * h.val 1 + g.val 1 * h.val 0) + f.val 1 * (g.val 0 * h.val 0); ring
      · change f.val 0 * g.val 0 * h.val 2 + (f.val 0 * g.val 2 + f.val 2 * g.val 0) * h.val 0 =
          f.val 0 * (g.val 0 * h.val 2 + g.val 2 * h.val 0) + f.val 2 * (g.val 0 * h.val 0); ring
    mul_comm := fun f g => by
      apply V4Model.ext; intro i; fin_cases i
      · change f.val 0 * g.val 0 = g.val 0 * f.val 0; ring
      · change f.val 0 * g.val 1 + f.val 1 * g.val 0 = g.val 0 * f.val 1 + g.val 1 * f.val 0; ring
      · change f.val 0 * g.val 2 + f.val 2 * g.val 0 = g.val 0 * f.val 2 + g.val 2 * f.val 0; ring
    one_mul := fun f => by
      apply V4Model.ext; intro i; fin_cases i
      · change 1 * f.val 0 = f.val 0; ring
      · change 1 * f.val 1 + 0 * f.val 0 = f.val 1; ring
      · change 1 * f.val 2 + 0 * f.val 0 = f.val 2; ring
    mul_one := fun f => by
      apply V4Model.ext; intro i; fin_cases i
      · change f.val 0 * 1 = f.val 0; ring
      · change f.val 0 * 0 + f.val 1 * 1 = f.val 1; ring
      · change f.val 0 * 0 + f.val 2 * 1 = f.val 2; ring
    left_distrib := fun f g h => by
      apply V4Model.ext; intro i; fin_cases i
      · change f.val 0 * (g.val 0 + h.val 0) = f.val 0 * g.val 0 + f.val 0 * h.val 0; ring
      · change f.val 0 * (g.val 1 + h.val 1) + f.val 1 * (g.val 0 + h.val 0) =
          (f.val 0 * g.val 1 + f.val 1 * g.val 0) + (f.val 0 * h.val 1 + f.val 1 * h.val 0); ring
      · change f.val 0 * (g.val 2 + h.val 2) + f.val 2 * (g.val 0 + h.val 0) =
          (f.val 0 * g.val 2 + f.val 2 * g.val 0) + (f.val 0 * h.val 2 + f.val 2 * h.val 0); ring
    right_distrib := fun f g h => by
      apply V4Model.ext; intro i; fin_cases i
      · change (f.val 0 + g.val 0) * h.val 0 = f.val 0 * h.val 0 + g.val 0 * h.val 0; ring
      · change (f.val 0 + g.val 0) * h.val 1 + (f.val 1 + g.val 1) * h.val 0 =
          (f.val 0 * h.val 1 + f.val 1 * h.val 0) + (g.val 0 * h.val 1 + g.val 1 * h.val 0); ring
      · change (f.val 0 + g.val 0) * h.val 2 + (f.val 2 + g.val 2) * h.val 0 =
          (f.val 0 * h.val 2 + f.val 2 * h.val 0) + (g.val 0 * h.val 2 + g.val 2 * h.val 0); ring
    zero_mul := fun f => by
      apply V4Model.ext; intro i; fin_cases i
      · change 0 * f.val 0 = 0; ring
      · change 0 * f.val 1 + 0 * f.val 0 = 0; ring
      · change 0 * f.val 2 + 0 * f.val 0 = 0; ring
    mul_zero := fun f => by
      apply V4Model.ext; intro i; fin_cases i
      · change f.val 0 * 0 = 0; ring
      · change f.val 0 * 0 + f.val 1 * 0 = 0; ring
      · change f.val 0 * 0 + f.val 2 * 0 = 0; ring }

private instance instAlgebraV4Model : Algebra ℚ V4Model :=
  Algebra.ofModule
    (fun c f g => by
      apply V4Model.ext; intro i; fin_cases i
      · change (c * f.val 0) * g.val 0 = c * (f.val 0 * g.val 0); ring
      · change (c * f.val 0) * g.val 1 + (c * f.val 1) * g.val 0 = c * (f.val 0 * g.val 1 + f.val 1 * g.val 0); ring
      · change (c * f.val 0) * g.val 2 + (c * f.val 2) * g.val 0 = c * (f.val 0 * g.val 2 + f.val 2 * g.val 0); ring)
    (fun c f g => by
      apply V4Model.ext; intro i; fin_cases i
      · change f.val 0 * (c * g.val 0) = c * (f.val 0 * g.val 0); ring
      · change f.val 0 * (c * g.val 1) + f.val 1 * (c * g.val 0) = c * (f.val 0 * g.val 1 + f.val 1 * g.val 0); ring
      · change f.val 0 * (c * g.val 2) + f.val 2 * (c * g.val 0) = c * (f.val 0 * g.val 2 + f.val 2 * g.val 0); ring)

private def v4X : V4Model := ⟨fun i => if i = 1 then 1 else 0⟩
private def v4Y : V4Model := ⟨fun i => if i = 2 then 1 else 0⟩

private theorem v4_rels :
    v4X ^ 2 = 0 ∧ v4Y ^ 2 = 0 ∧ (v4X + v4Y) ^ 2 = 0 ∧ v4X * v4Y = v4Y * v4X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq]; apply V4Model.ext; intro i; fin_cases i
    · change (0 : ℚ) * 0 = 0; ring
    · change (0 : ℚ) * 1 + 1 * 0 = 0; ring
    · change (0 : ℚ) * 0 + 0 * 0 = 0; ring
  · rw [sq]; apply V4Model.ext; intro i; fin_cases i
    · change (0 : ℚ) * 0 = 0; ring
    · change (0 : ℚ) * 0 + 0 * 0 = 0; ring
    · change (0 : ℚ) * 1 + 1 * 0 = 0; ring
  · rw [sq]; apply V4Model.ext; intro i; fin_cases i
    · change ((0 : ℚ) + 0) * (0 + 0) = 0; ring
    · change ((0 : ℚ) + 0) * (1 + 0) + (1 + 0) * (0 + 0) = 0; ring
    · change ((0 : ℚ) + 0) * (0 + 1) + (0 + 1) * (0 + 0) = 0; ring
  · exact mul_comm v4X v4Y

private theorem part3_redundant_v4 :
    Nonempty (Module.Basis (Fin 3) ℚ RedundantV4Alg) ∧
    ¬ IsFrobeniusAlg RedundantV4Alg ∧
    ∀ lam : RedundantV4Alg →ₗ[ℚ] ℚ, ∃ v : RedundantV4Alg, v ≠ 0 ∧ ∀ u : RedundantV4Alg, lam (u * v) = 0 := by
  let qX : RedundantV4Alg := RingQuot.mkAlgHom ℚ RedundantV4Rel (FreeAlgebra.ι ℚ 0)
  let qY : RedundantV4Alg := RingQuot.mkAlgHom ℚ RedundantV4Rel (FreeAlgebra.ι ℚ 1)
  have hqX2 : qX ^ 2 = 0 := by
    rw [← map_pow, ← map_zero (RingQuot.mkAlgHom ℚ RedundantV4Rel)]
    exact RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.x_sq
  have hqY2 : qY ^ 2 = 0 := by
    rw [← map_pow, ← map_zero (RingQuot.mkAlgHom ℚ RedundantV4Rel)]
    exact RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.y_sq
  have hqSum2 : (qX + qY) ^ 2 = 0 := by
    rw [← map_add, ← map_pow, ← map_zero (RingQuot.mkAlgHom ℚ RedundantV4Rel)]
    exact RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.sum_sq
  have hqComm : qX * qY = qY * qX := by
    rw [← map_mul, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.comm
  have hqXY : qX * qY = 0 := by
    have h2 : (2 : ℚ) • (qX * qY) = 0 := by
      have hexp : (qX + qY) ^ 2 = qX ^ 2 + qX * qY + qY * qX + qY ^ 2 := by
        rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq]; abel
      rw [hqSum2, hqX2, hqY2, ← hqComm, zero_add, add_zero] at hexp
      have htwo : qX * qY + qX * qY = (2 : ℚ) • (qX * qY) := by
        rw [show (2 : ℚ) = 1 + 1 from by norm_num, add_smul, one_smul]
      rw [htwo] at hexp
      exact hexp.symm
    have hhalf := congr_arg (fun z : RedundantV4Alg => (2⁻¹ : ℚ) • z) h2
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul, smul_zero] at hhalf
    exact hhalf
  have hqYX : qY * qX = 0 := hqComm ▸ hqXY
  let toModel : RedundantV4Alg →ₐ[ℚ] V4Model :=
    RingQuot.liftAlgHom ℚ
      ⟨FreeAlgebra.lift ℚ ![v4X, v4Y], by
        intro x y hrel
        cases hrel with
        | x_sq => simp [v4_rels.1]
        | y_sq => simp [v4_rels.2.1]
        | sum_sq => simp [v4_rels.2.2.1]
        | comm => simp [v4_rels.2.2.2]⟩
  let fromModel : V4Model → RedundantV4Alg := fun f =>
    f.val 0 • (1 : RedundantV4Alg) + f.val 1 • qX + f.val 2 • qY
  have hright : Function.RightInverse fromModel toModel := fun f => by
    unfold fromModel
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_one]
    have hx : toModel qX = v4X := by simp [toModel, qX]
    have hy : toModel qY = v4Y := by simp [toModel, qY]
    rw [hx, hy]
    apply V4Model.ext; intro i; fin_cases i
    · change f.val 0 * 1 + f.val 1 * 0 + f.val 2 * 0 = f.val 0; ring
    · change f.val 0 * 0 + f.val 1 * 1 + f.val 2 * 0 = f.val 1; ring
    · change f.val 0 * 0 + f.val 1 * 0 + f.val 2 * 1 = f.val 2; ring
  have hfrom_mul : ∀ f g : V4Model, fromModel (f * g) = fromModel f * fromModel g := fun f g => by
    unfold fromModel
    have hx2 : qX * qX = 0 := by rw [← sq]; exact hqX2
    have hy2 : qY * qY = 0 := by rw [← sq]; exact hqY2
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      one_mul, mul_one, hx2, hy2, hqXY, hqYX, smul_zero, add_zero]
    change (f.val 0 * g.val 0) • (1 : RedundantV4Alg) + (f.val 0 * g.val 1 + f.val 1 * g.val 0) • qX +
      (f.val 0 * g.val 2 + f.val 2 * g.val 0) • qY = _
    simp only [add_smul]
    rw [mul_comm (g.val 0) (f.val 0), mul_comm (g.val 0) (f.val 1), mul_comm (g.val 0) (f.val 2),
      mul_comm (g.val 1) (f.val 0), mul_comm (g.val 2) (f.val 0)]
    abel
  have hleft : Function.LeftInverse fromModel toModel := fun a => by
    rcases RingQuot.mkAlgHom_surjective ℚ RedundantV4Rel a with ⟨x, rfl⟩
    induction x using FreeAlgebra.induction with
    | grade0 c =>
        rw [AlgHom.commutes, AlgHom.commutes]
        unfold fromModel
        have h0 : algebraMap ℚ V4Model c = ⟨fun i => if i = 0 then c else 0⟩ := by
          rw [Algebra.algebraMap_eq_smul_one]
          apply V4Model.ext; intro i; fin_cases i
          · change c * 1 = c; ring
          · change c * 0 = 0; ring
          · change c * 0 = 0; ring
        rw [h0]
        simp [Algebra.algebraMap_eq_smul_one]
    | grade1 i =>
        fin_cases i
        · have hx : toModel qX = v4X := by simp [toModel, qX]
          change fromModel (toModel qX) = qX
          rw [hx]; simp [fromModel, v4X]
        · have hy : toModel qY = v4Y := by simp [toModel, qY]
          change fromModel (toModel qY) = qY
          rw [hy]; simp [fromModel, v4Y]
    | add x y ihx ihy =>
        rw [map_add, map_add]
        have hlin : ∀ h1 h2 : V4Model, fromModel (h1 + h2) = fromModel h1 + fromModel h2 := fun h1 h2 => by
          unfold fromModel
          simp only [show ∀ i, (h1 + h2).val i = h1.val i + h2.val i from fun _ => rfl, add_smul]
          abel
        rw [hlin, ihx, ihy]
    | mul x y ihx ihy =>
        rw [map_mul, map_mul, hfrom_mul, ihx, ihy]
  let e : RedundantV4Alg ≃ₐ[ℚ] V4Model :=
    AlgEquiv.ofBijective toModel
      ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  have hdeg : ∀ lam : RedundantV4Alg →ₗ[ℚ] ℚ,
      ∃ v : RedundantV4Alg, v ≠ 0 ∧ ∀ u : RedundantV4Alg, lam (u * v) = 0 := by
    intro lam
    let lamM : V4Model →ₗ[ℚ] ℚ := lam.comp e.symm.toLinearMap
    by_cases hx : lamM v4X = 0
    · refine ⟨e.symm v4X, ?_, ?_⟩
      · intro h0
        have := congr_arg e h0
        rw [AlgEquiv.apply_symm_apply, map_zero] at this
        have h1 := congr_arg (fun f : V4Model => f.val 1) this
        change (1 : ℚ) = 0 at h1
        exact one_ne_zero h1
      · intro u
        have hmul : e u * v4X = ((e u).val 0) • v4X := by
          apply V4Model.ext; intro i; fin_cases i
          · change (e u).val 0 * 0 = (e u).val 0 * 0; ring
          · change (e u).val 0 * 1 + (e u).val 1 * 0 = (e u).val 0 * 1; ring
          · change (e u).val 0 * 0 + (e u).val 2 * 0 = (e u).val 0 * 0; ring
        have : lam (u * e.symm v4X) = lamM (e u * v4X) := by
          change lam (u * e.symm v4X) = lam (e.symm (e u * v4X))
          rw [map_mul e.symm, AlgEquiv.symm_apply_apply]
        rw [this, hmul, map_smul, smul_eq_mul, hx, mul_zero]
    · let vM : V4Model := lamM v4Y • v4X - lamM v4X • v4Y
      refine ⟨e.symm vM, ?_, ?_⟩
      · intro h0
        have := congr_arg e h0
        rw [AlgEquiv.apply_symm_apply, map_zero] at this
        have h2 := congr_arg (fun f : V4Model => f.val 2) this
        change lamM v4Y * 0 - lamM v4X * 1 = 0 at h2
        rw [mul_zero, zero_sub, mul_one, neg_eq_zero] at h2
        exact hx h2
      · intro u
        have hmul : e u * vM = ((e u).val 0) • vM := by
          apply V4Model.ext; intro i; fin_cases i
          · change (e u).val 0 * (lamM v4Y * 0 - lamM v4X * 0) =
              (e u).val 0 * (lamM v4Y * 0 - lamM v4X * 0); ring
          · change (e u).val 0 * (lamM v4Y * 1 - lamM v4X * 0) + (e u).val 1 * (lamM v4Y * 0 - lamM v4X * 0) =
              (e u).val 0 * (lamM v4Y * 1 - lamM v4X * 0); ring
          · change (e u).val 0 * (lamM v4Y * 0 - lamM v4X * 1) + (e u).val 2 * (lamM v4Y * 0 - lamM v4X * 0) =
              (e u).val 0 * (lamM v4Y * 0 - lamM v4X * 1); ring
        have : lam (u * e.symm vM) = lamM (e u * vM) := by
          change lam (u * e.symm vM) = lam (e.symm (e u * vM))
          rw [map_mul e.symm, AlgEquiv.symm_apply_apply]
        rw [this, hmul, map_smul, smul_eq_mul]
        have hlamvM : lamM vM = 0 := by
          simp only [vM, map_sub, map_smul, smul_eq_mul]; ring
        rw [hlamvM, mul_zero]
  have hnotFrob : ¬ IsFrobeniusAlg RedundantV4Alg := by
    rintro ⟨lam, Phi, hPhi⟩
    rcases hdeg lam with ⟨v, hv0, hv_orth⟩
    have hPhiv : Phi v = 0 := by
      ext u
      rw [hPhi]
      have hcomm : v * u = u * v := by
        apply e.injective; rw [map_mul, map_mul, mul_comm]
      rw [hcomm]
      exact hv_orth u
    exact hv0 (Phi.injective (by rw [hPhiv, map_zero]))
  let eVal : V4Model ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun f => f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨⟨basis_of_algEquiv e ((Pi.basisFun ℚ (Fin 3)).map eVal.symm)⟩, hnotFrob, hdeg⟩

-- ============================================================
-- Section 4: Main theorem assembly
-- ============================================================

theorem OMA.solution : type_of% @OMA.S_mo_469231.main :=
  ⟨part1_dihedral, part2_abelian, part3_redundant_v4⟩
