import OMAStatements.S_mo_119273
import Mathlib

namespace OMA.S_mo_119273.Aux
open OMA.S_mo_119273

def ee (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) where
  toFun x := ⟨2 * x.1.val + x.2.val, by have := x.1.2; have := x.2.2; omega⟩
  invFun r := (⟨r.val / 2, by have := r.2; omega⟩, ⟨r.val % 2, by omega⟩)
  left_inv x := by
    rcases x with ⟨i, b⟩
    have := b.2
    ext <;> simp <;> omega
  right_inv r := by
    ext; simp; omega

theorem part1 {R : Type} [CommRing R] (k : ℕ) (a : Fin k → ℤ) (w : ℤ → R)
    (hw : ∀ m : ℤ, w (2 * m + 1) = 0) :
    schurDet w (doubleEvenPartition a) = (schurDet (fun m => w (2 * m)) a) ^ 2 := by
  unfold schurDet
  rw [← Matrix.det_submatrix_equiv_self (ee k)]
  have hM : (giambelliMatrix w (doubleEvenPartition a)).submatrix (ee k) (ee k) =
      Matrix.blockDiagonal (fun _ : Fin 2 => giambelliMatrix (fun m => w (2 * m)) a) := by
    ext ⟨i, b⟩ ⟨j, b'⟩
    have hidx : ∀ h, (⟨(2 * i.val + b.val) / 2, h⟩ : Fin k) = i := fun h => by
      ext; simp; have := b.2; omega
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, giambelliMatrix,
      doubleEvenPartition, ee, Equiv.coe_fn_mk, hidx]
    fin_cases b <;> fin_cases b' <;> simp
    · congr 1; ring
    · have := hw (a i - i + j); rw [← this]; congr 1; ring
    · have := hw (a i - i + j - 1); rw [← this]; congr 1; ring
    · congr 1; ring
  rw [hM, Matrix.det_blockDiagonal, Fin.prod_univ_two, sq]

def sqHom (R : Type) [CommRing R] (h2 : ∀ x : R, x + x = 0) : R →+* R where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2
  map_zero' := by simp
  map_add' x y := by have := h2 (x * y); linear_combination this

theorem sum_even_odd {R : Type} [CommRing R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), f i =
      ∑ r ∈ Finset.range (n + 1), f (2 * r) + ∑ r ∈ Finset.range n, f (2 * r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun r => f (2 * r)) (n + 1),
      Finset.sum_range_succ (fun r => f (2 * r + 1)) n]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
    ring

def cS {R : Type} [CommRing R] (P1 P2 : R) : ℤ → R :=
  fun j => if j = 0 then 1 else if j = 1 then -P1 else if j = 2 then P1 ^ 2 - P2 else 0

def pS {R : Type} [CommRing R] (P1 P2 : R) : ℤ → R :=
  fun j => if j = 0 then 1 else if j = 1 then P1 else if j = 2 then P2 else 0

theorem whitney_of {R : Type} [CommRing R] (P1 P2 : R) (h3 : P1 ^ 3 = 2 * P1 * P2)
    (h4 : P1 ^ 2 * P2 = P2 ^ 2) : IsWhitneyPair R 2 2 (cS P1 P2) (pS P1 P2) := by
  refine ⟨by simp [cS], by simp [pS], fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [cS, pS, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  · simp [cS, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  · simp [pS, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  · intro d hd
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with rfl | rfl | rfl | rfl | h5
    · simp [Finset.sum_range_succ, cS, pS]
    · simp [Finset.sum_range_succ, cS, pS]; ring
    · simp [Finset.sum_range_succ, cS, pS]; linear_combination h3
    · simp [Finset.sum_range_succ, cS, pS]; linear_combination h4
    · apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_range] at hr
      by_cases hr2 : r ≤ 2
      · have : pS P1 P2 ((d - r : ℕ) : ℤ) = 0 := by
          simp [pS, show d - r ≠ 0 by omega, show ((d - r : ℕ) : ℤ) ≠ 1 by omega,
            show ((d - r : ℕ) : ℤ) ≠ 2 by omega]
        rw [this, mul_zero]
      · have : cS P1 P2 (r : ℤ) = 0 := by
          simp [cS, show r ≠ 0 by omega, show (r : ℤ) ≠ 1 by omega,
            show (r : ℤ) ≠ 2 by omega]
        rw [this, zero_mul]

theorem ring_ids {R : Type} [CommRing R] (y1 y2 y3 y4 : R) (h1 : y1 ^ 2 = 0) (h2 : y2 ^ 2 = 0)
    (h3 : y3 ^ 2 = 0) (h4 : y4 ^ 2 = 0) (h5 : (5 : R) = 0) :
    let X := y1 + y2 + y3 + y4
    let Q := 3 * y1 * y2 + 3 * y3 * y4 + y1 * y3 + y2 * y4 - y1 * y4 - y2 * y3
    X ^ 3 = 2 * X * Q ∧ X ^ 2 * Q = Q ^ 2 ∧ X ^ 4 = 24 * (y1 * y2 * y3 * y4) := by
  intro X Q
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((1)*y1 + (-3)*y2 + (1)*y3 + (5)*y4)*h1 + ((-3)*y1 + (1)*y2 + (5)*y3 + (1)*y4)*h2 + ((1)*y1 + (5)*y2 + (1)*y3 + (-3)*y4)*h3 + ((5)*y1 + (1)*y2 + (-3)*y3 + (1)*y4)*h4
  · linear_combination ((3)*y1*y2 + (5)*y3*y4 + (1)*y1*y3 + (11)*y2*y4 + (-1)*y1*y4 + (1)*y2*y3 + (-3)*y2^2 + (1)*y3^2 + (-3)*y4^2)*h1 + ((1)*y1*y4 + (11)*y1*y3 + (3)*y1*y2 + (5)*y3*y4 + (1)*y2*y4 + (-1)*y2*y3 + (-3)*y3^2 + (1)*y4^2)*h2 + ((1)*y1*y4 + (5)*y1*y2 + (11)*y2*y4 + (3)*y3*y4 + (1)*y1*y3 + (-1)*y2*y3 + (-3)*y4^2)*h3 + ((11)*y1*y3 + (5)*y1*y2 + (1)*y2*y3 + (3)*y3*y4 + (1)*y2*y4 + (-1)*y1*y4)*h4 + (-2*y1*y2*y3*y4)*h5
  · linear_combination ((1)*y1^2 + (4)*y1*y2 + (4)*y1*y3 + (4)*y1*y4 + (6)*y2^2 + (12)*y2*y3 + (12)*y2*y4 + (6)*y3^2 + (12)*y3*y4 + (6)*y4^2)*h1 + ((4)*y1*y2 + (12)*y1*y3 + (12)*y1*y4 + (1)*y2^2 + (4)*y2*y3 + (4)*y2*y4 + (6)*y3^2 + (12)*y3*y4 + (6)*y4^2)*h2 + ((12)*y1*y2 + (4)*y1*y3 + (12)*y1*y4 + (4)*y2*y3 + (12)*y2*y4 + (1)*y3^2 + (4)*y3*y4 + (6)*y4^2)*h3 + ((12)*y1*y2 + (12)*y1*y3 + (4)*y1*y4 + (12)*y2*y3 + (4)*y2*y4 + (4)*y3*y4 + (1)*y4^2)*h4

abbrev R1 := DualNumber (ZMod 5)
abbrev R2 := DualNumber R1
abbrev R3 := DualNumber R2
abbrev R4 := DualNumber R3

example : CommRing R1 := inferInstance
example : CommRing R2 := inferInstance
instance instCS2 : IsCentralScalar R2 R2 := ⟨fun m a => mul_comm a m⟩
example : CommRing R3 := inferInstance
instance instCS3 : IsCentralScalar R3 R3 := ⟨fun m a => mul_comm a m⟩
example : CommRing R4 := inferInstance

noncomputable def z4 : R4 := DualNumber.eps
noncomputable def z3 : R4 := TrivSqZeroExt.inl DualNumber.eps
noncomputable def z2 : R4 := TrivSqZeroExt.inl (TrivSqZeroExt.inl DualNumber.eps)
noncomputable def z1 : R4 := TrivSqZeroExt.inl (TrivSqZeroExt.inl (TrivSqZeroExt.inl DualNumber.eps))

theorem z_sq : z1 ^ 2 = 0 ∧ z2 ^ 2 = 0 ∧ z3 ^ 2 = 0 ∧ z4 ^ 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [z1, z2, z3, z4, sq, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps]

theorem five_eq : (5 : R4) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 5) R4) 5, show (OfNat.ofNat 5 : ZMod 5) = 0 from rfl, map_zero]

theorem top_ne : (24 : R4) * (z1 * z2 * z3 * z4) ≠ 0 := by
  intro h
  have := congrArg (fun t : R4 => t.snd.snd.snd.snd) h
  simp [z1, z2, z3, z4] at this
  revert this
  decide

end OMA.S_mo_119273.Aux

open OMA.S_mo_119273 OMA.S_mo_119273.Aux in
/-- Reindex the doubled Giambelli matrix by parity into a block-diagonal matrix with two copies of
the original one; char 2 uses the squaring ring hom; the Gr(2,4) identities are polynomial
consequences of the Whitney relations; witnesses live in ZMod 2 and in (ZMod 5)[y1..y4]/(yᵢ²). -/
theorem OMA.solution : type_of% @OMA.S_mo_119273.main := by
  have p4 : ∀ (R : Type) [CommRing R] (w : Int → R) (i : Int),
      schurDet w (doubleEvenPartition (fun _ : Fin 1 => i)) =
        w (2 * i) ^ 2 - w (2 * i - 1) * w (2 * i + 1) := by
    intro R _ w i
    unfold schurDet
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, giambelliMatrix, doubleEvenPartition, Matrix.submatrix]
    ring_nf
  refine ⟨fun R _ k a w hw => part1 k a w hw, ?_, ?_, p4, ?_, ?_, ?_⟩
  · intro R _ k a w h2 hw
    rw [part1 k a w hw]
    unfold schurDet
    have : giambelliMatrix (fun m => w (2 * m) ^ 2) a =
        (sqHom R h2).mapMatrix (giambelliMatrix (fun m => w (2 * m)) a) := by
      ext i j; rfl
    rw [this, ← RingHom.map_det]
    rfl
  · intro R _ k m W h2 hodd
    obtain ⟨h0, h0', hneg, hk, hm, hconv⟩ := W.valid
    refine ⟨by simp [h0], by simp [h0'], fun j hj => ⟨?_, ?_⟩, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · simp [(hneg (2 * j) (by omega)).1]
    · simp [(hneg (2 * j) (by omega)).2]
    · simp [hk (2 * j) (by push_cast; omega)]
    · simp [hm (2 * j) (by push_cast; omega)]
    · intro d hd
      have H := hconv (2 * d) (by omega)
      rw [sum_even_odd] at H
      have hodd0 : ∑ r ∈ Finset.range d,
          W.c ((2 * r + 1 : ℕ) : ℤ) * W.cPerp ((2 * d - (2 * r + 1) : ℕ) : ℤ) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        rw [show ((2 * r + 1 : ℕ) : ℤ) = 2 * (r : ℤ) + 1 by push_cast; ring, (hodd r).1, zero_mul]
      rw [hodd0, add_zero] at H
      have H' : ∑ r ∈ Finset.range (d + 1), W.c (2 * (r : ℤ)) * W.cPerp (2 * ((d - r : ℕ) : ℤ)) = 0 := by
        rw [← H]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        rw [show 2 * d - 2 * r = 2 * (d - r) by omega]
        simp only [Nat.cast_mul, Nat.cast_ofNat]
      have := congrArg (sqHom R h2) H'
      rw [map_sum, map_zero] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro r _
      simp [sqHom, mul_pow]
  · refine ⟨ZMod 2, inferInstance, fun _ => 1, by decide, ?_⟩
    rw [p4]
    unfold schurDet
    rw [Matrix.det_unique]
    simp [giambelliMatrix]
  · intro R _ W
    obtain ⟨h0, h0', hneg, hk, hm, hconv⟩ := W.valid
    have e1 := hconv 1 (by norm_num)
    have e2 := hconv 2 (by norm_num)
    have e3 := hconv 3 (by norm_num)
    have e4 := hconv 4 (by norm_num)
    simp [Finset.sum_range_succ, h0, h0'] at e1 e2 e3 e4
    have c3 := hk 3 (by norm_num)
    have c4 := hk 4 (by norm_num)
    have p3 := hm 3 (by norm_num)
    have p4' := hm 4 (by norm_num)
    simp only [c3, c4, p3, p4', mul_zero, zero_mul, add_zero, zero_add] at e3 e4
    unfold schurDet
    rw [Matrix.det_unique, Matrix.det_fin_two]
    simp [giambelliMatrix, p3]
    have hc1 : W.c 1 = -W.cPerp 1 := by linear_combination e1
    have hc2 : W.c 2 = W.cPerp 1 ^ 2 - W.cPerp 2 := by linear_combination e2 - W.cPerp 1 * e1
    simp only [hc1, hc2] at e3 e4
    linear_combination (W.cPerp 1) * e3 + 2 * e4
  · obtain ⟨h1, h2, h3, h4⟩ := z_sq
    obtain ⟨hA, hB, hC⟩ := ring_ids z1 z2 z3 z4 h1 h2 h3 h4 five_eq
    have hx : ∀ u : ℤ → R4, schurDet u (fun _ : Fin 1 => (1 : ℤ)) = u 1 := by
      intro u; unfold schurDet; rw [Matrix.det_unique]; simp [giambelliMatrix]
    have hp1 : ∀ a b : R4, pS a b 1 = a := by intro a b; simp [pS]
    refine ⟨R4, inferInstance, ⟨cS _ _, pS _ _, whitney_of _ _ hA hB⟩, ?_⟩
    simp only
    rw [hx, hp1, hC]
    intro h
    apply top_ne
    convert h using 0
