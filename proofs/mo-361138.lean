import OMAStatements.S_mo_361138
import Mathlib

-- Problem: mo-361138
-- Upstream: https://mathoverflow.net/questions/361138
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_361138

open OMA.S_mo_361138

theorem sum_lower (n : Nat) (k : Fin (n + 1) → Nat) (hk : ∀ i, 1 ≤ k i) :
    n + 1 ≤ ∑ i, k i := by
  calc
    n + 1 = ∑ _i : Fin (n + 1), (1 : Nat) := by simp
    _ ≤ ∑ i, k i := Finset.sum_le_sum fun i _ => hk i

theorem sum_strict (n : Nat) (k : Fin (n + 1) → Nat) (hk : ∀ i, 1 ≤ k i)
    (hi : ∃ i, 2 ≤ k i) : n + 1 < ∑ i, k i := by
  obtain ⟨i, hi⟩ := hi
  calc
    n + 1 = ∑ _i : Fin (n + 1), (1 : Nat) := by simp
    _ < ∑ j, k j := Finset.sum_lt_sum (fun j _ => hk j)
      ⟨i, Finset.mem_univ _, by omega⟩

theorem weighted_identity {R : Type} [CommRing R] (n : Nat) (t : R)
    (k : Fin (n + 1) → Nat) (h dh_t : Fin (n + 1) → R)
    (dh_u : Fin (n + 1) → Fin n → R) (hk : ∀ i, 1 ≤ k i) :
    (weightedPullbackJac t k h dh_t dh_u).det =
      t ^ ((∑ i, k i) - 1) * (weightedReducedJac t k h dh_t dh_u).det := by
  let v : Fin (n + 1) → R := Fin.cases 1 (fun _ => t)
  let A := weightedReducedJac t k h dh_t dh_u
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => v j * A i j
  have heq : weightedPullbackJac t k h dh_t dh_u =
      Matrix.of (fun i j => t ^ (k i - 1) * B i j) := by
    ext i j
    have hh : k i - 1 + 1 = k i := by have := hk i; omega
    have hp : t ^ (k i) = t ^ (k i - 1) * t := by
      nth_rw 1 [← hh]
      rw [pow_succ]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [weightedPullbackJac, weightedReducedJac, B, A, v]
      rw [hp]
      ring
    · simp [weightedPullbackJac, weightedReducedJac, B, A, v]
      rw [hp]
      ring
  have hsum : (∑ i, (k i - 1)) + (n + 1) = ∑ i, k i := by
    calc
      _ = (∑ i, (k i - 1)) + ∑ _i : Fin (n + 1), (1 : Nat) := by simp
      _ = ∑ i, (k i - 1 + 1) := by rw [Finset.sum_add_distrib]
      _ = ∑ i, k i := Finset.sum_congr rfl fun i _ => by have := hk i; omega
  have hv : ∏ i, v i = t ^ n := by
    rw [Fin.prod_univ_succ]
    simp [v]
  rw [heq, Matrix.det_mul_column, show B.det = (∏ i, v i) * A.det from
    Matrix.det_mul_row v A, hv, ← mul_assoc, Finset.prod_pow_eq_pow_sum, ← pow_add]
  congr 2
  omega

theorem blowup_identity {R : Type} [CommRing R] (n : Nat)
    (h : Fin (n + 1) → R) (q : R) (dw : Fin n → R)
    (du : Fin (n + 1) → Fin n → R) (hq : h 0 * q = 1) :
    h 0 ^ n * (blowupFactorJac h q dw du).det = (leadingJac h du).det := by
  let A := leadingJac h du
  let c : Fin (n + 1) → R := Fin.cases 0 (fun i => -(h i.succ * q))
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => A i j + c i * A 0 j
  have hBA : B.det = A.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl (fun _ _ => rfl)
  let v : Fin (n + 1) → R := Fin.cases 1 (fun _ => h 0)
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => v j * blowupFactorJac h q dw du i j
  have hC : C.det = h 0 ^ n * (blowupFactorJac h q dw du).det := by
    rw [show C.det = (∏ i, v i) * (blowupFactorJac h q dw du).det from
      Matrix.det_mul_row v _]
    rw [Fin.prod_univ_succ]
    simp [v]
  have hB0 : B 0 0 = h 0 := by simp [B, A, c, leadingJac]
  have hBs : ∀ i : Fin n, B i.succ 0 = 0 := by
    intro i
    simp [B, A, c, leadingJac]
    rw [mul_assoc, mul_comm q (h 0), hq, mul_one, add_neg_cancel]
  have hC0 : C 0 0 = h 0 := by simp [C, v, blowupFactorJac]
  have hCs : ∀ j : Fin n, C 0 j.succ = 0 := by
    intro j
    simp [C, v, blowupFactorJac]
  have hsub : C.submatrix Fin.succ Fin.succ = B.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [C, B, v, A, c, blowupFactorJac, leadingJac]
    calc
      _ = (h 0 * q) ^ 2 * du i.succ j - (h 0 * q) * (h i.succ * q * du 0 j) := by ring
      _ = _ := by simp [hq, sub_eq_add_neg]
  rw [← hC, ← hBA]
  rw [Matrix.det_succ_row_zero C, Matrix.det_succ_column_zero B]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hC0, hCs, hB0, hBs, hsub]

end OMA.Aux_mo_361138

open OMA.S_mo_361138 OMA.Aux_mo_361138 in
theorem OMA.solution : type_of% @OMA.S_mo_361138.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n a m k hm hk ha he
    have hl := sum_lower n k hk
    have han : n ≤ a := by omega
    have ham : a + 1 ≤ (a + 1) * m := by
      simpa using Nat.mul_le_mul_left (a + 1) hm
    have hae : a = n := by omega
    have hme : m = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
      calc
        a.succ * m = n + 1 := he
        _ = a.succ * 1 := by simp [hae]
    refine ⟨hae, hme, fun i => ?_⟩
    by_contra hi
    have hh := sum_strict n k hk ⟨i, by have := hk i; omega⟩
    omega
  · intro R _ n t k h dh_t dh_u hk
    have he := weighted_identity n t k h dh_t dh_u hk
    refine ⟨he, fun hi => ?_⟩
    have hh := sum_strict n k hk hi
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow t (by omega)) _
  · intro R _ n h du hu
    let A := leadingJac h du
    obtain ⟨u, hu⟩ := hu
    refine ⟨fun i => (↑u⁻¹ : R) * ((-1) ^ (i : Nat) *
      (A.submatrix i.succAbove Fin.succ).det), ?_⟩
    have he : ∑ i : Fin (n + 1), (-1 : R) ^ (i : Nat) * (A.submatrix i.succAbove Fin.succ).det * h i =
        A.det := by
      rw [Matrix.det_succ_column_zero A]
      apply Finset.sum_congr rfl
      intro i _
      change _ = (-1) ^ (i : Nat) * h i * _
      ring
    simp_rw [mul_assoc]
    simp only [mul_assoc] at he
    rw [← Finset.mul_sum, he, show A.det = (u : R) from hu.symm]
    exact Units.inv_mul u
  · intro R _ n h q dw du hq
    have he := blowup_identity n h q dw du hq
    refine ⟨he, ?_⟩
    have hu : IsUnit (h 0) := IsUnit.of_mul_eq_one q hq
    rw [← he, (Commute.all _ _).isUnit_mul_iff]
    simp [hu.pow n]
  · intro R _ n t h q hq ht
    refine ⟨(t * h 0, fun i => q * h i.succ), ⟨rfl, fun i => ?_⟩, ?_⟩
    · change t * h 0 * (q * h i.succ) = t * h i.succ
      rw [mul_assoc, ← mul_assoc (h 0), hq, one_mul]
    · intro y hy
      apply Prod.ext hy.1
      funext i
      have hi := hy.2 i
      rw [hy.1, mul_assoc] at hi
      have hh := ht _ _ hi
      calc
        y.2 i = (q * h 0) * y.2 i := by rw [mul_comm q, hq, one_mul]
        _ = q * h i.succ := by rw [mul_assoc, hh]
