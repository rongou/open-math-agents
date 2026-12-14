import OMAStatements.S_mo_422909

open OMA.S_mo_422909

namespace OMA.P_mo_422909

open Matrix

theorem det_mul_eq_zero_of_minors {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (N : Matrix (Fin n) m ℂ) (M : Matrix m (Fin n) ℂ)
    (h : ∀ r : Fin n → m, (Matrix.of fun (i j : Fin n) => M (r i) j).det = 0) :
    (N * M).det = 0 := by
  have hNM : (N * M) = Matrix.of fun i => ∑ a, N i a • M a := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hNM]
  change (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).toMultilinearMap
    (fun i => ∑ a, N i a • M a) = 0
  rw [MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  change (∏ i, N i (r i)) • (Matrix.of fun (i j : Fin n) => M (r i) j).det = 0
  rw [h r, smul_zero]

theorem part1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    (∃ i j, hA.eigenvalues i = hA.eigenvalues j ∧ i ≠ j) ↔ ∀ r, powerMinor A r = 0 := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  set d : Fin n → ℂ := RCLike.ofReal ∘ hA.eigenvalues with hd
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hA' : A = U * diagonal d * star U := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hpow : ∀ j : ℕ, A ^ j = U * diagonal (fun k => d k ^ j) * star U := by
    intro j
    induction j with
    | zero => simp [hUU']
    | succ j ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [hA']
      have : (fun k => d k ^ (j + 1)) = fun k => d k ^ j * d k := by
        funext k; ring
      rw [this, ← diagonal_mul_diagonal]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  have hent : ∀ (j : ℕ) (a b : Fin n),
      (A ^ j) a b = ∑ k, U a k * d k ^ j * star U k b := by
    intro j a b
    rw [hpow, mul_apply]
    simp [mul_diagonal]
  have hconj : ∀ j : ℕ, star U * A ^ j * U = diagonal (fun k => d k ^ j) := by
    intro j
    rw [hpow]
    simp only [Matrix.mul_assoc]
    rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hiff : (∃ i j, hA.eigenvalues i = hA.eigenvalues j ∧ i ≠ j) ↔
      (vandermonde d).det = 0 := by
    rw [det_vandermonde_eq_zero_iff]
    simp [hd, RCLike.ofReal_inj]
  rw [hiff]
  constructor
  · intro hV r
    obtain ⟨c, hc0, hc⟩ := (exists_mulVec_eq_zero_iff (M := vandermonde d)).2 hV
    unfold powerMinor
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨c, hc0, ?_⟩
    funext i
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    simp_rw [hent, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrFun hc k
    simp only [mulVec, dotProduct, vandermonde_apply, Pi.zero_apply] at hk
    calc ∑ j : Fin n, U (r i).1 k * d k ^ (j : ℕ) * star U k (r i).2 * c j
        = U (r i).1 k * star U k (r i).2 * ∑ j : Fin n, d k ^ (j : ℕ) * c j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [hk, mul_zero]
  · intro hr
    let M : Matrix (Fin n × Fin n) (Fin n) ℂ := Matrix.of fun p j => (A ^ (j : ℕ)) p.1 p.2
    let N : Matrix (Fin n) (Fin n × Fin n) ℂ := Matrix.of fun i p => star U i p.1 * U p.2 i
    have hNM : N * M = vandermonde d := by
      ext i j
      have h1 := congrFun (congrFun (hconj j) i) i
      simp only [diagonal_apply_eq] at h1
      rw [vandermonde_apply, ← h1, mul_apply, Fintype.sum_prod_type]
      simp only [mul_apply, N, M, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [← hNM]
    exact det_mul_eq_zero_of_minors N M fun r => hr r

end OMA.P_mo_422909

theorem OMA.solution : type_of% @OMA.S_mo_422909.main := by
  refine ⟨OMA.P_mo_422909.part1, fun n => ?_⟩
  congr 1
  ext p
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, (OMA.P_mo_422909.part1 n _ h).1 hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, (OMA.P_mo_422909.part1 n _ h).2 hh⟩
