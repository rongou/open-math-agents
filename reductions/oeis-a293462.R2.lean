import OMAStatements.S_oeis_a293462
import Mathlib

namespace OMA.R_oeis_a293462_R2

open OMA.S_oeis_a293462 Polynomial Matrix

open Classical in
private noncomputable def integerMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if IsPerfectPower (i.val+j.val+2) then 1 else 0

private theorem cast_matrix (n : ℕ) :
    (integerMatrix n).map (Int.castRingHom ℝ) = A n := by
  classical
  ext i j
  simp only [integerMatrix,A,Matrix.map_apply,Matrix.of_apply]
  split <;> simp

private noncomputable def goldenPol : ℤ[X] := X^2 - (X+1)

private theorem divisor {n : ℕ} (h : (A n).charpoly.eval Real.goldenRatio = 0 ∧
    (A n).charpoly.eval Real.goldenConj = 0) : goldenPol ∣ (integerMatrix n).charpoly := by
  let f := Int.castRingHom ℝ
  have hm : goldenPol.Monic := monic_X_pow_sub (by compute_degree!)
  apply (map_dvd_map f (by exact_mod_cast Int.cast_injective) hm).mp
  rw [← Matrix.charpoly_map, cast_matrix]
  have hf : goldenPol.map f = (X-C Real.goldenRatio)*(X-C Real.goldenConj) := by
    simp only [goldenPol,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_add,Polynomial.map_one]
    calc
      (X : ℝ[X])^2 - (X+1) = X^2 - C (Real.goldenRatio+Real.goldenConj)*X + C (Real.goldenRatio*Real.goldenConj) := by simp; ring
      _ = _ := by simp only [map_add,map_mul]; ring
  rw [hf]
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr h.1
  have hzero := h.2
  rw [hq,Polynomial.eval_mul,Polynomial.eval_sub,eval_X,eval_C] at hzero
  have hc : Real.goldenConj - Real.goldenRatio ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (lt_trans Real.goldenConj_neg Real.goldenRatio_pos))
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (Or.resolve_left (mul_eq_zero.mp hzero) hc)
  exact ⟨r,by rw [hq,hr,mul_assoc]⟩

private theorem modular_zero {n : ℕ} (hd : goldenPol ∣ (integerMatrix n).charpoly) :
    ((integerMatrix n).charpoly.map (Int.castRingHom (ZMod 65521))).eval 6009 = 0 := by
  obtain ⟨q,hq⟩ := hd
  rw [hq,Polynomial.map_mul,Polynomial.eval_mul]
  have hg : (goldenPol.map (Int.castRingHom (ZMod 65521))).eval 6009 = 0 := by
    simp only [goldenPol,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_add,Polynomial.map_one,
      Polynomial.eval_sub,Polynomial.eval_pow,eval_X,Polynomial.eval_add,Polynomial.eval_one]
    decide
  rw [hg,zero_mul]

private theorem small_power {s : ℕ} (hs : 2 ≤ s) (ht : s ≤ 18) :
    IsPerfectPower s ↔ s = 4 ∨ s = 8 ∨ s = 9 ∨ s = 16 := by
  constructor
  · rintro ⟨m,k,hk,rfl⟩
    have hm : 2 ≤ m := by
      by_contra! hl
      interval_cases m <;> simp [zero_pow (by omega : k ≠ 0)] at hs
    have hm' : m ≤ 4 := by
      have hl := Nat.pow_le_pow_right (by omega : 0 < m) hk
      nlinarith [show m^2 ≤ 18 from le_trans hl ht]
    have hk' : k ≤ 4 := by
      by_contra! hl
      have hp := Nat.pow_le_pow_right (by omega : 0 < m) (show 5 ≤ k by omega)
      have hp' := Nat.pow_le_pow_left hm 5
      omega
    interval_cases m <;> interval_cases k <;> norm_num at *
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨2,2,by decide,rfl⟩
    · exact ⟨2,3,by decide,rfl⟩
    · exact ⟨3,2,by decide,rfl⟩
    · exact ⟨2,4,by decide,rfl⟩

private theorem eigen_pair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ)
    (i : Fin n) (hi : x i = 1) (hj : y i = 0) (hx : M *ᵥ x = y) (hy : M *ᵥ y = x+y)
    (t : ℝ) (ht : t^2=t+1) : M.charpoly.eval t = 0 := by
  rw [Matrix.eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨x+t • y, ?_, ?_⟩
  · intro h
    have := congrFun h i
    simpa [hi,hj] using this
  · rw [Matrix.sub_mulVec,Matrix.mulVec_add M,Matrix.mulVec_smul M,hx,hy]
    ext j
    simp [Matrix.scalar,Matrix.mulVec_diagonal]
    linear_combination (y j)*ht

private def shortMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let s := i.val+j.val+2
    if s=4 ∨ s=8 ∨ s=9 ∨ s=16 then 1 else 0

private theorem short_eq {n : ℕ} (hn : n ≤ 9) : A n = shortMatrix n := by
  classical
  ext i j
  simp only [A,shortMatrix,Matrix.of_apply]
  rw [small_power (by omega) (by have := i.isLt; have := j.isLt; omega)]
  split <;> simp_all

private theorem roots_6 (t : ℝ) (ht : t^2 = t+1) : (A 6).charpoly.eval t = 0 := by
  rw [short_eq (by decide)]
  let x : Fin 6 → ℝ := ![0, 0, 0, 0, 1, -1]
  let y : Fin 6 → ℝ := ![0, -1, 0, 1, 0, 0]
  apply eigen_pair (shortMatrix 6) x y 4 (by rfl) (by rfl) _ _ t ht
  all_goals ext i; fin_cases i <;> norm_num [shortMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, y, Fin.val_succ]

private theorem roots_8 (t : ℝ) (ht : t^2 = t+1) : (A 8).charpoly.eval t = 0 := by
  rw [short_eq (by decide)]
  let x : Fin 8 → ℝ := ![0, 0, 0, 1, -1, 1, 0, -1]
  let y : Fin 8 → ℝ := ![-1, 1, 0, 0, 1, 0, 0, -1]
  apply eigen_pair (shortMatrix 8) x y 3 (by rfl) (by rfl) _ _ t ht
  all_goals ext i; fin_cases i <;> norm_num [shortMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, y, Fin.val_succ]

private theorem roots_9 (t : ℝ) (ht : t^2 = t+1) : (A 9).charpoly.eval t = 0 := by
  rw [short_eq (by decide)]
  let x : Fin 9 → ℝ := ![0, 0, 0, 1, -1, 1, 0, -1, 0]
  let y : Fin 9 → ℝ := ![-1, 1, 0, 0, 1, 0, 0, -1, 0]
  apply eigen_pair (shortMatrix 9) x y 3 (by rfl) (by rfl) _ _ t ht
  all_goals ext i; fin_cases i <;> norm_num [shortMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, y, Fin.val_succ]

private theorem strict_count {n : ℕ} (hn : 1 ≤ n) : a n < a (n+1) := by
  classical
  let k := Nat.log 2 (n+1)
  have hlow : n+1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hup : 2^(k+1) ≤ 2*(n+1) := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
  have hk : 1 ≤ k := by
    by_contra! hc
    have hz : k=0 := by omega
    rw [hz] at hlow
    omega
  let j : Fin (n+1) := ⟨2^(k+1)-(n+2), by omega⟩
  let last : Fin (n+1) := Fin.last n
  have hnew : IsPerfectPower (last.val+j.val+2) := by
    refine ⟨2,k+1,by omega,?_⟩
    change 2^(k+1) = n+(2^(k+1)-(n+2))+2
    omega
  let emb : (Fin n × Fin n) ↪ (Fin (n+1) × Fin (n+1)) :=
    (Fin.castSuccEmb).prodMap (Fin.castSuccEmb)
  let good (m : ℕ) := ((Finset.univ : Finset (Fin m × Fin m)).filter
    fun p => IsPerfectPower (p.1.val+p.2.val+2))
  have hi : (good n).map emb ⊆ good (n+1) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    simpa [good,emb] using hq
  have hproper : (good n).map emb ⊂ good (n+1) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hi,?_⟩
    intro he
    have hmem : (last,j) ∈ good (n+1) := by simpa [good] using hnew
    rw [←he] at hmem
    obtain ⟨q,_,hq⟩ := Finset.mem_map.mp hmem
    have bad := congrArg (fun p : Fin (n+1) × Fin (n+1) => p.1.val) hq
    change q.1.val = n at bad
    exact q.1.isLt.ne bad
  simpa [a,good] using Finset.card_lt_card hproper

/-- Finite determinant certificate over the prime field at the root 6009. -/
def H1 : Prop := ∀ n ≤ 10000, n ∉ ({6,8,9} : Finset ℕ) →
    ((integerMatrix n).charpoly.map (Int.castRingHom (ZMod 65521))).eval 6009 ≠ 0

/-- Beyond the finite search, only orders singular modulo 65521 require an integral test. -/
def H2 : Prop := ∀ n > 10000,
    ((integerMatrix n).charpoly.map (Int.castRingHom (ZMod 65521))).eval 6009 = 0 →
    ¬ (X^2-(X+1) : ℤ[X]) ∣ (integerMatrix n).charpoly

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293462.main := by
  intro h₁ h₂
  refine ⟨fun n => ⟨?_,?_⟩,fun _ => strict_count⟩
  · intro h
    by_contra hn
    have hd := divisor h
    have hz := modular_zero hd
    by_cases hs : n ≤ 10000
    · exact h₁ n hs hn hz
    · exact h₂ n (by omega) hz hd
  · intro hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl
    · exact ⟨roots_6 _ Real.goldenRatio_sq,roots_6 _ Real.goldenConj_sq⟩
    · exact ⟨roots_8 _ Real.goldenRatio_sq,roots_8 _ Real.goldenConj_sq⟩
    · exact ⟨roots_9 _ Real.goldenRatio_sq,roots_9 _ Real.goldenConj_sq⟩

end OMA.R_oeis_a293462_R2
