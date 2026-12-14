-- Upstream: statements/mo-349009.lean (declaration OMA.S_mo_349009.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_349009
import Mathlib

namespace OMA.S_mo_349009

open Matrix

theorem sumFin_eq : ∀ {n : Nat} (f : Fin n → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq, Fin.sum_univ_succ]

def M {n : Nat} (A : Fin n → Vec n) : Matrix (Fin n) (Fin n) Int := Matrix.of fun i j => A i j

theorem dot_eq {n : Nat} (u v : Vec n) : dot u v = ∑ k, u k * v k := sumFin_eq _

theorem dot_comm' {n : Nat} (u v : Vec n) : dot u v = dot v u := by
  simp only [dot_eq, mul_comm]

theorem linComb_eq {n : Nat} (c : Fin n → Int) (B : Fin n → Vec n) :
    linComb c B = vecMul c (M B) := by
  funext j
  simp [linComb, sumFin_eq, vecMul, dotProduct, M]

theorem zb_inv {n : Nat} {B : Fin n → Vec n} (h : IsZBasis B) :
    ∃ C : Matrix (Fin n) (Fin n) Int, C * M B = 1 := by
  choose c hc _ using fun k : Fin n => h (Pi.single k 1)
  refine ⟨Matrix.of fun k i => c k i, ?_⟩
  ext k j
  have e : (Matrix.of (fun k i => c k i) * M B) k j = linComb (c k) B j := by
    simp [Matrix.mul_apply, linComb, sumFin_eq, M]
  rw [e, hc k]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, Ne.symm hkj]

theorem of_inv {n : Nat} {B : Fin n → Vec n} (C : Matrix (Fin n) (Fin n) Int)
    (hC : C * M B = 1) : IsZBasis B := by
  have hC' : M B * C = 1 := mul_eq_one_comm.mp hC
  intro x
  refine ⟨vecMul x C, ?_, ?_⟩
  · rw [linComb_eq, vecMul_vecMul, hC, vecMul_one]
  · intro c' h'
    rw [linComb_eq] at h'
    rw [← h', vecMul_vecMul, hC', vecMul_one]

theorem core {n : Nat} (A B : Fin n → Vec n) (hA : IsZBasis A)
    (hB : ∀ j, IsPrimitive (B j))
    (h0 : ∀ i j, i ≠ j → dot (A i) (B j) = 0) (hpos : ∀ i, 0 < dot (A i) (B i)) :
    (∀ i, dot (A i) (B i) = 1) ∧ IsZBasis B := by
  obtain ⟨C, hC⟩ := zb_inv hA
  have hrow : ∀ k i j, ∑ m, C k i * M A i m * B j m = C k i * dot (A i) (B j) := by
    intro k i j
    rw [dot_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [M, mul_assoc]
  have key : ∀ j k, B j k = C k j * dot (A j) (B j) := by
    intro j k
    have e1 : B j k = ∑ m, (C * M A) k m * B j m := by
      rw [hC]; simp [Matrix.one_apply]
    rw [e1]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · exact hrow k j j
    · intro i _ hij
      rw [hrow k i j, h0 i j hij, mul_zero]
    · simp
  have hone : ∀ j, dot (A j) (B j) = 1 := by
    intro j
    obtain ⟨w, hw⟩ := hB j
    rw [dot_eq] at hw
    have hd : dot (A j) (B j) ∣ 1 := by
      refine ⟨∑ k, C k j * w k, ?_⟩
      rw [← hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [key j k]
      ring
    exact Int.eq_one_of_dvd_one (hpos j).le hd
  refine ⟨hone, ?_⟩
  refine of_inv (M A)ᵀ ?_
  have hMB : M B = Cᵀ := by
    ext j k
    simp [M, key j k, hone j]
  rw [hMB, ← Matrix.transpose_mul, hC, Matrix.transpose_one]

theorem wU : IsZBasis witnessU := by
  refine of_inv (Matrix.of ![![1, -1], ![0, 1]]) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, M, witnessU]

theorem wV : IsZBasis witnessV := by
  refine of_inv (Matrix.of ![![1, 0], ![1, 1]]) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, M, witnessV]

end OMA.S_mo_349009

open OMA.S_mo_349009 in
theorem OMA.solution : type_of% @OMA.S_mo_349009.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n U V hU hV hP
    obtain ⟨h1, h2⟩ := core U V hU hV hP.1 hP.2
    exact ⟨h1, h2, fun f hf => ⟨f, V, hf, h2, fun _ => rfl⟩⟩
  · intro n U V hV hU hP
    obtain ⟨h1, h2⟩ := core V U hV hU
      (fun i j hij => by rw [dot_comm']; exact hP.1 j i (Ne.symm hij))
      (fun i => by rw [dot_comm']; exact hP.2 i)
    exact ⟨fun i => by rw [dot_comm']; exact h1 i, h2⟩
  · refine ⟨wU, wV, ⟨?_, ?_⟩, ?_, ?_⟩
    · decide
    · decide
    · intro i
      exact ⟨witnessV i, by fin_cases i <;> decide⟩
    · intro i
      exact ⟨witnessU i, by fin_cases i <;> decide⟩
