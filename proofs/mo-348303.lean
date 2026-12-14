import OMAStatements.S_mo_348303
import Mathlib

namespace OMA.H348303
open OMA.S_mo_348303

theorem fsum : ∀ {n : Nat} (f : Fin n → Int), finSumInt f = ∑ i, f i
  | 0, f => by simp [finSumInt]
  | n+1, f => by rw [finSumInt, fsum, Fin.sum_univ_castSucc]

theorem fdot : ∀ {n : Nat} (u v : Fin n → Int), finDotInt u v = ∑ i, u i * v i
  | 0, _, _ => by simp [finDotInt]
  | n+1, u, v => by rw [finDotInt, fdot, Fin.sum_univ_castSucc]

theorem coeff_nonneg (k : Nat) (t : Int) : 0 ≤ sl2ResCoeff k t := by
  unfold sl2ResCoeff; split_ifs <;> omega

end OMA.H348303

open OMA.S_mo_348303 OMA.H348303 in
theorem OMA.solution : type_of% @OMA.S_mo_348303.main := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ h hs
    have hinj : Function.Injective φ := Finite.injective_iff_surjective.mpr hs
    have h0 : φ 0 = 0 := by
      have e := h 0 0
      have key : ∀ y : Fin 8, y = q8Mul y y → y = 0 := by decide
      rw [show d4Mul 0 0 = 0 from by decide] at e
      exact key _ e
    have key2 : ∀ y : Fin 8, q8Mul y y = 0 → y = 0 ∨ y = 2 := by decide
    have h4 := key2 (φ 4) (by rw [← h 4 4, ← h0]; rfl)
    have h5 := key2 (φ 5) (by rw [← h 5 5, ← h0]; rfl)
    have h6 := key2 (φ 6) (by rw [← h 6 6, ← h0]; rfl)
    have : φ 4 = φ 5 ∨ φ 4 = φ 6 ∨ φ 5 = φ 6 := by
      rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> simp_all
    rcases this with e | e | e
    · exact absurd (hinj e) (by decide)
    · exact absurd (hinj e) (by decide)
    · exact absurd (hinj e) (by decide)
  · intro r m A v w
    simp only [fdot, matInd, matRes, fsum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro r m A
    constructor
    · intro h j
      by_contra hne
      push_neg at hne
      apply h (fun j' => if j' = j then 1 else 0) ⟨j, by simp⟩
      funext i
      rw [matInd, fsum]
      apply Finset.sum_eq_zero
      intro j' _
      by_cases hj : j' = j
      · subst hj; simp [Nat.le_zero.mp (hne i)]
      · simp [hj]
    · rintro h w ⟨j, hj⟩ heq
      obtain ⟨i, hi⟩ := h j
      have e := congrFun heq i
      rw [matInd, fsum] at e
      have : 0 < ∑ x : Fin m, (A x i : Int) * (w x : Int) :=
        Finset.sum_pos' (fun _ _ => by positivity)
          ⟨j, Finset.mem_univ _, mul_pos (by exact_mod_cast hi) (by exact_mod_cast hj)⟩
      linarith
  · intro N M f g _ _
    simp only [sl2Dot, torusDot, sl2Ind, sl2Res, fsum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rintro M g ⟨t, ht, hg⟩ heq
    have e := congrFun heq t.natAbs
    rw [sl2Ind, fsum] at e
    have hidx : (((⟨(t + M).toNat, by omega⟩ : Fin (2 * M + 1)).val : Int) - M) = t := by
      simp; omega
    have : 0 < ∑ x : Fin (2 * M + 1), ((g ((x.val : Int) - M) : Int)) *
        sl2ResCoeff t.natAbs ((x.val : Int) - M) :=
      Finset.sum_pos' (fun _ _ => mul_nonneg (by positivity) (coeff_nonneg _ _))
        ⟨⟨(t + M).toNat, by omega⟩, Finset.mem_univ _, by
          rw [hidx]; simp [sl2ResCoeff]; exact_mod_cast hg⟩
    linarith
  · intro M m hm _
    funext k
    rw [sl2Ind, fsum]
    have hg : ∀ y : Int, (if -y = m then (1:Int) else if -y = -m then -1 else 0)
        = -(if y = m then 1 else if y = -m then -1 else 0) := by
      intro y; split_ifs <;> omega
    set S := ∑ x : Fin (2 * M + 1), (fun t : Int => if t = m then (1:Int) else if t = -m then -1 else 0)
      ((x.val : Int) - M) * sl2ResCoeff k ((x.val : Int) - M) with hSdef
    have hS : S = -S := by
      conv_lhs => rw [hSdef, ← Equiv.sum_comp Fin.revPerm]
      rw [hSdef, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.revPerm_apply, Fin.val_rev]
      have hx := x.isLt
      have : (((2 * M + 1 - (x.val + 1) : Nat) : Int) - M) = -((x.val : Int) - M) := by omega
      rw [this]
      have hc : sl2ResCoeff k (-((x.val : Int) - M)) = sl2ResCoeff k ((x.val : Int) - M) := by
        simp only [sl2ResCoeff, Int.natAbs_neg]
      rw [hc]
      simp only
      rw [hg]
      ring
    linarith
  · intro φ h
    have := h 1
    simp [pgl2Dim, sl2Dim] at this
    omega
  · intro M
    funext k
    rw [pgl2IndViaSL2Torus, fsum]
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with h1
    · rw [h1]; simp [sl2ResCoeff]; omega
    · simp
  · rintro M g ⟨t, ht, hg⟩ heq
    have e := congrFun heq t.natAbs
    rw [pgl2IndViaPGL2Torus, fsum] at e
    have hidx : (((⟨(t + M).toNat, by omega⟩ : Fin (2 * M + 1)).val : Int) - M) = t := by
      simp; omega
    have : 0 < ∑ x : Fin (2 * M + 1), ((g ((x.val : Int) - M) : Int)) *
        sl2ResCoeff (2 * t.natAbs) (2 * ((x.val : Int) - M)) :=
      Finset.sum_pos' (fun _ _ => mul_nonneg (by positivity) (coeff_nonneg _ _))
        ⟨⟨(t + M).toNat, by omega⟩, Finset.mem_univ _, by
          rw [hidx]; simp [sl2ResCoeff, Int.natAbs_mul]; exact_mod_cast hg⟩
    linarith
