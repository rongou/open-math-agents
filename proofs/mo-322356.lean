import OMAStatements.S_mo_322356
import Mathlib

open OMA.S_mo_322356

theorem OMA.solution : type_of% @OMA.S_mo_322356.main := by
  intro d hd hd1 ξ hξ a q hq M
  let T := P d ξ
  let S : Matrix (Fin d) (Fin d) ℝ := fun k l => if l = q then -T k l else T k l
  have he (l : Fin d) : l.val = (d-1)/2 ↔ l = q := by rw [← hq, Fin.ext_iff]
  have hp (m : ℕ) (l : Fin d) : law ξ a m l false - law ξ a m l true = (S ^ m) a l := by
    induction m generalizing l with
    | zero =>
      by_cases e : l = a
      · subst l; simp [law, Matrix.one_apply]
      · simp [law, Matrix.one_apply, e, Ne.symm e]
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      simp only [law, ← Finset.sum_sub_distrib, he]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← ih k]
      by_cases e : l = q <;> simp [S, T, e] <;> ring
  let F (m : ℕ) (k : Fin d) := ∑ l, (S ^ m) k l
  have hf (m : ℕ) (k : Fin d) : F (m+1) k = ∑ l, S k l * F m l := by
    simp only [F, pow_succ' S, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hs (m : ℕ) (k : Fin d) : F (m+1) k = (∑ l, T k l * F m l) - 2 * T k q * F m q := by
    rw [hf]
    calc
      _ = ∑ l, (T k l * F m l - (if l = q then 2 * T k l * F m l else 0)) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases e : l = q <;> simp [S,e] <;> ring
      _ = _ := by simp [Finset.sum_sub_distrib]
  have telesc (m i : ℕ) (k : Fin d) :
      (∑ l, (T^i) k l * F m l) = (∑ l, (T^(i+m)) k l) - 2 * ∑ j : Fin m, (T^(i+m-j.val)) k q * F j.val q := by
    induction m generalizing i with
    | zero => simp [F, Matrix.one_apply]
    | succ m ih =>
      simp_rw [hs, mul_sub]
      rw [Finset.sum_sub_distrib]
      have hx : (∑ l, (T^i) k l * ∑ x, T l x * F m x) = ∑ x, (T^(i+1)) k x * F m x := by
        simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [hx, ih, Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      have hy : (∑ l, (T^i) k l * (2 * T l q * F m q)) = 2 * (T^(i+1)) k q * F m q := by
        simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [hy]
      rw [show i + (m+1) - m = i+1 by omega, show i+1+m = i+(m+1) by omega]
      ring
  have ans (m : ℕ) (k : Fin d) : F m k = renewal ξ q m k := by
    induction m using Nat.strong_induction_on generalizing k with
    | h m ih =>
      have hh := telesc m 0 k
      simp [Matrix.one_apply] at hh
      rw [hh, renewal]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      rw [ih j.val j.isLt]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hp]
  exact ans M a
