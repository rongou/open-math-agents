import OMAStatements.S_mo_133842
import Mathlib
open OMA.S_mo_133842 Finset
lemma posCoord {I : Type*} [Fintype I] (p y : I → ℝ) (hp : ∀ i, 0 < p i) (hy : y ≠ 0) (ho : ∑ i, p i * y i = 0) : ∃ i, 0 < y i := by
  by_contra! hn
  have hz := (sum_eq_zero_iff_of_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i).le (hn i))).mp ho
  apply hy
  funext i
  exact (mul_eq_zero.mp (hz i (mem_univ i))).resolve_left (hp i).ne'
theorem OMA.solution : type_of% @OMA.S_mo_133842.main := by
  intro h hh A sym nn supp p x ρ t B hp perron eig hx orth bound
  classical
  have hn : 0 < 2^(h+1)-1 := by have ht := Nat.one_lt_two_pow (n := h+1) (by omega); omega
  let r : V h := ⟨0,hn⟩
  suffices aux : ∀ y : V h → ℝ, y r ≤ 0 → (∃ i, 0 < y i) → A.mulVec y = t • y → t ≤ B by
    by_cases hr : x r ≤ 0
    · exact aux x hr (posCoord p x hp hx orth) eig
    · apply aux (-x)
      · simp; linarith
      · apply posCoord p (-x) hp (neg_ne_zero.mpr hx)
        simp [mul_neg, orth]
      · simp [Matrix.mulVec_neg, eig]
  intro y hr hpos he
  obtain ⟨j,hj⟩ := hpos
  obtain ⟨m,hm,hmax⟩ := exists_max_image univ y ⟨j, mem_univ j⟩
  have hM := hj.trans_le (hmax j (mem_univ j))
  have hm0 : m.val ≠ 0 := by
    intro H
    have : m = r := Fin.ext H
    subst m
    linarith
  apply le_of_mul_le_mul_right _ hM
  calc
    t * y m = ∑ k, A m k * y k := (congrFun he m).symm
    _ ≤ ∑ k : V h, (if k.val = 0 then 0 else A m k) * y m := by
      apply sum_le_sum
      intro k hk
      split_ifs with H
      · have : k = r := Fin.ext H
        subst k
        simpa using mul_nonpos_of_nonneg_of_nonpos (nn m r) hr
      · exact mul_le_mul_of_nonneg_left (hmax k hk) (nn m k)
    _ ≤ B * y m := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (bound m hm0) hM.le
