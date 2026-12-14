import OMAStatements.S_mo_452066
import Mathlib
namespace OMA.S_mo_452066

theorem foldl_sum (F : ℕ → ℚ) : ∀ n : ℕ,
    (List.range n).foldl (fun acc i => acc + F i) 0 = ∑ i ∈ Finset.range n, F i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_sum F n, Finset.sum_range_succ]
    simp

theorem qInt_eq (q : ℚ) (n : ℕ) : qInt q n = ∑ j ∈ Finset.range n, q ^ j := foldl_sum _ n

theorem polyMul_eq (f g : ℕ → ℚ) (k : ℕ) :
    polyMul f g k = ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := foldl_sum _ _

theorem qInt_add (q : ℚ) (a b : ℕ) : qInt q (a + b) = qInt q a + q ^ a * qInt q b := by
  simp only [qInt_eq, Finset.sum_range_add, pow_add, Finset.mul_sum]

theorem qInt_zero (q : ℚ) : qInt q 0 = 0 := by simp [qInt_eq]

theorem qInt_one (q : ℚ) : qInt q 1 = 1 := by simp [qInt_eq]

theorem qInt_two (q : ℚ) : qInt q 2 = 1 + q := by simp [qInt_eq, Finset.sum_range_succ]

theorem qInt_m1_even (k : ℕ) : qInt (-1) (2 * k) = 0 := by
  induction k with
  | zero => simp [qInt_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, qInt_add, ih, qInt_two]; ring

theorem polyMul_monom (n : ℕ) (c : ℚ) (g : ℕ → ℚ) (k : ℕ) :
    polyMul (polyMonom n c) g k = if n ≤ k then c * g (k - n) else 0 := by
  rw [polyMul_eq]
  simp only [polyMonom, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> first | rfl | omega

theorem qDerivIter_eq (q : ℚ) (f : ℕ → ℚ) : ∀ m k : ℕ,
    qDerivIter q m f k = (∏ i ∈ Finset.range m, qInt q (k + i + 1)) * f (k + m)
  | 0, k => by simp [qDerivIter]
  | m + 1, k => by
    rw [qDerivIter, qDeriv, qDerivIter_eq q f m (k + 1), Finset.prod_range_succ']
    rw [show k + 1 + m = k + (m + 1) by ring]
    have : ∀ i, k + 1 + i + 1 = k + (i + 1) + 1 := by intro i; ring
    simp only [this]
    ring

theorem qFact_eq (q : ℚ) : ∀ d : ℕ, qFact q d = ∏ i ∈ Finset.range d, qInt q (i + 1)
  | 0 => by simp [qFact]
  | d + 1 => by rw [qFact, qFact_eq q d, Finset.prod_range_succ]; ring

theorem qInt_pos (q : ℚ) (hq : 0 < q) (n : ℕ) (hn : 1 ≤ n) : 0 < qInt q n := by
  rw [qInt_eq]
  apply Finset.sum_pos (fun i _ => pow_pos hq i)
  exact ⟨0, Finset.mem_range.2 (by omega)⟩

end OMA.S_mo_452066

open OMA.S_mo_452066 in
/-- Quantum integers via geometric sums; the q-Leibniz rule from qInt(a+b) = qInt a + q^a qInt b; operator identities in the q-Weyl algebra checked coefficientwise using the monomial multiplication formula; iterated q-derivatives via a product formula. -/
theorem OMA.solution : type_of% @OMA.S_mo_452066.main := by
  have hq1 : ∀ (q : ℚ) (n : ℕ), (q - 1) * qInt q n = q ^ n - 1 := by
    intro q n
    induction n with
    | zero => simp [qInt_zero]
    | succ n ih => rw [show n + 1 = n + 1 from rfl, qInt_add, qInt_one, mul_add, ih]; ring
  refine ⟨⟨hq1, ?_, qInt_m1_even, fun q n hq hn => qInt_pos q hq n hn, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro n; simp [qInt_eq]
  · intro q n k
    simp only [qDeriv, polyMonom, add_left_inj]
    split_ifs with h
    · subst h; ring
    · ring
  · intro q f g k
    simp only [qDeriv, polyAdd, polyMul_eq, qDilate]
    rw [Finset.sum_range_succ' _ (k + 1)]
    rw [Finset.sum_range_succ' (fun i => q ^ i * f i * (qInt q (k - i + 1) * g (k - i + 1))) k]
    have e1 : ∀ i ∈ Finset.range (k + 1),
        qInt q (k + 1) * (f (i + 1) * g (k + 1 - (i + 1))) =
        qInt q (i + 1) * f (i + 1) * g (k - i) + (if i < k then q ^ (i + 1) * f (i + 1) * (qInt q (k - (i + 1) + 1) * g (k - (i + 1) + 1)) else 0) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have e2 : k + 1 - (i + 1) = k - i := by omega
      split_ifs with h
      · have e3 : k - (i + 1) + 1 = k - i := by omega
        have e : k + 1 = (i + 1) + (k - i) := by omega
        rw [e2, e3, e, qInt_add]
        ring
      · have e3 : i = k := by omega
        subst e3
        simp only [Nat.sub_self, add_zero]
        ring
    have e4 : ∑ i ∈ Finset.range (k + 1), (if i < k then q ^ (i + 1) * f (i + 1) * (qInt q (k - (i + 1) + 1) * g (k - (i + 1) + 1)) else 0) =
        ∑ i ∈ Finset.range k, q ^ (i + 1) * f (i + 1) * (qInt q (k - (i + 1) + 1) * g (k - (i + 1) + 1)) := by
      rw [Finset.sum_range_succ, if_neg (lt_irrefl k), add_zero]
      exact Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi))
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl e1, Finset.sum_add_distrib, e4]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    ring
  · intro q
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j k
      rcases j with _ | _ | _ | j <;> rcases k with _ | _ | _ | k <;>
        simp [qOpMul, qOpAdd, qOpScale, qOpLeftD, List.getD, polyAdd, polyMul_monom, qDeriv,
          qDilate, polyMonom, qInt_one, qInt_two] <;>
        (try ring_nf)
    · intro f k
      simp only [qOpApply, polyAdd, polyMul_monom, qDeriv, qDilate, polyMonom]
      rcases k with _ | k
      · simp
      · simp only [le_refl, if_true, Nat.zero_le, Nat.le_add_left, Nat.add_sub_cancel]
        have := hq1 q (k + 1)
        simp
        linear_combination f (k + 1) * this
    · intro j k
      rcases j with _ | _ | _ | j <;> rcases k with _ | _ | _ | k <;>
        simp [qOpMul, qOpAdd, qOpScale, qOpLeftD, List.getD, polyAdd, polyMul_monom, qDeriv,
          qDilate, polyMonom, qInt_one, qInt_two] <;>
        (try ring_nf)
    · intro j k
      rcases j with _ | _ | _ | j <;> rcases k with _ | _ | _ | k <;>
        simp [qOpMul, qOpAdd, qOpScale, qOpLeftD, List.getD, polyAdd, polyMul_monom, qDeriv,
          qDilate, polyMonom, qInt_one, qInt_two] <;>
        (try ring_nf)
  · refine ⟨fun ⟨x, d, h⟩ => by ring_nf at h; exact absurd h (by norm_num), fun q hq => ?_⟩
    have h1 : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    refine ⟨1, 1 / (1 - q), ?_, ?_⟩ <;> field_simp <;> ring
  · intro q hq
    refine ⟨fun d => ?_, fun d f hfd hf => ⟨fun k => ?_, ?_⟩⟩
    · rw [qFact_eq]; exact Finset.prod_pos (fun i _ => qInt_pos q hq _ (by omega))
    · rw [qDerivIter_eq]
      rcases k with _ | k
      · simp [polyMonom, qFact_eq]
      · rw [hf (k + 1 + d) (by omega)]; simp [polyMonom]
    · rw [qFact_eq]
      exact mul_ne_zero (Finset.prod_pos (fun i _ => qInt_pos q hq _ (by omega))).ne' hfd
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only
      refine ⟨?_, ?_⟩
      · intro j k
        rcases j with _ | _ | _ | j <;> rcases k with _ | _ | _ | k <;>
          simp [qOpMul, qOpAdd, qOpScale, qOpLeftD, List.getD, polyAdd, polyMul_monom, qDeriv,
            qDilate, polyMonom, qInt_one, qInt_two] <;>
          (try ring_nf)
      · intro j k
        rcases j with _ | _ | _ | j <;> rcases k with _ | _ | _ | k <;>
          simp [qOpMul, qOpAdd, qOpScale, qOpLeftD, List.getD, polyAdd, polyMul_monom, qDeriv,
            qDilate, polyMonom, qInt_one, qInt_two] <;>
          (try ring_nf)
    · intro f k
      rw [qDerivIter_eq]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [show k + 1 + 1 = 2 * (r + 1) by omega, qInt_m1_even]; ring
      · rw [show k + 0 + 1 = 2 * (r + 1) by omega, qInt_m1_even]; ring
    · intro k f hf
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [polyMul_monom]
        split_ifs
        · rw [hf (i - 1) (by omega)]; ring
        · rfl
      · simp only [qDeriv]
        by_cases h : i + 1 < 2 * k
        · rw [hf (i + 1) h]; ring
        · rw [show i + 1 = 2 * k by omega, qInt_m1_even]; ring
