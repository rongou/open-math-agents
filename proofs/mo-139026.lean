import OMAStatements.S_mo_139026
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/- Crux:
For every r : ℕ with r ≥ 1 and all A D : Fin r → Fin r → ℚ × ℚ,
  matTr r (matMul r (matTraceFree r A) (matTraceFree r D)) =
    cSub (matTr r (matMul r A D))
      (cMul ((matTr r A).1 / (r : ℚ), (matTr r A).2 / (r : ℚ)) (matTr r D)).
-/

open scoped BigOperators
open OMA.S_mo_139026

private abbrev PairMatrix (r : ℕ) := Fin r → Fin r → ℚ × ℚ

private def traceMean (r : ℕ) (A : PairMatrix r) : ℚ × ℚ :=
  ((matTr r A).1 / (r : ℚ), (matTr r A).2 / (r : ℚ))

private def traceProduct {r : ℕ} (A B : PairMatrix r) : ℚ × ℚ :=
  matTr r (matMul r A B)

private theorem finSumC_fst (n : ℕ) (f : Fin n → ℚ × ℚ) :
    (finSumC n f).1 = ∑ i, (f i).1 := by
  induction n with
  | zero => simp [finSumC]
  | succ n ih => simp only [finSumC, cAdd, ih, Fin.sum_univ_castSucc]

private theorem finSumC_snd (n : ℕ) (f : Fin n → ℚ × ℚ) :
    (finSumC n f).2 = ∑ i, (f i).2 := by
  induction n with
  | zero => simp [finSumC]
  | succ n ih => simp only [finSumC, cAdd, ih, Fin.sum_univ_castSucc]

private theorem finSumQ_eq_sum (n : ℕ) (f : Fin n → ℚ) :
    finSumQ n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => simp only [finSumQ, ih, Fin.sum_univ_castSucc]

private theorem finSumC_add {n : ℕ} (f g : Fin n → ℚ × ℚ) :
    finSumC n (fun i => cAdd (f i) (g i)) = cAdd (finSumC n f) (finSumC n g) := by
  apply Prod.ext <;> simp [cAdd, finSumC_fst, finSumC_snd, Finset.sum_add_distrib]

private theorem finSumC_sub {n : ℕ} (f g : Fin n → ℚ × ℚ) :
    finSumC n (fun i => cSub (f i) (g i)) = cSub (finSumC n f) (finSumC n g) := by
  apply Prod.ext <;> simp [cSub, finSumC_fst, finSumC_snd, Finset.sum_sub_distrib]

private theorem finSumC_mul {n : ℕ} (z : ℚ × ℚ) (f : Fin n → ℚ × ℚ) :
    finSumC n (fun i => cMul z (f i)) = cMul z (finSumC n f) := by
  apply Prod.ext <;>
    simp [cMul, finSumC_fst, finSumC_snd, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]

private theorem finSumC_diag {n : ℕ} (i : Fin n) (z : ℚ × ℚ) :
    finSumC n (fun j => if i = j then z else (0, 0)) = z := by
  apply Prod.ext <;>
    simp [finSumC_fst, finSumC_snd, apply_ite Prod.fst, apply_ite Prod.snd]

private theorem cMul_comm' (z w : ℚ × ℚ) : cMul z w = cMul w z := by
  apply Prod.ext <;> dsimp [cMul] <;> ring

private theorem cMul_sub_left' (x y z : ℚ × ℚ) :
    cMul (cSub x y) z = cSub (cMul x z) (cMul y z) := by
  apply Prod.ext <;> dsimp [cMul, cSub] <;> ring

private theorem trace_add {r : ℕ} (A B : PairMatrix r) :
    matTr r (matAdd r A B) = cAdd (matTr r A) (matTr r B) :=
  finSumC_add _ _

private theorem trace_sub {r : ℕ} (A B : PairMatrix r) :
    matTr r (matSub r A B) = cSub (matTr r A) (matTr r B) :=
  finSumC_sub _ _

private theorem trace_scaleId {r : ℕ} (z : ℚ × ℚ) :
    matTr r (matScale r z (matId r)) = cMul ((r : ℚ), 0) z := by
  apply Prod.ext <;>
    simp [matTr, matScale, matId, cMul, finSumC_fst, finSumC_snd, nsmul_eq_mul]

private theorem rank_pos {r : ℕ} (hr : r ≥ 1) : (0 : ℚ) < (r : ℚ) := by
  exact_mod_cast (show 0 < r from hr)

private theorem trace_traceFree {r : ℕ} (hr : r ≥ 1) (A : PairMatrix r) :
    matTr r (matTraceFree r A) = (0, 0) := by
  change matTr r (matSub r A (matScale r (traceMean r A) (matId r))) = _
  rw [trace_sub, trace_scaleId]
  have h := (rank_pos hr).ne'
  apply Prod.ext <;> simp [cSub, cMul, traceMean] <;> field_simp <;> ring

private theorem traceProduct_comm {r : ℕ} (A B : PairMatrix r) :
    traceProduct A B = traceProduct B A := by
  apply Prod.ext <;>
    simp only [traceProduct, matTr, matMul, finSumC_fst, finSumC_snd] <;>
    rw [Finset.sum_comm] <;>
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => congrArg _ (cMul_comm' _ _)

private theorem traceProduct_sub_left {r : ℕ} (A B D : PairMatrix r) :
    traceProduct (matSub r A B) D = cSub (traceProduct A D) (traceProduct B D) := by
  simp only [traceProduct, matTr, matMul, matSub, cMul_sub_left', finSumC_sub]

private theorem traceProduct_sub_right {r : ℕ} (A B D : PairMatrix r) :
    traceProduct A (matSub r B D) = cSub (traceProduct A B) (traceProduct A D) := by
  rw [traceProduct_comm A, traceProduct_sub_left, traceProduct_comm B, traceProduct_comm D]

private theorem traceProduct_scaleId_left {r : ℕ} (z : ℚ × ℚ) (A : PairMatrix r) :
    traceProduct (matScale r z (matId r)) A = cMul z (matTr r A) := by
  simp only [traceProduct, matTr, matMul]
  rw [← finSumC_mul]
  apply congrArg (finSumC r)
  funext i
  rw [← finSumC_diag i (cMul z (A i i))]
  apply congrArg (finSumC r)
  funext j
  by_cases h : i = j
  · subst j
    simp [matScale, matId, cMul]
  · simp [matScale, matId, h, cMul]

private theorem traceProduct_scaleId_right {r : ℕ} (A : PairMatrix r) (z : ℚ × ℚ) :
    traceProduct A (matScale r z (matId r)) = cMul z (matTr r A) := by
  rw [traceProduct_comm, traceProduct_scaleId_left]

private theorem traceProduct_traceFree {r : ℕ} (hr : r ≥ 1) (A D : PairMatrix r) :
    traceProduct (matTraceFree r A) (matTraceFree r D) =
      cSub (traceProduct A D) (cMul (traceMean r A) (matTr r D)) := by
  calc
    traceProduct (matTraceFree r A) (matTraceFree r D) =
        traceProduct (matTraceFree r A) D := by
      change traceProduct (matTraceFree r A) (matSub r D (matScale r (traceMean r D) (matId r))) = _
      rw [traceProduct_sub_right, traceProduct_scaleId_right, trace_traceFree hr]
      apply Prod.ext <;> simp [cSub, cMul]
    _ = _ := by
      change traceProduct (matSub r A (matScale r (traceMean r A) (matId r))) D = _
      rw [traceProduct_sub_left, traceProduct_scaleId_left]

private theorem trace_adj {r : ℕ} (A : PairMatrix r) :
    matTr r (matAdj r A) = cConj (matTr r A) := by
  apply Prod.ext <;>
    simp [matTr, matAdj, cConj, finSumC_fst, finSumC_snd, Finset.sum_neg_distrib]

private theorem traceFree_adj {r : ℕ} (A : PairMatrix r) :
    matAdj r (matTraceFree r A) = matTraceFree r (matAdj r A) := by
  simp only [matTraceFree, trace_adj]
  funext i j
  by_cases h : i = j
  · subst j
    apply Prod.ext <;>
      simp [matAdj, matSub, matScale, matId, cConj, cSub, cMul, div_eq_mul_inv] <;> ring
  · apply Prod.ext <;>
      simp [matAdj, matSub, matScale, matId, cConj, cSub, cMul, h, Ne.symm h]

private theorem disc_traceFree {r : ℕ} (hr : r ≥ 1) (A D B : PairMatrix r) :
    bogomolovDisc r A D B =
      cMul (2 * (r : ℚ), 0)
        (cSub (traceProduct (matTraceFree r B) (matAdj r (matTraceFree r B)))
              (traceProduct (matTraceFree r A) (matTraceFree r D))) := by
  rw [traceFree_adj, traceProduct_traceFree hr, traceProduct_traceFree hr]
  have h := (rank_pos hr).ne'
  apply Prod.ext <;>
    dsimp [bogomolovDisc, chern1Sq, chern2, traceMean, traceProduct, cSub, cMul] <;>
    field_simp <;> ring

private theorem traceFree_add {r : ℕ} (A D : PairMatrix r) :
    matTraceFree r (matAdd r A D) = matAdd r (matTraceFree r A) (matTraceFree r D) := by
  simp only [matTraceFree, trace_add]
  funext i j
  by_cases h : i = j <;>
    apply Prod.ext <;>
    simp [matSub, matScale, matAdd, matId, cAdd, cSub, cMul, h, add_div] <;> ring

private theorem traceFree_scaleId {r : ℕ} (hr : r ≥ 1) (z : ℚ × ℚ) :
    matTraceFree r (matScale r z (matId r)) = fun _ _ => (0, 0) := by
  simp only [matTraceFree, trace_scaleId]
  have hr0 := (rank_pos hr).ne'
  funext i j
  by_cases h : i = j <;>
    apply Prod.ext <;> simp [matSub, matScale, matId, cSub, cMul, h, hr0]

private theorem traceFree_shift {r : ℕ} (hr : r ≥ 1) (A : PairMatrix r) (z : ℚ × ℚ) :
    matTraceFree r (matAdd r A (matScale r z (matId r))) = matTraceFree r A := by
  rw [traceFree_add, traceFree_scaleId hr]
  funext i j
  apply Prod.ext <;> simp [matAdd, cAdd]

private theorem traceProduct_zero_right {r : ℕ} (A : PairMatrix r) :
    traceProduct A (fun _ _ => (0, 0)) = (0, 0) := by
  apply Prod.ext <;>
    simp [traceProduct, matTr, matMul, cMul, finSumC_fst, finSumC_snd]

private theorem traceProduct_adj {r : ℕ} (A : PairMatrix r) :
    traceProduct A (matAdj r A) = (matFrobSq r A, 0) := by
  have h (z : ℚ × ℚ) : cMul z (cConj z) = (cNormSq z, 0) := by
    apply Prod.ext <;> dsimp [cMul, cConj, cNormSq] <;> ring
  apply Prod.ext <;>
    simp [traceProduct, matTr, matMul, matAdj, h, matFrobSq, finSumQ_eq_sum,
      finSumC_fst, finSumC_snd]

private theorem normSq_nonneg (z : ℚ × ℚ) : 0 ≤ cNormSq z :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem normSq_eq_zero (z : ℚ × ℚ) : cNormSq z = 0 ↔ z = (0, 0) := by
  rw [cNormSq, add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)]
  simp [Prod.ext_iff]

private theorem frob_nonneg {r : ℕ} (A : PairMatrix r) : 0 ≤ matFrobSq r A := by
  simp only [matFrobSq, finSumQ_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => normSq_nonneg (A i j)

private theorem frob_eq_zero {r : ℕ} (A : PairMatrix r) :
    matFrobSq r A = 0 ↔ ∀ i j, A i j = (0, 0) := by
  simp only [matFrobSq, finSumQ_eq_sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => normSq_nonneg (A i j))]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normSq_nonneg (A i j))]
  simp only [Finset.mem_univ, forall_const, normSq_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_139026.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr A D B
    exact ⟨trace_traceFree hr A, disc_traceFree hr A D B⟩
  · intro r hr A D B lam hA _hD hAD
    have hsum :
        matAdd r (matTraceFree r A) (matTraceFree r D) = fun _ _ => (0, 0) := by
      rw [← traceFree_add, hAD, traceFree_scaleId hr]
    have hd : matTraceFree r D = matSub r (fun _ _ => (0, 0)) (matTraceFree r A) := by
      funext i j
      calc
        matTraceFree r D i j =
            cSub (cAdd (matTraceFree r A i j) (matTraceFree r D i j))
              (matTraceFree r A i j) := by
          apply Prod.ext <;> dsimp [cSub, cAdd] <;> ring
        _ = _ :=
          congrArg (fun z => cSub z (matTraceFree r A i j)) (congrFun (congrFun hsum i) j)
    have hAdjA : matAdj r (matTraceFree r A) = matTraceFree r A :=
      (traceFree_adj A).trans (congrArg (matTraceFree r) hA)
    have htraceA :
        traceProduct (matTraceFree r A) (matTraceFree r A) = (matFrobSq r (matTraceFree r A), 0) :=
      (congrArg (traceProduct (matTraceFree r A)) hAdjA.symm).trans (traceProduct_adj _)
    have hdisc : bogomolovDisc r A D B =
        (2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)), 0) := by
      rw [disc_traceFree hr, traceProduct_adj, hd, traceProduct_sub_right,
        traceProduct_zero_right, htraceA]
      apply Prod.ext <;> dsimp [cMul, cSub] <;> ring
    refine ⟨hdisc, ?_⟩
    rw [hdisc]
    have hc : 0 < 2 * (r : ℚ) := mul_pos (by norm_num) (rank_pos hr)
    have hfA := frob_nonneg (matTraceFree r A)
    have hfB := frob_nonneg (matTraceFree r B)
    refine ⟨mul_nonneg hc.le (add_nonneg hfA hfB), ?_⟩
    change
      2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hc.ne', add_eq_zero_iff_of_nonneg hfA hfB,
      frob_eq_zero, frob_eq_zero]
    constructor
    · rintro ⟨hAz, hBz⟩
      refine ⟨hAz, ?_, hBz⟩
      intro i j
      exact (congrFun (congrFun hd i) j).trans (by simp [matSub, cSub, hAz i j])
    · rintro ⟨hAz, _, hBz⟩
      exact ⟨hAz, hBz⟩
  · intro r hr A D B alpha delta beta
    dsimp only
    refine ⟨fun i j => congrFun (congrFun (traceFree_shift hr A alpha) i) j, ?_⟩
    rw [disc_traceFree hr, disc_traceFree hr, traceFree_shift hr, traceFree_shift hr,
      traceFree_shift hr]
  · refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
    all_goals
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
