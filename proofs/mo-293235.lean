import OMAStatements.S_mo_293235
import Mathlib

open OMA.S_mo_293235

namespace OMA.S_mo_293235.Aux

lemma foldl_sum {R ι : Type} [CommRing R] (f : ι → R) (l : List ι) (a : R) :
    l.foldl (fun acc j => acc + f j) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih]; ring

lemma matDet_succ {R : Type} [CommRing R] {k : Nat} (M : Fin (k + 1) → Fin (k + 1) → R) :
    matDet M = ∑ j : Fin (k + 1),
      altSign (R := R) j.1 * M ⟨0, Nat.zero_lt_succ k⟩ j * matDet (deleteRow0Col j M) := by
  rw [matDet, foldl_sum, zero_add, Fin.sum_univ_def]

lemma matDet_lower {R : Type} [CommRing R] : ∀ (k : Nat) (M : Fin k → Fin k → R),
    (∀ i j : Fin k, i.1 < j.1 → M i j = 0) → matDet M = ∏ i : Fin k, M i i
  | 0, M, _ => by simp [matDet]
  | k + 1, M, hM => by
    rw [matDet_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, Fin.prod_univ_succ]
    · have hmin : deleteRow0Col (0 : Fin (k + 1)) M =
          fun r c => M r.succ c.succ := by
        funext r c
        simp [deleteRow0Col, Fin.succ]
      rw [hmin, matDet_lower k _ (fun i j hij => hM _ _ (by simp [Fin.succ]; omega))]
      simp [altSign]
    · intro j _
      rw [hM ⟨0, Nat.zero_lt_succ k⟩ j.succ (by simp [Fin.succ])]
      ring

end OMA.S_mo_293235.Aux

open OMA.S_mo_293235.Aux in
/-- Elementary integer arithmetic for the degree/genus parts; the blowup Jacobian is lower
triangular so its cofactor determinant is the product of its diagonal, `u ^ (c - 1)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_293235.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kY m d
    simp only [prodCanonClass, pullbackCanonClass, hypersurfaceCanonDeg, Prod.mk.injEq, true_and]
    constructor
    · omega
    · intro hm; omega
  · intro R _ a b
    refine ⟨?_, ?_, ?_⟩
    · intro v1 v2 h
      funext i
      have := congrFun h ⟨i.1, by omega⟩
      simpa [prodDiffPullback, i.2] using this
    · intro u
      refine ⟨fun i => if h : a ≤ i.1 then u ⟨i.1 - a, by omega⟩ else 0, ?_⟩
      funext j
      simp [prodDiffRelProj]
    · intro w
      constructor
      · intro hw
        refine ⟨fun i => w ⟨i.1, by omega⟩, ?_⟩
        funext i
        by_cases hi : i.1 < a
        · simp [prodDiffPullback, hi]
        · simp only [prodDiffPullback, hi, dif_neg, not_false_eq_true]
          have := congrFun hw ⟨i.1 - a, by omega⟩
          simp only [prodDiffRelProj] at this
          have he : (⟨a + (i.1 - a), by omega⟩ : Fin (a + b)) = i := Fin.ext (by simp; omega)
          rw [he] at this
          exact this.symm
      · rintro ⟨v, rfl⟩
        funext j
        simp [prodDiffRelProj, prodDiffPullback]
  · intro R _ m x hr ⟨i, hi⟩
    refine ⟨i, fun h => hi (hr _ ?_)⟩
    simpa [fermatGrad] using h
  · intro R _ a b c d
    rw [matDet_succ, Fin.sum_univ_two]
    simp [matDet_succ, deleteRow0Col, altSign, matDet.eq_1, Fin.sum_univ_one]
    ring
  · intro R _ n c u t hc hcn
    refine ⟨?_, by omega⟩
    rw [matDet_lower]
    · have : ∀ i : Fin n, blowupChartJac n c u t i i = if i.1 ≤ n - c then 1 else u := by
        intro i; simp [blowupChartJac]
      simp only [this]
      rw [Fin.prod_univ_eq_prod_range (fun i => if i ≤ n - c then (1 : R) else u) n]
      have hn : n = (n - c + 1) + (c - 1) := by omega
      generalize ha : n - c = a at hn ⊢
      rw [hn, Finset.prod_range_add]
      rw [Finset.prod_eq_one (fun i hi => by simp at hi; simp; omega), one_mul]
      rw [Finset.prod_congr rfl (fun i _ => if_neg (show ¬ (a + 1 + i ≤ a) by omega))]
      simp
    · intro i j hij
      simp only [blowupChartJac]
      split_ifs <;> first | rfl | omega
  · intro R _ k h1 hk
    unfold powerMapDeriv
    constructor
    · intro h
      by_contra hne
      apply h
      rw [zero_pow (by omega), mul_zero]
    · rintro rfl; simpa using h1
  · intro g1 g2 d ramDeg hd
    unfold riemannHurwitz
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro - h
      push_cast at h
      constructor <;> omega
    · rintro - 
      push_cast
      constructor <;> intro h <;> omega
    · intro hg2 h
      have h2 : 2 * ((g1 : Int) - 1) = 2 * (d * ((g2 : Int) - 1)) := by
        push_cast at h; linear_combination h
      have h' : (g1 : Int) - 1 = d * ((g2 : Int) - 1) := mul_left_cancel₀ two_ne_zero h2
      have hg1 : g1 = d * (g2 - 1) + 1 := by
        zify [show 1 ≤ g2 by omega]
        linarith
      refine ⟨hg1, ?_, ?_⟩
      · rw [hg1]
        have := Nat.mul_le_mul_right (g2 - 1) hd
        omega
      · constructor
        · intro he
          have : d * (g2 - 1) = 1 * (g2 - 1) := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
        · rintro rfl; omega
    · intro hr h
      have : (1 : Int) ≤ ramDeg := by exact_mod_cast hr
      linarith
  · intro m g d
    refine ⟨?_, ?_, ?_⟩
    · intro hm; unfold projSpaceCanonDeg; omega
    · unfold curveCanonDeg; omega
    · intro hm; unfold hypersurfaceCanonDeg; omega
