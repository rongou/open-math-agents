import OMAStatements.S_mo_339034
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Proof for MathOverflow 339034: pointwise inclusion–exclusion of indicator functions
`1_{⋃ B_i} = 1 - ∏ (1 - 1_{B_i})`, integrated against Lebesgue measure on `Fin d → ℝ`,
together with `Real.volume_pi_Icc` for each nonempty intersection of anchored boxes.
Credit: @yhay81
-/

namespace OMA.P_mo_339034

open MeasureTheory OMA.S_mo_339034

private lemma iInter_anchoredBox {n d : ℕ} (b : Fin n → Fin d → ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (⋂ i ∈ S, anchoredBox b i) =
      Set.pi Set.univ (fun j : Fin d => Set.Icc (0 : ℝ) (boxInf b S j)) := by
  ext x
  simp only [Set.mem_iInter, anchoredBox, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc, boxInf, dif_pos hS]
  constructor
  · intro h j
    have ⟨i0, hi0⟩ := hS
    exact ⟨(h i0 hi0 j).1, Finset.le_inf' hS _ fun i hi => (h i hi j).2⟩
  · intro h i hi j
    exact ⟨(h j).1, le_trans (h j).2 (Finset.inf'_le (fun i => b i j) hi)⟩

private lemma volume_iInter_anchoredBox {n d : ℕ} (b : Fin n → Fin d → ℝ)
    (hb : ∀ i j, 0 ≤ b i j) {S : Finset (Fin n)} (hS : S.Nonempty) :
    volume (⋂ i ∈ S, anchoredBox b i) =
      ENNReal.ofReal (∏ j : Fin d, boxInf b S j) := by
  rw [iInter_anchoredBox b hS, volume_pi_pi]
  have hnonneg : ∀ j : Fin d, 0 ≤ boxInf b S j := by
    intro j
    simp only [boxInf, dif_pos hS]
    exact Finset.le_inf' hS _ fun i _ => hb i j
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hnonneg j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Real.volume_Icc, sub_zero]

private lemma measurableSet_iInter_anchoredBox {n d : ℕ} (b : Fin n → Fin d → ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    MeasurableSet (⋂ i ∈ S, anchoredBox b i) := by
  rw [iInter_anchoredBox b hS]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma indicator_union_eq {n d : ℕ} (b : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    (⋃ i : Fin n, anchoredBox b i).indicator (fun _ => (1 : ℝ)) x =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (-1 : ℝ) ^ (S.card + 1) *
          (⋂ i ∈ S, anchoredBox b i).indicator (fun _ => (1 : ℝ)) x := by
  have hprod : ∏ i : Fin n, (1 - (anchoredBox b i).indicator (fun _ => (1 : ℝ)) x) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℝ) ^ S.card * (⋂ i ∈ S, anchoredBox b i).indicator (fun _ => (1 : ℝ)) x := by
    have h1 : ∀ i : Fin n,
        1 - (anchoredBox b i).indicator (fun _ => (1 : ℝ)) x =
          1 + (- (anchoredBox b i).indicator (fun _ => (1 : ℝ)) x) := fun _ => by ring
    simp_rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg]
    congr 1
    by_cases hx : x ∈ ⋂ i ∈ S, anchoredBox b i
    · rw [Set.indicator_of_mem hx]
      apply Finset.prod_eq_one
      intro i hi
      rw [Set.mem_iInter₂] at hx
      exact Set.indicator_of_mem (hx i hi) _
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_iInter₂] at hx
      push Not at hx
      obtain ⟨i, hi, hxi⟩ := hx
      exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hxi _)
  have hsplit : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℝ) ^ S.card * (⋂ i ∈ S, anchoredBox b i).indicator (fun _ => (1 : ℝ)) x =
      1 + ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (-1 : ℝ) ^ S.card * (⋂ i ∈ S, anchoredBox b i).indicator (fun _ => (1 : ℝ)) x := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
    simp
  have hlhs : (⋃ i : Fin n, anchoredBox b i).indicator (fun _ => (1 : ℝ)) x =
      1 - ∏ i : Fin n, (1 - (anchoredBox b i).indicator (fun _ => (1 : ℝ)) x) := by
    by_cases hx : x ∈ ⋃ i : Fin n, anchoredBox b i
    · rw [Set.indicator_of_mem hx]
      rw [Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      have h0 : ∏ j : Fin n, (1 - (anchoredBox b j).indicator (fun _ => (1 : ℝ)) x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_mem hi])
      rw [h0, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have h1 : ∏ j : Fin n, (1 - (anchoredBox b j).indicator (fun _ => (1 : ℝ)) x) = 1 := by
        apply Finset.prod_eq_one
        intro j _
        have hj : x ∉ anchoredBox b j := fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
        simp [Set.indicator_of_notMem hj]
      rw [h1, sub_self]
  rw [hlhs, hprod, hsplit, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [pow_succ]
  ring

end OMA.P_mo_339034

open MeasureTheory OMA.S_mo_339034 OMA.P_mo_339034 in
theorem OMA.solution : type_of% @OMA.S_mo_339034.main := by
  intro n d b hb
  have hmeas_union : MeasurableSet (⋃ i : Fin n, anchoredBox b i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hint_eq : ∫ x : Fin d → ℝ, (⋃ i : Fin n, anchoredBox b i).indicator (fun _ => (1 : ℝ)) x =
      (volume (⋃ i : Fin n, anchoredBox b i)).toReal := by
    rw [integral_indicator_const (1 : ℝ) hmeas_union, smul_eq_mul, mul_one]
    rfl
  rw [← hint_eq]
  simp_rw [indicator_union_eq b]
  have hint_term : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
      Integrable (fun x : Fin d → ℝ =>
        (-1 : ℝ) ^ (S.card + 1) *
          (⋂ i ∈ S, anchoredBox b i).indicator (fun _ => (1 : ℝ)) x) volume := by
    intro S hS
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    have hvol : volume (⋂ i ∈ S, anchoredBox b i) < ⊤ := by
      rw [volume_iInter_anchoredBox b hb hSne]
      exact ENNReal.ofReal_lt_top
    exact (integrable_indicator_iff (measurableSet_iInter_anchoredBox b hSne)).mpr
      (integrableOn_const hvol.ne) |>.const_mul _
  rw [integral_finsetSum _ hint_term]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) (measurableSet_iInter_anchoredBox b hSne),
    smul_eq_mul, mul_one]
  change (-1 : ℝ) ^ (S.card + 1) * (volume (⋂ i ∈ S, anchoredBox b i)).toReal = _
  rw [volume_iInter_anchoredBox b hb hSne]
  have hprod_nonneg : 0 ≤ ∏ j : Fin d, boxInf b S j := by
    apply Finset.prod_nonneg
    intro j _
    simp only [boxInf, dif_pos hSne]
    exact Finset.le_inf' hSne _ fun i _ => hb i j
  rw [ENNReal.toReal_ofReal hprod_nonneg]
