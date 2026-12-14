import OMAStatements.S_mo_244255

namespace OMA.S_mo_244255
open MeasureTheory
noncomputable section

variable {r : ℕ} {a : ℕ → ℝ} {B : Table}

private lemma swap {j k : ℤ} (h : inside r j k) : inside r k j :=
  ⟨h.2.1, h.1, by rw [abs_sub_comm]; exact h.2.2⟩

private lemma transpose_ref (h : Refines r a B) : Refines r a (transposeTable B) := by
  refine ⟨fun j k hn => h.1 k j (fun hk => hn (swap hk)), ?_⟩
  intro j k hjk
  unfold transposeTable
  rw [← h.2 k j (swap hjk)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private lemma combine {D : Table} (h : Refines r a B) (g : Refines r a D)
    (s t : ℝ) : Refines r a (fun j k => s * B j k + t * D j k) := by
  refine ⟨fun j k hn => by simp [h.1 j k hn, g.1 j k hn], ?_⟩
  intro j k hjk
  dsimp only
  conv_rhs =>
    rw [← h.2 j k hjk, ← g.2 j k hjk]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  ring

private lemma collapse (r : ℕ) (w : ℤ → ℝ) (B : Table) :
    row r coded B = B 0 0 ∧ normRow r coded w B = ∑ j ∈ shifts r, w j * B j 0 := by
  have hz : (0 : ℤ) ∈ shifts r := by simp [shifts]
  simp [row, normRow, coded, ite_mul, mul_ite, hz]

private lemma parts {φ : ℝ → ℝ} (h : Regular φ) :
    output (coeff φ) (coeff φ) = first φ := by
  funext j k
  obtain ⟨ha, hb, hlo, hhi⟩ := h.2 j k
  have hc := (h.2 k j).2.1
  have hd := integral_of_hasDerivAt_of_tendsto
    (f := fun x : ℝ => φ x * φ (x - j) * φ (x - k))
    (f' := fun x : ℝ => deriv φ x * φ (x - j) * φ (x - k) +
      φ x * deriv φ (x - j) * φ (x - k) + φ x * deriv φ (x - k) * φ (x - j))
    (fun x => by
      have shift (i : ℤ) : HasDerivAt (fun y : ℝ => φ (y - i)) (deriv φ (x - i)) x := by
        simpa [Function.comp_def] using
          ((h.1 (x - i)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (i : ℝ)))
      convert (((h.1 x).hasDerivAt.mul (shift j)).mul (shift k)) using 1
      <;> first | rfl | (simp only [Pi.mul_apply]; ring))
    ((ha.add hb).add hc) hlo hhi
  have hab : Integrable (fun x : ℝ => deriv φ x * φ (x - j) * φ (x - k) +
      φ x * deriv φ (x - j) * φ (x - k)) := ha.add hb
  rw [integral_add hab hc, integral_add ha hb] at hd
  unfold output coeff first
  linarith

end
end OMA.S_mo_244255

open OMA.S_mo_244255 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_244255.main := by
  intro φ hφ
  have hm (i : ℤ) : momentZero φ i = 1 := by
    unfold momentZero
    simp_rw [sub_eq_add_neg]
    rw [integral_add_right_eq_self, hφ]
  refine ⟨fun i => ⟨hm i, ?_⟩, ?_, ?_⟩
  · rw [hm]
    by_cases hi : i = 0 <;> simp [coded, hi]
  · intro j k
    unfold transposeTable coeff
    congr 1
    funext x
    ring
  intro r a w
  refine ⟨fun B => ⟨(collapse r w B).1, ?_, (collapse r w B).2, ?_⟩, ?_⟩
  · simp [row, hm]
  · simp [normRow, hm]
  intro hreg
  have heq := parts hreg
  refine ⟨heq, or_iff_not_imp_left.mpr ?_⟩
  rw [not_not, ← heq]
  intro hb
  let B := coeff φ
  have hp (j : ℤ) : B j 0 + 2 * B 0 j = 0 := by
    have hj := congrFun (congrFun heq j) 0
    have eq : first φ j 0 = B 0 j := by
      unfold first B coeff
      congr 1
      funext x
      simp only [Int.cast_zero, sub_zero]
      ring
    rw [eq] at hj
    change -B j 0 - B 0 j = B 0 j at hj
    linarith
  change Solves r a w B at hb
  obtain ⟨hr, hz, hw⟩ := hb
  rw [(collapse r w B).1] at hz
  rw [(collapse r w B).2] at hw
  let U : Table := fun j k => 2 * B j k + 2 * B k j
  let V : Table := fun j k => 0 * B j k + (-2) * B k j
  have hu (j : ℤ) : U j 0 = B j 0 := by unfold U; linarith [hp j]
  have hv (j : ℤ) : V j 0 = B j 0 := by unfold V; linarith [hp j]
  have sol (D : Table) (hd : Refines r a D) (he : ∀ j, D j 0 = B j 0) :
      Solves r a w D := by
    refine ⟨hd, ?_, ?_⟩
    · rw [(collapse r w D).1, he, hz]
    · rw [(collapse r w D).2]
      simp_rw [he]
      exact hw
  refine ⟨U, V, sol U (combine hr (transpose_ref hr) 2 2) hu,
    sol V (combine hr (transpose_ref hr) 0 (-2)) hv, ?_, ?_⟩
  · intro j
    unfold output U V
    ring
  obtain ⟨j, hj, hn⟩ : ∃ j ∈ shifts r, B j 0 ≠ 0 := by
    by_contra! hh
    rw [Finset.sum_eq_zero (fun j hj => by rw [hh j hj, mul_zero])] at hw
    norm_num at hw
  refine ⟨j, 0, by by_contra h; exact hn (hr.1 j 0 h),
    fun e => hn (e ▸ hz : B j 0 = 0), ?_⟩
  unfold output U V
  intro e
  apply hn
  linarith [hp j]
