import OMAStatements.S_mo_358259
import Mathlib

-- Problem: mo-358259
-- Upstream: https://mathoverflow.net/questions/358259
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_358259

open OMA.S_mo_358259
open scoped BigOperators

lemma sum_eq (r : Nat) (f : Fin r → Int) :
    finIntSum r f = ∑ j, f j := by
  induction r with
  | zero => simp [finIntSum]
  | succ r ih =>
    rw [finIntSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma h0_nonneg (a : Int) : 0 ≤ lineH0 a := by
  unfold lineH0 OMA.S_mo_358259.posPart
  split <;> omega

lemma h1_nonneg (a : Int) : 0 ≤ lineH1 a := by
  unfold lineH1 OMA.S_mo_358259.posPart
  split <;> omega

lemma h1_zero (a : Int) : lineH1 a = 0 ↔ -1 ≤ a := by
  unfold lineH1 OMA.S_mo_358259.posPart
  split <;> omega

lemma h0_eq (a : Int) (h : -1 ≤ a) : lineH0 a = a + 1 := by
  unfold lineH0 OMA.S_mo_358259.posPart
  rw [if_pos (by omega)]

lemma line_chi (a : Int) : lineH0 a - lineH1 a = a + 1 := by
  unfold lineH0 lineH1 OMA.S_mo_358259.posPart
  split <;> split <;> omega

lemma rr {r : Nat} (E : P1Bundle r) : bundleChi E = detDeg E + (r : Int) := by
  unfold bundleChi bundleH0 bundleH1 detDeg
  simp only [sum_eq]
  rw [← Finset.sum_sub_distrib]
  simp [line_chi, Finset.sum_add_distrib]

lemma det_twist {r : Nat} (E : P1Bundle r) (m : Int) :
    detDeg (bundleTwist E m) = detDeg E + (r : Int) * m := by
  simp [detDeg, bundleTwist, sum_eq, Finset.sum_add_distrib]

lemma degree_formula {g p : Nat} {d : Int} {E : P1Bundle (p + 1)}
    (h : IsPencilPushforward g p d E) : detDeg E = d - ((g : Int) + (p : Int)) := by
  unfold IsPencilPushforward curveChi at h
  rw [rr] at h
  push_cast at h
  omega

lemma det_line (a : Int) : detDeg (lineBundle a) = a := by
  simp [detDeg, lineBundle, finIntSum]

lemma h0_line (a : Int) : bundleH0 (lineBundle a) = lineH0 a := by
  simp [bundleH0, lineBundle, finIntSum]

lemma h1_line (a : Int) : bundleH1 (lineBundle a) = lineH1 a := by
  simp [bundleH1, lineBundle, finIntSum]

lemma duality {r : Nat} (E : P1Bundle r) :
    bundleH1 E = bundleH0 (bundleTwist (bundleDual E) (-2)) := by
  simp only [bundleH1, bundleH0, bundleTwist, bundleDual, sum_eq]
  apply Finset.sum_congr rfl
  intro j hj
  unfold lineH1 lineH0
  congr 1
  ring

lemma h1_iff {r : Nat} (E : P1Bundle r) :
    bundleH1 E = 0 ↔ ∀ j : Fin r, -1 ≤ E.splits j := by
  rw [bundleH1, sum_eq, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h1_nonneg (E.splits j))]
  simp [h1_zero]

lemma gen_iff {r : Nat} (E : P1Bundle r) :
    bundleH1 (bundleTwist E (-1)) = 0 ↔ ∀ j : Fin r, 0 ≤ E.splits j := by
  rw [h1_iff]
  simp only [bundleTwist]
  constructor <;> intro h j <;> specialize h j <;> omega

lemma rational_split {p : Nat} (E : P1Bundle (p + 1))
    (h0 : bundleH0 E = 1) (h1 : bundleH1 E = 0) :
    ∃ i : Fin (p + 1), ∀ j : Fin (p + 1),
      E.splits j = if j = i then 0 else -1 := by
  classical
  have hlo := (h1_iff E).mp h1
  rw [bundleH0, sum_eq] at h0
  have hex : ∃ i : Fin (p + 1), lineH0 (E.splits i) ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz : (∑ i : Fin (p + 1), lineH0 (E.splits i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => hn i)
    omega
  obtain ⟨i, hi⟩ := hex
  have hub : lineH0 (E.splits i) ≤ ∑ j : Fin (p + 1), lineH0 (E.splits j) :=
    Finset.single_le_sum (fun j _ => h0_nonneg (E.splits j)) (Finset.mem_univ i)
  have hi1 : lineH0 (E.splits i) = 1 := by
    have := h0_nonneg (E.splits i)
    omega
  have herase := Finset.sum_erase_add (Finset.univ : Finset (Fin (p + 1)))
    (fun j => lineH0 (E.splits j)) (Finset.mem_univ i)
  have hz : (∑ j ∈ (Finset.univ : Finset (Fin (p + 1))).erase i, lineH0 (E.splits j)) = 0 := by
    omega
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h0_nonneg (E.splits j))).mp hz
  refine ⟨i, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl, h0_eq _ (hlo i)] at *
    omega
  · rw [if_neg hj]
    have hzero := hz' j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    rw [h0_eq _ (hlo j)] at hzero
    omega

end OMA.Aux_mo_358259

theorem OMA.solution : type_of% @OMA.S_mo_358259.main := by
  open OMA.S_mo_358259 OMA.Aux_mo_358259 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ E => rr E, ?_, ?_, ?_⟩
    · intro r E m
      refine ⟨det_twist E m, ?_⟩
      rw [rr, rr, det_twist]
      ring
    · intro r E E' h
      rw [rr, rr] at h
      omega
    · intro g p E0 Ed d h0 hd
      rw [degree_formula h0, degree_formula hd]
      ring
  · refine ⟨fun _ _ _ _ h => degree_formula h, ?_, ?_⟩
    · intro g p E0 R h hR
      have hd := degree_formula h
      push_cast at hR
      omega
    · intro g p d R E h hR
      rw [detLineBundle, det_line, degree_formula h]
      push_cast at hR
      omega
  · refine ⟨fun _ E => duality E, ?_, ?_⟩
    · intro g p d E h
      rw [detLineBundle, h0_line, h1_line, degree_formula h]
      unfold lineH0 lineH1 OMA.S_mo_358259.posPart
      constructor <;> intro hd <;> constructor <;> split <;> omega
    · intro g p d E h
      rw [detLineBundle, h0_line, det_line, degree_formula h]
      unfold lineH0 OMA.S_mo_358259.posPart
      split <;> omega
  · refine ⟨fun _ E => ⟨h1_iff E, gen_iff E⟩, ?_, ?_, ?_⟩
    · intro r E h
      have hpos := (gen_iff E).mp h
      have hh1 := (h1_iff E).mpr (fun j => by have := hpos j; omega)
      have hr := rr E
      unfold bundleChi at hr
      constructor
      · rw [detDeg, sum_eq]
        exact Finset.sum_nonneg (fun j _ => hpos j)
      · omega
    · intro g E h hz
      have hd := degree_formula h
      simp only [detDeg, finIntSum, zero_add] at hd
      omega
    · exact fun _ E => rational_split E
