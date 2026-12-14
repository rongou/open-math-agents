import OMAStatements.S_mo_334162
import Mathlib

open MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Function

namespace OMA.R_mo_334162_R1

open OMA.S_mo_334162

private noncomputable def atomicMass {X I : Type*} [Fintype I] (p : I → X)
    (w : I → ℝ≥0∞) (s : Set X) : ℝ≥0∞ := by
  classical
  exact ∑ i, if p i ∈ s then w i else 0

private def finiteLevel {d m : ℕ} (p : Fin m → Space d) (w : Fin m → ℝ≥0∞)
    (t : ℝ) : Set (Space d) :=
  {x | ∃ s : Finset (Fin m), ENNReal.ofReal t *
      volume (ball (0 : Space d) (s.sup fun i ↦ nndist x (p i) : ℝ≥0)) <
      ∑ i ∈ s, w i}

private def measureLevel {d : ℕ} (ν : Measure (Space d)) (t : ℝ) : Set (Space d) :=
  {x | ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal t * volume (ball x r) < ν (ball x r)}

/-- In each fixed dimension the centered maximal operator has a finite weak constant. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧ weakBound d C

/-- Uniform bounds for finite weighted point configurations in all sufficiently large dimensions. -/
def H2 : Prop :=
  ∃ (D : ℕ) (A : ℝ), 0 < A ∧ ∀ d : ℕ, 0 < d → D ≤ d →
    ∀ (m : ℕ) (p : Fin m → Space d) (w : Fin m → ℝ≥0∞), (∀ i, w i ≠ ⊤) →
    ∀ t : ℝ, 0 < t →
    volume (finiteLevel p w t) ≤ ENNReal.ofReal (A / t) * ∑ i, w i

theorem ball_volume_factor {d : ℕ} (hd : 0 < d) (x : Space d) (r : ℝ) :
    volume (ball x r) = (ENNReal.ofReal r) ^ d * volume (ball (0 : Space d) 1) := by
  let inst : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simp only [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]

theorem compact_witness {d : ℕ} (hd : 0 < d) (ν : Measure (Space d)) (t : ℝ)
    {x : Space d} (hx : x ∈ measureLevel ν t) :
    ∃ (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      ∀ y ∈ ball x δ, ball x r ⊆ ball y (r + δ) ∧
        ENNReal.ofReal t * volume (ball y (r + δ)) < ν (ball x r) := by
  obtain ⟨r, hr, hw⟩ := hx
  let g (s : ℝ) := ENNReal.ofReal t * ((ENNReal.ofReal s) ^ d * volume (ball (0 : Space d) 1))
  have hg (y : Space d) (s : ℝ) : g s = ENNReal.ofReal t * volume (ball y s) := by
    rw [ball_volume_factor hd y s]
  have hfinite : volume (ball (0 : Space d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hc : Continuous g := (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    ((ENNReal.continuous_mul_const hfinite).comp
      ((ENNReal.continuous_pow d).comp ENNReal.continuous_ofReal))
  have hopen : IsOpen {s : ℝ | g s < ν (ball x r)} := isOpen_lt hc continuous_const
  have hmem : r ∈ {s : ℝ | g s < ν (ball x r)} := by rwa [Set.mem_ofPred_eq, hg x r]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hmem
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε' : r + δ ∈ ball r ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    dsimp [δ]
    linarith
  refine ⟨r, δ, hr, hδ, fun y hy ↦ ⟨?_, ?_⟩⟩
  · intro z hz
    exact mem_ball.mpr ((dist_triangle z x y).trans_lt
      (add_lt_add (mem_ball.mp hz) (by rwa [dist_comm])))
  · have h := hball hε'
    rwa [Set.mem_ofPred_eq, hg y (r + δ)] at h

theorem isOpen_measureLevel {d : ℕ} (hd : 0 < d) (ν : Measure (Space d)) (t : ℝ) :
    IsOpen (measureLevel ν t) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨r, δ, hr, hδ, hw⟩ := compact_witness hd ν t hx
  refine ⟨δ, hδ, fun y hy ↦ ⟨r + δ, add_pos hr hδ, ?_⟩⟩
  exact (hw y hy).2.trans_le (measure_mono (hw y hy).1)

theorem density_measure_apply {d : ℕ} {f : Space d → ℝ} (hf : Integrable f volume)
    {s : Set (Space d)} (hs : MeasurableSet s) :
    volume.withDensity (fun x ↦ ENNReal.ofReal |f x|) s =
      ENNReal.ofReal (∫ x in s, |f x|) := by
  rw [withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn
    (Filter.Eventually.of_forall fun x ↦ abs_nonneg (f x))).symm

theorem measureLevel_density {d : ℕ} {f : Space d → ℝ} (hf : Integrable f volume)
    {t : ℝ} (ht : 0 < t) :
    measureLevel (volume.withDensity fun x ↦ ENNReal.ofReal |f x|) t = superlevel f t := by
  ext x
  change (∃ r, 0 < r ∧ ENNReal.ofReal t * volume (ball x r) <
    volume.withDensity (fun y ↦ ENNReal.ofReal |f y|) (ball x r)) ↔ _
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  have hv := ENNReal.ofReal_mul (q := (volume (ball x r)).toReal) ht.le
  rw [ENNReal.ofReal_toReal (measure_ball_lt_top.ne : volume (ball x r) ≠ ⊤)] at hv
  rw [density_measure_apply hf measurableSet_ball, ← hv,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]

private theorem collapse_cells {X I : Type*} [MeasurableSpace X] [Inhabited X] [Fintype I]
    [DecidableEq I]
    (ν : Measure X) [IsFiniteMeasure ν] (B : I → Set X) (hB : ∀ i, MeasurableSet (B i)) :
    ∃ (p : (I → Bool) → X) (w : (I → Bool) → ℝ≥0∞), (∀ b, w b ≠ ⊤) ∧
      (∑ b, w b) = ν univ ∧ ∀ i, atomicMass p w (B i) = ν (B i) := by
  classical
  let C (b : I → Bool) := ⋂ i, if b i then B i else (B i)ᶜ
  let name (x : X) (i : I) := decide (x ∈ B i)
  have hmem (x : X) (b : I → Bool) : x ∈ C b ↔ name x = b := by
    simp only [C, Set.mem_iInter, funext_iff]
    apply forall_congr'
    intro i
    cases b i <;> simp [name]
  have hcv : (⋃ b, C b) = univ := by
    ext x
    simp only [Set.mem_iUnion, hmem, Set.mem_univ, iff_true]
    exact ⟨name x, rfl⟩
  have hcm (b : I → Bool) : MeasurableSet (C b) :=
    MeasurableSet.iInter fun i ↦ by
      cases b i <;> simp [hB i, (hB i).compl]
  have hdis : Pairwise (Disjoint on C) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun x hxa hxb ↦ hab ((hmem x a).mp hxa |>.symm.trans
      ((hmem x b).mp hxb))
  let p (b : I → Bool) := if h : (C b).Nonempty then h.choose else default
  let w (b : I → Bool) := ν (C b)
  refine ⟨p, w, fun b ↦ measure_ne_top ν (C b), ?_, fun i ↦ ?_⟩
  · simpa only [w, tsum_fintype, hcv] using (measure_iUnion hdis hcm).symm
  · let Ci (b : I → Bool) := if b i then C b else ∅
    have hci : (⋃ b, Ci b) = B i := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨b, hb⟩
        cases h : b i <;> simp [Ci, h] at hb
        have he := congrFun ((hmem x b).1 hb) i
        simpa [name, h] using he
      · intro hx
        exact ⟨name x, by simpa [Ci, name, hx] using (hmem x (name x)).2 rfl⟩
    have hs (b : I → Bool) : Ci b ⊆ C b := by
      cases h : b i <;> simp [Ci, h]
    have hCim (b : I → Bool) : MeasurableSet (Ci b) := by
      cases h : b i <;> simp [Ci, h, hcm b]
    have hhdis : Pairwise (Disjoint on Ci) := fun a b hab ↦ (hdis hab).mono (hs a) (hs b)
    calc
      _ = ∑ b, ν (Ci b) := by
        unfold atomicMass
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : (C b).Nonempty
        · have hp : p b ∈ C b := by simpa [p, hb] using hb.choose_spec
          have he := congrFun ((hmem (p b) b).1 hp) i
          cases h : b i <;> simp [name, h] at he <;> simp [Ci, w, h, he]
        · have he : C b = ∅ := Set.not_nonempty_iff_eq_empty.mp hb
          have hz : Ci b = ∅ := by
            cases h : b i <;> simp [Ci, h, he]
          simp [w, he, hz]
      _ = _ := by simpa only [tsum_fintype, hci] using (measure_iUnion hhdis hCim).symm

private theorem atom_test_of_witness {d m : ℕ} (hd : 0 < d)
    {p : Fin m → Space d} {w : Fin m → ℝ≥0∞} {x : Space d} {r t : ℝ}
    (hr : 0 < r) (hw : ENNReal.ofReal t * volume (ball x r) < atomicMass p w (ball x r)) :
    x ∈ finiteLevel p w t := by
  classical
  let s := Finset.univ.filter fun i ↦ p i ∈ ball x r
  have hsup : (s.sup fun i ↦ nndist x (p i)) ≤ r.toNNReal := by
    apply Finset.sup_le
    intro i hi
    have h : dist x (p i) < r := by
      rw [dist_comm]
      exact mem_ball.mp (Finset.mem_filter.mp hi).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.le]
    exact h.le
  have hs : (∑ i ∈ s, w i) = atomicMass p w (ball x r) := by
    rw [atomicMass, ← Finset.sum_filter]
  refine ⟨s, ?_⟩
  rw [hs]
  refine lt_of_le_of_lt ?_ hw
  rw [ball_volume_factor hd x r, ball_volume_factor hd (0 : Space d)]
  have hdist : ((s.sup fun i ↦ nndist x (p i) : ℝ≥0) : ℝ) ≤ r := by
    simpa [Real.coe_toNNReal _ hr.le] using NNReal.coe_le_coe.mpr hsup
  gcongr

private theorem weakBound_from_atoms {D d : ℕ} {A : ℝ} (hd : 0 < d) (hDd : D ≤ d)
    (h : ∀ n : ℕ, 0 < n → D ≤ n →
      ∀ (m : ℕ) (p : Fin m → Space n) (w : Fin m → ℝ≥0∞), (∀ i, w i ≠ ⊤) →
      ∀ t : ℝ, 0 < t →
      volume (finiteLevel p w t) ≤ ENNReal.ofReal (A / t) * ∑ i, w i)
    (hA : 0 < A) : weakBound d A := by
  classical
  intro f hf t ht
  let ν := volume.withDensity fun x ↦ ENNReal.ofReal |f x|
  have hmass : ν univ = ENNReal.ofReal (∫ x, |f x|) := by
    simpa [ν] using density_measure_apply hf MeasurableSet.univ
  let inst : IsFiniteMeasure ν := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  rw [← measureLevel_density hf ht, ENNReal.ofReal_mul (div_nonneg hA.le ht.le), ← hmass]
  change volume (measureLevel ν t) ≤ _
  rw [(isOpen_measureLevel hd ν t).measure_eq_iSup_isCompact volume]
  refine iSup_le fun K ↦ iSup_le fun hsub ↦ iSup_le fun hK ↦ ?_
  choose r δ hr hδ hw using fun x : K ↦ compact_witness hd ν t (hsub x.property)
  have hU : K ⊆ ⋃ x : K, ball x.1 (δ x) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ ⟨x, hx⟩)⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (δ x))
    (fun _ ↦ isOpen_ball) hU
  let B (i : T) := ball i.1.1 (r i.1)
  obtain ⟨p, w, hfin, hwTot, hwB⟩ := collapse_cells ν B (fun _ ↦ measurableSet_ball)
  let m := Fintype.card (T → Bool)
  let e : (T → Bool) ≃ Fin m := Fintype.equivFin _
  let p' (i : Fin m) := p (e.symm i)
  let w' (i : Fin m) := w (e.symm i)
  have hSum : (∑ i, w' i) = ν univ := (Fintype.sum_equiv e.symm w' w (fun _ ↦ rfl)).trans hwTot
  have hCover : K ⊆ finiteLevel p' w' t := by
    intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hy)
    obtain ⟨hxT, hyx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hSubset, hgt⟩ := hw x y hyx
    apply atom_test_of_witness hd (add_pos (hr x) (hδ x))
    refine hgt.trans_le ?_
    rw [← hwB ⟨x, hxT⟩]
    calc
      _ = atomicMass p' w' (B ⟨x, hxT⟩) := by
        unfold atomicMass
        symm
        exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
      _ ≤ _ := by
        unfold atomicMass
        exact Finset.sum_le_sum fun i _ ↦ by
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact False.elim (h2 (hSubset h1))
          · exact bot_le
          · exact le_rfl
  exact (measure_mono hCover).trans (h d hd hDd m p' w' (fun i ↦ hfin (e.symm i)) t ht
    |>.trans_eq (by rw [hSum]))

theorem weakBound_mono {d : ℕ} {A B : ℝ} (h : A ≤ B) (hA : weakBound d A) :
    weakBound d B := by
  intro f hf t ht
  refine (hA f hf t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h ht.le)
    (integral_nonneg fun x ↦ abs_nonneg (f x))

theorem main : H1 → H2 → type_of% @OMA.S_mo_334162.main := by
  intro h₁ h₂
  obtain ⟨D, A, hA, hAtoms⟩ := h₂
  have hb (d : ℕ) : ∃ B : ℝ, 0 < B ∧ (0 < d → weakBound d B) := by
    by_cases hd : 0 < d
    · obtain ⟨B, hB, hw⟩ := h₁ d hd
      exact ⟨B, hB, fun _ ↦ hw⟩
    · exact ⟨1, one_pos, fun h ↦ False.elim (hd h)⟩
  choose B hB hwB using hb
  let C := A + ∑ d ∈ Finset.range D, B d
  have hs : 0 ≤ ∑ d ∈ Finset.range D, B d := Finset.sum_nonneg fun d _ ↦ (hB d).le
  have hC : 0 < C := add_pos_of_pos_of_nonneg hA hs
  have hW (d : ℕ) (hd : 0 < d) : weakBound d C := by
    by_cases hDd : D ≤ d
    · exact weakBound_mono (le_add_of_nonneg_right hs) (weakBound_from_atoms hd hDd hAtoms hA)
    · have hmem : d ∈ Finset.range D := Finset.mem_range.mpr (by omega)
      have hsum : B d ≤ ∑ i ∈ Finset.range D, B i :=
        Finset.single_le_sum (fun i _ ↦ (hB i).le) hmem
      exact weakBound_mono (hsum.trans (le_add_of_nonneg_left hA.le)) (hwB d hd)
  exact ⟨⟨C, hC, hW⟩, ⟨C, hC, 0, fun d hd ↦ by simpa using hW d hd⟩⟩

end OMA.R_mo_334162_R1
