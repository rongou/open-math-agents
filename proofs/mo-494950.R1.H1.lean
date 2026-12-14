import OMAReductions.R_mo_494950_R1

open Function Set MeasureTheory OMA.S_mo_494950
open scoped ENNReal MeasureTheory

namespace CubeSheet

/-- Assign the part in a new panel first, and give the remaining panels only
the uncovered portion. Thus sheets with overlapping panels are allowed. -/
private lemma fold_area (S : Set Plane) (g : Plane → Space) (h : Fold S g) :
    μH[2] (g '' S) ≤ μH[2] S := by
  classical
  obtain ⟨_,panels,hs,hp⟩ := h
  have cut (t : Finset (Set Plane)) (ht : t ⊆ panels) (A : Set Plane)
      (ha : A ⊆ ⋃ C ∈ t, C) : μH[2] (g '' A) ≤ μH[2] A := by
    induction t using Finset.induction_on generalizing A with
    | empty => have e : A = ∅ := by simpa using ha
               simp [e]
    | @insert C t hC ih =>
      have hC' := hp C (ht (Finset.mem_insert_self _ _))
      have lip : LipschitzOnWith 1 g (A ∩ C) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        simp [hC'.2.2 x hx.2 y hy.2]
      have left : μH[2] (g '' (A ∩ C)) ≤ μH[2] (A ∩ C) := by
        simpa using lip.hausdorffMeasure_image_le (show (0:ℝ) ≤ 2 by norm_num)
      have sub : A \ C ⊆ ⋃ D ∈ t, D := by
        intro x hx
        have hx' := ha hx.1
        simpa [hx.2] using hx'
      have right := ih (fun _ hy => ht (Finset.mem_insert_of_mem hy)) (A \ C) sub
      calc
        μH[2] (g '' A) ≤ μH[2] (g '' (A ∩ C)) + μH[2] (g '' (A \ C)) := by
          have eq : A ∩ C ∪ (A \ C) = A := by ext; simp only [mem_union,mem_inter_iff,mem_sdiff]; tauto
          simpa only [← image_union,eq] using (measure_union_le (μ := μH[2]) (g '' (A ∩ C)) (g '' (A \ C)))
        _ ≤ _ := (add_le_add left right).trans_eq (measure_inter_add_sdiff _ hC'.1.measurableSet)
  exact cut panels (fun _ h => h) S hs.le

private def square : Set Plane := WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin 2 => Ioo (0:ℝ) 1)

private lemma square_volume : volume square = 1 := by
  rw [square,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet,volume_pi_pi]
  simp [Real.volume_Ioo]

private def emb (p : Fin 3 × Bool) (x : Plane) : Space :=
  WithLp.toLp 2 (p.1.insertNth (if p.2 then (1:ℝ) else 0) (WithLp.ofLp x))

private lemma emb_iso (p : Fin 3 × Bool) : Isometry (emb p) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_succAbove _ p.1]
  simp [emb]

private lemma common (p : Fin 3 × Bool) {x : Plane} (hx : x ∈ square) :
    ∀ i, i ≠ p.1 → 0 < emb p x i ∧ emb p x i < 1 := by
  intro i hi
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  simpa [emb] using (mem_univ_pi.mp hx j)

private lemma disjoint_faces : Pairwise (Disjoint on fun p : Fin 3 × Bool => emb p '' square) := by
  intro p q h
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx,rfl⟩ ⟨z,hz,eq⟩
  have e := congrArg (fun w : Space => w p.1) eq
  by_cases axes : p.1 = q.1
  · have flags : p.2 ≠ q.2 := fun ee => h (Prod.ext axes ee)
    simp only [axes,emb,WithLp.ofLp_toLp,Fin.insertNth_apply_same] at e
    cases ep : p.2 <;> cases eqf : q.2 <;> simp_all
  · have v := common q hz p.1 axes
    rw [e] at v
    simp [emb] at v
    split at v <;> norm_num at v

private lemma on_surface (p : Fin 3 × Bool) : emb p '' square ⊆ surface := by
  rintro _ ⟨x,hx,rfl⟩
  constructor
  · intro i
    by_cases h : i = p.1
    · subst i
      simp [emb]
      split <;> norm_num
    · exact ⟨(common p hx i h).1.le,(common p hx i h).2.le⟩
  · exact ⟨p.1,by simp [emb]⟩

private lemma area_comparison (n : ℕ) (S : Set Plane) (g : Fin n → Plane → Space)
    (h : ∀ j, Fold S (g j)) (cov : ∀ y ∈ surface, ∃ j, ∃ x ∈ S, g j x=y) :
    6 * μH[2] square ≤ n * μH[2] S := by
  classical
  have meas : MeasurableSet square := (MeasurableSet.univ_pi fun _ : Fin 2 =>
    measurableSet_Ioo (a := (0:ℝ)) (b := 1)).preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have fm (p : Fin 3 × Bool) : MeasurableSet (emb p '' square) :=
    (emb_iso p).isClosedEmbedding.measurableEmbedding.measurableSet_image' meas
  have sub : (⋃ p, emb p '' square) ⊆ ⋃ j, g j '' S := by
    intro y hy
    obtain ⟨p,hp⟩ := mem_iUnion.mp hy
    obtain ⟨j,x,hx,eq⟩ := cov y (on_surface p hp)
    exact mem_iUnion.mpr ⟨j,x,hx,eq⟩
  have ineq := (measure_mono (μ := μH[2]) sub).trans (measure_iUnion_le _)
  rw [measure_iUnion disjoint_faces fm] at ineq
  simp only [tsum_fintype] at ineq
  have ff (p : Fin 3 × Bool) := (emb_iso p).hausdorffMeasure_image (Or.inl (show (0:ℝ) ≤ 2 by norm_num)) square
  simp_rw [ff] at ineq
  have endb := ineq.trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => fold_area S (g j) (h j)))
  simpa [nsmul_eq_mul] using endb

end CubeSheet

theorem OMA.solution : OMA.R_mo_494950_R1.H1 := by
  intro n hn a ha
  obtain ⟨S,compact,_,_,rfl,g,hg,cov⟩ := ha
  have ar := CubeSheet.area_comparison n S g hg cov
  have normalized : 6 * μHE[2] CubeSheet.square ≤ n * μHE[2] S := by
    simp only [Measure.euclideanHausdorffMeasure_def,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
    simpa only [Nat.cast_ofNat,mul_left_comm (6 : ℝ≥0∞),mul_left_comm (n : ℝ≥0∞)] using
      (mul_le_mul_right ar (Measure.addHaarScalarFactor (volume : Measure Plane) μH[(2 : ℕ)] : ℝ≥0∞))
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,CubeSheet.square_volume,mul_one] at normalized
  have realAr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) compact.measure_ne_top) normalized
  apply (div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)).mpr
  simpa [ENNReal.toReal_mul,mul_comm] using realAr
