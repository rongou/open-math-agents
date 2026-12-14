import OMAStatements.S_mo_168798

/-!
# Equal sections and the signed Cramer coefficient

Write the replacement column in the original basis and retain its i-th
coordinate k. A section at height h is translated along the other columns
by h/k times the difference between the straight and oblique columns.
When k vanishes, both boxes lie in a single hyperplane and have zero ambient
volume. Fubini gives the shear equality from the measures of the sections.
The determinant retains the orientation, and Lagrange interpolation
identifies each entry of the inverse. In the separate pyramid example,
the section at height t has volume t^n on the unit interval.
-/

open scoped BigOperators Classical ENNReal
open Set MeasureTheory MeasureTheory.Measure Matrix
noncomputable section
open OMA.S_mo_168798
namespace Cavalieri

def replace {m : ℕ} (i : Fin m) (w : Vec m) : Matrix (Fin m) (Fin m) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ).updateCol i w

theorem compact_box {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : IsCompact (box A) :=
  isCompact_Icc.image A.toLin'.continuous_of_finiteDimensional

theorem measure_split {n : ℕ} (i : Fin (n+1)) (S : Set (Vec (n+1))) :
    volume (splitAt i '' S) = volume S := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have he : splitAt i '' S = (splitAt i).symm ⁻¹' S := by
    ext y
    exact (splitAt i).toEquiv.image_eq_preimage_symm S ▸ Iff.rfl
  rw [he]
  exact h.measure_preimage_equiv S

theorem by_sections {n : ℕ} (i : Fin (n+1)) {S T : Set (Vec (n+1))}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (slices : ∀ᵐ h : ℝ ∂volume, volume (sectionAt i S h) = volume (sectionAt i T h)) :
    volume S = volume T := by
  rw [← measure_split i S,← measure_split i T]
  change (volume.prod volume) _ = (volume.prod volume) _
  rw [Measure.prod_apply ((splitAt i).measurableSet_image.mpr hS),
      Measure.prod_apply ((splitAt i).measurableSet_image.mpr hT)]
  exact lintegral_congr_ae slices

theorem replace_apply {m : ℕ} (i : Fin m) (w x : Vec m) (k : Fin m) :
    (replace i w *ᵥ x) k = w k * x i + (if k=i then 0 else x k) := by
  classical
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [replace, Matrix.updateCol_self]
  have he : ∀ j ∈ Finset.univ.erase i, (1 : Matrix (Fin m) (Fin m) ℝ).updateCol i w k j * x j =
      (if k=j then x j else 0) := by
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [Matrix.updateCol_ne hji,Matrix.one_apply]
    split <;> simp_all
  rw [Finset.sum_congr rfl he]
  by_cases hk : k=i <;> simp [hk, add_comm]

theorem split_witness {n : ℕ} (i : Fin (n+1)) (w : Vec (n+1)) (h : ℝ) (z : Vec n) :
    z ∈ sectionAt i (box (replace i w)) h ↔
      ∃ x ∈ Icc (0 : Vec (n+1)) 1, w i * x i = h ∧
        ∀ j : Fin n, w (i.succAbove j)*x i+x (i.succAbove j) = z j := by
  change (h,z) ∈ splitAt i '' ((replace i w).toLin' '' Icc 0 1) ↔ _
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    have hh := congrArg Prod.fst he
    have hz := congrArg Prod.snd he
    refine ⟨x,hx,?_,?_⟩
    · change (replace i w *ᵥ x) i = h at hh
      simpa [replace_apply] using hh
    · intro j
      have hj := congrFun hz j
      change (replace i w *ᵥ x) (i.succAbove j) = z j at hj
      simpa [replace_apply,i.succAbove_ne j] using hj
  · rintro ⟨x,hx,hh,hz⟩
    refine ⟨_,⟨x,hx,rfl⟩,Prod.ext ?_ (funext fun j => ?_)⟩
    · change (replace i w *ᵥ x) i = h
      simpa [replace_apply] using hh
    · change (replace i w *ᵥ x) (i.succAbove j) = z j
      simpa [replace_apply,i.succAbove_ne j] using hz j

def shift {n : ℕ} (i : Fin (n+1)) (w v : Vec (n+1)) (h : ℝ) : Vec n :=
  fun j => (v (i.succAbove j)-w (i.succAbove j)) * (h/w i)

theorem slices_translate {n : ℕ} (i : Fin (n+1)) (w v : Vec (n+1)) (base : v i = w i)
    (h : ℝ) (regular : w i ≠ 0 ∨ h ≠ 0) :
    sectionAt i (box (replace i w)) h =
      (fun z => shift i w v h + z) ⁻¹' sectionAt i (box (replace i v)) h := by
  have ratio (x : Vec (n+1)) (hx : w i*x i=h) : h/w i=x i := by
    have hn : w i ≠ 0 := by
      rcases regular with a|a
      · exact a
      · intro hw
        exact a (by simpa [hw] using hx.symm)
    exact (div_eq_iff hn).mpr (by simpa [mul_comm] using hx.symm)
  ext z
  change z ∈ sectionAt i (box (replace i w)) h ↔ shift i w v h+z ∈ sectionAt i (box (replace i v)) h
  rw [split_witness,split_witness]
  constructor
  · rintro ⟨x,hx,height,hz⟩
    refine ⟨x,hx,by simpa [base] using height,?_⟩
    intro j
    change _ = (v _-w _)*(h/w i)+z j
    rw [ratio x height,← hz j]
    ring
  · rintro ⟨x,hx,height,hz⟩
    rw [base] at height
    refine ⟨x,hx,height,?_⟩
    intro j
    have he := hz j
    change _ = (v _-w _)*(h/w i)+z j at he
    rw [ratio x height] at he
    linarith only [he]

theorem shear_volume {n : ℕ} (i : Fin (n+1)) (w v : Vec (n+1)) (h : v i=w i) :
    volume (box (replace i w)) = volume (box (replace i v)) := by
  apply by_sections i (compact_box _).measurableSet (compact_box _).measurableSet
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 from volume.ae_ne 0] with t ht
  rw [slices_translate i w v h t (Or.inr ht)]
  exact measure_preimage_add _ _ _

theorem raw_volume {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    volume (box A) = ENNReal.ofReal |A.det| := by
  rw [box,addHaar_image_linearMap,LinearMap.det_toLin',Real.volume_Icc_pi]
  simp

theorem box_comp {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    box (A*B) = A.toLin' '' box B := by
  rw [box,box,image_image]
  congr 1
  funext x
  exact (Matrix.mulVec_mulVec x A B).symm

theorem shear_cramer_volume {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (x : Vec (n+1)) :
    volume (box (A.updateCol i (A *ᵥ x))) = ENNReal.ofReal |x i| * volume (box A) := by
  let straight : Vec (n+1) := Pi.single i (x i)
  have hv := shear_volume i x straight (by simp [straight])
  have rep : A.updateCol i (A *ᵥ x) = A * replace i x := by simp [replace,Matrix.mul_updateCol]
  have hdet : (replace i straight).det = x i := by
    rw [replace,←Matrix.cramer_apply]
    simp [straight]
  rw [rep,box_comp,addHaar_image_linearMap,LinearMap.det_toLin',hv,raw_volume,hdet,raw_volume,mul_comm]

theorem replace_diff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (b c x : Vec m) :
    A.updateCol i c *ᵥ x = x i • (c-b)+(A.updateCol i b *ᵥ x) := by
  funext k
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),← Finset.sum_erase_add _ (fun j => A.updateCol i b k j*x j) (Finset.mem_univ i)]
  have he : ∀ j ∈ Finset.univ.erase i, A.updateCol i c k j*x j = A.updateCol i b k j*x j := by
    intro j hj
    simp [Matrix.updateCol_ne (Finset.mem_erase.mp hj).1]
  rw [Finset.sum_congr rfl he,Matrix.updateCol_self,Matrix.updateCol_self]
  ring

theorem solved {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0) (b : Vec m) :
    A *ᵥ (A⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]

theorem heights {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (i : Fin m) (b x : Vec m) :
    height A i (A.updateCol i b *ᵥ x) = height A i b * x i := by
  have rep : A.updateCol i b = A * replace i (A⁻¹ *ᵥ b) := by simp [replace,Matrix.mul_updateCol,solved A hA]
  rw [height,rep,←Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]
  simp [replace_apply,height]

theorem face_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (i : Fin m) (b y : Vec m) (h : ℝ) :
    y ∈ face A i b h ↔ ∃ x ∈ Icc (0 : Vec m) 1, height A i b*x i=h ∧ A.updateCol i b *ᵥ x=y := by
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hh⟩
    exact ⟨x,hx,(heights A hA i b x).symm.trans hh,rfl⟩
  · rintro ⟨x,hx,hh,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(heights A hA i b x).trans hh⟩

theorem physical_slices {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (i : Fin m) (b c : Vec m) (level : height A i c = height A i b) (h : ℝ)
    (regular : height A i b ≠ 0 ∨ h ≠ 0) :
    face A i b h = (fun y => (h/height A i b) • (c-b)+y) ⁻¹' face A i c h := by
  have rat (x : Vec m) (hh : height A i b*x i=h) : h/height A i b=x i := by
    have hn : height A i b ≠ 0 := regular.elim id (fun a => fun hz => a (by simpa [hz] using hh.symm))
    exact (div_eq_iff hn).mpr (by simpa [mul_comm] using hh.symm)
  ext y
  change y ∈ face A i b h ↔ _+y ∈ face A i c h
  rw [face_iff A hA,face_iff A hA]
  constructor
  · rintro ⟨x,hx,hh,rfl⟩
    exact ⟨x,hx,by simpa [level] using hh,by rw [rat x hh,replace_diff A i b c x]⟩
  · rintro ⟨x,hx,hh,hy⟩
    rw [level] at hh
    rw [rat x hh,replace_diff A i b c x] at hy
    exact ⟨x,hx,hh,add_left_cancel hy⟩

theorem powers_det {m : ℕ} (a : Vec m) (ha : Function.Injective a) : (powers a).det ≠ 0 := by
  simpa [powers] using Matrix.det_vandermonde_ne_zero_iff.mpr ha

theorem lagrange_inverse {n : ℕ} (a : Vec (n+1)) (ha : Function.Injective a) :
    (powers a)⁻¹ = lagrangeRows a := by
  have he : lagrangeRows a * powers a = 1 := by
    ext i j
    let L := Lagrange.basis Finset.univ a i
    have hd : L.natDegree < n+1 := by
      simp [L,Lagrange.natDegree_basis ha.injOn (Finset.mem_univ i)]
    change (∑ k : Fin (n+1), L.coeff k.val * a j ^ k.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun k => L.coeff k * a j ^ k),←Polynomial.eval_eq_sum_range' hd]
    by_cases hij : i=j
    · subst j
      simp [L,Lagrange.eval_basis_self ha.injOn]
    · simp [L,Lagrange.eval_basis_of_ne hij (Finset.mem_univ j),hij]
  calc
    (powers a)⁻¹ = 1*(powers a)⁻¹ := by simp
    _ = (lagrangeRows a * powers a)*(powers a)⁻¹ := by rw [he]
    _ = lagrangeRows a := Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr (powers_det a ha))

theorem signed_cramer {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (i : Fin m) (b : Vec m) : height A i b = (A.updateCol i b).det/A.det := by
  have he := congrFun (A.det_smul_inv_mulVec_eq_cramer b (isUnit_iff_ne_zero.mpr hA)) i
  rw [eq_div_iff hA]
  simpa [height,Matrix.cramer_apply,mul_comm] using he

theorem unique_solution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (b x : Vec m) : A *ᵥ x = b ↔ x = A⁻¹ *ᵥ b := by
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]
  · rintro rfl
    exact solved _ hA _

theorem straight_height {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (i : Fin m) (k : ℝ) : height A i (k • A.col i) = k := by
  have he : (k • A.col i) = A *ᵥ (Pi.single i k : Vec m) := by
    ext j
    simp [Matrix.mulVec_single,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,height,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec,Pi.single_eq_same]

theorem pyramid_closed (n : ℕ) : IsClosed (pyramid n) := by
  have he : pyramid n = Prod.fst ⁻¹' Icc 0 1 ∩
      (⋂ j : Fin n, {y : ℝ × Vec n | 0 ≤ y.2 j} ∩ {y | y.2 j ≤ y.1}) := by
    ext y
    simp [pyramid,Set.mem_Icc,Pi.le_def,forall_and]
  rw [he]
  refine (isClosed_Icc.preimage continuous_fst).inter (isClosed_iInter fun j => ?_)
  exact (isClosed_le continuous_const ((continuous_apply j).comp continuous_snd)).inter
    (isClosed_le ((continuous_apply j).comp continuous_snd) continuous_fst)

theorem pyramid_volume (n : ℕ) : volume (pyramid n) = ENNReal.ofReal (1/((n:ℝ)+1)) := by
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (pyramid_closed n).measurableSet]
  have hf (t : ℝ) : volume (Prod.mk t ⁻¹' pyramid n) =
      (Set.Icc 0 1).indicator (fun h : ℝ => ENNReal.ofReal (h^n)) t := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · have he : Prod.mk t ⁻¹' pyramid n = Icc (0 : Vec n) (fun _ => t) := by
        ext z
        change (t ∈ Icc 0 1 ∧ z ∈ Icc 0 (fun _ => t)) ↔ _
        simp only [ht,true_and]
      rw [he,Real.volume_Icc_pi,Set.indicator_of_mem ht]
      simp [ENNReal.ofReal_pow ht.1]
    · have he : Prod.mk t ⁻¹' pyramid n = ∅ := by
        ext z
        change (t ∈ Icc 0 1 ∧ z ∈ Icc 0 (fun _ => t)) ↔ False
        simp only [ht,false_and]
      simp [he,ht]
  simp_rw [hf]
  rw [lintegral_indicator measurableSet_Icc]
  have hi : IntegrableOn (fun t : ℝ => t^n) (Icc 0 1) := (continuous_id.pow n).continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun t => t^n) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (0:ℝ) 1) measurableSet_Icc] with t ht
    exact pow_nonneg ht.1 n
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp

end Cavalieri

open Cavalieri

theorem OMA.solution : type_of% @OMA.S_mo_168798.main := by
  refine ⟨fun _ i _ _ hS hT h => by_sections i hS hT h,?_,pyramid_volume⟩
  intro n a ha
  dsimp only
  have hA := powers_det a ha
  refine ⟨by simp [powers,Matrix.det_vandermonde],lagrange_inverse a ha,?_⟩
  intro b
  refine ⟨unique_solution _ hA b,?_⟩
  intro i
  refine ⟨signed_cramer _ hA i b,?_,?_⟩
  · simpa only [solved _ hA b,height] using shear_cramer_volume (powers a) i ((powers a)⁻¹ *ᵥ b)
  · intro h hreg
    exact physical_slices _ hA i b _ (straight_height _ hA i _) h hreg
