import OMAReductions.R_arxiv_1905_08210_R1
import Mathlib

namespace SidPart1
open MeasureTheory OMA.S_arxiv_1905_08210
open scoped Classical

private lemma volume_unitInterval_univ : (volume (Set.univ : Set unitInterval)) = 1 := by
  change Measure.comap (Subtype.val : unitInterval → ℝ) volume Set.univ = 1
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  simp [Real.volume_Icc]

private lemma isProb_unitInterval : IsProbabilityMeasure (volume : Measure unitInterval) :=
  ⟨volume_unitInterval_univ⟩

private lemma mp_pair {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    MeasurePreserving (fun x : Fin n → unitInterval => (x i, x j))
      (volume : Measure (Fin n → unitInterval))
      (volume : Measure (unitInterval × unitInterval)) := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  let ι : Fin 2 → Fin n := ![i, j]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
    · exact absurd hab hne
    · exact absurd hab.symm hne
  let p : Fin n → Prop := fun k => ∃ a, ι a = k
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ => (volume : Measure unitInterval)) p
  have h2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {k // p k} => (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : {k // ¬ p k} => (volume : Measure unitInterval)))
      (Measure.pi fun _ : {k // p k} => (volume : Measure unitInterval)) :=
    measurePreserving_fst
  let eι : Fin 2 ≃ {k // p k} :=
    Equiv.ofBijective (fun a => ⟨ι a, ⟨a, rfl⟩⟩)
      ⟨fun a b h => hι (Subtype.ext_iff.mp h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  have h3 := measurePreserving_piCongrLeft (fun _ => (volume : Measure unitInterval)) eι.symm
  have hmp_proj : MeasurePreserving (fun (x : Fin n → unitInterval) (a : Fin 2) => x (ι a))
      (volume : Measure (Fin n → unitInterval))
      (volume : Measure (Fin 2 → unitInterval)) := by
    convert (h3.comp h2).comp h1 using 1
    all_goals try rfl
    funext x a
    simp [eι, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rfl
  convert (MeasureTheory.volume_preserving_finTwoArrow unitInterval).comp hmp_proj using 1
  funext x
  rfl

private def cell (N : ℕ) (i : Fin N) : Set unitInterval :=
  if i.1 + 1 = N then
    (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Ici ((i.1 : ℝ) / N)
  else
    (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Ico ((i.1 : ℝ) / N) (((i.1 + 1 : ℕ) : ℝ) / N)

private lemma measurableSet_cell (N : ℕ) (i : Fin N) : MeasurableSet (cell N i) := by
  unfold cell
  split_ifs
  · exact measurableSet_Ici.preimage measurable_subtype_coe
  · exact measurableSet_Ico.preimage measurable_subtype_coe

private lemma cell_bounds {N : ℕ} (hN : 1 ≤ N) {i : Fin N} {x : unitInterval} (hx : x ∈ cell N i) :
    (i.1 : ℝ) / N ≤ (x : ℝ) ∧ (x : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / N := by
  unfold cell at hx
  split_ifs at hx with hlast
  · refine ⟨hx, ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [hlast, div_self hNpos.ne']
    exact x.2.2
  · exact ⟨hx.1, hx.2.le⟩

private lemma cell_dist_le {N : ℕ} (hN : 1 ≤ N) {i : Fin N} {x y : unitInterval}
    (hx : x ∈ cell N i) (hy : y ∈ cell N i) : dist x y ≤ (N : ℝ)⁻¹ := by
  rcases cell_bounds hN hx with ⟨hx1, hx2⟩
  rcases cell_bounds hN hy with ⟨hy1, hy2⟩
  change |(x : ℝ) - (y : ℝ)| ≤ (N : ℝ)⁻¹
  have hdiff : ((i.1 + 1 : ℕ) : ℝ) / N - (i.1 : ℝ) / N = (N : ℝ)⁻¹ := by
    push_cast
    rw [← sub_div, add_sub_cancel_left, one_div]
  rw [abs_le]
  constructor <;> linarith

private lemma disjoint_cell_of_lt (N : ℕ) {i j : Fin N} (hlt : i.1 < j.1) :
    Disjoint (cell N i) (cell N j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi_not_last : i.1 + 1 ≠ N := by omega
  unfold cell at hxi hxj
  rw [if_neg hi_not_last] at hxi
  have hj_low : (j.1 : ℝ) / N ≤ (x : ℝ) := by
    split_ifs at hxj
    · exact hxj
    · exact hxj.1
  have hij_le : ((i.1 + 1 : ℕ) : ℝ) / N ≤ (j.1 : ℝ) / N := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    exact_mod_cast (show i.1 + 1 ≤ j.1 by omega)
  linarith [hxi.2]

private lemma disjoint_cell (N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    Disjoint (cell N i) (cell N j) := by
  rcases lt_trichotomy i.1 j.1 with h1 | h2 | h3
  · exact disjoint_cell_of_lt N h1
  · exact absurd (Fin.ext h2) hij
  · exact (disjoint_cell_of_lt N h3).symm

private noncomputable def cellIdx (N : ℕ) (hN : 1 ≤ N) (x : unitInterval) : Fin N :=
  ⟨min ⌊(x : ℝ) * N⌋₊ (N - 1), by omega⟩

private lemma mem_cell_cellIdx (N : ℕ) (hN : 1 ≤ N) (x : unitInterval) :
    x ∈ cell N (cellIdx N hN x) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hxN_nn : 0 ≤ (x : ℝ) * N := mul_nonneg x.2.1 hNpos.le
  unfold cell cellIdx
  dsimp only
  split_ifs with hlast
  · change ((min ⌊(x : ℝ) * N⌋₊ (N - 1) : ℕ) : ℝ) / N ≤ (x : ℝ)
    have hmin_eq : min ⌊(x : ℝ) * N⌋₊ (N - 1) = N - 1 := by omega
    have hge : N - 1 ≤ ⌊(x : ℝ) * N⌋₊ := by omega
    rw [hmin_eq, div_le_iff₀ hNpos]
    exact (show ((N - 1 : ℕ) : ℝ) ≤ (⌊(x : ℝ) * N⌋₊ : ℝ) by exact_mod_cast hge).trans
      (Nat.floor_le hxN_nn)
  · change ((min ⌊(x : ℝ) * N⌋₊ (N - 1) : ℕ) : ℝ) / N ≤ (x : ℝ) ∧
      (x : ℝ) < ((min ⌊(x : ℝ) * N⌋₊ (N - 1) + 1 : ℕ) : ℝ) / N
    have hlt_N1 : ⌊(x : ℝ) * N⌋₊ < N - 1 := by omega
    have hmin_eq : min ⌊(x : ℝ) * N⌋₊ (N - 1) = ⌊(x : ℝ) * N⌋₊ := min_eq_left hlt_N1.le
    rw [hmin_eq, div_le_iff₀ hNpos, lt_div_iff₀ hNpos]
    exact ⟨Nat.floor_le hxN_nn, by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((x : ℝ) * N)⟩

private lemma mem_cell_iff (N : ℕ) (hN : 1 ≤ N) (x : unitInterval) (i : Fin N) :
    x ∈ cell N i ↔ cellIdx N hN x = i := by
  constructor
  · intro hx
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_cell N hne) (mem_cell_cellIdx N hN x) hx
  · rintro rfl
    exact mem_cell_cellIdx N hN x

private lemma measurable_cellIdx (N : ℕ) (hN : 1 ≤ N) : Measurable (cellIdx N hN) := by
  refine measurable_to_countable' fun i => ?_
  have heq : cellIdx N hN ⁻¹' {i} = cell N i := by
    ext x; simp [mem_cell_iff N hN x i]
  rw [heq]
  exact measurableSet_cell N i

private lemma volume_cell (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    volume (cell N i) = ENNReal.ofReal ((N : ℝ)⁻¹) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  change Measure.comap (Subtype.val : unitInterval → ℝ) volume (cell N i) = _
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ (measurableSet_cell N i)]
  unfold cell
  split_ifs with hlast
  · have himg : Subtype.val '' ((Subtype.val : unitInterval → ℝ) ⁻¹' Set.Ici ((i.1 : ℝ) / N)) =
        Set.Icc ((i.1 : ℝ) / N) 1 := by
      have hi_nn : 0 ≤ (i.1 : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
      ext y
      constructor
      · rintro ⟨⟨_, _, hx1⟩, hxmem, rfl⟩
        exact ⟨hxmem, hx1⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨⟨y, hi_nn.trans hy1, hy2⟩, hy1, rfl⟩
    rw [himg, Real.volume_Icc]
    congr 1
    have hi_eq : (i.1 : ℝ) = (N : ℝ) - 1 := by
      have : (i.1 : ℝ) + 1 = N := by exact_mod_cast hlast
      linarith
    rw [hi_eq]
    field_simp
    ring
  · have himg : Subtype.val '' ((Subtype.val : unitInterval → ℝ) ⁻¹'
        Set.Ico ((i.1 : ℝ) / N) (((i.1 + 1 : ℕ) : ℝ) / N)) =
        Set.Ico ((i.1 : ℝ) / N) (((i.1 + 1 : ℕ) : ℝ) / N) := by
      have hi_nn : 0 ≤ (i.1 : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
      have hi_le1 : ((i.1 + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hNpos]
        exact_mod_cast (show i.1 + 1 ≤ N by omega)
      ext y
      constructor
      · rintro ⟨_, hxmem, rfl⟩
        exact hxmem
      · rintro ⟨hy1, hy2⟩
        exact ⟨⟨y, hi_nn.trans hy1, hy2.le.trans hi_le1⟩, ⟨hy1, hy2⟩, rfl⟩
    rw [himg, Real.volume_Ico]
    congr 1
    push_cast
    field_simp
    ring

private def cell2 (N : ℕ) (p : Fin N × Fin N) : Set (unitInterval × unitInterval) :=
  cell N p.1 ×ˢ cell N p.2

private lemma measurableSet_cell2 (N : ℕ) (p : Fin N × Fin N) : MeasurableSet (cell2 N p) :=
  (measurableSet_cell N p.1).prod (measurableSet_cell N p.2)

private lemma mem_cell2_iff (N : ℕ) (hN : 1 ≤ N) (q : unitInterval × unitInterval)
    (p : Fin N × Fin N) :
    q ∈ cell2 N p ↔ (cellIdx N hN q.1, cellIdx N hN q.2) = p := by
  simp [cell2, Prod.ext_iff, mem_cell_iff N hN]

private lemma volume_real_cell2 (N : ℕ) (hN : 1 ≤ N) (p : Fin N × Fin N) :
    volume.real (cell2 N p) = (N : ℝ)⁻¹ ^ 2 := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [cell2, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    volume_cell N hN, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (N : ℝ)⁻¹ * (N : ℝ)⁻¹), sq]

private lemma integral_partition {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (S : ι → Set α) (idx : α → ι)
    (hmeas : ∀ i, MeasurableSet (S i))
    (hiff : ∀ x i, x ∈ S i ↔ idx x = i)
    {F : α → ℝ} (hF : Integrable F μ) :
    ∫ x, F x ∂μ = ∑ i : ι, ∫ x in S i, F x ∂μ := by
  have hp : ∀ x, F x = ∑ i : ι, (S i).indicator F x := by
    intro x
    rw [Finset.sum_eq_single (idx x)]
    · rw [Set.indicator_of_mem ((hiff x (idx x)).mpr rfl)]
    · intro i _ hne
      rw [Set.indicator_of_notMem]
      rw [hiff]
      exact Ne.symm hne
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => enter [2, x]; rw [hp x]
  rw [integral_finsetSum _ (fun i _ => hF.indicator (hmeas i))]
  refine Finset.sum_congr rfl fun i _ => integral_indicator (hmeas i)

private noncomputable def cellMat (g : unitInterval → unitInterval → ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (N : ℝ) ^ 2 * ∫ q in cell2 N (i, j), g q.1 q.2

private noncomputable def stepApprox (g : unitInterval → unitInterval → ℝ)
    (N : ℕ) (hN : 1 ≤ N) (x y : unitInterval) : ℝ :=
  cellMat g N (cellIdx N hN x) (cellIdx N hN y)

private lemma measurable_eval_pair {n : ℕ} {f : unitInterval → unitInterval → ℝ}
    (hf : Measurable (fun p : unitInterval × unitInterval => f p.1 p.2)) (e : Fin n × Fin n) :
    Measurable (fun x : Fin n → unitInterval => f (x e.1) (x e.2)) := by
  change Measurable ((fun p : unitInterval × unitInterval => f p.1 p.2) ∘
    fun x : Fin n → unitInterval => (x e.1, x e.2))
  exact Measurable.comp hf ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))

private lemma measurable_stepApprox (g : unitInterval → unitInterval → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    Measurable (fun p : unitInterval × unitInterval => stepApprox g N hN p.1 p.2) := by
  have hA_meas : Measurable (fun p : Fin N × Fin N => cellMat g N p.1 p.2) :=
    fun _ _ => (Set.toFinite _).countable.measurableSet
  have hidx_meas : Measurable (fun q : unitInterval × unitInterval =>
      (cellIdx N hN q.1, cellIdx N hN q.2)) :=
    ((measurable_cellIdx N hN).comp measurable_fst).prodMk
      ((measurable_cellIdx N hN).comp measurable_snd)
  change Measurable ((fun p : Fin N × Fin N => cellMat g N p.1 p.2) ∘
    fun q : unitInterval × unitInterval => (cellIdx N hN q.1, cellIdx N hN q.2))
  exact Measurable.comp hA_meas hidx_meas

private lemma cellMat_props {g : unitInterval → unitInterval → ℝ}
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (hnn : ∀ x y, 0 ≤ g x y)
    (hsym : ∀ x y, g x y = g y x)
    {B : ℝ} (hB_pos : 0 < B) (hg_bdd : ∀ x y, |g x y| ≤ B)
    (hg_int : Integrable (fun p : unitInterval × unitInterval => g p.1 p.2) volume)
    (hspec : NonnegSpectrum g)
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ i j, 0 ≤ cellMat g N i j) ∧
    (∀ i j, |cellMat g N i j| ≤ B) ∧
    (cellMat g N).IsSymm ∧
    (cellMat g N).PosSemidef ∧
    (N : ℝ)⁻¹ ^ 2 * (∑ i : Fin N, ∑ j : Fin N, cellMat g N i j) = nrm g := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hA_nn : ∀ i j, 0 ≤ cellMat g N i j := fun i j =>
    mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_cell2 N (i, j)) (fun q _ => hnn q.1 q.2))
  have hA_bdd : ∀ i j, |cellMat g N i j| ≤ B := by
    intro i j
    rw [abs_of_nonneg (hA_nn i j)]
    have hint_le : ∫ q in cell2 N (i, j), g q.1 q.2 ≤ ∫ _q in cell2 N (i, j), B :=
      setIntegral_mono_on hg_int.integrableOn (integrable_const B).integrableOn
        (measurableSet_cell2 N (i, j)) (fun q _ => (le_abs_self _).trans (hg_bdd q.1 q.2))
    rw [setIntegral_const, volume_real_cell2 N hN (i, j), smul_eq_mul] at hint_le
    calc (N : ℝ) ^ 2 * ∫ q in cell2 N (i, j), g q.1 q.2
        ≤ (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ ^ 2 * B) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = B := by field_simp
  have hA_sym : (cellMat g N).IsSymm := by
    rw [Matrix.IsSymm]
    ext i j
    change (N : ℝ) ^ 2 * ∫ q in cell2 N (j, i), g q.1 q.2 =
      (N : ℝ) ^ 2 * ∫ q in cell2 N (i, j), g q.1 q.2
    congr 1
    let μ2 : Measure (unitInterval × unitInterval) := volume
    have hmp_swap : MeasurePreserving Prod.swap μ2 μ2 := Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' cell2 N (j, i) = cell2 N (i, j) := by
      ext ⟨x, y⟩; simp [cell2]
    have hpull := @setIntegral_map _ _ _ _ _ μ2 _ _ Prod.swap (fun p => g p.1 p.2)
      (cell2 N (j, i)) (measurableSet_cell2 N (j, i))
      (by rw [hmp_swap.map_eq]; exact hmeas.aestronglyMeasurable)
      hmp_swap.measurable.aemeasurable
    rw [hmp_swap.map_eq, hpre] at hpull
    rw [hpull]
    exact setIntegral_congr_fun (measurableSet_cell2 N (i, j)) fun q _ => hsym q.2 q.1
  have hA_psd : (cellMat g N).PosSemidef := by
    refine ⟨?_, fun w => ?_⟩
    · ext i j
      simpa using congr_fun (congr_fun hA_sym i) j
    · let fw : unitInterval → ℝ := fun x => w (cellIdx N hN x)
      have hfw_meas : Measurable fw :=
        Measurable.comp (fun _ _ => (Set.toFinite _).countable.measurableSet)
          (measurable_cellIdx N hN)
      let W : ℝ := ∑ i : Fin N, |w i|
      have hfw_mem : MemLp fw 2 volume := by
        refine MemLp.of_bound hfw_meas.aestronglyMeasurable W (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun i _ => abs_nonneg (w i)) (Finset.mem_univ (cellIdx N hN x))
      have hspec_w := hspec fw hfw_mem
      have hint_gw : Integrable (fun q : unitInterval × unitInterval =>
          g q.1 q.2 * fw q.1 * fw q.2) volume := by
        refine Integrable.of_bound
          ((hmeas.mul (hfw_meas.comp measurable_fst)).mul (hfw_meas.comp measurable_snd)).aestronglyMeasurable
          (B * W * W) (Filter.Eventually.of_forall fun q => ?_)
        have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => abs_nonneg _
        have hw1 : |fw q.1| ≤ W :=
          Finset.single_le_sum (fun i _ => abs_nonneg (w i)) (Finset.mem_univ _)
        have hw2 : |fw q.2| ≤ W :=
          Finset.single_le_sum (fun i _ => abs_nonneg (w i)) (Finset.mem_univ _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hg_bdd q.1 q.2) hw1 (abs_nonneg _) hB_pos.le)
          hw2 (abs_nonneg _) (mul_nonneg hB_pos.le hW_nn)
      rw [integral_partition volume (cell2 N) _ (measurableSet_cell2 N) (mem_cell2_iff N hN)
        hint_gw] at hspec_w
      have hsum_eq : (∑ p : Fin N × Fin N, ∫ q in cell2 N p, g q.1 q.2 * fw q.1 * fw q.2) =
          (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, w i * cellMat g N i j * w j := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcongr : ∫ q in cell2 N (i, j), g q.1 q.2 * fw q.1 * fw q.2 =
            ∫ q in cell2 N (i, j), (w i * w j) * g q.1 q.2 := by
          refine setIntegral_congr_fun (measurableSet_cell2 N (i, j)) fun q hq => ?_
          have hi_eq : cellIdx N hN q.1 = i := (mem_cell_iff N hN q.1 i).mp hq.1
          have hj_eq : cellIdx N hN q.2 = j := (mem_cell_iff N hN q.2 j).mp hq.2
          dsimp only [fw]
          rw [hi_eq, hj_eq]
          ring
        rw [hcongr, integral_const_mul]
        unfold cellMat
        field_simp
      rw [hsum_eq] at hspec_w
      have hpos : 0 < (N : ℝ)⁻¹ ^ 2 := by positivity
      have hquad : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, w i * cellMat g N i j * w j :=
        nonneg_of_mul_nonneg_right hspec_w hpos
      simpa [Finsupp.sum_fintype] using hquad
  have hnrm_eq : (N : ℝ)⁻¹ ^ 2 * (∑ i : Fin N, ∑ j : Fin N, cellMat g N i j) = nrm g := by
    unfold nrm
    rw [integral_partition volume (cell2 N) _ (measurableSet_cell2 N) (mem_cell2_iff N hN)
      hg_int, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cellMat
    field_simp
  exact ⟨hA_nn, hA_bdd, hA_sym, hA_psd, hnrm_eq⟩

private lemma t_stepApprox_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (g : unitInterval → unitInterval → ℝ) {B : ℝ} (_hB_pos : 0 < B)
    {N : ℕ} (hN : 1 ≤ N)
    (hA_bdd : ∀ i j, |cellMat g N i j| ≤ B) :
    t G (stepApprox g N hN) =
      (N : ℝ)⁻¹ ^ n * ∑ v : Fin n → Fin N, ∏ e ∈ edgePairs G, cellMat g N (v e.1) (v e.2) := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  unfold t
  let cube : (Fin n → Fin N) → Set (Fin n → unitInterval) :=
    fun v => Set.pi Set.univ (fun k => cell N (v k))
  have hcube_meas : ∀ v, MeasurableSet (cube v) :=
    fun v => MeasurableSet.univ_pi (fun k => measurableSet_cell N (v k))
  have hcube_iff : ∀ (x : Fin n → unitInterval) v,
      x ∈ cube v ↔ (fun k => cellIdx N hN (x k)) = v := by
    intro x v
    simp [cube, funext_iff, mem_cell_iff N hN]
  have hgN_meas := measurable_stepApprox g N hN
  have hprod_meas : Measurable (fun x : Fin n → unitInterval =>
      ∏ e ∈ edgePairs G, stepApprox g N hN (x e.1) (x e.2)) :=
    Finset.measurable_prod _ fun e _ => measurable_eval_pair hgN_meas e
  have hprod_int : Integrable (fun x : Fin n → unitInterval =>
      ∏ e ∈ edgePairs G, stepApprox g N hN (x e.1) (x e.2)) volume := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (B ^ (edgePairs G).card)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ e ∈ edgePairs G, |stepApprox g N hN (x e.1) (x e.2)|
        ≤ ∏ _e ∈ edgePairs G, B :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hA_bdd _ _)
      _ = B ^ (edgePairs G).card := by simp
  rw [integral_partition volume cube _ hcube_meas hcube_iff hprod_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∫ x in cube v, (∏ e ∈ edgePairs G, stepApprox g N hN (x e.1) (x e.2)) =
      ∫ _x in cube v, (∏ e ∈ edgePairs G, cellMat g N (v e.1) (v e.2)) := by
    refine setIntegral_congr_fun (hcube_meas v) fun x hx => ?_
    have hv : ∀ k, cellIdx N hN (x k) = v k := congr_fun ((hcube_iff x v).mp hx)
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold stepApprox
    rw [hv e.1, hv e.2]
  have hcube_vol : volume.real (cube v) = (N : ℝ)⁻¹ ^ n := by
    simp only [cube, Measure.real, MeasureTheory.volume_pi, Measure.pi_pi, volume_cell N hN,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ (N : ℝ)⁻¹),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (N : ℝ)⁻¹ ^ n)]
  rw [hconst, setIntegral_const, hcube_vol, smul_eq_mul]

private lemma exists_stepApprox_L1_le {g : unitInterval → unitInterval → ℝ}
    {B : ℝ} (hg_int : Integrable (fun p : unitInterval × unitInterval => g p.1 p.2) volume)
    (hA_bdd_all : ∀ N (_hN : 1 ≤ N) i j, |cellMat g N i j| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (hN : 1 ≤ N),
      ∫ q : unitInterval × unitInterval, |g q.1 q.2 - stepApprox g N hN q.1 q.2| ≤ δ := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  obtain ⟨φ, hφ_int_le, hφ_int⟩ :=
    hg_int.exists_boundedContinuous_integral_sub_le (show 0 < δ / 3 by positivity)
  have hφ_uc : UniformContinuous (φ : unitInterval × unitInterval → ℝ) :=
    CompactSpace.uniformContinuous_of_continuous φ.continuous
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hφ_uc (δ / 3) (by positivity)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt r⁻¹
  have hN1 : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    linarith [inv_pos.mpr hr_pos]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNinv_lt : (N : ℝ)⁻¹ < r := inv_lt_of_inv_lt₀ hr_pos hN_gt
  refine ⟨N, hN1, ?_⟩
  have hgN_int : Integrable (fun p : unitInterval × unitInterval =>
      stepApprox g N hN1 p.1 p.2) volume := by
    refine Integrable.of_bound (measurable_stepApprox g N hN1).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hA_bdd_all N hN1 (cellIdx N hN1 p.1) (cellIdx N hN1 p.2)
  have hdiff_int : Integrable (fun q : unitInterval × unitInterval =>
      |g q.1 q.2 - stepApprox g N hN1 q.1 q.2|) volume :=
    (hg_int.sub hgN_int).abs
  have hgφ_int : Integrable (fun q : unitInterval × unitInterval =>
      |g q.1 q.2 - φ q|) volume :=
    (hg_int.sub hφ_int).abs
  rw [integral_partition volume (cell2 N) _ (measurableSet_cell2 N) (mem_cell2_iff N hN1)
    hdiff_int]
  have hcell_bound : ∀ p : Fin N × Fin N,
      ∫ q in cell2 N p, |g q.1 q.2 - stepApprox g N hN1 q.1 q.2| ≤
        2 * (∫ q in cell2 N p, |g q.1 q.2 - φ q|) + volume.real (cell2 N p) * (δ / 3) := by
    intro p
    let cφ : ℝ := (N : ℝ) ^ 2 * ∫ q in cell2 N p, (φ q : ℝ)
    have hcφ_sub : |cφ - cellMat g N p.1 p.2| ≤
        (N : ℝ) ^ 2 * ∫ q in cell2 N p, |g q.1 q.2 - φ q| := by
      dsimp [cφ]
      unfold cellMat
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (N : ℝ) ^ 2),
        ← integral_sub hφ_int.integrableOn hg_int.integrableOn]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |∫ q in cell2 N p, (φ q - g q.1 q.2)|
          = ‖∫ q in cell2 N p, (φ q - g q.1 q.2)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ q in cell2 N p, ‖φ q - g q.1 q.2‖ := norm_integral_le_integral_norm _
        _ = ∫ q in cell2 N p, |g q.1 q.2 - φ q| := by
            refine setIntegral_congr_fun (measurableSet_cell2 N p) fun q _ => ?_
            rw [Real.norm_eq_abs, abs_sub_comm]
    have hφ_osc : ∀ q ∈ cell2 N p, |φ q - cφ| ≤ δ / 3 := by
      intro q hq
      have hq_const : (φ q : ℝ) = (N : ℝ) ^ 2 * ∫ _w in cell2 N p, (φ q : ℝ) := by
        rw [setIntegral_const, volume_real_cell2 N hN1 p, smul_eq_mul]
        field_simp
      dsimp [cφ]
      conv_lhs => enter [1, 1]; rw [hq_const]
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (N : ℝ) ^ 2),
        ← integral_sub (integrable_const (φ q : ℝ)).integrableOn hφ_int.integrableOn]
      have hpt : ∀ w ∈ cell2 N p, ‖(φ q : ℝ) - φ w‖ ≤ δ / 3 := by
        intro w hw
        have hd : dist q w < r := by
          have hd1 : dist q.1 w.1 ≤ (N : ℝ)⁻¹ := cell_dist_le hN1 hq.1 hw.1
          have hd2 : dist q.2 w.2 ≤ (N : ℝ)⁻¹ := cell_dist_le hN1 hq.2 hw.2
          exact lt_of_le_of_lt (max_le hd1 hd2) hNinv_lt
        rw [← dist_eq_norm]
        exact (hr_uc hd).le
      calc (N : ℝ) ^ 2 * |∫ w in cell2 N p, ((φ q : ℝ) - φ w)|
          ≤ (N : ℝ) ^ 2 * ∫ w in cell2 N p, ‖(φ q : ℝ) - φ w‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
        _ ≤ (N : ℝ) ^ 2 * ∫ _w in cell2 N p, (δ / 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_mono_on
              ((integrable_const (φ q : ℝ)).sub hφ_int).norm.integrableOn
              (integrable_const (δ / 3)).integrableOn (measurableSet_cell2 N p) hpt
        _ = δ / 3 := by
            rw [setIntegral_const, volume_real_cell2 N hN1 p, smul_eq_mul]
            field_simp
    have htri_int : ∫ q in cell2 N p, |g q.1 q.2 - stepApprox g N hN1 q.1 q.2| ≤
        ∫ q in cell2 N p, (|g q.1 q.2 - φ q| + (δ / 3 + |cφ - cellMat g N p.1 p.2|)) := by
      refine setIntegral_mono_on hdiff_int.integrableOn
        (hgφ_int.add (integrable_const _)).integrableOn (measurableSet_cell2 N p) fun q hq => ?_
      have h1 : cellIdx N hN1 q.1 = p.1 := (mem_cell_iff N hN1 q.1 p.1).mp hq.1
      have h2 : cellIdx N hN1 q.2 = p.2 := (mem_cell_iff N hN1 q.2 p.2).mp hq.2
      have hgN_eq : stepApprox g N hN1 q.1 q.2 = cellMat g N p.1 p.2 := by
        unfold stepApprox
        rw [h1, h2]
      rw [hgN_eq]
      have hosc := hφ_osc q hq
      have htri1 := abs_add_le ((g q.1 q.2 - φ q) + (φ q - cφ)) (cφ - cellMat g N p.1 p.2)
      have htri2 := abs_add_le (g q.1 q.2 - φ q) (φ q - cφ)
      have heq_sub : g q.1 q.2 - cellMat g N p.1 p.2 =
          (g q.1 q.2 - φ q) + (φ q - cφ) + (cφ - cellMat g N p.1 p.2) := by ring
      rw [heq_sub]
      linarith
    rw [integral_add hgφ_int.integrableOn (integrable_const _).integrableOn,
      setIntegral_const, smul_eq_mul] at htri_int
    have hvol_cφ : volume.real (cell2 N p) * |cφ - cellMat g N p.1 p.2| ≤
        ∫ q in cell2 N p, |g q.1 q.2 - φ q| := by
      calc volume.real (cell2 N p) * |cφ - cellMat g N p.1 p.2|
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) ^ 2 * ∫ q in cell2 N p, |g q.1 q.2 - φ q|) := by
            rw [volume_real_cell2 N hN1 p]
            exact mul_le_mul_of_nonneg_left hcφ_sub (by positivity)
        _ = ∫ q in cell2 N p, |g q.1 q.2 - φ q| := by field_simp
    linarith
  calc ∑ p : Fin N × Fin N, ∫ q in cell2 N p, |g q.1 q.2 - stepApprox g N hN1 q.1 q.2|
      ≤ ∑ p : Fin N × Fin N,
          (2 * (∫ q in cell2 N p, |g q.1 q.2 - φ q|) + volume.real (cell2 N p) * (δ / 3)) :=
        Finset.sum_le_sum fun p _ => hcell_bound p
    _ = 2 * (∑ p : Fin N × Fin N, ∫ q in cell2 N p, |g q.1 q.2 - φ q|) +
          (∑ p : Fin N × Fin N, volume.real (cell2 N p)) * (δ / 3) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 2 * (∫ q : unitInterval × unitInterval, |g q.1 q.2 - φ q|) + 1 * (δ / 3) := by
        rw [← integral_partition volume (cell2 N) _ (measurableSet_cell2 N)
          (mem_cell2_iff N hN1) hgφ_int]
        congr 2
        simp_rw [volume_real_cell2 N hN1, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        field_simp
    _ ≤ 2 * (δ / 3) + 1 * (δ / 3) := by
        gcongr
        simpa [Real.norm_eq_abs] using hφ_int_le
    _ = δ := by ring

private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ e ∈ s, |a e| ≤ B) (hb : ∀ e ∈ s, |b e| ≤ B) :
    |∏ e ∈ s, a e - ∏ e ∈ s, b e| ≤ B ^ (s.card - 1) * ∑ e ∈ s, |a e - b e| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi, Nat.add_sub_cancel]
    by_cases ht : t = ∅
    · subst ht; simp
    · have ht_pos : 1 ≤ t.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
      have hsplit : a i * ∏ e ∈ t, a e - b i * ∏ e ∈ t, b e =
          (a i - b i) * (∏ e ∈ t, a e) + b i * (∏ e ∈ t, a e - ∏ e ∈ t, b e) := by ring
      have hprod_a : |∏ e ∈ t, a e| ≤ B ^ t.card := by
        rw [Finset.abs_prod]
        calc ∏ e ∈ t, |a e| ≤ ∏ _e ∈ t, B :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _)
                (fun e he => ha e (Finset.mem_insert_of_mem he))
          _ = B ^ t.card := by simp
      have hbi : |b i| ≤ B := hb i (Finset.mem_insert_self i t)
      have hih := ih (fun e he => ha e (Finset.mem_insert_of_mem he))
        (fun e he => hb e (Finset.mem_insert_of_mem he))
      have hBpow : B * B ^ (t.card - 1) = B ^ t.card := by
        conv_rhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ']
      calc |a i * ∏ e ∈ t, a e - b i * ∏ e ∈ t, b e|
          = |(a i - b i) * (∏ e ∈ t, a e) + b i * (∏ e ∈ t, a e - ∏ e ∈ t, b e)| := by rw [hsplit]
        _ ≤ |(a i - b i) * (∏ e ∈ t, a e)| + |b i * (∏ e ∈ t, a e - ∏ e ∈ t, b e)| := abs_add_le _ _
        _ = |a i - b i| * |∏ e ∈ t, a e| + |b i| * |∏ e ∈ t, a e - ∏ e ∈ t, b e| := by
            rw [abs_mul, abs_mul]
        _ ≤ |a i - b i| * B ^ t.card + B * (B ^ (t.card - 1) * ∑ e ∈ t, |a e - b e|) := by
            gcongr
        _ = B ^ t.card * (|a i - b i| + ∑ e ∈ t, |a e - b e|) := by
            rw [← mul_assoc, hBpow]; ring

private lemma abs_t_sub_t_le {n : ℕ} (G : SimpleGraph (Fin n))
    {g h : unitInterval → unitInterval → ℝ}
    (hg_meas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (hh_meas : Measurable (fun p : unitInterval × unitInterval => h p.1 p.2))
    {B : ℝ} (hB_pos : 0 < B)
    (hg_bdd : ∀ x y, |g x y| ≤ B) (hh_bdd : ∀ x y, |h x y| ≤ B) :
    |t G g - t G h| ≤ B ^ ((edgePairs G).card - 1) *
      ((edgePairs G).card : ℝ) * ∫ q : unitInterval × unitInterval, |g q.1 q.2 - h q.1 q.2| := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  unfold t
  set m := (edgePairs G).card
  have hprod_g_meas : Measurable (fun x : Fin n → unitInterval =>
      ∏ e ∈ edgePairs G, g (x e.1) (x e.2)) :=
    Finset.measurable_prod _ fun e _ => measurable_eval_pair hg_meas e
  have hprod_h_meas : Measurable (fun x : Fin n → unitInterval =>
      ∏ e ∈ edgePairs G, h (x e.1) (x e.2)) :=
    Finset.measurable_prod _ fun e _ => measurable_eval_pair hh_meas e
  have hprod_g_int : Integrable (fun x : Fin n → unitInterval =>
      ∏ e ∈ edgePairs G, g (x e.1) (x e.2)) volume := by
    refine Integrable.of_bound hprod_g_meas.aestronglyMeasurable (B ^ m)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ e ∈ edgePairs G, |g (x e.1) (x e.2)|
        ≤ ∏ _e ∈ edgePairs G, B :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hg_bdd _ _)
      _ = B ^ m := by simp [m]
  have hprod_h_int : Integrable (fun x : Fin n → unitInterval =>
      ∏ e ∈ edgePairs G, h (x e.1) (x e.2)) volume := by
    refine Integrable.of_bound hprod_h_meas.aestronglyMeasurable (B ^ m)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ e ∈ edgePairs G, |h (x e.1) (x e.2)|
        ≤ ∏ _e ∈ edgePairs G, B :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hh_bdd _ _)
      _ = B ^ m := by simp [m]
  have hedge_int : ∀ e ∈ edgePairs G, Integrable (fun x : Fin n → unitInterval =>
      |g (x e.1) (x e.2) - h (x e.1) (x e.2)|) volume := by
    intro e _
    have hm := (measurable_eval_pair hg_meas e).sub (measurable_eval_pair hh_meas e)
    refine Integrable.of_bound hm.abs.aestronglyMeasurable (2 * B)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |g (x e.1) (x e.2) - h (x e.1) (x e.2)|
        ≤ |g (x e.1) (x e.2)| + |h (x e.1) (x e.2)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hg_bdd _ _) (hh_bdd _ _)
      _ = 2 * B := by ring
  have hedge_eq : ∀ e ∈ edgePairs G,
      (∫ x : Fin n → unitInterval, |g (x e.1) (x e.2) - h (x e.1) (x e.2)|) =
        ∫ q : unitInterval × unitInterval, |g q.1 q.2 - h q.1 q.2| := by
    intro e he
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2.1
    have hmp := mp_pair hne
    have hm2 : Measurable (fun q : unitInterval × unitInterval => |g q.1 q.2 - h q.1 q.2|) :=
      (hg_meas.sub hh_meas).abs
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm2.aestronglyMeasurable]
  rw [← integral_sub hprod_g_int hprod_h_int, ← Real.norm_eq_abs]
  calc ‖∫ x : Fin n → unitInterval,
          (∏ e ∈ edgePairs G, g (x e.1) (x e.2) - ∏ e ∈ edgePairs G, h (x e.1) (x e.2))‖
      ≤ ∫ x : Fin n → unitInterval,
          ‖∏ e ∈ edgePairs G, g (x e.1) (x e.2) - ∏ e ∈ edgePairs G, h (x e.1) (x e.2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin n → unitInterval,
          B ^ (m - 1) * ∑ e ∈ edgePairs G, |g (x e.1) (x e.2) - h (x e.1) (x e.2)| := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_finsetSum _ hedge_int).const_mul _)
          (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_prod_sub_prod_le (edgePairs G)
          (fun e => g (x e.1) (x e.2)) (fun e => h (x e.1) (x e.2))
          hB_pos.le (fun _ _ => hg_bdd _ _) (fun _ _ => hh_bdd _ _)
    _ = B ^ (m - 1) * ∑ e ∈ edgePairs G,
          ∫ x : Fin n → unitInterval, |g (x e.1) (x e.2) - h (x e.1) (x e.2)| := by
        rw [integral_const_mul, integral_finsetSum _ hedge_int]
    _ = B ^ (m - 1) * (m : ℝ) * ∫ q : unitInterval × unitInterval, |g q.1 q.2 - h q.1 q.2| := by
        rw [Finset.sum_congr rfl hedge_eq, Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem discretize_reduction {n : ℕ} (G : SimpleGraph (Fin n))
    (g : unitInterval → unitInterval → ℝ)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (hnn : ∀ x y, 0 ≤ g x y)
    (hsym : ∀ x y, g x y = g y x)
    (hbdd : ∃ M : ℝ, ∀ x y, |g x y| ≤ M)
    (hspec : NonnegSpectrum g)
    (hmat : ∀ (N : ℕ), 1 ≤ N → ∀ (A : Matrix (Fin N) (Fin N) ℝ),
      (∀ i j, 0 ≤ A i j) → A.IsSymm → A.PosSemidef →
      ((N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, A i j) ^ (edgePairs G).card ≤
        (N : ℝ)⁻¹ ^ n * ∑ v : Fin n → Fin N, ∏ e ∈ edgePairs G, A (v e.1) (v e.2)) :
    nrm g ^ (edgePairs G).card ≤ t G g := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  rcases hbdd with ⟨M0, hM0⟩
  let B : ℝ := max M0 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M0 1)
  have hg_bdd : ∀ x y, |g x y| ≤ B := fun x y => (hM0 x y).trans (le_max_left M0 1)
  have hg_int : Integrable (fun p : unitInterval × unitInterval => g p.1 p.2) volume := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall fun p => ?_)
    simpa [Real.norm_eq_abs] using hg_bdd p.1 p.2
  have hprops : ∀ N, 1 ≤ N →
      (∀ i j, 0 ≤ cellMat g N i j) ∧ (∀ i j, |cellMat g N i j| ≤ B) ∧
      (cellMat g N).IsSymm ∧ (cellMat g N).PosSemidef ∧
      (N : ℝ)⁻¹ ^ 2 * (∑ i : Fin N, ∑ j : Fin N, cellMat g N i j) = nrm g :=
    fun N hN => cellMat_props hmeas hnn hsym hB_pos hg_bdd hg_int hspec hN
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set m := (edgePairs G).card
  let Cmult : ℝ := B ^ (m - 1) * (m + 1 : ℝ)
  have hCmult_pos : 0 < Cmult := by positivity
  obtain ⟨N, hN1, hL1⟩ := exists_stepApprox_L1_le hg_int
    (fun N hN i j => (hprops N hN).2.1 i j) (div_pos hε hCmult_pos)
  rcases hprops N hN1 with ⟨hA_nn, hA_bdd, hA_sym, hA_psd, hnrm_eq⟩
  have hstep := hmat N hN1 (cellMat g N) hA_nn hA_sym hA_psd
  rw [hnrm_eq, ← t_stepApprox_eq G g hB_pos hN1 hA_bdd] at hstep
  have hdiff := abs_t_sub_t_le G hmeas (measurable_stepApprox g N hN1)
    hB_pos hg_bdd (fun _ _ => hA_bdd _ _)
  have hdiff_ε : |t G g - t G (stepApprox g N hN1)| ≤ ε := by
    have hnn_int : 0 ≤ ∫ q : unitInterval × unitInterval,
        |g q.1 q.2 - stepApprox g N hN1 q.1 q.2| :=
      integral_nonneg fun _ => abs_nonneg _
    have hm_le : (m : ℝ) ≤ m + 1 := by linarith
    calc |t G g - t G (stepApprox g N hN1)|
        ≤ B ^ (m - 1) * (m : ℝ) * ∫ q : unitInterval × unitInterval,
            |g q.1 q.2 - stepApprox g N hN1 q.1 q.2| := hdiff
      _ ≤ B ^ (m - 1) * (m + 1 : ℝ) * (ε / Cmult) := by
          have h1 : B ^ (m - 1) * (m : ℝ) ≤ B ^ (m - 1) * (m + 1 : ℝ) := by gcongr
          exact (mul_le_mul_of_nonneg_right h1 hnn_int).trans
            (mul_le_mul_of_nonneg_left hL1 (by positivity))
      _ = ε := by
          dsimp [Cmult]
          have : B ^ (m - 1) * (m + 1 : ℝ) ≠ 0 := hCmult_pos.ne'
          field_simp
  have hsub := (abs_le.mp hdiff_ε).1
  linarith

end SidPart1

namespace SidComb
open scoped Matrix

def IsDNN {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ A.IsSymm ∧ A.PosSemidef

def IsProb {N : ℕ} (p : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i : Fin N, p i = 1

def wNrm {N : ℕ} (p : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, p i * A i j * p j

def wHom {n N : ℕ} (E : Finset (Fin n × Fin n)) (p : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ v : Fin n → Fin N, (∏ k : Fin n, p (v k)) * (∏ e ∈ E, A (v e.1) (v e.2))

def WeightGood {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (A : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ),
    IsDNN A → IsProb p → (wNrm p A) ^ E.card ≤ wHom E p A

noncomputable def unifVec (N : ℕ) : Fin N → ℝ := fun _ => (N : ℝ)⁻¹

def UnifGood {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (A : Matrix (Fin N) (Fin N) ℝ),
    IsDNN A → (wNrm (unifVec N) A) ^ E.card ≤ wHom E (unifVec N) A

noncomputable def diagScale {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun x y => d x * A x y * d y

noncomputable def ExtraGood {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  1 ≤ E.card ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (A : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (f : Fin n → Fin N → ℝ),
    IsDNN A → IsProb p → (∀ k x, 0 ≤ f k x) →
    (wNrm p (diagScale A (fun x => (∏ k : Fin n, f k x) ^ (1 / (2 * (E.card : ℝ)))))) ^ E.card ≤
      ∑ v : Fin n → Fin N, (∏ k : Fin n, p (v k) * f k (v k)) *
        (∏ e ∈ E, A (v e.1) (v e.2))

lemma unifVec_isProb {N : ℕ} (hN : 1 ≤ N) : IsProb (unifVec N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun _ => by unfold unifVec; positivity, ?_⟩
  simp [unifVec, hNpos.ne']

lemma WeightGood.unifGood {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : WeightGood E) :
    UnifGood E :=
  fun N hN A hA => hE N hN A (unifVec N) hA (unifVec_isProb hN)

lemma ExtraGood.weightGood {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : ExtraGood E) :
    WeightGood E := by
  intro N hN A p hA hp
  have h := hE.2 N hN A p (fun _ _ => 1) hA hp (fun _ _ => zero_le_one)
  simpa [wHom, wNrm, diagScale] using h

lemma wNrm_nonneg {N : ℕ} {p : Fin N → ℝ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hp : ∀ i, 0 ≤ p i) (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ wNrm p A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp i) (hA i j)) (hp j)

lemma wHom_nonneg {n N : ℕ} (E : Finset (Fin n × Fin n)) {p : Fin N → ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hp : ∀ i, 0 ≤ p i) (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ wHom E p A :=
  Finset.sum_nonneg fun v _ => mul_nonneg
    (Finset.prod_nonneg fun k _ => hp (v k))
    (Finset.prod_nonneg fun e _ => hA (v e.1) (v e.2))

lemma diagScale_isDNN {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDNN A)
    (d : Fin N → ℝ) (hd : ∀ x, 0 ≤ d x) :
    IsDNN (diagScale A d) := by
  refine ⟨fun x y => mul_nonneg (mul_nonneg (hd x) (hA.1 x y)) (hd y), ?_, ?_⟩
  · ext x y
    simp only [diagScale, Matrix.transpose_apply, Matrix.of_apply, hA.2.1.apply x y]
    ring
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · ext x y
      simp only [diagScale, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
        hA.2.1.apply x y]
      ring
    · have hpsd := hA.2.2.dotProduct_mulVec_nonneg (fun i => w i * d i)
      refine hpsd.trans_eq ?_
      simp only [dotProduct, Matrix.mulVec, diagScale, Matrix.of_apply, star_trivial,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def IsUpperSimple {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ E, e.1 < e.2

def ordPair {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u ≤ v then (u, v) else (v, u)

def permEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  E.image (fun e => ordPair (σ e.1) (σ e.2))

private def permVecEquiv {n N : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → Fin N) ≃ (Fin n → Fin N) where
  toFun v k := v (σ k)
  invFun v k := v (σ.symm k)
  left_inv v := by ext k; simp
  right_inv v := by ext k; simp

private lemma permVecEquiv_apply {n N : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin n → Fin N) (k : Fin n) : permVecEquiv σ v k = v (σ k) := rfl

lemma permEdges_injOn {n : ℕ} (σ : Equiv.Perm (Fin n)) {E : Finset (Fin n × Fin n)}
    (hE : IsUpperSimple E) :
    Set.InjOn (fun e : Fin n × Fin n => ordPair (σ e.1) (σ e.2)) E := by
  intro e₁ he₁ e₂ he₂ heq
  have hlt₁ : e₁.1 < e₁.2 := hE e₁ he₁
  have hlt₂ : e₂.1 < e₂.2 := hE e₂ he₂
  unfold ordPair at heq
  dsimp only at heq
  split_ifs at heq with h1 h2 h2
  · rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
    exact Prod.ext (σ.injective ha) (σ.injective hb)
  · rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
    have := σ.injective ha
    have := σ.injective hb
    omega
  · rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
    have := σ.injective ha
    have := σ.injective hb
    omega
  · rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
    exact Prod.ext (σ.injective hb) (σ.injective ha)

lemma permEdges_card {n : ℕ} (σ : Equiv.Perm (Fin n)) {E : Finset (Fin n × Fin n)}
    (hE : IsUpperSimple E) : (permEdges σ E).card = E.card :=
  Finset.card_image_of_injOn (permEdges_injOn σ hE)

lemma permEdges_isUpperSimple {n : ℕ} (σ : Equiv.Perm (Fin n)) {E : Finset (Fin n × Fin n)}
    (hE : IsUpperSimple E) : IsUpperSimple (permEdges σ E) := by
  intro e' he'
  rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
  have hne : σ e.1 ≠ σ e.2 := fun h => (hE e he).ne (σ.injective h)
  unfold ordPair
  split_ifs with hle
  · exact lt_of_le_of_ne hle hne
  · exact lt_of_not_ge hle

lemma prod_permEdges {n N : ℕ} (σ : Equiv.Perm (Fin n)) {E : Finset (Fin n × Fin n)}
    (hE : IsUpperSimple E) {A : Matrix (Fin N) (Fin N) ℝ} (hAsym : A.IsSymm)
    (v : Fin n → Fin N) :
    ∏ e' ∈ permEdges σ E, A (v e'.1) (v e'.2) = ∏ e ∈ E, A (v (σ e.1)) (v (σ e.2)) := by
  unfold permEdges
  rw [Finset.prod_image (permEdges_injOn σ hE)]
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold ordPair
  split_ifs
  · rfl
  · exact hAsym.apply (v (σ e.1)) (v (σ e.2))

lemma wHom_permEdges {n N : ℕ} (σ : Equiv.Perm (Fin n)) {E : Finset (Fin n × Fin n)}
    (hE : IsUpperSimple E) (p : Fin N → ℝ) {A : Matrix (Fin N) (Fin N) ℝ} (hAsym : A.IsSymm) :
    wHom (permEdges σ E) p A = wHom E p A := by
  unfold wHom
  simp_rw [prod_permEdges σ hE hAsym]
  conv_rhs => rw [← Equiv.sum_comp (permVecEquiv σ)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [permVecEquiv_apply]
  congr 1
  exact (Equiv.prod_comp σ (fun k => p (v k))).symm

lemma WeightGood.perm {n : ℕ} {E : Finset (Fin n × Fin n)} (hgood : WeightGood E)
    (hE : IsUpperSimple E) (σ : Equiv.Perm (Fin n)) : WeightGood (permEdges σ E) := by
  intro N hN A p hA hp
  rw [permEdges_card σ hE, wHom_permEdges σ hE p hA.2.1]
  exact hgood N hN A p hA hp

lemma UnifGood.perm {n : ℕ} {E : Finset (Fin n × Fin n)} (hgood : UnifGood E)
    (hE : IsUpperSimple E) (σ : Equiv.Perm (Fin n)) : UnifGood (permEdges σ E) := by
  intro N hN A hA
  rw [permEdges_card σ hE, wHom_permEdges σ hE (unifVec N) hA.2.1]
  exact hgood N hN A hA

lemma ExtraGood.perm {n : ℕ} {E : Finset (Fin n × Fin n)} (hgood : ExtraGood E)
    (hE : IsUpperSimple E) (σ : Equiv.Perm (Fin n)) : ExtraGood (permEdges σ E) := by
  refine ⟨by rw [permEdges_card σ hE]; exact hgood.1, fun N hN A p f hA hp hf => ?_⟩
  rw [permEdges_card σ hE]
  have hprod_f : ∀ x : Fin N, ∏ k : Fin n, f k x = ∏ k : Fin n, f (σ k) x :=
    fun x => (Equiv.prod_comp σ (fun k => f k x)).symm
  simp_rw [hprod_f]
  have hmain := hgood.2 N hN A p (fun k x => f (σ k) x) hA hp (fun k x => hf (σ k) x)
  refine hmain.trans_eq ?_
  conv_lhs => rw [← Equiv.sum_comp (permVecEquiv σ)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [permVecEquiv_apply]
  rw [prod_permEdges σ hE hA.2.1 v]
  congr 1
  exact Equiv.prod_comp σ (fun k => p (v k) * f k (v k))


private def consEquiv (n : ℕ) (α : Type*) : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun q := Fin.cons q.1 q.2
  invFun v := (v 0, fun k => v k.succ)
  left_inv q := by ext <;> simp
  right_inv v := by
    ext k
    refine Fin.cases ?_ ?_ k <;> simp

private def snocEquiv (n : ℕ) (α : Type*) : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) where
  toFun q := Fin.snoc q.1 q.2
  invFun v := (fun k => v k.castSucc, v (Fin.last n))
  left_inv q := by ext <;> simp
  right_inv v := by
    ext k
    refine Fin.lastCases ?_ ?_ k <;> simp

private lemma sum_fin_cons {n : ℕ} {α : Type*} [Fintype α] (F : (Fin (n + 1) → α) → ℝ) :
    ∑ v : Fin (n + 1) → α, F v = ∑ x : α, ∑ v' : Fin n → α, F (Fin.cons x v') := by
  rw [← Equiv.sum_comp (consEquiv n α), Fintype.sum_prod_type]
  rfl

private lemma sum_fin_snoc {n : ℕ} {α : Type*} [Fintype α] (F : (Fin (n + 1) → α) → ℝ) :
    ∑ v : Fin (n + 1) → α, F v = ∑ v' : Fin n → α, ∑ z : α, F (Fin.snoc v' z) := by
  rw [← Equiv.sum_comp (snocEquiv n α), Fintype.sum_prod_type]
  rfl

private lemma sum_fin1 {α : Type*} [Fintype α] (F : (Fin 1 → α) → ℝ) :
    ∑ v : Fin 1 → α, F v = ∑ x₀ : α, F ![x₀] := by
  rw [sum_fin_cons]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.univ_unique, Finset.sum_singleton]
  congr 1

private lemma sum_fin2 {α : Type*} [Fintype α] (F : (Fin 2 → α) → ℝ) :
    ∑ v : Fin 2 → α, F v = ∑ x₀ : α, ∑ x₁ : α, F ![x₀, x₁] := by
  rw [sum_fin_cons]
  refine Finset.sum_congr rfl fun x₀ _ => sum_fin1 (fun v => F (Fin.cons x₀ v))

private lemma sum_fin3 {α : Type*} [Fintype α] (F : (Fin 3 → α) → ℝ) :
    ∑ v : Fin 3 → α, F v = ∑ x₀ : α, ∑ x₁ : α, ∑ x₂ : α, F ![x₀, x₁, x₂] := by
  rw [sum_fin_cons]
  refine Finset.sum_congr rfl fun x₀ _ => sum_fin2 (fun v => F (Fin.cons x₀ v))

private lemma sum_fin4 {α : Type*} [Fintype α] (F : (Fin 4 → α) → ℝ) :
    ∑ v : Fin 4 → α, F v = ∑ x₀ : α, ∑ x₁ : α, ∑ x₂ : α, ∑ x₃ : α, F ![x₀, x₁, x₂, x₃] := by
  rw [sum_fin_cons]
  refine Finset.sum_congr rfl fun x₀ _ => sum_fin3 (fun v => F (Fin.cons x₀ v))

private lemma sum_fin5 {α : Type*} [Fintype α] (F : (Fin 5 → α) → ℝ) :
    ∑ v : Fin 5 → α, F v =
      ∑ x₀ : α, ∑ x₁ : α, ∑ x₂ : α, ∑ x₃ : α, ∑ x₄ : α, F ![x₀, x₁, x₂, x₃, x₄] := by
  rw [sum_fin_cons]
  refine Finset.sum_congr rfl fun x₀ _ => sum_fin4 (fun v => F (Fin.cons x₀ v))


lemma finset_multi_holder {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (μ : ι → ℝ) (w : κ → ℝ) (F : κ → ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hw : ∀ k ∈ t, 0 ≤ w k) (hw1 : ∑ k ∈ t, w k = 1)
    (hF : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ F k i) :
    ∑ i ∈ s, μ i * (∏ k ∈ t, (F k i) ^ (w k)) ≤
      ∏ k ∈ t, (∑ i ∈ s, μ i * F k i) ^ (w k) := by
  let S : κ → ℝ := fun k => ∑ i ∈ s, μ i * F k i
  have hS_nn : ∀ k ∈ t, 0 ≤ S k := fun k hk =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hμ i hi) (hF k hk i hi)
  by_cases hzero : ∃ k ∈ t, S k = 0 ∧ w k ≠ 0
  · rcases hzero with ⟨k0, hk0, hSk0, hwk0⟩
    have hall0 : ∀ i ∈ s, μ i * F k0 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hμ i hi) (hF k0 hk0 i hi))).mp hSk0
    have hlhs0 : ∑ i ∈ s, μ i * (∏ k ∈ t, (F k i) ^ (w k)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases mul_eq_zero.mp (hall0 i hi) with hμ0 | hF0
      · rw [hμ0, zero_mul]
      · rw [Finset.prod_eq_zero hk0, mul_zero]
        rw [hF0, Real.zero_rpow hwk0]
    rw [hlhs0]
    exact Finset.prod_nonneg fun k hk => Real.rpow_nonneg (hS_nn k hk) _
  · push Not at hzero
    let B : κ → ℝ := fun k => if S k = 0 then 1 else S k
    have hB_pos : ∀ k ∈ t, 0 < B k := by
      intro k hk
      dsimp [B]
      split_ifs with h0
      · exact zero_lt_one
      · exact lt_of_le_of_ne (hS_nn k hk) (Ne.symm h0)
    have hSB : ∀ k ∈ t, (S k) ^ (w k) = (B k) ^ (w k) := by
      intro k hk
      dsimp [B]
      split_ifs with h0
      · rw [h0, hzero k hk h0, Real.rpow_zero, Real.rpow_zero]
      · rfl
    have hprod_pos : 0 < ∏ k ∈ t, (B k) ^ (w k) :=
      Finset.prod_pos fun k hk => Real.rpow_pos_of_pos (hB_pos k hk) _
    rw [Finset.prod_congr rfl hSB, ← div_le_one hprod_pos]
    have hlhs_div : (∑ i ∈ s, μ i * ∏ k ∈ t, (F k i) ^ (w k)) / (∏ k ∈ t, (B k) ^ (w k)) =
        ∑ i ∈ s, μ i * ∏ k ∈ t, (F k i / B k) ^ (w k) := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.prod_inv_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Real.div_rpow (hF k hk i hi) (hB_pos k hk).le, div_eq_mul_inv]
    rw [hlhs_div]
    calc ∑ i ∈ s, μ i * ∏ k ∈ t, (F k i / B k) ^ (w k)
        ≤ ∑ i ∈ s, μ i * ∑ k ∈ t, w k * (F k i / B k) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i hi)
          exact Real.geom_mean_le_arith_mean_weighted t w (fun k => F k i / B k) hw hw1
            (fun k hk => div_nonneg (hF k hk i hi) (hB_pos k hk).le)
      _ = ∑ k ∈ t, (w k / B k) * S k := by
          simp_rw [Finset.mul_sum, Finset.sum_comm (s := s) (t := t)]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [S]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k ∈ t, w k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          dsimp [B]
          split_ifs with h0
          · rw [h0, mul_zero, hzero k hk h0]
          · field_simp [h0]
      _ = 1 := hw1

lemma prob_pow_le {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ s, p i * x i) ^ m ≤ ∑ i ∈ s, p i * (x i) ^ m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let w : Fin 2 → ℝ := fun k => if k = 0 then 1 / (m : ℝ) else ((m - 1 : ℕ) : ℝ) / m
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w k := by
    intro k _; fin_cases k <;> dsimp [w] <;> positivity
  have hw_sum : ∑ k : Fin 2, w k = 1 := by
    rw [Fin.sum_univ_two]
    dsimp [w]
    rw [Nat.cast_sub hm]
    field_simp
    ring
  let F : Fin 2 → ι → ℝ := fun k i => if k = 0 then (x i) ^ m else 1
  have hF_nn : ∀ k ∈ (Finset.univ : Finset (Fin 2)), ∀ i ∈ s, 0 ≤ F k i := by
    intro k _ i hi
    fin_cases k <;> dsimp [F]
    · exact pow_nonneg (hx i hi) m
    · exact zero_le_one
  have hhold := finset_multi_holder s Finset.univ p w F hp hw_nn hw_sum hF_nn
  rw [Fin.prod_univ_two] at hhold
  have hlhs : ∑ i ∈ s, p i * ∏ k : Fin 2, (F k i) ^ (w k) = ∑ i ∈ s, p i * x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Fin.prod_univ_two]
    dsimp [F, w]
    rw [Real.one_rpow, mul_one, ← Real.rpow_natCast (x i) m,
      ← Real.rpow_mul (hx i hi), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  have hrhs2 : (∑ i ∈ s, p i * F 1 i) ^ (w 1) = 1 := by
    dsimp [F]
    simp_rw [mul_one]
    rw [hp1, Real.one_rpow]
  rw [hlhs, hrhs2, mul_one] at hhold
  dsimp [F, w] at hhold
  have hsum_nn : 0 ≤ ∑ i ∈ s, p i * x i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (hx i hi)
  have hsum_m_nn : 0 ≤ ∑ i ∈ s, p i * (x i) ^ m :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (pow_nonneg (hx i hi) m)
  calc (∑ i ∈ s, p i * x i) ^ m
      ≤ (((∑ i ∈ s, p i * (x i) ^ m) ^ (1 / (m : ℝ))) ^ m) :=
        pow_le_pow_left₀ hsum_nn hhold m
    _ = ∑ i ∈ s, p i * (x i) ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_m_nn, one_div_mul_cancel hm_pos.ne',
          Real.rpow_one]

lemma psd_pow_decomp {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      (∀ r, 0 ≤ lam r) ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      ∀ k : ℕ, M ^ k = U * Matrix.diagonal (fun r => lam r ^ k) * Uᵀ := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let lam : Fin N → ℝ := hM.1.eigenvalues
  have hlam : ∀ r, 0 ≤ lam r := fun r => hM.eigenvalues_nonneg r
  have hstar : star U = Uᵀ := rfl
  have hUUt : U * Uᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hM1 : M = U * Matrix.diagonal lam * Uᵀ := by
    have hsp := hM.1.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, U, lam, hstar] using hsp
  refine ⟨U, lam, hlam, hUUt, hUtU, fun k => ?_⟩
  induction k with
  | zero =>
    simp [hUUt]
  | succ k ih =>
    rw [pow_succ, ih, hM1]
    have hd : (fun r => lam r ^ k * lam r) = (fun r => lam r ^ (k + 1)) :=
      funext fun r => (pow_succ (lam r) k).symm
    calc (U * Matrix.diagonal (fun r => lam r ^ k) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
        = U * Matrix.diagonal (fun r => lam r ^ k) * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun r => lam r ^ k) * Matrix.diagonal lam) * Uᵀ := by
            rw [hUtU]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun r => lam r ^ (k + 1)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            exact congrArg (fun d => U * Matrix.diagonal d * Uᵀ) hd

lemma unit_vec_pow_le_quad_and_trace {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    {u : Fin N → ℝ} (hu1 : ∑ x : Fin N, u x ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑ x : Fin N, ∑ y : Fin N, u x * M x y * u y) ^ k ≤
      ∑ x : Fin N, ∑ y : Fin N, u x * (M ^ k) x y * u y ∧
    ∑ x : Fin N, ∑ y : Fin N, u x * (M ^ k) x y * u y ≤ (M ^ k).trace := by
  obtain ⟨U, lam, hlam, hUUt, hUtU, hpow⟩ := psd_pow_decomp hM
  let c : Fin N → ℝ := fun r => ∑ x : Fin N, u x * U x r
  have hc_sum : ∑ r : Fin N, c r ^ 2 = 1 := by
    calc ∑ r : Fin N, (∑ x : Fin N, u x * U x r) ^ 2
        = ∑ r : Fin N, ∑ x : Fin N, ∑ y : Fin N, (u x * u y) * (U x r * U y r) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin N, ∑ y : Fin N, (u x * u y) * ((U * Uᵀ) x y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, Matrix.mul_apply]
            rfl
      _ = ∑ x : Fin N, u x ^ 2 := by
            rw [hUUt]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single x]
            · simp [sq]
            · intro y _ hyx; simp [Matrix.one_apply_ne (Ne.symm hyx)]
            · intro hx; exact absurd (Finset.mem_univ x) hx
      _ = 1 := hu1
  have hquad_eq : ∀ m : ℕ, ∑ x : Fin N, ∑ y : Fin N, u x * (M ^ m) x y * u y =
      ∑ r : Fin N, c r ^ 2 * lam r ^ m := by
    intro m
    rw [hpow m]
    have hentry : ∀ x y : Fin N,
        (U * Matrix.diagonal (fun r => lam r ^ m) * Uᵀ) x y =
          ∑ r : Fin N, lam r ^ m * U x r * U y r := by
      intro x y
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      ring
    simp_rw [hentry, Finset.mul_sum, Finset.sum_mul]
    calc ∑ x : Fin N, ∑ y : Fin N, ∑ r : Fin N, u x * (lam r ^ m * U x r * U y r) * u y
        = ∑ x : Fin N, ∑ r : Fin N, ∑ y : Fin N, u x * (lam r ^ m * U x r * U y r) * u y :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ r : Fin N, ∑ x : Fin N, ∑ y : Fin N, lam r ^ m * (u x * U x r) * (u y * U y r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ r : Fin N, c r ^ 2 * lam r ^ m := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp [c]
            symm
            calc (∑ x : Fin N, u x * U x r) ^ 2 * lam r ^ m
                = ((∑ x : Fin N, u x * U x r) * (∑ y : Fin N, u y * U y r)) * lam r ^ m := by
                  rw [sq]
              _ = ∑ x : Fin N, ((u x * U x r) * (∑ y : Fin N, u y * U y r)) * lam r ^ m := by
                  rw [Finset.sum_mul, Finset.sum_mul]
              _ = ∑ x : Fin N, ∑ y : Fin N, lam r ^ m * (u x * U x r) * (u y * U y r) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun y _ => by ring
  have htrace_eq : (M ^ k).trace = ∑ r : Fin N, lam r ^ k := by
    rw [hpow k, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have h1 := hquad_eq 1
  simp only [pow_one] at h1
  rw [h1, hquad_eq k, htrace_eq]
  refine ⟨prob_pow_le Finset.univ (fun r => c r ^ 2) lam (fun r _ => sq_nonneg _) hc_sum
    (fun r _ => hlam r) hk, ?_⟩
  refine Finset.sum_le_sum fun r _ => ?_
  have hcr_le : c r ^ 2 ≤ 1 := by
    rw [← hc_sum]
    exact Finset.single_le_sum (fun s _ => sq_nonneg (c s)) (Finset.mem_univ r)
  calc c r ^ 2 * lam r ^ k ≤ 1 * lam r ^ k :=
        mul_le_mul_of_nonneg_right hcr_le (pow_nonneg (hlam r) k)
    _ = lam r ^ k := one_mul _

lemma p123_ge_k23 {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef) :
    ∑ x : Fin N, ∑ y : Fin N, ((A ^ 2) x y) ^ 3 ≤
      ∑ x : Fin N, ∑ y : Fin N, A x y * (A ^ 2) x y * (A ^ 3) x y := by
  obtain ⟨U, lam, hlam, _, _, hpow⟩ := psd_pow_decomp hA
  have hentry : ∀ m : ℕ, ∀ x y : Fin N,
      (A ^ m) x y = ∑ r : Fin N, lam r ^ m * U x r * U y r := by
    intro m x y
    rw [hpow m, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  let W : (Fin N × Fin N × Fin N) → ℝ := fun q =>
    (∑ x : Fin N, U x q.1 * U x q.2.1 * U x q.2.2) ^ 2
  have hexp : ∀ a b c : ℕ,
      ∑ x : Fin N, ∑ y : Fin N, (A ^ a) x y * (A ^ b) x y * (A ^ c) x y =
        ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N,
          lam r ^ a * lam s ^ b * lam t ^ c * W (r, s, t) := by
    intro a b c
    have htriple : ∀ x y : Fin N,
        (A ^ a) x y * (A ^ b) x y * (A ^ c) x y =
          ∑ q : Fin N × Fin N × Fin N,
            (lam q.1 ^ a * lam q.2.1 ^ b * lam q.2.2 ^ c) *
            (U x q.1 * U x q.2.1 * U x q.2.2) * (U y q.1 * U y q.2.1 * U y q.2.2) := by
      intro x y
      rw [hentry a x y, hentry b x y, hentry c x y, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      calc ((∑ r : Fin N, lam r ^ a * U x r * U y r) *
              (∑ s : Fin N, lam s ^ b * U x s * U y s)) *
              (∑ t : Fin N, lam t ^ c * U x t * U y t)
          = ∑ r : Fin N, ((lam r ^ a * U x r * U y r) *
              (∑ s : Fin N, lam s ^ b * U x s * U y s)) *
              (∑ t : Fin N, lam t ^ c * U x t * U y t) := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N,
              (lam r ^ a * lam s ^ b * lam t ^ c) *
              (U x r * U x s * U x t) * (U y r * U y s * U y t) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            conv_lhs => enter [1]; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [htriple]
    calc ∑ x : Fin N, ∑ y : Fin N, ∑ q : Fin N × Fin N × Fin N,
            (lam q.1 ^ a * lam q.2.1 ^ b * lam q.2.2 ^ c) *
            (U x q.1 * U x q.2.1 * U x q.2.2) * (U y q.1 * U y q.2.1 * U y q.2.2)
        = ∑ x : Fin N, ∑ q : Fin N × Fin N × Fin N, ∑ y : Fin N,
            (lam q.1 ^ a * lam q.2.1 ^ b * lam q.2.2 ^ c) *
            (U x q.1 * U x q.2.1 * U x q.2.2) * (U y q.1 * U y q.2.1 * U y q.2.2) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ q : Fin N × Fin N × Fin N, ∑ x : Fin N, ∑ y : Fin N,
            (lam q.1 ^ a * lam q.2.1 ^ b * lam q.2.2 ^ c) *
            (U x q.1 * U x q.2.1 * U x q.2.2) * (U y q.1 * U y q.2.1 * U y q.2.2) :=
          Finset.sum_comm
      _ = ∑ q : Fin N × Fin N × Fin N,
            (lam q.1 ^ a * lam q.2.1 ^ b * lam q.2.2 ^ c) * W q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp [W]
          symm
          calc (lam q.1 ^ a * lam q.2.1 ^ b * lam q.2.2 ^ c) *
                  (∑ x : Fin N, U x q.1 * U x q.2.1 * U x q.2.2) ^ 2
              = (lam q.1 ^ a * lam q.2.1 ^ b * lam q.2.2 ^ c) *
                  ∑ x : Fin N, (U x q.1 * U x q.2.1 * U x q.2.2) *
                    (∑ y : Fin N, U y q.1 * U y q.2.1 * U y q.2.2) := by
                rw [sq, Finset.sum_mul]
            _ = ∑ x : Fin N, ∑ y : Fin N,
                  (lam q.1 ^ a * lam q.2.1 ^ b * lam q.2.2 ^ c) *
                  (U x q.1 * U x q.2.1 * U x q.2.2) * (U y q.1 * U y q.2.1 * U y q.2.2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N,
            lam r ^ a * lam s ^ b * lam t ^ c * W (r, s, t) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fintype.sum_prod_type]
  have h123 : ∑ x : Fin N, ∑ y : Fin N, A x y * (A ^ 2) x y * (A ^ 3) x y =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, lam r ^ 1 * lam s ^ 2 * lam t ^ 3 * W (r, s, t) := by
    simpa [pow_one] using hexp 1 2 3
  have h222 : ∑ x : Fin N, ∑ y : Fin N, ((A ^ 2) x y) ^ 3 =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, lam r ^ 2 * lam s ^ 2 * lam t ^ 2 * W (r, s, t) := by
    have hcube : ∀ x y : Fin N, ((A ^ 2) x y) ^ 3 = (A ^ 2) x y * (A ^ 2) x y * (A ^ 2) x y :=
      fun _ _ => by ring
    simp_rw [hcube]
    exact hexp 2 2 2
  have h321 : ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N,
        lam r ^ 1 * lam s ^ 2 * lam t ^ 3 * W (r, s, t) =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N,
        lam t ^ 1 * lam s ^ 2 * lam r ^ 3 * W (r, s, t) := by
    calc ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, lam r ^ 1 * lam s ^ 2 * lam t ^ 3 * W (r, s, t)
        = ∑ r : Fin N, ∑ t : Fin N, ∑ s : Fin N, lam r ^ 1 * lam s ^ 2 * lam t ^ 3 * W (r, s, t) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ t : Fin N, ∑ r : Fin N, ∑ s : Fin N, lam r ^ 1 * lam s ^ 2 * lam t ^ 3 * W (r, s, t) :=
          Finset.sum_comm
      _ = ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, lam t ^ 1 * lam s ^ 2 * lam r ^ 3 * W (r, s, t) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          have hWsym : W (t, s, r) = W (r, s, t) := by
            dsimp [W]
            congr 1
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hWsym]
  have hdiff : 0 ≤ 2 * (∑ x : Fin N, ∑ y : Fin N, A x y * (A ^ 2) x y * (A ^ 3) x y) -
      2 * (∑ x : Fin N, ∑ y : Fin N, ((A ^ 2) x y) ^ 3) := by
    have hsplit : 2 * (∑ x : Fin N, ∑ y : Fin N, A x y * (A ^ 2) x y * (A ^ 3) x y) -
        2 * (∑ x : Fin N, ∑ y : Fin N, ((A ^ 2) x y) ^ 3) =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N,
        lam r * lam s ^ 2 * lam t * (lam r - lam t) ^ 2 * W (r, s, t) := by
      rw [two_mul, h123, h222]
      conv_lhs => enter [1, 2]; rw [h321]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit]
    exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun t _ => mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hlam r) (sq_nonneg _)) (hlam t)) (sq_nonneg _))
        (sq_nonneg _)
  linarith


noncomputable def probScaledMat {N : ℕ} (p : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  diagScale A (fun x => √(p x))

lemma probScaledMat_quad {N : ℕ} {p : Fin N → ℝ} (hp : IsProb p) (A : Matrix (Fin N) (Fin N) ℝ) :
    ∑ x : Fin N, ∑ y : Fin N, √(p x) * (probScaledMat p A) x y * √(p y) = wNrm p A := by
  unfold wNrm probScaledMat diagScale
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.of_apply]
  have hx : √(p x) * √(p x) = p x := Real.mul_self_sqrt (hp.1 x)
  have hy : √(p y) * √(p y) = p y := Real.mul_self_sqrt (hp.1 y)
  calc √(p x) * (√(p x) * A x y * √(p y)) * √(p y)
      = (√(p x) * √(p x)) * A x y * (√(p y) * √(p y)) := by ring
    _ = p x * A x y * p y := by rw [hx, hy]

lemma wNrm_sq_le_path2 {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {p : Fin N → ℝ}
    (hA : IsDNN A) (hp : IsProb p) :
    (wNrm p A) ^ 2 ≤ ∑ x : Fin N, ∑ y : Fin N, p x * p y * (∑ z : Fin N, p z * A x z * A z y) := by
  let M := probScaledMat p A
  have hM : M.PosSemidef := (diagScale_isDNN hA (fun x => √(p x)) (fun _ => Real.sqrt_nonneg _)).2.2
  have hu1 : ∑ x : Fin N, (√(p x)) ^ 2 = 1 := by
    rw [← hp.2]
    exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hp.1 x)
  have hquad := (unit_vec_pow_le_quad_and_trace hM hu1 (by omega : 1 ≤ 2)).1
  rw [probScaledMat_quad hp A] at hquad
  refine hquad.trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [sq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp [M, probScaledMat, diagScale]
  have hx := Real.mul_self_sqrt (hp.1 x)
  have hy := Real.mul_self_sqrt (hp.1 y)
  have hz := Real.mul_self_sqrt (hp.1 z)
  calc √(p x) * ((√(p x) * A x z * √(p z)) * (√(p z) * A z y * √(p y))) * √(p y)
      = (√(p x) * √(p x)) * (√(p y) * √(p y)) * ((√(p z) * √(p z)) * A x z * A z y) := by ring
    _ = p x * p y * (p z * A x z * A z y) := by rw [hx, hy, hz]

lemma wNrm_cube_le_path3 {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {p : Fin N → ℝ}
    (hA : IsDNN A) (hp : IsProb p) :
    (wNrm p A) ^ 3 ≤
      ∑ u : Fin N, ∑ w : Fin N,
        (p u * ∑ x : Fin N, p x * A u x) * A u w * (p w * ∑ y : Fin N, p y * A w y) := by
  let M := probScaledMat p A
  have hM : M.PosSemidef := (diagScale_isDNN hA (fun x => √(p x)) (fun _ => Real.sqrt_nonneg _)).2.2
  have hu1 : ∑ x : Fin N, (√(p x)) ^ 2 = 1 := by
    rw [← hp.2]
    exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hp.1 x)
  have hquad := (unit_vec_pow_le_quad_and_trace hM hu1 (by omega : 1 ≤ 3)).1
  rw [probScaledMat_quad hp A] at hquad
  refine hquad.trans_eq ?_
  have hM3 : ∀ x y : Fin N,
      √(p x) * (M ^ 3) x y * √(p y) =
        ∑ u : Fin N, ∑ w : Fin N, p x * p u * p w * p y * A u x * A u w * A w y := by
    intro x y
    have hp3 : M ^ 3 = M * (M * M) := by rw [pow_succ', pow_two]
    rw [hp3, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [M, probScaledMat, diagScale, Matrix.of_apply]
    have hx := Real.mul_self_sqrt (hp.1 x)
    have hy := Real.mul_self_sqrt (hp.1 y)
    have hu := Real.mul_self_sqrt (hp.1 u)
    have hw := Real.mul_self_sqrt (hp.1 w)
    rw [hA.2.1.apply u x]
    calc √(p x) * ((√(p x) * A u x * √(p u)) * ((√(p u) * A u w * √(p w)) *
            (√(p w) * A w y * √(p y)))) * √(p y)
        = (√(p x) * √(p x)) * (√(p u) * √(p u)) * (√(p w) * √(p w)) * (√(p y) * √(p y)) *
            A u x * A u w * A w y := by ring
      _ = p x * p u * p w * p y * A u x * A u w * A w y := by rw [hx, hu, hw, hy]
  simp_rw [hM3]
  calc ∑ x : Fin N, ∑ y : Fin N, ∑ u : Fin N, ∑ w : Fin N,
          p x * p u * p w * p y * A u x * A u w * A w y
      = ∑ x : Fin N, ∑ u : Fin N, ∑ y : Fin N, ∑ w : Fin N,
          p x * p u * p w * p y * A u x * A u w * A w y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u : Fin N, ∑ x : Fin N, ∑ w : Fin N, ∑ y : Fin N,
          p x * p u * p w * p y * A u x * A u w * A w y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u : Fin N, ∑ w : Fin N, ∑ x : Fin N, ∑ y : Fin N,
          p x * p u * p w * p y * A u x * A u w * A w y :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u : Fin N, ∑ w : Fin N,
          (p u * ∑ x : Fin N, p x * A u x) * A u w * (p w * ∑ y : Fin N, p y * A w y) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        symm
        calc (p u * ∑ x : Fin N, p x * A u x) * A u w * (p w * ∑ y : Fin N, p y * A w y)
            = (∑ x : Fin N, p u * (p x * A u x) * A u w) * (p w * ∑ y : Fin N, p y * A w y) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ x : Fin N, (p u * (p x * A u x) * A u w) * (p w * ∑ y : Fin N, p y * A w y) :=
              Finset.sum_mul _ _ _
          _ = ∑ x : Fin N, ∑ y : Fin N, p x * p u * p w * p y * A u x * A u w * A w y := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring

def E_K2 : Finset (Fin 2 × Fin 2) := {(0, 1)}
def E_C3 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (0, 2)}
def E_C4 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 3), (0, 3)}
def E_C5 : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
def E_K4e : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)}
def E_bowtie : Finset (Fin 5 × Fin 5) := {(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)}
def E_K23 : Finset (Fin 5 × Fin 5) := {(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)}
def E_P123 : Finset (Fin 5 × Fin 5) := {(0, 1), (0, 2), (1, 3), (0, 4), (2, 4), (3, 4)}
def E_G26 : Finset (Fin 5 × Fin 5) := {(0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)}

lemma card_E_K2 : E_K2.card = 1 := by decide
lemma card_E_C3 : E_C3.card = 3 := by decide
lemma card_E_C4 : E_C4.card = 4 := by decide
lemma card_E_C5 : E_C5.card = 5 := by decide
lemma card_E_K4e : E_K4e.card = 5 := by decide
lemma card_E_bowtie : E_bowtie.card = 6 := by decide
lemma card_E_K23 : E_K23.card = 6 := by decide
lemma card_E_P123 : E_P123.card = 6 := by decide
lemma card_E_G26 : E_G26.card = 7 := by decide

lemma isUpper_E_K2 : IsUpperSimple E_K2 := by unfold IsUpperSimple; decide
lemma isUpper_E_C3 : IsUpperSimple E_C3 := by unfold IsUpperSimple; decide
lemma isUpper_E_C4 : IsUpperSimple E_C4 := by unfold IsUpperSimple; decide
lemma isUpper_E_C5 : IsUpperSimple E_C5 := by unfold IsUpperSimple; decide
lemma isUpper_E_K4e : IsUpperSimple E_K4e := by unfold IsUpperSimple; decide
lemma isUpper_E_bowtie : IsUpperSimple E_bowtie := by unfold IsUpperSimple; decide
lemma isUpper_E_K23 : IsUpperSimple E_K23 := by unfold IsUpperSimple; decide
lemma isUpper_E_P123 : IsUpperSimple E_P123 := by unfold IsUpperSimple; decide
lemma isUpper_E_G26 : IsUpperSimple E_G26 := by unfold IsUpperSimple; decide

lemma weightGood_C3 : WeightGood E_C3 := by
  intro N _ A p hA hp
  rw [card_E_C3]
  let M := probScaledMat p A
  have hM : M.PosSemidef := (diagScale_isDNN hA (fun x => √(p x)) (fun _ => Real.sqrt_nonneg _)).2.2
  have hu1 : ∑ x : Fin N, (√(p x)) ^ 2 = 1 := by
    rw [← hp.2]; exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hp.1 x)
  rcases unit_vec_pow_le_quad_and_trace hM hu1 (by omega : 1 ≤ 3) with ⟨h1, h2⟩
  rw [probScaledMat_quad hp A] at h1
  refine (h1.trans h2).trans_eq ?_
  unfold wHom
  rw [sum_fin3]
  have hp3 : M ^ 3 = M * (M * M) := by rw [pow_succ', pow_two]
  rw [hp3, Matrix.trace]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  have h0 := Real.mul_self_sqrt (hp.1 x₀)
  have h1' := Real.mul_self_sqrt (hp.1 x₁)
  have h2' := Real.mul_self_sqrt (hp.1 x₂)
  have hprodE : ∏ e ∈ E_C3, A (![x₀, x₁, x₂] e.1) (![x₀, x₁, x₂] e.2) =
      A x₀ x₁ * A x₁ x₂ * A x₀ x₂ := by
    simp [E_C3]
    ring
  have hprodP : ∏ k : Fin 3, p (![x₀, x₁, x₂] k) = p x₀ * p x₁ * p x₂ := by
    rw [Fin.prod_univ_three]
    simp [mul_assoc]
  rw [hprodE, hprodP]
  simp only [M, probScaledMat, diagScale, Matrix.of_apply]
  rw [hA.2.1.apply x₀ x₂]
  calc (√(p x₀) * A x₀ x₁ * √(p x₁)) * ((√(p x₁) * A x₁ x₂ * √(p x₂)) * (√(p x₂) * A x₀ x₂ * √(p x₀)))
      = (√(p x₀) * √(p x₀)) * (√(p x₁) * √(p x₁)) * (√(p x₂) * √(p x₂)) *
          (A x₀ x₁ * A x₁ x₂ * A x₀ x₂) := by ring
    _ = (p x₀ * p x₁ * p x₂) * (A x₀ x₁ * A x₁ x₂ * A x₀ x₂) := by rw [h0, h1', h2']

lemma weightGood_C4 : WeightGood E_C4 := by
  intro N _ A p hA hp
  rw [card_E_C4]
  let M := probScaledMat p A
  have hM : M.PosSemidef := (diagScale_isDNN hA (fun x => √(p x)) (fun _ => Real.sqrt_nonneg _)).2.2
  have hu1 : ∑ x : Fin N, (√(p x)) ^ 2 = 1 := by
    rw [← hp.2]; exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hp.1 x)
  rcases unit_vec_pow_le_quad_and_trace hM hu1 (by omega : 1 ≤ 4) with ⟨h1, h2⟩
  rw [probScaledMat_quad hp A] at h1
  refine (h1.trans h2).trans_eq ?_
  unfold wHom
  rw [sum_fin4]
  have hp4 : M ^ 4 = M * (M * (M * M)) := by simp [pow_succ']
  rw [hp4, Matrix.trace]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  have h0 := Real.mul_self_sqrt (hp.1 x₀)
  have h1' := Real.mul_self_sqrt (hp.1 x₁)
  have h2' := Real.mul_self_sqrt (hp.1 x₂)
  have h3' := Real.mul_self_sqrt (hp.1 x₃)
  have hprodE : ∏ e ∈ E_C4, A (![x₀, x₁, x₂, x₃] e.1) (![x₀, x₁, x₂, x₃] e.2) =
      A x₀ x₁ * A x₁ x₂ * A x₂ x₃ * A x₀ x₃ := by
    simp [E_C4]
    ring
  have hprodP : ∏ k : Fin 4, p (![x₀, x₁, x₂, x₃] k) = p x₀ * p x₁ * p x₂ * p x₃ := by
    rw [Fin.prod_univ_four]
    simp [mul_assoc]
  rw [hprodE, hprodP]
  simp only [M, probScaledMat, diagScale, Matrix.of_apply]
  rw [hA.2.1.apply x₀ x₃]
  calc (√(p x₀) * A x₀ x₁ * √(p x₁)) *
        ((√(p x₁) * A x₁ x₂ * √(p x₂)) * ((√(p x₂) * A x₂ x₃ * √(p x₃)) * (√(p x₃) * A x₀ x₃ * √(p x₀))))
      = (√(p x₀) * √(p x₀)) * (√(p x₁) * √(p x₁)) * (√(p x₂) * √(p x₂)) * (√(p x₃) * √(p x₃)) *
          (A x₀ x₁ * A x₁ x₂ * A x₂ x₃ * A x₀ x₃) := by ring
    _ = (p x₀ * p x₁ * p x₂ * p x₃) * (A x₀ x₁ * A x₁ x₂ * A x₂ x₃ * A x₀ x₃) := by
          rw [h0, h1', h2', h3']

lemma weightGood_C5 : WeightGood E_C5 := by
  intro N _ A p hA hp
  rw [card_E_C5]
  let M := probScaledMat p A
  have hM : M.PosSemidef := (diagScale_isDNN hA (fun x => √(p x)) (fun _ => Real.sqrt_nonneg _)).2.2
  have hu1 : ∑ x : Fin N, (√(p x)) ^ 2 = 1 := by
    rw [← hp.2]; exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hp.1 x)
  rcases unit_vec_pow_le_quad_and_trace hM hu1 (by omega : 1 ≤ 5) with ⟨h1, h2⟩
  rw [probScaledMat_quad hp A] at h1
  refine (h1.trans h2).trans_eq ?_
  unfold wHom
  rw [sum_fin5]
  have hp5 : M ^ 5 = M * (M * (M * (M * M))) := by simp [pow_succ']
  rw [hp5, Matrix.trace]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  have h0 := Real.mul_self_sqrt (hp.1 x₀)
  have h1' := Real.mul_self_sqrt (hp.1 x₁)
  have h2' := Real.mul_self_sqrt (hp.1 x₂)
  have h3' := Real.mul_self_sqrt (hp.1 x₃)
  have h4' := Real.mul_self_sqrt (hp.1 x₄)
  have hprodE : ∏ e ∈ E_C5, A (![x₀, x₁, x₂, x₃, x₄] e.1) (![x₀, x₁, x₂, x₃, x₄] e.2) =
      A x₀ x₁ * A x₁ x₂ * A x₂ x₃ * A x₃ x₄ * A x₀ x₄ := by
    simp [E_C5]
    ring
  have hprodP : ∏ k : Fin 5, p (![x₀, x₁, x₂, x₃, x₄] k) =
      p x₀ * p x₁ * p x₂ * p x₃ * p x₄ := by
    rw [Fin.prod_univ_five]
    simp [mul_assoc]
  rw [hprodE, hprodP]
  simp only [M, probScaledMat, diagScale, Matrix.of_apply]
  rw [hA.2.1.apply x₀ x₄]
  calc (√(p x₀) * A x₀ x₁ * √(p x₁)) *
        ((√(p x₁) * A x₁ x₂ * √(p x₂)) *
          ((√(p x₂) * A x₂ x₃ * √(p x₃)) *
            ((√(p x₃) * A x₃ x₄ * √(p x₄)) * (√(p x₄) * A x₀ x₄ * √(p x₀)))))
      = (√(p x₀) * √(p x₀)) * (√(p x₁) * √(p x₁)) * (√(p x₂) * √(p x₂)) *
          (√(p x₃) * √(p x₃)) * (√(p x₄) * √(p x₄)) *
          (A x₀ x₁ * A x₁ x₂ * A x₂ x₃ * A x₃ x₄ * A x₀ x₄) := by ring
    _ = (p x₀ * p x₁ * p x₂ * p x₃ * p x₄) *
          (A x₀ x₁ * A x₁ x₂ * A x₂ x₃ * A x₃ x₄ * A x₀ x₄) := by
          rw [h0, h1', h2', h3', h4']


lemma extraGood_K2 : ExtraGood E_K2 := by
  refine ⟨by rw [card_E_K2], fun N _ A p f hA hp hf => ?_⟩
  rw [card_E_K2, pow_one]
  simp only [Nat.cast_one, mul_one]
  let g : Fin N → ℝ := fun x => (f 0 x * f 1 x) ^ (1 / (2 : ℝ))
  have hg_eq : ∀ x, (∏ k : Fin 2, f k x) ^ (1 / (2 : ℝ)) = g x := by
    intro x; rw [Fin.prod_univ_two]
  simp_rw [hg_eq]
  let a : Fin N → Fin N → ℝ := fun x y => (f 0 x * f 1 y) ^ (1 / (2 : ℝ))
  have ha_sq : ∀ x y, a x y ^ 2 = f 0 x * f 1 y := by
    intro x y
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hf 0 x) (hf 1 y))]
    norm_num
  have ha_mul : ∀ x y, a x y * a y x = g x * g y := by
    intro x y
    dsimp [a, g]
    rw [← Real.mul_rpow (mul_nonneg (hf 0 x) (hf 1 y)) (mul_nonneg (hf 0 y) (hf 1 x)),
      show (f 0 x * f 1 y) * (f 0 y * f 1 x) = (f 0 x * f 1 x) * (f 0 y * f 1 y) by ring,
      Real.mul_rpow (mul_nonneg (hf 0 x) (hf 1 x)) (mul_nonneg (hf 0 y) (hf 1 y))]
  have hrhs_eq : (∑ v : Fin 2 → Fin N, (∏ k : Fin 2, p (v k) * f k (v k)) *
        (∏ e ∈ E_K2, A (v e.1) (v e.2))) =
      ∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * a x y ^ 2 := by
    rw [sum_fin2]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_two, ha_sq x y]
    simp [E_K2]
    ring
  have hrhs_sym : (∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * a x y ^ 2) =
      ∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * a y x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hA.2.1.apply y x]
    ring
  have hlhs_eq : wNrm p (diagScale A g) =
      ∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * (a x y * a y x) := by
    unfold wNrm diagScale
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.of_apply, ha_mul x y]
    ring
  rw [hrhs_eq, hlhs_eq]
  have hdiff : 0 ≤ 2 * (∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * a x y ^ 2) -
      2 * (∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * (a x y * a y x)) := by
    have hsplit : 2 * (∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * a x y ^ 2) -
        2 * (∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * (a x y * a y x)) =
      ∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * (a x y - a y x) ^ 2 := by
      rw [two_mul]
      conv_lhs => enter [1, 2]; rw [hrhs_sym]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsplit]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hp.1 x) (hp.1 y)) (hA.1 x y)) (sq_nonneg _)
  linarith

private lemma extraGood_cycle_gen {n : ℕ} [NeZero n] (hn : 1 ≤ n) {E : Finset (Fin n × Fin n)}
    (hcard : E.card = n) (hE : IsUpperSimple E) (hgood : WeightGood E)
    (hcyc : ∀ r : Fin n, permEdges (Equiv.addRight r) E = E)
    (hprod2 : ∀ (M : ℕ) (d : Fin M → ℝ) (v : Fin n → Fin M),
      ∏ e ∈ E, (d (v e.1) * d (v e.2)) = ∏ k : Fin n, (d (v k)) ^ 2) :
    ExtraGood E := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by omega, fun N hN A p f hA hp hf => ?_⟩
  rw [hcard]
  let g : Fin N → ℝ := fun x => (∏ j : Fin n, f j x) ^ (1 / (2 * (n : ℝ)))
  have hg_nn : ∀ x, 0 ≤ g x := fun x => Real.rpow_nonneg (Finset.prod_nonneg fun j _ => hf j x) _
  have hg_sq : ∀ x, g x ^ 2 = (∏ j : Fin n, f j x) ^ (1 / (n : ℝ)) := by
    intro x
    dsimp [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun j _ => hf j x)]
    congr 1
    push_cast
    field_simp
  let S : ℝ := ∑ v : Fin n → Fin N, (∏ k : Fin n, p (v k) * f k (v k)) *
    (∏ e ∈ E, A (v e.1) (v e.2))
  have hS_shift : ∀ r : Fin n, S = ∑ v : Fin n → Fin N,
      ((∏ k : Fin n, p (v k)) * (∏ e ∈ E, A (v e.1) (v e.2))) *
        (∏ k : Fin n, f (k - r) (v k)) := by
    intro r
    dsimp [S]
    let σ : Equiv.Perm (Fin n) := Equiv.addRight r
    conv_lhs => rw [← Equiv.sum_comp (permVecEquiv σ)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [permVecEquiv_apply]
    have hedge : ∏ e ∈ E, A (v (σ e.1)) (v (σ e.2)) = ∏ e ∈ E, A (v e.1) (v e.2) := by
      have hp := prod_permEdges σ hE hA.2.1 v
      rw [hcyc r] at hp
      exact hp.symm
    have hp_prod : ∏ k : Fin n, (p (v (σ k)) * f k (v (σ k))) =
        (∏ k : Fin n, p (v k)) * (∏ k : Fin n, f (k - r) (v k)) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      · exact Equiv.prod_comp σ (fun k => p (v k))
      · rw [← Equiv.prod_comp σ (fun k => f (k - r) (v k))]
        refine Finset.prod_congr rfl fun k _ => by simp [σ]
    rw [hp_prod, hedge]
    ring
  let μ : (Fin n → Fin N) → ℝ := fun v =>
    (∏ k : Fin n, p (v k)) * (∏ e ∈ E, A (v e.1) (v e.2))
  have hμ_nn : ∀ v ∈ (Finset.univ : Finset (Fin n → Fin N)), 0 ≤ μ v := fun v _ =>
    mul_nonneg (Finset.prod_nonneg fun k _ => hp.1 (v k))
      (Finset.prod_nonneg fun e _ => hA.1 (v e.1) (v e.2))
  let w : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hw_nn : ∀ r ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w r := fun _ _ => by dsimp [w]; positivity
  have hw1 : ∑ r : Fin n, w r = 1 := by simp [w, hn_pos.ne']
  let F : Fin n → (Fin n → Fin N) → ℝ := fun r v => ∏ k : Fin n, f (k - r) (v k)
  have hF_nn : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ v ∈ (Finset.univ : Finset (Fin n → Fin N)),
      0 ≤ F r v := fun r _ v _ => Finset.prod_nonneg fun k _ => hf (k - r) (v k)
  have hhold := finset_multi_holder Finset.univ Finset.univ μ w F hμ_nn hw_nn hw1 hF_nn
  have hrhs_hold : (∏ r : Fin n, (∑ v : Fin n → Fin N, μ v * F r v) ^ (w r)) = S := by
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ => mul_nonneg
      (Finset.prod_nonneg fun k _ => mul_nonneg (hp.1 (v k)) (hf k (v k)))
      (Finset.prod_nonneg fun e _ => hA.1 (v e.1) (v e.2))
    have hall : ∀ r ∈ (Finset.univ : Finset (Fin n)),
        (∑ v : Fin n → Fin N, μ v * F r v) ^ (w r) = S ^ (1 / (n : ℝ)) := by
      intro r _
      rw [← hS_shift r]
    rw [Finset.prod_congr rfl hall, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul hS_nn, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hlhs_hold : (∑ v : Fin n → Fin N, μ v * ∏ r : Fin n, (F r v) ^ (w r)) =
      wHom E p (diagScale A g) := by
    unfold wHom
    refine Finset.sum_congr rfl fun v _ => ?_
    have hF_prod : ∏ r : Fin n, (F r v) ^ (w r) = ∏ k : Fin n, (g (v k)) ^ 2 := by
      dsimp [F, w]
      rw [Real.finsetProd_rpow _ _ (fun r _ => Finset.prod_nonneg fun k _ => hf (k - r) (v k)),
        Finset.prod_comm]
      have hinner : ∀ k : Fin n, ∏ r : Fin n, f (k - r) (v k) = ∏ j : Fin n, f j (v k) :=
        fun k => Equiv.prod_comp (Equiv.subLeft k) (fun j => f j (v k))
      simp_rw [hinner]
      rw [← Real.finsetProd_rpow _ _ (fun k _ => Finset.prod_nonneg fun j _ => hf j (v k))]
      exact Finset.prod_congr rfl fun k _ => (hg_sq (v k)).symm
    have hscale_prod : ∏ e ∈ E, (diagScale A g) (v e.1) (v e.2) =
        (∏ e ∈ E, A (v e.1) (v e.2)) * (∏ k : Fin n, (g (v k)) ^ 2) := by
      have heq : ∀ e ∈ E, (diagScale A g) (v e.1) (v e.2) =
          A (v e.1) (v e.2) * (g (v e.1) * g (v e.2)) := fun e _ => by
        simp only [diagScale, Matrix.of_apply]; ring
      rw [Finset.prod_congr rfl heq, Finset.prod_mul_distrib, hprod2 N g v]
    rw [hF_prod]
    dsimp [μ]
    rw [mul_assoc, hscale_prod]
  rw [hrhs_hold, hlhs_hold] at hhold
  have hwg := hgood N hN (diagScale A g) p (diagScale_isDNN hA g hg_nn) hp
  rw [hcard] at hwg
  exact hwg.trans hhold

lemma extraGood_C3 : ExtraGood E_C3 := by
  refine extraGood_cycle_gen (by omega) card_E_C3 isUpper_E_C3 weightGood_C3 ?_ ?_
  · intro r
    fin_cases r <;> decide
  · intro M d v
    rw [Fin.prod_univ_three]
    simp [E_C3]
    ring

lemma extraGood_C4 : ExtraGood E_C4 := by
  refine extraGood_cycle_gen (by omega) card_E_C4 isUpper_E_C4 weightGood_C4 ?_ ?_
  · intro r
    fin_cases r <;> decide
  · intro M d v
    rw [Fin.prod_univ_four]
    simp [E_C4]
    ring

def addLeaf {n : ℕ} (E : Finset (Fin n × Fin n)) (w0 : Fin n) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  insert (w0.castSucc, Fin.last n) (E.image (fun e => (e.1.castSucc, e.2.castSucc)))

lemma addLeaf_card {n : ℕ} {E : Finset (Fin n × Fin n)} (w0 : Fin n) :
    (addLeaf E w0).card = E.card + 1 := by
  unfold addLeaf
  have hnotMem : (w0.castSucc, Fin.last n) ∉ E.image (fun e => (e.1.castSucc, e.2.castSucc)) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨e, _, heq⟩
    exact (Fin.castSucc_lt_last e.2).ne (Prod.ext_iff.mp heq).2
  have hinj : Function.Injective (fun e : Fin n × Fin n => (e.1.castSucc, e.2.castSucc)) :=
    fun _ _ h => Prod.ext (Fin.castSucc_injective n (Prod.ext_iff.mp h).1)
      (Fin.castSucc_injective n (Prod.ext_iff.mp h).2)
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective E hinj]

lemma addLeaf_isUpperSimple {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : IsUpperSimple E)
    (w0 : Fin n) : IsUpperSimple (addLeaf E w0) := by
  intro e' he'
  rcases Finset.mem_insert.mp he' with rfl | hmem
  · exact Fin.castSucc_lt_last w0
  · rcases Finset.mem_image.mp hmem with ⟨e, he, rfl⟩
    exact Fin.castSucc_lt_castSucc_iff.mpr (hE e he)

lemma extraGood_add_leaf {n : ℕ} {E : Finset (Fin n × Fin n)} (hgood : ExtraGood E)
    (w0 : Fin n) : ExtraGood (addLeaf E w0) := by
  set e₀ := E.card
  have he₀_pos : 1 ≤ e₀ := hgood.1
  set e := e₀ + 1
  have he_pos : (0 : ℝ) < e := by positivity
  have he₀_rpos : (0 : ℝ) < e₀ := by exact_mod_cast he₀_pos
  refine ⟨by rw [addLeaf_card]; omega, fun N hN A p f hA hp hf => ?_⟩
  rw [addLeaf_card]
  change (wNrm p (diagScale A (fun x => (∏ k : Fin (n + 1), f k x) ^ (1 / (2 * (e : ℝ)))))) ^ e ≤ _
  let q : Fin N → ℝ := f (Fin.last n)
  have hq_nn : ∀ x, 0 ≤ q x := fun x => hf (Fin.last n) x
  let Aq : Fin N → ℝ := fun x => ∑ z : Fin N, p z * A x z * q z
  have hAq_nn : ∀ x, 0 ≤ Aq x := fun x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hp.1 z) (hA.1 x z)) (hq_nn z)
  let P : Fin N → ℝ := fun x => ∏ k : Fin n, f k.castSucc x
  have hP_nn : ∀ x, 0 ≤ P x := fun x => Finset.prod_nonneg fun k _ => hf k.castSucc x
  let f' : Fin n → Fin N → ℝ := fun k x =>
    if k = w0 then f k.castSucc x * Aq x else f k.castSucc x
  have hf'_nn : ∀ k x, 0 ≤ f' k x := by
    intro k x; dsimp [f']; split_ifs
    · exact mul_nonneg (hf k.castSucc x) (hAq_nn x)
    · exact hf k.castSucc x
  have hf'_prod : ∀ x, ∏ k : Fin n, f' k x = P x * Aq x := by
    intro x
    have hsplit : ∀ k : Fin n, f' k x = f k.castSucc x * (if k = w0 then Aq x else 1) := by
      intro k; dsimp [f']; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ w0 (fun _ => Aq x)]
    simp [P]
  let h : Fin N → ℝ := fun x => (P x * Aq x) ^ (1 / (2 * (e₀ : ℝ)))
  have hbase := hgood.2 N hN A p f' hA hp hf'_nn
  simp_rw [hf'_prod] at hbase
  change (wNrm p (diagScale A h)) ^ e₀ ≤ _ at hbase
  have hrhs_leaf : (∑ v : Fin n → Fin N, (∏ k : Fin n, p (v k) * f' k (v k)) *
        (∏ ed ∈ E, A (v ed.1) (v ed.2))) =
      ∑ v : Fin (n + 1) → Fin N, (∏ k : Fin (n + 1), p (v k) * f k (v k)) *
        (∏ ed ∈ addLeaf E w0, A (v ed.1) (v ed.2)) := by
    rw [sum_fin_snoc]
    refine Finset.sum_congr rfl fun v' _ => ?_
    have hnotMem : (w0.castSucc, Fin.last n) ∉ E.image (fun ed => (ed.1.castSucc, ed.2.castSucc)) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨ed, _, heq⟩
      exact (Fin.castSucc_lt_last ed.2).ne (Prod.ext_iff.mp heq).2
    have hinj : Function.Injective (fun ed : Fin n × Fin n => (ed.1.castSucc, ed.2.castSucc)) :=
      fun _ _ hh => Prod.ext (Fin.castSucc_injective n (Prod.ext_iff.mp hh).1)
        (Fin.castSucc_injective n (Prod.ext_iff.mp hh).2)
    have hpf' : ∏ k : Fin n, (p (v' k) * f' k (v' k)) =
        (∏ k : Fin n, p (v' k) * f k.castSucc (v' k)) * Aq (v' w0) := by
      have hsp : ∀ k : Fin n, p (v' k) * f' k (v' k) =
          (p (v' k) * f k.castSucc (v' k)) * (if k = w0 then Aq (v' w0) else 1) := by
        intro k; dsimp [f']; split_ifs with hk
        · subst hk; ring
        · ring
      simp_rw [hsp]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ w0 (fun _ => Aq (v' w0))]
      simp
    rw [hpf']
    have hsum_z : ∑ z : Fin N,
          (∏ k : Fin (n + 1), p (Fin.snoc (α := fun _ => Fin N) v' z k) *
            f k (Fin.snoc (α := fun _ => Fin N) v' z k)) *
            (∏ ed ∈ addLeaf E w0,
              A (Fin.snoc (α := fun _ => Fin N) v' z ed.1)
                (Fin.snoc (α := fun _ => Fin N) v' z ed.2)) =
        ((∏ k : Fin n, p (v' k) * f k.castSucc (v' k)) *
          (∏ ed ∈ E, A (v' ed.1) (v' ed.2))) * Aq (v' w0) := by
      dsimp [Aq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      unfold addLeaf
      rw [Finset.prod_insert hnotMem, Finset.prod_image (fun a _ b _ hh => hinj hh)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      dsimp [q]
      ring
    rw [hsum_z]
    ring
  rw [hrhs_leaf] at hbase
  let g : Fin N → ℝ := fun x => (P x * q x) ^ (1 / (2 * (e : ℝ)))
  have hg_def : ∀ x, (∏ k : Fin (n + 1), f k x) ^ (1 / (2 * (e : ℝ))) = g x := by
    intro x
    rw [Fin.prod_univ_castSucc]
  simp_rw [hg_def]
  let μ : (Fin N × Fin N) → ℝ := fun xy => p xy.1 * p xy.2 * A xy.1 xy.2
  have hμ_nn : ∀ xy ∈ (Finset.univ : Finset (Fin N × Fin N)), 0 ≤ μ xy := fun xy _ =>
    mul_nonneg (mul_nonneg (hp.1 xy.1) (hp.1 xy.2)) (hA.1 xy.1 xy.2)
  let w : Fin 3 → ℝ := fun k => if k = 0 then (e₀ : ℝ) / e else 1 / (2 * (e : ℝ))
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w k := by
    intro k _; fin_cases k <;> dsimp [w] <;> positivity
  have hw1 : ∑ k : Fin 3, w k = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [w]
    have he_eq : (e : ℝ) = (e₀ : ℝ) + 1 := by push_cast [e]; rfl
    field_simp
    linarith
  let F : Fin 3 → (Fin N × Fin N) → ℝ := fun k =>
    if k = 0 then fun xy => h xy.1 * h xy.2
    else if k = 1 then fun xy => if Aq xy.1 = 0 then 0 else q xy.2 / Aq xy.1
    else fun xy => if Aq xy.2 = 0 then 0 else q xy.1 / Aq xy.2
  have hF_nn : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      ∀ xy ∈ (Finset.univ : Finset (Fin N × Fin N)), 0 ≤ F k xy := by
    intro k _ xy _
    have hh_nn : ∀ x, 0 ≤ h x := fun x => Real.rpow_nonneg (mul_nonneg (hP_nn x) (hAq_nn x)) _
    fin_cases k <;> dsimp [F]
    · exact mul_nonneg (hh_nn xy.1) (hh_nn xy.2)
    · split_ifs
      · exact le_rfl
      · exact div_nonneg (hq_nn xy.2) (hAq_nn xy.1)
    · split_ifs
      · exact le_rfl
      · exact div_nonneg (hq_nn xy.1) (hAq_nn xy.2)
  have hpt : ∀ xy : Fin N × Fin N,
      μ xy * (g xy.1 * g xy.2) ≤ μ xy * ∏ k : Fin 3, (F k xy) ^ (w k) := by
    intro ⟨x, y⟩
    have hg_nn : ∀ u, 0 ≤ g u := fun u => Real.rpow_nonneg (mul_nonneg (hP_nn u) (hq_nn u)) _
    have hlhs_nn : 0 ≤ μ (x, y) * (g x * g y) :=
      mul_nonneg (hμ_nn (x, y) (Finset.mem_univ _)) (mul_nonneg (hg_nn x) (hg_nn y))
    by_cases hpos : 0 < μ (x, y) * (g x * g y)
    · refine le_of_eq ?_
      congr 1
      have hμ_pos : 0 < p x * p y * A x y := pos_of_mul_pos_left hpos (mul_nonneg (hg_nn x) (hg_nn y))
      have hgg_pos : 0 < g x * g y := pos_of_mul_pos_right hpos (hμ_nn (x, y) (Finset.mem_univ _))
      have hpx_pos : 0 < p x := pos_of_mul_pos_left (pos_of_mul_pos_left hμ_pos (hA.1 x y)) (hp.1 y)
      have hpy_pos : 0 < p y := pos_of_mul_pos_right (pos_of_mul_pos_left hμ_pos (hA.1 x y)) (hp.1 x)
      have hAxy_pos : 0 < A x y := pos_of_mul_pos_right hμ_pos (mul_nonneg (hp.1 x) (hp.1 y))
      have hgx_pos : 0 < g x := pos_of_mul_pos_left hgg_pos (hg_nn y)
      have hgy_pos : 0 < g y := pos_of_mul_pos_right hgg_pos (hg_nn x)
      have hexp_ne : (1 / (2 * (e : ℝ))) ≠ 0 := by positivity
      have hPxqx_pos : 0 < P x * q x := by
        by_contra hle
        have h0 : P x * q x = 0 := le_antisymm (not_lt.mp hle) (mul_nonneg (hP_nn x) (hq_nn x))
        have hg0 : g x = 0 := by dsimp [g]; rw [h0, Real.zero_rpow hexp_ne]
        linarith
      have hPyqy_pos : 0 < P y * q y := by
        by_contra hle
        have h0 : P y * q y = 0 := le_antisymm (not_lt.mp hle) (mul_nonneg (hP_nn y) (hq_nn y))
        have hg0 : g y = 0 := by dsimp [g]; rw [h0, Real.zero_rpow hexp_ne]
        linarith
      have hPx_pos : 0 < P x := pos_of_mul_pos_left hPxqx_pos (hq_nn x)
      have hqx_pos : 0 < q x := pos_of_mul_pos_right hPxqx_pos (hP_nn x)
      have hPy_pos : 0 < P y := pos_of_mul_pos_left hPyqy_pos (hq_nn y)
      have hqy_pos : 0 < q y := pos_of_mul_pos_right hPyqy_pos (hP_nn y)
      have hAqx_pos : 0 < Aq x := lt_of_lt_of_le (by positivity : 0 < p y * A x y * q y)
        (Finset.single_le_sum (fun z _ => mul_nonneg (mul_nonneg (hp.1 z) (hA.1 x z)) (hq_nn z))
          (Finset.mem_univ y))
      have hAqy_pos : 0 < Aq y := by
        have hAyx : 0 < p x * A y x * q x := by rw [hA.2.1.apply x y]; positivity
        exact lt_of_lt_of_le hAyx
          (Finset.single_le_sum (fun z _ => mul_nonneg (mul_nonneg (hp.1 z) (hA.1 y z)) (hq_nn z))
            (Finset.mem_univ x))
      rw [Fin.prod_univ_three]
      dsimp [F, w, h, g]
      rw [if_neg hAqx_pos.ne', if_neg hAqy_pos.ne']
      have hhx_nn : 0 ≤ (P x * Aq x) ^ (1 / (2 * (e₀ : ℝ))) := Real.rpow_nonneg (by positivity) _
      have hhy_nn : 0 ≤ (P y * Aq y) ^ (1 / (2 * (e₀ : ℝ))) := Real.rpow_nonneg (by positivity) _
      have hexp_mul : (1 / (2 * (e₀ : ℝ))) * ((e₀ : ℝ) / e) = 1 / (2 * (e : ℝ)) := by field_simp
      rw [Real.mul_rpow hhx_nn hhy_nn,
        ← Real.rpow_mul (by positivity : 0 ≤ P x * Aq x),
        ← Real.rpow_mul (by positivity : 0 ≤ P y * Aq y),
        hexp_mul,
        Real.mul_rpow hPx_pos.le hAqx_pos.le,
        Real.mul_rpow hPy_pos.le hAqy_pos.le,
        Real.div_rpow hqy_pos.le hAqx_pos.le,
        Real.div_rpow hqx_pos.le hAqy_pos.le,
        Real.mul_rpow hPx_pos.le hqx_pos.le,
        Real.mul_rpow hPy_pos.le hqy_pos.le]
      have hax_ne : (Aq x) ^ (1 / (2 * (e : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hAqx_pos _).ne'
      have hay_ne : (Aq y) ^ (1 / (2 * (e : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hAqy_pos _).ne'
      field_simp
    · have h0 : μ (x, y) * (g x * g y) = 0 := le_antisymm (not_lt.mp hpos) hlhs_nn
      rw [h0]
      exact mul_nonneg (hμ_nn (x, y) (Finset.mem_univ _))
        (Finset.prod_nonneg fun k hk => Real.rpow_nonneg (hF_nn k hk (x, y) (Finset.mem_univ _)) _)
  have hS0 : ∑ xy : Fin N × Fin N, μ xy * F 0 xy = wNrm p (diagScale A h) := by
    rw [Fintype.sum_prod_type]
    unfold wNrm diagScale
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp [μ, F]
    ring
  have hS1 : ∑ xy : Fin N × Fin N, μ xy * F 1 xy ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ x : Fin N, ∑ y : Fin N, p x * p y * A x y * (if Aq x = 0 then 0 else q y / Aq x)
        = ∑ x : Fin N, p x * (if Aq x = 0 then 0 else Aq x / Aq x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs with h0
          · simp
          · symm
            calc p x * (Aq x / Aq x)
                = p x * ((∑ y : Fin N, p y * A x y * q y) * (Aq x)⁻¹) := by
                  rw [div_eq_mul_inv]
              _ = ∑ y : Fin N, p x * p y * A x y * (q y / Aq x) := by
                  rw [Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun y _ => by rw [div_eq_mul_inv]; ring
      _ ≤ ∑ x : Fin N, p x * 1 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp.1 x)
          split_ifs with h0
          · exact zero_le_one
          · rw [div_self h0]
      _ = 1 := by simp [hp.2]
  have hS2 : ∑ xy : Fin N × Fin N, μ xy * F 2 xy ≤ 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ y : Fin N, ∑ x : Fin N, p x * p y * A x y * (if Aq y = 0 then 0 else q x / Aq y)
        = ∑ y : Fin N, p y * (if Aq y = 0 then 0 else Aq y / Aq y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs with h0
          · simp
          · symm
            calc p y * (Aq y / Aq y)
                = p y * ((∑ x : Fin N, p x * A y x * q x) * (Aq y)⁻¹) := by
                  rw [div_eq_mul_inv]
              _ = ∑ x : Fin N, p x * p y * A x y * (q x / Aq y) := by
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [div_eq_mul_inv, hA.2.1.apply y x]
                  ring
      _ ≤ ∑ y : Fin N, p y * 1 := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hp.1 y)
          split_ifs with h0
          · exact zero_le_one
          · rw [div_self h0]
      _ = 1 := by simp [hp.2]
  have hhold := finset_multi_holder Finset.univ Finset.univ μ w F hμ_nn hw_nn hw1 hF_nn
  have hlhs_wNrm : wNrm p (diagScale A g) ≤ ∑ xy : Fin N × Fin N, μ xy * ∏ k : Fin 3, (F k xy) ^ (w k) := by
    have hwNrm_eq : wNrm p (diagScale A g) = ∑ xy : Fin N × Fin N, μ xy * (g xy.1 * g xy.2) := by
      rw [Fintype.sum_prod_type]
      unfold wNrm diagScale
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp [μ]
      ring
    rw [hwNrm_eq]
    exact Finset.sum_le_sum fun xy _ => hpt xy
  have hI0_nn : 0 ≤ wNrm p (diagScale A h) :=
    wNrm_nonneg hp.1 (diagScale_isDNN hA h
      (fun x => Real.rpow_nonneg (mul_nonneg (hP_nn x) (hAq_nn x)) _)).1
  have hrhs_bound : ∏ k : Fin 3, (∑ xy : Fin N × Fin N, μ xy * F k xy) ^ (w k) ≤
      (wNrm p (diagScale A h)) ^ ((e₀ : ℝ) / e) := by
    rw [Fin.prod_univ_three, hS0]
    have h1_le : (∑ xy : Fin N × Fin N, μ xy * F 1 xy) ^ (w 1) ≤ 1 := by
      calc (∑ xy : Fin N × Fin N, μ xy * F 1 xy) ^ (w 1)
          ≤ (1 : ℝ) ^ (w 1) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun xy _ => mul_nonneg (hμ_nn xy (Finset.mem_univ _))
              (hF_nn 1 (Finset.mem_univ _) xy (Finset.mem_univ _)))
            hS1 (hw_nn 1 (Finset.mem_univ _))
        _ = 1 := Real.one_rpow _
    have h2_le : (∑ xy : Fin N × Fin N, μ xy * F 2 xy) ^ (w 2) ≤ 1 := by
      calc (∑ xy : Fin N × Fin N, μ xy * F 2 xy) ^ (w 2)
          ≤ (1 : ℝ) ^ (w 2) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun xy _ => mul_nonneg (hμ_nn xy (Finset.mem_univ _))
              (hF_nn 2 (Finset.mem_univ _) xy (Finset.mem_univ _)))
            hS2 (hw_nn 2 (Finset.mem_univ _))
        _ = 1 := Real.one_rpow _
    have h2_nn : 0 ≤ (∑ xy : Fin N × Fin N, μ xy * F 2 xy) ^ (1 / (2 * (e : ℝ))) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun xy _ =>
        mul_nonneg (hμ_nn xy (Finset.mem_univ _)) (hF_nn 2 (Finset.mem_univ _) xy (Finset.mem_univ _))) _
    dsimp [w] at h1_le h2_le ⊢
    calc (wNrm p (diagScale A h)) ^ ((e₀ : ℝ) / e) *
            (∑ xy : Fin N × Fin N, μ xy * F 1 xy) ^ (1 / (2 * (e : ℝ))) *
            (∑ xy : Fin N × Fin N, μ xy * F 2 xy) ^ (1 / (2 * (e : ℝ)))
        ≤ (wNrm p (diagScale A h)) ^ ((e₀ : ℝ) / e) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg hI0_nn _))
            h2_le h2_nn (by positivity)
      _ = (wNrm p (diagScale A h)) ^ ((e₀ : ℝ) / e) := by ring
  have hle_rpow := (hlhs_wNrm.trans hhold).trans hrhs_bound
  have hg_nn_all : ∀ x, 0 ≤ g x := fun x => Real.rpow_nonneg (mul_nonneg (hP_nn x) (hq_nn x)) _
  have hwNrm_g_nn : 0 ≤ wNrm p (diagScale A g) :=
    wNrm_nonneg hp.1 (diagScale_isDNN hA g hg_nn_all).1
  calc (wNrm p (diagScale A g)) ^ e
      ≤ ((wNrm p (diagScale A h)) ^ ((e₀ : ℝ) / e)) ^ e :=
        pow_le_pow_left₀ hwNrm_g_nn hle_rpow e
    _ = (wNrm p (diagScale A h)) ^ e₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hI0_nn, div_mul_cancel₀ _ he_pos.ne',
          Real.rpow_natCast]
    _ ≤ _ := hbase

lemma extraGood_K4_sub_e : ExtraGood E_K4e := by
  refine ⟨by rw [card_E_K4e]; omega, fun N hN A p f hA hp hf => ?_⟩
  rw [card_E_K4e]
  simp only [Nat.cast_ofNat]
  let P4 : Fin N → ℝ := fun x => f 0 x * f 1 x * f 2 x * f 3 x
  have hP4_nn : ∀ x, 0 ≤ P4 x := fun x =>
    mul_nonneg (mul_nonneg (mul_nonneg (hf 0 x) (hf 1 x)) (hf 2 x)) (hf 3 x)
  let g : Fin N → ℝ := fun x => (P4 x) ^ (1 / (10 : ℝ))
  have hg_nn : ∀ x, 0 ≤ g x := fun x => Real.rpow_nonneg (hP4_nn x) _
  have hg_eq : ∀ x, (∏ k : Fin 4, f k x) ^ (1 / (2 * (5 : ℝ))) = g x := by
    intro x
    rw [Fin.prod_univ_four]
    dsimp [g, P4]
    norm_num [mul_assoc]
  simp_rw [hg_eq]
  have hg_pow10 : ∀ x, g x ^ 10 = P4 x := by
    intro x
    dsimp [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hP4_nn x)]
    norm_num
  set S := ∑ v : Fin 4 → Fin N, (∏ k : Fin 4, p (v k) * f k (v k)) *
    (∏ e ∈ E_K4e, A (v e.1) (v e.2))
  have hS_factor : S = ∑ x₀ : Fin N, ∑ x₁ : Fin N,
      (p x₀ * p x₁ * A x₀ x₁ * f 0 x₀ * f 1 x₁) *
      (∑ y : Fin N, p y * f 2 y * A x₀ y * A x₁ y) *
      (∑ z : Fin N, p z * f 3 z * A x₀ z * A x₁ z) := by
    dsimp [S]
    rw [sum_fin4]
    refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
    symm
    calc (p x₀ * p x₁ * A x₀ x₁ * f 0 x₀ * f 1 x₁) *
            (∑ y : Fin N, p y * f 2 y * A x₀ y * A x₁ y) *
            (∑ z : Fin N, p z * f 3 z * A x₀ z * A x₁ z)
        = (∑ x₂ : Fin N, (p x₀ * p x₁ * A x₀ x₁ * f 0 x₀ * f 1 x₁) *
            (p x₂ * f 2 x₂ * A x₀ x₂ * A x₁ x₂)) *
            (∑ z : Fin N, p z * f 3 z * A x₀ z * A x₁ z) := by
          conv_lhs => enter [1]; rw [Finset.mul_sum]
      _ = ∑ x₂ : Fin N, ((p x₀ * p x₁ * A x₀ x₁ * f 0 x₀ * f 1 x₁) *
            (p x₂ * f 2 x₂ * A x₀ x₂ * A x₁ x₂)) *
            (∑ z : Fin N, p z * f 3 z * A x₀ z * A x₁ z) := Finset.sum_mul _ _ _
      _ = ∑ x₂ : Fin N, ∑ x₃ : Fin N,
            (∏ k : Fin 4, p (![x₀, x₁, x₂, x₃] k) * f k (![x₀, x₁, x₂, x₃] k)) *
            (∏ e ∈ E_K4e, A (![x₀, x₁, x₂, x₃] e.1) (![x₀, x₁, x₂, x₃] e.2)) := by
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₃ _ => ?_
          rw [Fin.prod_univ_four]
          simp [E_K4e]
          ring
  let B23 : Fin N → Fin N → ℝ := fun x₀ x₁ =>
    ∑ y : Fin N, p y * √(f 2 y * f 3 y) * A x₀ y * A x₁ y
  have hB23_sq : ∀ x₀ x₁ : Fin N, (B23 x₀ x₁) ^ 2 ≤
      (∑ y : Fin N, p y * f 2 y * A x₀ y * A x₁ y) *
      (∑ z : Fin N, p z * f 3 z * A x₀ z * A x₁ z) := by
    intro x₀ x₁
    let a : Fin N → ℝ := fun y => √(p y * f 2 y * A x₀ y * A x₁ y)
    let b : Fin N → ℝ := fun y => √(p y * f 3 y * A x₀ y * A x₁ y)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hlhs : ∑ y : Fin N, a y * b y = B23 x₀ x₁ := by
      dsimp [a, b, B23]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h2_nn : 0 ≤ p y * f 2 y * A x₀ y * A x₁ y :=
        mul_nonneg (mul_nonneg (mul_nonneg (hp.1 y) (hf 2 y)) (hA.1 x₀ y)) (hA.1 x₁ y)
      have hw_nn : 0 ≤ p y * A x₀ y * A x₁ y :=
        mul_nonneg (mul_nonneg (hp.1 y) (hA.1 x₀ y)) (hA.1 x₁ y)
      rw [← Real.sqrt_mul h2_nn,
        show (p y * f 2 y * A x₀ y * A x₁ y) * (p y * f 3 y * A x₀ y * A x₁ y) =
          (p y * A x₀ y * A x₁ y) ^ 2 * (f 2 y * f 3 y) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw_nn]
      ring
    have hr1 : ∑ y : Fin N, a y ^ 2 = ∑ y : Fin N, p y * f 2 y * A x₀ y * A x₁ y :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt
        (mul_nonneg (mul_nonneg (mul_nonneg (hp.1 y) (hf 2 y)) (hA.1 x₀ y)) (hA.1 x₁ y))
    have hr2 : ∑ y : Fin N, b y ^ 2 = ∑ y : Fin N, p y * f 3 y * A x₀ y * A x₁ y :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt
        (mul_nonneg (mul_nonneg (mul_nonneg (hp.1 y) (hf 3 y)) (hA.1 x₀ y)) (hA.1 x₁ y))
    rw [hlhs, hr1, hr2] at hcs
    exact hcs
  have hS_ge : ∑ xy : Fin N × Fin N,
        (p xy.1 * p xy.2 * A xy.1 xy.2 * f 0 xy.1 * f 1 xy.2) * (B23 xy.1 xy.2) ^ 2 ≤ S := by
    rw [hS_factor, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun x₁ _ => ?_
    dsimp only
    have hm := mul_le_mul_of_nonneg_left (hB23_sq x₀ x₁)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp.1 x₀) (hp.1 x₁)) (hA.1 x₀ x₁))
        (hf 0 x₀)) (hf 1 x₁))
    linarith
  let α : (Fin N × Fin N) → ℝ := fun xy =>
    √(p xy.1 * p xy.2 * A xy.1 xy.2 * f 0 xy.1 * f 1 xy.2) * B23 xy.1 xy.2
  let β : (Fin N × Fin N) → ℝ := fun xy =>
    √(p xy.1 * p xy.2 * A xy.1 xy.2 * g xy.1 * g xy.2)
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α β
  have hα_sq : ∑ xy : Fin N × Fin N, α xy ^ 2 ≤ S := by
    refine (le_of_eq ?_).trans hS_ge
    refine Finset.sum_congr rfl fun xy _ => ?_
    dsimp [α]
    rw [mul_pow, Real.sq_sqrt
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp.1 xy.1) (hp.1 xy.2)) (hA.1 xy.1 xy.2))
        (hf 0 xy.1)) (hf 1 xy.2))]
  have hβ_sq : ∑ xy : Fin N × Fin N, β xy ^ 2 = wNrm p (diagScale A g) := by
    rw [Fintype.sum_prod_type]
    unfold wNrm diagScale
    refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
    dsimp [β]
    rw [Real.sq_sqrt
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp.1 x₀) (hp.1 x₁)) (hA.1 x₀ x₁))
        (hg_nn x₀)) (hg_nn x₁))]
    ring
  let f3 : Fin 3 → Fin N → ℝ := fun k =>
    if k = 0 then fun x => √(f 0 x * g x)
    else if k = 1 then fun x => √(f 1 x * g x)
    else fun x => √(f 2 x * f 3 x)
  have hf3_nn : ∀ k x, 0 ≤ f3 k x := by
    intro k x; fin_cases k <;> dsimp [f3] <;> exact Real.sqrt_nonneg _
  have hc3 := extraGood_C3.2 N hN A p f3 hA hp hf3_nn
  rw [card_E_C3] at hc3
  simp only [Nat.cast_ofNat] at hc3
  have hf3_scale : ∀ x, (∏ k : Fin 3, f3 k x) ^ (1 / (2 * (3 : ℝ))) = g x := by
    intro x
    rw [Fin.prod_univ_three]
    dsimp [f3]
    have hprod_sqrt : √(f 0 x * g x) * √(f 1 x * g x) * √(f 2 x * f 3 x) = g x ^ 6 := by
      rw [← Real.sqrt_mul (mul_nonneg (hf 0 x) (hg_nn x)),
        ← Real.sqrt_mul (mul_nonneg (mul_nonneg (hf 0 x) (hg_nn x)) (mul_nonneg (hf 1 x) (hg_nn x)))]
      have hinside : (f 0 x * g x * (f 1 x * g x) * (f 2 x * f 3 x)) = (g x ^ 6) ^ 2 := by
        calc f 0 x * g x * (f 1 x * g x) * (f 2 x * f 3 x)
            = P4 x * g x ^ 2 := by dsimp [P4]; ring
          _ = g x ^ 10 * g x ^ 2 := by rw [← hg_pow10 x]
          _ = (g x ^ 6) ^ 2 := by ring
      rw [hinside, Real.sqrt_sq (pow_nonneg (hg_nn x) 6)]
    rw [hprod_sqrt, ← Real.rpow_natCast, ← Real.rpow_mul (hg_nn x)]
    norm_num
  simp_rw [hf3_scale] at hc3
  have hcross : (∑ v : Fin 3 → Fin N, (∏ k : Fin 3, p (v k) * f3 k (v k)) *
        (∏ e ∈ E_C3, A (v e.1) (v e.2))) =
      ∑ xy : Fin N × Fin N, α xy * β xy := by
    rw [sum_fin3, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
    dsimp [α, β, B23]
    rw [mul_right_comm _ (∑ y : Fin N, p y * √(f 2 y * f 3 y) * A x₀ y * A x₁ y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_three]
    dsimp [f3]
    have h1_nn : 0 ≤ p x₀ * p x₁ * A x₀ x₁ * f 0 x₀ * f 1 x₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp.1 x₀) (hp.1 x₁)) (hA.1 x₀ x₁))
        (hf 0 x₀)) (hf 1 x₁)
    have hw_nn : 0 ≤ p x₀ * p x₁ * A x₀ x₁ :=
      mul_nonneg (mul_nonneg (hp.1 x₀) (hp.1 x₁)) (hA.1 x₀ x₁)
    rw [← Real.sqrt_mul h1_nn,
      show (p x₀ * p x₁ * A x₀ x₁ * f 0 x₀ * f 1 x₁) *
          (p x₀ * p x₁ * A x₀ x₁ * g x₀ * g x₁) =
        (p x₀ * p x₁ * A x₀ x₁) ^ 2 * ((f 0 x₀ * g x₀) * (f 1 x₁ * g x₁)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw_nn,
      Real.sqrt_mul (mul_nonneg (hf 0 x₀) (hg_nn x₀))]
    simp [E_C3]
    ring
  rw [hcross] at hc3
  set W := wNrm p (diagScale A g)
  have hW_nn : 0 ≤ W := wNrm_nonneg hp.1 (diagScale_isDNN hA g hg_nn).1
  have hsum_αβ_nn : 0 ≤ ∑ xy : Fin N × Fin N, α xy * β xy :=
    (pow_nonneg hW_nn 3).trans hc3
  have hW6 : W ^ 5 * W ≤ S * W := by
    calc W ^ 5 * W = (W ^ 3) ^ 2 := by ring
      _ ≤ (∑ xy : Fin N × Fin N, α xy * β xy) ^ 2 := pow_le_pow_left₀ (pow_nonneg hW_nn 3) hc3 2
      _ ≤ (∑ xy : Fin N × Fin N, α xy ^ 2) * (∑ xy : Fin N × Fin N, β xy ^ 2) := hcs2
      _ = (∑ xy : Fin N × Fin N, α xy ^ 2) * W := by rw [hβ_sq]
      _ ≤ S * W := mul_le_mul_of_nonneg_right hα_sq hW_nn
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · rw [← hW0, zero_pow (by omega : 5 ≠ 0)]
    exact Finset.sum_nonneg fun v _ => mul_nonneg
      (Finset.prod_nonneg fun k _ => mul_nonneg (hp.1 (v k)) (hf k (v k)))
      (Finset.prod_nonneg fun e _ => hA.1 (v e.1) (v e.2))
  · exact le_of_mul_le_mul_right hW6 hW_pos


def addIsolated {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  E.image (fun e => (e.1.succ, e.2.succ))

lemma addIsolated_card {n : ℕ} (E : Finset (Fin n × Fin n)) :
    (addIsolated E).card = E.card := by
  refine Finset.card_image_of_injective E fun _ _ h =>
    Prod.ext (Fin.succ_injective n (Prod.ext_iff.mp h).1)
      (Fin.succ_injective n (Prod.ext_iff.mp h).2)

lemma addIsolated_isUpperSimple {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : IsUpperSimple E) :
    IsUpperSimple (addIsolated E) := by
  intro e' he'
  rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
  exact Fin.succ_lt_succ_iff.mpr (hE e he)

lemma wHom_addIsolated {n N : ℕ} (E : Finset (Fin n × Fin n)) {p : Fin N → ℝ}
    (hp : IsProb p) (A : Matrix (Fin N) (Fin N) ℝ) :
    wHom (addIsolated E) p A = wHom E p A := by
  unfold wHom
  rw [sum_fin_cons]
  have hinj : Function.Injective (fun e : Fin n × Fin n => (e.1.succ, e.2.succ)) :=
    fun _ _ h => Prod.ext (Fin.succ_injective n (Prod.ext_iff.mp h).1)
      (Fin.succ_injective n (Prod.ext_iff.mp h).2)
  calc ∑ x₀ : Fin N, ∑ v' : Fin n → Fin N,
          (∏ k : Fin (n + 1), p (Fin.cons (α := fun _ => Fin N) x₀ v' k)) *
          (∏ e ∈ addIsolated E,
            A (Fin.cons (α := fun _ => Fin N) x₀ v' e.1)
              (Fin.cons (α := fun _ => Fin N) x₀ v' e.2))
      = (∑ x₀ : Fin N, p x₀) *
          ∑ v' : Fin n → Fin N, (∏ k : Fin n, p (v' k)) * (∏ e ∈ E, A (v' e.1) (v' e.2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Fin.prod_univ_succ]
        unfold addIsolated
        rw [Finset.prod_image (fun a _ b _ hh => hinj hh)]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
    _ = ∑ v' : Fin n → Fin N, (∏ k : Fin n, p (v' k)) * (∏ e ∈ E, A (v' e.1) (v' e.2)) := by
        rw [hp.2, one_mul]

lemma weightGood_add_isolated {n : ℕ} {E : Finset (Fin n × Fin n)} (hgood : WeightGood E) :
    WeightGood (addIsolated E) := by
  intro N hN A p hA hp
  rw [addIsolated_card, wHom_addIsolated E hp A]
  exact hgood N hN A p hA hp

lemma unifGood_add_isolated_iff {n : ℕ} {E : Finset (Fin n × Fin n)} :
    UnifGood (addIsolated E) ↔ UnifGood E := by
  constructor
  · intro h N hN A hA
    have hi := h N hN A hA
    rw [addIsolated_card, wHom_addIsolated E (unifVec_isProb hN) A] at hi
    exact hi
  · intro h N hN A hA
    rw [addIsolated_card, wHom_addIsolated E (unifVec_isProb hN) A]
    exact h N hN A hA

lemma unifGood_add_isolated {n : ℕ} {E : Finset (Fin n × Fin n)} (hgood : UnifGood E) :
    UnifGood (addIsolated E) :=
  unifGood_add_isolated_iff.mpr hgood

def disconnK2 {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Fin (n + 2) × Fin (n + 2)) :=
  insert ((0 : Fin (n + 2)), (1 : Fin (n + 2)))
    (E.image (fun e => (e.1.succ.succ, e.2.succ.succ)))

lemma disconnK2_card {n : ℕ} (E : Finset (Fin n × Fin n)) :
    (disconnK2 E).card = E.card + 1 := by
  unfold disconnK2
  have hnotMem : ((0 : Fin (n + 2)), (1 : Fin (n + 2))) ∉
      E.image (fun e => (e.1.succ.succ, e.2.succ.succ)) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, _, heq⟩
    have h1 := (Prod.ext_iff.mp heq).1
    exact (Fin.succ_ne_zero e.1.succ) h1
  have hinj : Function.Injective (fun e : Fin n × Fin n => (e.1.succ.succ, e.2.succ.succ)) :=
    fun _ _ h => Prod.ext
      (Fin.succ_injective n (Fin.succ_injective (n + 1) (Prod.ext_iff.mp h).1))
      (Fin.succ_injective n (Fin.succ_injective (n + 1) (Prod.ext_iff.mp h).2))
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective E hinj]

lemma disconnK2_isUpperSimple {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : IsUpperSimple E) :
    IsUpperSimple (disconnK2 E) := by
  intro e' he'
  rcases Finset.mem_insert.mp he' with rfl | hm
  · exact Fin.zero_lt_one
  · rcases Finset.mem_image.mp hm with ⟨e, he, rfl⟩
    exact Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr (hE e he))

lemma weightGood_disconn_K2 {n : ℕ} {E : Finset (Fin n × Fin n)} (hgood : WeightGood E) :
    WeightGood (disconnK2 E) := by
  intro N hN A p hA hp
  rw [disconnK2_card, pow_succ]
  have hbase := hgood N hN A p hA hp
  have hwNrm_nn := wNrm_nonneg hp.1 hA.1
  refine (mul_le_mul_of_nonneg_right hbase hwNrm_nn).trans_eq ?_
  unfold wHom wNrm
  rw [sum_fin_cons]
  simp_rw [sum_fin_cons]
  have hnotMem : ((0 : Fin (n + 2)), (1 : Fin (n + 2))) ∉
      E.image (fun e => (e.1.succ.succ, e.2.succ.succ)) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, _, heq⟩
    exact (Fin.succ_ne_zero e.1.succ) (Prod.ext_iff.mp heq).1
  have hinj : Function.Injective (fun e : Fin n × Fin n => (e.1.succ.succ, e.2.succ.succ)) :=
    fun _ _ h => Prod.ext
      (Fin.succ_injective n (Fin.succ_injective (n + 1) (Prod.ext_iff.mp h).1))
      (Fin.succ_injective n (Fin.succ_injective (n + 1) (Prod.ext_iff.mp h).2))
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  unfold disconnK2
  rw [Finset.prod_insert hnotMem, Finset.prod_image (fun a _ b _ hh => hinj hh)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change (p x₀ * A x₀ x₁ * p x₁) * ((∏ i : Fin n, p (v' i)) * (∏ a ∈ E, A (v' a.1) (v' a.2))) =
    (p x₀ * (p x₁ * ∏ x : Fin n, p (v' x))) * (A x₀ x₁ * ∏ x ∈ E, A (v' x.1) (v' x.2))
  ring

def addApex {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  (Finset.univ.image (fun k : Fin n => ((0 : Fin (n + 1)), k.succ))) ∪
    (E.image (fun e => (e.1.succ, e.2.succ)))

lemma addApex_disjoint {n : ℕ} (E : Finset (Fin n × Fin n)) :
    Disjoint (Finset.univ.image (fun k : Fin n => ((0 : Fin (n + 1)), k.succ)))
      (E.image (fun e => (e.1.succ, e.2.succ))) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rcases Finset.mem_image.mp hp1 with ⟨k, _, rfl⟩
  rcases Finset.mem_image.mp hp2 with ⟨e, _, heq⟩
  exact Fin.succ_ne_zero e.1 (congr_arg Prod.fst heq)

lemma addApex_card {n : ℕ} (E : Finset (Fin n × Fin n)) :
    (addApex E).card = E.card + n := by
  unfold addApex
  rw [Finset.card_union_of_disjoint (addApex_disjoint E)]
  have hinj1 : Function.Injective (fun k : Fin n => ((0 : Fin (n + 1)), k.succ)) :=
    fun _ _ h => Fin.succ_injective n (Prod.ext_iff.mp h).2
  have hinj2 : Function.Injective (fun e : Fin n × Fin n => (e.1.succ, e.2.succ)) :=
    fun _ _ h => Prod.ext (Fin.succ_injective n (Prod.ext_iff.mp h).1)
      (Fin.succ_injective n (Prod.ext_iff.mp h).2)
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_univ, Fintype.card_fin, add_comm]

lemma addApex_isUpperSimple {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : IsUpperSimple E) :
    IsUpperSimple (addApex E) := by
  intro e' he'
  rcases Finset.mem_union.mp he' with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
    exact Fin.succ_pos k
  · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
    exact Fin.succ_lt_succ_iff.mpr (hE e he)

lemma weightGood_add_apex {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hn : 1 ≤ n) (he₀ : 1 ≤ E.card) (hlo : 2 * n ≤ 3 * E.card) (hhi : E.card + 2 ≤ 2 * n)
    (hgood : WeightGood E) : WeightGood (addApex E) := by
  set e₀ := E.card
  have hn_le_2e : n ≤ 2 * e₀ := by omega
  have he₀_pos : (0 : ℝ) < e₀ := by exact_mod_cast he₀
  intro N hN A p hA hp
  rw [addApex_card]
  let S : Fin N → ℝ := fun z => ∑ x : Fin N, p x * A z x
  let Q : Fin N → ℝ := fun z => ∑ x : Fin N, ∑ y : Fin N, (p x * A z x) * A x y * (p y * A z y)
  have hS_nn : ∀ z, 0 ≤ S z := fun z =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hA.1 z x)
  have hQ_nn : ∀ z, 0 ≤ Q z := fun z =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hp.1 x) (hA.1 z x)) (hA.1 x y))
        (mul_nonneg (hp.1 y) (hA.1 z y))
  have hS_avg : ∑ z : Fin N, p z * S z = wNrm p A := by
    dsimp [S]
    unfold wNrm
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  let F2 : Fin N → ℝ := fun z =>
    if 0 < S z then (Q z) ^ e₀ / (S z) ^ (2 * e₀ - n) else 0
  have hF2_nn : ∀ z, 0 ≤ F2 z := by
    intro z; dsimp [F2]; split_ifs with hz
    · exact div_nonneg (pow_nonneg (hQ_nn z) _) (pow_nonneg hz.le _)
    · exact le_rfl
  -- Step 1: Conditional probability bound on wHom (addApex E) p A
  have hwHom_ge : ∑ z : Fin N, p z * F2 z ≤ wHom (addApex E) p A := by
    unfold wHom
    rw [sum_fin_cons]
    refine Finset.sum_le_sum fun z _ => ?_
    have hinj1 : Function.Injective (fun k : Fin n => ((0 : Fin (n + 1)), k.succ)) :=
      fun _ _ h => Fin.succ_injective n (Prod.ext_iff.mp h).2
    have hinj2 : Function.Injective (fun e : Fin n × Fin n => (e.1.succ, e.2.succ)) :=
      fun _ _ h => Prod.ext (Fin.succ_injective n (Prod.ext_iff.mp h).1)
        (Fin.succ_injective n (Prod.ext_iff.mp h).2)
    have hslice : ∑ v' : Fin n → Fin N,
          (∏ k : Fin (n + 1), p (Fin.cons (α := fun _ => Fin N) z v' k)) *
          (∏ ed ∈ addApex E,
            A (Fin.cons (α := fun _ => Fin N) z v' ed.1)
              (Fin.cons (α := fun _ => Fin N) z v' ed.2)) =
        p z * ∑ v' : Fin n → Fin N,
          (∏ k : Fin n, p (v' k) * A z (v' k)) * (∏ ed ∈ E, A (v' ed.1) (v' ed.2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Fin.prod_univ_succ]
      unfold addApex
      rw [Finset.prod_union (addApex_disjoint E),
        Finset.prod_image (fun a _ b _ hh => hinj1 hh),
        Finset.prod_image (fun a _ b _ hh => hinj2 hh)]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Finset.prod_mul_distrib]
      ring
    rw [hslice]
    refine mul_le_mul_of_nonneg_left ?_ (hp.1 z)
    dsimp [F2]
    split_ifs with hz
    · let rz : Fin N → ℝ := fun x => p x * A z x / S z
      have hrz_prob : IsProb rz := by
        refine ⟨fun x => div_nonneg (mul_nonneg (hp.1 x) (hA.1 z x)) hz.le, ?_⟩
        dsimp [rz]
        rw [← Finset.sum_div, div_self hz.ne']
      have hcond := hgood N hN A rz hA hrz_prob
      have hwNrm_rz : wNrm rz A = Q z / (S z) ^ 2 := by
        unfold wNrm
        dsimp [rz, Q]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp [hz.ne']
      have hwHom_rz : wHom E rz A =
          (∑ v' : Fin n → Fin N, (∏ k : Fin n, p (v' k) * A z (v' k)) *
            (∏ ed ∈ E, A (v' ed.1) (v' ed.2))) / (S z) ^ n := by
        unfold wHom
        dsimp [rz]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v' _ => ?_
        have hpr : ∏ k : Fin n, (p (v' k) * A z (v' k) / S z) =
            (∏ k : Fin n, p (v' k) * A z (v' k)) / (S z) ^ n := by
          simp_rw [div_eq_mul_inv]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            inv_pow]
        rw [hpr, div_mul_eq_mul_div]
      rw [hwNrm_rz, hwHom_rz, div_pow, ← pow_mul, mul_comm 2 e₀,
        div_le_div_iff₀ (pow_pos hz _) (pow_pos hz _)] at hcond
      rw [div_le_iff₀ (pow_pos hz _)]
      have hpow_split : (S z) ^ (2 * e₀) = (S z) ^ (2 * e₀ - n) * (S z) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hn_le_2e]
      calc (Q z) ^ e₀ ≤ (Q z) ^ e₀ * (S z) ^ n / (S z) ^ n := by
            rw [mul_div_cancel_right₀ _ (pow_pos hz _).ne']
        _ ≤ ((∑ v' : Fin n → Fin N, (∏ k : Fin n, p (v' k) * A z (v' k)) *
              (∏ ed ∈ E, A (v' ed.1) (v' ed.2))) * (S z) ^ (2 * e₀)) / (S z) ^ n := by
            have hc : (Q z) ^ e₀ * (S z) ^ n ≤
                (∑ v' : Fin n → Fin N, (∏ k : Fin n, p (v' k) * A z (v' k)) *
                  (∏ ed ∈ E, A (v' ed.1) (v' ed.2))) * (S z) ^ (2 * e₀) := by
              simpa [e₀, mul_comm] using hcond
            exact div_le_div_of_nonneg_right hc (pow_pos hz _).le
        _ = (∑ v' : Fin n → Fin N, (∏ k : Fin n, p (v' k) * A z (v' k)) *
              (∏ ed ∈ E, A (v' ed.1) (v' ed.2))) * (S z) ^ (2 * e₀ - n) := by
            rw [hpow_split, ← mul_assoc, mul_div_cancel_right₀ _ (pow_pos hz _).ne']
    · exact Finset.sum_nonneg fun v' _ => mul_nonneg
        (Finset.prod_nonneg fun k _ => mul_nonneg (hp.1 (v' k)) (hA.1 z (v' k)))
        (Finset.prod_nonneg fun ed _ => hA.1 (v' ed.1) (v' ed.2))
  -- Handle W = wNrm p A = 0 early
  set W := wNrm p A
  have hW_nn : 0 ≤ W := wNrm_nonneg hp.1 hA.1
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · rw [← hW0, zero_pow (by omega : e₀ + n ≠ 0)]
    exact wHom_nonneg (addApex E) hp.1 hA.1
  -- Step 2: Spectral factorization + Cauchy-Schwarz for ∑ p z * (Q z / √(S z))
  obtain ⟨U, lam, hlam, _, _, hpowA⟩ := psd_pow_decomp hA.2.2
  let B : Fin N → Fin N → ℝ := fun x r => √(lam r) * U x r
  have hA_fac : ∀ x y : Fin N, A x y = ∑ r : Fin N, B x r * B y r := by
    intro x y
    have h1 := hpowA 1
    simp only [pow_one] at h1
    conv_lhs => rw [h1]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    dsimp [B]
    have hl : √(lam r) * √(lam r) = lam r := Real.mul_self_sqrt (hlam r)
    calc U x r * lam r * U y r
        = (√(lam r) * √(lam r)) * U x r * U y r := by rw [hl]; ring
      _ = (√(lam r) * U x r) * (√(lam r) * U y r) := by ring
  have hQ_fac : ∀ z : Fin N, Q z = ∑ r : Fin N, (∑ x : Fin N, p x * A z x * B x r) ^ 2 := by
    intro z
    dsimp [Q]
    conv_lhs =>
      enter [2, x, 2, y, 1, 2]
      rw [hA_fac x y]
    calc ∑ x : Fin N, ∑ y : Fin N, (p x * A z x) * (∑ r : Fin N, B x r * B y r) * (p y * A z y)
        = ∑ x : Fin N, ∑ y : Fin N, ∑ r : Fin N,
            (p x * A z x * B x r) * (p y * A z y * B y r) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ x : Fin N, ∑ r : Fin N, ∑ y : Fin N,
            (p x * A z x * B x r) * (p y * A z y * B y r) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ r : Fin N, (∑ x : Fin N, p x * A z x * B x r) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  let Qdiv : Fin N → ℝ := fun z => if 0 < S z then Q z / √(S z) else 0
  have hcs_r : ∀ r : Fin N,
      (∑ x : Fin N, p x * S x * B x r) ^ 2 ≤
        (∑ z : Fin N, p z * √(S z)) *
        (∑ z : Fin N, p z * (if 0 < S z then (∑ x : Fin N, p x * A z x * B x r) ^ 2 / √(S z) else 0)) := by
    intro r
    let α : Fin N → ℝ := fun z => √(p z * √(S z))
    let β : Fin N → ℝ := fun z =>
      if 0 < S z then √(p z / √(S z)) * (∑ x : Fin N, p x * A z x * B x r) else 0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α β
    have hα2 : ∑ z : Fin N, α z ^ 2 = ∑ z : Fin N, p z * √(S z) :=
      Finset.sum_congr rfl fun z _ => Real.sq_sqrt (mul_nonneg (hp.1 z) (Real.sqrt_nonneg _))
    have hβ2 : ∑ z : Fin N, β z ^ 2 =
        ∑ z : Fin N, p z * (if 0 < S z then (∑ x : Fin N, p x * A z x * B x r) ^ 2 / √(S z) else 0) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp [β]
      split_ifs with hz
      · rw [mul_pow, Real.sq_sqrt (div_nonneg (hp.1 z) (Real.sqrt_nonneg _))]
        ring
      · simp
    have hαβ : ∑ z : Fin N, α z * β z = ∑ x : Fin N, p x * S x * B x r := by
      have hterm : ∀ z : Fin N, α z * β z = p z * (∑ x : Fin N, p x * A z x * B x r) := by
        intro z
        dsimp [α, β]
        split_ifs with hz
        · have hs_pos : 0 < √(S z) := Real.sqrt_pos.mpr hz
          rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hp.1 z) hs_pos.le),
            show (p z * √(S z)) * (p z / √(S z)) = (p z) ^ 2 by field_simp [hs_pos.ne'],
            Real.sqrt_sq (hp.1 z)]
        · have hSz0 : S z = 0 := le_antisymm (not_lt.mp hz) (hS_nn z)
          have hall0 : ∀ x ∈ (Finset.univ : Finset (Fin N)), p x * A z x = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hp.1 x) (hA.1 z x)).mp hSz0
          have hsum0 : ∑ x : Fin N, p x * A z x * B x r = 0 :=
            Finset.sum_eq_zero fun x hx => by rw [hall0 x hx, zero_mul]
          rw [hsum0, mul_zero, mul_zero]
      simp_rw [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [S]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hA.2.1.apply z x]
      ring
    rw [hα2, hβ2, hαβ] at hcs
    exact hcs
  have hP4_le : W ^ 3 ≤ (∑ z : Fin N, p z * √(S z)) * (∑ z : Fin N, p z * Qdiv z) := by
    have hpath3 : W ^ 3 ≤ ∑ r : Fin N, (∑ x : Fin N, p x * S x * B x r) ^ 2 := by
      refine (wNrm_cube_le_path3 hA hp).trans_eq ?_
      change ∑ u : Fin N, ∑ w : Fin N, (p u * S u) * A u w * (p w * S w) = _
      simp_rw [hA_fac]
      calc ∑ u : Fin N, ∑ w : Fin N, (p u * S u) * (∑ r : Fin N, B u r * B w r) * (p w * S w)
          = ∑ u : Fin N, ∑ r : Fin N, ∑ w : Fin N,
              (p u * S u * B u r) * (p w * S w * B w r) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ r : Fin N, (∑ x : Fin N, p x * S x * B x r) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    refine hpath3.trans ?_
    calc ∑ r : Fin N, (∑ x : Fin N, p x * S x * B x r) ^ 2
        ≤ ∑ r : Fin N, (∑ z : Fin N, p z * √(S z)) *
            (∑ z : Fin N, p z *
              (if 0 < S z then (∑ x : Fin N, p x * A z x * B x r) ^ 2 / √(S z) else 0)) :=
          Finset.sum_le_sum fun r _ => hcs_r r
      _ = (∑ z : Fin N, p z * √(S z)) * (∑ z : Fin N, p z * Qdiv z) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          dsimp [Qdiv]
          split_ifs with hz
          · rw [← Finset.sum_div, hQ_fac z]
          · simp
  have hsqrtS_le : ∑ z : Fin N, p z * √(S z) ≤ √W := by
    have hsq := prob_pow_le Finset.univ p (fun z => √(S z)) (fun z _ => hp.1 z) hp.2
      (fun _ _ => Real.sqrt_nonneg _) (by omega : 1 ≤ 2)
    have hrhs_W : ∑ z : Fin N, p z * (√(S z)) ^ 2 = W := by
      rw [← hS_avg]
      exact Finset.sum_congr rfl fun z _ => by rw [Real.sq_sqrt (hS_nn z)]
    rw [hrhs_W] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hQdiv_nn : 0 ≤ ∑ z : Fin N, p z * Qdiv z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hp.1 z) (by
      dsimp [Qdiv]; split_ifs
      · exact div_nonneg (hQ_nn z) (Real.sqrt_nonneg _)
      · exact le_rfl)
  have hW_52 : W ^ ((5 : ℝ) / 2) ≤ ∑ z : Fin N, p z * Qdiv z := by
    have hmul : √W * W ^ ((5 : ℝ) / 2) ≤ √W * (∑ z : Fin N, p z * Qdiv z) := by
      have hlhs3 : √W * W ^ ((5 : ℝ) / 2) = W ^ 3 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hW_pos]
        norm_num
      rw [hlhs3]
      exact hP4_le.trans (mul_le_mul_of_nonneg_right hsqrtS_le hQdiv_nn)
    exact le_of_mul_le_mul_left hmul (Real.sqrt_pos.mpr hW_pos)
  -- Step 3: 3-term Hölder wrt p z on Fin N
  let w : Fin 3 → ℝ := fun k =>
    if k = 0 then ((2 * n - e₀ - 2 : ℕ) : ℝ) / (2 * (e₀ : ℝ))
    else if k = 1 then ((3 * e₀ - 2 * n : ℕ) : ℝ) / (2 * (e₀ : ℝ))
    else 1 / (e₀ : ℝ)
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w k := by
    intro k _; fin_cases k <;> dsimp [w] <;> positivity
  have hw1 : ∑ k : Fin 3, w k = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [w]
    have hsub1 : ((2 * n - e₀ - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - e₀ - 2 := by
      have h1 : e₀ + 2 ≤ 2 * n := hhi
      have : 2 * n - e₀ - 2 = 2 * n - (e₀ + 2) := Nat.sub_sub _ _ _
      rw [this, Nat.cast_sub h1]
      push_cast; ring
    have hsub2 : ((3 * e₀ - 2 * n : ℕ) : ℝ) = 3 * (e₀ : ℝ) - 2 * n := by
      rw [Nat.cast_sub hlo]; push_cast; ring
    rw [hsub1, hsub2]
    field_simp
    ring
  let F : Fin 3 → Fin N → ℝ := fun k =>
    if k = 0 then fun _ => 1 else if k = 1 then S else F2
  have hF_nn : ∀ k ∈ (Finset.univ : Finset (Fin 3)), ∀ z ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ F k z := by
    intro k _ z _; fin_cases k <;> dsimp [F]
    · exact zero_le_one
    · exact hS_nn z
    · exact hF2_nn z
  have hhold := finset_multi_holder Finset.univ Finset.univ p w F
    (fun z _ => hp.1 z) hw_nn hw1 hF_nn
  have hlhs_hold : ∑ z : Fin N, p z * ∏ k : Fin 3, (F k z) ^ (w k) =
      ∑ z : Fin N, p z * Qdiv z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [Fin.prod_univ_three]
    dsimp [F, F2, Qdiv, w]
    rw [Real.one_rpow, one_mul]
    split_ifs with hz
    · rw [Real.div_rpow (pow_nonneg (hQ_nn z) _) (pow_nonneg hz.le _),
        ← Real.rpow_natCast (Q z) e₀, ← Real.rpow_mul (hQ_nn z),
        mul_one_div_cancel he₀_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast (S z) (2 * e₀ - n), ← Real.rpow_mul hz.le]
      have hS_exp : (S z) ^ (((3 * e₀ - 2 * n : ℕ) : ℝ) / (2 * (e₀ : ℝ))) *
          ((Q z) / (S z) ^ (((2 * e₀ - n : ℕ) : ℝ) * (1 / (e₀ : ℝ)))) = Q z / √(S z) := by
        have hexp_eq : (((3 * e₀ - 2 * n : ℕ) : ℝ) / (2 * (e₀ : ℝ))) +
            (-(((2 * e₀ - n : ℕ) : ℝ) * (1 / (e₀ : ℝ)))) = -((1 : ℝ) / 2) := by
          have hs2 : ((3 * e₀ - 2 * n : ℕ) : ℝ) = 3 * (e₀ : ℝ) - 2 * n := by
            rw [Nat.cast_sub hlo]; push_cast; ring
          have hs3 : ((2 * e₀ - n : ℕ) : ℝ) = 2 * (e₀ : ℝ) - n := by
            rw [Nat.cast_sub hn_le_2e]; push_cast; ring
          rw [hs2, hs3]
          field_simp
          ring
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv (Q z), div_eq_mul_inv (Q z),
          ← Real.rpow_neg hz.le, ← Real.rpow_neg hz.le ((1 : ℝ) / 2),
          mul_left_comm _ (Q z), ← Real.rpow_add hz, hexp_eq]
      exact hS_exp
    · rw [Real.zero_rpow (by positivity : (1 / (e₀ : ℝ)) ≠ 0), mul_zero]
  rw [hlhs_hold, Fin.prod_univ_three] at hhold
  dsimp [F, w] at hhold
  have h1_sum : (∑ i : Fin N, p i * 1) ^ (((2 * n - e₀ - 2 : ℕ) : ℝ) / (2 * (e₀ : ℝ))) = 1 := by
    simp [hp.2]
  rw [h1_sum, one_mul, hS_avg] at hhold
  have h52_le := hW_52.trans hhold
  have hpow_e0 := pow_le_pow_left₀ (Real.rpow_nonneg hW_nn _) h52_le e₀
  rw [mul_pow, ← Real.rpow_natCast (W ^ _) e₀, ← Real.rpow_mul hW_nn,
    ← Real.rpow_natCast (W ^ _) e₀, ← Real.rpow_mul hW_nn,
    ← Real.rpow_natCast (_ ^ _) e₀,
    ← Real.rpow_mul (Finset.sum_nonneg fun z _ => mul_nonneg (hp.1 z) (hF2_nn z)),
    one_div_mul_cancel he₀_pos.ne', Real.rpow_one] at hpow_e0
  have hexp_lhs : ((5 : ℝ) / 2) * (e₀ : ℝ) =
      (((3 * e₀ - 2 * n : ℕ) : ℝ) / (2 * (e₀ : ℝ))) * (e₀ : ℝ) + ((e₀ + n : ℕ) : ℝ) := by
    have hs2 : ((3 * e₀ - 2 * n : ℕ) : ℝ) = 3 * (e₀ : ℝ) - 2 * n := by
      rw [Nat.cast_sub hlo]; push_cast; ring
    rw [hs2]
    push_cast
    field_simp
    ring
  rw [hexp_lhs, Real.rpow_add hW_pos, Real.rpow_natCast] at hpow_e0
  have hF2_ge := le_of_mul_le_mul_left hpow_e0 (Real.rpow_pos_of_pos hW_pos _)
  exact hF2_ge.trans hwHom_ge


lemma weightGood_bowtie : WeightGood E_bowtie := by
  intro N hN A p hA hp
  rw [card_E_bowtie]
  let T : Fin N → ℝ := fun x₀ => ∑ x₁ : Fin N, ∑ x₂ : Fin N, p x₁ * p x₂ * A x₀ x₁ * A x₀ x₂ * A x₁ x₂
  have hT_nn : ∀ x₀ ∈ (Finset.univ : Finset (Fin N)), 0 ≤ T x₀ := fun x₀ _ =>
    Finset.sum_nonneg fun x₁ _ => Finset.sum_nonneg fun x₂ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp.1 x₁) (hp.1 x₂)) (hA.1 x₀ x₁))
        (hA.1 x₀ x₂)) (hA.1 x₁ x₂)
  have hwHom_eq : wHom E_bowtie p A = ∑ x₀ : Fin N, p x₀ * (T x₀) ^ 2 := by
    unfold wHom
    rw [sum_fin5]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    dsimp [T]
    rw [sq]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
      Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
    rw [Fin.prod_univ_five]
    simp [E_bowtie]
    ring
  have hT_avg : ∑ x₀ : Fin N, p x₀ * T x₀ = wHom E_C3 p A := by
    unfold wHom
    rw [sum_fin3]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    dsimp [T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Fin.prod_univ_three]
    simp [E_C3]
    ring
  have hc3 := weightGood_C3 N hN A p hA hp
  rw [card_E_C3] at hc3
  have hpow2 := prob_pow_le Finset.univ p T (fun x _ => hp.1 x) hp.2 hT_nn (by omega : 1 ≤ 2)
  rw [hT_avg, ← hwHom_eq] at hpow2
  calc (wNrm p A) ^ 6 = ((wNrm p A) ^ 3) ^ 2 := by ring
    _ ≤ (wHom E_C3 p A) ^ 2 := pow_le_pow_left₀ (pow_nonneg (wNrm_nonneg hp.1 hA.1) 3) hc3 2
    _ ≤ wHom E_bowtie p A := hpow2

lemma weightGood_K23 : WeightGood E_K23 := by
  intro N _ A p hA hp
  rw [card_E_K23]
  let μ : (Fin N × Fin N) → ℝ := fun xy => p xy.1 * p xy.2
  have hμ_nn : ∀ xy ∈ (Finset.univ : Finset (Fin N × Fin N)), 0 ≤ μ xy :=
    fun xy _ => mul_nonneg (hp.1 xy.1) (hp.1 xy.2)
  have hμ1 : ∑ xy : Fin N × Fin N, μ xy = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only [μ]
    simp_rw [← Finset.mul_sum, hp.2, mul_one]
    exact hp.2
  let S2 : (Fin N × Fin N) → ℝ := fun xy => ∑ z : Fin N, p z * A xy.1 z * A z xy.2
  have hS2_nn : ∀ xy ∈ (Finset.univ : Finset (Fin N × Fin N)), 0 ≤ S2 xy := fun xy _ =>
    Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hp.1 z) (hA.1 xy.1 z)) (hA.1 z xy.2)
  have hwHom_eq : wHom E_K23 p A = ∑ xy : Fin N × Fin N, μ xy * (S2 xy) ^ 3 := by
    unfold wHom
    rw [sum_fin5, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
    dsimp [μ, S2]
    have hcube : (∑ z : Fin N, p z * A x₀ z * A z x₁) ^ 3 =
        (∑ z : Fin N, p z * A x₀ z * A z x₁) *
        (∑ z : Fin N, p z * A x₀ z * A z x₁) *
        (∑ z : Fin N, p z * A x₀ z * A z x₁) := by ring
    rw [hcube]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ =>
      Finset.sum_congr rfl fun x₄ _ => ?_
    rw [Fin.prod_univ_five]
    simp only [E_K23]
    simp [hA.2.1.apply x₂ x₁, hA.2.1.apply x₃ x₁, hA.2.1.apply x₄ x₁]
    ring
  have hpow3 := prob_pow_le Finset.univ μ S2 hμ_nn hμ1 hS2_nn (by omega : 1 ≤ 3)
  have hp2 := wNrm_sq_le_path2 hA hp
  have hsum_eq : ∑ xy : Fin N × Fin N, μ xy * S2 xy =
      ∑ x : Fin N, ∑ y : Fin N, p x * p y * (∑ z : Fin N, p z * A x z * A z y) := by
    rw [Fintype.sum_prod_type]
  rw [hsum_eq, ← hwHom_eq] at hpow3
  calc (wNrm p A) ^ 6 = ((wNrm p A) ^ 2) ^ 3 := by ring
    _ ≤ (∑ x : Fin N, ∑ y : Fin N, p x * p y * (∑ z : Fin N, p z * A x z * A z y)) ^ 3 :=
        pow_le_pow_left₀ (pow_nonneg (wNrm_nonneg hp.1 hA.1) 2) hp2 3
    _ ≤ wHom E_K23 p A := hpow3

lemma unifGood_P123 : UnifGood E_P123 := by
  intro N hN A hA
  rw [card_E_P123]
  have hk23 := weightGood_K23.unifGood N hN A hA
  rw [card_E_K23] at hk23
  refine hk23.trans ?_
  have hA2 : ∀ x y : Fin N, (A ^ 2) x y = ∑ z : Fin N, A x z * A z y := by
    intro x y; rw [sq, Matrix.mul_apply]
  have hA3 : ∀ x y : Fin N, (A ^ 3) x y = ∑ u : Fin N, ∑ w : Fin N, A x u * A u w * A w y := by
    intro x y
    have hp3 : A ^ 3 = A * (A * A) := by rw [pow_succ', pow_two]
    rw [hp3, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hk23_eq : wHom E_K23 (unifVec N) A =
      (N : ℝ)⁻¹ ^ 5 * ∑ x₀ : Fin N, ∑ x₁ : Fin N, ((A ^ 2) x₀ x₁) ^ 3 := by
    unfold wHom
    rw [sum_fin5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [hA2 x₀ x₁, show (∑ z : Fin N, A x₀ z * A z x₁) ^ 3 =
      (∑ z : Fin N, A x₀ z * A z x₁) * (∑ z : Fin N, A x₀ z * A z x₁) *
      (∑ z : Fin N, A x₀ z * A z x₁) by ring]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ =>
      Finset.sum_congr rfl fun x₄ _ => ?_
    rw [Fin.prod_univ_five]
    simp [E_K23, unifVec, hA.2.1.apply x₂ x₁, hA.2.1.apply x₃ x₁, hA.2.1.apply x₄ x₁]
    ring
  have hp123_eq : wHom E_P123 (unifVec N) A =
      (N : ℝ)⁻¹ ^ 5 * ∑ x₀ : Fin N, ∑ x₄ : Fin N, A x₀ x₄ * (A ^ 2) x₀ x₄ * (A ^ 3) x₀ x₄ := by
    unfold wHom
    rw [sum_fin5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    calc ∑ x₁ : Fin N, ∑ x₂ : Fin N, ∑ x₃ : Fin N, ∑ x₄ : Fin N,
            (∏ k : Fin 5, unifVec N (![x₀, x₁, x₂, x₃, x₄] k)) *
            (∏ e ∈ E_P123, A (![x₀, x₁, x₂, x₃, x₄] e.1) (![x₀, x₁, x₂, x₃, x₄] e.2))
        = ∑ x₁ : Fin N, ∑ x₂ : Fin N, ∑ x₄ : Fin N, ∑ x₃ : Fin N,
            (∏ k : Fin 5, unifVec N (![x₀, x₁, x₂, x₃, x₄] k)) *
            (∏ e ∈ E_P123, A (![x₀, x₁, x₂, x₃, x₄] e.1) (![x₀, x₁, x₂, x₃, x₄] e.2)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x₁ : Fin N, ∑ x₄ : Fin N, ∑ x₂ : Fin N, ∑ x₃ : Fin N,
            (∏ k : Fin 5, unifVec N (![x₀, x₁, x₂, x₃, x₄] k)) *
            (∏ e ∈ E_P123, A (![x₀, x₁, x₂, x₃, x₄] e.1) (![x₀, x₁, x₂, x₃, x₄] e.2)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x₄ : Fin N, ∑ x₁ : Fin N, ∑ x₂ : Fin N, ∑ x₃ : Fin N,
            (∏ k : Fin 5, unifVec N (![x₀, x₁, x₂, x₃, x₄] k)) *
            (∏ e ∈ E_P123, A (![x₀, x₁, x₂, x₃, x₄] e.1) (![x₀, x₁, x₂, x₃, x₄] e.2)) :=
          Finset.sum_comm
      _ = ∑ x₄ : Fin N, ∑ x₂ : Fin N, ∑ x₁ : Fin N, ∑ x₃ : Fin N,
            (∏ k : Fin 5, unifVec N (![x₀, x₁, x₂, x₃, x₄] k)) *
            (∏ e ∈ E_P123, A (![x₀, x₁, x₂, x₃, x₄] e.1) (![x₀, x₁, x₂, x₃, x₄] e.2)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (N : ℝ)⁻¹ ^ 5 * ∑ x₄ : Fin N, A x₀ x₄ * (A ^ 2) x₀ x₄ * (A ^ 3) x₀ x₄ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₄ _ => ?_
          symm
          rw [hA2 x₀ x₄, hA3 x₀ x₄]
          calc (N : ℝ)⁻¹ ^ 5 * (A x₀ x₄ * (∑ x₂ : Fin N, A x₀ x₂ * A x₂ x₄) *
                  (∑ x₁ : Fin N, ∑ x₃ : Fin N, A x₀ x₁ * A x₁ x₃ * A x₃ x₄))
              = ((N : ℝ)⁻¹ ^ 5 * A x₀ x₄ * (∑ x₂ : Fin N, A x₀ x₂ * A x₂ x₄)) *
                  (∑ x₁ : Fin N, ∑ x₃ : Fin N, A x₀ x₁ * A x₁ x₃ * A x₃ x₄) := by ring
            _ = (∑ x₂ : Fin N, (N : ℝ)⁻¹ ^ 5 * A x₀ x₄ * (A x₀ x₂ * A x₂ x₄)) *
                  (∑ x₁ : Fin N, ∑ x₃ : Fin N, A x₀ x₁ * A x₁ x₃ * A x₃ x₄) := by
                conv_lhs => enter [1]; rw [Finset.mul_sum]
            _ = ∑ x₂ : Fin N, ((N : ℝ)⁻¹ ^ 5 * A x₀ x₄ * (A x₀ x₂ * A x₂ x₄)) *
                  (∑ x₁ : Fin N, ∑ x₃ : Fin N, A x₀ x₁ * A x₁ x₃ * A x₃ x₄) :=
                Finset.sum_mul _ _ _
            _ = ∑ x₂ : Fin N, ∑ x₁ : Fin N, ∑ x₃ : Fin N,
                  (∏ k : Fin 5, unifVec N (![x₀, x₁, x₂, x₃, x₄] k)) *
                  (∏ e ∈ E_P123, A (![x₀, x₁, x₂, x₃, x₄] e.1) (![x₀, x₁, x₂, x₃, x₄] e.2)) := by
                refine Finset.sum_congr rfl fun x₂ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x₃ _ => ?_
                rw [Fin.prod_univ_five]
                simp [E_P123, unifVec]
                ring
  rw [hk23_eq, hp123_eq]
  exact mul_le_mul_of_nonneg_left (p123_ge_k23 hA.2.2) (by positivity)

lemma unifGood_G26 : UnifGood E_G26 := by
  intro N hN A hA
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [card_E_G26]
  have hp := unifVec_isProb hN
  set W := wNrm (unifVec N) A
  have hW_nn : 0 ≤ W := wNrm_nonneg hp.1 hA.1
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · rw [← hW0, zero_pow (by omega : 7 ≠ 0)]
    exact wHom_nonneg E_G26 hp.1 hA.1
  have hpaw_good : WeightGood (addLeaf E_C3 2) :=
    (extraGood_add_leaf extraGood_C3 2).weightGood
  have hpaw := hpaw_good.unifGood N hN A hA
  rw [addLeaf_card, card_E_C3] at hpaw
  let α : (Fin N × Fin N × Fin N) → ℝ := fun q => √(A q.1 q.2.1)
  let β : (Fin N × Fin N × Fin N) → ℝ := fun q =>
    √(A q.1 q.2.1) * (∑ u : Fin N, A q.1 u * A q.2.1 u * A q.2.2 u)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α β
  have hα2 : ∑ q : Fin N × Fin N × Fin N, α q ^ 2 = (N : ℝ) ^ 3 * W := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsum1 : ∀ x₀ x₁ : Fin N, ∑ x₂ : Fin N, α (x₀, x₁, x₂) ^ 2 = (N : ℝ) * A x₀ x₁ := by
      intro x₀ x₁
      dsimp [α]
      rw [Real.sq_sqrt (hA.1 x₀ x₁), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hsum1]
    dsimp [W]
    unfold wNrm unifVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [← Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    field_simp [hNpos.ne']
  have hβ2 : ∑ q : Fin N × Fin N × Fin N, β q ^ 2 =
      (N : ℝ) ^ 5 * wHom E_G26 (unifVec N) A := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    unfold wHom
    rw [sum_fin5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    dsimp [β]
    rw [mul_pow, Real.sq_sqrt (hA.1 x₀ x₁), sq]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
    rw [Fin.prod_univ_five]
    simp only [E_G26, unifVec]
    simp
    field_simp [hNpos.ne']
  have hαβ : ∑ q : Fin N × Fin N × Fin N, α q * β q =
      (N : ℝ) ^ 4 * wHom (addLeaf E_C3 2) (unifVec N) A := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    unfold wHom
    rw [sum_fin4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    -- On LHS we have ∑ x₂, α * β = ∑ x₂, ∑ u, ...; on RHS ∑ u (as x₂), ∑ x₃, ...
    have hlhs_inner : ∀ x₂ : Fin N, α (x₀, x₁, x₂) * β (x₀, x₁, x₂) =
        ∑ u : Fin N, A x₀ x₁ * A x₀ u * A x₁ u * A u x₂ := by
      intro x₂
      dsimp [α, β]
      rw [← mul_assoc, Real.mul_self_sqrt (hA.1 x₀ x₁), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hA.2.1.apply u x₂]
      ring
    simp_rw [hlhs_inner]
    have hcomm : (∑ x₂ : Fin N, ∑ u : Fin N, A x₀ x₁ * A x₀ u * A x₁ u * A u x₂) =
        ∑ u : Fin N, ∑ x₂ : Fin N, A x₀ x₁ * A x₀ u * A x₁ u * A u x₂ := Finset.sum_comm
    rw [hcomm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Fin.prod_univ_four]
    simp [addLeaf, E_C3, unifVec]
    field_simp [hNpos.ne']
  rw [hα2, hβ2, hαβ] at hcs
  have hpaw_scaled : (N : ℝ) ^ 4 * W ^ 4 ≤ (N : ℝ) ^ 4 * wHom (addLeaf E_C3 2) (unifVec N) A :=
    mul_le_mul_of_nonneg_left hpaw (by positivity)
  have hsq_le : ((N : ℝ) ^ 4 * W ^ 4) ^ 2 ≤
      ((N : ℝ) ^ 3 * W) * ((N : ℝ) ^ 5 * wHom E_G26 (unifVec N) A) :=
    (pow_le_pow_left₀ (by positivity) hpaw_scaled 2).trans hcs
  have h8 : ((N : ℝ) ^ 8 * W) * W ^ 7 ≤ ((N : ℝ) ^ 8 * W) * wHom E_G26 (unifVec N) A := by
    calc ((N : ℝ) ^ 8 * W) * W ^ 7 = ((N : ℝ) ^ 4 * W ^ 4) ^ 2 := by ring
      _ ≤ ((N : ℝ) ^ 3 * W) * ((N : ℝ) ^ 5 * wHom E_G26 (unifVec N) A) := hsq_le
      _ = ((N : ℝ) ^ 8 * W) * wHom E_G26 (unifVec N) A := by ring
  exact le_of_mul_le_mul_left h8 (by positivity)


private def E_P3 : Finset (Fin 3 × Fin 3) := addLeaf E_K2 1
private def E_P4 : Finset (Fin 4 × Fin 4) := addLeaf E_P3 2
private def E_K13 : Finset (Fin 4 × Fin 4) := addLeaf E_P3 1
private def E_paw : Finset (Fin 4 × Fin 4) := addLeaf E_C3 2
private def E_C3_iso : Finset (Fin 4 × Fin 4) := addIsolated E_C3
private def E_K4 : Finset (Fin 4 × Fin 4) := addApex E_C3

private def templates5 (t : Fin 30) : Finset (Fin 5 × Fin 5) :=
  match t.1 with
  | 0 => addIsolated E_P4
  | 1 => addIsolated E_K13
  | 2 => addIsolated E_C4
  | 3 => addIsolated E_paw
  | 4 => addIsolated E_K4e
  | 5 => addIsolated E_C3_iso
  | 6 => addIsolated E_K4
  | 7 => addLeaf E_P4 0
  | 8 => addLeaf E_P4 1
  | 9 => addLeaf E_K13 1
  | 10 => addLeaf E_C4 0
  | 11 => addLeaf E_paw 0
  | 12 => addLeaf E_paw 2
  | 13 => addLeaf E_paw 3
  | 14 => addLeaf E_K4e 0
  | 15 => addLeaf E_K4e 2
  | 16 => disconnK2 E_P3
  | 17 => disconnK2 E_C3
  | 18 => addApex E_P4
  | 19 => addApex E_K13
  | 20 => addApex E_C4
  | 21 => addApex E_paw
  | 22 => addApex E_K4e
  | 23 => addApex E_C3_iso
  | 24 => addApex E_K4
  | 25 => E_C5
  | 26 => E_bowtie
  | 27 => E_K23
  | 28 => E_P123
  | _ => E_G26

private def upperVec5 (b : Fin 10) : Fin 5 × Fin 5 :=
  match b.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)

private def pairBit5 (u v : Fin 5) : ℕ :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a == 0 then b - 1
  else if a == 1 then b + 2
  else if a == 2 then b + 4
  else 9

private def tMask5 (t : ℕ) : ℕ :=
  if t < 15 then
    if t < 7 then
      if t < 3 then
        if t < 1 then
          656
        else
          if t < 2 then
            400
          else
            720
      else
        if t < 5 then
          if t < 4 then
            688
          else
            496
        else
          if t < 6 then
            896
          else
            1008
    else
      if t < 11 then
        if t < 9 then
          if t < 8 then
            153
          else
            209
        else
          if t < 10 then
            113
          else
            157
      else
        if t < 13 then
          if t < 12 then
            155
          else
            403
        else
          if t < 14 then
            659
          else
            63
  else
    if t < 22 then
      if t < 18 then
        if t < 16 then
          311
        else
          if t < 17 then
            641
          else
            897
      else
        if t < 20 then
          if t < 19 then
            671
          else
            415
        else
          if t < 21 then
            735
          else
            703
    else
      if t < 26 then
        if t < 24 then
          if t < 23 then
            511
          else
            911
        else
          if t < 25 then
            1023
          else
            665
      else
        if t < 28 then
          if t < 27 then
            543
          else
            126
        else
          if t < 29 then
            811
          else
            493

private def witnessChunk (c : ℕ) : ℕ :=
  if c < 171 then
    if c < 85 then
      if c < 42 then
        if c < 21 then
          if c < 10 then
            if c < 5 then
              if c < 2 then
                if c < 1 then
                  0
                else
                  0
              else
                if c < 3 then
                  75498520576
                else
                  if c < 4 then
                    583569094976995328
                  else
                    632827817533374464
            else
              if c < 7 then
                if c < 6 then
                  577577
                else
                  146906546176
              else
                if c < 8 then
                  76951545056355136
                else
                  if c < 9 then
                    152067003069235200
                  else
                    583823668544016739
          else
            if c < 15 then
              if c < 12 then
                if c < 11 then
                  603523126056
                else
                  75224187525922816
              else
                if c < 13 then
                  57491471029239808
                else
                  if c < 14 then
                    217087575788134755
                  else
                    199355254130102384
            else
              if c < 18 then
                if c < 16 then
                  601314698101031267
                else
                  if c < 17 then
                    77440878700920832
                  else
                    45918947899413283
              else
                if c < 19 then
                  221538474593948450
                else
                  if c < 20 then
                    633331396214456648
                  else
                    633330266642340359
        else
          if c < 31 then
            if c < 26 then
              if c < 23 then
                if c < 22 then
                  577806
                else
                  552775712768
              else
                if c < 24 then
                  505010299255407424
                else
                  if c < 25 then
                    435794200505614336
                  else
                    360678727455351139
            else
              if c < 28 then
                if c < 27 then
                  212680901416
                else
                  581847814658071073
              else
                if c < 29 then
                  507226206253896464
                else
                  if c < 30 then
                    298120767550720523
                  else
                    223499384863068962
          else
            if c < 36 then
              if c < 33 then
                if c < 32 then
                  509204109763746315
                else
                  615603968119144448
              else
                if c < 34 then
                  613373042114435400
                else
                  if c < 35 then
                    361168018127348231
                  else
                    207740825553404707
            else
              if c < 39 then
                if c < 37 then
                  459941708932088610
                else
                  if c < 38 then
                    635299522021859598
                  else
                    612885977501274472
              else
                if c < 40 then
                  635058728515164684
                else
                  if c < 41 then
                    506736535090299240
                  else
                    477432576200871982
      else
        if c < 63 then
          if c < 52 then
            if c < 47 then
              if c < 44 then
                if c < 43 then
                  604000276763
                else
                  79164837199872000
              else
                if c < 45 then
                  223004108322242560
                else
                  if c < 46 then
                    595161246068673635
                  else
                    207236557235755072
            else
              if c < 49 then
                if c < 48 then
                  595403724994156584
                else
                  77441978211500032
              else
                if c < 50 then
                  79413368737307171
                else
                  if c < 51 then
                    223508797551844387
                  else
                    635301600323752199
          else
            if c < 57 then
              if c < 54 then
                if c < 53 then
                  599835875868168967
                else
                  63648529109273102
              else
                if c < 55 then
                  45916765789672480
                else
                  if c < 56 then
                    45920060567511587
                  else
                    615594061481566736
            else
              if c < 60 then
                if c < 58 then
                  619538956530784522
                else
                  if c < 59 then
                    223497202996644619
                  else
                    76952661012810627
              else
                if c < 61 then
                  39516491225289091
                else
                  if c < 62 then
                    595158160689404454
                  else
                    614861799429787757
        else
          if c < 74 then
            if c < 68 then
              if c < 65 then
                if c < 64 then
                  223516988100073551
                else
                  223016710309937152
              else
                if c < 66 then
                  619288027369885735
                else
                  if c < 67 then
                    451574391396046929
                  else
                    223013188394304337
            else
              if c < 71 then
                if c < 69 then
                  451570722688738087
                else
                  if c < 70 then
                    635298031667058970
                  else
                    614855204469672456
              else
                if c < 72 then
                  633335762323544106
                else
                  if c < 73 then
                    361178787759849831
                  else
                    314157073499099407
          else
            if c < 79 then
              if c < 76 then
                if c < 75 then
                  207728745969263388
                else
                  635054298286823688
              else
                if c < 77 then
                  615600658320876040
                else
                  if c < 78 then
                    207743110308452879
                  else
                    298128509493240345
            else
              if c < 82 then
                if c < 80 then
                  207748535310262543
                else
                  if c < 81 then
                    599096965770808067
                  else
                    601316898536736846
              else
                if c < 83 then
                  451078156522635887
                else
                  if c < 84 then
                    223018789321906234
                  else
                    307508311176385596
    else
      if c < 128 then
        if c < 106 then
          if c < 95 then
            if c < 90 then
              if c < 87 then
                if c < 86 then
                  559893
                else
                  556533809152
              else
                if c < 88 then
                  508951311803417200
                else
                  if c < 89 then
                    601306837798617088
                  else
                    367087788249844835
            else
              if c < 92 then
                if c < 91 then
                  207043758179
                else
                  583818139496094240
              else
                if c < 93 then
                  632835398090381840
                else
                  if c < 94 then
                    583816767521362187
                  else
                    221529058146786339
          else
            if c < 100 then
              if c < 97 then
                if c < 96 then
                  507233512466092298
                else
                  601318718231805952
              else
                if c < 98 then
                  217106457622417447
                else
                  if c < 99 then
                    459455696381444903
                  else
                    217102442902657063
            else
              if c < 103 then
                if c < 101 then
                  199369384073929511
                else
                  if c < 102 then
                    509197602878167322
                  else
                    612884759373728264
              else
                if c < 104 then
                  635306100075813389
                else
                  if c < 105 then
                    221535450406652007
                  else
                    188056644709976591
        else
          if c < 117 then
            if c < 111 then
              if c < 108 then
                if c < 107 then
                  573934166812
                else
                  441953514550600224
              else
                if c < 109 then
                  363392241830879760
                else
                  if c < 110 then
                    441954480650787082
                  else
                    207245032007537699
            else
              if c < 114 then
                if c < 112 then
                  223506871233091851
                else
                  if c < 113 then
                    295411564561324549
                  else
                    216856152767992164
              else
                if c < 115 then
                  437275158121746541
                else
                  if c < 116 then
                    583821161344016740
                  else
                    217104281146558573
          else
            if c < 122 then
              if c < 119 then
                if c < 118 then
                  367334079324510743
                else
                  45431206323621991
              else
                if c < 120 then
                  471783285942805005
                else
                  if c < 121 then
                    363398838669730312
                  else
                    351578782385248783
            else
              if c < 125 then
                if c < 123 then
                  363387932111295260
                else
                  if c < 124 then
                    506740930551939692
                  else
                    343466032903668365
              else
                if c < 126 then
                  223014289319417938
                else
                  if c < 127 then
                    59739239229882991
                  else
                    363407457681563730
      else
        if c < 149 then
          if c < 138 then
            if c < 133 then
              if c < 130 then
                if c < 129 then
                  635044422186172416
                else
                  455997749444741960
              else
                if c < 131 then
                  367078988880320547
                else
                  if c < 132 then
                    203800327843140615
                  else
                    635047564754327586
            else
              if c < 135 then
                if c < 134 then
                  579390457140120590
                else
                  614856304217344521
              else
                if c < 136 then
                  631118047369281866
                else
                  if c < 137 then
                    221534482193516648
                  else
                    633348815061451310
          else
            if c < 143 then
              if c < 140 then
                if c < 139 then
                  619527029619328046
                else
                  631113664350929511
              else
                if c < 141 then
                  613381844092998664
                else
                  if c < 142 then
                    619554189738529551
                  else
                    296158190293406733
            else
              if c < 146 then
                if c < 144 then
                  619546664863210012
                else
                  if c < 145 then
                    599098065281390851
                  else
                    599101380727718222
              else
                if c < 147 then
                  455018800559440718
                else
                  if c < 148 then
                    217107711461335100
                  else
                    199374744243806780
        else
          if c < 160 then
            if c < 154 then
              if c < 151 then
                if c < 150 then
                  216849332073699605
                else
                  39520228054731528
              else
                if c < 152 then
                  477694256682965273
                else
                  if c < 153 then
                    361180024441852936
                  else
                    601824328453133071
            else
              if c < 157 then
                if c < 155 then
                  367328493469748239
                else
                  if c < 156 then
                    504770605716013675
                  else
                    613398080997478541
              else
                if c < 158 then
                  220798771510395730
                else
                  if c < 159 then
                    63679883266687822
                  else
                    367348365008216189
          else
            if c < 165 then
              if c < 162 then
                if c < 161 then
                  451075079232067842
                else
                  223029618358667355
              else
                if c < 163 then
                  43217705525191004
                else
                  if c < 164 then
                    190027555611891804
                  else
                    633351189325554523
            else
              if c < 168 then
                if c < 166 then
                  470782897574942996
                else
                  if c < 167 then
                    470783996867281294
                  else
                    619303807853566002
              else
                if c < 169 then
                  361187720793737359
                else
                  if c < 170 then
                    619302726908844085
                  else
                    605882450740
  else
    if c < 256 then
      if c < 213 then
        if c < 192 then
          if c < 181 then
            if c < 176 then
              if c < 173 then
                if c < 172 then
                  153808482586329088
                else
                  632826718020698112
              else
                if c < 174 then
                  504755001986818088
                else
                  if c < 175 then
                    632831948997724224
                  else
                    154050675896239203
            else
              if c < 178 then
                if c < 177 then
                  152084595272056832
                else
                  477425044981687121
              else
                if c < 179 then
                  506743522533577511
                else
                  if c < 180 then
                    506739694335483943
                  else
                    152081296734603345
          else
            if c < 186 then
              if c < 183 then
                if c < 182 then
                  631102082157957402
                else
                  613370713679120912
              else
                if c < 184 then
                  477675703560094243
                else
                  if c < 185 then
                    190003907729343520
                  else
                    613373884199510282
            else
              if c < 189 then
                if c < 187 then
                  633319136237363979
                else
                  if c < 188 then
                    633333545677791496
                  else
                    581855411661462024
              else
                if c < 190 then
                  351327251179542799
                else
                  if c < 191 then
                    190010097308060185
                  else
                    633338835388228111
        else
          if c < 202 then
            if c < 197 then
              if c < 194 then
                if c < 193 then
                  507235981825409024
                else
                  505003939398476039
              else
                if c < 195 then
                  361169014290146055
                else
                  if c < 196 then
                    351574553216352803
                  else
                    316108837914838051
            else
              if c < 199 then
                if c < 198 then
                  351571525725512206
                else
                  189264917781614951
              else
                if c < 200 then
                  456020732344180778
                else
                  if c < 201 then
                    77452133136538120
                  else
                    207745326953863439
          else
            if c < 207 then
              if c < 204 then
                if c < 203 then
                  633324678897240860
                else
                  153805788049326979
              else
                if c < 205 then
                  189271615606145411
                else
                  if c < 206 then
                    360679843411943503
                  else
                    307480823382433901
            else
              if c < 210 then
                if c < 208 then
                  633344133284020774
                else
                  if c < 209 then
                    151588715289142019
                  else
                    459453104400158778
              else
                if c < 211 then
                  315370225189264444
                else
                  if c < 212 then
                    506745159971692622
                  else
                    149882730097812079
      else
        if c < 234 then
          if c < 223 then
            if c < 218 then
              if c < 215 then
                if c < 214 then
                  635306614622282517
                else
                  619281682552901664
              else
                if c < 216 then
                  471764761222595400
                else
                  if c < 217 then
                    635045110177128480
                  else
                    188037714115202058
            else
              if c < 220 then
                if c < 219 then
                  635289457316632612
                else
                  635303765993851495
              else
                if c < 221 then
                  581856612640641800
                else
                  if c < 222 then
                    635316803466726159
                  else
                    188039776228918314
          else
            if c < 228 then
              if c < 225 then
                if c < 224 then
                  635309248526752028
                else
                  599093667231734017
              else
                if c < 226 then
                  619540191804660042
                else
                  if c < 227 then
                    315366879909153548
                  else
                    601823602637414730
            else
              if c < 231 then
                if c < 229 then
                  438026062788731660
                else
                  if c < 230 then
                    579393755677235475
                  else
                    614860682771829099
              else
                if c < 232 then
                  154063022563268942
                else
                  if c < 233 then
                    505032564311230605
                  else
                    154057256548501629
        else
          if c < 245 then
            if c < 239 then
              if c < 236 then
                if c < 235 then
                  351562851792591954
                else
                  351589756359025255
              else
                if c < 237 then
                  471766776106214152
                else
                  if c < 238 then
                    351576718886506780
                  else
                    298129883345769514
            else
              if c < 242 then
                if c < 240 then
                  351582336710779663
                else
                  if c < 241 then
                    342707228230865154
                  else
                    601331020958195804
              else
                if c < 243 then
                  58980349318201692
                else
                  if c < 244 then
                    619558516637091932
                  else
                    601825597333772636
          else
            if c < 250 then
              if c < 247 then
                if c < 246 then
                  153803320307798292
                else
                  189270281708279949
              else
                if c < 248 then
                  579647691918025038
                else
                  if c < 249 then
                    79442094635360619
                  else
                    579652781475041405
            else
              if c < 253 then
                if c < 251 then
                  619531157084965970
                else
                  if c < 252 then
                    635062956982685838
                  else
                    581864343054193038
              else
                if c < 254 then
                  351336045167038517
                else
                  if c < 255 then
                    298137581563435101
                  else
                    619551167906897973
    else
      if c < 299 then
        if c < 277 then
          if c < 266 then
            if c < 261 then
              if c < 258 then
                if c < 257 then
                  508942427881472000
                else
                  314134225890888711
              else
                if c < 259 then
                  367079983164100642
                else
                  if c < 260 then
                    345663851396793160
                  else
                    367083251635232803
            else
              if c < 263 then
                if c < 262 then
                  74986079102620686
                else
                  181383620313009160
              else
                if c < 264 then
                  459961346065633561
                else
                  if c < 265 then
                    77452973338465032
                  else
                    619557509653662479
          else
            if c < 271 then
              if c < 268 then
                if c < 267 then
                  477663521096782863
                else
                  477690666184368743
              else
                if c < 269 then
                  438021698799033352
                else
                  if c < 270 then
                    63659705427757596
                  else
                    45928306092329997
            else
              if c < 274 then
                if c < 272 then
                  477683006018183951
                else
                  if c < 273 then
                    468807897538040066
                  else
                    506756530174320732
              else
                if c < 275 then
                  57010028239405915
                else
                  if c < 276 then
                    615618261563938907
                  else
                    223523589412362588
        else
          if c < 288 then
            if c < 282 then
              if c < 279 then
                if c < 278 then
                  216850431586275604
                else
                  189265609067008104
              else
                if c < 280 then
                  223520873160696138
                else
                  if c < 281 then
                    363397739394046473
                  else
                    63664223737158190
            else
              if c < 285 then
                if c < 283 then
                  509191881732707374
                else
                  if c < 284 then
                    362661889189153387
                  else
                    631133474136574093
              else
                if c < 286 then
                  79180576221333629
                else
                  if c < 287 then
                    45944219544652622
                  else
                    509211347395830610
          else
            if c < 293 then
              if c < 290 then
                if c < 289 then
                  313155231661072643
                else
                  315374063037487164
              else
                if c < 291 then
                  315371292533987900
                else
                  if c < 292 then
                    75244052615848270
                  else
                    57511126965969742
            else
              if c < 296 then
                if c < 294 then
                  202818464195715349
                else
                  if c < 295 then
                    187057100082565263
                  else
                    508964145196343346
              else
                if c < 297 then
                  77460944270184846
                else
                  if c < 298 then
                    477439878425415733
                  else
                    635294870325498676
      else
        if c < 320 then
          if c < 309 then
            if c < 304 then
              if c < 301 then
                if c < 300 then
                  149864833015664913
                else
                  614851473285892227
              else
                if c < 302 then
                  307490970297320527
                else
                  if c < 303 then
                    315362115214182500
                  else
                    635314916833762383
            else
              if c < 306 then
                if c < 305 then
                  149863577553230851
                else
                  298148144019456570
              else
                if c < 307 then
                  307488923962459214
                else
                  if c < 308 then
                    504774983329817404
                  else
                    630881227017163887
          else
            if c < 314 then
              if c < 311 then
                if c < 310 then
                  181143770806639637
                else
                  181388976723203179
              else
                if c < 312 then
                  583588202295073338
                else
                  if c < 313 then
                    181392004675275883
                  else
                    441724543449629309
            else
              if c < 317 then
                if c < 315 then
                  615590501774006615
                else
                  if c < 316 then
                    631122303549588111
                  else
                    613390606133496462
              else
                if c < 318 then
                  595422123338023477
                else
                  if c < 319 then
                    296167252968129586
                  else
                    615610290869377588
        else
          if c < 331 then
            if c < 325 then
              if c < 322 then
                if c < 321 then
                  23761838799227907
                else
                  581874785252311868
              else
                if c < 323 then
                  307489989427741807
                else
                  if c < 324 then
                    79184683251866170
                  else
                    79190186451295310
            else
              if c < 328 then
                if c < 326 then
                  198878910275292181
                else
                  if c < 327 then
                    181146121813541518
                  else
                    505023730626528093
              else
                if c < 329 then
                  361188545964067470
                else
                  if c < 330 then
                    79433159965868597
                  else
                    316101143466247221
          else
            if c < 336 then
              if c < 333 then
                if c < 332 then
                  154069209531423375
                else
                  438030460839402126
              else
                if c < 334 then
                  63668344626487860
                else
                  if c < 335 then
                    298138136150594610
                  else
                    316121005843423797
            else
              if c < 339 then
                if c < 337 then
                  631127976573456646
                else
                  if c < 338 then
                    344689755519473813
                  else
                    79437002959012245
              else
                if c < 340 then
                  362669959477102741
                else
                  if c < 341 then
                    307500717711954325
                  else
                    577816

private def lookupWitness (m : ℕ) : ℕ :=
  ((witnessChunk (m / 3)) >>> (20 * (m % 3))) % 1048576

private def popcount10 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) +
  ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) + ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1)

private def decPerm (w : ℕ) (k : Fin 5) : Fin 5 :=
  ⟨((w >>> (5 + 3 * k.1)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

private def decTemplate (w : ℕ) : Fin 30 :=
  ⟨(w % 32) % 30, Nat.mod_lt _ (by decide)⟩

private def allDiff5 (f : Fin 5 → Fin 5) : Bool :=
  (f 0 != f 1) && (f 0 != f 2) && (f 0 != f 3) && (f 0 != f 4) &&
  (f 1 != f 2) && (f 1 != f 3) && (f 1 != f 4) &&
  (f 2 != f 3) && (f 2 != f 4) && (f 3 != f 4)

private def checkBit5 (m tm : ℕ) (f : Fin 5 → Fin 5) (b : Fin 10) : Bool :=
  let p := upperVec5 b
  m.testBit b.1 == tm.testBit (pairBit5 (f p.1) (f p.2))

private def checkMask10 (m : ℕ) : Bool :=
  if popcount10 m < 3 then true
  else
    let w := lookupWitness m
    let t := decTemplate w
    let f := decPerm w
    let tm := tMask5 t.1
    allDiff5 f &&
      checkBit5 m tm f 0 && checkBit5 m tm f 1 && checkBit5 m tm f 2 &&
      checkBit5 m tm f 3 && checkBit5 m tm f 4 && checkBit5 m tm f 5 &&
      checkBit5 m tm f 6 && checkBit5 m tm f 7 && checkBit5 m tm f 8 &&
      checkBit5 m tm f 9

private lemma checkMask10_grid : ∀ a b : Fin 32, checkMask10 (a.1 * 32 + b.1) = true := by decide

private lemma checkMask10_all {m : ℕ} (hm : m < 1024) : checkMask10 m = true := by
  have ha : m / 32 < 32 := by omega
  have hb : m % 32 < 32 := Nat.mod_lt _ (by decide)
  have h := checkMask10_grid ⟨m / 32, ha⟩ ⟨m % 32, hb⟩
  have heq : (m / 32) * 32 + m % 32 = m := by omega
  simpa [heq] using h

private lemma tMask5_spec : ∀ (t : Fin 30) (u v : Fin 5), u ≠ v →
    (tMask5 t.1).testBit (pairBit5 u v) = decide (ordPair u v ∈ templates5 t) := by
  decide

private lemma upperVec5_inj : Function.Injective upperVec5 := by decide

private lemma upperVec5_lt : ∀ b : Fin 10, (upperVec5 b).1 < (upperVec5 b).2 := by decide

private lemma upperVec5_surj : ∀ p : Fin 5 × Fin 5, p.1 < p.2 → ∃ b : Fin 10, upperVec5 b = p := by
  decide

private lemma templates5_isUpper (t : Fin 30) : IsUpperSimple (templates5 t) := by
  revert t
  unfold IsUpperSimple
  decide

private def packBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
  (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
  (if b9 then 512 else 0)

private lemma packBits_lt : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    packBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 < 1024 := by decide

private lemma packBits_pop : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    popcount10 (packBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) =
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
      (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) +
      (if b9 then 1 else 0) := by decide

private lemma packBits_testBit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (k : Fin 10),
    (packBits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).testBit k.1 =
      (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] k) := by decide

private lemma allDiff5_inj {f : Fin 5 → Fin 5} (h : allDiff5 f = true) : Function.Injective f := by
  have haux : ∀ (x0 x1 x2 x3 x4 : Fin 5),
      allDiff5 ![x0, x1, x2, x3, x4] = true → Function.Injective ![x0, x1, x2, x3, x4] := by
    decide
  have hf_eq : ![f 0, f 1, f 2, f 3, f 4] = f := by
    ext k; fin_cases k <;> rfl
  rw [← hf_eq] at h ⊢
  exact haux (f 0) (f 1) (f 2) (f 3) (f 4) h

private lemma card_filter_fin10 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (Finset.univ.filter (fun k : Fin 10 =>
      (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] k) = true)).card =
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
      (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) +
      (if b9 then 1 else 0) := by decide

private lemma mem_permEdges_symm_iff {σ : Equiv.Perm (Fin 5)} {T : Finset (Fin 5 × Fin 5)}
    (hT : IsUpperSimple T) {a b : Fin 5} (hab : a < b) :
    ordPair (σ a) (σ b) ∈ T ↔ (a, b) ∈ permEdges σ.symm T := by
  constructor
  · intro hmem
    unfold permEdges
    rw [Finset.mem_image]
    refine ⟨ordPair (σ a) (σ b), hmem, ?_⟩
    by_cases hle : σ a ≤ σ b
    · simp [ordPair, hle, hab.le]
    · have hnot : ¬ (b ≤ a) := not_le.mpr hab
      simp [ordPair, hle, hnot]
  · intro hmem
    unfold permEdges at hmem
    rcases Finset.mem_image.mp hmem with ⟨e, heT, heq⟩
    have he_lt : e.1 < e.2 := hT e heT
    unfold ordPair at heq
    split_ifs at heq with hle
    · rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
      dsimp only at ha hb
      subst ha hb
      simp [ordPair, he_lt.le, heT]
    · rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
      dsimp only at ha hb
      subst ha hb
      have hnot : ¬ (e.2 ≤ e.1) := not_le.mpr he_lt
      simp [ordPair, hnot, heT]

theorem exists_template_perm_fin5 {E : Finset (Fin 5 × Fin 5)}
    (hE : IsUpperSimple E) (hcard : 3 ≤ E.card) :
    ∃ (t : Fin 30) (σ : Equiv.Perm (Fin 5)), E = permEdges σ (templates5 t) := by
  let P : Fin 10 → Bool := fun k => decide (upperVec5 k ∈ E)
  let m : ℕ := packBits (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) (P 7) (P 8) (P 9)
  have hm_lt : m < 1024 := packBits_lt _ _ _ _ _ _ _ _ _ _
  have hm_bit : ∀ k : Fin 10, m.testBit k.1 = P k := by
    intro k
    rw [packBits_testBit]
    fin_cases k <;> rfl
  have hE_eq_img : E = (Finset.univ.filter (fun k : Fin 10 => P k = true)).image upperVec5 := by
    ext p
    rw [Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨k, rfl⟩ := upperVec5_surj p (hE p hp)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, decide_eq_true hp⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact of_decide_eq_true (Finset.mem_filter.mp hk).2
  have hm_pop : popcount10 m = E.card := by
    have hP_vec : ![P 0, P 1, P 2, P 3, P 4, P 5, P 6, P 7, P 8, P 9] = P := by
      ext k; fin_cases k <;> rfl
    rw [hE_eq_img, Finset.card_image_of_injective _ upperVec5_inj, ← hP_vec,
      card_filter_fin10, packBits_pop]
  have hchk := checkMask10_all hm_lt
  unfold checkMask10 at hchk
  have hnot_lt : ¬ (popcount10 m < 3) := by omega
  rw [if_neg hnot_lt] at hchk
  set w := lookupWitness m
  set t := decTemplate w
  set f := decPerm w
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdiff, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩, hb9⟩
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp (allDiff5_inj hdiff)
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f hbij
  have hb_all : ∀ k : Fin 10, checkBit5 m (tMask5 t.1) f k = true := by
    intro k; fin_cases k
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6
    · exact hb7
    · exact hb8
    · exact hb9
  refine ⟨t, σ.symm, ?_⟩
  ext ⟨a, b⟩
  by_cases hab : a < b
  · obtain ⟨k, hk⟩ := upperVec5_surj (a, b) hab
    have hbk := hb_all k
    unfold checkBit5 at hbk
    rw [beq_iff_eq, hm_bit k] at hbk
    have hne_f : f (upperVec5 k).1 ≠ f (upperVec5 k).2 :=
      fun heq => (upperVec5_lt k).ne (hbij.1 heq)
    rw [tMask5_spec t _ _ hne_f] at hbk
    dsimp [P] at hbk
    rw [hk] at hbk
    have hiff : ((a, b) ∈ E) ↔ (ordPair (σ a) (σ b) ∈ templates5 t) :=
      decide_eq_decide.mp hbk
    exact hiff.trans (mem_permEdges_symm_iff (templates5_isUpper t) hab)
  · have hnotE : (a, b) ∉ E := fun hm => hab (hE (a, b) hm)
    have hUpperPerm : IsUpperSimple (permEdges σ.symm (templates5 t)) := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      have hne : σ.symm e.1 ≠ σ.symm e.2 :=
        fun hh => (templates5_isUpper t e he).ne (σ.symm.injective hh)
      unfold ordPair
      split_ifs with hle
      · exact lt_of_le_of_ne hle hne
      · exact lt_of_not_ge hle
    have hnotP : (a, b) ∉ permEdges σ.symm (templates5 t) :=
      fun hm => hab (hUpperPerm (a, b) hm)
    simp [hnotE, hnotP]


private lemma extraGood_P3 : ExtraGood E_P3 := extraGood_add_leaf extraGood_K2 1
private lemma extraGood_P4 : ExtraGood E_P4 := extraGood_add_leaf extraGood_P3 2
private lemma extraGood_K13 : ExtraGood E_K13 := extraGood_add_leaf extraGood_P3 1
private lemma extraGood_paw : ExtraGood E_paw := extraGood_add_leaf extraGood_C3 2
private lemma weightGood_C3_iso : WeightGood E_C3_iso := weightGood_add_isolated weightGood_C3
private lemma weightGood_K4 : WeightGood E_K4 :=
  weightGood_add_apex (by decide) (by decide) (by decide) (by decide) weightGood_C3

private lemma templates5_unifGood (t : Fin 30) : UnifGood (templates5 t) := by
  fin_cases t
  · dsimp [templates5]; exact unifGood_add_isolated extraGood_P4.weightGood.unifGood
  · dsimp [templates5]; exact unifGood_add_isolated extraGood_K13.weightGood.unifGood
  · dsimp [templates5]; exact unifGood_add_isolated extraGood_C4.weightGood.unifGood
  · dsimp [templates5]; exact unifGood_add_isolated extraGood_paw.weightGood.unifGood
  · dsimp [templates5]; exact unifGood_add_isolated extraGood_K4_sub_e.weightGood.unifGood
  · dsimp [templates5]; exact unifGood_add_isolated weightGood_C3_iso.unifGood
  · dsimp [templates5]; exact unifGood_add_isolated weightGood_K4.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_P4 0).weightGood.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_P4 1).weightGood.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_K13 1).weightGood.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_C4 0).weightGood.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_paw 0).weightGood.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_paw 2).weightGood.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_paw 3).weightGood.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_K4_sub_e 0).weightGood.unifGood
  · dsimp [templates5]; exact (extraGood_add_leaf extraGood_K4_sub_e 2).weightGood.unifGood
  · dsimp [templates5]; exact (weightGood_disconn_K2 extraGood_P3.weightGood).unifGood
  · dsimp [templates5]; exact (weightGood_disconn_K2 weightGood_C3).unifGood
  · dsimp [templates5]
    exact (weightGood_add_apex (by decide) (by decide) (by decide) (by decide)
      extraGood_P4.weightGood).unifGood
  · dsimp [templates5]
    exact (weightGood_add_apex (by decide) (by decide) (by decide) (by decide)
      extraGood_K13.weightGood).unifGood
  · dsimp [templates5]
    exact (weightGood_add_apex (by decide) (by decide) (by decide) (by decide)
      extraGood_C4.weightGood).unifGood
  · dsimp [templates5]
    exact (weightGood_add_apex (by decide) (by decide) (by decide) (by decide)
      extraGood_paw.weightGood).unifGood
  · dsimp [templates5]
    exact (weightGood_add_apex (by decide) (by decide) (by decide) (by decide)
      extraGood_K4_sub_e.weightGood).unifGood
  · dsimp [templates5]
    exact (weightGood_add_apex (by decide) (by decide) (by decide) (by decide)
      weightGood_C3_iso).unifGood
  · dsimp [templates5]
    exact (weightGood_add_apex (by decide) (by decide) (by decide) (by decide)
      weightGood_K4).unifGood
  · dsimp [templates5]; exact weightGood_C5.unifGood
  · dsimp [templates5]; exact weightGood_bowtie.unifGood
  · dsimp [templates5]; exact weightGood_K23.unifGood
  · dsimp [templates5]; exact unifGood_P123
  · dsimp [templates5]; exact unifGood_G26

theorem unifGood_fin5 {E : Finset (Fin 5 × Fin 5)}
    (hE : IsUpperSimple E) (hcard : 3 ≤ E.card) : UnifGood E := by
  obtain ⟨t, σ, rfl⟩ := exists_template_perm_fin5 hE hcard
  exact (templates5_unifGood t).perm (templates5_isUpper t) σ

theorem unifGood_le_five : ∀ (n : ℕ), n ≤ 5 → ∀ {E : Finset (Fin n × Fin n)},
    IsUpperSimple E → 3 ≤ E.card → UnifGood E
  | 0, _, E, hE, hcard => by
      have hsub : E ⊆ Finset.univ.filter (fun p : Fin 0 × Fin 0 => p.1 < p.2) :=
        fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, hE p hp⟩
      have hle := Finset.card_le_card hsub
      have hU : (Finset.univ.filter (fun p : Fin 0 × Fin 0 => p.1 < p.2)).card = 0 := by decide
      omega
  | 1, _, E, hE, hcard => by
      have hsub : E ⊆ Finset.univ.filter (fun p : Fin 1 × Fin 1 => p.1 < p.2) :=
        fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, hE p hp⟩
      have hle := Finset.card_le_card hsub
      have hU : (Finset.univ.filter (fun p : Fin 1 × Fin 1 => p.1 < p.2)).card = 0 := by decide
      omega
  | 2, _, E, hE, hcard => by
      have hsub : E ⊆ Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2) :=
        fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, hE p hp⟩
      have hle := Finset.card_le_card hsub
      have hU : (Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2)).card = 1 := by decide
      omega
  | 3, _, E, hE, hcard => by
      have hE5 : IsUpperSimple (addIsolated (addIsolated E)) :=
        addIsolated_isUpperSimple (addIsolated_isUpperSimple hE)
      have hc5 : 3 ≤ (addIsolated (addIsolated E)).card := by
        rw [addIsolated_card, addIsolated_card]; exact hcard
      exact unifGood_add_isolated_iff.mp (unifGood_add_isolated_iff.mp (unifGood_fin5 hE5 hc5))
  | 4, _, E, hE, hcard => by
      have hE5 : IsUpperSimple (addIsolated E) := addIsolated_isUpperSimple hE
      have hc5 : 3 ≤ (addIsolated E).card := by
        rw [addIsolated_card]; exact hcard
      exact unifGood_add_isolated_iff.mp (unifGood_fin5 hE5 hc5)
  | 5, _, E, hE, hcard => unifGood_fin5 hE hcard
  | _ + 6, hn, _, _, _ => absurd hn (by omega)

end SidComb

open scoped Classical in
private lemma isUpperSimple_edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    SidComb.IsUpperSimple (OMA.S_arxiv_1905_08210.edgePairs G) := by
  intro e he
  unfold OMA.S_arxiv_1905_08210.edgePairs at he
  exact (Finset.mem_filter.mp he).2.1

theorem OMA.solution : OMA.R_arxiv_1905_08210_R1.H1 := by
  intro n G g hn hcard hmeas hnn hsym hbdd hspec
  refine SidPart1.discretize_reduction G g hmeas hnn hsym hbdd hspec ?_
  intro N hN A hA_nn hA_sym hA_psd
  have hunif : SidComb.UnifGood (OMA.S_arxiv_1905_08210.edgePairs G) :=
    SidComb.unifGood_le_five n hn (isUpperSimple_edgePairs G) hcard
  have hineq := hunif N hN A ⟨hA_nn, hA_sym, hA_psd⟩
  have hwNrm : SidComb.wNrm (SidComb.unifVec N) A =
      (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, A i j := by
    unfold SidComb.wNrm SidComb.unifVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hwHom : SidComb.wHom (OMA.S_arxiv_1905_08210.edgePairs G) (SidComb.unifVec N) A =
      (N : ℝ)⁻¹ ^ n * ∑ v : Fin n → Fin N,
        ∏ e ∈ OMA.S_arxiv_1905_08210.edgePairs G, A (v e.1) (v e.2) := by
    unfold SidComb.wHom SidComb.unifVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hp : (∏ _k : Fin n, (N : ℝ)⁻¹) = (N : ℝ)⁻¹ ^ n := by simp
    rw [hp]
  rw [← hwNrm, ← hwHom]
  exact hineq
