import OMAStatements.S_mo_209042
open OMA.S_mo_209042
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

lemma oma_normalized {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B μ) {k : ℕ} (hk : 0 < k) :
    HasLaw (fun ω => B k ω / Real.sqrt k) (gaussianReal 0 1) μ := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := Real.sqrt_pos.2 hp
  have hc : HasLaw (fun x : ℝ => (Real.sqrt k)⁻¹ * x) (gaussianReal 0 1)
      (gaussianReal 0 (k : ℝ≥0)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply Subtype.ext
    change (Real.sqrt (k : ℝ))⁻¹ ^ 2 * (k : ℝ) = 1
    calc
      _ = (Real.sqrt (k : ℝ))⁻¹ ^ 2 * (Real.sqrt (k : ℝ)) ^ 2 := by rw [Real.sq_sqrt hp.le]
      _ = 1 := by field_simp
  simpa only [div_eq_mul_inv, mul_comm] using hc.fun_comp (h.hasLaw_eval (k : ℝ≥0))

lemma oma_gaussian_half (v : ℝ≥0) : 1 ≤ 2 * gaussianReal 0 v (Set.Ici 0) := by
  have hn : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    have he := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at he
    have hm : Measurable (fun x : ℝ => -x) := by fun_prop
    have hset : (fun x : ℝ => -x) ⁻¹' Set.Ici 0 = Set.Iic 0 := by
      ext x
      simp
    have hh := congrArg (fun (p : Measure ℝ) => p (Set.Ici 0)) he
    simpa only [Measure.map_apply hm measurableSet_Ici, hset] using hh
  have hu : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total x 0
  have h := measure_union_le (μ := gaussianReal 0 v) (Set.Iic 0) (Set.Ici 0)
  rw [hu, measure_univ, hn, ← two_mul] at h
  exact h

lemma oma_grid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B μ)
    (n m : ℕ) (hn : 0 < n) (a : ℝ)
    (d : ℕ) (t : Fin (d + 1) → ℕ) (ht : StrictMono t)
    (htm : ∀ i, n ≤ t i ∧ t i ≤ m) (b : ℝ) :
    μ {ω | ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ a < B k ω / Real.sqrt k}ᶜ ≤
      (d : ℝ≥0∞) * gaussianReal 0 1 (Set.Iio (-b)) +
      ∏ i : Fin d, gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ))
        (Set.Iic (a * Real.sqrt (t i.succ) + b * Real.sqrt (t i.castSucc))) := by
  let L : Fin d → Set Ω := fun i =>
    {ω | B (t i.castSucc : ℝ≥0) ω / Real.sqrt (t i.castSucc) < -b}
  let X : Fin d → Ω → ℝ := fun i ω => B (t i.succ : ℝ≥0) ω - B (t i.castSucc : ℝ≥0) ω
  let C : Fin d → Set ℝ := fun i => Set.Iic
    (a * Real.sqrt (t i.succ) + b * Real.sqrt (t i.castSucc))
  have hs (i : Fin (d+1)) : 0 < Real.sqrt (t i) := by
    apply Real.sqrt_pos.2
    exact_mod_cast hn.trans_le (htm i).1
  have hsub : {ω | ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ a < B k ω / Real.sqrt k}ᶜ ⊆
      (⋃ i, L i) ∪ (⋂ i, X i ⁻¹' C i) := by
    intro ω hω
    by_cases hL : ω ∈ ⋃ i, L i
    · exact Or.inl hL
    · apply Or.inr
      refine Set.mem_iInter.mpr fun i => ?_
      have hl : -b ≤ B (t i.castSucc : ℝ≥0) ω / Real.sqrt (t i.castSucc) :=
        le_of_not_gt (fun hi => hL (Set.mem_iUnion.mpr ⟨i, hi⟩))
      have hu : B (t i.succ : ℝ≥0) ω / Real.sqrt (t i.succ) ≤ a :=
        le_of_not_gt (fun hi => hω ⟨t i.succ, (htm _).1, (htm _).2, hi⟩)
      have hl' := (le_div_iff₀ (hs i.castSucc)).mp hl
      have hu' := (div_le_iff₀ (hs i.succ)).mp hu
      change X i ω ≤ _
      dsimp [X]
      linarith
  have hL : μ (⋃ i, L i) ≤ (d : ℝ≥0∞) * gaussianReal 0 1 (Set.Iio (-b)) := by
    refine (measure_iUnion_fintype_le μ L).trans ?_
    have he (i : Fin d) : μ (L i) = gaussianReal 0 1 (Set.Iio (-b)) :=
      (oma_normalized h (hn.trans_le (htm i.castSucc).1)).measure_eq measurableSet_Iio
    simp [he, nsmul_eq_mul]
  have hi : iIndepFun X μ := h.hasIndepIncrements d (fun i => (t i : ℝ≥0))
    (fun i j hij => by
      change (t i : ℝ≥0) ≤ (t j : ℝ≥0)
      exact_mod_cast ht.monotone hij)
  have he (i : Fin d) : μ (X i ⁻¹' C i) =
      gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ)) (C i) := by
    have hl := h.hasLaw_sub (t i.succ : ℝ≥0) (t i.castSucc : ℝ≥0)
    have hm := Measure.map_apply_of_aemeasurable hl.aemeasurable
      (show MeasurableSet (C i) from measurableSet_Iic)
    rw [hl.map_eq] at hm
    have e : X i ⁻¹' C i = (B (t i.succ : ℝ≥0) - B (t i.castSucc : ℝ≥0)) ⁻¹' C i := by
      ext ω
      simp [X, Pi.sub_apply]
    rw [e]
    simpa using hm.symm
  have hC : μ (⋂ i, X i ⁻¹' C i) = ∏ i : Fin d,
      gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ)) (C i) := by
    have hh := hi.measure_inter_preimage_eq_mul Finset.univ
      (sets := C) (fun i _ => measurableSet_Iic)
    simpa [he] using hh
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hL hC.le))

def oma_hit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (k : ℕ) : Set Ω :=
  {ω | c < B k ω - B 0 ω ∧ ∀ j : ℕ, j < k → B j ω - B 0 ω ≤ c}

lemma oma_first {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B μ) (c : ℝ) {k m : ℕ} (hkm : k ≤ m) :
    μ (oma_hit B c k ∩ {ω | 0 ≤ B m ω - B k ω}) =
      μ (oma_hit B c k) * μ {ω | 0 ≤ B m ω - B k ω} := by
  classical
  let τ : Fin (k+2) → ℝ≥0 := fun i => if i.val ≤ k then (i.val : ℝ≥0) else (m : ℝ≥0)
  have hτ : Monotone τ := by
    intro i j hij
    change i.val ≤ j.val at hij
    dsimp [τ]
    split_ifs with hi hj hj
    · exact_mod_cast hij
    · exact_mod_cast hi.trans hkm
    · omega
    · rfl
  let X : Fin (k+1) → Ω → ℝ := fun i ω => B (τ i.succ) ω - B (τ i.castSucc) ω
  let S : Finset (Fin (k+1)) := Finset.univ.filter (fun i => i.val < k)
  let T : Finset (Fin (k+1)) := {Fin.last k}
  have hT : Fin.last k ∈ T := by simp [T]
  have hST : Disjoint S T := by
    simp only [S, T, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rintro i hi rfl
    simp at hi
  have hX : iIndepFun X μ := h.hasIndepIncrements (k+1) τ hτ
  have Hind := hX.indepFun_finset₀ S T hST
    (fun i => (h.aemeasurable (τ i.succ)).sub (h.aemeasurable (τ i.castSucc)))
  let P (v : ↥S → ℝ) (j : ℕ) : ℝ :=
    ∑ i ∈ Finset.range j, if hi : i < k then v ⟨⟨i, by omega⟩, by simp [S, hi]⟩ else 0
  have hPm (j : ℕ) : Measurable (fun v : ↥S → ℝ => P v j) := by
    apply Finset.measurable_sum
    intro i _
    by_cases hi : i < k
    · simpa only [dif_pos hi] using (measurable_pi_apply
        (⟨⟨i, by omega⟩, by simp [S, hi]⟩ : ↥S))
    · simp only [dif_neg hi]
      exact measurable_const
  have hP (ω : Ω) (j : ℕ) (hj : j ≤ k) :
      P (fun i => X i.val ω) j = B j ω - B 0 ω := by
    calc
      _ = ∑ i ∈ Finset.range j, (B (↑(i+1) : ℝ≥0) ω - B i ω) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h1 : i < j := Finset.mem_range.mp hi
        have h2 : i < k := by omega
        simp [X, τ, h2, h2.le]
      _ = _ := by simpa using Finset.sum_range_sub (fun l : ℕ => B l ω) j
  let U : Set (↥S → ℝ) := (fun v => P v k) ⁻¹' Set.Ioi c ∩
    ⋂ j : ℕ, ⋂ (_ : j < k), (fun v => P v j) ⁻¹' Set.Iic c
  have hU : MeasurableSet U := (measurableSet_Ioi.preimage (hPm k)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_Iic.preimage (hPm j))
  let W : Set (↥T → ℝ) := (fun v => v ⟨Fin.last k, hT⟩) ⁻¹' Set.Ici 0
  have hW : MeasurableSet W := measurableSet_Ici.preimage (measurable_pi_apply _)
  have eU : (fun ω (i : ↥S) => X i.val ω) ⁻¹' U = oma_hit B c k := by
    ext ω
    simp only [U, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_iInter, Set.mem_Iic,
      oma_hit, Set.mem_ofPred_eq, hP ω k le_rfl]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁, fun j hj => by simpa only [hP ω j hj.le] using h₂ j hj⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁, fun j hj => by simpa only [hP ω j hj.le] using h₂ j hj⟩
  have eW : (fun ω (i : ↥T) => X i.val ω) ⁻¹' W = {ω | 0 ≤ B m ω - B k ω} := by
    ext ω
    simp [W, X, τ]
  simpa only [eU, eW] using Hind.measure_inter_preimage_eq_mul U W hU hW

lemma oma_maximum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B μ) (c : ℝ) (m : ℕ) :
    μ {ω | ∃ k : ℕ, k ≤ m ∧ c < B k ω - B 0 ω} ≤
      2 * μ {ω | c < B m ω - B 0 ω} := by
  classical
  let A := oma_hit B c
  let G : ℕ → Set Ω := fun k => {ω | 0 ≤ B m ω - B k ω}
  let D : ℕ → Set Ω := fun k => A k ∩ G k
  let s := Finset.range (m+1)
  have hAn (k : ℕ) : NullMeasurableSet (A k) μ := by
    have e : A k = ((fun ω => B k ω - B 0 ω) ⁻¹' Set.Ioi c) ∩
        ⋂ j : ℕ, ⋂ (_ : j < k), (fun ω => B j ω - B 0 ω) ⁻¹' Set.Iic c := by
      ext ω
      simp [A, oma_hit]
    rw [e]
    exact ((h.aemeasurable k).sub (h.aemeasurable 0)).nullMeasurableSet_preimage
      measurableSet_Ioi |>.inter
        (NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ =>
          ((h.aemeasurable j).sub (h.aemeasurable 0)).nullMeasurableSet_preimage measurableSet_Iic)
  have hDn (k : ℕ) : NullMeasurableSet (D k) μ :=
    (hAn k).inter (((h.aemeasurable m).sub (h.aemeasurable k)).nullMeasurableSet_preimage
      measurableSet_Ici)
  have hd {i j : ℕ} (hij : i ≠ j) : Disjoint (A i) (A j) := by
    rw [Set.disjoint_left]
    intro ω hi hj
    change c < B i ω - B 0 ω ∧ (∀ l : ℕ, l < i → B l ω - B 0 ω ≤ c) at hi
    change c < B j ω - B 0 ω ∧ (∀ l : ℕ, l < j → B l ω - B 0 ω ≤ c) at hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (not_lt_of_ge (hj.2 i hlt)) hi.1
    · exact (not_lt_of_ge (hi.2 j hgt)) hj.1
  have ha : μ (⋃ k ∈ s, A k) = ∑ k ∈ s, μ (A k) := by
    apply measure_biUnion_finset₀
    · intro i _ j _ hij
      exact (hd hij).aedisjoint
    · exact fun k _ => hAn k
  have hd' : μ (⋃ k ∈ s, D k) = ∑ k ∈ s, μ (D k) := by
    apply measure_biUnion_finset₀
    · intro i _ j _ hij
      exact ((hd hij).mono Set.inter_subset_left Set.inter_subset_left).aedisjoint
    · exact fun k _ => hDn k
  have hcover : {ω | ∃ k : ℕ, k ≤ m ∧ c < B k ω - B 0 ω} ⊆ ⋃ k ∈ s, A k := by
    intro ω hω
    obtain ⟨k, hk, hk'⟩ := hω
    have hex : ∃ j : ℕ, c < B j ω - B 0 ω := ⟨k, hk'⟩
    refine Set.mem_iUnion.mpr ⟨Nat.find hex, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.find_min' hex hk').trans hk))
    · exact ⟨Nat.find_spec hex, fun j hj => le_of_not_gt (Nat.find_min hex hj)⟩
  have hgood : (⋃ k ∈ s, D k) ⊆ {ω | c < B m ω - B 0 ω} := by
    intro ω hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
    obtain ⟨_, hω'⟩ := Set.mem_iUnion.mp hk
    have h₁ : c < B k ω - B 0 ω := hω'.1.1
    have h₂ : 0 ≤ B m ω - B k ω := hω'.2
    change c < B m ω - B 0 ω
    linarith
  have hterm (k : ℕ) (hk : k ∈ s) : μ (A k) ≤ 2 * μ (D k) := by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have he : μ (D k) = μ (A k) * μ (G k) := oma_first h c hkm
    have hG : μ (G k) = gaussianReal 0 (nndist (↑(m : ℝ≥0) : ℝ) (↑(k : ℝ≥0) : ℝ))
        (Set.Ici 0) := (h.hasLaw_sub m k).measure_eq measurableSet_Ici
    have hhalf : 1 ≤ 2 * μ (G k) := by rw [hG]; exact oma_gaussian_half _
    calc
      μ (A k) = μ (A k) * 1 := by rw [mul_one]
      _ ≤ μ (A k) * (2 * μ (G k)) := by gcongr
      _ = 2 * μ (D k) := by rw [he]; ac_rfl
  calc
    _ ≤ μ (⋃ k ∈ s, A k) := measure_mono hcover
    _ = ∑ k ∈ s, μ (A k) := ha
    _ ≤ ∑ k ∈ s, 2 * μ (D k) := Finset.sum_le_sum hterm
    _ = 2 * μ (⋃ k ∈ s, D k) := by rw [hd', Finset.mul_sum]
    _ ≤ _ := by gcongr

theorem OMA.solution : type_of% @OMA.S_mo_209042.main := by
  intro Ω _ μ B hb n m hn hnm a ha
  dsimp only
  have h := hb.toIsPreBrownianReal
  let E : Set Ω := {ω | ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ a < B k ω / Real.sqrt k}
  change gaussianReal 0 1 (Set.Ioi a) ≤ μ E ∧
    μ E ≤ 2 * gaussianReal 0 1 (Set.Ioi (a * Real.sqrt n / Real.sqrt m)) ∧ _
  refine ⟨?_, ?_, oma_grid h n m hn a⟩
  · have hl : μ {ω | a < B n ω / Real.sqrt n} = gaussianReal 0 1 (Set.Ioi a) :=
      (oma_normalized h hn).measure_eq measurableSet_Ioi
    rw [← hl]
    exact measure_mono (fun ω hω => ⟨n, le_rfl, hnm, hω⟩)
  · let c : ℝ := a * Real.sqrt n
    have hz : B 0 =ᵐ[μ] fun _ => 0 := by
      apply HasLaw.ae_eq_of_dirac
      simpa only [gaussianReal_zero_var] using h.hasLaw_eval 0
    have hEm : μ E ≤ μ {ω | ∃ k : ℕ, k ≤ m ∧ c < B k ω - B 0 ω} := by
      calc
        μ E ≤ μ {ω | ∃ k : ℕ, k ≤ m ∧ c < B k ω} := by
          apply measure_mono
          rintro ω ⟨k, hnk, hkm, hk⟩
          have hkp : (0 : ℝ) < k := by exact_mod_cast hn.trans_le hnk
          have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
          exact ⟨k, hkm, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnk') ha.le).trans_lt
            ((lt_div_iff₀ (Real.sqrt_pos.2 hkp)).mp hk)⟩
        _ = _ := by
          apply measure_congr
          filter_upwards [hz] with ω hω
          change B 0 ω = 0 at hω
          change (∃ k : ℕ, k ≤ m ∧ c < B k ω) =
            (∃ k : ℕ, k ≤ m ∧ c < B k ω - B 0 ω)
          simp only [hω, sub_zero]
    have hm : 0 < Real.sqrt (m : ℝ) := by
      apply Real.sqrt_pos.2
      exact_mod_cast hn.trans_le hnm
    have htail : μ {ω | c < B m ω - B 0 ω} =
        gaussianReal 0 1 (Set.Ioi (c / Real.sqrt m)) := by
      have hl : μ {ω | c / Real.sqrt m < B m ω / Real.sqrt m} =
          gaussianReal 0 1 (Set.Ioi (c / Real.sqrt m)) :=
        (oma_normalized h (hn.trans_le hnm)).measure_eq measurableSet_Ioi
      rw [← hl]
      apply measure_congr
      filter_upwards [hz] with ω hω
      change B 0 ω = 0 at hω
      change (c < B m ω - B 0 ω) = (c / Real.sqrt m < B m ω / Real.sqrt m)
      rw [hω, sub_zero, div_lt_div_iff_of_pos_right hm]
    calc
      μ E ≤ μ {ω | ∃ k : ℕ, k ≤ m ∧ c < B k ω - B 0 ω} := hEm
      _ ≤ 2 * μ {ω | c < B m ω - B 0 ω} := oma_maximum h c m
      _ = _ := by rw [htail]
