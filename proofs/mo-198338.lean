import OMAStatements.S_mo_198338

open Finset OMA.S_mo_198338

namespace MO198338

open MeasureTheory ProbabilityTheory

lemma C {β ι : Type} [MeasurableSpace β] [Fintype ι] [Nonempty ι]
    (f : ι → β → ℝ) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x => univ.sup' univ_nonempty fun j => f j x) := by
  apply measurable_of_Ioi
  intro r
  have heq : (fun x => univ.sup' univ_nonempty fun j => f j x) ⁻¹' Set.Ioi r =
      ⋃ j : ι, f j ⁻¹' Set.Ioi r := by
    ext x
    simp [lt_sup'_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun j => (hf j) measurableSet_Ioi

lemma D {ι : Type} [Fintype ι] [Nonempty ι] (u v : ι → ℝ) {c : ℝ}
    (h : ∀ j, |u j - v j| ≤ c) :
    |univ.sup' univ_nonempty u - univ.sup' univ_nonempty v| ≤ c := by
  have h1 : ∀ a b : ι → ℝ, (∀ j, a j - b j ≤ c) →
      univ.sup' univ_nonempty a - univ.sup' univ_nonempty b ≤ c := by
    intro a b hab
    rw [sub_le_iff_le_add]
    refine sup'_le _ _ fun j _ => ?_
    have hj := le_sup' b (mem_univ j)
    linarith [hab j]
  rw [abs_le]
  exact ⟨by linarith [h1 v u fun j => by linarith [(abs_le.mp (h j)).1]],
    h1 u v fun j => (abs_le.mp (h j)).2⟩

lemma I {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (u v : α → ℝ) {c : ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ∀ x, |u x - v x| ≤ c) :
    |(∫ x, u x ∂μ) - ∫ x, v x ∂μ| ≤ c := by
  rw [← integral_sub hu hv]
  calc
    |∫ x, u x - v x ∂μ| ≤ ∫ x, |u x - v x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : α, c ∂μ := integral_mono_ae (hu.sub hv).abs (integrable_const c) (ae_of_all _ h)
    _ = c := by simp

lemma J {α : Type} {n : ℕ} [Nonempty α] (F : (Fin n → α) → ℝ)
    {c : ℝ} (hdiff : ∀ i x y, (∀ j ≠ i, x j = y j) → |F x - F y| ≤ c)
    (x₀ x : Fin n → α) :
    |F x - F x₀| ≤ (n : ℝ) * c := by
  have haux : ∀ k : ℕ, k ≤ n → ∀ y : Fin n → α,
      (∀ j : Fin n, k ≤ j.1 → y j = x₀ j) → |F y - F x₀| ≤ (k : ℝ) * c := by
    intro k hk
    induction k with
    | zero =>
      intro y hy
      have hyx : y = x₀ := funext fun j => hy j (Nat.zero_le _)
      simp [hyx]
    | succ k ih =>
      intro y hy
      let y' : Fin n → α := fun j => if j.1 = k then x₀ j else y j
      have hy'1 : |F y - F y'| ≤ c := by
        apply hdiff ⟨k, hk⟩
        intro j hj
        have hjk : j.1 ≠ k := fun h => hj (Fin.ext h)
        simp [y', hjk]
      have hy'2 : |F y' - F x₀| ≤ (k : ℝ) * c := by
        apply ih (Nat.le_of_succ_le hk)
        intro j hj
        by_cases hjk : j.1 = k
        · simp [y', hjk]
        · have hk1 : k + 1 ≤ j.1 := Nat.lt_of_le_of_ne hj (Ne.symm hjk)
          simp [y', hjk, hy j hk1]
      calc
        |F y - F x₀| = |(F y - F y') + (F y' - F x₀)| := by ring_nf
        _ ≤ |F y - F y'| + |F y' - F x₀| := abs_add_le _ _
        _ ≤ c + (k : ℝ) * c := add_le_add hy'1 hy'2
        _ = ((k + 1 : ℕ) : ℝ) * c := by push_cast; ring
  exact haux n le_rfl x (fun j hj => absurd hj (not_le_of_gt j.isLt))

lemma K {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (F : (Fin n → α) → ℝ) (c : ℝ), 0 ≤ c → Measurable F →
      (∀ i x y, (∀ j ≠ i, x j = y j) → |F x - F y| ≤ c) →
      HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂Measure.pi (fun _ : Fin n => μ))
        (n * (‖c‖₊ / 2) ^ 2) (Measure.pi (fun _ : Fin n => μ))
  | 0, F, c, hc, hF, hdiff => by
    have hconst : ∀ x y : Fin 0 → α, F x = F y := fun x y => by congr; exact Subsingleton.elim x y
    have hzero : (fun x : Fin 0 → α => F x - ∫ y, F y ∂Measure.pi (fun _ => μ)) = 0 := by
      ext x
      have hx : ∫ y : Fin 0 → α, F y ∂Measure.pi (fun _ => μ) = F x := by
        calc
          ∫ y : Fin 0 → α, F y ∂Measure.pi (fun _ => μ)
              = ∫ _ : Fin 0 → α, F x ∂Measure.pi (fun _ => μ) :=
            integral_congr_ae (ae_of_all _ fun y => hconst y x)
          _ = F x := by simp
      simp [hx]
    have hzero_pt : ∀ x, F x - ∫ y, F y ∂Measure.pi (fun _ => μ) = 0 := congr_fun hzero
    refine ⟨fun t => ?_, fun t => ?_⟩
    · simp [hzero_pt]
    · simp [mgf, hzero_pt]
  | n + 1, F, c, hc, hF, hdiff => by
    have hne : Nonempty α := by
      by_contra hempty
      have huniv : (Set.univ : Set α) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty)
      have h1 : μ Set.univ = 1 := measure_univ
      rw [huniv, measure_empty] at h1
      exact zero_ne_one h1
    let x₀ : Fin (n + 1) → α := fun _ => Classical.arbitrary α
    have hF_bd : ∀ x, |F x - F x₀| ≤ ((n + 1 : ℕ) : ℝ) * c :=
      J F hdiff x₀
    have hF_int : Integrable F (Measure.pi (fun _ : Fin (n + 1) => μ)) :=
      Integrable.of_mem_Icc (F x₀ - ((n + 1 : ℕ) : ℝ) * c) (F x₀ + ((n + 1 : ℕ) : ℝ) * c)
        hF.aemeasurable (ae_of_all _ fun x => by
          have := abs_le.mp (hF_bd x)
          exact ⟨by linarith, by linarith⟩)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
        (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    let G : α → (Fin n → α) → ℝ := fun u v => F (e.symm (u, v))
    have hG_meas : Measurable (Function.uncurry G) := hF.comp e.symm.measurable
    have hG_int : Integrable (Function.uncurry G) (μ.prod (Measure.pi (fun _ : Fin n => μ))) := by
      rw [← he.integrable_comp_emb e.measurableEmbedding]
      have hcomp0 : (Function.uncurry G) ∘ e = F := funext fun x => by
        simp only [Function.comp_apply, Function.uncurry, G, e.symm_apply_apply]
      rw [hcomp0]
      exact hF_int
    let H : (Fin n → α) → ℝ := fun v => ∫ u, G u v ∂μ
    have hH_meas : Measurable H := hG_meas.stronglyMeasurable.integral_prod_left.measurable
    have hG_slice_int : ∀ v, Integrable (fun u => G u v) μ := fun v => by
      have h0 : ∀ u, |G u v - F x₀| ≤ ((n + 1 : ℕ) : ℝ) * c := fun u => hF_bd _
      exact Integrable.of_mem_Icc (F x₀ - ((n + 1 : ℕ) : ℝ) * c) (F x₀ + ((n + 1 : ℕ) : ℝ) * c)
        (hG_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
        (ae_of_all _ fun u => by have := abs_le.mp (h0 u); exact ⟨by linarith, by linarith⟩)
    have hG_diff_u : ∀ v u₁ u₂, |G u₁ v - G u₂ v| ≤ c := by
      intro v u₁ u₂
      apply hdiff 0
      intro j hj
      have hj0 : j ≠ 0 := hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      have h1 := e.right_inv (u₁, v)
      have h2 := e.right_inv (u₂, v)
      have h1' := congr_arg Prod.snd h1
      have h2' := congr_arg Prod.snd h2
      have h1k := congr_fun h1' k
      have h2k := congr_fun h2' k
      simp only [e] at h1k h2k
      exact h1k.trans h2k.symm
    have hH_diff : ∀ i v₁ v₂, (∀ j ≠ i, v₁ j = v₂ j) → |H v₁ - H v₂| ≤ c := by
      intro i v₁ v₂ hv
      apply I μ _ _ (hG_slice_int v₁) (hG_slice_int v₂)
      intro u
      apply hdiff i.succ
      intro k hk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · have h1 := congr_arg Prod.fst (e.right_inv (u, v₁))
        have h2 := congr_arg Prod.fst (e.right_inv (u, v₂))
        simp only [e] at h1 h2
        exact h1.trans h2.symm
      · have hji : j ≠ i := fun h => hk (congr_arg Fin.succ h)
        have h1 := congr_fun (congr_arg Prod.snd (e.right_inv (u, v₁))) j
        have h2 := congr_fun (congr_arg Prod.snd (e.right_inv (u, v₂))) j
        simp only [e] at h1 h2
        exact h1.trans ((hv j hji).trans h2.symm)
    have ih := K μ n H c hc hH_meas hH_diff
    have hmean : ∫ y, F y ∂Measure.pi (fun _ : Fin (n + 1) => μ) =
        ∫ v, H v ∂Measure.pi (fun _ : Fin n => μ) := by
      calc
        ∫ y, F y ∂Measure.pi (fun _ : Fin (n + 1) => μ)
            = ∫ y, Function.uncurry G (e y) ∂Measure.pi (fun _ : Fin (n + 1) => μ) := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp [Function.uncurry, G]
        _ = ∫ p, Function.uncurry G p ∂(μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
          he.integral_comp' (Function.uncurry G)
        _ = ∫ v, H v ∂Measure.pi (fun _ : Fin n => μ) := by
          rw [integral_prod_symm _ hG_int]
          rfl
    have h_slice_sg : ∀ v, HasSubgaussianMGF (fun u => G u v - H v) ((‖c‖₊ / 2) ^ 2) μ := by
      intro v
      let m_v : ℝ := sInf (Set.range fun u => G u v)
      have hne_r : (Set.range fun u => G u v).Nonempty := ⟨G (Classical.arbitrary α) v, ⟨_, rfl⟩⟩
      have hbd_below : BddBelow (Set.range fun u => G u v) :=
        ⟨G (Classical.arbitrary α) v - c, by
          rintro _ ⟨u, rfl⟩
          linarith [(abs_le.mp (hG_diff_u v u (Classical.arbitrary α))).1]⟩
      have hmem : ∀ u, G u v ∈ Set.Icc m_v (m_v + c) := by
        intro u
        refine ⟨csInf_le hbd_below ⟨u, rfl⟩, ?_⟩
        have hle_m : G u v - c ≤ m_v := le_csInf hne_r fun _ ⟨u', hu'⟩ => by
          rw [← hu']
          linarith [(abs_le.mp (hG_diff_u v u u')).2]
        linarith
      have hsg := hasSubgaussianMGF_of_mem_Icc (hG_slice_int v).aemeasurable (ae_of_all _ hmem)
      simpa [H, add_sub_cancel_left] using hsg
    have hF_exp_int : ∀ t : ℝ,
        Integrable (fun x => Real.exp (t * (F x - ∫ y, F y ∂Measure.pi (fun _ : Fin (n + 1) => μ))))
          (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
      intro t
      let E := ∫ y, F y ∂Measure.pi (fun _ : Fin (n + 1) => μ)
      have hbd_e : ∀ x, Real.exp (t * (F x - E)) ∈
          Set.Icc 0 (Real.exp (|t| * (|F x₀ - E| + ((n + 1 : ℕ) : ℝ) * c))) := by
        intro x
        refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
        have h1 : t * (F x - E) ≤ |t * (F x - E)| := le_abs_self _
        rw [abs_mul] at h1
        have h2 : |F x - E| ≤ |F x - F x₀| + |F x₀ - E| := by
          simpa [sub_add_sub_cancel] using abs_add_le (F x - F x₀) (F x₀ - E)
        nlinarith [abs_nonneg t, hF_bd x]
      exact Integrable.of_mem_Icc 0 (Real.exp (|t| * (|F x₀ - E| + ((n + 1 : ℕ) : ℝ) * c)))
        ((hF.sub measurable_const).const_mul t |>.exp).aemeasurable (ae_of_all _ hbd_e)
    refine ⟨hF_exp_int, fun t => ?_⟩
    rw [mgf, hmean]
    let E := ∫ v, H v ∂Measure.pi (fun _ : Fin n => μ)
    have hprod_int : Integrable (fun p : α × (Fin n → α) =>
        Real.exp (t * (G p.1 p.2 - E))) (μ.prod (Measure.pi (fun _ : Fin n => μ))) := by
      rw [← he.integrable_comp_emb e.measurableEmbedding]
      have hcomp : (fun p : α × (Fin n → α) => Real.exp (t * (G p.1 p.2 - E))) ∘ e =
          (fun x => Real.exp (t * (F x - E))) := by
        ext x; simp [G]
      rw [hcomp]
      simpa [E, ← hmean] using hF_exp_int t
    let c₁ : NNReal := (‖c‖₊ / 2) ^ 2
    calc
      ∫ x, Real.exp (t * (F x - E)) ∂Measure.pi (fun _ : Fin (n + 1) => μ)
          = ∫ x, Real.exp (t * (G (e x).1 (e x).2 - E))
              ∂Measure.pi (fun _ : Fin (n + 1) => μ) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [G]
      _ = ∫ p : α × (Fin n → α), Real.exp (t * (G p.1 p.2 - E))
            ∂(μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
        he.integral_comp' (fun p : α × (Fin n → α) => Real.exp (t * (G p.1 p.2 - E)))
      _ = ∫ v, (∫ u, Real.exp (t * (G u v - E)) ∂μ) ∂Measure.pi (fun _ : Fin n => μ) :=
        integral_prod_symm _ hprod_int
      _ = ∫ v, (∫ u, Real.exp (t * (G u v - H v)) * Real.exp (t * (H v - E)) ∂μ)
            ∂Measure.pi (fun _ : Fin n => μ) := by
        congr 1; ext v; congr 1; ext u
        rw [← Real.exp_add]; congr 1; ring
      _ = ∫ v, (∫ u, Real.exp (t * (G u v - H v)) ∂μ) * Real.exp (t * (H v - E))
            ∂Measure.pi (fun _ : Fin n => μ) := by
        congr 1; ext v; exact integral_mul_const _ _
      _ ≤ ∫ v, Real.exp ((c₁ : ℝ) * t ^ 2 / 2) * Real.exp (t * (H v - E))
            ∂Measure.pi (fun _ : Fin n => μ) := by
        have hint1 : Integrable (fun v => (∫ u, Real.exp (t * (G u v - H v)) ∂μ) *
            Real.exp (t * (H v - E))) (Measure.pi (fun _ : Fin n => μ)) := by
          have hint_symm := hprod_int.integral_prod_right
          refine hint_symm.congr (ae_of_all _ fun v => ?_)
          dsimp only
          rw [← integral_mul_const]
          congr 1; ext u; rw [← Real.exp_add]; congr 1; ring
        have hint2 : Integrable (fun v => Real.exp ((c₁ : ℝ) * t ^ 2 / 2) *
            Real.exp (t * (H v - E))) (Measure.pi (fun _ : Fin n => μ)) :=
          (ih.integrable_exp_mul t).const_mul _
        refine integral_mono hint1 hint2 fun v => ?_
        have hmgf := (h_slice_sg v).mgf_le t
        rw [mgf] at hmgf
        exact mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
      _ = Real.exp ((c₁ : ℝ) * t ^ 2 / 2) *
            ∫ v, Real.exp (t * (H v - E)) ∂Measure.pi (fun _ : Fin n => μ) :=
        integral_const_mul _ _
      _ ≤ Real.exp ((c₁ : ℝ) * t ^ 2 / 2) *
            Real.exp ((((n : NNReal) * c₁ : NNReal) : ℝ) * t ^ 2 / 2) := by
        have hmgf := ih.mgf_le t
        rw [mgf] at hmgf
        exact mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp ((((n + 1 : ℕ) * c₁ : NNReal) : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring

lemma L {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (m : ℕ) :
    Measure.map (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inl)
      (Measure.pi (fun _ : Fin m ⊕ Fin m => μ)) = Measure.pi (fun _ : Fin m => μ) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inl) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inl i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inl) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Sum.elim s (fun _ => Set.univ)) := by
    ext w
    simp [Set.mem_pi, Sum.forall]
  rw [hpre, Measure.pi_pi]
  simp [Fintype.prod_sum_type]

lemma N {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (m : ℕ) :
    Measure.map (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inr)
      (Measure.pi (fun _ : Fin m ⊕ Fin m => μ)) = Measure.pi (fun _ : Fin m => μ) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inr) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inr i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inr) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Sum.elim (fun _ => Set.univ) s) := by
    ext w
    simp [Set.mem_pi, Sum.forall]
  rw [hpre, Measure.pi_pi]
  simp [Fintype.prod_sum_type]

lemma O {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (m : ℕ) :
    Measure.map (fun w : Fin m ⊕ Fin m → α => (w ∘ Sum.inl, w ∘ Sum.inr))
      (Measure.pi (fun _ : Fin m ⊕ Fin m => μ)) =
      (Measure.pi (fun _ : Fin m => μ)).prod (Measure.pi (fun _ : Fin m => μ)) := by
  let π₂ := Measure.pi (fun _ : Fin m ⊕ Fin m => μ)
  let μm := Measure.pi (fun _ : Fin m => μ)
  have hm_inl : Measurable (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inl) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inl i)
  have hm_inr : Measurable (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inr) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inr i)
  have h_step1 : ∀ (t : Fin m → Set α), (∀ i, MeasurableSet (t i)) →
      ∀ (A : Set (Fin m → α)), MeasurableSet A →
        π₂ ((fun w => w ∘ Sum.inl) ⁻¹' A ∩ (fun w => w ∘ Sum.inr) ⁻¹' Set.univ.pi t) =
          μm A * μm (Set.univ.pi t) := by
    intro t ht A hA
    let B := Set.univ.pi t
    let c := μm B
    by_cases hc0 : c = 0
    · have hB0 : π₂ ((fun w => w ∘ Sum.inr) ⁻¹' B) = 0 := by
        rw [← Measure.map_apply hm_inr (MeasurableSet.univ_pi ht), N]
        exact hc0
      have hc0' : μm (Set.univ.pi t) = 0 := hc0
      rw [hc0', mul_zero]
      exact measure_mono_null Set.inter_subset_right hB0
    · have hc_top : c ≠ ⊤ := measure_ne_top μm B
      let ν : Measure (Fin m → α) :=
        c⁻¹ • Measure.map (fun w => w ∘ Sum.inl) (π₂.restrict ((fun w => w ∘ Sum.inr) ⁻¹' B))
      have hν_fin : IsFiniteMeasure ν := by
        constructor
        simp only [ν, Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc0))
          (measure_lt_top _ _)
      have hν_eq : μm = ν := by
        refine Measure.pi_eq fun s hs => ?_
        simp only [ν, Measure.smul_apply, smul_eq_mul,
          Measure.map_apply hm_inl (MeasurableSet.univ_pi hs),
          Measure.restrict_apply (hm_inl (MeasurableSet.univ_pi hs))]
        have hpre : (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inl) ⁻¹' Set.univ.pi s ∩
            (fun w : Fin m ⊕ Fin m → α => w ∘ Sum.inr) ⁻¹' B =
            Set.univ.pi (Sum.elim s t) := by
          ext w
          simp [B, Set.mem_pi, Sum.forall]
        rw [hpre, Measure.pi_pi, Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hc_eq : c = ∏ i : Fin m, μ (t i) := Measure.pi_pi _ _
        rw [← hc_eq, mul_comm c⁻¹ _, mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top,
          mul_one]
      have hA_eq := congr_arg (fun M : Measure (Fin m → α) => M A * c) hν_eq
      simp only [ν, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hm_inl hA, Measure.restrict_apply (hm_inl hA)] at hA_eq
      rw [mul_assoc, mul_comm (π₂ _) c, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top,
        one_mul] at hA_eq
      exact hA_eq.symm
  have h_step2 : ∀ (A B : Set (Fin m → α)), MeasurableSet A → MeasurableSet B →
      π₂ ((fun w => w ∘ Sum.inl) ⁻¹' A ∩ (fun w => w ∘ Sum.inr) ⁻¹' B) = μm A * μm B := by
    intro A B hA hB
    let c := μm A
    by_cases hc0 : c = 0
    · have hA0 : π₂ ((fun w => w ∘ Sum.inl) ⁻¹' A) = 0 := by
        rw [← Measure.map_apply hm_inl hA, L]
        exact hc0
      have hc0' : μm A = 0 := hc0
      rw [hc0', zero_mul]
      exact measure_mono_null Set.inter_subset_left hA0
    · have hc_top : c ≠ ⊤ := measure_ne_top μm A
      let ν : Measure (Fin m → α) :=
        c⁻¹ • Measure.map (fun w => w ∘ Sum.inr) (π₂.restrict ((fun w => w ∘ Sum.inl) ⁻¹' A))
      have hν_fin : IsFiniteMeasure ν := by
        constructor
        simp only [ν, Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc0))
          (measure_lt_top _ _)
      have hν_eq : μm = ν := by
        refine Measure.pi_eq fun t ht => ?_
        simp only [ν, Measure.smul_apply, smul_eq_mul,
          Measure.map_apply hm_inr (MeasurableSet.univ_pi ht),
          Measure.restrict_apply (hm_inr (MeasurableSet.univ_pi ht))]
        rw [Set.inter_comm, h_step1 t ht A hA]
        have hc_eq : μm A = c := rfl
        rw [hc_eq, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul, Measure.pi_pi]
      have hB_eq := congr_arg (fun M : Measure (Fin m → α) => c * M B) hν_eq
      simp only [ν, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hm_inr hB, Measure.restrict_apply (hm_inr hB)] at hB_eq
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul, Set.inter_comm] at hB_eq
      exact hB_eq.symm
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [Measure.map_apply (hm_inl.prodMk hm_inr) (hA.prod hB)]
  have hpre : (fun w : Fin m ⊕ Fin m → α => (w ∘ Sum.inl, w ∘ Sum.inr)) ⁻¹' (A ×ˢ B) =
      (fun w => w ∘ Sum.inl) ⁻¹' A ∩ (fun w => w ∘ Sum.inr) ⁻¹' B := by
    ext w; simp
  rw [hpre]
  exact h_step2 A B hA hB

noncomputable def Q {α : Type} {m : ℕ} (σ : Fin m → Bool) :
    (Fin m → α) × (Fin m → α) → (Fin m → α) × (Fin m → α) :=
  fun p => (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)

lemma R {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {m : ℕ} (σ : Fin m → Bool) :
    MeasurePreserving (Q (α := α) σ)
      ((Measure.pi (fun _ : Fin m => μ)).prod (Measure.pi (fun _ : Fin m => μ)))
      ((Measure.pi (fun _ : Fin m => μ)).prod (Measure.pi (fun _ : Fin m => μ))) := by
  let τ : (Fin m ⊕ Fin m) ≃ (Fin m ⊕ Fin m) :=
    { toFun := Sum.elim (fun i => if σ i then Sum.inl i else Sum.inr i)
        (fun i => if σ i then Sum.inr i else Sum.inl i)
      invFun := Sum.elim (fun i => if σ i then Sum.inl i else Sum.inr i)
        (fun i => if σ i then Sum.inr i else Sum.inl i)
      left_inv := fun x => by rcases x with i | i <;> by_cases h : σ i <;> simp [h]
      right_inv := fun x => by rcases x with i | i <;> by_cases h : σ i <;> simp [h] }
  have hτ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => α) τ)
      (Measure.pi (fun _ : Fin m ⊕ Fin m => μ)) (Measure.pi (fun _ : Fin m ⊕ Fin m => μ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin m => μ) τ
  have hm_swap : Measurable (Q (α := α) σ) :=
    Measurable.prodMk
      (measurable_pi_lambda _ fun i => by
        by_cases h : σ i <;> simp [h, measurable_fst.eval, measurable_snd.eval])
      (measurable_pi_lambda _ fun i => by
        by_cases h : σ i <;> simp [h, measurable_fst.eval, measurable_snd.eval])
  refine ⟨hm_swap, ?_⟩
  let split : (Fin m ⊕ Fin m → α) → (Fin m → α) × (Fin m → α) :=
    fun w => (w ∘ Sum.inl, w ∘ Sum.inr)
  have hm_split : Measurable split :=
    Measurable.prodMk
      (measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inl i))
      (measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inr i))
  have hcomm : Q σ ∘ split =
      split ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => α) τ).symm := by
    ext w i
    · by_cases h : σ i <;> simp [Q, split, τ, h, MeasurableEquiv.piCongrLeft]
    · by_cases h : σ i <;> simp [Q, split, τ, h, MeasurableEquiv.piCongrLeft]
  rw [← O μ m, Measure.map_map hm_swap hm_split, hcomm,
    ← Measure.map_map hm_split (MeasurableEquiv.piCongrLeft _ τ).symm.measurable,
    hτ.symm.map_eq]

end MO198338

open MeasureTheory ProbabilityTheory MO198338 in
theorem OMA.solution : type_of% @OMA.S_mo_198338.main := by
  intro α Ω ι _ _ _ _ P _ μ _ m hm Z hZm hZind hZlaw g a b hab hg
  let μm := Measure.pi (fun _ : Fin m => μ)
  let emp : ι → (Fin m → α) → ℝ := fun j z => (m : ℝ)⁻¹ * ∑ i : Fin m, g j (z i)
  let dev : ι → (Fin m → α) → ℝ := fun j z => (∫ x, g j x ∂μ) - emp j z
  let Φ : (Fin m → α) → ℝ := fun z => univ.sup' univ_nonempty fun j => dev j z
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hg_int : ∀ j, Integrable (g j) μ := fun j =>
    Integrable.of_mem_Icc a b (hg j).1.aemeasurable (ae_of_all _ (hg j).2)
  have hg_mean_bd : ∀ j, (∫ x, g j x ∂μ) ∈ Set.Icc a b := fun j =>
    ⟨by simpa using integral_mono (integrable_const a) (hg_int j) (fun x => ((hg j).2 x).1),
     by simpa using integral_mono (hg_int j) (integrable_const b) (fun x => ((hg j).2 x).2)⟩
  have hemp_meas : ∀ j, Measurable (emp j) := fun j =>
    (measurable_sum _ fun i _ => (hg j).1.comp (measurable_pi_apply i)).const_mul _
  have hemp_bd : ∀ j z, emp j z ∈ Set.Icc a b := fun j z => by
    have hs1 : ∑ i : Fin m, a ≤ ∑ i : Fin m, g j (z i) :=
      sum_le_sum fun i _ => ((hg j).2 (z i)).1
    have hs2 : ∑ i : Fin m, g j (z i) ≤ ∑ i : Fin m, b :=
      sum_le_sum fun i _ => ((hg j).2 (z i)).2
    simp only [sum_const, card_fin, nsmul_eq_mul] at hs1 hs2
    refine ⟨?_, ?_⟩
    · calc a = (m : ℝ)⁻¹ * ((m : ℝ) * a) := by field_simp
        _ ≤ emp j z := mul_le_mul_of_nonneg_left hs1 (by positivity)
    · calc emp j z ≤ (m : ℝ)⁻¹ * ((m : ℝ) * b) := mul_le_mul_of_nonneg_left hs2 (by positivity)
        _ = b := by field_simp
  have hdev_meas : ∀ j, Measurable (dev j) := fun j => measurable_const.sub (hemp_meas j)
  have hΦ_meas : Measurable Φ := C dev hdev_meas
  have hΦ_bd : ∀ z, Φ z ∈ Set.Icc (a - b) (b - a) := fun z => by
    refine ⟨?_, ?_⟩
    · have j0 : ι := Classical.arbitrary ι
      have h1 := le_sup' (fun j => dev j z) (mem_univ j0)
      linarith [(hg_mean_bd j0).1, (hemp_bd j0 z).2]
    · exact sup'_le _ _ fun j _ => by linarith [(hg_mean_bd j).2, (hemp_bd j z).1]
  have hΦ_int : Integrable Φ μm :=
    Integrable.of_mem_Icc (a - b) (b - a) hΦ_meas.aemeasurable (ae_of_all _ hΦ_bd)
  have h_pi_law : Measure.map (fun ω i => Z i ω) P = μm := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hZpi : Measurable (fun ω i => Z i ω) := measurable_pi_lambda _ hZm
    rw [Measure.map_apply hZpi (MeasurableSet.univ_pi hs)]
    have hpre : (fun ω i => Z i ω) ⁻¹' Set.univ.pi s = ⋂ i : Fin m, Z i ⁻¹' s i := by
      ext ω; simp [Set.mem_pi]
    rw [hpre, hZind.meas_iInter fun i => ⟨s i, hs i, rfl⟩]
    congr 1; ext i
    rw [← hZlaw i, Measure.map_apply (hZm i) (hs i)]
  have hemp_mean : ∀ j, ∫ z, emp j z ∂μm = ∫ x, g j x ∂μ := fun j => by
    have hterm : ∀ i : Fin m, Integrable (fun z : Fin m → α => g j (z i)) μm := fun i =>
      Integrable.of_mem_Icc a b ((hg j).1.comp (measurable_pi_apply i)).aemeasurable
        (ae_of_all _ fun z => (hg j).2 (z i))
    have hev : ∀ i : Fin m, ∫ z : Fin m → α, g j (z i) ∂μm = ∫ x, g j x ∂μ := fun i => by
      rw [← integral_map (measurable_pi_apply i).aemeasurable (hg j).1.aestronglyMeasurable,
        (measurePreserving_eval (fun _ : Fin m => μ) i).map_eq]
    calc
      ∫ z, emp j z ∂μm = (m : ℝ)⁻¹ * ∫ z, ∑ i : Fin m, g j (z i) ∂μm := integral_const_mul _ _
      _ = (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ z, g j (z i) ∂μm := by
        rw [integral_finsetSum _ fun i _ => hterm i]
      _ = (m : ℝ)⁻¹ * ∑ _ : Fin m, ∫ x, g j x ∂μ := by simp_rw [hev]
      _ = ∫ x, g j x ∂μ := by simp [sum_const, nsmul_eq_mul]; field_simp
  have hsymm : ∫ z, Φ z ∂μm ≤ 2 * rademacherAverage μ m g := by
    let ψ : (Fin m → α) × (Fin m → α) → ℝ := fun p =>
      univ.sup' univ_nonempty fun j => emp j p.2 - emp j p.1
    have hψ_meas : Measurable ψ := C _ fun j =>
      (hemp_meas j |>.comp measurable_snd).sub (hemp_meas j |>.comp measurable_fst)
    have hψ_bd : ∀ p, ψ p ∈ Set.Icc (a - b) (b - a) := fun p => by
      refine ⟨?_, ?_⟩
      · have j0 : ι := Classical.arbitrary ι
        have h1 := le_sup' (fun j => emp j p.2 - emp j p.1) (mem_univ j0)
        linarith [(hemp_bd j0 p.2).1, (hemp_bd j0 p.1).2]
      · exact sup'_le _ _ fun j _ => by linarith [(hemp_bd j p.2).2, (hemp_bd j p.1).1]
    have hψ_int : Integrable ψ (μm.prod μm) :=
      Integrable.of_mem_Icc (a - b) (b - a) hψ_meas.aemeasurable (ae_of_all _ hψ_bd)
    have h_point : ∀ z, Φ z ≤ ∫ z', ψ (z, z') ∂μm := fun z => by
      refine sup'_le _ _ fun j _ => ?_
      have hj_eq : dev j z = ∫ z', (emp j z' - emp j z) ∂μm := by
        rw [integral_sub (Integrable.of_mem_Icc a b (hemp_meas j).aemeasurable
          (ae_of_all _ (hemp_bd j))) (integrable_const _)]
        simp [dev, hemp_mean j]
      rw [hj_eq]
      refine integral_mono ?_ ?_ (fun z' => le_sup' (fun k => emp k z' - emp k z) (mem_univ j))
      · exact (Integrable.of_mem_Icc a b (hemp_meas j).aemeasurable
          (ae_of_all _ (hemp_bd j))).sub (integrable_const _)
      · exact Integrable.of_mem_Icc (a - b) (b - a)
          (hψ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (ae_of_all _ fun z' => hψ_bd (z, z'))
    have h_int_le : ∫ z, Φ z ∂μm ≤ ∫ p : (Fin m → α) × (Fin m → α), ψ p ∂(μm.prod μm) := by
      calc
        ∫ z, Φ z ∂μm ≤ ∫ z, (∫ z', ψ (z, z') ∂μm) ∂μm :=
          integral_mono hΦ_int hψ_int.integral_prod_left h_point
        _ = ∫ p : (Fin m → α) × (Fin m → α), ψ p ∂(μm.prod μm) :=
          (integral_prod ψ hψ_int).symm
    let ψσ : (Fin m → Bool) → (Fin m → α) × (Fin m → α) → ℝ := fun σ p =>
      univ.sup' univ_nonempty fun j =>
        (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * (g j (p.2 i) - g j (p.1 i))
    have hψσ_eq : ∀ σ, ψ ∘ Q σ = ψσ σ := fun σ => by
      ext p
      simp only [Function.comp_apply, ψ, ψσ, Q, emp]
      refine congr_arg (univ.sup' univ_nonempty) (funext fun j => ?_)
      rw [← mul_sub, ← sum_sub_distrib]
      refine congr_arg (fun S => (m : ℝ)⁻¹ * S) (sum_congr rfl fun i _ => ?_)
      by_cases h : σ i <;> simp [h]
    have h_each_σ : ∀ σ, ∫ p, ψ p ∂(μm.prod μm) = ∫ p, ψσ σ p ∂(μm.prod μm) := fun σ => by
      rw [← hψσ_eq σ]
      have h1 := integral_map (μ := μm.prod μm)
        (R μ σ).measurable.aemeasurable hψ_meas.aestronglyMeasurable
      rw [(R μ σ).map_eq] at h1
      simpa [μm] using h1
    have h_avg_int : ∫ p, ψ p ∂(μm.prod μm) =
        ∫ p, ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ψσ σ p ∂(μm.prod μm) := by
      have hψσ_int : ∀ σ, Integrable (ψσ σ) (μm.prod μm) := fun σ => by
        rw [← hψσ_eq σ]
        exact ((R μ σ).integrable_comp hψ_meas.aestronglyMeasurable).mpr hψ_int
      calc
        ∫ p, ψ p ∂(μm.prod μm)
            = ((2 : ℝ) ^ m)⁻¹ * ∑ _ : Fin m → Bool, ∫ p, ψ p ∂(μm.prod μm) := by
          simp [sum_const, nsmul_eq_mul]
        _ = ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∫ p, ψσ σ p ∂(μm.prod μm) := by
          congr 1; exact sum_congr rfl fun σ _ => h_each_σ σ
        _ = ∫ p, ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ψσ σ p ∂(μm.prod μm) := by
          rw [← integral_finsetSum _ fun σ _ => hψσ_int σ, ← integral_const_mul]
    have h_split_point : ∀ p : (Fin m → α) × (Fin m → α),
        ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ψσ σ p ≤
          rademacherEmpirical m g p.2 +
            rademacherEmpirical m g p.1 := fun p => by
      have h_sup_split : ∀ σ, ψσ σ p ≤
          (univ.sup' univ_nonempty fun j =>
            (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (p.2 i)) +
          (univ.sup' univ_nonempty fun j =>
            (m : ℝ)⁻¹ * ∑ i : Fin m, (if !σ i then (1 : ℝ) else -1) * g j (p.1 i)) := by
        intro σ
        refine sup'_le _ _ fun j _ => ?_
        have h1 : (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (p.2 i) ≤ _ :=
          le_sup' (fun k => (m : ℝ)⁻¹ * ∑ i : Fin m,
            (if σ i then (1 : ℝ) else -1) * g k (p.2 i)) (mem_univ j)
        have h2 : (m : ℝ)⁻¹ * ∑ i : Fin m, (if !σ i then (1 : ℝ) else -1) * g j (p.1 i) ≤ _ :=
          le_sup' (fun k => (m : ℝ)⁻¹ * ∑ i : Fin m,
            (if !σ i then (1 : ℝ) else -1) * g k (p.1 i)) (mem_univ j)
        have heq : (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
            (g j (p.2 i) - g j (p.1 i)) =
            ((m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (p.2 i)) +
            ((m : ℝ)⁻¹ * ∑ i : Fin m, (if !σ i then (1 : ℝ) else -1) * g j (p.1 i)) := by
          rw [← mul_add, ← sum_add_distrib]
          refine congr_arg (fun S => (m : ℝ)⁻¹ * S) (sum_congr rfl fun i _ => ?_)
          by_cases h : σ i <;> simp [h] <;> ring
        linarith
      have hneg_sum : ∑ σ : Fin m → Bool, (univ.sup' univ_nonempty fun j =>
          (m : ℝ)⁻¹ * ∑ i : Fin m, (if !σ i then (1 : ℝ) else -1) * g j (p.1 i)) =
          ∑ σ : Fin m → Bool, (univ.sup' univ_nonempty fun j =>
            (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (p.1 i)) := by
        refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.boolNot) _ _ fun σ => ?_
        rfl
      calc
        ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ψσ σ p
            ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
              ((univ.sup' univ_nonempty fun j =>
                (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (p.2 i)) +
              (univ.sup' univ_nonempty fun j =>
                (m : ℝ)⁻¹ * ∑ i : Fin m, (if !σ i then (1 : ℝ) else -1) * g j (p.1 i))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => h_sup_split σ) (by positivity)
        _ = rademacherEmpirical m g p.2 +
              rademacherEmpirical m g p.1 := by
          rw [sum_add_distrib, hneg_sum, mul_add]
          rfl
    have hrad_meas : Measurable (rademacherEmpirical m g) := by
      refine (measurable_sum _ fun σ _ => C _ fun j => ?_).const_mul _
      exact (measurable_sum _ fun i _ =>
        ((hg j).1.comp (measurable_pi_apply i)).const_mul _).const_mul _
    have hrad_bd : ∀ z, rademacherEmpirical m g z ∈
        Set.Icc (-max (|a|) (|b|)) (max (|a|) (|b|)) := fun z => by
      let M := max (|a|) (|b|)
      have haM : -M ≤ a := by dsimp [M]; linarith [neg_abs_le a, le_max_left (|a|) (|b|)]
      have hbM : b ≤ M := by dsimp [M]; linarith [le_abs_self b, le_max_right (|a|) (|b|)]
      have hterm_bd : ∀ (σ : Fin m → Bool) (j : ι), |(m : ℝ)⁻¹ * ∑ i : Fin m,
          (if σ i then (1 : ℝ) else -1) * g j (z i)| ≤ M := fun σ j => by
        calc
          |(m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i)|
              = (m : ℝ)⁻¹ * |∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i)| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |(if σ i then (1 : ℝ) else -1) * g j (z i)| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, M := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
            rw [abs_mul]
            have h1 : |if σ i then (1 : ℝ) else -1| = 1 := by by_cases h : σ i <;> simp [h]
            have h2 : |g j (z i)| ≤ M := by
              have hgz := (hg j).2 (z i)
              rw [abs_le]
              exact ⟨le_trans haM hgz.1, le_trans hgz.2 hbM⟩
            simpa [h1] using h2
          _ = M := by simp [sum_const, nsmul_eq_mul]; field_simp
      have hsup_bd : ∀ (σ : Fin m → Bool), |(univ.sup' univ_nonempty fun j =>
          (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i))| ≤ M := fun σ => by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have j0 : ι := Classical.arbitrary ι
          linarith [(abs_le.mp (hterm_bd σ j0)).1,
            le_sup' (fun j => (m : ℝ)⁻¹ * ∑ i : Fin m,
              (if σ i then (1 : ℝ) else -1) * g j (z i)) (mem_univ j0)]
        · exact sup'_le _ _ fun j _ => (abs_le.mp (hterm_bd σ j)).2
      have havg_bd : |rademacherEmpirical m g z| ≤ M := by
        simp only [rademacherEmpirical]
        calc
          |((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, (univ.sup' univ_nonempty fun j =>
              (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i))|
              = ((2 : ℝ) ^ m)⁻¹ * |∑ σ : Fin m → Bool, (univ.sup' univ_nonempty fun j =>
                  (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i))| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _ : Fin m → Bool, M := by
            refine mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _)
              (sum_le_sum fun σ _ => hsup_bd σ)) (by positivity)
          _ = M := by simp [sum_const, nsmul_eq_mul]
      exact abs_le.mp havg_bd
    have hrad_int : Integrable (rademacherEmpirical m g) μm :=
      Integrable.of_mem_Icc (-max (|a|) (|b|)) (max (|a|) (|b|)) hrad_meas.aemeasurable
        (ae_of_all _ hrad_bd)
    have hrad_prod_int : Integrable (fun p : (Fin m → α) × (Fin m → α) =>
        rademacherEmpirical m g p.2 +
          rademacherEmpirical m g p.1) (μm.prod μm) :=
      (hrad_int.comp_snd μm).add (hrad_int.comp_fst μm)
    have havg_meas_int : Integrable (fun p : (Fin m → α) × (Fin m → α) =>
        ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ψσ σ p) (μm.prod μm) := by
      refine Integrable.const_mul (integrable_finsetSum _ fun σ _ => ?_) _
      rw [← hψσ_eq σ]
      exact ((R μ σ).integrable_comp hψ_meas.aestronglyMeasurable).mpr hψ_int
    calc
      ∫ z, Φ z ∂μm ≤ ∫ p, ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ψσ σ p ∂(μm.prod μm) :=
        h_avg_int ▸ h_int_le
      _ ≤ ∫ p : (Fin m → α) × (Fin m → α),
          rademacherEmpirical m g p.2 +
            rademacherEmpirical m g p.1 ∂(μm.prod μm) :=
        integral_mono havg_meas_int hrad_prod_int h_split_point
      _ = 2 * rademacherAverage μ m g := by
        have h2 : ∫ p : (Fin m → α) × (Fin m → α),
            rademacherEmpirical m g p.2 ∂(μm.prod μm) =
            rademacherAverage μ m g := by
          rw [integral_prod _ (hrad_int.comp_snd μm)]
          simp [Measure.real]
          rfl
        have h1 : ∫ p : (Fin m → α) × (Fin m → α),
            rademacherEmpirical m g p.1 ∂(μm.prod μm) =
            rademacherAverage μ m g := by
          rw [integral_prod _ (hrad_int.comp_fst μm)]
          simp [Measure.real]
          rfl
        rw [integral_add (hrad_int.comp_snd μm) (hrad_int.comp_fst μm), h2, h1, two_mul]
  have hΦ_diff : ∀ i x y, (∀ j ≠ i, x j = y j) → |Φ x - Φ y| ≤ (b - a) / m := by
    intro i x y hxy
    refine D (fun j => dev j x) (fun j => dev j y) fun j => ?_
    have hsum : ∑ k : Fin m, g j (y k) - ∑ k : Fin m, g j (x k) = g j (y i) - g j (x i) := by
      rw [← sum_sub_distrib]
      exact sum_eq_single i (fun k _ hki => by simp [hxy k hki]) (fun hi => absurd (mem_univ i) hi)
    have heq : dev j x - dev j y = (m : ℝ)⁻¹ * (g j (y i) - g j (x i)) := by
      simp only [dev, emp]
      rw [show (∫ x, g j x ∂μ - (m : ℝ)⁻¹ * ∑ i, g j (x i)) -
          (∫ x, g j x ∂μ - (m : ℝ)⁻¹ * ∑ i, g j (y i)) =
          (m : ℝ)⁻¹ * (∑ k, g j (y k) - ∑ k, g j (x k)) by ring, hsum]
    rw [heq, abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    exact ⟨by linarith [((hg j).2 (y i)).1, ((hg j).2 (x i)).2],
      by linarith [((hg j).2 (y i)).2, ((hg j).2 (x i)).1]⟩
  have hΦ_sg := K μ m Φ ((b - a) / m)
    (div_nonneg (sub_nonneg.mpr hab.le) (by positivity)) hΦ_meas hΦ_diff
  have h_main_tail : ∀ ε : ℝ, 2 * rademacherAverage μ m g ≤ ε →
      P.real {ω | ε ≤ Φ (fun i => Z i ω)} ≤
        Real.exp (-2 * (m : ℝ) * (ε - 2 * rademacherAverage μ m g) ^ 2 /
          (b - a) ^ 2) := by
    intro ε hε
    let t := ε - 2 * rademacherAverage μ m g
    have ht : 0 ≤ t := sub_nonneg.mpr hε
    have hsub : {z : Fin m → α | ε ≤ Φ z} ⊆ {z : Fin m → α | t ≤ Φ z - ∫ y, Φ y ∂μm} := by
      intro z hz
      change ε ≤ Φ z at hz
      change t ≤ Φ z - ∫ y, Φ y ∂μm
      linarith [hsymm]
    have hP_eq : P.real {ω | ε ≤ Φ (fun i => Z i ω)} = μm.real {z | ε ≤ Φ z} := by
      have hset : {ω | ε ≤ Φ (fun i => Z i ω)} = (fun ω i => Z i ω) ⁻¹' (Φ ⁻¹' Set.Ici ε) := rfl
      have hset2 : {z | ε ≤ Φ z} = Φ ⁻¹' Set.Ici ε := rfl
      rw [hset, hset2, Measure.real, Measure.real, ← h_pi_law,
        Measure.map_apply (measurable_pi_lambda _ hZm) (hΦ_meas measurableSet_Ici)]
    let c₀ : NNReal := (m : NNReal) * (‖(b - a) / (m : ℝ)‖₊ / 2) ^ 2
    have hsg : μm.real {z | t ≤ Φ z - ∫ y, Φ y ∂μm} ≤ Real.exp (-t ^ 2 / (2 * (c₀ : ℝ))) :=
      hΦ_sg.measure_ge_le ht
    have h_const_eq : -t ^ 2 / (2 * (c₀ : ℝ)) = -2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2 := by
      have hnn : ‖(b - a) / (m : ℝ)‖ = (b - a) / (m : ℝ) :=
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))
      simp only [c₀, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
        NNReal.coe_ofNat, coe_nnnorm, hnn]
      have hne0 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp
    calc
      P.real {ω | ε ≤ Φ (fun i => Z i ω)} = μm.real {z | ε ≤ Φ z} := hP_eq
      _ ≤ μm.real {z | t ≤ Φ z - ∫ y, Φ y ∂μm} := measureReal_mono hsub
      _ ≤ Real.exp (-t ^ 2 / (2 * (c₀ : ℝ))) := hsg
      _ = Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := by rw [h_const_eq]
  refine ⟨h_main_tail, fun δ hδ0 hδ1 => ?_⟩
  by_cases hδ_eq : δ = 1
  · subst hδ_eq
    norm_num
  · have hδ_lt : δ < 1 := lt_of_le_of_ne hδ1 hδ_eq
    let t := (b - a) * Real.sqrt (Real.log (1 / δ) / (2 * (m : ℝ)))
    have hlog_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
    have ht_nonneg : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hab.le) (Real.sqrt_nonneg _)
    let ε := 2 * rademacherAverage μ m g + t
    have hε : 2 * rademacherAverage μ m g ≤ ε := by linarith
    have htail := h_main_tail ε hε
    have hexp_eq : Real.exp (-2 * (m : ℝ) * (ε - 2 * rademacherAverage μ m g) ^ 2 /
        (b - a) ^ 2) = δ := by
      have hsub_eq : ε - 2 * rademacherAverage μ m g = t := by ring
      rw [hsub_eq]
      have hsq : t ^ 2 = (b - a) ^ 2 * (Real.log (1 / δ) / (2 * (m : ℝ))) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos (by positivity))]
      rw [hsq]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hnum : -2 * (m : ℝ) * ((b - a) ^ 2 * (Real.log (1 / δ) / (2 * (m : ℝ)))) /
          (b - a) ^ 2 = -Real.log (1 / δ) := by
        field_simp
      rw [hnum, one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    rw [hexp_eq] at htail
    have hmeas_comp : P.real {ω | Φ (fun i => Z i ω) ≤ ε} + P.real {ω | ε < Φ (fun i => Z i ω)} = 1 := by
      have hdisj : Disjoint {ω | Φ (fun i => Z i ω) ≤ ε} {ω | ε < Φ (fun i => Z i ω)} :=
        Set.disjoint_left.mpr fun ω (h1 : Φ (fun i => Z i ω) ≤ ε) (h2 : ε < Φ (fun i => Z i ω)) =>
          not_lt_of_ge h1 h2
      have hunion : {ω | Φ (fun i => Z i ω) ≤ ε} ∪ {ω | ε < Φ (fun i => Z i ω)} = Set.univ := by
        ext ω; simp [le_or_gt]
      have hm1 : MeasurableSet {ω | Φ (fun i => Z i ω) ≤ ε} :=
        (hΦ_meas.comp (measurable_pi_lambda _ hZm)) measurableSet_Iic
      have hm2 : MeasurableSet {ω | ε < Φ (fun i => Z i ω)} :=
        (hΦ_meas.comp (measurable_pi_lambda _ hZm)) measurableSet_Ioi
      rw [← measureReal_union hdisj hm2, hunion, Measure.real, measure_univ, ENNReal.toReal_one]
    have hlt_le : P.real {ω | ε < Φ (fun i => Z i ω)} ≤ P.real {ω | ε ≤ Φ (fun i => Z i ω)} :=
      measureReal_mono fun ω (h : ε < Φ (fun i => Z i ω)) => le_of_lt h
    change 1 - δ ≤ P.real {ω | Φ (fun i => Z i ω) ≤ ε}
    linarith
