import OMAStatements.S_mo_353437

open Set MeasureTheory Filter Function ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace OMA.S_mo_353437

section Poly
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

lemma tp_nonempty {r : I → ℝ} {s : J → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j)
    (hr1 : ∑ i, r i = 1) (hs1 : ∑ j, s j = 1) : (transportPolytope r s).Nonempty := by
  refine ⟨fun i j => r i * s j, fun i j => mul_nonneg (hr i) (hs j), ?_, ?_⟩
  · intro i
    rw [← Finset.mul_sum, hs1, mul_one]
  · intro j
    rw [← Finset.sum_mul, hr1, one_mul]

lemma tp_convex (r : I → ℝ) (s : J → ℝ) : Convex ℝ (transportPolytope r s) := by
  rintro P ⟨hp, hpr, hps⟩ Q ⟨hq, hqr, hqs⟩ a b ha hb hab
  refine ⟨fun i j => add_nonneg (mul_nonneg ha (hp i j)) (mul_nonneg hb (hq i j)), ?_, ?_⟩
  · intro i
    change (∑ j, (a * P i j + b * Q i j)) = r i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpr, hqr, ← add_mul, hab, one_mul]
  · intro j
    change (∑ i, (a * P i j + b * Q i j)) = s j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hps, hqs, ← add_mul, hab, one_mul]

lemma tp_compact (r : I → ℝ) (s : J → ℝ) : IsCompact (transportPolytope r s) := by
  classical
  have he (i : I) (j : J) : Continuous (fun P : Matrix I J ℝ => P i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hc : IsClosed (transportPolytope r s) := by
    let S : Set (Matrix I J ℝ) := (⋂ i : I, ⋂ j : J, {P | 0 ≤ P i j}) ∩
      ((⋂ i : I, {P | (∑ j, P i j) = r i}) ∩ (⋂ j : J, {P | (∑ i, P i j) = s j}))
    have heq : transportPolytope r s = S := by
      ext P
      simp [S, transportPolytope]
    rw [heq]
    exact (isClosed_iInter fun i : I => isClosed_iInter fun j : J => isClosed_le continuous_const (he i j)).inter
      ((isClosed_iInter fun i : I => isClosed_eq (continuous_finsetSum _ fun j _ => he i j) continuous_const).inter
        (isClosed_iInter fun j : J => isClosed_eq (continuous_finsetSum _ fun i _ => he i j) continuous_const))
  refine (isCompact_univ_pi fun i : I => isCompact_univ_pi fun j : J =>
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (r i)))).of_isClosed_subset hc ?_
  rintro P ⟨hp, hpr, hps⟩
  simp only [mem_univ_pi, mem_Icc]
  intro i j
  refine ⟨hp i j, ?_⟩
  rw [← hpr i]
  exact Finset.single_le_sum (f := P i) (fun j _ => hp i j) (Finset.mem_univ j)

lemma tp_finite_vertices (r : I → ℝ) (s : J → ℝ) : (extremePoints ℝ (transportPolytope r s)).Finite := by
  classical
  let supp (P : Matrix I J ℝ) : Set (I × J) := {ij | 0 < P ij.1 ij.2}
  apply (toFinite (supp '' extremePoints ℝ (transportPolytope r s))).of_finite_image
  intro P hp Q hq he
  obtain ⟨hP, hx⟩ := hp
  obtain ⟨hQ, _⟩ := hq
  let v : I → J → ℝ := fun i j => Q i j / P i j
  let S := ∑ i, ∑ j, v i j
  have hv (i : I) (j : J) : 0 ≤ v i j := div_nonneg (hQ.1 i j) (hP.1 i j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hv i j
  let a := 1 / (2 + S)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < 1 - a := by
    dsimp [a]
    have : (1 : ℝ) / (2 + S) < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith
  have hle (i : I) (j : J) : a * Q i j ≤ P i j := by
    by_cases h : 0 < P i j
    · have hvs : v i j ≤ S := (Finset.single_le_sum (fun j _ => hv i j) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hv i j) (Finset.mem_univ i))
      have hqle : Q i j ≤ (2 + S) * P i j := by
        apply (div_le_iff₀ h).1
        change v i j ≤ 2 + S
        linarith
      dsimp [a]
      rw [one_div, inv_mul_eq_div]
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    · have h' : ¬ 0 < Q i j := by
        change (i, j) ∉ supp Q
        rw [← he]
        exact h
      have hz : Q i j = 0 := le_antisymm (le_of_not_gt h') (hQ.1 i j)
      simpa [hz] using hP.1 i j
  let R : Matrix I J ℝ := fun i j => (P i j - a * Q i j) / (1 - a)
  have hR : R ∈ transportPolytope r s := by
    refine ⟨fun i j => div_nonneg (sub_nonneg.mpr (hle i j)) hb.le, ?_, ?_⟩
    · intro i
      dsimp [R]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2.1, hQ.2.1]
      apply (div_eq_iff hb.ne').2
      ring
    · intro j
      dsimp [R]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2.2, hQ.2.2]
      apply (div_eq_iff hb.ne').2
      ring
  have hin : P ∈ openSegment ℝ Q R := by
    refine ⟨a, 1 - a, ha, hb, by ring, ?_⟩
    ext i j
    change a * Q i j + (1 - a) * ((P i j - a * Q i j) / (1 - a)) = P i j
    field_simp [hb.ne']
    ring
  exact (hx hQ hR hin).symm

noncomputable def obj (c : I → J → L → ℝ) (Q : Matrix (I × J) L ℝ) : ℝ :=
  ∑ ij, ∑ l, Q ij l * c ij.1 ij.2 l

lemma con_obj (c : I → J → L → ℝ) : Continuous (obj c) := by
  unfold obj
  fun_prop

lemma obj_mix (c : I → J → L → ℝ) (a b : ℝ) (Q R : Matrix (I × J) L ℝ) :
    obj c (a • Q + b • R) = a * obj c Q + b * obj c R := by
  simp only [obj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

lemma row_mix {P P' : Matrix I J ℝ} {t : L → ℝ} {Q Q' : Matrix (I × J) L ℝ}
    (hQ : Q ∈ transportPolytope (fun ij => P ij.1 ij.2) t)
    (hQ' : Q' ∈ transportPolytope (fun ij => P' ij.1 ij.2) t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • Q + b • Q' ∈ transportPolytope (fun ij => (a • P + b • P') ij.1 ij.2) t := by
  refine ⟨fun ij l => add_nonneg (mul_nonneg ha (hQ.1 ij l)) (mul_nonneg hb (hQ'.1 ij l)), ?_, ?_⟩
  · intro ij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hQ.2.1, hQ'.2.1]
  · intro l
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hQ.2.2, hQ'.2.2, ← add_mul, hab, one_mul]

lemma tp_total {P : Matrix I J ℝ} {r : I → ℝ} {s : J → ℝ} (hp : P ∈ transportPolytope r s)
    (hr : ∑ i, r i = 1) : ∑ ij : I × J, P ij.1 ij.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [hp.2.1] using hr

lemma inner_min {P : Matrix I J ℝ} {r : I → ℝ} {s : J → ℝ} (hp : P ∈ transportPolytope r s)
    (hr : ∑ i, r i = 1) {t : L → ℝ} (ht : ∀ l, 0 ≤ t l) (ht1 : ∑ l, t l = 1)
    (c : I → J → L → ℝ) : IsLeast (innerCosts c P t) (sInf (innerCosts c P t)) := by
  have hn := tp_nonempty (fun ij : I × J => hp.1 ij.1 ij.2) ht (tp_total hp hr) ht1
  have h : IsCompact (innerCosts c P t) := (tp_compact _ _).image (con_obj c)
  obtain ⟨v,hv⟩ := h.exists_isLeast (hn.image (obj c))
  rw [hv.csInf_eq]
  exact hv

lemma finite_max (r : I → ℝ) (s : J → ℝ) (t : L → ℝ) (c : I → J → L → ℝ)
    (hne : (transportPolytope r s).Nonempty)
    (hmin : ∀ P ∈ transportPolytope r s, IsLeast (innerCosts c P t) (sInf (innerCosts c P t))) :
    IsGreatest (vertexValues r s t c) (sSup ((fun P => sInf (innerCosts c P t)) '' transportPolytope r s)) := by
  classical
  let _ : LocallyConvexSpace ℝ (Matrix I J ℝ) := inferInstanceAs (LocallyConvexSpace ℝ (I → J → ℝ))
  let V := extremePoints ℝ (transportPolytope r s)
  let H := vertexValues r s t c
  have hf : V.Finite := tp_finite_vertices r s
  have hH : H.Finite := hf.image _
  have hHn : H.Nonempty := ((tp_compact r s).extremePoints_nonempty hne).image _
  obtain ⟨M, hM⟩ := hH.isCompact.exists_isGreatest hHn
  let S : Set (Matrix I J ℝ) := {P | ∃ Q ∈ transportPolytope (fun ij => P ij.1 ij.2) t, obj c Q ≤ M}
  have hSc : Convex ℝ S := by
    rintro P ⟨Q, hQ, hQc⟩ P' ⟨Q', hQ', hQc'⟩ a b ha hb hab
    refine ⟨a • Q + b • Q', row_mix hQ hQ' ha hb hab, ?_⟩
    rw [obj_mix]
    calc
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hQc ha) (mul_le_mul_of_nonneg_left hQc' hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  have hVS : V ⊆ S := by
    intro P hP
    obtain ⟨Q, hQ, he⟩ := (hmin P (extremePoints_subset hP)).1
    refine ⟨Q, hQ, ?_⟩
    change obj c Q = _ at he
    rw [he]
    exact hM.2 ⟨P, hP, rfl⟩
  have hEq : convexHull ℝ V = transportPolytope r s := by
    calc
      convexHull ℝ V = closure (convexHull ℝ V) := (hf.isClosed_convexHull ℝ).closure_eq.symm
      _ = _ := closure_convexHull_extremePoints (tp_compact r s) (tp_convex r s)
  have hbound : ∀ P ∈ transportPolytope r s, sInf (innerCosts c P t) ≤ M := by
    intro P hP
    have hp' : P ∈ convexHull ℝ V := hEq.symm ▸ hP
    obtain ⟨Q, hQ, hQc⟩ := convexHull_min hVS hSc hp'
    exact ((hmin P hP).2 ⟨Q, hQ, rfl⟩).trans hQc
  suffices hg : IsGreatest ((fun P => sInf (innerCosts c P t)) '' transportPolytope r s) M by
    rw [hg.csSup_eq]
    exact hM
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, hM'⟩ := hM.1
    exact ⟨P, extremePoints_subset hP, hM'⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact hbound P hP
end Poly

section Lift
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

lemma coupling_prob {μ : Measure A} {η : Measure B} {ρ : Measure (A × B)}
    [IsProbabilityMeasure μ] (h : ρ ∈ couplings μ η) : IsProbabilityMeasure ρ := by
  constructor
  calc
    ρ univ = ρ.map Prod.fst univ := (Measure.map_apply measurable_fst MeasurableSet.univ).symm
    _ = 1 := by rw [h.1, measure_univ]

lemma coupling_map {μ : Measure A} {η : Measure C} {ρ : Measure (A × C)}
    (h : ρ ∈ couplings μ η) {f : A → B} {g : C → D} (hf : Measurable f) (hg : Measurable g) :
    ρ.map (Prod.map f g) ∈ couplings (μ.map f) (η.map g) := by
  constructor
  · rw [Measure.map_map measurable_fst (hf.prodMap hg)]
    change ρ.map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hf measurable_fst, h.1]
  · rw [Measure.map_map measurable_snd (hf.prodMap hg)]
    change ρ.map (g ∘ Prod.snd) = _
    rw [← Measure.map_map hg measurable_snd, h.2]

lemma coupling_swap {μ : Measure A} {η : Measure B} {ρ : Measure (A × B)}
    (h : ρ ∈ couplings μ η) : ρ.map Prod.swap ∈ couplings η μ := by
  constructor
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h.2
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h.1

lemma lift_first [StandardBorelSpace A] [Nonempty A] [MeasurableEq B] (μ : Measure A) (η : Measure C)
    [IsProbabilityMeasure μ] {f : A → B} (hf : Measurable f) {ρ : Measure (B × C)}
    (hρ : ρ ∈ couplings (μ.map f) η) :
    ∃ τ ∈ couplings μ η, τ.map (Prod.map f id) = ρ := by
  let σ := μ.map (fun a => (f a, a))
  have hσm : Measurable (fun a => (f a, a)) := hf.prodMk measurable_id
  let _ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map hσm.aemeasurable
  let _ : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  let _ := coupling_prob hρ
  have hσfst : σ.map Prod.fst = μ.map f := Measure.map_map measurable_fst hσm
  let κ := σ.condKernel
  let K : Kernel (B × C) A := κ.comap Prod.fst measurable_fst
  let ξ := ρ.compProd K
  have hξfst : ξ.map Prod.fst = ρ := Measure.fst_compProd ρ K
  have hm : Measurable (fun z : (B × C) × A => (z.1.1, z.2)) := measurable_fst.fst.prodMk measurable_snd
  have hξmix : ξ.map (fun z : (B × C) × A => (z.1.1, z.2)) = σ := by
    ext s hs
    rw [Measure.map_apply hm hs]
    change (ρ.compProd K) _ = _
    rw [Measure.compProd_apply (hm hs)]
    have he : ∀ z : B × C, K z (Prod.mk z ⁻¹' ((fun z : (B × C) × A => (z.1.1, z.2)) ⁻¹' s)) =
        κ z.1 (Prod.mk z.1 ⁻¹' s) := fun z => rfl
    simp only [he]
    rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := κ) hs) measurable_fst]
    rw [hρ.1, ← hσfst]
    change (∫⁻ b, κ b (Prod.mk b ⁻¹' s) ∂σ.fst) = σ s
    rw [← Measure.compProd_apply hs, Measure.disintegrate σ κ]
  have hme : MeasurableSet {z : B × A | f z.2 = z.1} :=
    measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
  have ha : (fun z : (B × C) × A => f z.2) =ᵐ[ξ] (fun z => z.1.1) := by
    have hσae : (fun z : B × A => f z.2) =ᵐ[σ] Prod.fst := by
      rw [Filter.EventuallyEq, ae_map_iff hσm.aemeasurable hme]
      exact Filter.Eventually.of_forall fun _ => rfl
    rw [← hξmix] at hσae
    exact (ae_map_iff hm.aemeasurable hme).1 hσae
  let q := fun z : (B × C) × A => (z.2, z.1.2)
  have hq : Measurable q := measurable_snd.prodMk measurable_fst.snd
  refine ⟨ξ.map q, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hq]
    change ξ.map (Prod.snd ∘ (fun z : (B × C) × A => (z.1.1, z.2))) = μ
    rw [← Measure.map_map measurable_snd hm, hξmix]
    change (μ.map _).map Prod.snd = μ
    rw [Measure.map_map measurable_snd hσm, show Prod.snd ∘ (fun a => (f a, a)) = id from rfl, Measure.map_id]
  · rw [Measure.map_map measurable_snd hq]
    change ξ.map (Prod.snd ∘ Prod.fst) = η
    rw [← Measure.map_map measurable_snd measurable_fst, hξfst, hρ.2]
  · rw [Measure.map_map (hf.prodMap measurable_id) hq, ← hξfst]
    apply Measure.map_congr
    filter_upwards [ha] with z hz
    exact Prod.ext hz rfl

lemma lift_both [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace C] [Nonempty C]
    [MeasurableEq B] [MeasurableEq D] (μ : Measure A) (η : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] {f : A → B} {g : C → D}
    (hf : Measurable f) (hg : Measurable g) {ρ : Measure (B × D)}
    (hρ : ρ ∈ couplings (μ.map f) (η.map g)) :
    ∃ τ ∈ couplings μ η, τ.map (Prod.map f g) = ρ := by
  obtain ⟨σ, hσ, hs⟩ := lift_first μ (η.map g) hf hρ
  obtain ⟨ω, hω, ho⟩ := lift_first η μ hg (coupling_swap hσ)
  refine ⟨ω.map Prod.swap, coupling_swap hω, ?_⟩
  rw [Measure.map_map (hf.prodMap hg) measurable_swap, ← hs]
  let p : D × A → B × D := Prod.map f id ∘ Prod.swap
  have hp : Measurable p := (hf.prodMap measurable_id).comp measurable_swap
  have he := congrArg (Measure.map p) ho
  rw [Measure.map_map hp (hg.prodMap measurable_id), Measure.map_map hp measurable_swap] at he
  exact he
end Lift

lemma factor_image {A B C : Type*} {S : Set A} {T : Set B} {m : A → B} {f : A → C} {g : B → C}
    (ht : m '' S = T) (he : ∀ x ∈ S, f x = g (m x)) : f '' S = g '' T := by
  calc
    f '' S = (g ∘ m) '' S := Set.image_congr he
    _ = g '' (m '' S) := Set.image_comp _ _ _
    _ = _ := congrArg (Set.image g) ht

section Game
variable {A B C A' B' C' : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace A'] [MeasurableSpace B'] [MeasurableSpace C']

noncomputable def game (μ : Measure A) (η : Measure B) (ξ : Measure C)
    (f : (A × B) × C → ℝ) : ℝ :=
  sSup ((fun π : Measure (A × B) => sInf ((fun ν => ∫ z, f z ∂ν) '' couplings π ξ)) '' couplings μ η)

lemma game_map [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace C]
    [Nonempty A] [Nonempty B] [Nonempty C] [MeasurableEq A'] [MeasurableEq B'] [MeasurableEq C']
    [MeasurableEq (A' × B')]
    (μ : Measure A) (η : Measure B) (ξ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    {a : A → A'} {b : B → B'} {c : C → C'} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    {f : (A' × B') × C' → ℝ} (hf : Measurable f) :
    game μ η ξ (f ∘ Prod.map (Prod.map a b) c) = game (μ.map a) (η.map b) (ξ.map c) f := by
  have inner (π : Measure (A × B)) (hπ : π ∈ couplings μ η) :
      ((fun ν : Measure ((A × B) × C) => ∫ z, f (Prod.map (Prod.map a b) c z) ∂ν) '' couplings π ξ) =
      ((fun ν : Measure ((A' × B') × C') => ∫ z, f z ∂ν) '' couplings (π.map (Prod.map a b)) (ξ.map c)) := by
    let _ : IsProbabilityMeasure π := coupling_prob hπ
    have he (ν : Measure ((A × B) × C)) :
        (∫ z, f z ∂ν.map (Prod.map (Prod.map a b) c)) = ∫ z, f (Prod.map (Prod.map a b) c z) ∂ν :=
      integral_map ((ha.prodMap hb).prodMap hc).aemeasurable hf.aestronglyMeasurable
    ext v
    constructor
    · rintro ⟨ν,hν,rfl⟩
      exact ⟨_, coupling_map hν (ha.prodMap hb) hc, he ν⟩
    · rintro ⟨ν,hν,rfl⟩
      obtain ⟨τ,hτ,ht⟩ := lift_both π ξ (ha.prodMap hb) hc hν
      exact ⟨τ,hτ,(he τ).symm.trans (congrArg (fun ω => ∫ z, f z ∂ω) ht)⟩
  unfold game
  congr 1
  ext v
  constructor
  · rintro ⟨π,hπ,rfl⟩
    exact ⟨_, coupling_map hπ ha hb, congrArg sInf (inner π hπ).symm⟩
  · rintro ⟨π,hπ,rfl⟩
    obtain ⟨τ,hτ,ht⟩ := lift_both μ η ha hb hπ
    refine ⟨τ,hτ,?_⟩
    change sInf ((fun ν => ∫ z, f (Prod.map (Prod.map a b) c z) ∂ν) '' couplings τ ξ) = _
    rw [inner τ hτ, ht]

lemma coupling_ne (μ : Measure A) (η : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    (couplings μ η).Nonempty := by
  refine ⟨μ.prod η, ?_, ?_⟩
  · simp [Measure.map_fst_prod]
  · simp [Measure.map_snd_prod]

lemma inf_compare {S : Type*} {T : Set S} (hne : T.Nonempty)
    {f g : S → ℝ} {M e : ℝ} (hf : ∀ x ∈ T, |f x| ≤ M)
    (hle : ∀ x ∈ T, f x ≤ g x + e) : sInf (f '' T) ≤ sInf (g '' T) + e := by
  have hf' : BddBelow (f '' T) := ⟨-M, by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (hf x hx)).1⟩
  apply sub_le_iff_le_add.mp
  apply le_csInf (hne.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact sub_le_iff_le_add.mpr ((csInf_le hf' ⟨x,hx,rfl⟩).trans (hle x hx))

lemma sup_compare {S : Type*} {T : Set S} (hne : T.Nonempty)
    {f g : S → ℝ} {M e : ℝ} (hg : ∀ x ∈ T, g x ≤ M)
    (hle : ∀ x ∈ T, f x ≤ g x + e) : sSup (f '' T) ≤ sSup (g '' T) + e := by
  have hg' : BddAbove (g '' T) := ⟨M, by rintro _ ⟨x,hx,rfl⟩; exact hg x hx⟩
  apply csSup_le (hne.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact (hle x hx).trans (add_le_add (le_csSup hg' ⟨x,hx,rfl⟩) le_rfl)

lemma bound_int {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} {M : ℝ} (hb : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M := by
  have hn := norm_integral_le_of_norm_le_const (μ := μ) (f := f)
    (Eventually.of_forall fun x => (Real.norm_eq_abs (f x)).le.trans (hb x))
  simpa [Real.norm_eq_abs] using hn

lemma game_le (μ : Measure A) (η : Measure B) (ξ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    {f g : (A × B) × C → ℝ} (hf : Measurable f) (hg : Measurable g) {M e : ℝ}
    (hfb : ∀ z, |f z| ≤ M) (hgb : ∀ z, |g z| ≤ M) (hle : ∀ z, f z ≤ g z + e) :
    game μ η ξ f ≤ game μ η ξ g + e := by
  unfold game
  apply sup_compare (M := M) (coupling_ne μ η)
  · intro π hπ
    let _ : IsProbabilityMeasure π := coupling_prob hπ
    obtain ⟨ν,hν⟩ := coupling_ne π ξ
    let _ : IsProbabilityMeasure ν := coupling_prob hν
    have hd : BddBelow ((fun ν : Measure ((A × B) × C) => ∫ z, g z ∂ν) '' couplings π ξ) := by
      refine ⟨-M, ?_⟩
      rintro _ ⟨ω,hω,rfl⟩
      let _ : IsProbabilityMeasure ω := coupling_prob hω
      exact (abs_le.mp (bound_int ω hgb)).1
    exact (csInf_le hd ⟨ν,hν,rfl⟩).trans (abs_le.mp (bound_int ν hgb)).2
  · intro π hπ
    let _ : IsProbabilityMeasure π := coupling_prob hπ
    apply inf_compare (coupling_ne π ξ)
    · intro ν hν
      let _ : IsProbabilityMeasure ν := coupling_prob hν
      exact bound_int ν hfb
    · intro ν hν
      let _ : IsProbabilityMeasure ν := coupling_prob hν
      have fi := Integrable.of_bound (μ := ν) hf.aestronglyMeasurable M
        (Eventually.of_forall fun x => (Real.norm_eq_abs (f x)).le.trans (hfb x))
      have gi := Integrable.of_bound (μ := ν) hg.aestronglyMeasurable M
        (Eventually.of_forall fun x => (Real.norm_eq_abs (g x)).le.trans (hgb x))
      calc
        _ ≤ ∫ z, (g z + e) ∂ν := integral_mono fi (gi.add (integrable_const e)) hle
        _ = _ := by rw [integral_add gi (integrable_const e), integral_const]; simp
end Game

section Discrete
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
  [MeasurableSpace C] [MeasurableSingletonClass C]

noncomputable def law (r : A → ℝ) : Measure A :=
  Measure.sum fun a => ENNReal.ofReal (r a) • Measure.dirac a

lemma law_single (r : A → ℝ) (a : A) : law r {a} = ENNReal.ofReal (r a) :=
  Measure.sum_smul_dirac_singleton

lemma law_map {X : Type*} [MeasurableSpace X] (r : A → ℝ) {f : A → X} (hf : Measurable f) :
    (law r).map f = ∑ a, ENNReal.ofReal (r a) • Measure.dirac (f a) := by
  rw [law, Measure.map_sum hf.aemeasurable]
  simp only [Measure.map_smul, Measure.map_dirac' hf, Measure.sum_fintype]

lemma sum_mass (μ : Measure A) [IsProbabilityMeasure μ] : ∑ a : A, (μ {a}).toReal = 1 := by
  have hm : ∑ a : A, μ {a} = 1 := by
    have h := congrArg (fun ν : Measure A => ν univ) (Measure.sum_smul_dirac μ)
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] at h
    simpa using h
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ {a}), hm, ENNReal.toReal_one]

lemma law_prob (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) :
    IsProbabilityMeasure (law r) := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hr a), h1, ENNReal.ofReal_one]

lemma law_mass (μ : Measure A) [IsFiniteMeasure μ] : law (fun a => (μ {a}).toReal) = μ := by
  simp only [law, ENNReal.ofReal_toReal (measure_ne_top μ _), Measure.sum_smul_dirac]

noncomputable def masses (ρ : Measure (A × B)) : Matrix A B ℝ := fun a b => (ρ {(a,b)}).toReal

lemma marginal_row (ρ : Measure (A × B)) [IsFiniteMeasure ρ] (a : A) :
    ∑ b, masses ρ a b = (ρ.map Prod.fst {a}).toReal := by
  have hU : Prod.fst ⁻¹' ({a} : Set A) = ⋃ b : B, ({(a,b)} : Set (A × B)) := by
    ext ⟨x,y⟩
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, Prod.mk.injEq]
    exact ⟨fun h => ⟨y,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩
  have hd : Pairwise (Disjoint on (fun b : B => ({(a,b)} : Set (A × B)))) := by
    intro b b' h
    simpa using h
  rw [Measure.map_apply measurable_fst (measurableSet_singleton a), hU,
    measure_iUnion hd (fun _ => measurableSet_singleton _), tsum_fintype,
    ENNReal.toReal_sum (fun b _ => measure_ne_top ρ {(a,b)})]
  rfl

lemma marginal_col (ρ : Measure (A × B)) [IsFiniteMeasure ρ] (b : B) :
    ∑ a, masses ρ a b = (ρ.map Prod.snd {b}).toReal := by
  let μ := ρ.map Prod.swap
  have h := marginal_row μ b
  have hp : μ.map Prod.fst = ρ.map Prod.snd := Measure.map_map measurable_fst measurable_swap
  rw [hp] at h
  convert h using 2 with a
  have he : Prod.swap ⁻¹' ({(b,a)} : Set (B × A)) = {(a,b)} := by
    ext ⟨x,y⟩
    simp [and_comm, Prod.swap]
  simp only [masses, μ, Measure.map_apply measurable_swap (measurableSet_singleton _), he]

lemma integral_law (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (f : A → ℝ) :
    ∫ a, f a ∂law r = ∑ a, r a * f a := by
  rw [law, Measure.sum_fintype, integral_finsetSum_measure]
  · simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal, hr]
  · intro a ha
    exact (integrable_dirac (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma masses_feasible {r : A → ℝ} {s : B → ℝ} (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hr1 : ∑ a, r a = 1) {ρ : Measure (A × B)} (hρ : ρ ∈ couplings (law r) (law s)) :
    masses ρ ∈ transportPolytope r s := by
  let _ := law_prob r hr hr1
  let _ := coupling_prob hρ
  refine ⟨fun _ _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · intro a
    rw [marginal_row, hρ.1, law_single, ENNReal.toReal_ofReal (hr a)]
  · intro b
    rw [marginal_col, hρ.2, law_single, ENNReal.toReal_ofReal (hs b)]

lemma realize {r : A → ℝ} {s : B → ℝ} {P : Matrix A B ℝ} (hp : P ∈ transportPolytope r s)
    (hr1 : ∑ a, r a = 1) :
    law (fun ab : A × B => P ab.1 ab.2) ∈ couplings (law r) (law s) := by
  let R := law (fun ab : A × B => P ab.1 ab.2)
  let _ : IsProbabilityMeasure R := law_prob _ (fun ab => hp.1 ab.1 ab.2) (tp_total hp hr1)
  have hm (a : A) (b : B) : masses R a b = P a b := by
    simp [masses, R, law_single, ENNReal.toReal_ofReal (hp.1 a b)]
  change R.map Prod.fst = law r ∧ R.map Prod.snd = law s
  constructor
  · rw [← law_mass (R.map Prod.fst)]
    congr 1
    funext a
    rw [← marginal_row, show (∑ b, masses R a b) = ∑ b, P a b by simp only [hm], hp.2.1]
  · rw [← law_mass (R.map Prod.snd)]
    congr 1
    funext b
    rw [← marginal_col, show (∑ a, masses R a b) = ∑ a, P a b by simp only [hm], hp.2.2]

lemma mass_image (r : A → ℝ) (s : B → ℝ) (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hr1 : ∑ a, r a = 1) : masses '' couplings (law r) (law s) = transportPolytope r s := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ρ,hρ,rfl⟩
    exact masses_feasible hr hs hr1 hρ
  · intro P hP
    refine ⟨law (fun ab : A × B => P ab.1 ab.2), realize hP hr1, ?_⟩
    ext i j
    simp [masses, law_single, ENNReal.toReal_ofReal (hP.1 i j)]

lemma integral_masses (ν : Measure (A × B)) [IsFiniteMeasure ν] (f : A × B → ℝ) :
    ∫ z, f z ∂ν = ∑ a, ∑ b, masses ν a b * f (a,b) := by
  have he := integral_law (fun z : A × B => (ν {z}).toReal)
    (fun _ => ENNReal.toReal_nonneg) f
  rw [law_mass ν, Fintype.sum_prod_type] at he
  exact he

lemma discrete_inner (c : A → B → C → ℝ) (t : C → ℝ) (P : Matrix A B ℝ)
    (hp : ∀ a b, 0 ≤ P a b) (hP1 : ∑ ij : A × B, P ij.1 ij.2 = 1) (ht : ∀ l, 0 ≤ t l) :
    ((fun ν : Measure ((A × B) × C) => ∫ z, c z.1.1 z.1.2 z.2 ∂ν) ''
      couplings (law (fun ij : A × B => P ij.1 ij.2)) (law t)) = innerCosts c P t := by
  let p : A × B → ℝ := fun ij => P ij.1 ij.2
  have hn (ij : A × B) : 0 ≤ p ij := hp ij.1 ij.2
  let _ := law_prob p hn hP1
  change _ = obj c '' transportPolytope p t
  apply factor_image (mass_image p t hn ht hP1)
  intro ν hν
  let _ : IsProbabilityMeasure ν := coupling_prob hν
  exact integral_masses ν (fun z => c z.1.1 z.1.2 z.2)

lemma discrete_game (r : A → ℝ) (s : B → ℝ) (t : C → ℝ) (c : A → B → C → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b) (ht : ∀ l, 0 ≤ t l) (hr1 : ∑ a, r a = 1) :
    game (law r) (law s) (law t) (fun z => c z.1.1 z.1.2 z.2) =
      sSup ((fun P => sInf (innerCosts c P t)) '' transportPolytope r s) := by
  let _ := law_prob r hr hr1
  unfold game
  congr 1
  apply factor_image (mass_image r s hr hs hr1)
  intro π hπ
  let _ : IsProbabilityMeasure π := coupling_prob hπ
  have hp := masses_feasible hr hs hr1 hπ
  have he := discrete_inner c t (masses π) hp.1 (tp_total hp hr1) ht
  change ((fun ν : Measure ((A × B) × C) => ∫ z, c z.1.1 z.1.2 z.2 ∂ν) ''
    couplings (law (fun ij : A × B => (π {ij}).toReal)) (law t)) = _ at he
  rw [law_mass π] at he
  exact congrArg sInf he

lemma discrete_vertices (r : A → ℝ) (s : B → ℝ) (t : C → ℝ) (c : A → B → C → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b) (ht : ∀ l, 0 ≤ t l)
    (hr1 : ∑ a, r a = 1) (hs1 : ∑ b, s b = 1) (ht1 : ∑ l, t l = 1) :
    IsGreatest (vertexValues r s t c) (game (law r) (law s) (law t) (fun z => c z.1.1 z.1.2 z.2)) := by
  rw [discrete_game r s t c hr hs ht hr1]
  exact finite_max r s t c (tp_nonempty hr hs hr1 hs1) (fun _ hp => inner_min hp hr1 ht ht1 c)
end Discrete

instance finMeasSingleton (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

noncomputable def roundGrid (m : ℕ) {d : ℕ} (x : Cube d) : Grid m d := fun j =>
  ⟨⌊((m+1 : ℕ) : ℝ) * (x j : ℝ)⌋₊, by
    have hx : (x j : ℝ) ≤ 1 := (x j).2.2
    have hmul : ((m+1 : ℕ) : ℝ) * (x j : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ ((m+1 : ℕ) : ℝ))
    have hN := Nat.floor_mono hmul
    rw [Nat.floor_natCast] at hN
    omega⟩

lemma meas_round (m d : ℕ) : Measurable (roundGrid m : Cube d → Grid m d) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_to_countable
  intro x
  have h : Measurable (fun y : Cube d => ⌊((m+1 : ℕ) : ℝ) * (y j : ℝ)⌋₊) := by
    apply Measurable.nat_floor
    fun_prop
  have he : (fun y : Cube d => roundGrid m y j) ⁻¹' {roundGrid m x j} =
      (fun y : Cube d => ⌊((m+1 : ℕ) : ℝ) * (y j : ℝ)⌋₊) ⁻¹' {⌊((m+1 : ℕ) : ℝ) * (x j : ℝ)⌋₊} := by
    ext y
    simp [roundGrid]
  rw [he]
  exact h (measurableSet_singleton _)

lemma grid_mass (m d : ℕ) (μ : Measure (Cube d)) (a : Grid m d) :
    ((μ.map (roundGrid m)) {a}).toReal = gridWeights m μ a := by
  rw [Measure.map_apply (meas_round m d) (measurableSet_singleton _)]
  congr 2
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  exact ⟨fun h j => congrArg (fun b : Grid m d => (b j).val) h,
    fun h => funext fun j => Fin.ext (h j)⟩

lemma grid_law (m d : ℕ) (μ : Measure (Cube d)) [IsProbabilityMeasure μ] :
    law (gridWeights m μ) = μ.map (roundGrid m) := by
  rw [← law_mass (μ.map (roundGrid m))]
  congr 1
  exact funext fun a => (grid_mass m d μ a).symm

lemma grid_total (m d : ℕ) (μ : Measure (Cube d)) [IsProbabilityMeasure μ] :
    ∑ a, gridWeights m μ a = 1 := by
  let _ : IsProbabilityMeasure (μ.map (roundGrid m)) :=
    Measure.isProbabilityMeasure_map (meas_round m d).aemeasurable
  simpa only [grid_mass] using sum_mass (μ.map (roundGrid m))

lemma round_small (m : ℕ) {d : ℕ} (x : Cube d) (j : Fin d) :
    |(x j : ℝ) - (gridPoint m (roundGrid m x) j : ℝ)| ≤ 1 / ((m+1 : ℕ) : ℝ) := by
  let N := ((m+1 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hx : 0 ≤ (x j : ℝ) := (x j).2.1
  have h₁ := Nat.floor_le (show 0 ≤ N * (x j : ℝ) from mul_nonneg hN.le hx)
  have h₂ := Nat.lt_floor_add_one (N * (x j : ℝ))
  change |(x j : ℝ) - (⌊N * (x j : ℝ)⌋₊ : ℝ) / N| ≤ 1 / N
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN).2 (by simpa [mul_comm] using h₁))),
    sub_div' hN.ne']
  apply (div_le_div_iff_of_pos_right hN).2
  linarith [mul_comm (x j : ℝ) N]

lemma sq_meas {k₁ k₂ k : ℕ} (h : k₁+k₂=k) :
    Measurable (fun z : (Cube k₁ × Cube k₂) × Cube k => sqCost h z.1 z.2) := by
  unfold sqCost
  fun_prop

lemma unit_abs (x y : unitInterval) : |(x : ℝ) - y| ≤ 1 := by
  apply abs_le.mpr
  have hx := x.2
  have hy := y.2
  change 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 at hx
  change 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1 at hy
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma unit_sq (x y : unitInterval) : ((x : ℝ) - y)^2 ≤ 1 := by
  have h := abs_le.mp (unit_abs x y)
  have hl : 0 ≤ 1 + ((x : ℝ) - y) := by linarith [h.1]
  have hu : 0 ≤ 1 - ((x : ℝ) - y) := by linarith [h.2]
  nlinarith [mul_nonneg hl hu]

lemma sq_bound {k₁ k₂ k : ℕ} (h : k₁+k₂=k) (z : (Cube k₁ × Cube k₂) × Cube k) :
    |sqCost h z.1 z.2| ≤ (k : ℝ) := by
  have hnon : 0 ≤ sqCost h z.1 z.2 := by unfold sqCost; positivity
  rw [abs_of_nonneg hnon]
  have hc : (k : ℝ) = (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast h.symm
  rw [hc]
  unfold sqCost
  apply add_le_add
  · calc
      _ ≤ ∑ _ : Fin k₁, (1 : ℝ) := Finset.sum_le_sum fun _ _ => unit_sq _ _
      _ = _ := by simp
  · calc
      _ ≤ ∑ _ : Fin k₂, (1 : ℝ) := Finset.sum_le_sum fun _ _ => unit_sq _ _
      _ = _ := by simp

lemma unit_diff (a b a' b' : unitInterval) (e : ℝ)
    (ha : |(a : ℝ) - a'| ≤ e) (hb : |(b : ℝ) - b'| ≤ e) :
    |((a : ℝ) - b)^2 - ((a' : ℝ) - b')^2| ≤ 4 * e := by
  rw [show ((a : ℝ) - b)^2 - ((a' : ℝ) - b')^2 =
    (((a : ℝ) - a') - ((b : ℝ) - b')) * (((a : ℝ) - b) + ((a' : ℝ) - b')) by ring, abs_mul]
  have h1 : |((a : ℝ) - a') - ((b : ℝ) - b')| ≤ e + e := by
    rw [sub_eq_add_neg ((a : ℝ) - a')]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add ha hb)
  have h2 := (abs_add_le ((a : ℝ) - b) ((a' : ℝ) - b')).trans (add_le_add (unit_abs a b) (unit_abs a' b'))
  calc
    _ ≤ (e + e) * (1 + 1) := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = _ := by ring

lemma sq_round {k₁ k₂ k : ℕ} (h : k₁+k₂=k) (m : ℕ) (z : (Cube k₁ × Cube k₂) × Cube k) :
    |sqCost h z.1 z.2 - sqCost h (gridPoint m (roundGrid m z.1.1),
      gridPoint m (roundGrid m z.1.2)) (gridPoint m (roundGrid m z.2))| ≤
      4 * (k : ℝ) / ((m+1 : ℕ) : ℝ) := by
  let e : ℝ := 1 / ((m+1 : ℕ) : ℝ)
  have h₁ := fun i : Fin k₁ => unit_diff (z.1.1 i) (z.2 (Fin.cast h (i.castAdd k₂)))
    (gridPoint m (roundGrid m z.1.1) i) (gridPoint m (roundGrid m z.2) (Fin.cast h (i.castAdd k₂)))
    e (round_small m z.1.1 i) (round_small m z.2 _)
  have h₂ := fun j : Fin k₂ => unit_diff (z.1.2 j) (z.2 (Fin.cast h (j.natAdd k₁)))
    (gridPoint m (roundGrid m z.1.2) j) (gridPoint m (roundGrid m z.2) (Fin.cast h (j.natAdd k₁)))
    e (round_small m z.1.2 j) (round_small m z.2 _)
  unfold sqCost
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h₁ i))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h₂ j))).trans ?_)
  simp [e, ← h, Nat.cast_add]
  ring_nf
  rfl

section
variable {k₁ k₂ k m : ℕ}
variable (r₁ : Cube k₁ → Grid m k₁) (r₂ : Cube k₂ → Grid m k₂) (r₃ : Cube k → Grid m k)

noncomputable def pulled (c : Grid m k₁ → Grid m k₂ → Grid m k → ℝ) : (Cube k₁ × Cube k₂) × Cube k → ℝ :=
  (fun z : (Grid m k₁ × Grid m k₂) × Grid m k => c z.1.1 z.1.2 z.2) ∘ Prod.map (Prod.map r₁ r₂) r₃

lemma pulled_meas (c : Grid m k₁ → Grid m k₂ → Grid m k → ℝ)
    (h₁ : Measurable r₁) (h₂ : Measurable r₂) (h₃ : Measurable r₃) : Measurable (pulled r₁ r₂ r₃ c) := by
  unfold pulled
  apply Measurable.comp
  · exact measurable_of_countable _
  · exact (h₁.prodMap h₂).prodMap h₃
end

set_option maxHeartbeats 4000000 in
lemma grid_value {k₁ k₂ k m : ℕ} (μ : Measure (Cube k₁)) (η : Measure (Cube k₂))
    (ξ : Measure (Cube k)) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (c : Grid m k₁ → Grid m k₂ → Grid m k → ℝ) :
    sSup (vertexValues (gridWeights m μ) (gridWeights m η) (gridWeights m ξ) c) =
      game μ η ξ (pulled (roundGrid m) (roundGrid m) (roundGrid m) c) := by
  let g : (Grid m k₁ × Grid m k₂) × Grid m k → ℝ := fun z => c z.1.1 z.1.2 z.2
  have hg : Measurable g := measurable_of_countable _
  have hv := discrete_vertices (gridWeights m μ) (gridWeights m η) (gridWeights m ξ) c
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (grid_total m k₁ μ) (grid_total m k₂ η) (grid_total m k ξ)
  calc
    _ = game (law (gridWeights m μ)) (law (gridWeights m η)) (law (gridWeights m ξ)) g := hv.csSup_eq
    _ = game (μ.map (roundGrid m)) (η.map (roundGrid m)) (ξ.map (roundGrid m)) g := by
      rw [grid_law m k₁ μ, grid_law m k₂ η, grid_law m k ξ]
    _ = _ := (game_map μ η ξ (meas_round m k₁) (meas_round m k₂) (meas_round m k) hg).symm

noncomputable def gridC {k₁ k₂ k : ℕ} (h : k₁+k₂=k) (m : ℕ) : Grid m k₁ → Grid m k₂ → Grid m k → ℝ :=
  fun a b l => sqCost h (gridPoint m a, gridPoint m b) (gridPoint m l)

set_option maxHeartbeats 4000000 in
lemma grid_error {k₁ k₂ k : ℕ} (h : k₁+k₂=k) (m : ℕ)
    (μ : Measure (Cube k₁)) (η : Measure (Cube k₂)) (ξ : Measure (Cube k))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    |sSup (vertexValues (gridWeights m μ) (gridWeights m η) (gridWeights m ξ) (gridC h m)) -
       adversarialCost h μ η ξ| ≤ 4 * (k : ℝ) / ((m+1 : ℕ) : ℝ) := by
  rw [grid_value μ η ξ (gridC h m)]
  let f : (Cube k₁ × Cube k₂) × Cube k → ℝ := fun z => sqCost h z.1 z.2
  let g := pulled (roundGrid m) (roundGrid m) (roundGrid m) (gridC h m)
  let e : ℝ := 4 * (k : ℝ) / ((m+1 : ℕ) : ℝ)
  change |game μ η ξ g - game μ η ξ f| ≤ e
  have hf : Measurable f := sq_meas h
  have hg : Measurable g := pulled_meas _ _ _ _ (meas_round m k₁) (meas_round m k₂) (meas_round m k)
  have hgb (z : (Cube k₁ × Cube k₂) × Cube k) : |g z| ≤ (k : ℝ) :=
    sq_bound h ((gridPoint m (roundGrid m z.1.1), gridPoint m (roundGrid m z.1.2)), gridPoint m (roundGrid m z.2))
  have hfb (z) : |f z| ≤ (k : ℝ) := sq_bound h z
  have hdiff (z) : |f z - g z| ≤ e := sq_round h m z
  have hfg : ∀ z, f z ≤ g z + e := by
    intro z
    linarith only [(abs_le.mp (hdiff z)).2]
  have hgf : ∀ z, g z ≤ f z + e := by
    intro z
    linarith only [(abs_le.mp (hdiff z)).1]
  have he₁ := game_le μ η ξ hf hg hfb hgb hfg
  have he₂ := game_le μ η ξ hg hf hgb hfb hgf
  exact abs_le.mpr ⟨by linarith only [he₁], by linarith only [he₂]⟩

set_option maxHeartbeats 1000000 in
lemma atomic_result {k₁ k₂ k : ℕ} (h : k₁+k₂=k) {n : ℕ} (hn : 0 < n)
    (x₁ : Fin n → Cube k₁) (x₂ : Fin n → Cube k₂) (x₃ : Fin n → Cube k)
    (w₁ w₂ w₃ : stdSimplex ℝ (Fin n)) :
    IsGreatest (vertexValues w₁.val w₂.val w₃.val (fun i j l => sqCost h (x₁ i,x₂ j) (x₃ l)))
      (adversarialCost h (atomicMeasure x₁ w₁) (atomicMeasure x₂ w₂) (atomicMeasure x₃ w₃)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := law_prob w₁.val w₁.2.1 w₁.2.2
  let _ := law_prob w₂.val w₂.2.1 w₂.2.2
  let _ := law_prob w₃.val w₃.2.1 w₃.2.2
  have ha : Measurable x₁ := measurable_of_countable _
  have hb : Measurable x₂ := measurable_of_countable _
  have hc : Measurable x₃ := measurable_of_countable _
  have hv := discrete_vertices w₁.val w₂.val w₃.val (fun i j l => sqCost h (x₁ i,x₂ j) (x₃ l))
    w₁.2.1 w₂.2.1 w₃.2.1 w₁.2.2 w₂.2.2 w₃.2.2
  have he := game_map (law w₁.val) (law w₂.val) (law w₃.val) ha hb hc (sq_meas h)
  rw [law_map _ ha, law_map _ hb, law_map _ hc] at he
  rw [← show _ = adversarialCost h (atomicMeasure x₁ w₁) (atomicMeasure x₂ w₂) (atomicMeasure x₃ w₃) from he]
  exact hv
end OMA.S_mo_353437

open OMA.S_mo_353437

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_353437.main := by
  intro k₁ k₂ k h
  constructor
  · intro μ η ξ
    have hlim : Tendsto (fun m : ℕ => 4 * (k : ℝ) / ((m+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [Nat.cast_add, div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * (k : ℝ))
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N,hN⟩ := hlim ε hε
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have hN' := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact (grid_error h m μ η ξ).trans_lt hN'
  · intro n hn x₁ x₂ x₃ w₁ w₂ w₃
    refine ⟨tp_finite_vertices _ _, ?_, atomic_result h hn x₁ x₂ x₃ w₁ w₂ w₃⟩
    intro P hp
    exact inner_min (extremePoints_subset hp) w₁.2.2 w₃.2.1 w₃.2.2 _
