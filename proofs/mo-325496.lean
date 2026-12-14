/-
SPDX-License-Identifier: Apache-2.0
Formal statement by deepqntm (upstream commit faa8095368a652f77bbe766d6d52b8d6d15ed206).
Proof from @xor2k (PR #193909, commit ddfb51f7f8e750ed360b0b832689ca0409b759a5).
Source: https://github.com/lefttosolve2/open-math-agents/blob/ddfb51f7f8e750ed360b0b832689ca0409b759a5/proofs/mo-325496.lean
Changes: added source attribution and normalized line endings, and resolved Lean linter and deprecation warnings.
-/

import OMAStatements.S_mo_325496
open OMA.S_mo_325496
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

def omBit (b : Bool) : ℝ := if b then 1 else 0
instance : MeasurableSpace Bool := ⊤
instance : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
instance (m : ℕ) : MeasurableSpace (Fin m) := ⊤
instance (m : ℕ) : MeasurableSingletonClass (Fin m) := ⟨fun _ => trivial⟩
instance {A : Type} : MeasurableSpace (Finset A) := ⊤
instance {A : Type} : MeasurableSingletonClass (Finset A) := ⟨fun _ => trivial⟩

noncomputable def omUniform (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] : Measure A :=
  (PMF.uniformOfFintype A).toMeasure

instance (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] :
    IsProbabilityMeasure (omUniform A) := by unfold omUniform; infer_instance

noncomputable def omProd (I A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] : Measure (I → A) :=
  Measure.infinitePi (fun _ => omUniform A)

instance (I A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] :
    IsProbabilityMeasure (omProd I A) := by unfold omProd; infer_instance

lemma omRestr {I J A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (g : J → I) (hg : Function.Injective g) :
    Measure.map (fun x j => x (g j)) (omProd I A) = omProd J A := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => measurable_pi_apply (g j))).mp
      ((iIndepFun_infinitePi (P := fun _ : I => omUniform A) (X := fun _ => id)
        (fun _ => measurable_id)).precomp hg) |>.trans
  congr 1
  funext j
  exact Measure.infinitePi_map_eval _ _

def omGraph (m : ℕ) (c : ℕ → Fin (m+1)) (b : Finset (Fin (m+1)) → Bool)
    (e : Edge 2) : ℝ := omBit (b (e.1.image c))

noncomputable def omSource (m : ℕ) := (omProd ℕ (Fin (m+1))).prod (omProd (Finset (Fin (m+1))) Bool)

lemma omGraph_meas (m : ℕ) :
    Measurable (fun z : (ℕ → Fin (m+1)) × (Finset (Fin (m+1)) → Bool) =>
      omGraph m z.1 z.2) := by
  classical
  apply measurable_pi_lambda _ fun e => ?_
  have hc : Measurable (fun z : (ℕ → Fin (m+1)) × (Finset (Fin (m+1)) → Bool) =>
      e.1.image z.1) := by
    have hr := measurable_pi_lambda _ (fun i : e.1 => (measurable_pi_apply i.1).comp
      (measurable_fst : Measurable (Prod.fst : ((ℕ → Fin (m+1)) × (Finset (Fin (m+1)) → Bool)) → _)))
    let f : (e.1 → Fin (m+1)) → Finset (Fin (m+1)) := fun c => e.1.attach.image c
    convert (measurable_of_finite f).comp hr using 1
    ext z a
    simp [f]
  apply (measurable_of_finite omBit).comp
  intro t ht
  have he : (fun z : (ℕ → Fin (m+1)) × (Finset (Fin (m+1)) → Bool) =>
      z.2 (e.1.image z.1)) ⁻¹' t =
      ⋃ a : Finset (Fin (m+1)), ({z | e.1.image z.1 = a} ∩ {z | z.2 a ∈ t}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, h, ha⟩ => h.symm ▸ ha⟩
  rw [he]
  exact MeasurableSet.iUnion fun a =>
    (hc (measurableSet_singleton a)).inter ((measurable_pi_apply a).comp measurable_snd ht)

noncomputable def omMu (m : ℕ) := Measure.map (fun z => omGraph m z.1 z.2) (omSource m)
noncomputable def omNu := Measure.map (fun x (e : Edge 2) => omBit (x e)) (omProd (Edge 2) Bool)

lemma omRelInject (σ : Equiv.Perm ℕ) : Function.Injective (relabel (k := 2) σ) := by
  intro e f h
  apply Subtype.ext
  exact Finset.map_injective σ.toEmbedding (congrArg Subtype.val h)

lemma omBitMeas : Measurable (fun (x : Edge 2 → Bool) (e : Edge 2) => omBit (x e)) :=
  measurable_pi_lambda _ fun e => (measurable_of_finite omBit).comp (measurable_pi_apply e)

instance (m : ℕ) : IsProbabilityMeasure (omMu m) :=
  ⟨by rw [omMu, Measure.map_apply (omGraph_meas m) MeasurableSet.univ]; simp [omSource]⟩

instance : IsProbabilityMeasure omNu :=
  ⟨by rw [omNu, Measure.map_apply omBitMeas MeasurableSet.univ]; simp⟩

lemma omMuEx (m : ℕ) : Exchangeable (omMu m) := by
  intro σ
  have hm : Measurable (fun (z : Edge 2 → ℝ) (e : Edge 2) => z (relabel σ e)) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply _
  have hp := Measure.map_prod_map (omProd ℕ (Fin (m+1))) (omProd (Finset (Fin (m+1))) Bool)
    (measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)) measurable_id
  rw [omRestr σ σ.injective, Measure.map_id] at hp
  unfold omMu omSource
  conv_rhs => rw [hp]
  rw [Measure.map_map hm (omGraph_meas m)]
  rw [Measure.map_map (omGraph_meas m)
    ((measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)).prodMap measurable_id)]
  congr 1
  ext z e
  change omBit (z.2 ((e.1.map σ.toEmbedding).image z.1)) =
    omBit (z.2 (e.1.image (fun i => z.1 (σ i))))
  apply congrArg (fun s => omBit (z.2 s))
  ext a
  simp [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hja⟩
    exact ⟨σ.symm j, hj, by simpa⟩
  · rintro ⟨j, hj, hja⟩
    exact ⟨σ j, by simpa, hja⟩

lemma omNuEx : Exchangeable omNu := by
  intro σ
  unfold omNu
  conv_rhs => rw [← omRestr (relabel σ) (omRelInject σ)]
  rw [Measure.map_map (measurable_pi_lambda _ fun e => measurable_pi_apply (relabel σ e))
    omBitMeas, Measure.map_map omBitMeas
      (measurable_pi_lambda _ fun e => measurable_pi_apply (relabel σ e))]
  rfl

lemma omSingleton {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (a : A) :
    (omUniform A).real {a} = (Fintype.card A : ℝ)⁻¹ := by
  rw [omUniform, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]; simp

lemma omPair {I A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {i j : I} (h : i ≠ j) :
    Measure.map (fun x : I → A => (x i, x j)) (omProd I A) =
      (omUniform A).prod (omUniform A) := by
  have hi := iIndepFun_infinitePi (P := fun _ : I => omUniform A)
    (X := fun _ => id) (fun _ => measurable_id)
  have he := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp (hi.indepFun h)
  simpa only [omProd, id_eq, Measure.infinitePi_map_eval] using he

lemma omCollision {m i j : ℕ} (h : i ≠ j) :
    (omProd ℕ (Fin (m+1))).real {c | c i = c j} ≤ ((m : ℝ)+1)⁻¹ := by
  classical
  have he : {c : ℕ → Fin (m+1) | c i = c j} =
      ⋃ a : Fin (m+1), (fun c : ℕ → Fin (m+1) => (c i, c j)) ⁻¹'
        ({a} ×ˢ {a}) := by ext c; simp; aesop
  rw [he]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hterm (a : Fin (m+1)) :
      (omProd ℕ (Fin (m+1))).real ((fun c => (c i,c j)) ⁻¹' ({a} ×ˢ {a})) =
        (((m : ℝ)+1)⁻¹)^2 := by
    rw [measureReal_def, ← Measure.map_apply ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)) ((measurableSet_singleton a).prod (measurableSet_singleton a)),
      omPair h, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, omSingleton]
    simp [pow_two]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp; norm_num

lemma omFDC : FiniteDimensionalConvergence omMu omNu := by
  classical
  intro F f
  let V := F.biUnion (fun e => e.1)
  let q := ∫ x, f (fun e : F => x e) ∂omNu
  let g (m : ℕ) (c : ℕ → Fin (m+1)) :=
    ∫ b, f (fun e : F => omGraph m c b e) ∂omProd (Finset (Fin (m+1))) Bool
  have hf : Continuous (fun x : Edge 2 → ℝ => f (fun e : F => x e)) :=
    f.continuous.comp (continuous_pi fun e => continuous_apply e.1)
  have hfg m : Measurable (fun z : (ℕ → Fin (m+1)) × (Finset (Fin (m+1)) → Bool) => f (fun e : F => omGraph m z.1 z.2 e)) :=
    hf.measurable.comp (omGraph_meas m)
  have hq : ‖q‖ ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := omNu) (ae_of_all _ fun x => f.norm_coe_le_norm (fun e : F => x e))
  have hg m c : ‖g m c‖ ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := omProd (Finset (Fin (m+1))) Bool)
      (ae_of_all _ fun b => f.norm_coe_le_norm (fun e : F => omGraph m c b e))
  have hgood m (c : ℕ → Fin (m+1)) (hc : Set.InjOn c ↑V) : g m c = q := by
    have hi : Function.Injective (fun e : F => e.1.1.image c) := by
      intro a b hab
      change a.1.1.image c = b.1.1.image c at hab
      apply Subtype.ext
      apply Subtype.ext
      ext i
      have hm (e : F) (x : ℕ) (hx : x ∈ e.1.1) : x ∈ V :=
        Finset.mem_biUnion.mpr ⟨e, e.2, hx⟩
      constructor
      · intro ha
        obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp (hab ▸ Finset.mem_image_of_mem c ha)
        simpa [hc (hm b j hj) (hm a i ha) hij] using hj
      · intro hb
        obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp (hab.symm ▸ Finset.mem_image_of_mem c hb)
        simpa [hc (hm a j hj) (hm b i hb) hij] using hj
    have hm : Measurable (fun b : F → Bool => f (fun e => omBit (b e))) :=
      f.continuous.measurable.comp (measurable_pi_lambda _ fun e =>
        (measurable_of_finite omBit).comp (measurable_pi_apply e))
    have h1 := integral_map (μ := omProd (Finset (Fin (m+1))) Bool)
      (measurable_pi_lambda _ fun e : F => measurable_pi_apply (e.1.1.image c)).aemeasurable
      hm.aestronglyMeasurable
    have h2 := integral_map (μ := omProd (Edge 2) Bool)
      (measurable_pi_lambda _ fun e : F => measurable_pi_apply e.1).aemeasurable
      hm.aestronglyMeasurable
    rw [omRestr _ hi] at h1
    rw [omRestr _ Subtype.val_injective] at h2
    exact h1.symm.trans (h2.trans (integral_map omBitMeas.aemeasurable
      hf.measurable.aestronglyMeasurable).symm)
  have hrepr m : (∫ x, f (fun e : F => x e) ∂omMu m) =
      ∫ c, g m c ∂omProd ℕ (Fin (m+1)) := by
    rw [omMu, integral_map (omGraph_meas m).aemeasurable hf.measurable.aestronglyMeasurable]
    apply integral_prod
    exact Integrable.of_bound (hfg m).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z => f.norm_coe_le_norm _)
  have hbound m : ‖(∫ x, f (fun e : F => x e) ∂omMu m) - q‖ ≤
      (2 * ‖f‖ * (Fintype.card (V × V) : ℝ)) * ((m : ℝ)+1)⁻¹ := by
    let B : (V × V) → Set (ℕ → Fin (m+1)) := fun p =>
      {c | p.1.1 ≠ p.2.1 ∧ c p.1.1 = c p.2.1}
    let D := ⋃ p, B p
    have hgB (p : V × V) (hp : p.1.1 ≠ p.2.1) :
        B p = {c | c p.1.1 = c p.2.1} := by
      ext c
      exact and_iff_right hp
    have hbB (p : V × V) (hp : p.1.1 = p.2.1) : B p = ∅ := by
      ext c
      exact ⟨fun h => h.1 hp, fun h => h.elim⟩
    have hD : MeasurableSet D := MeasurableSet.iUnion fun p => by
      by_cases hp : p.1.1 = p.2.1
      · rw [hbB p hp]; exact MeasurableSet.empty
      · rw [hgB p hp]
        exact measurableSet_eq_fun (measurable_pi_apply p.1.1)
          (measurable_pi_apply p.2.1 : Measurable (fun c : ℕ → Fin (m+1) => c p.2.1))
    have hDb : (omProd ℕ (Fin (m+1))).real D ≤
        (Fintype.card (V × V) : ℝ) * ((m : ℝ)+1)⁻¹ := by
      refine (measureReal_iUnion_fintype_le B).trans ?_
      calc
        _ ≤ ∑ _p : V × V, ((m : ℝ)+1)⁻¹ := by
          apply Finset.sum_le_sum
          intro p _
          by_cases hp : p.1.1 = p.2.1
          · rw [hbB p hp, measureReal_empty]; positivity
          · rw [hgB p hp]; exact omCollision (m := m) hp
        _ = _ := by simp
    have hgi : Integrable (g m) (omProd ℕ (Fin (m+1))) := by
      apply Integrable.of_bound _ ‖f‖ (ae_of_all _ (hg m))
      exact (hfg m).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    rw [hrepr, ← show (∫ _c, q ∂omProd ℕ (Fin (m+1))) = q by simp, ← integral_sub hgi (integrable_const q)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : (∫ c, ‖g m c - q‖ ∂omProd ℕ (Fin (m+1))) ≤
        ∫ c, D.indicator (fun _ => 2 * ‖f‖) c ∂omProd ℕ (Fin (m+1)) := by
      apply integral_mono_ae (hgi.sub (integrable_const q)).norm
        ((integrable_const _).indicator hD)
      filter_upwards with c
      change ‖g m c - q‖ ≤ _
      by_cases hc : c ∈ D
      · rw [Set.indicator_of_mem hc]
        linarith [norm_sub_le (g m c) q, hg m c, hq]
      · rw [Set.indicator_of_notMem hc, hgood m c]
        · simp
        · intro i hi j hj hij
          by_contra hn
          exact hc (Set.mem_iUnion.mpr ⟨(⟨i,hi⟩,⟨j,hj⟩), hn,hij⟩)
    rw [integral_indicator_const _ hD, smul_eq_mul] at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_right hDb (by positivity)).trans_eq ?_)
    ring
  change Tendsto _ atTop (𝓝 q)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have ht : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa using ((tendsto_inv_atTop_zero.comp ht).const_mul
    (2 * ‖f‖ * (Fintype.card (V × V) : ℝ)))

def omEdge (i j : ℕ) : Edge 2 :=
  ⟨{2*i, 2*j+1}, by have h : 2*i ≠ 2*j+1 := by omega
                    simp [h]⟩

lemma omEdge_inj {i j a b : ℕ} (h : omEdge i j = omEdge a b) : i = a ∧ j = b := by
  have he := congrArg Subtype.val h
  have hi : 2*i ∈ (omEdge a b).1 := he ▸ (by simp [omEdge])
  have hj : 2*j+1 ∈ (omEdge a b).1 := he ▸ (by simp [omEdge])
  simp [omEdge] at hi hj
  omega

noncomputable def omDist (a b : ℝ) : ℝ := min 1 |a-b|

lemma omDist_nonneg (a b : ℝ) : 0 ≤ omDist a b := by unfold omDist; positivity

lemma omDist_le (a b : ℝ) : omDist a b ≤ 1 := min_le_left _ _

lemma omDist_symm (a b : ℝ) : omDist a b = omDist b a := by
  unfold omDist
  rw [abs_sub_comm]

lemma omDist_tri (a b c : ℝ) : omDist a c ≤ omDist a b + omDist b c := by
  unfold omDist
  by_cases h : |a-b| ≤ 1
  · rw [min_eq_right h]
    by_cases h' : |b-c| ≤ 1
    · rw [min_eq_right h']
      exact (min_le_right _ _).trans (abs_sub_le a b c)
    · linarith [min_le_left (1 : ℝ) |a-c|, abs_nonneg (a-b),
        (min_eq_left (le_of_not_ge h') : min (1 : ℝ) |b-c| = 1)]
  · have hh : min (1 : ℝ) |a-b| = 1 := min_eq_left (le_of_not_ge h)
    rw [hh]
    have hn : 0 ≤ min (1 : ℝ) |b-c| := by positivity
    linarith [min_le_left (1 : ℝ) |a-c|]

lemma omDist_cont : Continuous (fun p : ℝ × ℝ => omDist p.1 p.2) :=
  continuous_const.min (continuous_fst.sub continuous_snd).abs

noncomputable def omAvg (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f j

lemma omAvg_meas {A : Type} [MeasurableSpace A] (f : ℕ → A → ℝ)
    (hf : ∀ j, Measurable (f j)) (N : ℕ) :
    Measurable (fun x => omAvg (fun j => f j x) N) :=
  measurable_const.mul (Finset.measurable_sum _ fun j _ => hf j)

lemma omDiscrepLaw :
    (∫ p : Bool × Bool, omDist (omBit p.1) (omBit p.2) ∂
      (omUniform Bool).prod (omUniform Bool)) = 1/2 := by
  have hi : Integrable (fun p : Bool × Bool => omDist (omBit p.1) (omBit p.2))
      ((omUniform Bool).prod (omUniform Bool)) := by
    apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (omDist_nonneg _ _)]
      exact omDist_le _ _
  rw [integral_fintype hi]
  have hw (p : Bool × Bool) : ((omUniform Bool).prod (omUniform Bool)).real {p} = 1/4 := by
    have he : ({p} : Set (Bool × Bool)) = {p.1} ×ˢ {p.2} := by ext q; simp [Prod.ext_iff]
    rw [he, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, omSingleton, omSingleton]
    norm_num
  simp_rw [hw, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  norm_num [Fintype.sum_bool, omDist, omBit]

lemma omLimitRows (i l : ℕ) (hil : i ≠ l) :
    ∀ᵐ y ∂omNu, Tendsto
      (omAvg (fun j => omDist (y (omEdge i j)) (y (omEdge l j)))) atTop (𝓝 (1/2)) := by
  classical
  let X (j : ℕ) (y : Edge 2 → Bool) := omDist (omBit (y (omEdge i j))) (omBit (y (omEdge l j)))
  have hM (j : ℕ) : Measurable (X j) := by
    let f : (Edge 2 → Bool) → Bool × Bool := fun y => (y (omEdge i j), y (omEdge l j))
    let g : Bool × Bool → ℝ := fun p => omDist (omBit p.1) (omBit p.2)
    have hf : Measurable f := (measurable_pi_apply (omEdge i j)).prodMk (measurable_pi_apply (omEdge l j))
    exact (measurable_of_finite g).comp hf
  have hMap (j : ℕ) :
      Measure.map (X j) (omProd (Edge 2) Bool) =
      Measure.map (fun p : Bool × Bool => omDist (omBit p.1) (omBit p.2))
        ((omUniform Bool).prod (omUniform Bool)) := by
    let f : (Edge 2 → Bool) → Bool × Bool := fun y => (y (omEdge i j), y (omEdge l j))
    let g : Bool × Bool → ℝ := fun p => omDist (omBit p.1) (omBit p.2)
    have hf : Measurable f := (measurable_pi_apply (omEdge i j)).prodMk (measurable_pi_apply (omEdge l j))
    change Measure.map (g ∘ f) _ = Measure.map g _
    rw [← Measure.map_map (measurable_of_finite g) hf]
    congr 1
    exact omPair (fun h => hil (omEdge_inj h).1)
  have hI : Integrable (X 0) (omProd (Edge 2) Bool) :=
    Integrable.of_bound (hM 0).aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (omDist_nonneg _ _)]
      exact omDist_le _ _)
  have hP : Pairwise (Function.onFun (fun f g => f ⟂ᵢ[omProd (Edge 2) Bool] g) X) := by
    intro a b hab
    let S (j : ℕ) : Finset (Edge 2) := {omEdge i j, omEdge l j}
    have hd : Disjoint (S a) (S b) := by
      apply Finset.disjoint_left.mpr
      intro e ha hb
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        exact hab (omEdge_inj (ha.symm.trans hb)).2
    let g (j : ℕ) (y : S j → Bool) :=
      omDist (omBit (y ⟨omEdge i j, by simp [S]⟩)) (omBit (y ⟨omEdge l j, by simp [S]⟩))
    exact (iIndepFun.indepFun_finset (S a) (S b) hd
      (iIndepFun_infinitePi (P := fun _ : Edge 2 => omUniform Bool) (X := fun _ => id)
        (fun _ => measurable_id)) (fun e => measurable_pi_apply e)).comp
        (measurable_of_finite (g a)) (measurable_of_finite (g b))
  have hE : (∫ y, X 0 y ∂omProd (Edge 2) Bool) = 1/2 := by
    let g : Bool × Bool → ℝ := fun p => omDist (omBit p.1) (omBit p.2)
    calc
      _ = ∫ t : ℝ, t ∂Measure.map (X 0) (omProd (Edge 2) Bool) :=
        (integral_map (hM 0).aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable).symm
      _ = ∫ t : ℝ, t ∂Measure.map g ((omUniform Bool).prod (omUniform Bool)) := by rw [hMap]
      _ = ∫ p, g p ∂(omUniform Bool).prod (omUniform Bool) :=
        integral_map (measurable_of_finite g).aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
      _ = _ := omDiscrepLaw
  apply (ae_map_iff omBitMeas.aemeasurable
    (measurableSet_tendsto (𝓝 (1/2 : ℝ)) (fun N => omAvg_meas _
      (fun j => omDist_cont.measurable.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))) N))).2
  have ht := strong_law_ae X hI hP (fun j => ⟨(hM j).aemeasurable, (hM 0).aemeasurable,
    (hMap j).trans (hMap 0).symm⟩)
  simpa only [hE, omAvg, smul_eq_mul, X, Function.comp_apply] using ht

lemma omMeasAll {A : Type} [MeasurableSpace A] {I : Type} [Countable I]
    (p : I → A → Prop) (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∀ i, p i a} := by
  convert MeasurableSet.iInter h using 1
  ext a
  simp

lemma omMeasExists {A : Type} [MeasurableSpace A] {I : Type} [Countable I]
    (p : I → A → Prop) (h : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | ∃ i, p i a} := by
  convert MeasurableSet.iUnion h using 1
  ext a
  simp

def omRows (m : ℕ) (x : Edge 2 → ℝ) : Prop :=
  ∃ c : Fin (2*(m+1)) → Fin (m+1),
    ∀ i l, c i = c l → ∀ j, x (omEdge i j) = x (omEdge l j)

lemma omRows_ae (m : ℕ) : ∀ᵐ x ∂omMu m, omRows m x := by
  have hm : MeasurableSet {x | omRows m x} := by
    unfold omRows
    apply omMeasExists
    intro c
    apply omMeasAll
    intro i
    apply omMeasAll
    intro l
    by_cases h : c i = c l
    · simp only [h, true_implies]
      exact omMeasAll _ fun j => measurableSet_eq_fun
        (measurable_pi_apply (omEdge i j)) (measurable_pi_apply (omEdge l j))
    · simp [h]
  apply (ae_map_iff (omGraph_meas m).aemeasurable hm).2
  exact ae_of_all _ fun z => ⟨fun i => z.1 (2*i.val), fun i l h j => by
    simp [omGraph, omEdge, h]⟩

abbrev omW := (ℕ → Edge 2 → ℝ) × (Edge 2 → ℝ)

def omJoint (m : ℕ) (w : omW) (e : Edge 2) : ℝ × ℝ :=
  (w.1 m e, w.2 e)

lemma omJoint_meas (m : ℕ) : Measurable (omJoint m) :=
  measurable_pi_lambda _ fun e =>
    ((measurable_pi_apply e).comp ((measurable_pi_apply m).comp measurable_fst)).prodMk
      ((measurable_pi_apply e).comp measurable_snd)

noncomputable def omCost (m : ℕ) (e : Edge 2) (w : omW) : ℝ :=
  omDist (w.1 m e) (w.2 e)

lemma omCost_meas (m : ℕ) (e : Edge 2) : Measurable (omCost m e) :=
  omDist_cont.measurable.comp ((measurable_pi_apply e).comp (omJoint_meas m))

lemma omCost_integrable (ρ : Measure omW) [IsFiniteMeasure ρ] (m : ℕ) (e : Edge 2) :
    Integrable (omCost m e) ρ := by
  apply Integrable.of_bound (omCost_meas m e).aestronglyMeasurable 1
  exact ae_of_all _ fun w => by
    rw [omCost, Real.norm_eq_abs, abs_of_nonneg (omDist_nonneg _ _)]
    exact omDist_le _ _

lemma omEdge_perm (i j : ℕ) : ∃ σ : Equiv.Perm ℕ, relabel σ (omEdge i j) = omEdge 0 0 := by
  let σ := (Equiv.swap (2*i) 0).trans (Equiv.swap (2*j+1) 1)
  have he : σ (2*i) = 0 := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne (show 0 ≠ 2*j+1 by omega) (by omega : 0 ≠ 1)]
  have ho : σ (2*j+1) = 1 := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne (show 2*j+1 ≠ 2*i by omega) (by omega : 2*j+1 ≠ 0)]
  refine ⟨σ, Subtype.ext ?_⟩
  simp [relabel, omEdge, he, ho, Finset.map_insert]

lemma omCost_same (ρ : Measure omW) (m i j : ℕ)
    (hx : Exchangeable (Measure.map (omJoint m) ρ)) :
    (∫ w, omCost m (omEdge i j) w ∂ρ) = ∫ w, omCost m (omEdge 0 0) w ∂ρ := by
  obtain ⟨σ, hσ⟩ := omEdge_perm i j
  let R (x : Edge 2 → ℝ × ℝ) (e : Edge 2) := x (relabel σ e)
  have hR : Measurable R := measurable_pi_lambda _ fun e => measurable_pi_apply _
  let f (e : Edge 2) (x : Edge 2 → ℝ × ℝ) := omDist (x e).1 (x e).2
  have hf (e : Edge 2) : Measurable (f e) := omDist_cont.measurable.comp (measurable_pi_apply e)
  have h (e : Edge 2) : (∫ w, omCost m e w ∂ρ) = ∫ x, f e x ∂Measure.map (omJoint m) ρ :=
    (integral_map (omJoint_meas m).aemeasurable (hf e).aestronglyMeasurable).symm
  rw [h, h]
  calc
    _ = ∫ x, f (omEdge i j) x ∂Measure.map R (Measure.map (omJoint m) ρ) := by
      rw [show Measure.map R (Measure.map (omJoint m) ρ) = _ from hx σ]
    _ = _ := by
      rw [integral_map hR.aemeasurable (hf _).aestronglyMeasurable]
      simp [R, f, hσ]

lemma omRowBound (m N : ℕ) (x y : Edge 2 → ℝ)
    (hx : omRows m x)
    (hy : ∀ i l : Fin (2*(m+1)), i ≠ l →
      1/3 < omAvg (fun j => omDist (y (omEdge i j)) (y (omEdge l j))) N) :
    ((m : ℝ)+1)/6 ≤
      ∑ i : Fin (2*(m+1)), omAvg (fun j => omDist (x (omEdge i j)) (y (omEdge i j))) N := by
  classical
  obtain ⟨c, hc⟩ := hx
  let d (i : Fin (2*(m+1))) := omAvg (fun j => omDist (x (omEdge i j)) (y (omEdge i j))) N
  let G := Finset.univ.filter (fun i => d i < 1/6)
  let B := Finset.univ.filter (fun i => ¬ d i < 1/6)
  have hinj : Set.InjOn c ↑G := by
    intro i hi l hl h
    by_contra hn
    have hle : omAvg (fun j => omDist (y (omEdge i j)) (y (omEdge l j))) N ≤ d i + d l := by
      simp only [d, omAvg]
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      have ht := omDist_tri (y (omEdge i j)) (x (omEdge i j)) (y (omEdge l j))
      simpa only [omDist_symm (y (omEdge i j)) (x (omEdge i j)), ← hc i l h j] using ht
    have hi' : d i < 1/6 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hl' : d l < 1/6 := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
    linarith [hy i l hn]
  have hg : G.card ≤ m+1 := by
    simpa using (Finset.card_le_card_of_injOn c
      (s := G) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj)
  have hcard : G.card + B.card = 2*(m+1) := by
    simpa [G, B] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2*(m+1))))) (fun i => d i < 1/6)
  have hb : (m : ℝ)+1 ≤ (B.card : ℝ) := by
    have hh : m+1 ≤ B.card := by omega
    exact_mod_cast hh
  change _ ≤ ∑ i, d i
  calc
    _ ≤ (B.card : ℝ) / 6 := by linarith
    _ = ∑ _i ∈ B, (1/6 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ i ∈ B, d i := Finset.sum_le_sum fun i hi => le_of_not_gt (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, d i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
      unfold d omAvg
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => omDist_nonneg _ _)

lemma omLower (ρ : Measure omW) [IsProbabilityMeasure ρ] (m : ℕ)
    (hm : Measure.map (fun w : omW => w.1 m) ρ = omMu m)
    (hν : Measure.map Prod.snd ρ = omNu)
    (hx : Exchangeable (Measure.map (omJoint m) ρ)) :
    1/12 ≤ ∫ w, omCost m (omEdge 0 0) w ∂ρ := by
  classical
  let I := Fin (2*(m+1))
  let D (i : I) (N : ℕ) (w : omW) := omAvg (fun j => omCost m (omEdge i j) w) N
  let G (N : ℕ) : Set omW := {w | ∀ i l : I, i ≠ l →
    1/3 < omAvg (fun j => omDist (w.2 (omEdge i j)) (w.2 (omEdge l j))) N}
  let C : ℝ := ((m : ℝ)+1)/6
  have hG N : MeasurableSet (G N) := by
    dsimp only [G]
    apply omMeasAll
    intro i
    apply omMeasAll
    intro l
    let f (w : omW) := omAvg (fun j => omDist (w.2 (omEdge i j)) (w.2 (omEdge l j))) N
    change MeasurableSet {w : omW | i ≠ l → 1/3 < f w}
    by_cases h : i ≠ l
    · have he : {w : omW | i ≠ l → 1/3 < f w} = {w : omW | 1/3 < f w} :=
        Set.ext fun w => ⟨fun hw => hw h, fun hw _ => hw⟩
      rw [he]
      apply measurableSet_lt measurable_const
      apply omAvg_meas
      intro j
      let g (w : omW) := (w.2 (omEdge i j), w.2 (omEdge l j))
      have hg : Measurable g :=
        ((measurable_pi_apply (omEdge i j)).comp measurable_snd).prodMk
          ((measurable_pi_apply (omEdge l j)).comp measurable_snd)
      exact omDist_cont.measurable.comp hg
    · simp [h]
  have hA : ∀ᵐ w ∂ρ, omRows m (w.1 m) := by
    have hf : Measurable (fun w : omW => w.1 m) := (measurable_pi_apply m).comp measurable_fst
    apply ae_of_ae_map hf.aemeasurable
    rw [hm]
    exact omRows_ae m
  let P (y : Edge 2 → ℝ) := ∀ i l : I, i ≠ l →
    Tendsto (omAvg (fun j => omDist (y (omEdge i j)) (y (omEdge l j)))) atTop (𝓝 (1/2))
  have hY₀ : ∀ᵐ y ∂omNu, P y := by
    unfold P
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun l => ?_
    by_cases h : i = l
    · exact ae_of_all _ fun _ h' => (h' h).elim
    · filter_upwards [omLimitRows i l (fun e => h (Fin.ext e))] with y hy _
      exact hy
  have hY : ∀ᵐ w ∂ρ, P w.2 := by
    apply ae_of_ae_map (f := (Prod.snd : omW → Edge 2 → ℝ)) (p := P) measurable_snd.aemeasurable
    rwa [hν]
  let H (N : ℕ) : omW → ℝ := (G N).indicator (fun _ => C)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hHm N : Measurable (H N) := measurable_const.indicator (hG N)
  have hHb N : ∀ᵐ w ∂ρ, ‖H N w‖ ≤ C := ae_of_all _ fun w => by
    by_cases hh : w ∈ G N <;> simp [H, hh, Real.norm_eq_abs, abs_of_nonneg hC, hC]
  have hT : Tendsto (fun N => ∫ w, H N w ∂ρ) atTop (𝓝 C) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := ρ) (f := fun _ => C) (fun _ => C)
      (fun N => (hHm N).aestronglyMeasurable) (integrable_const _) hHb (by
        filter_upwards [hY] with w hw
        apply tendsto_const_nhds.congr'
        have hh : ∀ᶠ N in atTop, ∀ i l : I, i ≠ l →
            1/3 < omAvg (fun j => omDist (w.2 (omEdge i j)) (w.2 (omEdge l j))) N := by
          refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun l => ?_
          by_cases h : i ≠ l
          · filter_upwards [(hw i l h).eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/3 < 1/2))] with N hN _
            exact hN
          · exact Eventually.of_forall fun _ h' => (h h').elim
        filter_upwards [hh] with N hN
        exact (Set.indicator_of_mem (show w ∈ G N from hN) (fun _ => C)).symm)
    simpa using ht
  have hDi (i : I) N : Integrable (D i N) ρ := by
    apply Integrable.const_mul
    exact integrable_finsetSum _ fun j _ => omCost_integrable ρ m (omEdge i j)
  let q := ∫ w, omCost m (omEdge 0 0) w ∂ρ
  have hEq (i : I) (N : ℕ) (hN : 0 < N) : (∫ w, D i N w ∂ρ) = q := by
    simp only [D, omAvg]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => omCost_integrable ρ m (omEdge i j))]
    simp_rw [omCost_same ρ m i _ hx]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn : (N : ℝ) ≠ 0 := by positivity
    field_simp
    rfl
  have hle : C ≤ (2*((m : ℝ)+1))*q := by
    apply le_of_tendsto hT
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    calc
      _ ≤ ∫ w, ∑ i : I, D i N w ∂ρ := by
        apply integral_mono_ae
          ((integrable_const _).indicator (hG N))
          (integrable_finsetSum _ fun i _ => hDi i N)
        filter_upwards [hA] with w hw
        by_cases hg : w ∈ G N
        · rw [Set.indicator_of_mem hg]
          exact omRowBound m N (w.1 m) w.2 hw hg
        · rw [Set.indicator_of_notMem hg]
          apply Finset.sum_nonneg
          intro i _
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => omDist_nonneg _ _)
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => hDi i N)]
        simp_rw [hEq _ N hN]
        simp [I]
  change 1/12 ≤ q
  have hp : 0 < 2*((m : ℝ)+1) := by positivity
  by_contra hn
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp
  have he : (2*((m : ℝ)+1))*(1/12 : ℝ) = C := by dsimp [C]; ring
  rw [he] at hh
  exact (not_lt_of_ge hle) hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325496.main) := by
  intro h
  obtain ⟨ρ, hρ, hν, hμ, ht⟩ := h 2 (by decide) omMu omNu
    (fun m => ⟨inferInstance, omMuEx m⟩) inferInstance omNuEx omFDC
  let : IsProbabilityMeasure ρ := hρ
  have hlow m : 1/12 ≤ ∫ w, omCost m (omEdge 0 0) w ∂ρ :=
    omLower ρ m (hμ m).1 hν (hμ m).2
  have hz : Tendsto (fun m => ∫ w, omCost m (omEdge 0 0) w ∂ρ) atTop (𝓝 0) := by
    have hz' := tendsto_integral_of_dominated_convergence (μ := ρ) (f := fun _ => (0 : ℝ)) (fun _ => 1)
      (fun m => (omCost_meas m _).aestronglyMeasurable) (integrable_const _) (fun m =>
        ae_of_all _ fun w => by
          rw [omCost, Real.norm_eq_abs, abs_of_nonneg (omDist_nonneg _ _)]
          exact omDist_le _ _) (by
        filter_upwards [ht] with w hw
        have hh := omDist_cont.continuousAt.tendsto.comp
          ((hw (omEdge 0 0)).prodMk_nhds (tendsto_const_nhds (x := w.2 (omEdge 0 0))))
        have he : omDist (w.2 (omEdge 0 0)) (w.2 (omEdge 0 0)) = 0 := by simp [omDist]
        change Tendsto _ _ (𝓝 (omDist (w.2 (omEdge 0 0)) (w.2 (omEdge 0 0)))) at hh
        rw [he] at hh
        exact hh)
    simpa using hz'
  have hf : (1:ℝ)/12 ≤ 0 := ge_of_tendsto hz (Eventually.of_forall hlow)
  norm_num at hf
