import OMAStatements.S_mo_238684

open OMA.S_mo_238684
open scoped TensorProduct Topology
open Filter

noncomputable section

namespace OMA.DyadicCounterexample

private def standard : HilbertBasis ℕ ℂ Space :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ Space)

private theorem basis_ext {ι : Type} (b : HilbertBasis ι ℂ Space)
    {u v : Space ≃ₗᵢ[ℂ] Space} (h : ∀ i, u (b i) = v (b i)) : u = v := by
  apply LinearIsometryEquiv.ext
  intro x
  apply HasSum.unique (u.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (b.hasSum_repr x))
  have hv := v.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (b.hasSum_repr x)
  simpa [Function.comp_def, h] using hv

private theorem basis_of_vectors {ι : Type} (v : ι → Space) (hv : Orthonormal ℂ v)
    (hd : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) :
    ∃ b : HilbertBasis ι ℂ Space, (b : ι → Space) = v :=
  ⟨HilbertBasis.mk hv hd.ge, HilbertBasis.coe_mk _ _⟩

private def reindex {ι κ : Type} (b : HilbertBasis ι ℂ Space) (e : κ ≃ ι) :
    HilbertBasis κ ℂ Space :=
  HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, b.dense_span])

@[simp] private theorem reindex_apply {ι κ : Type} (b : HilbertBasis ι ℂ Space)
    (e : κ ≃ ι) (i : κ) : reindex b e i = b (e i) := by
  exact congrFun (HilbertBasis.coe_mk _ _) i

private def permute {ι : Type} (b : HilbertBasis ι ℂ Space) (p : Equiv.Perm ι) :
    Space ≃ₗᵢ[ℂ] Space :=
  b.repr.trans (reindex b p).repr.symm

@[simp] private theorem permute_apply {ι : Type} (b : HilbertBasis ι ℂ Space)
    (p : Equiv.Perm ι) (i : ι) : permute b p (b i) = b (p i) := by
  classical
  simp [permute, b.repr_self]

private def regular {G : Type} [Group G] (b : HilbertBasis (G × ℕ) ℂ Space) :
    G →* (Space ≃ₗᵢ[ℂ] Space) where
  toFun g := permute b (Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl ℕ))
  map_one' := by
    apply basis_ext b
    intro i
    simp
  map_mul' x y := by
    apply basis_ext b
    rintro ⟨g, k⟩
    simp [mul_assoc]

@[simp] private theorem regular_apply {G : Type} [Group G] (b : HilbertBasis (G × ℕ) ℂ Space)
    (g h : G) (k : ℕ) : regular b g (b (h, k)) = b (g * h, k) := by
  simp [regular]

private def blockProd (n : ℕ) : (Stage n × Equiv.Perm Bool) →* Stage (n + 1) where
  toFun g := (Fin.succFunEquiv Bool n).symm.permCongr (Equiv.prodCongr g.1 g.2)
  map_one' := by
    apply Equiv.ext
    exact (Fin.succFunEquiv Bool n).symm_apply_apply
  map_mul' x y := by ext w; simp

private theorem blockProd_injective (n : ℕ) : Function.Injective (blockProd n) := by
  intro x y h
  have hp : Equiv.prodCongr x.1 x.2 = Equiv.prodCongr y.1 y.2 :=
    (Fin.succFunEquiv Bool n).symm.permCongr.injective h
  apply Prod.ext
  · apply Equiv.ext
    intro w
    exact congrArg Prod.fst (Equiv.congr_fun hp (w, false))
  · ext k
    exact congrArg Prod.snd (Equiv.congr_fun hp ((fun _ => false), k))

private def flipBit : Equiv.Perm Bool := Equiv.swap false true
private def tailFlip (n : ℕ) : Stage (n + 1) := blockProd n (1, flipBit)

private theorem inclusion_eq (n : ℕ) (g : Stage n) : inclusion n g = blockProd n (g, 1) := rfl

private abbrev BitCoset (n : ℕ) := Stage (n + 1) ⧸ (blockProd n).range

private def rightCoords (n : ℕ) :
    ((Stage n × Equiv.Perm Bool) × BitCoset n) ≃ Stage (n + 1) :=
  Equiv.ofBijective (fun x => blockProd n x.1 * (Quotient.out x.2)⁻¹) (by
    let J := (blockProd n).range
    have hclass (w : Stage n × Equiv.Perm Bool) (q : BitCoset n) :
        (QuotientGroup.mk ((blockProd n w * (Quotient.out q)⁻¹)⁻¹) : BitCoset n) = q := by
      rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (J.inv_mem ⟨w, rfl⟩)]
      exact Quotient.out_eq q
    constructor
    · rintro ⟨u, q⟩ ⟨v, r⟩ h
      have hqr : q = r := (hclass u q).symm.trans
        ((congrArg (fun z : Stage (n + 1) => (QuotientGroup.mk z⁻¹ : BitCoset n)) h).trans
          (hclass v r))
      subst r
      exact Prod.ext (blockProd_injective n (mul_right_cancel h)) rfl
    · intro x
      let q : BitCoset n := QuotientGroup.mk x⁻¹
      have hmem : (Quotient.out q)⁻¹ * x⁻¹ ∈ J :=
        QuotientGroup.eq.mp (Quotient.out_eq q)
      have hx : x * Quotient.out q ∈ J := by simpa [mul_inv_rev] using J.inv_mem hmem
      obtain ⟨u, hu⟩ := hx
      exact ⟨(u, q), by simp [hu]⟩)

private theorem rightCoords_apply (n : ℕ) (u : Stage n × Equiv.Perm Bool) (q : BitCoset n) :
    rightCoords n (u, q) = blockProd n u * (Quotient.out q)⁻¹ := rfl

private theorem rightCoords_mul (n : ℕ) (u v : Stage n × Equiv.Perm Bool) (q : BitCoset n) :
    blockProd n u * rightCoords n (v, q) = rightCoords n (u * v, q) := by
  simp [rightCoords_apply, mul_assoc]

private def scale : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

private theorem scale_square : scale * scale * 2 = 1 := by
  have h : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 2) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    norm_num at h
  unfold scale
  field_simp
  exact (pow_two _).trans h |>.symm

private theorem conj_scale : star scale = scale := by
  simp [scale]

private def rotated {ι : Type} (b : HilbertBasis (ι × Bool) ℂ Space) (i : ι × Bool) :
    Space :=
  scale • (b (i.1, false) + if i.2 then -b (i.1, true) else b (i.1, true))

private theorem rotated_orthonormal {ι : Type} (b : HilbertBasis (ι × Bool) ℂ Space) :
    Orthonormal ℂ (rotated b) := by
  classical
  rw [orthonormal_iff_ite]
  have ho := orthonormal_iff_ite.mp b.orthonormal
  rintro ⟨i, k⟩ ⟨j, l⟩
  cases k <;> cases l <;>
    simp only [rotated, Bool.false_eq_true, ↓reduceIte,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right, ho, show (starRingEnd ℂ) scale = scale from conj_scale] <;>
    by_cases h : i = j <;> simp [h] <;> linear_combination scale_square


private theorem recover_rotated {ι : Type} (b : HilbertBasis (ι × Bool) ℂ Space)
    (i : ι) (k : Bool) :
    scale • (rotated b (i, false) + if k then -rotated b (i, true) else rotated b (i, true)) =
      b (i, k) := by
  cases k
  · calc
      _ = (scale * scale * 2) • b (i, false) := by simp [rotated]; module
      _ = b (i, false) := by simp [scale_square]
  · calc
      _ = (scale * scale * 2) • b (i, true) := by simp [rotated]; module
      _ = b (i, true) := by simp [scale_square]

private theorem rotated_span {ι : Type} (b : HilbertBasis (ι × Bool) ℂ Space) :
    Submodule.span ℂ (Set.range (rotated b)) = Submodule.span ℂ (Set.range b) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨⟨i, k⟩, rfl⟩
  · unfold rotated
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact Submodule.subset_span (Set.mem_range_self (i, false))
    · cases k
      · exact Submodule.subset_span (Set.mem_range_self (i, true))
      · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self (i, true)))
  · rw [← recover_rotated b i k]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact Submodule.subset_span (Set.mem_range_self (i, false))
    · cases k
      · exact Submodule.subset_span (Set.mem_range_self (i, true))
      · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self (i, true)))


private def permBool : Bool ≃ Equiv.Perm Bool :=
  Equiv.ofBijective (fun k => if k then flipBit else 1) (by
    constructor
    · intro a b h
      cases a <;> cases b <;> try rfl
      all_goals have hh := Equiv.congr_fun h false; simp [flipBit] at hh
    · intro p
      cases h : p false
      · refine ⟨false, Equiv.ext ?_⟩
        intro k
        cases k
        · simp [h]
        · cases hx : p true
          · exact False.elim (Bool.noConfusion (p.injective (h.trans hx.symm)))
          · simpa using hx.symm
      · refine ⟨true, Equiv.ext ?_⟩
        intro k
        cases k
        · simpa [flipBit] using h.symm
        · cases hx : p true
          · simp [flipBit, hx]
          · exact False.elim (Bool.noConfusion (p.injective (h.trans hx.symm))))

private theorem flip_permBool (k : Bool) : flipBit * permBool k = permBool (!k) := by
  cases k <;> apply Equiv.ext <;> intro x <;> cases x <;> decide

private abbrev CountedCoset (n : ℕ) := BitCoset n × ℕ

private def nextIndex (n : ℕ) :
    ((Stage n × CountedCoset n) × Bool) ≃ Stage (n + 1) × ℕ :=
  (Equiv.mk (fun x => (((x.1.1, x.2), x.1.2.1), x.1.2.2))
    (fun x => ((x.1.1.1, x.1.2, x.2), x.1.1.2))
    (fun _ => rfl) (fun _ => rfl)).trans
    (Equiv.prodCongr
      ((Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) permBool) (Equiv.refl _)).trans
        (rightCoords n))
      (Equiv.refl _))

private theorem nextIndex_embed (n : ℕ) (g h : Stage n) (q : CountedCoset n) (k : Bool) :
    ((inclusion n g) * (nextIndex n ((h, q), k)).1, (nextIndex n ((h, q), k)).2) =
      nextIndex n ((g * h, q), k) := by
  simp [nextIndex, inclusion_eq, rightCoords_mul]

private theorem nextIndex_flip (n : ℕ) (h : Stage n) (q : CountedCoset n) (k : Bool) :
    (tailFlip n * (nextIndex n ((h, q), k)).1, (nextIndex n ((h, q), k)).2) =
      nextIndex n ((h, q), !k) := by
  simp [nextIndex, tailFlip, rightCoords_mul, flip_permBool]

private theorem protect_indices (ι : Type) [Countable ι] [Infinite ι] (m : ℕ) :
    ∃ e : ι × Bool ≃ ℕ, ∀ k ≤ m, (e.symm k).2 = true := by
  classical
  let p : ℕ → Prop := fun k => k ≤ m ∨ k % 2 = 0
  have : Infinite {k // p k} := Infinite.of_injective
    (fun k : ℕ => (⟨2 * k, Or.inr (by omega)⟩ : {k // p k})) (by
      intro a b h
      have hh := congrArg Subtype.val h
      dsimp at hh
      omega)
  have : Infinite {k // ¬ p k} := Infinite.of_injective
    (fun k : ℕ => (⟨2 * k + 2 * m + 1, by dsimp [p]; omega⟩ : {k // ¬p k})) (by
      intro a b h
      have hh := congrArg Subtype.val h
      dsimp at hh
      omega)
  let eplus : ι ≃ {k // p k} := Classical.choice inferInstance
  let eminus : ι ≃ {k // ¬p k} := Classical.choice inferInstance
  refine ⟨(Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans <|
    (Equiv.sumCongr eminus eplus).trans <| (Equiv.sumComm _ _).trans (Equiv.sumCompl p), ?_⟩
  intro k hk
  simp [Equiv.sumCompl_symm_apply_of_pos (show p k from Or.inl hk)]

private def stateSpan {ι : Type} (b : HilbertBasis ι ℂ Space) :=
  Submodule.span ℂ (Set.range b)

private def cut (n : ℕ) (b : HilbertBasis (Stage n × ℕ) ℂ Space) (m : ℕ) :=
  Submodule.span ℂ {v | ∃ (g : Stage n) (k : ℕ), k ≤ m ∧ v = b (g, k)}

private theorem cut_mono (n : ℕ) (b : HilbertBasis (Stage n × ℕ) ℂ Space) :
    Monotone (cut n b) := by
  intro a c hac
  apply Submodule.span_mono
  rintro v ⟨g, k, hk, rfl⟩
  exact ⟨g, k, hk.trans hac, rfl⟩

private theorem in_cut (n : ℕ) (b : HilbertBasis (Stage n × ℕ) ℂ Space) (v : Space)
    (hv : v ∈ stateSpan b) : ∃ m, v ∈ cut n b m := by
  refine Submodule.span_induction (p := fun v _ => ∃ m, v ∈ cut n b m)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨⟨g, k⟩, rfl⟩
    exact ⟨k, Submodule.subset_span ⟨g, k, le_rfl, rfl⟩⟩
  · exact ⟨0, Submodule.zero_mem _⟩
  · rintro x y _ _ ⟨a, ha⟩ ⟨c, hc⟩
    exact ⟨max a c, Submodule.add_mem _ (cut_mono n b (le_max_left _ _) ha)
      (cut_mono n b (le_max_right _ _) hc)⟩
  · rintro c x _ ⟨m, hm⟩
    exact ⟨m, Submodule.smul_mem _ c hm⟩


private theorem regular_at {G : Type} [Group G] (b : HilbertBasis (G × ℕ) ℂ Space)
    (g : G) (i : G × ℕ) : regular b g (b i) = b (g * i.1, i.2) :=
  regular_apply b g i.1 i.2

private theorem reindex_span {ι κ : Type} (b : HilbertBasis ι ℂ Space) (e : κ ≃ ι) :
    stateSpan (reindex b e) = stateSpan b := by
  unfold stateSpan
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e.symm i, by simp⟩

private theorem extend_basis (n m : ℕ) (b : HilbertBasis (Stage n × ℕ) ℂ Space) :
    ∃ b' : HilbertBasis (Stage (n + 1) × ℕ) ℂ Space,
      stateSpan b' = stateSpan b ∧
      (∀ g, regular b' (inclusion n g) = regular b g) ∧
      (∀ v ∈ cut n b m, regular b' (tailFlip n) v = -v) := by
  obtain ⟨e, he⟩ := protect_indices (CountedCoset n) m
  let oldIndex : ((Stage n × CountedCoset n) × Bool) ≃ Stage n × ℕ :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) e)
  let oldBasis := reindex b oldIndex
  have hd : (Submodule.span ℂ (Set.range (rotated oldBasis))).topologicalClosure = ⊤ := by
    rw [rotated_span, oldBasis.dense_span]
  obtain ⟨rotatedBasis, hrot⟩ := basis_of_vectors (rotated oldBasis)
    (rotated_orthonormal oldBasis) hd
  let b' := reindex rotatedBasis (nextIndex n).symm
  have hval (x : (Stage n × CountedCoset n) × Bool) :
      b' (nextIndex n x) = rotated oldBasis x := by
    simpa [b'] using congrFun hrot x
  have hspan : stateSpan b' = stateSpan b := by
    rw [show stateSpan b' = stateSpan rotatedBasis from reindex_span _ _]
    unfold stateSpan
    rw [hrot, rotated_span]
    exact reindex_span b oldIndex
  refine ⟨b', hspan, ?_, ?_⟩
  · intro g
    apply basis_ext b'
    intro x
    obtain ⟨⟨⟨h, q⟩, k⟩, rfl⟩ := (nextIndex n).surjective x
    rw [regular_at, nextIndex_embed, hval, hval]
    cases k <;> simp [rotated, oldBasis, oldIndex]
  · have hflip (g : Stage n) (q : CountedCoset n) (k : Bool) :
        regular b' (tailFlip n) (rotated oldBasis ((g, q), k)) =
          rotated oldBasis ((g, q), !k) := by
      rw [← hval, regular_at, nextIndex_flip, hval]
    intro v hv
    refine Submodule.span_induction (p := fun v _ => regular b' (tailFlip n) v = -v)
      ?_ ?_ ?_ ?_ hv
    · rintro v ⟨g, k, hk, rfl⟩
      let q := (e.symm k).1
      have hh : e (q, true) = k := by
        rw [← he k hk]
        exact e.apply_symm_apply k
      have hcoord : oldBasis ((g, q), true) = b (g, k) := by
        simp [oldBasis, oldIndex, hh]
      rw [← hcoord, ← recover_rotated oldBasis (g, q) true]
      simp only [↓reduceIte, map_smul, map_add, map_neg,
        hflip, Bool.not_false, Bool.not_true]
      module
    · simp
    · intro a c ha hc hag hcg
      simp [hag, hcg, add_comm]
    · intro c a ha hag
      simp [hag]


private structure BasisState (n : ℕ) where
  basis : HilbertBasis (Stage n × ℕ) ℂ Space
  span_eq : stateSpan basis = stateSpan standard

private theorem step_for (n : ℕ) (s : BasisState n) :
    ∃ t : BasisState (n + 1),
      (∀ g, regular t.basis (inclusion n g) = regular s.basis g) ∧
      (∀ j ≤ n, regular t.basis (tailFlip n) (standard j) = -standard j) := by
  classical
  have hex (j : ℕ) : ∃ k, standard j ∈ cut n s.basis k := by
    apply in_cut
    rw [s.span_eq]
    exact Submodule.subset_span (Set.mem_range_self j)
  let bound (j : ℕ) := (hex j).choose
  let m := (Finset.range (n + 1)).sup bound
  obtain ⟨b', hspan, hcoherent, hneg⟩ := extend_basis n m s.basis
  refine ⟨⟨b', hspan.trans s.span_eq⟩, hcoherent, ?_⟩
  intro j hj
  apply hneg
  have hb : bound j ≤ m := Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega))
  exact cut_mono n s.basis hb (hex j).choose_spec

private def states : (n : ℕ) → BasisState n
  | 0 => ⟨reindex standard (Classical.choice inferInstance), reindex_span _ _⟩
  | n + 1 => (step_for n (states n)).choose

private def representation (n : ℕ) : Stage n →* (Space ≃ₗᵢ[ℂ] Space) :=
  regular (states n).basis

private theorem coherent (n : ℕ) (g : Stage n) :
    representation (n + 1) (inclusion n g) = representation n g :=
  (step_for n (states n)).choose_spec.1 g

private def tailAction (n : ℕ) : Space ≃ₗᵢ[ℂ] Space :=
  representation (n + 1) (tailFlip n)

private theorem eventually_tail (x : Space) (hx : x ∈ stateSpan standard) :
    ∀ᶠ n in atTop, tailAction n x = -x := by
  refine Submodule.span_induction (p := fun x _ => ∀ᶠ n in atTop, tailAction n x = -x)
    ?_ ?_ ?_ ?_ hx
  · rintro x ⟨i, rfl⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (step_for n (states n)).choose_spec.2 i hn
  · exact Eventually.of_forall fun _ => by simp
  · intro a b ha hb hfa hfb
    filter_upwards [hfa, hfb] with n hna hnb
    simp [hna, hnb, add_comm]
  · intro c a ha hfa
    filter_upwards [hfa] with n hna
    simp [hna]

private theorem tendsto_on_dense {X : Type*} [MetricSpace X] (T : ℕ → X → X)
    (hT : ∀ n, Isometry (T n)) (u : X → X) (hu : Isometry u)
    (D : Set X) (hd : Dense D) (hc : ∀ x ∈ D, Tendsto (fun n => T n x) atTop (𝓝 (u x)))
    (x : X) : Tendsto (fun n => T n x) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.mp hd x (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hc y hyD) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hxy : dist x y < ε / 3 := by simpa [Metric.mem_ball, dist_comm] using hy
  have huv := hN n hn
  calc
    dist (T n x) (u x) ≤ dist (T n x) (T n y) +
        (dist (T n y) (u y) + dist (u y) (u x)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε := by rw [(hT n).dist_eq, hu.dist_eq, dist_comm y x]; linarith

private theorem tail_limit (x : Space) : Tendsto (fun n => tailAction n x) atTop (𝓝 (-x)) := by
  apply tendsto_on_dense (fun n => tailAction n) (fun n => (tailAction n).isometry)
    (fun z => -z) (Isometry.of_dist_eq fun a b => dist_neg_neg a b)
    (stateSpan standard : Set Space)
  · intro y
    change y ∈ (stateSpan standard).topologicalClosure
    rw [show (stateSpan standard).topologicalClosure = ⊤ from standard.dense_span]
    exact Submodule.mem_top
  · intro y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_tail y hy] with n hn using hn.symm


private theorem tensor_limit_algebraic (x : Space ⊗[ℂ] Space) :
    Tendsto (fun n => TensorProduct.congrIsometry (tailAction n) (tailAction n) x)
      atTop (𝓝 x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      have hc := (TensorProduct.continuous_tmul (𝕜 := ℂ) (E := Space) (F := Space)).tendsto (-a, -b)
      have h := hc.comp ((tail_limit a).prodMk_nhds (tail_limit b))
      simpa [Function.comp_def, TensorProduct.neg_tmul, TensorProduct.tmul_neg] using h
  | add a b ha hb => simpa only [map_add] using ha.add hb

private theorem tensor_limit (x : Square) :
    Tendsto (fun n => tensorAction (tailAction n) x) atTop (𝓝 x) := by
  apply tendsto_on_dense (fun n => tensorAction (tailAction n))
    (fun n => (TensorProduct.congrIsometry (tailAction n) (tailAction n)).isometry.completion_map)
    id isometry_id (Set.range ((↑) : Space ⊗[ℂ] Space → Square))
    UniformSpace.Completion.denseRange_coe
  rintro _ ⟨y, rfl⟩
  have hc : Continuous ((↑) : Space ⊗[ℂ] Space → Square) :=
    UniformSpace.Completion.continuous_coe _
  have he (n : ℕ) : tensorAction (tailAction n) (y : Square) =
      (TensorProduct.congrIsometry (tailAction n) (tailAction n) y : Square) :=
    UniformSpace.Completion.map_coe
      (TensorProduct.congrIsometry (tailAction n) (tailAction n)).isometry.uniformContinuous y
  simp_rw [he]
  exact (hc.tendsto y).comp (tensor_limit_algebraic y)


private theorem no_intertwiner :
    ¬ ∃ S : Space →ₗᵢ[ℂ] Square,
      ∀ n g v, tensorAction (representation n g) (S v) = S (representation n g v) := by
  rintro ⟨S, hS⟩
  let x := standard 0
  have ht : Tendsto (fun n => tensorAction (tailAction n) (S x)) atTop (𝓝 (S (-x))) := by
    have hh := S.continuous.continuousAt.tendsto.comp (tail_limit x)
    exact hh.congr' (Eventually.of_forall fun n => (hS (n + 1) (tailFlip n) x).symm)
  have hx := S.injective (tendsto_nhds_unique (tensor_limit (S x)) ht)
  have hx' := congrArg (fun v : Space => standard.repr v 0) hx
  have h : (1 : ℂ) = -1 := by
    simpa [x, HilbertBasis.repr_self, lp.single_apply] using hx'
  norm_num at h

end OMA.DyadicCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_238684.main := by
  open OMA.DyadicCounterexample in
  exact ⟨representation, coherent, fun n => ⟨(states n).basis, regular_apply _⟩, no_intertwiner⟩
