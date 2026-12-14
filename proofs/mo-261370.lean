import OMAStatements.S_mo_261370
/- References:
Nik Weaver and Hannes Thiel, comments on Separable sigma-unital sub-C*-algebras, 2017, https://mathoverflow.net/questions/261370/separable-sigma-unital-sub-c-algebras
Mathlib contributors, CStarAlgebra.increasingApproximateUnit and CStarAlgebra.hasBasis_approximateUnit, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/CStarAlgebra/ApproximateUnit.html
-/

-- Problem: mo-261370 (statement written in this run, statements/mo-261370.lean)
-- Credit: @julianibarz

open Filter Topology OMA.S_mo_261370

namespace OMA.Mo261370

abbrev SeqAlg := BoundedContinuousFunction ℕ ℂ

theorem seqAlg_not_separable : ¬ TopologicalSpace.SeparableSpace SeqAlg := by
  intro h
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq SeqAlg
  let f : ℕ → ℂ := fun n => if ‖d n n‖ < 1 / 2 then 1 else 0
  let g : SeqAlg := BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ 1
    (by intro x y; dsimp [f]; split <;> split <;> simp [dist_eq_norm])
  obtain ⟨n, hn⟩ := hd.exists_dist_lt g (show (0 : ℝ) < 1 / 2 by norm_num)
  have he : dist (f n) (d n n) < 1 / 2 :=
    (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := d n) n).trans_lt hn
  by_cases hsmall : ‖d n n‖ < 1 / 2
  · simp only [f, if_pos hsmall] at he
    have ht := dist_triangle (1 : ℂ) (d n n) 0
    simp only [dist_zero_right, norm_one] at ht
    linarith
  · simp only [f, if_neg hsmall, dist_zero_left] at he
    exact hsmall he

theorem containment_counterexample :
    ∃ (A : Type) (_ : CStarAlgebra A) (α : A →⋆ₙₐ[ℂ] A) (A_σ : NonUnitalStarSubalgebra ℂ A)
      (_ : IsClosed (A_σ : Set A)),
      IsZ2Grading α ∧ IsGradedCStarSubalgebra α A_σ ∧ IsSigmaUnital A_σ ∧
      ∀ A_s : NonUnitalStarSubalgebra ℂ A, A_σ ≤ A_s → ¬ TopologicalSpace.SeparableSpace A_s := by
  let B : NonUnitalStarSubalgebra ℂ SeqAlg := ⊤
  have hB : (B : Set SeqAlg) = Set.univ := rfl
  have hclosed : IsClosed (B : Set SeqAlg) := hB ▸ isClosed_univ
  refine ⟨SeqAlg, inferInstance, NonUnitalStarAlgHom.id ℂ SeqAlg, B, hclosed,
    fun _ => rfl, ⟨hclosed, fun _ h => h⟩, ?_, ?_⟩
  · let order : PartialOrder B := CStarAlgebra.spectralOrder B
    let orderStar : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    let e : B := ⟨1, by change (1 : SeqAlg) ∈ (B : Set SeqAlg); rw [hB]; trivial⟩
    change ∃ u : ℕ → B, Monotone u ∧ (∀ n, 0 ≤ u n ∧ ‖u n‖ ≤ 1) ∧ _
    have he : star e * e = e := by apply Subtype.ext; change star (1 : SeqAlg) * 1 = 1; simp
    refine ⟨fun _ => e, fun _ _ _ => le_rfl, fun _ => ⟨he ▸ star_mul_self_nonneg e, ?_⟩, ?_⟩
    · change ‖(1 : SeqAlg)‖ ≤ 1
      rw [norm_one]
    · intro b
      have hl : e * b = b := by apply Subtype.ext; change 1 * (b : SeqAlg) = b; simp
      have hr : b * e = b := by apply Subtype.ext; change (b : SeqAlg) * 1 = b; simp
      simpa only [hl, hr] using
        (show Tendsto (fun _ : ℕ => b) atTop (𝓝 b) ∧
          Tendsto (fun _ : ℕ => b) atTop (𝓝 b) from ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
  · intro C hC hsep
    let incl : SeqAlg → C := fun x => ⟨x, hC (show x ∈ (B : Set SeqAlg) by rw [hB]; trivial)⟩
    have hi : Isometry incl := Isometry.of_dist_eq fun _ _ => rfl
    exact seqAlg_not_separable hi.isEmbedding.separableSpace

theorem grading_isometry {A : Type} [NonUnitalCStarAlgebra A]
    (α : A →⋆ₙₐ[ℂ] A) (hα : IsZ2Grading α) : Isometry α :=
  NonUnitalStarAlgHom.isometry α (show Function.LeftInverse α α from hα).injective

theorem sequential_unit (B : Type) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [TopologicalSpace.SeparableSpace B] :
    ∃ u : ℕ → B, Monotone u ∧ (∀ n, 0 ≤ u n ∧ ‖u n‖ ≤ 1) ∧
      ∀ b : B, Tendsto (fun n => u n * b) atTop (𝓝 b) := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq B
  let L := CStarAlgebra.approximateUnit B
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have htest (n : ℕ) :
      ∀ᶠ x in L, ∀ j ∈ Finset.range (n + 1), dist (x * d j) (d j) < δ n :=
    (eventually_all_finset _).2 fun j _ =>
      Metric.tendsto_nhds.mp ((CStarAlgebra.increasingApproximateUnit B).tendsto_mul_right (d j))
        _ (hδ n)
  choose w hw hbound using fun n => (CStarAlgebra.hasBasis_approximateUnit B).eventually_iff.mp (htest n)
  let P := {x : B | 0 ≤ x} ∩ Metric.ball 0 1
  have hwP (n : ℕ) : w n ∈ P := ⟨(hw n).1, by simpa using (hw n).2⟩
  have hdir (x y : P) : ∃ z : P, x.val ≤ z.val ∧ y.val ≤ z.val := by
    obtain ⟨z, hz, hx, hy⟩ := CStarAlgebra.directedOn_nonneg_ball x.val x.property y.val y.property
    exact ⟨⟨z, hz⟩, hx, hy⟩
  let step (n : ℕ) (x : P) := (hdir x ⟨w n, hwP n⟩).choose
  let v : ℕ → P := Nat.rec ⟨w 0, hwP 0⟩ (fun n x => step (n + 1) x)
  let u (n : ℕ) : B := (v n).val
  have hmono : Monotone u := monotone_nat_of_le_succ fun n =>
    (hdir (v n) ⟨w (n + 1), hwP (n + 1)⟩).choose_spec.1
  have hmajor (n : ℕ) : w n ≤ u n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (hdir (v n) ⟨w (n + 1), hwP (n + 1)⟩).choose_spec.2
  have hu (n : ℕ) : 0 ≤ u n ∧ ‖u n‖ ≤ 1 :=
    ⟨(v n).property.1, le_of_lt (by simpa using (v n).property.2)⟩
  refine ⟨u, hmono, hu, fun b => Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨j, hj⟩ := hd.exists_dist_lt b (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  refine ⟨max j N, fun n hn => ?_⟩
  have hjn : j ≤ n := (le_max_left j N).trans hn
  have hNn : N ≤ n := (le_max_right j N).trans hn
  have hδn : δ n < ε / 3 := (one_div_le_one_div_of_le (by positivity) (by
    exact_mod_cast Nat.add_le_add_right hNn 1)).trans_lt hN
  have hmid := hbound n (x := u n)
    ⟨hmajor n, by simpa using (hu n).2⟩ j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  have hclose : dist (u n * b) (u n * d j) ≤ dist b (d j) := by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hu n).2)
  have htri := dist_triangle (u n * b) (u n * d j) b
  have htri' := dist_triangle (u n * d j) (d j) b
  rw [dist_comm (d j) b] at htri'
  linarith

theorem even_sequential_unit (B : Type) [NonUnitalCStarAlgebra B]
    (α : B →⋆ₙₐ[ℂ] B) (hα : IsZ2Grading α) (hs : TopologicalSpace.SeparableSpace B) :
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    ∃ u : ℕ → B, Monotone u ∧
      (∀ n : ℕ, 0 ≤ u n ∧ ‖u n‖ ≤ 1 ∧ α (u n) = u n) ∧
      ∀ b : B, Tendsto (fun n => u n * b) atTop (𝓝 b) ∧
        Tendsto (fun n => b * u n) atTop (𝓝 b) := by
  intro order
  have orderStar : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨u, hm, hu, ht⟩ := sequential_unit B
  have hαnorm (x : B) : ‖α x‖ = ‖x‖ := by
    simpa using (grading_isometry α hα).dist_eq x 0
  have hαpos (x : B) (hx : 0 ≤ x) : 0 ≤ α x := by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    simpa only [map_mul, map_star] using star_mul_self_nonneg (α y)
  have hαmono : Monotone α := by
    intro a b hab
    have hh := hαpos (b - a) (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at hh
  let v (n : ℕ) := (1 / 2 : ℝ) • (u n + α (u n))
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hvpos (n : ℕ) : 0 ≤ v n :=
    smul_nonneg hhalf (add_nonneg (hu n).1 (hαpos _ (hu n).1))
  have havg (b : B) : (1 / 2 : ℝ) • (b + b) = b := by
    rw [← two_smul ℝ b, smul_smul]
    norm_num
  have hright (b : B) : Tendsto (fun n => v n * b) atTop (𝓝 b) := by
    have hmap := ((grading_isometry α hα).continuous.tendsto (α b)).comp (ht (α b))
    have hmap' : Tendsto (fun n => α (u n) * b) atTop (𝓝 b) := by
      change Tendsto (fun n => α (u n * α b)) atTop (𝓝 (α (α b))) at hmap
      simpa only [map_mul, hα b] using hmap
    simpa only [v, smul_mul_assoc, add_mul, havg] using ((ht b).add hmap').const_smul (1 / 2 : ℝ)
  have hleft (b : B) : Tendsto (fun n => b * v n) atTop (𝓝 b) := by
    have h := (continuous_star.tendsto (star b)).comp (hright (star b))
    change Tendsto (fun n => star (v n * star b)) atTop (𝓝 (star (star b))) at h
    simpa only [star_mul, star_star, fun n => (IsSelfAdjoint.of_nonneg
      (hvpos n)).star_eq] using h
  refine ⟨v, fun a b hab => smul_le_smul_of_nonneg_left (add_le_add (hm hab) (hαmono (hm hab))) hhalf,
    fun n => ⟨hvpos n, ?_, ?_⟩, fun b => ⟨hright b, hleft b⟩⟩
  · change ‖(1 / 2 : ℝ) • (u n + α (u n))‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg hhalf]
    have h := (norm_add_le (u n) (α (u n)))
    rw [hαnorm] at h
    linarith [(hu n).2]
  · change α ((1 / 2 : ℝ) • (u n + α (u n))) = _
    rw [← Complex.coe_smul, map_smul, map_add, hα, add_comm, Complex.coe_smul]

theorem separable_enclosure {A : Type} [NonUnitalCStarAlgebra A]
    (α : A →⋆ₙₐ[ℂ] A) (hα : IsZ2Grading α) (S : Set A) (hS : S.Countable) :
    ∃ B : NonUnitalStarSubalgebra ℂ A, IsGradedCStarSubalgebra α B ∧
      TopologicalSpace.SeparableSpace B ∧ S ⊆ (B : Set A) := by
  let stages : ℕ → Set A := Nat.rec (insert 0 S) (fun _ t =>
    t ∪ (((fun p : A × A => p.1 + p.2) '' (t ×ˢ t)) ∪
      (((fun p : A × A => p.1 * p.2) '' (t ×ˢ t)) ∪
      (((fun p : ℂ × A => p.1 • p.2) '' (Set.univ ×ˢ t)) ∪
        ((star '' t) ∪ (α '' t))))))
  have mono : Monotone stages := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have sep : ∀ n, TopologicalSpace.IsSeparable (stages n) := by
    intro n
    induction n with
    | zero => exact (hS.insert 0).isSeparable
    | succ n ih =>
      exact ih.union (((ih.prod ih).image (continuous_fst.add continuous_snd)).union
        (((ih.prod ih).image (continuous_fst.mul continuous_snd)).union
        ((((TopologicalSpace.IsSeparable.of_separableSpace (Set.univ : Set ℂ)).prod ih).image
          (continuous_fst.smul continuous_snd)).union
          ((ih.image continuous_star).union (ih.image (grading_isometry α hα).continuous)))))
  let U := ⋃ n, stages n
  have liftStage (n : ℕ) : stages n ⊆ U := Set.subset_iUnion stages n
  have addStage {x y : A} (hx : x ∈ U) (hy : y ∈ U) :
      ∃ n, x ∈ stages n ∧ y ∈ stages n := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
    exact ⟨max n m, mono (le_max_left _ _) hn, mono (le_max_right _ _) hm⟩
  let D : NonUnitalStarSubalgebra ℂ A :=
    { carrier := U
      zero_mem' := liftStage 0 (Set.mem_insert _ _)
      add_mem' := by
        intro x y hx hy
        obtain ⟨n, hn, hm⟩ := addStage hx hy
        exact liftStage (n + 1) (Or.inr (Or.inl ⟨(x, y), ⟨hn, hm⟩, rfl⟩))
      mul_mem' := by
        intro x y hx hy
        obtain ⟨n, hn, hm⟩ := addStage hx hy
        exact liftStage (n + 1) (Or.inr (Or.inr (Or.inl ⟨(x, y), ⟨hn, hm⟩, rfl⟩)))
      smul_mem' := by
        intro c x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact liftStage (n + 1)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨(c, x), ⟨Set.mem_univ _, hn⟩, rfl⟩))))
      star_mem' := by
        intro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact liftStage (n + 1)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hn, rfl⟩))))) }
  have hmap : Set.MapsTo α U U := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact liftStage (n + 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hn, rfl⟩)))))
  refine ⟨D.topologicalClosure, ⟨D.isClosed_topologicalClosure,
    hmap.closure (grading_isometry α hα).continuous⟩,
    (TopologicalSpace.IsSeparable.iUnion sep).closure.separableSpace, ?_⟩
  intro x hx
  exact D.le_topologicalClosure (liftStage 0 (Set.mem_insert_of_mem _ hx))

end OMA.Mo261370

theorem OMA.solution : type_of% @OMA.S_mo_261370.main := by
  exact ⟨OMA.Mo261370.containment_counterexample, OMA.Mo261370.even_sequential_unit,
    fun A _ α hα S hS => OMA.Mo261370.separable_enclosure (A := A) α hα S hS⟩
