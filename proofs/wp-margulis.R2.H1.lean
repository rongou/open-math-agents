import OMAReductions.R_wp_margulis_R2

-- Credit: @bigdegenenergy

open MeasureTheory OMA.S_wp_margulis Set
open scoped Pointwise ENNReal

namespace OMA.MargulisR2H1

noncomputable section

private lemma isPositiveDiagonal_one (k : ℕ) : IsPositiveDiagonal (1 : SL k) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change ((1 : Matrix (Fin k) (Fin k) ℝ) i j) = 0
    simp [Matrix.one_apply_ne hij]
  · change 0 < ((1 : Matrix (Fin k) (Fin k) ℝ) i i)
    simp

private lemma isPositiveDiagonal_mul {k : ℕ} {a b : SL k}
    (ha : IsPositiveDiagonal a) (hb : IsPositiveDiagonal b) :
    IsPositiveDiagonal (a * b) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (a.1 * b.1) i j = 0
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro l _
    by_cases hli : i = l
    · subst hli
      rw [hb.1 i j hij, mul_zero]
    · rw [ha.1 i l hli, zero_mul]
  · change 0 < (a.1 * b.1) i i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · exact mul_pos (ha.2 i) (hb.2 i)
    · intro l _ hli
      rw [ha.1 i l hli.symm, zero_mul]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim

private lemma isPositiveDiagonal_inv {k : ℕ} {a : SL k}
    (ha : IsPositiveDiagonal a) : IsPositiveDiagonal a⁻¹ := by
  have hdiag : a.1 = Matrix.diagonal (fun i => a.1 i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, ha.1 i j hij]
  let bM : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => (a.1 i i)⁻¹)
  have hbdet : bM.det = 1 := by
    rw [Matrix.det_diagonal]
    have hprod : (∏ i : Fin k, a.1 i i) = 1 := by
      have := a.2
      rw [hdiag, Matrix.det_diagonal] at this
      exact this
    calc ∏ i : Fin k, (a.1 i i)⁻¹
        = (∏ i : Fin k, a.1 i i)⁻¹ := by simp [Finset.prod_inv_distrib]
      _ = 1⁻¹ := by rw [hprod]
      _ = 1 := inv_one
  let b : SL k := ⟨bM, hbdet⟩
  have hab : a * b = 1 := by
    ext i j
    change (a.1 * bM) i j = (1 : Matrix (Fin k) (Fin k) ℝ) i j
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp [bM, (ha.2 i).ne']
    · simp [bM, hij]
  have hinv : a⁻¹ = b := (eq_inv_of_mul_eq_one_right hab).symm
  rw [hinv]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change bM i j = 0
    simp [bM, hij]
  · change 0 < bM i i
    simp [bM, ha.2 i]

private def cartanSubgroup (k : ℕ) : Subgroup (SL k) where
  carrier := {a : SL k | IsPositiveDiagonal a}
  one_mem' := isPositiveDiagonal_one k
  mul_mem' := isPositiveDiagonal_mul
  inv_mem' := isPositiveDiagonal_inv

private lemma isClosed_cartanSubgroup (k : ℕ) : IsClosed (cartanSubgroup k : Set (SL k)) := by
  have heq : (cartanSubgroup k : Set (SL k)) =
      (⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j), {a : SL k | a.1 i j = 0}) ∩
      (⋂ i : Fin k, {a : SL k | 0 ≤ a.1 i i}) := by
    ext a
    simp only [cartanSubgroup, Subgroup.mem_mk, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq, IsPositiveDiagonal]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j hij => h1 i j hij, fun i => (h2 i).le⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i => lt_of_le_of_ne (h2 i) ?_⟩
      have hdiag : a.1 = Matrix.diagonal (fun r => a.1 r r) := by
        ext r s
        by_cases hrs : r = s
        · subst hrs; simp
        · simp [hrs, h1 r s hrs]
      have hprod : (∏ r : Fin k, a.1 r r) = 1 := by
        have := a.2
        rw [hdiag, Matrix.det_diagonal] at this
        exact this
      intro hzero
      have hprod0 : (∏ r : Fin k, a.1 r r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm
      rw [hprod] at hprod0
      exact one_ne_zero hprod0
  rw [heq]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_eq
      ((continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id i))
      continuous_const
  · refine isClosed_iInter fun i => ?_
    exact isClosed_le continuous_const
      ((continuous_apply i).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id i))

private lemma isClosed_integerSubgroup (k : ℕ) :
    IsClosed (integerSubgroup k : Set (SL k)) := by
  have heq : (integerSubgroup k : Set (SL k)) =
      ⋂ (i : Fin k) (j : Fin k),
        (fun a : SL k => a.1 i j) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext a
    simp only [integerSubgroup, MonoidHom.mem_range, Set.mem_iInter, Set.mem_preimage,
      Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨g, rfl⟩ i j
      exact ⟨g.1 i j, rfl⟩
    · intro h
      choose m hm using h
      let gM : Matrix (Fin k) (Fin k) ℤ := Matrix.of m
      have hmap : (Int.castRingHom ℝ).mapMatrix gM = a.1 := by
        ext i j
        exact hm i j
      have hgdet : gM.det = 1 := by
        apply Int.cast_injective (α := ℝ)
        calc ((gM.det : ℤ) : ℝ)
            = ((Int.castRingHom ℝ).mapMatrix gM).det :=
                RingHom.map_det (Int.castRingHom ℝ) gM
          _ = a.1.det := by rw [hmap]
          _ = (1 : ℤ) := by simp [a.2]
      refine ⟨⟨gM, hgdet⟩, ?_⟩
      apply Subtype.ext
      exact (Matrix.SpecialLinearGroup.map_apply_coe (Int.castRingHom ℝ) ⟨gM, hgdet⟩).trans hmap
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact Real.isClosed_range_intCast.preimage
    ((continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id i))

private def sumLM (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c w := by simp [Finset.mul_sum]

private abbrev CartanTangent (k : ℕ) : Submodule ℝ (Fin k → ℝ) :=
  LinearMap.ker (sumLM k)

private def cartanExp {k : ℕ} (w : CartanTangent k) : SL k :=
  ⟨Matrix.diagonal (fun i => Real.exp (w.1 i)), by
    rw [Matrix.det_diagonal, ← Real.exp_sum]
    have hw : ∑ i, w.1 i = 0 := w.2
    rw [hw, Real.exp_zero]⟩

private lemma cartanExp_zero (k : ℕ) : cartanExp (0 : CartanTangent k) = 1 := by
  ext i j
  change Matrix.diagonal (fun r => Real.exp ((0 : Fin k → ℝ) r)) i j =
    (1 : Matrix (Fin k) (Fin k) ℝ) i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma cartanExp_add {k : ℕ} (u v : CartanTangent k) :
    cartanExp (u + v) = cartanExp u * cartanExp v := by
  ext i j
  change Matrix.diagonal (fun r => Real.exp (u.1 r + v.1 r)) i j =
    (Matrix.diagonal (fun r => Real.exp (u.1 r)) *
     Matrix.diagonal (fun r => Real.exp (v.1 r))) i j
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [Real.exp_add]
  · simp [hij]

private lemma cartanExp_neg {k : ℕ} (u : CartanTangent k) :
    cartanExp (-u) = (cartanExp u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cartanExp_add, neg_add_cancel, cartanExp_zero]

private lemma cartanExp_mem {k : ℕ} (w : CartanTangent k) :
    cartanExp w ∈ cartanSubgroup k := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change Matrix.diagonal (fun r => Real.exp (w.1 r)) i j = 0
    simp [hij]
  · change 0 < Matrix.diagonal (fun r => Real.exp (w.1 r)) i i
    simp [Real.exp_pos]

private lemma range_cartanExp (k : ℕ) :
    Set.range (cartanExp (k := k)) = (cartanSubgroup k : Set (SL k)) := by
  ext a
  constructor
  · rintro ⟨w, rfl⟩
    exact cartanExp_mem w
  · intro ha
    have ha' : IsPositiveDiagonal a := ha
    let v : Fin k → ℝ := fun i => Real.log (a.1 i i)
    have hdiag : a.1 = Matrix.diagonal (fun i => a.1 i i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, ha'.1 i j hij]
    have hvsum : ∑ i, v i = 0 := by
      rw [← Real.exp_eq_one_iff, Real.exp_sum]
      have hexp : ∀ i, Real.exp (v i) = a.1 i i := fun i => Real.exp_log (ha'.2 i)
      simp_rw [hexp]
      have hdet := a.2
      rw [hdiag, Matrix.det_diagonal] at hdet
      exact hdet
    refine ⟨⟨v, hvsum⟩, ?_⟩
    ext i j
    change Matrix.diagonal (fun r => Real.exp (v r)) i j = a.1 i j
    by_cases hij : i = j
    · subst hij
      simp [v, Real.exp_log (ha'.2 i)]
    · rw [Matrix.diagonal_apply_ne _ hij, ha'.1 i j hij]

private lemma continuous_cartanExp (k : ℕ) : Continuous (cartanExp (k := k)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  by_cases hij : i = j
  · subst hij
    have hfun : (fun w : CartanTangent k =>
        (Matrix.diagonal (fun r => Real.exp (w.1 r))) i i) =
        fun w => Real.exp (w.1 i) := by
      ext w; simp
    rw [hfun]
    exact Real.continuous_exp.comp ((continuous_apply i).comp continuous_subtype_val)
  · have hfun : (fun w : CartanTangent k =>
        (Matrix.diagonal (fun r => Real.exp (w.1 r))) i j) = fun _ => 0 := by
      ext w; simp [hij]
    rw [hfun]
    exact continuous_const

private lemma isConnected_cartanSubgroup (k : ℕ) :
    IsConnected (cartanSubgroup k : Set (SL k)) := by
  rw [← range_cartanExp k, ← Set.image_univ]
  exact (convex_univ.isConnected Set.univ_nonempty).image _
    (continuous_cartanExp k).continuousOn

end

end OMA.MargulisR2H1

open OMA.MargulisR2H1 in
theorem OMA.solution : OMA.R_wp_margulis_R2.H1 := by
  intro k hk μ hprob hinv herg x hxpos
  letI : MeasurableSpace (LatticeSpace k) := borel (LatticeSpace k)
  haveI : BorelSpace (LatticeSpace k) := ⟨rfl⟩
  haveI : IsClosed (integerSubgroup k : Set (SL k)) := isClosed_integerSubgroup k
  haveI : T2Space (LatticeSpace k) := QuotientGroup.instT2Space
  haveI : ProperSpace (CartanTangent k) :=
    FiniteDimensional.RCLike.properSpace_submodule ℝ (CartanTangent k)
  let A : Subgroup (SL k) := cartanSubgroup k
  have hA : ∀ a, a ∈ A ↔ IsPositiveDiagonal a := fun _ => Iff.rfl
  let f : CartanTangent k → LatticeSpace k := fun w => cartanExp w • x
  have hf_cont : Continuous f :=
    (continuous_cartanExp k).smul continuous_const
  let O : Set (LatticeSpace k) := {y | ∃ a ∈ A, a • x = y}
  have hO_eq : O = Set.range f := by
    ext y
    simp only [O, Set.mem_setOf_eq, Set.mem_range, f]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ (cartanSubgroup k : Set (SL k)) := ha
      rw [← range_cartanExp k] at ha'
      obtain ⟨w, rfl⟩ := ha'
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨cartanExp w, cartanExp_mem w, rfl⟩
  have hO_meas : MeasurableSet O := by
    have hcov : (Set.univ : Set (CartanTangent k)) =
        ⋃ n : ℕ, Metric.closedBall (0 : CartanTangent k) n := by
      ext w
      simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right,
        true_iff]
      exact exists_nat_ge ‖w‖
    have hO_union : O = ⋃ n : ℕ, f '' Metric.closedBall (0 : CartanTangent k) n := by
      rw [hO_eq, ← Set.image_univ, hcov, Set.image_iUnion]
    rw [hO_union]
    refine MeasurableSet.iUnion fun n => ?_
    exact ((isCompact_closedBall (0 : CartanTangent k) n).image hf_cont).isClosed.measurableSet
  have hO_inv : ∀ a : SL k, IsPositiveDiagonal a →
      (fun y : LatticeSpace k => a • y) ⁻¹' O =ᵐ[μ] O := by
    intro a ha
    have hpre : (fun y : LatticeSpace k => a • y) ⁻¹' O = O := by
      ext y
      simp only [Set.mem_preimage, O, Set.mem_setOf_eq]
      constructor
      · rintro ⟨b, hb, hby⟩
        refine ⟨a⁻¹ * b, A.mul_mem (A.inv_mem ((hA a).2 ha)) hb, ?_⟩
        rw [mul_smul, hby, inv_smul_smul]
      · rintro ⟨b, hb, rfl⟩
        refine ⟨a * b, A.mul_mem ((hA a).2 ha) hb, ?_⟩
        rw [mul_smul]
    rw [hpre]
    rfl
  have hO_one : μ O = 1 := by
    rcases herg O hO_meas hO_inv with h0 | h1
    · exfalso
      have hxpos' : 0 < μ O := hxpos
      rw [h0] at hxpos'
      exact lt_irrefl 0 hxpos'
    · exact h1
  let H : AddSubgroup (CartanTangent k) :=
    { carrier := {w : CartanTangent k | f w = x}
      zero_mem' := by simp [f, cartanExp_zero]
      add_mem' := by
        intro u v hu hv
        simp only [Set.mem_setOf_eq, f] at hu hv ⊢
        rw [cartanExp_add, mul_smul, hv, hu]
      neg_mem' := by
        intro u hu
        simp only [Set.mem_setOf_eq, f] at hu ⊢
        rw [cartanExp_neg]
        exact inv_smul_eq_iff.mpr hu.symm }
  let S : Submodule ℝ (CartanTangent k) := Submodule.span ℝ (H : Set (CartanTangent k))
  have hO_closed : IsClosed O := by
    by_cases hS : S < ⊤
    · exfalso
      obtain ⟨ℓ, hℓ_ne, hℓ_ker⟩ := Submodule.exists_le_ker_of_lt_top S hS
      have hℓ_cont : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
      have hv0 : ∃ v₀ : CartanTangent k, ℓ v₀ = 1 := by
        have hne : ∃ u : CartanTangent k, ℓ u ≠ 0 := by
          by_contra h
          push_neg at h
          exact hℓ_ne (LinearMap.ext h)
        obtain ⟨u, hu⟩ := hne
        exact ⟨(ℓ u)⁻¹ • u, by simp [hu]⟩
      obtain ⟨v₀, hv₀⟩ := hv0
      have hℓ_H : ∀ h ∈ H, ℓ h = 0 := fun h hh =>
        LinearMap.mem_ker.mp (hℓ_ker (Submodule.subset_span hh))
      let W₀ : Set (CartanTangent k) := {w | ℓ w ∈ Set.Ico (0 : ℝ) 1}
      let S₀ : Set (LatticeSpace k) := f '' W₀
      have hW₀_eq : W₀ = ⋃ m : ℕ, ℓ ⁻¹' Set.Icc (0 : ℝ) (1 - 1 / ((m : ℝ) + 1)) := by
        ext w
        simp only [W₀, Set.mem_setOf_eq, Set.mem_Ico, Set.mem_iUnion, Set.mem_preimage,
          Set.mem_Icc]
        constructor
        · rintro ⟨hw0, hw1⟩
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hw1)
          refine ⟨m, hw0, ?_⟩
          linarith
        · rintro ⟨m, hw0, hwm⟩
          refine ⟨hw0, ?_⟩
          have hmpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
      have hS₀_meas : MeasurableSet S₀ := by
        have hS₀_eq : S₀ = ⋃ (m : ℕ) (n : ℕ),
            f '' ((ℓ ⁻¹' Set.Icc (0 : ℝ) (1 - 1 / ((m : ℝ) + 1))) ∩
              Metric.closedBall (0 : CartanTangent k) n) := by
          ext y
          simp only [S₀, Set.mem_image, hW₀_eq, Set.mem_iUnion, Set.mem_inter_iff,
            Metric.mem_closedBall, dist_zero_right]
          constructor
          · rintro ⟨w, ⟨m, hm⟩, rfl⟩
            obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
            exact ⟨m, n, w, ⟨hm, hn⟩, rfl⟩
          · rintro ⟨m, n, w, ⟨hm, hn⟩, rfl⟩
            exact ⟨w, ⟨m, hm⟩, rfl⟩
        rw [hS₀_eq]
        refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => ?_
        have hcl : IsClosed (ℓ ⁻¹' Set.Icc (0 : ℝ) (1 - 1 / ((m : ℝ) + 1))) :=
          isClosed_Icc.preimage hℓ_cont
        have hcmp : IsCompact ((ℓ ⁻¹' Set.Icc (0 : ℝ) (1 - 1 / ((m : ℝ) + 1))) ∩
            Metric.closedBall (0 : CartanTangent k) n) :=
          (isCompact_closedBall (0 : CartanTangent k) n).inter_left hcl
        exact (hcmp.image hf_cont).isClosed.measurableSet
      let T : ℤ → Set (LatticeSpace k) := fun n =>
        (fun y : LatticeSpace k => (cartanExp ((n : ℝ) • v₀))⁻¹ • y) ⁻¹' S₀
      have hT_meas : ∀ n : ℤ, MeasurableSet (T n) := fun n =>
        hS₀_meas.preimage ((continuous_const_smul _).measurable)
      have hT_eq_meas : ∀ n : ℤ, μ (T n) = μ S₀ := by
        intro n
        have ha : IsPositiveDiagonal (cartanExp ((n : ℝ) • v₀))⁻¹ :=
          (hA _).1 (A.inv_mem (cartanExp_mem _))
        have hinva := hinv _ ha
        dsimp [LeftInvariant] at hinva
        calc μ (T n)
            = Measure.map (fun y : LatticeSpace k =>
                (cartanExp ((n : ℝ) • v₀))⁻¹ • y) μ S₀ :=
              (Measure.map_apply (continuous_const_smul _).measurable hS₀_meas).symm
          _ = μ S₀ := by rw [hinva]
      have hT_union : O = ⋃ n : ℤ, T n := by
        ext y
        simp only [O, Set.mem_setOf_eq, Set.mem_iUnion, T, Set.mem_preimage, S₀,
          Set.mem_image, W₀]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have ha' : a ∈ (cartanSubgroup k : Set (SL k)) := ha
          rw [← range_cartanExp k] at ha'
          obtain ⟨w, rfl⟩ := ha'
          let n : ℤ := ⌊ℓ w⌋
          refine ⟨n, w - (n : ℝ) • v₀, ?_, ?_⟩
          · simp only [map_sub, map_smul, smul_eq_mul, hv₀, mul_one]
            exact ⟨Int.fract_nonneg (ℓ w), Int.fract_lt_one (ℓ w)⟩
          · dsimp [f]
            rw [← mul_smul, ← cartanExp_neg, ← cartanExp_add]
            congr 2
            rw [add_comm, sub_eq_add_neg]
        · rintro ⟨n, w, _, hw⟩
          have hy : y = cartanExp ((n : ℝ) • v₀ + w) • x := by
            have := congrArg (fun z => cartanExp ((n : ℝ) • v₀) • z) hw
            dsimp [f] at this
            rw [smul_inv_smul, ← mul_smul, ← cartanExp_add] at this
            exact this.symm
          rw [hy]
          exact ⟨cartanExp ((n : ℝ) • v₀ + w), cartanExp_mem _, rfl⟩
      have hT_disj : Pairwise (fun m n => Disjoint (T m) (T n)) := by
        intro m n hmn
        rw [Set.disjoint_iff]
        intro y ⟨hm, hn⟩
        simp only [T, Set.mem_preimage, S₀, Set.mem_image, W₀, Set.mem_setOf_eq] at hm hn
        obtain ⟨w₁, hw₁, hy₁⟩ := hm
        obtain ⟨w₂, hw₂, hy₂⟩ := hn
        have heq1 : cartanExp ((m : ℝ) • v₀ + w₁) • x = y := by
          have := congrArg (fun z => cartanExp ((m : ℝ) • v₀) • z) hy₁
          dsimp [f] at this
          rw [smul_inv_smul, ← mul_smul, ← cartanExp_add] at this
          exact this
        have heq2 : cartanExp ((n : ℝ) • v₀ + w₂) • x = y := by
          have := congrArg (fun z => cartanExp ((n : ℝ) • v₀) • z) hy₂
          dsimp [f] at this
          rw [smul_inv_smul, ← mul_smul, ← cartanExp_add] at this
          exact this
        have hdiff_mem : ((m : ℝ) • v₀ + w₁) - ((n : ℝ) • v₀ + w₂) ∈ H := by
          show f (((m : ℝ) • v₀ + w₁) - ((n : ℝ) • v₀ + w₂)) = x
          dsimp [f]
          rw [sub_eq_neg_add, cartanExp_add, cartanExp_neg, mul_smul, heq1, ← heq2,
            inv_smul_smul]
        have hℓ_zero := hℓ_H _ hdiff_mem
        simp only [map_sub, map_add, map_smul, smul_eq_mul, hv₀, mul_one] at hℓ_zero
        have hfloor : m = n := by
          have h1 : (m : ℝ) + ℓ w₁ = (n : ℝ) + ℓ w₂ := sub_eq_zero.mp hℓ_zero
          have hm' : ⌊(m : ℝ) + ℓ w₁⌋ = m := by
            rw [add_comm, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hw₁, zero_add]
          have hn' : ⌊(n : ℝ) + ℓ w₂⌋ = n := by
            rw [add_comm, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hw₂, zero_add]
          rw [← hm', ← hn', h1]
        exact hmn hfloor
      have htsum : (1 : ℝ≥0∞) = ∑' n : ℤ, μ S₀ := by
        calc (1 : ℝ≥0∞) = μ O := hO_one.symm
          _ = μ (⋃ n : ℤ, T n) := by rw [hT_union]
          _ = ∑' n : ℤ, μ (T n) := measure_iUnion hT_disj hT_meas
          _ = ∑' n : ℤ, μ S₀ := by simp_rw [hT_eq_meas]
      by_cases h0 : μ S₀ = 0
      · simp [h0] at htsum
      · have htop : μ S₀ ≠ ⊤ := measure_ne_top μ S₀
        have hpos : 0 < (μ S₀).toReal := ENNReal.toReal_pos h0 htop
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ S₀).toReal)
        have hN_mul : (1 : ℝ≥0∞) < (N : ℝ≥0∞) * μ S₀ := by
          have h1 : (1 : ℝ) < (N : ℝ) * (μ S₀).toReal := by
            rwa [div_lt_iff₀ hpos] at hN
          have h2 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
          have h3 : (N : ℝ≥0∞) * μ S₀ = ENNReal.ofReal ((N : ℝ) * (μ S₀).toReal) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
              ENNReal.ofReal_toReal htop]
          rw [h2, h3]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h1
        have hle_sum : (N : ℝ≥0∞) * μ S₀ ≤ ∑' n : ℤ, μ S₀ := by
          have hcard : (N : ℝ≥0∞) * μ S₀ =
              ∑ _i ∈ (Finset.range N).image (Int.ofNat), μ S₀ := by
            rw [Finset.sum_const, Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h),
              Finset.card_range, nsmul_eq_mul]
          rw [hcard]
          exact ENNReal.sum_le_tsum _
        rw [← htsum] at hle_sum
        exact not_lt_of_ge hle_sum hN_mul
    · have hStop : ⊤ ≤ S := by
        have hSeq : S = ⊤ := not_not.mp fun hne => hS (lt_top_iff_ne_top.mpr hne)
        exact hSeq.ge
      let b := Module.Basis.ofSpan hStop
      let ι := (linearIndepOn_empty ℝ id).extend (Set.empty_subset (H : Set (CartanTangent k)))
      letI : Fintype ι := FiniteDimensional.fintypeBasisIndex b
      let box : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
      have hbox_cmp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
      let K : Set (CartanTangent k) := b.equivFun.symm '' box
      have hK_cont : Continuous (b.equivFun.symm : (ι → ℝ) →ₗ[ℝ] CartanTangent k) :=
        LinearMap.continuous_of_finiteDimensional _
      have hK_cmp : IsCompact K := hbox_cmp.image hK_cont
      have hO_compact : O = f '' K := by
        ext y
        constructor
        · intro hy
          rw [hO_eq] at hy
          obtain ⟨w, rfl⟩ := hy
          let c : ι → ℝ := b.equivFun w
          let n : ι → ℤ := fun i => ⌊c i⌋
          let h : CartanTangent k := ∑ i : ι, (n i) • b i
          have hh_mem : h ∈ H := by
            refine H.sum_mem fun i _ => H.zsmul_mem ?_ (n i)
            exact Module.Basis.ofSpan_subset hStop (Set.mem_range_self i)
          let u : CartanTangent k := w - h
          have hu_mem : u ∈ K := by
            refine ⟨fun i => Int.fract (c i), fun i _ =>
              ⟨Int.fract_nonneg (c i), (Int.fract_lt_one (c i)).le⟩, ?_⟩
            apply b.equivFun.injective
            rw [LinearEquiv.apply_symm_apply]
            ext i
            have hbasis : ∀ j : ι, b.equivFun (b j) i = if j = i then 1 else 0 := by
              intro j
              by_cases hji : j = i
              · subst hji; simp [Module.Basis.equivFun_self]
              · simp [Module.Basis.equivFun_self, hji]
            simp only [u, h, c, map_sub, map_sum, map_zsmul, Pi.sub_apply, Finset.sum_apply,
              Pi.smul_apply, hbasis]
            simp only [zsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, n]
            rw [Int.fract]
          refine ⟨u, hu_mem, ?_⟩
          dsimp [f]
          have hh_fx : cartanExp h • x = x := hh_mem
          calc cartanExp u • x
              = cartanExp u • (cartanExp h • x) := by rw [hh_fx]
            _ = (cartanExp u * cartanExp h) • x := by rw [mul_smul]
            _ = cartanExp (u + h) • x := by rw [← cartanExp_add]
            _ = cartanExp w • x := by simp [u]
        · rintro ⟨u, _, rfl⟩
          rw [hO_eq]
          exact ⟨u, rfl⟩
      rw [hO_compact]
      exact (hK_cmp.image hf_cont).isClosed
  exact ⟨A, hA, isClosed_cartanSubgroup k, isConnected_cartanSubgroup k, hO_closed, hO_one⟩
