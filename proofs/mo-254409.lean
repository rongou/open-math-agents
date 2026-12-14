import OMAStatements.S_mo_254409

open OMA.S_mo_254409 Set MeasureTheory
open scoped ENNReal unitInterval

namespace OMA.P_mo_254409

theorem cube_map (B : Set ℂ) (hB : IsClosed B) (hu : ¬ B.Countable) (k : ℕ) :
    ∃ u : C(ℂ, Fin k → I), ∀ a, ∃ b ∈ B, u b = a := by
  classical
  obtain ⟨j, hjB, hjc, hji⟩ := hB.exists_nat_bool_injection_of_not_countable hu
  obtain ⟨s, hsc, hss⟩ := exists_nat_bool_continuous_surjective_of_compact (Fin k → I)
  have hj := hjc.isClosedEmbedding hji
  have he (i : Fin k) : ∃ g : C(ℂ, I), ∀ x, g (j x) = s x i := by
    let f : C((ℕ → Bool), ℝ) :=
      ⟨fun x => (s x i : ℝ), continuous_subtype_val.comp ((continuous_apply i).comp hsc)⟩
    obtain ⟨g, hg, hgf⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding
      (t := I) (fun x => (s x i).2) ⟨1, by constructor <;> norm_num⟩ hj
    refine ⟨⟨fun b => ⟨g b, hg b⟩, g.continuous.subtype_mk _⟩, fun x => ?_⟩
    exact Subtype.ext (congrFun hgf x)
  choose g hg using he
  refine ⟨⟨fun b i => g i b, continuous_pi fun i => (g i).continuous⟩, fun a => ?_⟩
  obtain ⟨x, rfl⟩ := hss a
  exact ⟨j x, hjB ⟨x, rfl⟩, funext fun i => hg i x⟩

theorem phase_norm (a : I) : ‖phase a‖ = 1 := by
  have ha : 0 ≤ (a : ℝ) := a.2.1
  have hb : (a : ℝ) ≤ 1 := a.2.2
  have h : 0 ≤ 1 - (a : ℝ) ^ 2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  change Real.sqrt (1 - (a : ℝ) ^ 2) * Real.sqrt (1 - (a : ℝ) ^ 2) +
    (a : ℝ) * (a : ℝ) = 1 ^ 2
  rw [Real.mul_self_sqrt h]
  ring

theorem phase_cont : Continuous phase := by
  change Continuous (fun a : I =>
    Complex.equivRealProdCLM.symm (Real.sqrt (1 - (a : ℝ) ^ 2), (a : ℝ)))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.sub (continuous_subtype_val.pow 2)).sqrt).prodMk continuous_subtype_val)

theorem rotation_isometry {k : ℕ} [NeZero k] (u : Fin k → I) :
    Isometry (rotateFiber u) := by
  rw [isometry_iff_dist_eq]
  intro x y
  unfold rotateFiber
  rw [dist_prod_same_right, Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul,
    phase_norm, one_mul]

theorem placement_homeo {k : ℕ} [NeZero k] {B F : Set ℂ} (hB : IsCompact B)
    (hF : IsCompact F) (u : C(ℂ, Fin k → I)) :
    ∃ e : (B × F) ≃ₜ total B F u, ∀ p, (e p).val = placement u p := by
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF
  have hc : Continuous (placement (B := B) (F := F) u) := by
    have hbase : Continuous (fun p : B × F => u p.1) :=
      u.continuous.comp (continuous_subtype_val.comp continuous_fst)
    have hcoord (i : Fin k) : Continuous (fun p : B × F => phase (u p.1 i)) :=
      phase_cont.comp ((continuous_apply i).comp hbase)
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (((hcoord 0).mul (continuous_subtype_val.comp continuous_snd)).prodMk
        (continuous_pi hcoord))
  have hi : Function.Injective (placement (B := B) (F := F) u) := by
    rintro ⟨b, x⟩ ⟨b', y⟩ h
    have hb : b = b' := Subtype.ext (congrArg Prod.fst h)
    subst b'
    exact Prod.ext rfl (Subtype.ext ((rotation_isometry (u b)).injective
      (congrArg Prod.snd h)))
  let he := (hc.isClosedEmbedding hi).isEmbedding
  exact ⟨he.toHomeomorph, he.toHomeomorph_apply_coe⟩

theorem total_dim {k : ℕ} [NeZero k] {B F : Set ℂ} (hf : F.Nonempty)
    (u : C(ℂ, Fin k → I)) (hu : ∀ a, ∃ b ∈ B, u b = a) :
    (k : ℝ≥0∞) ≤ dimH (total B F u) := by
  let project (p : ℂ × (ℂ × (Fin k → ℂ))) (i : Fin k) := (p.2.2 i).im
  have hl : LipschitzWith 1 project := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    calc
      dist (project x i) (project y i) ≤ dist (x.2.2 i) (y.2.2 i) := by
        simpa only [project, Real.dist_eq, Complex.dist_eq, Complex.sub_im] using
          Complex.abs_im_le_norm (x.2.2 i - y.2.2 i)
      _ ≤ dist x.2.2 y.2.2 := dist_le_pi_dist _ _ _
      _ ≤ dist x.2 y.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
      _ ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  let c : Fin k → ℝ := fun _ => 1 / 2
  have hball : Metric.ball c (1 / 2) ⊆ project '' total B F u := by
    intro w hw
    have hwi (i : Fin k) : w i ∈ I := by
      have hd := (dist_le_pi_dist w c i).trans_lt (Metric.mem_ball.mp hw)
      change dist (w i) (1 / 2 : ℝ) < 1 / 2 at hd
      rw [Real.dist_eq, abs_lt] at hd
      exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
    let a : Fin k → I := fun i => ⟨w i, hwi i⟩
    obtain ⟨b, hb, he⟩ := hu a
    obtain ⟨z, hz⟩ := hf
    refine ⟨placement u (⟨b, hb⟩, ⟨z, hz⟩), ⟨(⟨b, hb⟩, ⟨z, hz⟩), rfl⟩, ?_⟩
    funext i
    change ((u b i : I) : ℝ) = w i
    rw [he]
  rw [← Real.dimH_ball_pi_fin c (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (dimH_mono hball).trans (hl.dimH_image_le _)

end OMA.P_mo_254409

open OMA.P_mo_254409

theorem OMA.solution : type_of% @OMA.S_mo_254409.main := by
  intro B F hB hu hF hf n
  obtain ⟨u, hsurj⟩ := cube_map B hB.isClosed hu (n + 5)
  have hd : (n + 5 : ℝ≥0∞) ≤ dimH (total B F u) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using total_dim hf u hsurj
  have hc (S : Set ℂ) : dimH S ≤ 2 := by
    simpa only [Real.dimH_univ_eq_finrank, Complex.finrank_real_complex, Nat.cast_ofNat] using
      dimH_mono (subset_univ S)
  have hp : dimH (B ×ˢ F) ≤ 4 := by
    have h : dimH (univ : Set (ℂ × ℂ)) = 4 := by
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Complex.finrank_real_complex]
      norm_num
    exact (dimH_mono (subset_univ _)).trans_eq h
  have hn : (4 : ℝ≥0∞) < (n + 5 : ℝ≥0∞) :=
    (by norm_num : (4 : ℝ≥0∞) < 5).trans_le (le_add_self)
  refine ⟨u, fun x => rotation_isometry (u x), placement_homeo hB hF u, hd, ?_, ?_⟩
  · have hs : dimH B + dimH F ≤ 4 := by
      exact (add_le_add (hc B) (hc F)).trans (by norm_num)
    exact ((hs.trans_lt hn).trans_le hd)
  · exact (hp.trans_lt hn).trans_le hd
