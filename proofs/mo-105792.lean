import OMAStatements.S_mo_105792

open OMA.S_mo_105792
open Filter InnerProductSpace Set
open scoped Topology InnerProductSpace ENNReal

namespace OMA.P_mo_105792

noncomputable def e (i : ℕ ⊕ ℕ) : H := lp.single 2 i 1

noncomputable def v (n : ℕ) : H :=
  if n.unpair.1 = 0 then 0 else
    (n.unpair.1 : ℂ) • e (.inl n.unpair.1) + e (.inr n)

noncomputable def A (n : ℕ) : H →L[ℂ] H := rankOne ℂ (v n) (v n)

lemma weak_iff {u : ℕ → H} {x : H} :
    Tendsto (fun n => toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H x)) ↔
      ∀ f : H →L[ℂ] ℂ, Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := by
  apply WeakBilin.tendsto_iff_forall_eval_tendsto
  intro a b hab
  by_contra hne
  obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) hne
  exact hf (DFunLike.congr_fun hab f)

lemma weak_bound {u : ℕ → H} {x : H}
    (h : Tendsto (fun n => toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H x))) :
    ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => innerSL ℂ (u n)) (fun y => by
    have hy := (weak_iff.mp h (innerSL ℂ y)).norm
    obtain ⟨M, hM⟩ := hy.bddAbove_range
    exact ⟨M, fun n => by
      change ‖inner ℂ (u n) y‖ ≤ M
      rw [norm_inner_symm]
      exact hM (mem_range_self n)⟩)
  exact ⟨C, fun n => by simpa only [innerSL_apply_norm] using hC n⟩

lemma pair_top (k : ℕ) : Tendsto (Nat.pair k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => hm.trans (Nat.right_le_pair k m)⟩

lemma output_zero {u : ℕ → H} {y : H}
    (h : Tendsto (fun n => toWeakSpace ℂ H (A n (u n))) atTop (𝓝 (toWeakSpace ℂ H y))) :
    y = 0 := by
  have h' := h.comp (pair_top 0)
  have hz : Tendsto (fun _ : ℕ => (0 : WeakSpace ℂ H)) atTop (𝓝 (toWeakSpace ℂ H y)) := by
    simpa [Function.comp_def, A, v, Nat.unpair_pair] using h'
  exact (toWeakSpace ℂ H).injective (by simpa using (tendsto_nhds_unique hz tendsto_const_nhds))

noncomputable def D : Submodule ℂ H where
  carrier := {x | (x, 0) ∈ weakGraph A}
  zero_mem' := ⟨fun _ => 0, by simpa using tendsto_const_nhds, by simpa using tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨u, hu, hu'⟩ ⟨w, hw, hw'⟩
    exact ⟨fun n => u n + w n, by simpa using hu.add hw, by simpa using hu'.add hw'⟩
  smul_mem' := by
    rintro c x ⟨u, hu, hu'⟩
    exact ⟨fun n => c • u n, by simpa using hu.const_smul c, by simpa using hu'.const_smul c⟩

lemma inner_v (n : ℕ) (x : H) (hn : n.unpair.1 ≠ 0) :
    inner ℂ (v n) x = (n.unpair.1 : ℂ) * x (.inl n.unpair.1) + x (.inr n) := by
  simp [v, hn, e, inner_add_left, inner_smul_left, lp.inner_single_left, RCLike.inner_apply, mul_comm]

lemma coord_bound (x : H) (hx : x ∈ D) : ∃ C : ℝ, ∀ k : ℕ, ‖(k : ℂ) * x (.inl k)‖ ≤ C := by
  obtain ⟨u, hu, hw⟩ := hx
  obtain ⟨C, hC⟩ := weak_bound hu
  obtain ⟨M, hM⟩ := weak_bound hw
  refine ⟨M+C, fun k => ?_⟩
  by_cases hk : k = 0
  · subst k
    simpa using add_nonneg ((norm_nonneg _).trans (hM 0)) ((norm_nonneg _).trans (hC 0))
  have h := (weak_iff.mp hu (lp.evalCLM ℂ (fun _ : ℕ ⊕ ℕ => ℂ) 2 (.inl k))).comp (pair_top k)
  have ht : Tendsto (fun m => ‖(k : ℂ) * u (Nat.pair k m) (.inl k)‖) atTop
      (𝓝 ‖(k : ℂ) * x (.inl k)‖) := (h.const_mul (k : ℂ)).norm
  apply le_of_tendsto' ht
  intro m
  let n := Nat.pair k m
  have hn : n.unpair.1 = k := by simp [n, Nat.unpair_pair]
  have hv : v n (.inr n) = 1 := by
    rw [v, hn, if_neg hk]
    change (k : ℂ) * e (.inl k) (.inr n) + e (.inr n) (.inr n) = 1
    simp [e, lp.single_apply]
  have heq : A n (u n) (.inr n) = (k : ℂ) * u n (.inl k) + u n (.inr n) := by
    simp [A, rankOne_apply, lp.coeFn_smul, hv, inner_v n (u n) (hn ▸ hk), hn]
  have h1 := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (A n (u n)) (.inr n)).trans (hM n)
  have h2 := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u n) (.inr n)).trans (hC n)
  rw [heq] at h1
  change ‖(k : ℂ) * u n (.inl k)‖ ≤ M+C
  calc
    _ = ‖((k : ℂ) * u n (.inl k) + u n (.inr n)) - u n (.inr n)‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)

lemma eval_right_zero (x : H) : Tendsto (fun n : ℕ => ‖x (.inr n)‖) atTop (𝓝 0) := by
  have h := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).summable.tendsto_cofinite_zero
  have ht := h.comp (Nat.cofinite_eq_atTop ▸ (Sum.inr_injective : Function.Injective (Sum.inr : ℕ → ℕ ⊕ ℕ)).tendsto_cofinite)
  simpa [Function.comp_def, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))] using ht.norm

lemma weak_moving (c : ℕ → ℂ) (C : ℝ) (hc : ∀ n, ‖c n‖ ≤ C) :
    Tendsto (fun n => toWeakSpace ℂ H (c n • e (.inr n))) atTop (𝓝 (toWeakSpace ℂ H 0)) := by
  apply weak_iff.mpr
  intro f
  let y := (toDual ℂ H).symm f
  have hf (n : ℕ) : ‖f (c n • e (.inr n))‖ = ‖c n‖ * ‖y (.inr n)‖ := by
    rw [map_smul, norm_smul]
    congr 1
    calc
      ‖f (e (.inr n))‖ = ‖inner ℂ y (e (.inr n))‖ := by
        rw [show inner ℂ y (e (.inr n)) = f (e (.inr n)) from toDual_symm_apply]
      _ = _ := by simp [e, lp.inner_single_right, RCLike.inner_apply]
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using (eval_right_zero y).const_mul C)
  rw [hf]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

lemma single_mem (i : ℕ ⊕ ℕ) (a : ℂ) : lp.single 2 i a ∈ D := by
  let x : H := lp.single 2 i a
  let c : ℕ → ℂ := fun n => (n.unpair.1 : ℂ) * x (.inl n.unpair.1) + x (.inr n)
  have hc : ∃ C : ℝ, ∀ n, ‖c n‖ ≤ C := by
    cases i with
    | inl k =>
      refine ⟨‖(k : ℂ) * a‖, fun n => ?_⟩
      by_cases hn : n.unpair.1 = k <;> simp [c, x, lp.single_apply, hn] <;> positivity
    | inr k =>
      refine ⟨‖a‖, fun n => ?_⟩
      by_cases hn : n = k <;> simp [c, x, lp.single_apply, hn]
  obtain ⟨C, hC⟩ := hc
  refine ⟨fun n => x - c n • e (.inr n), ?_, ?_⟩
  · simpa using tendsto_const_nhds.sub (weak_moving c C hC)
  · have hz (n : ℕ) : A n (x - c n • e (.inr n)) = 0 := by
      by_cases hn : n.unpair.1 = 0
      · simp [A, v, hn]
      · rw [A, rankOne_apply, inner_v _ _ hn]
        have hp : (n.unpair.1 : ℂ) * (x - c n • e (.inr n)) (.inl n.unpair.1) +
            (x - c n • e (.inr n)) (.inr n) = 0 := by
          change (n.unpair.1 : ℂ) * (x (.inl n.unpair.1) - c n * e (.inr n) (.inl n.unpair.1)) +
            (x (.inr n) - c n * e (.inr n) (.inr n)) = 0
          simp [e, lp.single_apply, c] <;> ring
        rw [hp, zero_smul]
    simp [hz]

lemma dense_D : Dense (D : Set H) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  exact Eventually.of_forall fun s => D.sum_mem fun i hi => single_mem i (x i)

lemma not_closed_D : ¬ IsClosed (D : Set H) := by
  intro h
  have hx (x : H) : x ∈ D := by
    have hxd := dense_D x
    rw [h.closure_eq] at hxd
    exact hxd
  let g : ℕ → H →L[ℂ] ℂ := fun k => (k : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ⊕ ℕ => ℂ) 2 (.inl k)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) (fun x => coord_bound x (hx x))
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hb := (g k).le_opNorm (e (.inl k))
  have hn : ‖e (.inl k)‖ = 1 := by simp [e, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]
  have he : ‖g k (e (.inl k))‖ = k := by
    change ‖(k : ℂ) * e (.inl k) (.inl k)‖ = (k : ℝ)
    simp [e, lp.single_apply]
  rw [hn, mul_one, he] at hb
  exact hk.not_ge (hb.trans (hC k))

end OMA.P_mo_105792

open OMA.P_mo_105792

theorem OMA.solution : type_of% @OMA.S_mo_105792.main := by
  let B : H →ₗ.[ℂ] H := ⟨D, 0⟩
  have hg (p : H × H) : p ∈ B.graph ↔ p.1 ∈ D ∧ p.2 = 0 := by
    rw [LinearPMap.mem_graph_iff]
    simp [B, eq_comm (a := (0 : H))]
  refine ⟨A, B, fun n => isSymmetric_rankOne_self _, dense_D, ?_, ?_⟩
  · ext ⟨x,y⟩
    rw [SetLike.mem_coe, hg]
    constructor
    · rintro ⟨u, hu, hy⟩
      have hyz : y = 0 := output_zero hy
      subst y
      exact ⟨⟨u, hu, hy⟩, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact hx
  · intro h
    apply not_closed_D
    have hh := h.preimage (continuous_id.prodMk (continuous_const : Continuous (fun _ : H => (0 : H))))
    convert hh using 1
    ext x
    simpa using (hg (x,0)).symm
