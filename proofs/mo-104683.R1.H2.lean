import OMAReductions.R_mo_104683_R1

namespace OMA.P_mo_104683_R1_H2

open Filter Set
open scoped BigOperators ENNReal Topology

private noncomputable def vec (r : ℝ≥0∞) (s : Finset ℕ) (c : ℕ → ℝ) :
    lp (fun _ : ℕ => ℝ) r :=
  ∑ i ∈ s, lp.single r i (c i)

private lemma vec_apply (r : ℝ≥0∞) (s : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) :
    (vec r s c) j = if j ∈ s then c j else 0 := by
  simp only [vec, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij
      exact Pi.single_eq_of_ne' hij _
    · intro hns
      exact False.elim (hns hj)
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro i hi
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      exact Pi.single_eq_of_ne hij _

private lemma vec_restrict_eq (r : ℝ≥0∞) {F U : Finset ℕ} (hFU : F ⊆ U) (c : ℕ → ℝ) :
    vec r U (fun i => if i ∈ F then c i else 0) = vec r F c := by
  apply lp.ext
  funext j
  simp only [vec_apply]
  by_cases hjF : j ∈ F
  · simp [hjF, hFU hjF]
  · by_cases hjU : j ∈ U <;> simp [hjF, hjU]

private lemma vec2_eq_smul_single (A : Finset ℕ) (c : ℕ → ℝ) :
    vec 2 A c = ∑ i ∈ A, c i • lp.single 2 i (1 : ℝ) := by
  unfold vec
  apply Finset.sum_congr rfl
  intro i _
  apply lp.ext
  funext j
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
  split_ifs <;> ring

private lemma cut_count {U : Finset ℕ} {i j : ℕ} (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    (4 : ℝ) * ((U.powerset.filter (fun A => i ∈ A ∧ j ∉ A)).card : ℝ) =
      (2 : ℝ) ^ U.card := by
  classical
  let W : Finset ℕ := (U.erase i).erase j
  have hiW : i ∉ W := by
    simp [W]
  have hbij : (W.powerset).card = (U.powerset.filter (fun A => i ∈ A ∧ j ∉ A)).card := by
    refine Finset.card_bij (fun B _ => insert i B) ?_ ?_ ?_
    · intro B hB
      have hBW : B ⊆ W := Finset.mem_powerset.mp hB
      have hBU : B ⊆ U := fun z hz =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hBW hz))
      have hjB : j ∉ B := fun hz => (Finset.mem_erase.mp (hBW hz)).1 rfl
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hi hBU, Finset.mem_insert_self i B, ?_⟩
      rw [Finset.mem_insert]
      rintro (hji | hjB')
      · exact hij hji.symm
      · exact hjB hjB'
    · intro B₁ hB₁ B₂ hB₂ heq
      have hi₁ : i ∉ B₁ := fun h => hiW ((Finset.mem_powerset.mp hB₁) h)
      have hi₂ : i ∉ B₂ := fun h => hiW ((Finset.mem_powerset.mp hB₂) h)
      have h' := congrArg (fun S : Finset ℕ => S.erase i) heq
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using h'
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      rcases hA with ⟨hAU, hiA, hjA⟩
      refine ⟨A.erase i, ?_, Finset.insert_erase hiA⟩
      rw [Finset.mem_powerset]
      intro z hz
      obtain ⟨hzi, hzA⟩ := Finset.mem_erase.mp hz
      have hzj : z ≠ j := fun h => hjA (h ▸ hzA)
      exact Finset.mem_erase.mpr ⟨hzj, Finset.mem_erase.mpr ⟨hzi, hAU hzA⟩⟩
  have hj_er : j ∈ U.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hcard1 : (U.erase i).card + 1 = U.card := Finset.card_erase_add_one hi
  have hcard2 : W.card + 1 = (U.erase i).card := Finset.card_erase_add_one hj_er
  have hU_eq : U.card = W.card + 2 := by omega
  have hnat : 4 * (U.powerset.filter (fun A => i ∈ A ∧ j ∉ A)).card = 2 ^ U.card := by
    rw [← hbij, Finset.card_powerset, hU_eq, pow_add]
    ring
  exact_mod_cast hnat

set_option maxHeartbeats 3000000 in
private lemma cut_decomp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2)
    (U : Finset ℕ) (c : ℕ → ℝ) :
    (2 : ℝ) ^ U.card • vec p U (T (vec 2 U c)) =
      (2 : ℝ) ^ U.card • vec p U (fun i => c i * (T (lp.single 2 i 1)) i) +
        (4 : ℝ) • ∑ A ∈ U.powerset, vec p (U \ A) (T (vec 2 A c)) := by
  classical
  have hT_apply (A : Finset ℕ) (j : ℕ) :
      (T (vec 2 A c)) j = ∑ i ∈ A, c i * (T (lp.single 2 i (1 : ℝ))) j := by
    rw [vec2_eq_smul_single A c, map_sum]
    simp only [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  apply lp.ext
  funext j
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_sum, Finset.sum_apply, vec_apply]
  by_cases hj : j ∈ U
  · simp only [if_pos hj, hT_apply U j]
    have hsum_A (A : Finset ℕ) (hAU : A ⊆ U) :
        (∑ i ∈ A, c i * (T (lp.single 2 i 1)) j) =
          ∑ i ∈ U, (if i ∈ A then (1 : ℝ) else 0) * (c i * (T (lp.single 2 i 1)) j) := by
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      congr 1
      ext i
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨hAU h, h⟩, fun h => h.2⟩
    have hoff : (∑ A ∈ U.powerset, if j ∈ U \ A then (T (vec 2 A c)) j else 0) =
        ∑ i ∈ U, ((U.powerset.filter (fun A => i ∈ A ∧ j ∉ A)).card : ℝ) *
          (c i * (T (lp.single 2 i 1)) j) := by
      have hstep1 : (∑ A ∈ U.powerset, if j ∈ U \ A then (T (vec 2 A c)) j else 0) =
          ∑ A ∈ U.powerset, ∑ i ∈ U,
            (if i ∈ A ∧ j ∉ A then (1 : ℝ) else 0) * (c i * (T (lp.single 2 i 1)) j) := by
        apply Finset.sum_congr rfl
        intro A hA
        have hAU : A ⊆ U := Finset.mem_powerset.mp hA
        have hjs : j ∈ U \ A ↔ j ∉ A := by simp [hj]
        rw [if_congr hjs rfl rfl, hT_apply A j, hsum_A A hAU]
        by_cases hjA : j ∉ A
        · simp [hjA]
        · push Not at hjA
          rw [if_neg (not_not.mpr hjA)]
          symm
          apply Finset.sum_eq_zero
          intro i _
          simp [hjA]
      rw [hstep1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul]
      congr 1
      simp only [Finset.sum_boole]
    rw [hoff, Finset.mul_sum, Finset.mul_sum]
    have hsplit : (∑ i ∈ U, (2 : ℝ) ^ U.card * (c i * (T (lp.single 2 i 1)) j)) =
        (2 : ℝ) ^ U.card * (c j * (T (lp.single 2 j 1)) j) +
          ∑ i ∈ U, 4 * (((U.powerset.filter (fun A => i ∈ A ∧ j ∉ A)).card : ℝ) *
            (c i * (T (lp.single 2 i 1)) j)) := by
      have hterm (i : ℕ) (hi : i ∈ U) :
          4 * (((U.powerset.filter (fun A => i ∈ A ∧ j ∉ A)).card : ℝ) *
            (c i * (T (lp.single 2 i 1)) j)) =
          if i = j then 0 else (2 : ℝ) ^ U.card * (c i * (T (lp.single 2 i 1)) j) := by
        by_cases hij : i = j
        · subst hij
          simp
        · rw [if_neg hij, ← mul_assoc, cut_count hi hj hij]
      calc (∑ i ∈ U, (2 : ℝ) ^ U.card * (c i * (T (lp.single 2 i 1)) j))
          = ∑ i ∈ U, ((if i = j then (2 : ℝ) ^ U.card * (c i * (T (lp.single 2 i 1)) j) else 0) +
              (if i = j then 0 else (2 : ℝ) ^ U.card * (c i * (T (lp.single 2 i 1)) j))) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hij : i = j <;> simp [hij]
        _ = (∑ i ∈ U, if i = j then (2 : ℝ) ^ U.card * (c i * (T (lp.single 2 i 1)) j) else 0) +
            ∑ i ∈ U, (if i = j then 0 else (2 : ℝ) ^ U.card * (c i * (T (lp.single 2 i 1)) j)) :=
            Finset.sum_add_distrib
        _ = (2 : ℝ) ^ U.card * (c j * (T (lp.single 2 j 1)) j) +
            ∑ i ∈ U, 4 * (((U.powerset.filter (fun A => i ∈ A ∧ j ∉ A)).card : ℝ) *
              (c i * (T (lp.single 2 i 1)) j)) := by
            congr 1
            · rw [Finset.sum_ite_eq' U j]
              simp [hj]
            · symm
              exact Finset.sum_congr rfl hterm
    exact hsplit
  · simp only [if_neg hj, mul_zero, zero_add]
    have hzero : (∑ A ∈ U.powerset, if j ∈ U \ A then (T (vec 2 A c)) j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro A _
      have hns : j ∉ U \ A := fun h => hj (Finset.mem_sdiff.mp h).1
      simp [hns]
    rw [hzero, mul_zero]

private lemma norm_vec_mono_set {p : ℝ≥0∞} [Fact (1 ≤ p)] (hq : 0 < p.toReal)
    {A U : Finset ℕ} (hAU : A ⊆ U) (c : ℕ → ℝ) :
    ‖vec p A c‖ ≤ ‖vec p U c‖ := by
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq]
  rw [vec, vec, lp.norm_sum_single hq, lp.norm_sum_single hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hAU (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)

private lemma norm_vec_mono_val {p : ℝ≥0∞} [Fact (1 ≤ p)] (hq : 0 < p.toReal)
    (U : Finset ℕ) {d c : ℕ → ℝ} (hdc : ∀ i ∈ U, ‖d i‖ ≤ ‖c i‖) :
    ‖vec p U d‖ ≤ ‖vec p U c‖ := by
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq]
  rw [vec, vec, lp.norm_sum_single hq, lp.norm_sum_single hq]
  exact Finset.sum_le_sum (fun i hi => Real.rpow_le_rpow (norm_nonneg _) (hdc i hi) hq.le)

private lemma norm_vec_le_inclusion {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hq : 0 < p.toReal)
    (x : lp (fun _ : ℕ => ℝ) 2) (F : Finset ℕ) :
    ‖vec p F x‖ ≤ ‖lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) hp x‖ := by
  let y := lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) hp x
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq]
  rw [vec, lp.norm_sum_single hq]
  exact lp.sum_rpow_le_norm_rpow hq y F

set_option maxHeartbeats 4000000 in
theorem h2_proof :
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p), p ≠ ⊤ →
    ∀ T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2, ‖T‖ ≤ 1 →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : Finset ℕ), Disjoint s t → ∀ c : ℕ → ℝ,
        ‖vec p t (T (vec 2 s c))‖ ≤ C * ‖vec p s c‖) →
      ∃ C : ℝ, ∀ x, ‖lp.linearMapOfLE ℝ _ hp (T x)‖ ≤ C * ‖lp.linearMapOfLE ℝ _ hp x‖ := by
  intro p _ hp hfin T hT ⟨C, hC0, hC⟩
  have hp0 : p ≠ 0 := by
    have : (0 : ℝ≥0∞) < 2 := by norm_num
    exact (this.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hfin
  have hdiag_entry (i : ℕ) : ‖(T (lp.single 2 i (1 : ℝ))) i‖ ≤ 1 := by
    let ei : lp (fun _ : ℕ => ℝ) 2 := lp.single 2 i (1 : ℝ)
    have h1 : ‖(T ei) i‖ ≤ ‖T ei‖ :=
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (T ei) i
    have h2 : ‖T ei‖ ≤ ‖T‖ * ‖ei‖ := T.le_opNorm ei
    have h3 : ‖ei‖ = 1 := by
      dsimp only [ei]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      norm_num
    rw [h3, mul_one] at h2
    exact h1.trans (h2.trans hT)
  have hfinite_sq (U : Finset ℕ) (c : ℕ → ℝ) :
      ‖vec p U (T (vec 2 U c))‖ ≤ (1 + 4 * C) * ‖vec p U c‖ := by
    let M : ℝ := (2 : ℝ) ^ U.card
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hid := cut_decomp p T U c
    have hnorm_id : ‖M • vec p U (T (vec 2 U c))‖ ≤
        ‖M • vec p U (fun i => c i * (T (lp.single 2 i 1)) i)‖ +
          ‖(4 : ℝ) • ∑ A ∈ U.powerset, vec p (U \ A) (T (vec 2 A c))‖ := by
      rw [hid]
      exact norm_add_le _ _
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos,
      show |(4 : ℝ)| = 4 by norm_num] at hnorm_id
    have hdiag_bd : ‖vec p U (fun i => c i * (T (lp.single 2 i 1)) i)‖ ≤ ‖vec p U c‖ := by
      apply norm_vec_mono_val hq U
      intro i _
      rw [norm_mul]
      calc ‖c i‖ * ‖(T (lp.single 2 i 1)) i‖ ≤ ‖c i‖ * 1 :=
            mul_le_mul_of_nonneg_left (hdiag_entry i) (norm_nonneg _)
        _ = ‖c i‖ := mul_one _
    have hsum_bd : ‖∑ A ∈ U.powerset, vec p (U \ A) (T (vec 2 A c))‖ ≤
        M * (C * ‖vec p U c‖) := by
      calc ‖∑ A ∈ U.powerset, vec p (U \ A) (T (vec 2 A c))‖
          ≤ ∑ A ∈ U.powerset, ‖vec p (U \ A) (T (vec 2 A c))‖ := norm_sum_le _ _
        _ ≤ ∑ _A ∈ U.powerset, C * ‖vec p U c‖ := by
            apply Finset.sum_le_sum
            intro A hA
            have hAU : A ⊆ U := Finset.mem_powerset.mp hA
            have hdisj : Disjoint A (U \ A) := disjoint_sdiff_self_right
            exact (hC A (U \ A) hdisj c).trans
              (mul_le_mul_of_nonneg_left (norm_vec_mono_set hq hAU c) hC0)
        _ = M * (C * ‖vec p U c‖) := by
            simp [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, M]
    have hcomb : M * ‖vec p U (T (vec 2 U c))‖ ≤ M * ((1 + 4 * C) * ‖vec p U c‖) := by
      have h1 : M * ‖vec p U (fun i => c i * (T (lp.single 2 i 1)) i)‖ ≤ M * ‖vec p U c‖ :=
        mul_le_mul_of_nonneg_left hdiag_bd hM_pos.le
      have h2 : 4 * ‖∑ A ∈ U.powerset, vec p (U \ A) (T (vec 2 A c))‖ ≤
          4 * (M * (C * ‖vec p U c‖)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by norm_num)
      linarith
    exact le_of_mul_le_mul_left hcomb hM_pos
  refine ⟨1 + 4 * C, fun x => ?_⟩
  let e := lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) hp
  have hF_bd (F : Finset ℕ) : ‖e (T (vec 2 F x))‖ ≤ (1 + 4 * C) * ‖e x‖ := by
    classical
    let y : lp (fun _ : ℕ => ℝ) p := e (T (vec 2 F x))
    have hG_bd (G : Finset ℕ) : ‖∑ j ∈ G, lp.single p j (y j)‖ ≤ (1 + 4 * C) * ‖e x‖ := by
      let U : Finset ℕ := F ∪ G
      let c : ℕ → ℝ := fun i => if i ∈ F then x i else 0
      have h2eq : vec 2 U c = vec 2 F x := vec_restrict_eq 2 Finset.subset_union_left x
      have hpeq : vec p U c = vec p F x := vec_restrict_eq p Finset.subset_union_left x
      have hy_eq : (∑ j ∈ G, lp.single p j (y j)) = vec p G (T (vec 2 U c)) := by
        rw [h2eq]
        rfl
      rw [hy_eq]
      calc ‖vec p G (T (vec 2 U c))‖
          ≤ ‖vec p U (T (vec 2 U c))‖ :=
            norm_vec_mono_set hq Finset.subset_union_right _
        _ ≤ (1 + 4 * C) * ‖vec p U c‖ := hfinite_sq U c
        _ = (1 + 4 * C) * ‖vec p F x‖ := by rw [hpeq]
        _ ≤ (1 + 4 * C) * ‖e x‖ :=
            mul_le_mul_of_nonneg_left (norm_vec_le_inclusion hp hq x F) (by linarith)
    have htG : Tendsto (fun G : Finset ℕ => ‖∑ j ∈ G, lp.single p j (y j)‖) atTop (𝓝 ‖y‖) :=
      (continuous_norm.tendsto y).comp (lp.hasSum_single hfin y)
    exact le_of_tendsto' htG hG_bd
  have htF : Tendsto (fun F : Finset ℕ => ‖e (T (vec 2 F x))‖) atTop (𝓝 ‖e (T x)‖) := by
    have hcont : Continuous (fun z : lp (fun _ : ℕ => ℝ) 2 => ‖e (T z)‖) :=
      continuous_norm.comp ((OMA.R_mo_104683_R1.continuous_inclusion hp).comp T.continuous)
    exact (hcont.tendsto x).comp (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  exact le_of_tendsto' htF hF_bd

end OMA.P_mo_104683_R1_H2

theorem OMA.solution : OMA.R_mo_104683_R1.H2 :=
  OMA.P_mo_104683_R1_H2.h2_proof
