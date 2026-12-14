import OMAStatements.S_mo_189113
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma deriv_radial_inv {ε c r : ℝ} (hc : 0 ≤ c) (hpos : 0 < c + r ^ 2) :
    HasDerivAt (fun s : ℝ => ε / Real.sqrt (c + s ^ 2))
      (-(ε * r) * (c + r ^ 2) ^ (-(3 / 2 : ℝ))) r := by
  have hsq : HasDerivAt (fun s : ℝ => c + s ^ 2) (2 * r) r := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * r ^ (2 - 1) * 1) r :=
      (hasDerivAt_id r).pow 2
    exact (h1.const_add c).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun s : ℝ => (c + s ^ 2) ^ (-(1 / 2 : ℝ)))
      (2 * r * (-(1 / 2 : ℝ)) * (c + r ^ 2) ^ (-(1 / 2 : ℝ) - 1)) r :=
    hsq.rpow_const (Or.inl hpos.ne')
  have hmul := hrpow.const_mul ε
  have hfun : (fun s : ℝ => ε * (c + s ^ 2) ^ (-(1 / 2 : ℝ))) =
      (fun s : ℝ => ε / Real.sqrt (c + s ^ 2)) := by
    ext s
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity : (0 : ℝ) ≤ c + s ^ 2), ← div_eq_mul_inv]
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have he : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  rw [he]
  ring

private lemma second_deriv_radial_inv {ε c r : ℝ} (hc : 0 ≤ c) (hpos : 0 < c + r ^ 2) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => ε / Real.sqrt (c + t ^ 2)) s) r =
      ε * (3 * r ^ 2 - (c + r ^ 2)) * (c + r ^ 2) ^ (-(5 / 2 : ℝ)) := by
  have hev : (fun s : ℝ => deriv (fun t : ℝ => ε / Real.sqrt (c + t ^ 2)) s) =ᶠ[nhds r]
      (fun s : ℝ => -(ε * s) * (c + s ^ 2) ^ (-(3 / 2 : ℝ))) := by
    have hcont : Continuous (fun s : ℝ => c + s ^ 2) := continuous_const.add (continuous_id.pow 2)
    have hopen : IsOpen {s : ℝ | 0 < c + s ^ 2} := isOpen_lt continuous_const hcont
    filter_upwards [hopen.mem_nhds hpos] with s hs
    exact (deriv_radial_inv hc hs).deriv
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hsq : HasDerivAt (fun s : ℝ => c + s ^ 2) (2 * r) r := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * r ^ (2 - 1) * 1) r :=
      (hasDerivAt_id r).pow 2
    exact (h1.const_add c).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun s : ℝ => (c + s ^ 2) ^ (-(3 / 2 : ℝ)))
      (2 * r * (-(3 / 2 : ℝ)) * (c + r ^ 2) ^ (-(3 / 2 : ℝ) - 1)) r :=
    hsq.rpow_const (Or.inl hpos.ne')
  have hlin : HasDerivAt (fun s : ℝ => -(ε * s)) (-ε) r := by
    have h1 : HasDerivAt (fun s : ℝ => (-ε) * s) ((-ε) * 1) r := (hasDerivAt_id r).const_mul (-ε)
    have h2 : (fun s : ℝ => (-ε) * s) = (fun s : ℝ => -(ε * s)) := by ext s; ring
    rw [h2] at h1
    exact h1.congr_deriv (by ring)
  have hprod : HasDerivAt (fun s : ℝ => -(ε * s) * (c + s ^ 2) ^ (-(3 / 2 : ℝ)))
      (-ε * (c + r ^ 2) ^ (-(3 / 2 : ℝ)) +
        -(ε * r) * (2 * r * (-(3 / 2 : ℝ)) * (c + r ^ 2) ^ (-(3 / 2 : ℝ) - 1))) r :=
    hlin.mul hrpow
  rw [hprod.deriv]
  have he1 : (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) := by norm_num
  have he2 : (c + r ^ 2) ^ (-(3 / 2 : ℝ)) = (c + r ^ 2) * (c + r ^ 2) ^ (-(5 / 2 : ℝ)) := by
    conv_lhs => rw [show (-(3 / 2 : ℝ)) = 1 + (-(5 / 2 : ℝ)) by norm_num]
    rw [Real.rpow_add hpos, Real.rpow_one]
  rw [he1, he2]
  ring

private lemma norm_toLp_e0 (a : ℝ) :
    ‖WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then a else 0)‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖(if i = 0 then a else 0)‖ ^ 2 = a ^ 2 := by
    rw [Fin.sum_univ_three]
    simp
  rw [hsum, Real.sqrt_sq_eq_abs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189113.main) := by
  rintro ⟨F, hFpos, hFbound⟩
  have hF11 : 0 < F 1 1 := hFpos 1 1 one_pos one_pos
  set ε : ℝ := F 1 1 / 2 with hε_def
  have hε_pos : 0 < ε := by positivity
  set Ω : Set (EuclideanSpace ℝ (Fin 3)) := {x | ε < ‖x‖} with hΩ_def
  set u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ε / ‖x‖ with hu_def
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hfr_sub : ∀ x ∈ frontier Ω, ‖x‖ = ε := by
    intro x hx
    have hcl : x ∈ closure Ω := hx.1
    have hnot : x ∉ Ω := by
      simpa [hΩ_open.interior_eq] using hx.2
    have hle : ‖x‖ ≤ ε := not_lt.mp hnot
    have hge : ε ≤ ‖x‖ := by
      have hsub : Ω ⊆ {y : EuclideanSpace ℝ (Fin 3) | ε ≤ ‖y‖} := fun y (hy : ε < ‖y‖) => le_of_lt hy
      have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 3) | ε ≤ ‖y‖} :=
        isClosed_le continuous_const continuous_norm
      exact closure_minimal hsub hclosed hcl
    exact le_antisymm hle hge
  have hu_fr : ∀ x ∈ frontier Ω, u x = 1 := by
    intro x hx
    simp only [hu_def, hfr_sub x hx]
    exact div_self hε_pos.ne'
  have hu_range : ∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ 1 := by
    intro x hx
    have hnx : 0 < ‖x‖ := lt_trans hε_pos hx
    refine ⟨div_nonneg hε_pos.le hnx.le, ?_⟩
    exact (div_le_one hnx).mpr (le_of_lt hx)
  have hu_harm : ∀ x ∈ Ω,
      ∑ i : Fin 3,
        deriv (fun s => deriv (fun r => u (WithLp.toLp 2 (Function.update x.ofLp i r))) s)
          (x.ofLp i) = 0 := by
    intro x hx
    have hnx : 0 < ‖x‖ := lt_trans hε_pos hx
    have hnx2 : 0 < ∑ j : Fin 3, (x.ofLp j) ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ∑ j : Fin 3, (x.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
        simp [Real.norm_eq_abs, sq_abs]
      linarith [sq_pos_of_pos hnx]
    have hterm : ∀ i : Fin 3,
        deriv (fun s => deriv (fun r => u (WithLp.toLp 2 (Function.update x.ofLp i r))) s)
          (x.ofLp i) =
        ε * (3 * (x.ofLp i) ^ 2 - ∑ j : Fin 3, (x.ofLp j) ^ 2) *
          (∑ j : Fin 3, (x.ofLp j) ^ 2) ^ (-(5 / 2 : ℝ)) := by
      intro i
      set c : ℝ := ∑ j ∈ Finset.univ.erase i, (x.ofLp j) ^ 2 with hc_def
      have hc0 : 0 ≤ c := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hcsum : c + (x.ofLp i) ^ 2 = ∑ j : Fin 3, (x.ofLp j) ^ 2 := by
        rw [hc_def, add_comm]
        exact Finset.add_sum_erase Finset.univ (fun j => (x.ofLp j) ^ 2) (Finset.mem_univ i)
      have hfun : (fun r : ℝ => u (WithLp.toLp 2 (Function.update x.ofLp i r))) =
          (fun r : ℝ => ε / Real.sqrt (c + r ^ 2)) := by
        ext r
        simp only [hu_def, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
        congr 2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hfun, second_deriv_radial_inv hc0 (by linarith), hcsum]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsum_zero : ∑ i : Fin 3, (3 * (x.ofLp i) ^ 2 - ∑ j : Fin 3, (x.ofLp j) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin]
      simp
    rw [hsum_zero, mul_zero, zero_mul]
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then ε else 0)
  set x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then 1 + ε else 0)
  have hy₀_norm : ‖y₀‖ = ε := by
    rw [norm_toLp_e0, abs_of_pos hε_pos]
  have hx₀_norm : ‖x₀‖ = 1 + ε := by
    rw [norm_toLp_e0, abs_of_pos (by linarith)]
  have hx₀_mem : x₀ ∈ Ω := by
    change ε < ‖x₀‖
    linarith
  have hy₀_fr : y₀ ∈ frontier Ω := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      set z : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then ε + δ / 2 else 0)
      refine ⟨z, ?_, ?_⟩
      · change ε < ‖z‖
        rw [norm_toLp_e0, abs_of_pos (by linarith)]
        linarith
      · rw [dist_eq_norm]
        have hsub : y₀ - z = WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then -(δ / 2) else 0) := by
          ext i; fin_cases i <;> simp [y₀, z]
        rw [hsub, norm_toLp_e0, abs_neg, abs_of_pos (by linarith)]
        linarith
    · rw [hΩ_open.interior_eq]
      change ¬ (ε < ‖y₀‖)
      linarith
  have hdist : Metric.infDist x₀ (frontier Ω) = 1 := by
    apply le_antisymm
    · have hle := Metric.infDist_le_dist_of_mem (x := x₀) hy₀_fr
      have hxy : dist x₀ y₀ = 1 := by
        rw [dist_eq_norm]
        have hsub : x₀ - y₀ = WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0) := by
          ext i; fin_cases i <;> simp [x₀, y₀]
        rw [hsub, norm_toLp_e0, abs_one]
      linarith
    · rw [Metric.le_infDist ⟨y₀, hy₀_fr⟩]
      intro y hy
      have hny : ‖y‖ = ε := hfr_sub y hy
      have htri : ‖x₀‖ - ‖y‖ ≤ ‖x₀ - y‖ := norm_sub_norm_le x₀ y
      rw [dist_eq_norm]
      linarith
  have hbound := hFbound Ω u hΩ_open hu_fr hu_range hu_harm 1 one_pos x₀ hx₀_mem
  rw [hdist] at hbound
  simp only [hu_def, hx₀_norm] at hbound
  have hlt : ε / (1 + ε) < F 1 1 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + ε), hε_def]
    nlinarith
  linarith
