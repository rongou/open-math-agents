import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2
(holomorphic exterior inverse expansion h_(j+2) on |beta| < 2/5 and fibre-average identity on
|beta| <= 1/3 for all rho > 3/2).
-/

namespace Erdos114H2Proof

namespace Part2Exterior

open Polynomial Metric Set Filter Topology Finset


section InvertedPoly

/-- Homogenized polynomial H(u, v) = u^n G(v / u) = sum_{k=0}^n a_k u^{n-k} v^k. -/
noncomputable def Hpoly (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * v ^ k

noncomputable def Hpoly_u (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * ((n - k : ℕ) : ℂ) * u ^ (n - k - 1) * v ^ k

noncomputable def Hpoly_v (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * ((k : ℂ) * v ^ (k - 1))

lemma Hpoly_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly n G 0 v = v ^ n := by
  unfold Hpoly
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_v_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly_v n G 0 v = (n : ℂ) * v ^ (n - 1) := by
  unfold Hpoly_v
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_eq_mul_eval {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly n G u v = u ^ n * G.eval (v / u) := by
  unfold Hpoly
  rw [Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]
  have hpow : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
  have huk : u ^ k ≠ 0 := pow_ne_zero k hu
  rw [hpow]
  field_simp [huk]

lemma eval_derivative_eq_sum {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n) (x : ℂ) :
    G.derivative.eval x = ∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1)) := by
  have h1 : HasDerivAt (fun z : ℂ => G.eval z) (G.derivative.eval x) x := G.hasDerivAt x
  have h2 : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k)
      (∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1))) x :=
    HasDerivAt.fun_sum (u := Finset.range (n + 1))
      (A := fun k z => G.coeff k * z ^ k)
      (A' := fun k => G.coeff k * ((k : ℂ) * x ^ (k - 1)))
      (fun k _ => (hasDerivAt_pow k x).const_mul (G.coeff k))
  have heq : (fun z : ℂ => G.eval z) = (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k) := by
    ext z
    exact Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1) z
  rw [heq] at h1
  exact h1.unique h2

lemma Hpoly_v_eq_mul_deriv {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly_v n G u v = u ^ (n - 1) * G.derivative.eval (v / u) := by
  unfold Hpoly_v
  rw [eval_derivative_eq_sum hGd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rw [div_pow]
    have hpow : u ^ (n - 1) = u ^ (n - k) * u ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have huk : u ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hu
    rw [hpow]
    field_simp [huk]

lemma Hpoly_v_ne_zero_of_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hH : Hpoly n G u v = 1) :
    Hpoly_v n G u v ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [Hpoly_zero hGm hGd] at hH
    rw [Hpoly_v_zero hGm hGd]
    have hv0 : v ≠ 0 := by
      intro hv
      rw [hv, zero_pow (by omega)] at hH
      exact zero_ne_one hH
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hv0)
  · rw [Hpoly_eq_mul_eval hGd hu0] at hH
    rw [Hpoly_v_eq_mul_deriv (by omega) hGd hu0]
    refine mul_ne_zero (pow_ne_zero _ hu0) ?_
    intro hroot
    have hle : ‖G.eval (v / u)‖ ≤ 1 := hGcrit (v / u) hroot
    have hu_lt : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hnorm := congr_arg norm hH
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow_lt : ‖u‖ ^ n < 1 := pow_lt_one₀ hu_pos.le hu_lt (by omega)
    have hprod_lt : ‖u‖ ^ n * ‖G.eval (v / u)‖ < 1 := by
      calc ‖u‖ ^ n * ‖G.eval (v / u)‖ ≤ ‖u‖ ^ n * 1 :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg hu_pos.le n)
        _ = ‖u‖ ^ n := mul_one _
        _ < 1 := hpow_lt
    linarith

lemma hasStrictFDerivAt_Hpoly (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => Hpoly n G p.1 p.2)
      (Hpoly_u n G u₀ v₀ • ContinuousLinearMap.fst ℂ ℂ ℂ +
        Hpoly_v n G u₀ v₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasStrictFDerivAt (fun p : ℂ × ℂ => G.coeff k * p.1 ^ (n - k) * p.2 ^ k)
        ((G.coeff k * ((n - k : ℕ) : ℂ) * u₀ ^ (n - k - 1) * v₀ ^ k) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (G.coeff k * u₀ ^ (n - k) * ((k : ℂ) * v₀ ^ (k - 1))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
    intro k _
    have h1 := (hasStrictDerivAt_pow (n - k) u₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h2 := (hasStrictDerivAt_pow k v₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h1c := h1.const_mul (G.coeff k)
    have hmul := h1c.mul h2
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hsum := HasStrictFDerivAt.fun_sum hterm
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Hpoly_u, Hpoly_v,
    Finset.sum_add_distrib, Finset.sum_mul]

/-- Invertible lower-triangular linear map (du, dv) ↦ (du, a * du + b * dv) when b ≠ 0. -/
noncomputable def lowerTriCLE (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun p := (p.1, a * p.1 + b * p.2)
  invFun p := (p.1, b⁻¹ * (p.2 - a * p.1))
  map_add' p q := by
    ext
    · simp
    · simp; ring
  map_smul' c p := by
    ext
    · simp
    · simp; ring
  left_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  right_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  continuous_toFun :=
    continuous_fst.prodMk ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst)))

/-- Invertible scalar multiplication CLE on ℂ. -/
noncomputable def mulCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℂ] ℂ where
  toFun z := c * z
  invFun z := c⁻¹ * z
  map_add' x y := mul_add c x y
  map_smul' a x := by simp [smul_eq_mul]; ring
  left_inv z := by dsimp; field_simp [hc]
  right_inv z := by dsimp; field_simp [hc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

lemma hasStrictFDerivAt_Phi (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) (hb : Hpoly_v n G u₀ v₀ ≠ 0) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => (p.1, Hpoly n G p.1 p.2))
      ((lowerTriCLE (Hpoly_u n G u₀ v₀) (Hpoly_v n G u₀ v₀) hb : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
      (u₀, v₀) := by
  have h := (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀))).prodMk
    (hasStrictFDerivAt_Hpoly n G u₀ v₀)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  ext <;> simp [lowerTriCLE]

/-- Local implicit function theorem for H(u, v) = 1 at any (u₀, v₀) with u₀ ∈ ball 0 1. -/
lemma exists_local_implicit {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hH₀ : Hpoly n G u₀ v₀ = 1) :
    ∃ (δ ε : ℝ) (ψ : ℂ → ℂ),
      0 < δ ∧ 0 < ε ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      ψ u₀ = v₀ ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      (∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ ε, Hpoly n G u v = 1 → v = ψ u) := by
  have hb : Hpoly_v n G u₀ v₀ ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hu₀ hH₀
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, Hpoly n G p.1 p.2)
  have hΦ := hasStrictFDerivAt_Phi n G u₀ v₀ hb
  let e := hΦ.toOpenPartialHomeomorph Φ
  have hsrc : (u₀, v₀) ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source
  have htgt : (u₀, (1 : ℂ)) ∈ e.target := by
    have h1 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
    rw [← h1]
    exact e.map_source hsrc
  have hsrc_open : IsOpen e.source := e.open_source
  rw [Metric.isOpen_iff] at hsrc_open
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hsrc_open (u₀, v₀) hsrc
  have htgt_open : IsOpen e.target := e.open_target
  rw [Metric.isOpen_iff] at htgt_open
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := htgt_open (u₀, (1 : ℂ)) htgt
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.isOpen_iff.mp isOpen_ball u₀ hu₀
  let δ := min (min r₁ r₂) r₃
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  have hδ_sub : ball u₀ δ ⊆ ball (0 : ℂ) 1 :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₃_sub
  let ψ : ℂ → ℂ := fun u => (e.symm (u, (1 : ℂ))).2
  have hmem_tgt : ∀ u ∈ ball u₀ δ, (u, (1 : ℂ)) ∈ e.target := by
    intro u hu
    apply hr₂_sub
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    have h1 : dist u u₀ < δ := Metric.mem_ball.mp hu
    exact max_lt (lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))) hr₂_pos
  have hsymm_eq : ∀ u ∈ ball u₀ δ, e.symm (u, (1 : ℂ)) = (u, ψ u) := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    have hfst : (e.symm (u, (1 : ℂ))).1 = u := congr_arg Prod.fst hri
    exact Prod.ext hfst rfl
  have hH_eq : ∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1 := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    rw [hsymm_eq u hu] at hri
    exact congr_arg Prod.snd hri
  have hψ₀ : ψ u₀ = v₀ := by
    have h1 : e.symm (u₀, (1 : ℂ)) = (u₀, v₀) := by
      have h2 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
      rw [← h2]
      exact e.left_inv hsrc
    exact congr_arg Prod.snd h1
  have hdiff : DifferentiableOn ℂ ψ (ball u₀ δ) := by
    intro u hu
    have hbu : u ∈ ball (0 : ℂ) 1 := hδ_sub hu
    have hbu_H : Hpoly n G u (ψ u) = 1 := hH_eq u hu
    have hbu_v : Hpoly_v n G u (ψ u) ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hbu hbu_H
    have hΦu := hasStrictFDerivAt_Phi n G u (ψ u) hbu_v
    have hinv_fderiv : HasFDerivAt e.symm
        ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v).symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
        (u, (1 : ℂ)) := by
      have hcont : ContinuousAt e.symm (u, (1 : ℂ)) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hmem_tgt u hu))
      have hleft : ∀ᶠ y in nhds (u, (1 : ℂ)), Φ (e.symm y) = y := by
        filter_upwards [e.open_target.mem_nhds (hmem_tgt u hu)] with y hy
        exact e.right_inv hy
      have hΦu' : HasFDerivAt Φ
          ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
          (e.symm (u, (1 : ℂ))) := by
        rw [hsymm_eq u hu]
        exact hΦu.hasFDerivAt
      exact hΦu'.of_local_left_inverse hcont hleft
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => (e.symm (w, (1 : ℂ))).2) u := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w, (1 : ℂ))) u :=
        differentiableAt_id.prodMk (differentiableAt_const (1 : ℂ))
      have h2 : DifferentiableAt ℂ e.symm (u, (1 : ℂ)) := hinv_fderiv.differentiableAt
      exact (differentiableAt_snd (𝕜 := ℂ)).comp u (h2.comp u h1)
    exact hcomp.differentiableWithinAt
  have huniq : ∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ r₁, Hpoly n G u v = 1 → v = ψ u := by
    intro u hu v hv hHuv
    have huv_src : (u, v) ∈ e.source := by
      apply hr₁_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt
        (lt_of_lt_of_le (Metric.mem_ball.mp hu) (le_trans (min_le_left _ _) (min_le_left _ _)))
        (Metric.mem_ball.mp hv)
    have h1 : e.symm (u, (1 : ℂ)) = (u, v) := by
      have h2 : Φ (u, v) = (u, 1) := Prod.ext rfl hHuv
      rw [← h2]
      exact e.left_inv huv_src
    exact (congr_arg Prod.snd h1).symm
  exact ⟨δ, r₁, ψ, hδ_pos, hr₁_pos, hδ_sub, hψ₀, hdiff, hH_eq, huniq⟩

/-- Uniqueness of continuous solutions of H(u, φ u) = 1 on any connected open subset of ball 0 1. -/
lemma eqOn_of_Hpoly_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_sub : U ⊆ ball (0 : ℂ) 1)
    {φ₁ φ₂ : ℂ → ℂ} (hφ₁_cont : ContinuousOn φ₁ U) (hφ₂_cont : ContinuousOn φ₂ U)
    (hφ₁_H : ∀ u ∈ U, Hpoly n G u (φ₁ u) = 1)
    (hφ₂_H : ∀ u ∈ U, Hpoly n G u (φ₂ u) = 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ U) (heq₀ : φ₁ u₀ = φ₂ u₀) :
    EqOn φ₁ φ₂ U := by
  let A : Set ℂ := {u ∈ U | φ₁ u = φ₂ u}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨huU, hueq⟩ := hu
    obtain ⟨δ, ε, ψ, hδ, hε, _, _, _, _, huniq⟩ :=
      exists_local_implicit hn hGm hGd hGcrit (hU_sub huU) (hφ₁_H u huU)
    have h1 : ContinuousAt φ₁ u := hφ₁_cont.continuousAt (hU_open.mem_nhds huU)
    have h2 : ContinuousAt φ₂ u := hφ₂_cont.continuousAt (hU_open.mem_nhds huU)
    have hmem1 : ∀ᶠ w in nhds u, φ₁ w ∈ ball (φ₁ u) ε :=
      h1.eventually (Metric.ball_mem_nhds _ hε)
    have hmem2 : ∀ᶠ w in nhds u, φ₂ w ∈ ball (φ₁ u) ε := by
      rw [hueq]
      exact h2.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hU_open.mem_nhds huU, Metric.ball_mem_nhds u hδ, hmem1, hmem2] with w hwU hwδ hw1 hw2
    refine ⟨hwU, ?_⟩
    rw [huniq w hwδ (φ₁ w) hw1 (hφ₁_H w hwU), huniq w hwδ (φ₂ w) hw2 (hφ₂_H w hwU)]
  have hB_open : IsOpen (U \ A) := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨huU, huA⟩ := hu
    have hne : φ₁ u ≠ φ₂ u := fun h => huA ⟨huU, h⟩
    have h1 : ContinuousAt φ₁ u := hφ₁_cont.continuousAt (hU_open.mem_nhds huU)
    have h2 : ContinuousAt φ₂ u := hφ₂_cont.continuousAt (hU_open.mem_nhds huU)
    have hne_ev : ∀ᶠ w in nhds u, φ₁ w ≠ φ₂ w :=
      ((h1.sub h2).eventually_ne (sub_ne_zero.mpr hne)).mono fun w hw => sub_ne_zero.mp hw
    filter_upwards [hU_open.mem_nhds huU, hne_ev] with w hwU hwne
    exact ⟨hwU, fun h => hwne h.2⟩
  have hsub : U ⊆ A ∪ (U \ A) := fun u hu => by
    by_cases h : u ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩
  have hdisj : (U ∩ (A ∩ (U \ A))).Nonempty → False := by
    rintro ⟨u, _, huA, _, huNA⟩
    exact huNA huA
  intro u hu
  by_contra hne
  have h1 : (U ∩ A).Nonempty := ⟨u₀, hu₀, hu₀, heq₀⟩
  have h2 : (U ∩ (U \ A)).Nonempty := ⟨u, hu, hu, fun h => hne h.2⟩
  exact hdisj (hU_conn A (U \ A) hA_open hB_open hsub h1 h2)

/-- Uniform Cauchy root bound for H(u, v) = 1 on closedBall 0 1. -/
lemma norm_le_of_Hpoly_eq_one {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    {u v : ℂ} (hu : ‖u‖ ≤ 1) (hH : Hpoly n G u v = 1) :
    ‖v‖ ≤ 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ := by
  set M : ℝ := 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖
  have hM_ge : 2 ≤ M := by
    have : 0 ≤ ∑ k ∈ Finset.range n, ‖G.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  by_contra hlt
  push Not at hlt
  have hv_gt1 : 1 < ‖v‖ := by linarith
  have hv_pos : 0 < ‖v‖ := by linarith
  have hsplit : Hpoly n G u v = v ^ n + ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k := by
    unfold Hpoly
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  have hvn : v ^ n = 1 - ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k :=
    eq_sub_of_add_eq (hsplit.symm.trans hH)
  have hnorm_vn : ‖v‖ ^ n ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by
    calc ‖v‖ ^ n = ‖v ^ n‖ := (norm_pow v n).symm
      _ = ‖1 - ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k‖ := by rw [hvn]
      _ ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k‖ := norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k * u ^ (n - k) * v ^ k‖ := by
            rw [norm_one]; gcongr; exact norm_sum_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by
            gcongr with k hk
            rw [norm_mul, norm_mul, norm_pow, norm_pow]
            have hup : ‖u‖ ^ (n - k) ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
            have hvp : ‖v‖ ^ k ≤ ‖v‖ ^ (n - 1) := by
              have hk' : k ≤ n - 1 := by
                have := Finset.mem_range.mp hk
                omega
              exact pow_le_pow_right₀ hv_gt1.le hk'
            calc ‖G.coeff k‖ * ‖u‖ ^ (n - k) * ‖v‖ ^ k
                ≤ ‖G.coeff k‖ * 1 * ‖v‖ ^ (n - 1) := by
                  have h1 : ‖G.coeff k‖ * ‖u‖ ^ (n - k) ≤ ‖G.coeff k‖ * 1 :=
                    mul_le_mul_of_nonneg_left hup (norm_nonneg _)
                  exact mul_le_mul h1 hvp (pow_nonneg hv_pos.le _) (by positivity)
              _ = ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by rw [mul_one]
  have h1_le : (1 : ℝ) ≤ ‖v‖ ^ (n - 1) := one_le_pow₀ hv_gt1.le
  have hbound : 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) < ‖v‖ ^ n := by
    rw [← Finset.sum_mul]
    have hpow_eq : ‖v‖ ^ n = ‖v‖ * ‖v‖ ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [hpow_eq]
    have hcoeff_lt : 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ < ‖v‖ := by linarith
    calc 1 + (∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1)
        ≤ 1 * ‖v‖ ^ (n - 1) + (∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1) := by
          gcongr; linarith
      _ = (1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1) := by ring
      _ < ‖v‖ * ‖v‖ ^ (n - 1) := mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hv_pos _)
  linarith

/-- Radial projection onto sphere 0 R₀ does not increase distance to any point on sphere 0 R₀. -/
lemma norm_radialProj_sub_le {R₀ : ℝ} (hR₀ : 0 < R₀) {u w : ℂ}
    (hu : ‖u‖ = R₀) (hw : R₀ ≤ ‖w‖) :
    ‖((R₀ / ‖w‖ : ℝ) : ℂ) * w - u‖ ≤ ‖w - u‖ := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₀ hw
  set t : ℝ := R₀ / ‖w‖
  have ht_pos : 0 < t := div_pos hR₀ hw_pos
  have htw_norm : ‖(t : ℂ) * w‖ = R₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ R₀ hw_pos.ne'
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq1 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * (w.re * u.re + w.im * u.im) + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hsq2 : ‖(t : ℂ) * w - u‖ ^ 2 =
      ‖(t : ℂ) * w‖ ^ 2 - 2 * (((t : ℂ) * w).re * u.re + ((t : ℂ) * w).im * u.im) + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hsq1, hsq2, htw_norm, hu]
  have hre : ((t : ℂ) * w).re = t * w.re := by simp
  have him : ((t : ℂ) * w).im = t * w.im := by simp
  rw [hre, him]
  have hcs : w.re * u.re + w.im * u.im ≤ ‖w‖ * R₀ := by
    have h1 : (w.re * u.re + w.im * u.im) ^ 2 ≤ (w.re ^ 2 + w.im ^ 2) * (u.re ^ 2 + u.im ^ 2) := by
      nlinarith [sq_nonneg (w.re * u.im - w.im * u.re)]
    have h2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h3 : u.re ^ 2 + u.im ^ 2 = R₀ ^ 2 := by
      rw [← hu, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h2, h3, ← mul_pow] at h1
    exact le_of_sq_le_sq h1 (by positivity)
  have h1mt : 1 - t = (‖w‖ - R₀) / ‖w‖ := by
    dsimp only [t]; field_simp [hw_pos.ne']
  have hnonneg : 0 ≤ (‖w‖ - R₀) * (‖w‖ + R₀) - 2 * (1 - t) * (w.re * u.re + w.im * u.im) := by
    rw [h1mt]
    have hle1 : 2 * ((‖w‖ - R₀) / ‖w‖) * (w.re * u.re + w.im * u.im) ≤
        2 * ((‖w‖ - R₀) / ‖w‖) * (‖w‖ * R₀) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hsimp : 2 * ((‖w‖ - R₀) / ‖w‖) * (‖w‖ * R₀) = (‖w‖ - R₀) * (2 * R₀) := by
      field_simp [hw_pos.ne']
    rw [hsimp] at hle1
    have hle2 : (‖w‖ - R₀) * (2 * R₀) ≤ (‖w‖ - R₀) * (‖w‖ + R₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  linarith

/-- Local extension of a branch φ₀ on ball 0 R₀ across any boundary point u₀ ∈ sphere 0 R₀. -/
lemma exists_boundary_extension {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    {φ₀ : ℂ → ℂ} (hφ₀_diff : DifferentiableOn ℂ φ₀ (ball (0 : ℂ) R₀))
    (hφ₀_H : ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n G u (φ₀ u) = 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R₀) :
    ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) := by
  set M : ℝ := 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖
  have hu₀_norm : ‖u₀‖ = R₀ := by simpa [Metric.mem_sphere] using hu₀
  have hu₀_ball : u₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hu₀_norm]; exact hR₀_lt
  let seq : ℕ → ℂ := fun m => (((1 - 1 / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * u₀
  have hseq_in : ∀ m : ℕ, seq m ∈ ball (0 : ℂ) R₀ := by
    intro m
    rw [mem_ball_zero_iff]
    dsimp only [seq]
    rw [norm_mul, Complex.norm_real, hu₀_norm]
    have hm_pos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1 : 0 < 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
      have : 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m + 2)
      linarith
    have h2 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
      have : 0 < 1 / ((m + 2 : ℕ) : ℝ) := div_pos zero_lt_one hm_pos
      linarith
    rw [Real.norm_of_nonneg h1.le]
    nlinarith
  have hseq_tend : Tendsto seq atTop (nhds u₀) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h0 : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
        have hbase := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hshift : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
          hbase.comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun m => ?_
        push_cast; ring
      simpa using tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun m : ℕ => (((1 - 1 / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) atTop (nhds (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp h1
    simpa [seq, one_mul] using h2.mul_const u₀
  have hφ_mem : ∀ m : ℕ, φ₀ (seq m) ∈ closedBall (0 : ℂ) M := by
    intro m
    rw [mem_closedBall_zero_iff]
    have hm_le : ‖seq m‖ ≤ 1 :=
      le_trans (le_of_lt (mem_ball_zero_iff.mp (hseq_in m))) hR₀_lt.le
    exact norm_le_of_Hpoly_eq_one (by omega) hGm hGd hm_le (hφ₀_H _ (hseq_in m))
  obtain ⟨v₀, _, ns, hns_mono, hns_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hφ_mem
  have hH₀ : Hpoly n G u₀ v₀ = 1 := by
    have hcont_H : Continuous (fun p : ℂ × ℂ => Hpoly n G p.1 p.2) :=
      continuous_finsetSum _ fun k _ =>
        (continuous_const.mul (continuous_fst.pow _)).mul (continuous_snd.pow _)
    have htend_pair : Tendsto (fun j => (seq (ns j), φ₀ (seq (ns j)))) atTop (nhds (u₀, v₀)) :=
      (hseq_tend.comp hns_mono.tendsto_atTop).prodMk_nhds hns_tend
    have htend_H : Tendsto ((fun p : ℂ × ℂ => Hpoly n G p.1 p.2) ∘
        (fun j => (seq (ns j), φ₀ (seq (ns j))))) atTop (nhds (Hpoly n G u₀ v₀)) :=
      (hcont_H.tendsto (u₀, v₀)).comp htend_pair
    have hconst : ((fun p : ℂ × ℂ => Hpoly n G p.1 p.2) ∘
        (fun j => (seq (ns j), φ₀ (seq (ns j))))) = fun _ => (1 : ℂ) := by
      funext j; exact hφ₀_H _ (hseq_in (ns j))
    rw [hconst] at htend_H
    exact tendsto_nhds_unique htend_H tendsto_const_nhds
  obtain ⟨δ, ε, ψ, hδ, hε, hδ_sub, _, hψ_diff, hψ_H, hψ_uniq⟩ :=
    exists_local_implicit hn hGm hGd hGcrit hu₀_ball hH₀
  have hev1 : ∀ᶠ j in atTop, seq (ns j) ∈ ball u₀ δ :=
    (hseq_tend.comp hns_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds u₀ hδ)
  have hev2 : ∀ᶠ j in atTop, φ₀ (seq (ns j)) ∈ ball v₀ ε :=
    hns_tend.eventually (Metric.ball_mem_nhds v₀ hε)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  have heq_j : φ₀ (seq (ns j)) = ψ (seq (ns j)) :=
    hψ_uniq _ hj1 _ hj2 (hφ₀_H _ (hseq_in (ns j)))
  have hagree_int : EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) :=
    eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (0 : ℂ) R₀).inter (convex_ball u₀ δ)).isPreconnected
      (Set.inter_subset_right.trans hδ_sub)
      (hφ₀_diff.continuousOn.mono Set.inter_subset_left)
      (hψ_diff.continuousOn.mono Set.inter_subset_right)
      (fun w hw => hφ₀_H w hw.1)
      (fun w hw => hψ_H w hw.2)
      ⟨hseq_in (ns j), hj1⟩ heq_j
  exact ⟨δ, ψ, hδ, hδ_sub, hψ_diff, hψ_H, hagree_int⟩

/-- Global holomorphic branch φ on ball 0 1 solving H(u, φ u) = 1 with φ 0 = 1. -/
lemma exists_global_branch {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) 1, Hpoly n G u (φ u) = 1 := by
  classical
  let S : Set ℝ := {R : ℝ | 0 < R ∧ R ≤ 1 ∧
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) R) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) R, Hpoly n G u (φ u) = 1}
  have hS_ne : S.Nonempty := by
    have hH0 : Hpoly n G 0 1 = 1 := by rw [Hpoly_zero hGm hGd, one_pow]
    obtain ⟨δ, _, ψ, hδ, _, _, hψ0, hdiff, hH, _⟩ :=
      exists_local_implicit hn hGm hGd hGcrit (Metric.mem_ball_self zero_lt_one) hH0
    refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ψ, ?_, hψ0, ?_⟩
    · exact hdiff.mono (Metric.ball_subset_ball (min_le_left _ _))
    · intro u hu
      exact hH u (Metric.ball_subset_ball (min_le_left _ _) hu)
  have hS_bdd : BddAbove S := ⟨1, fun _ hR => hR.2.1⟩
  let R₀ : ℝ := sSup S
  have hR₀_pos : 0 < R₀ := by
    obtain ⟨R, hR⟩ := hS_ne
    exact lt_of_lt_of_le hR.1 (le_csSup hS_bdd hR)
  have hR₀_le : R₀ ≤ 1 := csSup_le hS_ne fun _ hR => hR.2.1
  have hR₀_mem : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) R₀) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n G u (φ u) = 1 := by
    let φ₀ : ℂ → ℂ := fun u =>
      if h : ∃ R ∈ S, u ∈ ball (0 : ℂ) R then
        (Classical.choose (Classical.choose_spec h).1.2.2) u
      else 0
    have hagree : ∀ R (hR : R ∈ S) (φR : ℂ → ℂ),
        DifferentiableOn ℂ φR (ball (0 : ℂ) R) → φR 0 = 1 →
        (∀ u ∈ ball (0 : ℂ) R, Hpoly n G u (φR u) = 1) →
        EqOn φ₀ φR (ball (0 : ℂ) R) := by
      intro R hR φR hdiffR h0R hHR u hu
      have hex : ∃ R' ∈ S, u ∈ ball (0 : ℂ) R' := ⟨R, hR, hu⟩
      dsimp only [φ₀]
      rw [dif_pos hex]
      let R' := Classical.choose hex
      have hR' : R' ∈ S := (Classical.choose_spec hex).1
      have huR' : u ∈ ball (0 : ℂ) R' := (Classical.choose_spec hex).2
      have hspecR' := Classical.choose_spec hR'.2.2
      have hm_pos : 0 < min R R' := lt_min hR.1 hR'.1
      have hu_min : u ∈ ball (0 : ℂ) (min R R') := by
        rw [mem_ball_zero_iff] at hu huR' ⊢
        exact lt_min hu huR'
      have h0_min : (0 : ℂ) ∈ ball (0 : ℂ) (min R R') := Metric.mem_ball_self hm_pos
      exact eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit isOpen_ball
        (convex_ball (0 : ℂ) (min R R')).isPreconnected
        (Metric.ball_subset_ball (le_trans (min_le_left _ _) hR.2.1))
        (hspecR'.1.continuousOn.mono (Metric.ball_subset_ball (min_le_right _ _)))
        (hdiffR.continuousOn.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (fun w hw => hspecR'.2.2 w (Metric.ball_subset_ball (min_le_right _ _) hw))
        (fun w hw => hHR w (Metric.ball_subset_ball (min_le_left _ _) hw))
        h0_min (hspecR'.2.1.trans h0R.symm) hu_min
    refine ⟨φ₀, ?_, ?_, ?_⟩
    · intro u hu
      have hlt : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
      obtain ⟨R, hR, hltR⟩ := exists_lt_of_lt_csSup hS_ne hlt
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hltR
      have hda : DifferentiableAt ℂ φR u :=
        hdiffR.differentiableAt (isOpen_ball.mem_nhds huR)
      have hda₀ : DifferentiableAt ℂ φ₀ u :=
        hda.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds huR)
          (fun w hw => hagree R hR φR hdiffR h0R hHR hw))
      exact hda₀.differentiableWithinAt
    · obtain ⟨R, hR⟩ := hS_ne
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      rw [hagree R hR φR hdiffR h0R hHR (Metric.mem_ball_self hR.1), h0R]
    · intro u hu
      have hlt : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
      obtain ⟨R, hR, hltR⟩ := exists_lt_of_lt_csSup hS_ne hlt
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hltR
      rw [hagree R hR φR hdiffR h0R hHR huR]
      exact hHR u huR
  by_cases hR₀_eq : R₀ = 1
  · rwa [hR₀_eq] at hR₀_mem
  · exfalso
    have hR₀_lt : R₀ < 1 := lt_of_le_of_ne hR₀_le hR₀_eq
    obtain ⟨φ₀, hφ₀_diff, hφ₀_0, hφ₀_H⟩ := hR₀_mem
    have hext : ∀ u₀ ∈ Metric.sphere (0 : ℂ) R₀,
        ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
          DifferentiableOn ℂ ψ (ball u₀ δ) ∧
          (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
          EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) :=
      fun _ hu₀ => exists_boundary_extension hn hGm hGd hGcrit hR₀_pos hR₀_lt hφ₀_diff hφ₀_H hu₀
    choose δf ψf hδf_pos hδf_sub hψf_diff hψf_H hψf_agree using hext
    have hcov : Metric.sphere (0 : ℂ) R₀ ⊆ ⋃ u₀ : Metric.sphere (0 : ℂ) R₀,
        ball (u₀ : ℂ) (δf u₀ u₀.2) := by
      intro u hu
      exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδf_pos u hu)⟩
    obtain ⟨F, hF⟩ := (isCompact_sphere (0 : ℂ) R₀).elim_finite_subcover
      (fun u₀ : Metric.sphere (0 : ℂ) R₀ => ball (u₀ : ℂ) (δf u₀ u₀.2))
      (fun _ => isOpen_ball) hcov
    let U : Set ℂ := ball (0 : ℂ) R₀ ∪ ⋃ u₀ ∈ F, ball (u₀ : ℂ) (δf u₀ u₀.2)
    have hU_open : IsOpen U :=
      isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
    have hclosed_sub : closedBall (0 : ℂ) R₀ ⊆ U := by
      intro u hu
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hu) with hlt | heq
      · exact Or.inl (mem_ball_zero_iff.mpr hlt)
      · exact Or.inr (hF (by simpa [Metric.mem_sphere] using heq))
    have hpair : ∀ u₁ ∈ F, ∀ u₂ ∈ F,
        EqOn (ψf u₁ u₁.2) (ψf u₂ u₂.2)
          (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2)) := by
      intro u₁ _ u₂ _ w hw
      have hne_inter : (ball (0 : ℂ) R₀ ∩ (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2))).Nonempty := by
        by_cases hw_lt : ‖w‖ < R₀
        · exact ⟨w, mem_ball_zero_iff.mpr hw_lt, hw⟩
        · push Not at hw_lt
          have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₀_pos hw_lt
          let w' : ℂ := ((R₀ / ‖w‖ : ℝ) : ℂ) * w
          have hw'_1 : w' ∈ ball (u₁ : ℂ) (δf u₁ u₁.2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_radialProj_sub_le hR₀_pos (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u₁.2) hw_lt)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hw.1)
          have hw'_2 : w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_radialProj_sub_le hR₀_pos (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u₂.2) hw_lt)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
          have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) * w') 1 :=
            (Complex.continuous_ofReal.mul continuous_const).continuousAt
          have h1 : ((1 : ℝ) : ℂ) * w' = w' := by simp
          have hev1 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₁ : ℂ) (δf u₁ u₁.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [h1]; exact isOpen_ball.mem_nhds hw'_1)
          have hev2 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [h1]; exact isOpen_ball.mem_nhds hw'_2)
          have hev3 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), t ∈ Set.Ioo (0 : ℝ) 1 :=
            Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
          have : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot := nhdsWithin_Iio_neBot le_rfl
          obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hev1.and hev2).and hev3).exists
          refine ⟨(t : ℂ) * w', ?_, ht1, ht2⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht3.1.le]
          have hw'_norm : ‖w'‖ = R₀ := by
            dsimp only [w']
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR₀_pos.le hw_pos.le)]
            exact div_mul_cancel₀ R₀ hw_pos.ne'
          rw [hw'_norm]
          nlinarith [ht3.2]
      obtain ⟨w₀, hw₀_ball, hw₀_1, hw₀_2⟩ := hne_inter
      have heq₀ : ψf u₁ u₁.2 w₀ = ψf u₂ u₂.2 w₀ := by
        rw [← hψf_agree u₁ u₁.2 ⟨hw₀_ball, hw₀_1⟩, hψf_agree u₂ u₂.2 ⟨hw₀_ball, hw₀_2⟩]
      exact eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit
        (isOpen_ball.inter isOpen_ball)
        ((convex_ball (u₁ : ℂ) (δf u₁ u₁.2)).inter (convex_ball (u₂ : ℂ) (δf u₂ u₂.2))).isPreconnected
        (Set.inter_subset_left.trans (hδf_sub u₁ u₁.2))
        ((hψf_diff u₁ u₁.2).continuousOn.mono Set.inter_subset_left)
        ((hψf_diff u₂ u₂.2).continuousOn.mono Set.inter_subset_right)
        (fun z hz => hψf_H u₁ u₁.2 z hz.1)
        (fun z hz => hψf_H u₂ u₂.2 z hz.2)
        ⟨hw₀_1, hw₀_2⟩ heq₀ hw
    let φ₁ : ℂ → ℂ := fun u =>
      if h : u ∈ ball (0 : ℂ) R₀ then φ₀ u
      else if h2 : ∃ u₀ ∈ F, u ∈ ball (u₀ : ℂ) (δf u₀ u₀.2) then
        let v := Classical.choose h2
        ψf (v : ℂ) v.2 u
      else 0
    have hφ₁_ball : EqOn φ₁ φ₀ (ball (0 : ℂ) R₀) := by
      intro u hu; dsimp only [φ₁]; rw [dif_pos hu]
    have hφ₁_patch : ∀ u₀ ∈ F, EqOn φ₁ (ψf u₀ u₀.2) (ball (u₀ : ℂ) (δf u₀ u₀.2)) := by
      intro u₀ hu₀ u hu
      dsimp only [φ₁]
      by_cases h0 : u ∈ ball (0 : ℂ) R₀
      · rw [dif_pos h0]
        exact hψf_agree u₀ u₀.2 ⟨h0, hu⟩
      · rw [dif_neg h0]
        have hex : ∃ v ∈ F, u ∈ ball (v : ℂ) (δf v v.2) := ⟨u₀, hu₀, hu⟩
        rw [dif_pos hex]
        exact hpair (Classical.choose hex) (Classical.choose_spec hex).1 u₀ hu₀
          ⟨(Classical.choose_spec hex).2, hu⟩
    have hφ₁_diff : DifferentiableOn ℂ φ₁ U := by
      intro u hu
      rcases hu with h0 | h1
      · have hda : DifferentiableAt ℂ φ₀ u := hφ₀_diff.differentiableAt (isOpen_ball.mem_nhds h0)
        exact (hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun w hw => hφ₁_ball hw)).differentiableWithinAt
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        have hda : DifferentiableAt ℂ (ψf u₀ u₀.2) u :=
          (hψf_diff u₀ u₀.2).differentiableAt (isOpen_ball.mem_nhds hu)
        exact (hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu)
            fun w hw => hφ₁_patch u₀ hu₀ hw)).differentiableWithinAt
    have hφ₁_H : ∀ u ∈ U, Hpoly n G u (φ₁ u) = 1 := by
      intro u hu
      rcases hu with h0 | h1
      · rw [hφ₁_ball h0]; exact hφ₀_H u h0
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        rw [hφ₁_patch u₀ hu₀ hu]; exact hψf_H u₀ u₀.2 u hu
    obtain ⟨η, hη_pos, hη_sub⟩ :=
      (isCompact_closedBall (0 : ℂ) R₀).exists_thickening_subset_open hU_open hclosed_sub
    let R₁ : ℝ := min 1 (R₀ + η / 2)
    have hR₁_gt : R₀ < R₁ := lt_min hR₀_lt (by linarith)
    have hR₁_sub : ball (0 : ℂ) R₁ ⊆ U := by
      intro u hu
      have hu_lt : ‖u‖ < R₁ := mem_ball_zero_iff.mp hu
      by_cases hle : ‖u‖ ≤ R₀
      · exact hclosed_sub (mem_closedBall_zero_iff.mpr hle)
      · push Not at hle
        apply hη_sub
        rw [Metric.mem_thickening_iff]
        have hu_pos : 0 < ‖u‖ := lt_trans hR₀_pos hle
        refine ⟨((R₀ / ‖u‖ : ℝ) : ℂ) * u, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hR₀_pos.le hu_pos.le), div_mul_cancel₀ R₀ hu_pos.ne']
        · rw [dist_eq_norm]
          have heq : u - ((R₀ / ‖u‖ : ℝ) : ℂ) * u = (((1 - R₀ / ‖u‖ : ℝ)) : ℂ) * u := by
            push_cast; ring
          rw [heq, norm_mul, Complex.norm_real]
          have hpos1 : 0 < 1 - R₀ / ‖u‖ := by
            have : R₀ / ‖u‖ < 1 := (div_lt_one hu_pos).mpr hle
            linarith
          rw [Real.norm_of_nonneg hpos1.le]
          have hcalc : (1 - R₀ / ‖u‖) * ‖u‖ = ‖u‖ - R₀ := by field_simp [hu_pos.ne']
          rw [hcalc]
          have : R₁ ≤ R₀ + η / 2 := min_le_right _ _
          linarith
    have hR₁_mem : R₁ ∈ S :=
      ⟨lt_trans hR₀_pos hR₁_gt, min_le_left _ _, φ₁,
        hφ₁_diff.mono hR₁_sub,
        by rw [hφ₁_ball (Metric.mem_ball_self hR₀_pos), hφ₀_0],
        fun u hu => hφ₁_H u (hR₁_sub hu)⟩
    exact absurd (le_csSup hS_bdd hR₁_mem) (not_le.mpr hR₁_gt)

end InvertedPoly

section PowerSeriesAndSqrt

/-- Power series expansion on the open unit disk for any holomorphic function on ball 0 1. -/
lemma exists_power_series_on_unit_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∃ c : ℕ → ℂ,
      c 0 = f 0 ∧
      c 1 = deriv f 0 ∧
      (∀ u ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => ‖c k‖ * ‖u‖ ^ k)) ∧
      (∀ u ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ => c k * u ^ k) (f u)) := by
  let R₀ : NNReal := ⟨1 / 2, by norm_num⟩
  have hR₀_pos : (0 : NNReal) < R₀ := by change (0 : ℝ) < 1 / 2; norm_num
  have hR₀_sub : closedBall (0 : ℂ) (R₀ : ℝ) ⊆ ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num)
  let p₀ : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries f 0 R₀
  have hp₀ : HasFPowerSeriesOnBall f p₀ 0 R₀ :=
    (hf.mono hR₀_sub).hasFPowerSeriesOnBall hR₀_pos
  let c : ℕ → ℂ := fun k => p₀ k (fun _ => 1)
  have hp₀_apply : ∀ k : ℕ, ∀ z : ℂ, p₀ k (fun _ => z) = c k * z ^ k := by
    intro k z
    have h1 : (fun _ : Fin k => z) = (fun _ : Fin k => z • (1 : ℂ)) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp [c, Finset.prod_const, mul_comm]
  have hhasSum_all : ∀ u ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ => c k * u ^ k) (f u) := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let R : NNReal := ⟨(‖u‖ + 1) / 2, by positivity⟩
    have hR_pos : (0 : NNReal) < R := by
      change (0 : ℝ) < (‖u‖ + 1) / 2
      linarith [norm_nonneg u]
    have hR_lt1 : (R : ℝ) < 1 := by
      change (‖u‖ + 1) / 2 < 1
      linarith
    have hu_ltR : ‖u‖ < (R : ℝ) := by
      change ‖u‖ < (‖u‖ + 1) / 2
      linarith
    have hpR : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R :=
      (hf.mono (Metric.closedBall_subset_ball hR_lt1)).hasFPowerSeriesOnBall hR_pos
    have hp_eq : cauchyPowerSeries f 0 R = p₀ :=
      hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hp₀.hasFPowerSeriesAt
    rw [hp_eq] at hpR
    have hu_eball : u ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hu_ltR)
    have hs := hpR.hasSum hu_eball
    rw [zero_add] at hs
    simpa only [hp₀_apply] using hs
  have hc0 : c 0 = f 0 := by
    have hs := hhasSum_all 0 (Metric.mem_ball_self zero_lt_one)
    have h1 : HasSum (fun k : ℕ => c k * (0 : ℂ) ^ k) (c 0) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr hN) h
      · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
        simp only [Finset.mem_singleton] at hk
        simp [zero_pow hk]
    exact h1.unique hs
  have hc1 : c 1 = deriv f 0 := by
    have hda : HasDerivAt f (p₀ 1 (fun _ => 1)) 0 := hp₀.hasFPowerSeriesAt.hasDerivAt
    exact hda.deriv.symm
  have hsumm : ∀ u ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => ‖c k‖ * ‖u‖ ^ k) := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let r : ℝ := (‖u‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg u]
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hu_ltr : ‖u‖ < r := by dsimp only [r]; linarith
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    have htend0 : Tendsto (fun k : ℕ => ‖c k * (r : ℂ) ^ k‖) atTop (nhds 0) := by
      simpa using ((hhasSum_all (r : ℂ) hr_ball).summable.tendsto_atTop_zero).norm
    have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖c k‖ * r ^ k ≤ B := by
      have hev : ∀ᶠ k in atTop, ‖c k * (r : ℂ) ^ k‖ ≤ 1 := by
        have := htend0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        filter_upwards [this] with k hk
        rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hk
        exact hk.le
      rw [Filter.eventually_atTop] at hev
      obtain ⟨K, hK⟩ := hev
      let B' := max 1 (∑ k ∈ Finset.range K, ‖c k‖ * r ^ k)
      refine ⟨B', le_trans zero_le_one (le_max_left _ _), fun k => ?_⟩
      by_cases hk : k < K
      · exact le_trans
          (Finset.single_le_sum (f := fun j => ‖c j‖ * r ^ j)
            (fun j _ => mul_nonneg (norm_nonneg (c j)) (pow_nonneg hr_pos.le j))
            (Finset.mem_range.mpr hk))
          (le_max_right _ _)
      · push Not at hk
        have h1 := hK k hk
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
        exact le_trans h1 (le_max_left _ _)
    obtain ⟨B, _, hB⟩ := hbdd
    have hgeom : Summable (fun k : ℕ => B * (‖u‖ / r) ^ k) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg u) hr_pos.le)
        ((div_lt_one hr_pos).mpr hu_ltr)).mul_left B
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (fun k => ?_) hgeom
    calc ‖c k‖ * ‖u‖ ^ k = (‖c k‖ * r ^ k) * (‖u‖ / r) ^ k := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr_pos.ne']
      _ ≤ B * (‖u‖ / r) ^ k :=
          mul_le_mul_of_nonneg_right (hB k) (pow_nonneg (div_nonneg (norm_nonneg u) hr_pos.le) k)
  exact ⟨c, hc0, hc1, hsumm, hhasSum_all⟩

/-- Existence of a holomorphic square root g on ball 0 1 for a nonvanishing holomorphic ψ
with ψ 0 = 1 and deriv ψ 0 = 0. -/
lemma exists_holo_sqrt_on_unit_ball {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∀ u ∈ ball (0 : ℂ) 1, ψ u ≠ 0)
    (hψ_0 : ψ 0 = 1) (hψ'_0 : deriv ψ 0 = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      g 0 = 1 ∧ deriv g 0 = 0 ∧ ∀ u ∈ ball (0 : ℂ) 1, g u ^ 2 = ψ u := by
  let q : ℂ → ℂ := fun u => deriv ψ u / ψ u
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    (hψ_diff.deriv isOpen_ball).div hψ_diff hψ_ne
  obtain ⟨c, _, _, hc_summ, hc_sum⟩ := exists_power_series_on_unit_ball hq_diff
  let L : ℂ → ℂ := fun u => ∑' k : ℕ, (c k / ((k + 1 : ℕ) : ℂ)) * u ^ (k + 1)
  have hL_0 : L 0 = 0 := by
    simp [L]
  have hL_deriv : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt L (q u) u := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let r : ℝ := (‖u‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg u]
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hu_ballr : u ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]; dsimp only [r]; linarith
    have hr_ball1 : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    have hsumm_r : Summable (fun k : ℕ => ‖c k‖ * r ^ k) := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hc_summ (r : ℂ) hr_ball1
    let SN : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, (c k / ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1)
    let SN' : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, c k * z ^ k
    have hSN_deriv : ∀ N : ℕ, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (SN N) (SN' N z) z := by
      intro N z _
      have h1 := HasDerivAt.fun_sum (u := Finset.range N)
        (A := fun k w => (c k / ((k + 1 : ℕ) : ℂ)) * w ^ (k + 1))
        (A' := fun k => (c k / ((k + 1 : ℕ) : ℂ)) * (((k + 1 : ℕ) : ℂ) * z ^ k))
        (fun k _ => by
          simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) z).const_mul (c k / ((k + 1 : ℕ) : ℂ)))
      refine h1.congr_deriv ?_
      apply Finset.sum_congr rfl
      intro k _
      have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hne]
    have hSN'_unif : TendstoUniformlyOn SN' q atTop (ball (0 : ℂ) r) := by
      have h1 := tendstoUniformlyOn_tsum_nat hsumm_r (f := fun k z => c k * z ^ k)
        (s := ball (0 : ℂ) r) fun k z hz => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) (le_of_lt (mem_ball_zero_iff.mp hz)) k)
            (norm_nonneg _)
      refine h1.congr_right fun z hz => ?_
      exact (hc_sum z (Metric.ball_subset_ball hr_lt1.le hz)).tsum_eq
    have hSN_pt : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun N => SN N z) atTop (nhds (L z)) := by
      intro z hz
      have hsumm_z : Summable (fun k : ℕ => (c k / ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1)) := by
        refine Summable.of_norm_bounded (g := fun k => ‖c k‖ * r ^ k) hsumm_r fun k => ?_
        rw [norm_mul, norm_div, norm_pow]
        have hden : (1 : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ)‖ := by
          rw [Complex.norm_natCast]
          exact_mod_cast Nat.succ_pos k
        have hdiv_le : ‖c k‖ / ‖((k + 1 : ℕ) : ℂ)‖ ≤ ‖c k‖ :=
          div_le_self (norm_nonneg _) hden
        have hzp : ‖z‖ ^ (k + 1) ≤ r ^ k := by
          have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
          calc ‖z‖ ^ (k + 1) = ‖z‖ ^ k * ‖z‖ := pow_succ _ _
            _ ≤ r ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_lt.le k)
                (le_trans hz_lt.le hr_lt1.le) (norm_nonneg z) (pow_nonneg hr_pos.le k)
            _ = r ^ k := mul_one _
        exact mul_le_mul hdiv_le hzp (pow_nonneg (norm_nonneg z) _) (norm_nonneg _)
      exact hsumm_z.hasSum.tendsto_sum_nat
    exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball hSN'_unif.tendstoLocallyUniformlyOn
      (Filter.Eventually.of_forall hSN_deriv) hSN_pt hu_ballr
  have hψ_exp : ∀ u ∈ ball (0 : ℂ) 1, ψ u = Complex.exp (L u) := by
    intro u hu
    let F : ℝ → ℂ := fun t => ψ ((t : ℂ) * u) * Complex.exp (-L ((t : ℂ) * u))
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F 0 t := by
      intro t ht
      have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
        calc t * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
          _ = ‖u‖ := one_mul _
          _ < 1 := hu_lt
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
        simpa [one_mul] using Complex.ofRealCLM.hasDerivAt.mul_const u
      have hψ_da : HasDerivAt ψ (deriv ψ ((t : ℂ) * u)) ((t : ℂ) * u) :=
        hψ_diff.hasDerivAt (isOpen_ball.mem_nhds htu)
      have h1 : HasDerivAt (fun s : ℝ => ψ ((s : ℂ) * u)) (deriv ψ ((t : ℂ) * u) * u) t :=
        ((hψ_da.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv (by simp [mul_comm])
      have hL_da : HasDerivAt L (q ((t : ℂ) * u)) ((t : ℂ) * u) := hL_deriv ((t : ℂ) * u) htu
      have hL_comp : HasDerivAt (fun s : ℝ => L ((s : ℂ) * u)) (q ((t : ℂ) * u) * u) t := by
        have h := (hL_da.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h.congr_deriv ?_
        simp
        ring
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-L ((s : ℂ) * u)))
          (Complex.exp (-L ((t : ℂ) * u)) * (-(q ((t : ℂ) * u) * u))) t :=
        hL_comp.neg.cexp
      have h3 := h1.mul h2
      refine h3.congr_deriv ?_
      have hne := hψ_ne _ htu
      dsimp only [q]
      field_simp [hne]
      ring
    have hF_const : F 1 = F 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hF_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hd := (hF_deriv t ht).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1)
          rw [hd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t ht)]
          ext; simp)
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hF1 : F 1 = ψ u * Complex.exp (-L u) := by simp [F]
    have hF0 : F 0 = 1 := by simp [F, hψ_0, hL_0]
    rw [hF1, hF0] at hF_const
    calc ψ u = ψ u * Complex.exp (-L u) * Complex.exp (L u) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = 1 * Complex.exp (L u) := by rw [hF_const]
      _ = Complex.exp (L u) := one_mul _
  let g : ℂ → ℂ := fun u => Complex.exp (L u / 2)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hda : HasDerivAt g (Complex.exp (L u / 2) * (q u / 2)) u :=
      ((hL_deriv u hu).div_const 2).cexp
    exact hda.differentiableAt.differentiableWithinAt
  · simp [g, hL_0]
  · have hda : HasDerivAt g (Complex.exp (L 0 / 2) * (q 0 / 2)) 0 :=
      ((hL_deriv 0 (Metric.mem_ball_self zero_lt_one)).div_const 2).cexp
    rw [hda.deriv]
    simp [q, hψ'_0]
  · intro u hu
    dsimp only [g]
    rw [sq, ← Complex.exp_add, add_halves, ← hψ_exp u hu]

end PowerSeriesAndSqrt

section FibreAverage

/-- Main exterior inverse expansion and fibre-average identity for any monic polynomial G of
degree n >= 2 whose critical values all lie in closedBall 0 1. -/
theorem exterior_fibre_average {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ (φ g : ℂ → ℂ) (h : ℕ → ℂ),
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      φ 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) 1, Hpoly n G u (φ u) = 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      g 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) 1, g u ^ 2 = φ u - u * deriv φ u) ∧
      (∀ u ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ => h k * u ^ k) (g u)) ∧
      (∀ r : ℝ, 1 < r → Summable (fun j : ℕ => ‖h (j + 2)‖ * r ^ (-(((j + 2 : ℕ) : ℝ))))) ∧
      ∀ ρ : ℝ, 1 < ρ → ∀ θ : ℝ,
        S G ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2 := by
  intro S
  obtain ⟨φ, hφ_diff, hφ_0, hφ_H⟩ := exists_global_branch hn hGm hGd hGcrit
  let ψ : ℂ → ℂ := fun u => φ u - u * deriv φ u
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    hφ_diff.sub (differentiableOn_id.mul (hφ_diff.deriv isOpen_ball))
  have hψ_0 : ψ 0 = 1 := by simp [ψ, hφ_0]
  have hψ'_0 : deriv ψ 0 = 0 := by
    have h1 : HasDerivAt φ (deriv φ 0) 0 := hφ_diff.hasDerivAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
      (hφ_diff.deriv isOpen_ball).hasDerivAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have h3 : HasDerivAt ψ (deriv φ 0 - (1 * deriv φ 0 + 0 * deriv (deriv φ) 0)) 0 :=
      h1.sub ((hasDerivAt_id (0 : ℂ)).mul h2)
    rw [h3.deriv]
    ring
  have hderiv_id : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 →
      u ^ (n - 1) * G.derivative.eval (φ u / u) * ψ u = (n : ℂ) := by
    intro u hu hu0
    have hopen : IsOpen (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
    have hmem : u ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨hu, hu0⟩
    have hφ_da : HasDerivAt φ (deriv φ u) u := hφ_diff.hasDerivAt (isOpen_ball.mem_nhds hu)
    have hquot_da : HasDerivAt (fun w : ℂ => φ w / w) ((deriv φ u * u - φ u * 1) / u ^ 2) u :=
      hφ_da.div (hasDerivAt_id u) hu0
    have hG_da : HasDerivAt (fun w : ℂ => G.eval (φ w / w))
        (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2)) u :=
      HasDerivAt.comp (h₂ := fun z : ℂ => G.eval z) (h := fun w : ℂ => φ w / w) u
        (G.hasDerivAt (φ u / u)) hquot_da
    have hprod_da : HasDerivAt (fun w : ℂ => w ^ n * G.eval (φ w / w))
        (((n : ℂ) * u ^ (n - 1)) * G.eval (φ u / u) +
          u ^ n * (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2))) u :=
      (hasDerivAt_pow n u).mul hG_da
    have hconst_ev : (fun w : ℂ => w ^ n * G.eval (φ w / w)) =ᶠ[nhds u] (fun _ => (1 : ℂ)) := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      rw [← Hpoly_eq_mul_eval hGd hw.2, hφ_H w hw.1]
    have hzero_da : HasDerivAt (fun w : ℂ => w ^ n * G.eval (φ w / w)) 0 u :=
      (hasDerivAt_const u (1 : ℂ)).congr_of_eventuallyEq hconst_ev
    have heq0 := hprod_da.unique hzero_da
    have hGu : u ^ n * G.eval (φ u / u) = 1 := by
      rw [← Hpoly_eq_mul_eval hGd hu0, hφ_H u hu]
    have hpow_u : u ^ n = u * u ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    have hmul_u := congr_arg (fun z => u * z) heq0
    simp only [mul_zero, mul_add] at hmul_u
    have hterm1 : u * ((n : ℂ) * u ^ (n - 1) * G.eval (φ u / u)) = (n : ℂ) := by
      calc u * ((n : ℂ) * u ^ (n - 1) * G.eval (φ u / u))
          = (n : ℂ) * ((u * u ^ (n - 1)) * G.eval (φ u / u)) := by ring
        _ = (n : ℂ) * (u ^ n * G.eval (φ u / u)) := by rw [← hpow_u]
        _ = (n : ℂ) * 1 := by rw [hGu]
        _ = (n : ℂ) := mul_one _
    have hterm2 : u * (u ^ n * (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2))) =
        -(u ^ (n - 1) * G.derivative.eval (φ u / u) * ψ u) := by
      dsimp only [ψ]
      rw [hpow_u]
      field_simp [hu0]
      ring
    rw [hterm1, hterm2] at hmul_u
    linear_combination -hmul_u
  have hψ_ne : ∀ u ∈ ball (0 : ℂ) 1, ψ u ≠ 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; rw [hψ_0]; exact one_ne_zero
    · intro h0
      have h1 := hderiv_id u hu hu0
      rw [h0, mul_zero] at h1
      exact Nat.cast_ne_zero.mpr (by omega) h1.symm
  obtain ⟨g, hg_diff, hg_0, hg'_0, hg_sq⟩ :=
    exists_holo_sqrt_on_unit_ball hψ_diff hψ_ne hψ_0 hψ'_0
  obtain ⟨h, hh0, hh1, hh_summ, hh_sum⟩ := exists_power_series_on_unit_ball hg_diff
  have hh0_eq : h 0 = 1 := hh0.trans hg_0
  have hh1_eq : h 1 = 0 := hh1.trans hg'_0
  have hsumm_r : ∀ r : ℝ, 1 < r →
      Summable (fun j : ℕ => ‖h (j + 2)‖ * r ^ (-(((j + 2 : ℕ) : ℝ)))) := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    have hinv_ball : ((r⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_lt_one_of_one_lt₀ hr
    have hs := hh_summ ((r⁻¹ : ℝ) : ℂ) hinv_ball
    have hs_shift : Summable (fun j : ℕ => ‖h (j + 2)‖ * ‖((r⁻¹ : ℝ) : ℂ)‖ ^ (j + 2)) :=
      hs.comp_injective (fun a b hab => by omega)
    refine hs_shift.congr fun j => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      Real.rpow_neg hr_pos.le, Real.rpow_natCast, inv_pow]
  have hg_expand : ∀ u ∈ ball (0 : ℂ) 1,
      g u = (1 : ℂ) + ∑' j : ℕ, h (j + 2) * u ^ (j + 2) := by
    intro u hu
    have hs := hh_sum u hu
    have hs2 : HasSum (fun j : ℕ => h (j + 2) * u ^ (j + 2))
        (g u - ∑ k ∈ Finset.range 2, h k * u ^ k) :=
      (hasSum_nat_add_iff' 2).mpr hs
    have hsum2 : ∑ k ∈ Finset.range 2, h k * u ^ k = 1 := by
      simp [Finset.sum_range_succ, hh0_eq, hh1_eq]
    rw [hsum2] at hs2
    have heq := hs2.tsum_eq
    linear_combination -heq
  refine ⟨φ, g, h, hφ_diff, hφ_0, hφ_H, hg_diff, hg_0, hg_sq, hh_sum, hsumm_r, ?_⟩
  intro ρ hρ θ
  have hρ_pos : 0 < ρ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : Fin n → ℝ := fun ν => (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ)
  let e_neg : Fin n → ℂ := fun ν => Complex.exp (-Complex.I * (α ν : ℂ))
  let u_ray : ℝ → Fin n → ℂ := fun t ν => (t : ℂ) * e_neg ν
  let z_ray : ℝ → Fin n → ℂ := fun t ν => φ (u_ray t ν) / u_ray t ν
  have he_norm : ∀ ν : Fin n, ‖e_neg ν‖ = 1 := by
    intro ν
    dsimp only [e_neg]
    have : -Complex.I * (α ν : ℂ) = ((-(α ν) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he_ne : ∀ ν : Fin n, e_neg ν ≠ 0 := fun ν => Complex.exp_ne_zero _
  have hu_in : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n, u_ray t ν ∈ ball (0 : ℂ) 1 := by
    intro t ht ν
    rw [mem_ball_zero_iff]
    dsimp only [u_ray]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, he_norm, mul_one]
    exact ht.2
  have hu_ne : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n, u_ray t ν ≠ 0 := by
    intro t ht ν
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') (he_ne ν)
  have he_pow : ∀ ν : Fin n, (e_neg ν) ^ n = Complex.exp (-Complex.I * (θ : ℂ)) := by
    intro ν
    dsimp only [e_neg, α]
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (-Complex.I * (((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
        -Complex.I * (θ : ℂ) + (-(ν : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_c]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hG_zray : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n,
      G.eval (z_ray t ν) = (((t ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro t ht ν
    have hH := hφ_H (u_ray t ν) (hu_in t ht ν)
    rw [Hpoly_eq_mul_eval hGd (hu_ne t ht ν)] at hH
    have hpow : (u_ray t ν) ^ n = ((t ^ n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      dsimp only [u_ray]
      rw [mul_pow, he_pow ν]
      push_cast; rfl
    rw [hpow] at hH
    have h1 : G.eval (z_ray t ν) = (((t ^ n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ :=
      eq_inv_of_mul_eq_one_right hH
    rw [h1, mul_inv, ← Complex.exp_neg, neg_mul, neg_neg]
    push_cast; rfl
  have hz_inj : ∀ t ∈ Ioo (0 : ℝ) 1, Function.Injective (z_ray t) := by
    intro t₀ ht₀ ν μ h_eq
    by_contra hne_νμ
    let A : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | z_ray t ν = z_ray t μ}
    have hz_cont : ∀ i : Fin n, ContinuousOn (fun t : ℝ => z_ray t i) (Ioo 0 1) := by
      intro i
      have hu_cont : ContinuousOn (fun t : ℝ => u_ray t i) (Ioo 0 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hφ_comp : ContinuousOn (fun t : ℝ => φ (u_ray t i)) (Ioo 0 1) :=
        hφ_diff.continuousOn.comp hu_cont (fun t ht => hu_in t ht i)
      exact hφ_comp.div hu_cont (fun t ht => hu_ne t ht i)
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨ht_ioo, hzt_eq⟩ := ht
      set z₀ := z_ray t ν
      have hG'_ne : G.derivative.eval z₀ ≠ 0 := by
        intro hroot
        have hle := hGcrit z₀ hroot
        rw [hG_zray t ht_ioo ν] at hle
        have hnorm_rhs : ‖(((t ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = (t ^ n)⁻¹ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht_ioo.1.le n))]
          have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
          rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_rhs] at hle
        have htn_lt : t ^ n < 1 := pow_lt_one₀ ht_ioo.1.le ht_ioo.2 (by omega)
        have htn_pos : 0 < t ^ n := pow_pos ht_ioo.1 n
        have : 1 < (t ^ n)⁻¹ := one_lt_inv₀ htn_pos |>.mpr htn_lt
        linarith
      have hG_fderiv : HasStrictFDerivAt (fun z : ℂ => G.eval z)
          ((mulCLE (G.derivative.eval z₀) hG'_ne : ℂ →L[ℂ] ℂ)) z₀ := by
        refine (G.hasStrictDerivAt z₀).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro w
        simp [mulCLE, mul_comm]
      let eG := hG_fderiv.toOpenPartialHomeomorph (fun z : ℂ => G.eval z)
      have hz₀_src : z₀ ∈ eG.source := hG_fderiv.mem_toOpenPartialHomeomorph_source
      have hcont1 : ContinuousAt (fun s => z_ray s ν) t :=
        (hz_cont ν).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hcont2 : ContinuousAt (fun s => z_ray s μ) t :=
        (hz_cont μ).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hev1 : ∀ᶠ s in nhds t, z_ray s ν ∈ eG.source :=
        hcont1.eventually (eG.open_source.mem_nhds hz₀_src)
      have hev2 : ∀ᶠ s in nhds t, z_ray s μ ∈ eG.source := by
        have : z_ray t μ ∈ eG.source := by rwa [← hzt_eq]
        exact hcont2.eventually (eG.open_source.mem_nhds this)
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo, hev1, hev2] with s hs hs1 hs2
      refine ⟨hs, ?_⟩
      have hGe : eG (z_ray s ν) = eG (z_ray s μ) := by
        change G.eval (z_ray s ν) = G.eval (z_ray s μ)
        rw [hG_zray s hs ν, hG_zray s hs μ]
      exact eG.injOn hs1 hs2 hGe
    have hB_open : IsOpen (Ioo (0 : ℝ) 1 \ A) := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨ht_ioo, htA⟩ := ht
      have hne : z_ray t ν ≠ z_ray t μ := fun h => htA ⟨ht_ioo, h⟩
      have hcont1 : ContinuousAt (fun s => z_ray s ν) t :=
        (hz_cont ν).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hcont2 : ContinuousAt (fun s => z_ray s μ) t :=
        (hz_cont μ).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hev : ∀ᶠ s in nhds t, z_ray s ν ≠ z_ray s μ :=
        ((hcont1.sub hcont2).eventually_ne (sub_ne_zero.mpr hne)).mono fun s hs => sub_ne_zero.mp hs
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo, hev] with s hs hsne
      exact ⟨hs, fun h => hsne h.2⟩
    have hA_all : ∀ t ∈ Ioo (0 : ℝ) 1, z_ray t ν = z_ray t μ := by
      intro t ht
      by_contra hne
      have h1 : (Ioo (0 : ℝ) 1 ∩ A).Nonempty := ⟨t₀, ht₀, ht₀, h_eq⟩
      have h2 : (Ioo (0 : ℝ) 1 ∩ (Ioo (0 : ℝ) 1 \ A)).Nonempty := ⟨t, ht, ht, fun h => hne h.2⟩
      have hsub : Ioo (0 : ℝ) 1 ⊆ A ∪ (Ioo (0 : ℝ) 1 \ A) := fun s hs => by
        by_cases h : s ∈ A
        · exact Or.inl h
        · exact Or.inr ⟨hs, h⟩
      obtain ⟨s, _, hsA, _, hsNA⟩ := isPreconnected_Ioo A (Ioo 0 1 \ A) hA_open hB_open hsub h1 h2
      exact hsNA hsA
    have htend : ∀ i : Fin n, Tendsto (fun t : ℝ => (t : ℂ) * z_ray t i)
        (nhdsWithin 0 (Ioi 0)) (nhds ((e_neg i)⁻¹)) := by
      intro i
      have hφ_cont0 : ContinuousAt φ 0 :=
        hφ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hu_tend0 : Tendsto (fun t : ℝ => u_ray t i) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [u_ray] using h1.mul_const (e_neg i)
      have hφ_tend : Tendsto (fun t : ℝ => φ (u_ray t i) * (e_neg i)⁻¹)
          (nhdsWithin 0 (Ioi 0)) (nhds (1 * (e_neg i)⁻¹)) := by
        rw [← hφ_0]
        exact (hφ_cont0.tendsto.comp hu_tend0).mul_const (e_neg i)⁻¹
      rw [one_mul] at hφ_tend
      refine hφ_tend.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      dsimp only [z_ray, u_ray]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      field_simp [ht_c, he_ne i]
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have heq_ev : (fun t : ℝ => (t : ℂ) * z_ray t ν) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun t : ℝ => (t : ℂ) * z_ray t μ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [hA_all t ht]
    have hinv_eq : (e_neg ν)⁻¹ = (e_neg μ)⁻¹ :=
      tendsto_nhds_unique (htend ν) ((htend μ).congr' heq_ev.symm)
    have he_eq : e_neg ν = e_neg μ := inv_injective hinv_eq
    have hexp_eq : Complex.exp (-Complex.I * (α ν : ℂ) - (-Complex.I * (α μ : ℂ))) = 1 := by
      rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      exact he_eq
    rw [Complex.exp_eq_one_iff] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have him := congr_arg Complex.im hk
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero, neg_zero, mul_one] at him
    have hdiff : ((μ : ℕ) : ℝ) - ((ν : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := by
      dsimp only [α] at him
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have h1 : 2 * Real.pi * (((μ : ℕ) : ℝ) - ((ν : ℕ) : ℝ)) = 2 * Real.pi * ((k : ℝ) * (n : ℝ)) := by
        field_simp [hn_ne] at him
        linarith
      exact mul_left_cancel₀ h2pi_ne h1
    have hdiff_int : ((μ : ℕ) : ℤ) - ((ν : ℕ) : ℤ) = k * (n : ℤ) := by
      exact_mod_cast hdiff
    have hlt_n : |((μ : ℕ) : ℤ) - ((ν : ℕ) : ℤ)| < (n : ℤ) := by
      rw [abs_lt]
      omega
    rw [hdiff_int, abs_mul, abs_of_pos (by exact_mod_cast (by omega : 0 < n) : (0 : ℤ) < n)] at hlt_n
    have hk0 : k = 0 := by
      by_contra hk_ne
      have : 1 ≤ |k| := Int.one_le_abs hk_ne
      nlinarith
    rw [hk0, zero_mul] at hdiff_int
    have hval : (μ : ℕ) = (ν : ℕ) := by omega
    exact hne_νμ (Fin.ext hval.symm)
  let t : ℝ := ρ ^ (-(1 / (n : ℝ)))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hρ_pos _
  have ht_lt1 : t < 1 := by
    dsimp only [t]
    rw [Real.rpow_neg hρ_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hρ (by positivity))
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt1⟩
  have ht_pow_n : t ^ n = ρ⁻¹ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    have hexp : -(1 / (n : ℝ)) * (n : ℝ) = -1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  set w : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_eval : ∀ ν : Fin n, G.eval (z_ray t ν) = w := by
    intro ν
    rw [hG_zray t ht_ioo ν, ht_pow_n, inv_inv]
  let Q : ℂ[X] := G - C w
  have hQ_monic : Q.Monic := by
    have hlt : (C w).natDegree < G.natDegree := by rw [natDegree_C, hGd]; omega
    exact hGm.sub_of_left (Polynomial.degree_lt_degree hlt)
  have hQ_deg : Q.natDegree = n := by
    have hlt : (C w).natDegree < G.natDegree := by rw [natDegree_C, hGd]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hGd]
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_card : Q.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ_deg]
  have hroots_eq : Q.roots = (Finset.univ.image (z_ray t)).val := by
    symm
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨ν, _, rfl⟩ := hz
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
        hz_eval ν, sub_self]
    · rw [hQ_card, Finset.card_val, Finset.card_image_of_injective _ (hz_inj t ht_ioo),
        Finset.card_univ, Fintype.card_fin]
  dsimp only [S]
  change (Q.roots.map (fun z => (‖G.derivative.eval z‖)⁻¹)).sum = _
  rw [hroots_eq]
  have hsum_img : ((Finset.univ.image (z_ray t)).val.map (fun z => (‖G.derivative.eval z‖)⁻¹)).sum =
      ∑ ν : Fin n, (‖G.derivative.eval (z_ray t ν)‖)⁻¹ := by
    change ∑ z ∈ Finset.univ.image (z_ray t), (‖G.derivative.eval z‖)⁻¹ = _
    rw [Finset.sum_image (fun a _ b _ h => hz_inj t ht_ioo h)]
  rw [hsum_img, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  have hid := hderiv_id (u_ray t ν) (hu_in t ht_ioo ν) (hu_ne t ht_ioo ν)
  have hnorm_id := congr_arg norm hid
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast] at hnorm_id
  have hu_norm : ‖u_ray t ν‖ = t := by
    dsimp only [u_ray]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he_norm ν, mul_one]
  rw [hu_norm] at hnorm_id
  have hψ_norm : ‖ψ (u_ray t ν)‖ = ‖g (u_ray t ν)‖ ^ 2 := by
    rw [← hg_sq (u_ray t ν) (hu_in t ht_ioo ν), norm_pow]
  rw [hψ_norm] at hnorm_id
  have hinv_eq : (‖G.derivative.eval (z_ray t ν)‖)⁻¹ = (t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2 := by
    have hmul : ‖G.derivative.eval (z_ray t ν)‖ * ((t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2) = 1 := by
      have : ‖G.derivative.eval (z_ray t ν)‖ * ((t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2) =
          (t ^ (n - 1) * ‖G.derivative.eval (z_ray t ν)‖ * ‖g (u_ray t ν)‖ ^ 2) / (n : ℝ) := by ring
      rw [this, hnorm_id, div_self hn_pos.ne']
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv_eq]
  have ht_pow_nm1 : t ^ (n - 1) = ρ ^ (1 / (n : ℝ) - 1) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_pos.ne']
    ring
  rw [ht_pow_nm1]
  congr 1
  congr 1
  rw [hg_expand (u_ray t ν) (hu_in t ht_ioo ν)]
  congr 1
  congr 1
  apply tsum_congr
  intro j
  dsimp only [u_ray, e_neg, α]
  rw [mul_pow, ← Complex.exp_nat_mul]
  have ht_pow_j : ((t : ℂ) ^ (j + 2)) = ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) := by
    norm_cast
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    congr 1
    ring
  rw [ht_pow_j, ← mul_assoc]
  congr 1
  congr 1
  push_cast
  ring

end FibreAverage


end Part2Exterior


section ExteriorFamily

open Polynomial Metric Set Filter Topology Finset Part2Exterior

/-! ### Section 1: Scaling by critical-value radius R > 0 -/

section Scaling

lemma coeff_comp_C_mul_X (G : ℂ[X]) (c : ℂ) (k : ℕ) :
    (G.comp (C c * X)).coeff k = G.coeff k * c ^ k := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq, add_mul]
  | monomial m a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.coeff_monomial]
    split_ifs with hmk
    · subst hmk; ring
    · simp

noncomputable def rescalePoly (n : ℕ) (R : ℝ) (G : ℂ[X]) : ℂ[X] :=
  C ((R⁻¹ : ℝ) : ℂ) * G.comp (C ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X)

lemma rpow_one_div_pow_nat {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (R ^ (1 / (n : ℝ))) ^ n = R := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div_mul_cancel hn0, Real.rpow_one]

lemma coeff_rescalePoly (n : ℕ) (R : ℝ) (G : ℂ[X]) (k : ℕ) :
    (rescalePoly n R G).coeff k =
      ((R⁻¹ : ℝ) : ℂ) * (G.coeff k * ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ k) := by
  simp [rescalePoly]

lemma natDegree_rescalePoly {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) :
    (rescalePoly n R G).natDegree = n := by
  have ha_pow : ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ n = (R : ℂ) := by
    exact_mod_cast rpow_one_div_pow_nat hn hR
  have hGn : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
  have hc_n : (rescalePoly n R G).coeff n = 1 := by
    rw [coeff_rescalePoly, hGn, one_mul, ha_pow]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    push_cast
    exact inv_mul_cancel₀ hRc
  have hc_gt : ∀ k, n < k → (rescalePoly n R G).coeff k = 0 := by
    intro k hk
    rw [coeff_rescalePoly, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k)]
    simp
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hc_gt
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [hc_n]; exact one_ne_zero)

lemma monic_rescalePoly {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) :
    (rescalePoly n R G).Monic := by
  have hGn : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
  have ha_pow : ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ n = (R : ℂ) := by
    exact_mod_cast rpow_one_div_pow_nat hn hR
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_rescalePoly hn hR hGm hGd,
    coeff_rescalePoly, hGn, one_mul, ha_pow]
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  push_cast
  exact inv_mul_cancel₀ hRc

lemma eval_rescalePoly (n : ℕ) (R : ℝ) (G : ℂ[X]) (z : ℂ) :
    (rescalePoly n R G).eval z =
      ((R⁻¹ : ℝ) : ℂ) * G.eval (((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) * z) := by
  simp [rescalePoly]

lemma eval_derivative_rescalePoly (n : ℕ) (R : ℝ) (G : ℂ[X]) (z : ℂ) :
    (rescalePoly n R G).derivative.eval z =
      ((R⁻¹ : ℝ) : ℂ) * ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
        G.derivative.eval (((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) * z) := by
  have hd : (rescalePoly n R G).derivative =
      C ((R⁻¹ : ℝ) : ℂ) * (G.derivative.comp (C ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) *
        C ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ)) := by
    unfold rescalePoly
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp,
      Polynomial.derivative_C_mul_X]
    ring
  rw [hd]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  ring

lemma crit_rescalePoly {n : ℕ} {R : ℝ} (hR : 0 < R) {G : ℂ[X]}
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ R) :
    ∀ x : ℂ, (rescalePoly n R G).derivative.IsRoot x → ‖(rescalePoly n R G).eval x‖ ≤ 1 := by
  intro x hx
  rw [Polynomial.IsRoot, eval_derivative_rescalePoly] at hx
  have ha_pos : 0 < R ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hR _
  have hfac_ne : ((R⁻¹ : ℝ) : ℂ) * ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hR.ne'))
      (Complex.ofReal_ne_zero.mpr ha_pos.ne')
  have hx' : G.derivative.IsRoot (((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) * x) := by
    rw [Polynomial.IsRoot]
    exact (mul_eq_zero.mp hx).resolve_left hfac_ne
  rw [eval_rescalePoly, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  calc R⁻¹ * ‖G.eval (((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) * x)‖
      ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (hGcrit _ hx') (inv_nonneg.mpr hR.le)
    _ = 1 := inv_mul_cancel₀ hR.ne'

lemma Hpoly_rescalePoly {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    (G : ℂ[X]) (u v : ℂ) :
    Hpoly n (rescalePoly n R G) (((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) * u) v = Hpoly n G u v := by
  unfold Hpoly
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  set a : ℂ := ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  have ha_pow : a ^ n = (R : ℂ) := by
    change ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ n = (R : ℂ)
    exact_mod_cast rpow_one_div_pow_nat hn hR
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [coeff_rescalePoly, mul_pow]
  have hpow : a ^ k * a ^ (n - k) = (R : ℂ) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le, ha_pow]
  calc ((R⁻¹ : ℝ) : ℂ) * (G.coeff k * a ^ k) * (a ^ (n - k) * u ^ (n - k)) * v ^ k
      = G.coeff k * (((R⁻¹ : ℝ) : ℂ) * (a ^ k * a ^ (n - k))) * u ^ (n - k) * v ^ k := by ring
    _ = G.coeff k * (((R⁻¹ : ℝ) : ℂ) * (R : ℂ)) * u ^ (n - k) * v ^ k := by rw [hpow]
    _ = G.coeff k * 1 * u ^ (n - k) * v ^ k := by push_cast; rw [inv_mul_cancel₀ hRc]
    _ = G.coeff k * u ^ (n - k) * v ^ k := by ring

lemma S_eq_rescalePoly {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (w : ℂ) :
    ((G - C w).roots.map (fun r => (‖G.derivative.eval r‖)⁻¹)).sum =
      R ^ (1 / (n : ℝ) - 1) *
        (((rescalePoly n R G - C (((R⁻¹ : ℝ) : ℂ) * w)).roots).map
          (fun r => (‖(rescalePoly n R G).derivative.eval r‖)⁻¹)).sum := by
  set a : ℝ := R ^ (1 / (n : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hR _
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have ha_pow : (a : ℂ) ^ n = (R : ℂ) := by
    change ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ n = (R : ℂ)
    exact_mod_cast rpow_one_div_pow_nat (by omega) hR
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  set Q₁ : ℂ[X] := G - C w
  set Q₂ : ℂ[X] := rescalePoly n R G - C (((R⁻¹ : ℝ) : ℂ) * w)
  have hGRm : (rescalePoly n R G).Monic := monic_rescalePoly (by omega) hR hGm hGd
  have hGRd : (rescalePoly n R G).natDegree = n := natDegree_rescalePoly (by omega) hR hGm hGd
  have hQ₂_monic : Q₂.Monic := by
    refine hGRm.sub_of_left ?_
    calc (C (((R⁻¹ : ℝ) : ℂ) * w)).degree ≤ 0 := Polynomial.degree_C_le
      _ < (n : WithBot ℕ) := by exact_mod_cast (show 0 < n by omega)
      _ = (rescalePoly n R G).degree := by
          rw [Polynomial.degree_eq_natDegree hGRm.ne_zero, hGRd]
  have hQ₂_deg : Q₂.natDegree = n := by
    rw [← hGRd]
    exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_C]; omega)
  have hQ₂_splits : Q₂.Splits := IsAlgClosed.splits Q₂
  have hQ₂_card : Q₂.roots.card = n := by
    rw [← hQ₂_deg, ← hQ₂_splits.natDegree_eq_card_roots]
  have hQ₂_prod : (Q₂.roots.map (fun r => X - C r)).prod = Q₂ :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ₂_monic
      (by rw [hQ₂_card, hQ₂_deg])
  have hQ₁_prod : Q₁ = ((Q₂.roots.map (fun r => (a : ℂ) * r)).map (fun r => X - C r)).prod := by
    apply Polynomial.funext
    intro z
    rw [Multiset.map_map, Polynomial.eval_multiset_prod, Multiset.map_map]
    have hmap : (Q₂.roots.map (eval z ∘ (fun r => X - C r) ∘ fun r => (a : ℂ) * r)) =
        Q₂.roots.map (fun r => (a : ℂ) * ((X - C r).eval ((a : ℂ)⁻¹ * z))) := by
      congr 1; ext r
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [ha_ne]
    rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hQ₂_card, ha_pow]
    have hev₂ : (Q₂.roots.map (fun r => (X - C r).eval ((a : ℂ)⁻¹ * z))).prod =
        Q₂.eval ((a : ℂ)⁻¹ * z) := by
      conv_rhs => rw [← hQ₂_prod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      rfl
    rw [hev₂]
    simp only [Q₁, Q₂, Polynomial.eval_sub, Polynomial.eval_C, eval_rescalePoly]
    have hmul : (a : ℂ) * ((a : ℂ)⁻¹ * z) = z := by field_simp [ha_ne]
    rw [hmul]
    push_cast
    field_simp [hRc]
  have hroots : Q₁.roots = Q₂.roots.map (fun r => (a : ℂ) * r) := by
    rw [hQ₁_prod, Polynomial.roots_multiset_prod_X_sub_C]
  change (Q₁.roots.map (fun r => (‖G.derivative.eval r‖)⁻¹)).sum =
    R ^ (1 / (n : ℝ) - 1) * (Q₂.roots.map (fun r => (‖(rescalePoly n R G).derivative.eval r‖)⁻¹)).sum
  rw [hroots, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun r _ => ?_
  simp only [Function.comp_apply]
  have hder := eval_derivative_rescalePoly n R G r
  have hnorm_der : ‖(rescalePoly n R G).derivative.eval r‖ =
      R ^ (1 / (n : ℝ) - 1) * ‖G.derivative.eval ((a : ℂ) * r)‖ := by
    rw [hder, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), Real.norm_of_nonneg ha_pos.le]
    have hexp : R⁻¹ * a = R ^ (1 / (n : ℝ) - 1) := by
      dsimp only [a]
      rw [Real.rpow_sub hR, Real.rpow_one]
      ring
    rw [hexp]
  rw [hnorm_der, mul_inv]
  have hRpow_ne : R ^ (1 / (n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  field_simp [hRpow_ne]

/-- Scaled exterior inverse expansion and fibre-average identity for any monic degree-n
polynomial G whose critical values all lie in closedBall 0 R (for R > 0). -/
theorem exterior_fibre_average_scaled {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ R) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ (φ g : ℂ → ℂ) (h : ℕ → ℂ),
      DifferentiableOn ℂ φ (ball (0 : ℂ) (R ^ (-(1 / (n : ℝ))))) ∧
      φ 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) (R ^ (-(1 / (n : ℝ)))), Hpoly n G u (φ u) = 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) (R ^ (-(1 / (n : ℝ))))) ∧
      g 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) (R ^ (-(1 / (n : ℝ)))), g u ^ 2 = φ u - u * deriv φ u) ∧
      (∀ u ∈ ball (0 : ℂ) (R ^ (-(1 / (n : ℝ)))), HasSum (fun k : ℕ => h k * u ^ k) (g u)) ∧
      (∀ ρ : ℝ, R < ρ →
        Summable (fun j : ℕ => ‖h (j + 2)‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))))) ∧
      ∀ ρ : ℝ, R < ρ → ∀ θ : ℝ,
        S G ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2 := by
  intro S
  set a : ℝ := R ^ (1 / (n : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hR _
  have ha_inv : a⁻¹ = R ^ (-(1 / (n : ℝ))) := by
    dsimp only [a]; rw [Real.rpow_neg hR.le]
  obtain ⟨φR, gR, hR_c, hφR_diff, hφR_0, hφR_H, hgR_diff, hgR_0, hgR_sq, hgR_sum,
    hhR_summ, hfibreR⟩ :=
    Part2Exterior.exterior_fibre_average hn (monic_rescalePoly (by omega) hR hGm hGd)
      (natDegree_rescalePoly (by omega) hR hGm hGd) (crit_rescalePoly hR hGcrit)
  let φ : ℂ → ℂ := fun u => φR ((a : ℂ) * u)
  let g : ℂ → ℂ := fun u => gR ((a : ℂ) * u)
  let h : ℕ → ℂ := fun k => hR_c k * (a : ℂ) ^ k
  have hmaps : MapsTo (fun u : ℂ => (a : ℂ) * u) (ball (0 : ℂ) (R ^ (-(1 / (n : ℝ))))) (ball 0 1) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    rw [← ha_inv] at hu
    calc a * ‖u‖ < a * a⁻¹ := mul_lt_mul_of_pos_left hu ha_pos
      _ = 1 := mul_inv_cancel₀ ha_pos.ne'
  have hmul_diff : DifferentiableOn ℂ (fun u : ℂ => (a : ℂ) * u)
      (ball (0 : ℂ) (R ^ (-(1 / (n : ℝ))))) :=
    (differentiableOn_const _).mul differentiableOn_id
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) (R ^ (-(1 / (n : ℝ))))) :=
    hφR_diff.comp hmul_diff hmaps
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (R ^ (-(1 / (n : ℝ))))) :=
    hgR_diff.comp hmul_diff hmaps
  have hφ_0 : φ 0 = 1 := by simp [φ, hφR_0]
  have hg_0 : g 0 = 1 := by simp [g, hgR_0]
  have hφ_H : ∀ u ∈ ball (0 : ℂ) (R ^ (-(1 / (n : ℝ)))), Hpoly n G u (φ u) = 1 := by
    intro u hu
    rw [← Hpoly_rescalePoly (by omega) hR G u (φ u)]
    exact hφR_H ((a : ℂ) * u) (hmaps hu)
  have hg_sq : ∀ u ∈ ball (0 : ℂ) (R ^ (-(1 / (n : ℝ)))), g u ^ 2 = φ u - u * deriv φ u := by
    intro u hu
    have hda_R : HasDerivAt φR (deriv φR ((a : ℂ) * u)) ((a : ℂ) * u) :=
      hφR_diff.hasDerivAt (isOpen_ball.mem_nhds (hmaps hu))
    have hda_mul : HasDerivAt (fun w : ℂ => (a : ℂ) * w) (a : ℂ) u := by
      simpa using (hasDerivAt_id u).const_mul (a : ℂ)
    have hda_φ : HasDerivAt φ (deriv φR ((a : ℂ) * u) * (a : ℂ)) u :=
      hda_R.comp u hda_mul
    rw [hda_φ.deriv]
    dsimp only [g, φ]
    rw [hgR_sq ((a : ℂ) * u) (hmaps hu)]
    ring
  have hg_sum : ∀ u ∈ ball (0 : ℂ) (R ^ (-(1 / (n : ℝ)))), HasSum (fun k : ℕ => h k * u ^ k) (g u) := by
    intro u hu
    have hs := hgR_sum ((a : ℂ) * u) (hmaps hu)
    refine hs.congr_fun fun k => ?_
    dsimp only [h]
    rw [mul_pow]
    ring
  have hh_summ : ∀ ρ : ℝ, R < ρ →
      Summable (fun j : ℕ => ‖h (j + 2)‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := lt_trans hR hρ
    have hq_gt : 1 < ρ / R := (one_lt_div hR).mpr hρ
    set r : ℝ := (ρ / R) ^ (1 / (n : ℝ))
    have hr_gt : 1 < r := Real.one_lt_rpow hq_gt (by positivity)
    have hs := hhR_summ r hr_gt
    refine hs.congr fun j => ?_
    dsimp only [h, r, a]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_mul (div_nonneg hρ_pos.le hR.le),
      Real.div_rpow hρ_pos.le hR.le, div_eq_mul_inv, ← Real.rpow_neg hR.le]
    have h1 : (1 / (n : ℝ)) * ((j + 2 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) / (n : ℝ) := by ring
    have h2 : (1 / (n : ℝ)) * -((j + 2 : ℕ) : ℝ) = -(((j + 2 : ℕ) : ℝ) / (n : ℝ)) := by ring
    rw [h1, h2, neg_neg, mul_comm]
  refine ⟨φ, g, h, hφ_diff, hφ_0, hφ_H, hg_diff, hg_0, hg_sq, hg_sum, hh_summ, ?_⟩
  intro ρ hρ θ
  have hρ_pos : 0 < ρ := lt_trans hR hρ
  have hq_gt : 1 < ρ / R := (one_lt_div hR).mpr hρ
  have hS := S_eq_rescalePoly hn hR hGm hGd ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  have hmul_arg : ((R⁻¹ : ℝ) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (((ρ / R : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    push_cast; ring
  rw [hmul_arg] at hS
  have hfib := hfibreR (ρ / R) hq_gt θ
  dsimp only at hfib
  dsimp only [S]
  rw [hS, hfib, ← mul_assoc]
  have hpref : R ^ (1 / (n : ℝ) - 1) * ((ρ / R) ^ (1 / (n : ℝ) - 1) / (n : ℝ)) =
      ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ) := by
    rw [Real.div_rpow hρ_pos.le hR.le]
    have hRpow_ne : R ^ (1 / (n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    field_simp [hRpow_ne]
  rw [hpref]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 2
  congr 1
  refine tsum_congr fun j => ?_
  dsimp only [h, a]
  have hterm : ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (j + 2) *
      ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) =
      (((ρ / R) ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) := by
    norm_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, Real.div_rpow hρ_pos.le hR.le,
      Real.rpow_neg hR.le, div_inv_eq_mul, mul_comm]
    congr 1
    congr 1
    ring
  calc hR_c (j + 2) * (((ρ / R) ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))
      = hR_c (j + 2) * (((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (j + 2) *
          ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I *
          ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) := by
          rw [hterm]
    _ = hR_c (j + 2) * ((R ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (j + 2) *
        ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) := by ring

end Scaling

/-! ### Section 2: Power series coefficients via Cauchy integral and local uniqueness -/

section Uniqueness

lemma powerSeries_eq_zero_of_hasSum_zero {a : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ u ∈ ball (0 : ℂ) s, HasSum (fun m : ℕ => a m * u ^ m) 0) :
    ∀ k : ℕ, a k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    set r₁ : ℝ := s / 2
    have hr₁_pos : 0 < r₁ := by positivity
    have hr₁_mem : (r₁ : ℂ) ∈ ball (0 : ℂ) s := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
      dsimp only [r₁]; linarith
    have htend0 : Tendsto (fun m : ℕ => ‖a m * (r₁ : ℂ) ^ m‖) atTop (nhds 0) := by
      simpa using ((h (r₁ : ℂ) hr₁_mem).summable.tendsto_atTop_zero).norm
    have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖a m‖ * r₁ ^ m ≤ B := by
      have hev : ∀ᶠ m in atTop, ‖a m * (r₁ : ℂ) ^ m‖ ≤ 1 := by
        have := htend0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        filter_upwards [this] with m hm
        rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hm
        exact hm.le
      rw [Filter.eventually_atTop] at hev
      obtain ⟨K, hK⟩ := hev
      let B' := max 1 (∑ m ∈ Finset.range K, ‖a m‖ * r₁ ^ m)
      refine ⟨B', le_trans zero_le_one (le_max_left _ _), fun m => ?_⟩
      by_cases hm : m < K
      · exact le_trans
          (Finset.single_le_sum (f := fun j => ‖a j‖ * r₁ ^ j)
            (fun j _ => mul_nonneg (norm_nonneg (a j)) (pow_nonneg hr₁_pos.le j))
            (Finset.mem_range.mpr hm))
          (le_max_right _ _)
      · push Not at hm
        have h1 := hK m hm
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le] at h1
        exact le_trans h1 (le_max_left _ _)
    obtain ⟨B, hB0, hB⟩ := hbdd
    have hbound : ∀ t : ℝ, 0 < t → t ≤ r₁ / 2 →
        ‖a k‖ ≤ (2 * B / r₁ ^ (k + 1)) * t := by
      intro t ht_pos ht_le
      have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) s := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        dsimp only [r₁] at ht_le; linarith
      have hs0 := h (t : ℂ) ht_mem
      have hs_k : HasSum (fun m : ℕ => a (m + k) * (t : ℂ) ^ (m + k)) 0 := by
        have h1 := (hasSum_nat_add_iff' k).mpr hs0
        have hzero : ∑ j ∈ Finset.range k, a j * (t : ℂ) ^ j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), zero_mul]
        rw [hzero, sub_zero] at h1
        exact h1
      have htk_ne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht_pos.ne')
      have hs_div : HasSum (fun m : ℕ => a (m + k) * (t : ℂ) ^ m) 0 := by
        have h1 := hs_k.mul_right ((t : ℂ) ^ k)⁻¹
        rw [zero_mul] at h1
        refine h1.congr_fun fun m => ?_
        rw [pow_add]
        field_simp [htk_ne]
      have hs_tail : HasSum (fun m : ℕ => a (m + 1 + k) * (t : ℂ) ^ (m + 1)) (-a k) := by
        have h1 := (hasSum_nat_add_iff' 1).mpr hs_div
        simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at h1
        exact h1.congr_fun fun m => by ring_nf
      have hnorm_ak : ‖a k‖ = ‖∑' m : ℕ, a (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ := by
        rw [hs_tail.tsum_eq, norm_neg]
      have hterm_le : ∀ m : ℕ,
          ‖a (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ ≤ (B / r₁ ^ (k + 1)) * t * (1 / 2 : ℝ) ^ m := by
        intro m
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have hratio : (t / r₁) ^ m ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_left₀ (div_nonneg ht_pos.le hr₁_pos.le)
            ((div_le_div_iff₀ hr₁_pos two_pos).mpr (by linarith)) m
        calc ‖a (m + 1 + k)‖ * t ^ (m + 1)
            = (‖a (m + 1 + k)‖ * r₁ ^ (m + 1 + k)) * (t / r₁ ^ (k + 1)) * (t / r₁) ^ m := by
              have hpow : r₁ ^ (m + 1 + k) = r₁ ^ (k + 1) * r₁ ^ m := by rw [← pow_add]; ring_nf
              have hr1 : r₁ ^ (k + 1) ≠ 0 := pow_ne_zero _ hr₁_pos.ne'
              have hr2 : r₁ ^ m ≠ 0 := pow_ne_zero _ hr₁_pos.ne'
              rw [hpow, pow_succ, div_pow t r₁ m]
              field_simp [hr1, hr2]
          _ ≤ B * (t / r₁ ^ (k + 1)) * (1 / 2 : ℝ) ^ m := by
              have hle1 : ‖a (m + 1 + k)‖ * r₁ ^ (m + 1 + k) ≤ B := hB (m + 1 + k)
              have hfac_nn : 0 ≤ t / r₁ ^ (k + 1) := div_nonneg ht_pos.le (pow_nonneg hr₁_pos.le _)
              calc (‖a (m + 1 + k)‖ * r₁ ^ (m + 1 + k)) * (t / r₁ ^ (k + 1)) * (t / r₁) ^ m
                  ≤ B * (t / r₁ ^ (k + 1)) * (t / r₁) ^ m := by gcongr
                _ ≤ B * (t / r₁ ^ (k + 1)) * (1 / 2 : ℝ) ^ m := by gcongr
          _ = (B / r₁ ^ (k + 1)) * t * (1 / 2 : ℝ) ^ m := by ring
      have hgeom : Summable (fun m : ℕ => (B / r₁ ^ (k + 1)) * t * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hsumm_norm : Summable (fun m : ℕ => ‖a (m + 1 + k) * (t : ℂ) ^ (m + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom
      rw [hnorm_ak]
      calc ‖∑' m : ℕ, a (m + 1 + k) * (t : ℂ) ^ (m + 1)‖
          ≤ ∑' m : ℕ, ‖a (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ := norm_tsum_le_tsum_norm hsumm_norm
        _ ≤ ∑' m : ℕ, (B / r₁ ^ (k + 1)) * t * (1 / 2 : ℝ) ^ m :=
            hsumm_norm.tsum_le_tsum hterm_le hgeom
        _ = (B / r₁ ^ (k + 1)) * t * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
        _ = (B / r₁ ^ (k + 1)) * t * (1 - (1 / 2 : ℝ))⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = (2 * B / r₁ ^ (k + 1)) * t := by ring
    by_contra hne
    have hpos : 0 < ‖a k‖ := norm_pos_iff.mpr hne
    set C : ℝ := 2 * B / r₁ ^ (k + 1) + 1
    have hC_pos : 0 < C := by positivity
    set t : ℝ := min (r₁ / 2) (‖a k‖ / (2 * C))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le1 : t ≤ r₁ / 2 := min_le_left _ _
    have ht_le2 : t ≤ ‖a k‖ / (2 * C) := min_le_right _ _
    have hle := hbound t ht_pos ht_le1
    have h1 : (2 * B / r₁ ^ (k + 1)) * t ≤ C * t := by
      gcongr; dsimp only [C]; linarith
    have h2 : C * t ≤ ‖a k‖ / 2 := by
      calc C * t ≤ C * (‖a k‖ / (2 * C)) := mul_le_mul_of_nonneg_left ht_le2 hC_pos.le
        _ = ‖a k‖ / 2 := by field_simp [hC_pos.ne']
    linarith

lemma coeff_eq_circleIntegral {f : ℂ → ℂ} {c : ℕ → ℂ} {r s : ℝ}
    (hs0 : 0 < s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) r))
    (hsum : ∀ u ∈ ball (0 : ℂ) r, HasSum (fun k : ℕ => c k * u ^ k) (f u))
    (k : ℕ) :
    c k = (2 * Real.pi * Complex.I)⁻¹ • ∮ u in C(0, s), f u / u ^ (k + 1) := by
  let s_nn : NNReal := ⟨s, hs0.le⟩
  have hs_nn_pos : (0 : NNReal) < s_nn := hs0
  have hf_cl : DifferentiableOn ℂ f (closedBall (0 : ℂ) (s_nn : ℝ)) :=
    hf.mono (Metric.closedBall_subset_ball hsr)
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 s_nn) 0 s_nn :=
    hf_cl.hasFPowerSeriesOnBall hs_nn_pos
  let d : ℕ → ℂ := fun m => cauchyPowerSeries f 0 s_nn m (fun _ => 1)
  have hd_apply : ∀ m : ℕ, ∀ u : ℂ, cauchyPowerSeries f 0 s_nn m (fun _ => u) = d m * u ^ m := by
    intro m u
    have h1 : (fun _ : Fin m => u) = (fun _ : Fin m => u • (1 : ℂ)) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp [d, Finset.prod_const, mul_comm]
  have hdiff_zero : ∀ u ∈ ball (0 : ℂ) s, HasSum (fun m : ℕ => (c m - d m) * u ^ m) 0 := by
    intro u hu
    have hu_r : u ∈ ball (0 : ℂ) r := Metric.ball_subset_ball hsr.le hu
    have hc_u := hsum u hu_r
    have hu_eb : u ∈ Metric.eball (0 : ℂ) (s_nn : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast mem_ball_zero_iff.mp hu)
    have hd_u : HasSum (fun m : ℕ => d m * u ^ m) (f u) := by
      have := hp.hasSum hu_eb
      rw [zero_add] at this
      simpa only [hd_apply] using this
    have hsub := hc_u.sub hd_u
    rw [sub_self] at hsub
    exact hsub.congr_fun fun m => by ring
  have hcd : c k = d k := sub_eq_zero.mp (powerSeries_eq_zero_of_hasSum_zero hs0 hdiff_zero k)
  rw [hcd]
  dsimp only [d]
  rw [cauchyPowerSeries_apply]
  congr 1
  refine circleIntegral.integral_congr hs0.le fun u _ => ?_
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, pow_succ]
  ring

lemma sub_pow_eq_mul_sum (v₁ v₂ : ℂ) (k : ℕ) :
    v₁ ^ k - v₂ ^ k = (v₁ - v₂) * ∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - j) =
        v₂ * ∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hsum, mul_add, ← mul_assoc, mul_comm (v₁ - v₂) v₂, mul_assoc, ← ih]
    ring

noncomputable def HpolyDiffFactor (n : ℕ) (G : ℂ[X]) (u v₁ v₂ : ℂ) : ℂ :=
  (∑ j ∈ Finset.range n, v₁ ^ j * v₂ ^ (n - 1 - j)) +
    ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) *
      (∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j))

lemma Hpoly_sub_eq_mul {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n)
    (u v₁ v₂ : ℂ) :
    Hpoly n G u v₁ - Hpoly n G u v₂ = (v₁ - v₂) * HpolyDiffFactor n G u v₁ v₂ := by
  have hGn : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
  unfold Hpoly HpolyDiffFactor
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hGn, Nat.sub_self, pow_zero]
  simp only [one_mul]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, sub_pow_eq_mul_sum v₁ v₂ n, mul_add]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, sub_pow_eq_mul_sum v₁ v₂ k]
  ring

lemma HpolyDiffFactor_diag {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n)
    (u v : ℂ) :
    HpolyDiffFactor n G u v v = Hpoly_v n G u v := by
  have hGn : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
  unfold HpolyDiffFactor Hpoly_v
  rw [Finset.sum_range_succ, hGn, Nat.sub_self, pow_zero, one_mul, one_mul, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hsum : ∑ j ∈ Finset.range k, v ^ j * v ^ (k - 1 - j) = (k : ℂ) * v ^ (k - 1) := by
      have h1 : ∀ j ∈ Finset.range k, v ^ j * v ^ (k - 1 - j) = v ^ (k - 1) := by
        intro j hj
        have hj_lt : j < k := Finset.mem_range.mp hj
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
  · have h1 : ∀ j ∈ Finset.range n, v ^ j * v ^ (n - 1 - j) = v ^ (n - 1) := by
      intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma continuous_HpolyDiffFactor (n : ℕ) (G : ℂ[X]) :
    Continuous (fun p : ℂ × ℂ × ℂ => HpolyDiffFactor n G p.1 p.2.1 p.2.2) := by
  unfold HpolyDiffFactor
  refine Continuous.add ?_ ?_
  · refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_fst.comp continuous_snd).pow j).mul
      ((continuous_snd.comp continuous_snd).pow (n - 1 - j))
  · refine continuous_finsetSum _ fun k _ => ?_
    refine (continuous_const.mul (continuous_fst.pow (n - k))).mul ?_
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_fst.comp continuous_snd).pow j).mul
      ((continuous_snd.comp continuous_snd).pow (k - 1 - j))

lemma exterior_coeff_unique {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {φ₁ g₁ φ₂ g₂ : ℂ → ℂ} {h₁ h₂ : ℕ → ℂ}
    (hφ₁_diff : DifferentiableOn ℂ φ₁ (ball (0 : ℂ) r₁)) (hφ₁_0 : φ₁ 0 = 1)
    (hφ₁_H : ∀ u ∈ ball (0 : ℂ) r₁, Hpoly n G u (φ₁ u) = 1)
    (hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) r₁)) (hg₁_0 : g₁ 0 = 1)
    (hg₁_sq : ∀ u ∈ ball (0 : ℂ) r₁, g₁ u ^ 2 = φ₁ u - u * deriv φ₁ u)
    (hg₁_sum : ∀ u ∈ ball (0 : ℂ) r₁, HasSum (fun k : ℕ => h₁ k * u ^ k) (g₁ u))
    (hφ₂_diff : DifferentiableOn ℂ φ₂ (ball (0 : ℂ) r₂)) (hφ₂_0 : φ₂ 0 = 1)
    (hφ₂_H : ∀ u ∈ ball (0 : ℂ) r₂, Hpoly n G u (φ₂ u) = 1)
    (hg₂_diff : DifferentiableOn ℂ g₂ (ball (0 : ℂ) r₂)) (hg₂_0 : g₂ 0 = 1)
    (hg₂_sq : ∀ u ∈ ball (0 : ℂ) r₂, g₂ u ^ 2 = φ₂ u - u * deriv φ₂ u)
    (hg₂_sum : ∀ u ∈ ball (0 : ℂ) r₂, HasSum (fun k : ℕ => h₂ k * u ^ k) (g₂ u)) :
    ∀ k : ℕ, h₁ k = h₂ k := by
  have hD_cont := continuous_HpolyDiffFactor n G
  have hD_val : HpolyDiffFactor n G 0 1 1 = (n : ℂ) := by
    unfold HpolyDiffFactor
    have h2 : ∑ k ∈ Finset.range n, G.coeff k * (0 : ℂ) ^ (n - k) *
        (∑ j ∈ Finset.range k, (1 : ℂ) ^ j * (1 : ℂ) ^ (k - 1 - j)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hpos : n - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
        simp [zero_pow hpos]
    rw [h2, add_zero]
    simp
  have hφ₁_cont0 : ContinuousAt φ₁ 0 :=
    hφ₁_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  have hφ₂_cont0 : ContinuousAt φ₂ 0 :=
    hφ₂_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₂))
  have hD_ev : ∀ᶠ u in nhds (0 : ℂ), HpolyDiffFactor n G u (φ₁ u) (φ₂ u) ≠ 0 := by
    have hcomp : ContinuousAt (fun u : ℂ => HpolyDiffFactor n G u (φ₁ u) (φ₂ u)) 0 :=
      ContinuousAt.comp (f := fun u : ℂ => (u, (φ₁ u, φ₂ u)))
        (g := fun p : ℂ × ℂ × ℂ => HpolyDiffFactor n G p.1 p.2.1 p.2.2)
        hD_cont.continuousAt (continuousAt_id.prodMk (hφ₁_cont0.prodMk hφ₂_cont0))
    have hne : HpolyDiffFactor n G 0 (φ₁ 0) (φ₂ 0) ≠ 0 := by
      rw [hφ₁_0, hφ₂_0, hD_val]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact hcomp.eventually_ne hne
  have hφ_ev : φ₁ =ᶠ[nhds (0 : ℂ)] φ₂ := by
    filter_upwards [hD_ev, isOpen_ball.mem_nhds (mem_ball_self hr₁),
      isOpen_ball.mem_nhds (mem_ball_self hr₂)] with u hD hu₁ hu₂
    have hsub := Hpoly_sub_eq_mul hGm hGd u (φ₁ u) (φ₂ u)
    rw [hφ₁_H u hu₁, hφ₂_H u hu₂, sub_self] at hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub.symm).resolve_right hD)
  have hg₁_cont0 : ContinuousAt g₁ 0 :=
    hg₁_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  have hg₂_cont0 : ContinuousAt g₂ 0 :=
    hg₂_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₂))
  have hg_sum_ne : ∀ᶠ u in nhds (0 : ℂ), g₁ u + g₂ u ≠ 0 := by
    have hne : g₁ 0 + g₂ 0 ≠ 0 := by rw [hg₁_0, hg₂_0]; norm_num
    exact (hg₁_cont0.add hg₂_cont0).eventually_ne hne
  have hg_ev : g₁ =ᶠ[nhds (0 : ℂ)] g₂ := by
    filter_upwards [hφ_ev, hφ_ev.deriv, hg_sum_ne,
      isOpen_ball.mem_nhds (mem_ball_self hr₁),
      isOpen_ball.mem_nhds (mem_ball_self hr₂)] with u hφu hdφu hsum_ne hu₁ hu₂
    have hsq : g₁ u ^ 2 - g₂ u ^ 2 = 0 := by
      rw [hg₁_sq u hu₁, hg₂_sq u hu₂, hφu, hdφu, sub_self]
    have hfac : (g₁ u - g₂ u) * (g₁ u + g₂ u) = 0 := by linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)
  change ∀ᶠ u in nhds (0 : ℂ), g₁ u = g₂ u at hg_ev
  rw [Metric.eventually_nhds_iff] at hg_ev
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := hg_ev
  have hmin_pos : 0 < min (min r₁ r₂) δ := lt_min (lt_min hr₁ hr₂) hδ_pos
  set s : ℝ := min (min r₁ r₂) δ / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_lt_min : s < min (min r₁ r₂) δ := by dsimp only [s]; linarith
  have hs_lt_r₁ : s < r₁ :=
    lt_of_lt_of_le hs_lt_min (le_trans (min_le_left _ _) (min_le_left _ _))
  have hs_lt_r₂ : s < r₂ :=
    lt_of_lt_of_le hs_lt_min (le_trans (min_le_left _ _) (min_le_right _ _))
  have hs_lt_δ : s < δ :=
    lt_of_lt_of_le hs_lt_min (min_le_right _ _)
  intro k
  rw [coeff_eq_circleIntegral hs_pos hs_lt_r₁ hg₁_diff hg₁_sum k,
    coeff_eq_circleIntegral hs_pos hs_lt_r₂ hg₂_diff hg₂_sum k]
  congr 1
  refine circleIntegral.integral_congr hs_pos.le fun u hu => ?_
  have hu_dist : dist u 0 < δ := by
    rw [mem_sphere_iff_norm, sub_zero] at hu
    rw [dist_zero_right, hu]
    exact hs_lt_δ
  rw [hδ_eq hu_dist]

end Uniqueness

/-! ### Section 3: Parametric circle integrals and Cauchy integral formula for simple roots -/

section CircleIntegralHolo

lemma continuousOn_circleIntegral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {F : X → ℂ → ℂ} {S : Set X} {c : ℂ} {R : ℝ}
    (hS : IsCompact S) (hR : 0 < R)
    (hF_cont : ContinuousOn (fun p : X × ℂ => F p.1 p.2) (S ×ˢ sphere c R)) :
    ContinuousOn (fun x => ∮ z in C(c, R), F x z) S := by
  have hcomp : IsCompact (S ×ˢ sphere c R) := hS.prod (isCompact_sphere c R)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF_cont
  have hcm_mem : ∀ θ : ℝ, circleMap c R θ ∈ sphere c R := fun θ => by
    simp [circleMap, abs_of_pos hR]
  have hcm_cont : Continuous (circleMap c R) := continuous_circleMap c R
  have hdcm_cont : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
    have : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * Complex.I := by
      ext θ; exact deriv_circleMap c R θ
    rw [this]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hdcm_norm : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = R := fun θ => by
    rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR]
  have heq : (fun x => ∮ z in C(c, R), F x z) =
      fun x => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        deriv (circleMap c R) θ • F x (circleMap c R θ) := by
    ext x
    unfold circleIntegral
    exact intervalIntegral.integral_of_le (by positivity)
  rw [heq]
  refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ : ℝ => R * max M 0) ?_ ?_ ?_ ?_
  · intro x hx
    have hcont : Continuous (fun θ : ℝ => deriv (circleMap c R) θ • F x (circleMap c R θ)) := by
      refine hdcm_cont.smul ?_
      exact hF_cont.comp_continuous (continuous_const.prodMk hcm_cont) (fun θ => ⟨hx, hcm_mem θ⟩)
    exact hcont.aestronglyMeasurable
  · intro x hx
    filter_upwards with θ
    rw [norm_smul, hdcm_norm]
    exact mul_le_mul_of_nonneg_left (le_trans (hM (x, circleMap c R θ) ⟨hx, hcm_mem θ⟩)
      (le_max_left _ _)) hR.le
  · exact MeasureTheory.integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  · filter_upwards with θ
    simp only [smul_eq_mul]
    exact continuousOn_const.mul (hF_cont.comp (f := fun x => (x, circleMap c R θ))
      (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hcm_mem θ⟩))

lemma differentiableAt_circleIntegral
    {F : ℂ → ℂ → ℂ} {β₀ c : ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R)
    (hF_diff : ∀ z ∈ sphere c R, DifferentiableOn ℂ (fun β => F β z) (ball β₀ (2 * δ)))
    (hF_cont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (closedBall β₀ (3 * δ / 2) ×ˢ sphere c R)) :
    DifferentiableAt ℂ (fun β => ∮ z in C(c, R), F β z) β₀ := by
  have hcomp : IsCompact (closedBall β₀ (3 * δ / 2) ×ˢ sphere c R) :=
    (isCompact_closedBall β₀ _).prod (isCompact_sphere c R)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF_cont
  set M₀ : ℝ := max M 0
  have hcm_mem : ∀ θ : ℝ, circleMap c R θ ∈ sphere c R := fun θ => by
    simp [circleMap, abs_of_pos hR]
  have hcm_cont : Continuous (circleMap c R) := continuous_circleMap c R
  have hdcm_cont : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
    have : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * Complex.I := by
      ext θ; exact deriv_circleMap c R θ
    rw [this]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hdcm_norm : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = R := fun θ => by
    rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR]
  let G : ℂ → ℝ → ℂ := fun β θ => deriv (circleMap c R) θ • F β (circleMap c R θ)
  let G' : ℂ → ℝ → ℂ := fun β θ =>
    deriv (circleMap c R) θ • deriv (fun w => F w (circleMap c R θ)) β
  have hsub1 : ball β₀ (δ / 2) ⊆ closedBall β₀ (3 * δ / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hsub2 : closedBall β₀ (3 * δ / 2) ⊆ ball β₀ (2 * δ) :=
    closedBall_subset_ball (by linarith)
  have hF_meas : ∀ᶠ β in nhds β₀,
      MeasureTheory.AEStronglyMeasurable (G β) (MeasureTheory.volume.restrict (uIoc 0 (2 * Real.pi))) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < δ / 2))] with β hβ
    have hcont : Continuous (G β) :=
      hdcm_cont.smul (hF_cont.comp_continuous (continuous_const.prodMk hcm_cont)
        (fun θ => ⟨hsub1 hβ, hcm_mem θ⟩))
    exact hcont.aestronglyMeasurable
  have hF_int : IntervalIntegrable (G β₀) MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : Continuous (G β₀) :=
      hdcm_cont.smul (hF_cont.comp_continuous (continuous_const.prodMk hcm_cont)
        (fun θ => ⟨hsub1 (mem_ball_self (by linarith)), hcm_mem θ⟩))
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (G' β₀)
      (MeasureTheory.volume.restrict (uIoc 0 (2 * Real.pi))) := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / δ)
    let tseq : ℕ → ℝ := fun m => ((m + m₀ + 1 : ℕ) : ℝ)⁻¹
    let fseq : ℕ → ℝ → ℂ := fun m θ =>
      deriv (circleMap c R) θ •
        ((F (β₀ + (tseq m : ℂ)) (circleMap c R θ) - F β₀ (circleMap c R θ)) / (tseq m : ℂ))
    have htseq_pos : ∀ m : ℕ, 0 < tseq m := fun m => by
      dsimp only [tseq]; positivity
    have hfseq_meas : ∀ m : ℕ, MeasureTheory.AEStronglyMeasurable (fseq m)
        (MeasureTheory.volume.restrict (uIoc 0 (2 * Real.pi))) := by
      intro m
      have hpos : (0 : ℝ) < (m + m₀ + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlt : tseq m < δ := by
        dsimp only [tseq]
        rw [inv_lt_comm₀ hpos hδ, ← one_div]
        have : (m₀ : ℝ) < (m + m₀ + 1 : ℕ) := by exact_mod_cast (show m₀ < m + m₀ + 1 by omega)
        linarith
      have hmem : β₀ + (tseq m : ℂ) ∈ closedBall β₀ (3 * δ / 2) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (htseq_pos m).le]
        linarith
      have hcont1 : Continuous (fun θ => F (β₀ + (tseq m : ℂ)) (circleMap c R θ)) :=
        hF_cont.comp_continuous (continuous_const.prodMk hcm_cont) (fun θ => ⟨hmem, hcm_mem θ⟩)
      have hcont2 : Continuous (fun θ => F β₀ (circleMap c R θ)) :=
        hF_cont.comp_continuous (continuous_const.prodMk hcm_cont)
          (fun θ => ⟨hsub1 (mem_ball_self (by linarith)), hcm_mem θ⟩)
      exact (hdcm_cont.smul ((hcont1.sub hcont2).div_const _)).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hfseq_meas ?_
    filter_upwards with θ
    have hda : HasDerivAt (fun w => F w (circleMap c R θ))
        (deriv (fun w => F w (circleMap c R θ)) β₀) β₀ :=
      (hF_diff (circleMap c R θ) (hcm_mem θ)).hasDerivAt
        (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
    have htend_inv : Tendsto (fun m : ℕ => (tseq m : ℂ)) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have hreal : Tendsto tseq atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (m₀ + 1)))
        have hc : Tendsto (fun m : ℕ => (tseq m : ℂ)) atTop (nhds ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa using hc
      · simp only [mem_compl_iff, mem_singleton_iff]
        exact Complex.ofReal_ne_zero.mpr (htseq_pos m).ne'
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hda).comp htend_inv
    have hlim' : Tendsto (fun m : ℕ =>
        (F (β₀ + (tseq m : ℂ)) (circleMap c R θ) - F β₀ (circleMap c R θ)) / (tseq m : ℂ)) atTop
        (nhds (deriv (fun w => F w (circleMap c R θ)) β₀)) := by
      refine hlim.congr fun m => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    exact hlim'.const_smul (deriv (circleMap c R) θ)
  have h_bound : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ uIoc 0 (2 * Real.pi) →
      ∀ β ∈ ball β₀ (δ / 2), ‖G' β θ‖ ≤ R * (M₀ / (δ / 2)) := by
    filter_upwards with θ _ β hβ
    dsimp only [G']
    rw [norm_smul, hdcm_norm]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have hcl_sub : closedBall β (δ / 2) ⊆ closedBall β₀ (3 * δ / 2) := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      rw [mem_ball] at hβ
      calc dist w β₀ ≤ dist w β + dist β β₀ := dist_triangle w β β₀
        _ ≤ δ / 2 + δ / 2 := add_le_add hw hβ.le
        _ ≤ 3 * δ / 2 := by linarith
    have hd_cl : DiffContOnCl ℂ (fun w => F w (circleMap c R θ)) (ball β (δ / 2)) :=
      ((hF_diff (circleMap c R θ) (hcm_mem θ)).mono
        (closure_ball_subset_closedBall.trans (hcl_sub.trans hsub2))).diffContOnCl
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) hd_cl fun w hw => ?_
    exact le_trans (hM (w, circleMap c R θ) ⟨hcl_sub (sphere_subset_closedBall hw), hcm_mem θ⟩)
      (le_max_left _ _)
  have h_diff : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ uIoc 0 (2 * Real.pi) →
      ∀ β ∈ ball β₀ (δ / 2), HasDerivAt (fun w => G w θ) (G' β θ) β := by
    filter_upwards with θ _ β hβ
    have hda : HasDerivAt (fun w => F w (circleMap c R θ))
        (deriv (fun w => F w (circleMap c R θ)) β) β :=
      (hF_diff (circleMap c R θ) (hcm_mem θ)).hasDerivAt
        (isOpen_ball.mem_nhds (hsub2 (hsub1 hβ)))
    exact hda.const_smul (deriv (circleMap c R) θ)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < δ / 2)))
    hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  exact hres.2.differentiableAt

lemma root_eq_circleIntegral_of_unique_simple {P : ℂ[X]} {c v₀ : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hv₀ : v₀ ∈ ball c ε)
    (hroot : P.eval v₀ = 0)
    (huniq : ∀ v ∈ closedBall c ε, v ≠ v₀ → P.eval v ≠ 0)
    (hsimple : P.derivative.eval v₀ ≠ 0) :
    v₀ = (2 * Real.pi * Complex.I)⁻¹ • ∮ v in C(c, ε), v * P.derivative.eval v / P.eval v := by
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hP'_eq : P.derivative = Q + (X - C v₀) * Q.derivative := by
    rw [hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hQ_ne : ∀ v ∈ closedBall c ε, Q.eval v ≠ 0 := by
    intro v hv
    by_cases hvv₀ : v = v₀
    · subst hvv₀
      have h1 : P.derivative.eval v = Q.eval v := by
        rw [hP'_eq]; simp
      rwa [← h1]
    · intro hQ0
      have hP0 : P.eval v = 0 := by rw [hPQ, Polynomial.eval_mul, hQ0, mul_zero]
      exact huniq v hv hvv₀ hP0
  have hcongr : (∮ v in C(c, ε), v * P.derivative.eval v / P.eval v) =
      ∮ v in C(c, ε), ((v - v₀)⁻¹ • v + v * Q.derivative.eval v / Q.eval v) := by
    refine circleIntegral.integral_congr hε.le fun v hv => ?_
    have hv_cl : v ∈ closedBall c ε := sphere_subset_closedBall hv
    have hvv₀ : v ≠ v₀ := by
      intro heq; subst heq
      rw [mem_sphere_iff_norm] at hv
      rw [mem_ball, dist_eq_norm] at hv₀
      linarith
    have hsub_ne : v - v₀ ≠ 0 := sub_ne_zero.mpr hvv₀
    have hQv_ne : Q.eval v ≠ 0 := hQ_ne v hv_cl
    have hPv : P.eval v = (v - v₀) * Q.eval v := by
      rw [hPQ]; simp
    have hP'v : P.derivative.eval v = Q.eval v + (v - v₀) * Q.derivative.eval v := by
      rw [hP'_eq]; simp
    rw [hPv, hP'v, smul_eq_mul]
    field_simp [hsub_ne, hQv_ne]
  have hQ_diff : DifferentiableOn ℂ (fun v => v * Q.derivative.eval v / Q.eval v) (closedBall c ε) := by
    refine (differentiableOn_id.mul Q.derivative.differentiable.differentiableOn).div
      Q.differentiable.differentiableOn hQ_ne
  have hQ_int0 : (∮ v in C(c, ε), v * Q.derivative.eval v / Q.eval v) = 0 :=
    (hQ_diff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hε.le
  have h1_int : CircleIntegrable (fun v : ℂ => (v - v₀)⁻¹ • v) c ε := by
    refine ContinuousOn.circleIntegrable hε.le ?_
    refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun v hv => ?_).smul
      continuousOn_id
    dsimp only [Pi.sub_apply, id_eq]
    rw [sub_ne_zero]
    intro heq; subst heq
    rw [mem_sphere_iff_norm] at hv
    rw [mem_ball, dist_eq_norm] at hv₀
    linarith
  have h2_int : CircleIntegrable (fun v : ℂ => v * Q.derivative.eval v / Q.eval v) c ε :=
    (hQ_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hε.le
  rw [hcongr, circleIntegral.integral_add h1_int h2_int, hQ_int0, add_zero]
  have hcauchy := (differentiableOn_id (𝕜 := ℂ) (s := closedBall c ε)).mono
    closure_ball_subset_closedBall |>.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hv₀
  exact hcauchy.symm

end CircleIntegralHolo

/-! ### Section 4: Local holomorphy of exterior coefficients and main H2 proof -/

section MainH2

lemma norm_pow_sub_one_le {v : ℂ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hv : ‖v - 1‖ ≤ ε) (m : ℕ) :
    ‖v ^ m - 1‖ ≤ ε * (m : ℝ) * 2 ^ m := by
  have hv_norm : ‖v‖ ≤ 2 := by
    have h1 := norm_sub_norm_le v 1
    simp only [norm_one] at h1
    linarith
  have hsub := sub_pow_eq_mul_sum v 1 m
  simp only [one_pow, mul_one] at hsub
  rw [hsub, norm_mul]
  have hsum : ‖∑ j ∈ Finset.range m, v ^ j‖ ≤ (m : ℝ) * 2 ^ m := by
    calc ‖∑ j ∈ Finset.range m, v ^ j‖
        ≤ ∑ j ∈ Finset.range m, ‖v ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range m, (2 : ℝ) ^ m := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_pow]
          have hj_le : j ≤ m := le_of_lt (Finset.mem_range.mp hj)
          calc ‖v‖ ^ j ≤ 2 ^ j := pow_le_pow_left₀ (norm_nonneg _) hv_norm j
            _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj_le
      _ = (m : ℝ) * 2 ^ m := by simp
  calc ‖v - 1‖ * ‖∑ j ∈ Finset.range m, v ^ j‖
      ≤ ε * ((m : ℝ) * 2 ^ m) := mul_le_mul hv hsum (norm_nonneg _) hε0
    _ = ε * (m : ℝ) * 2 ^ m := by ring

/-- Local uniform lower bound on `HpolyDiffFactor` and nonvanishing of `H - 1` on `sphere 1 ε`. -/
lemma local_Hpoly_bounds {n : ℕ} (hn : 2 ≤ n) {Fβ : ℂ → ℂ[X]}
    {β₀ : ℂ} {δ M ε r₀ : ℝ}
    (hM1 : 1 ≤ M) (hε_pos : 0 < ε) (hε_le_1 : ε ≤ 1)
    (hε_le_bound : ε ≤ 1 / (8 * (n : ℝ) * 4 ^ n))
    (hr₀_pos : 0 < r₀) (hr₀_le_1 : r₀ ≤ 1)
    (hr₀_le_D : r₀ ≤ 1 / (4 * M * (n : ℝ) * 2 ^ n))
    (hr₀_le_S : r₀ ≤ ε / (4 * M))
    (hFβ_md : ∀ β ∈ closedBall β₀ (3 * δ / 2), (Fβ β).Monic ∧ (Fβ β).natDegree = n)
    (hM : ∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ k ∈ Finset.range (n + 1), ‖(Fβ β).coeff k‖ ≤ M) :
    (∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ u ∈ closedBall (0 : ℂ) r₀,
      ∀ v₁ ∈ closedBall (1 : ℂ) ε, ∀ v₂ ∈ closedBall (1 : ℂ) ε,
        (n : ℝ) / 2 ≤ ‖HpolyDiffFactor n (Fβ β) u v₁ v₂‖) ∧
    (∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ u ∈ closedBall (0 : ℂ) r₀,
      ∀ v ∈ sphere (1 : ℂ) ε, Hpoly n (Fβ β) u v - 1 ≠ 0) := by
  have hM_pos : 0 < M := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_lower : ∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ u ∈ closedBall (0 : ℂ) r₀,
      ∀ v₁ ∈ closedBall (1 : ℂ) ε, ∀ v₂ ∈ closedBall (1 : ℂ) ε,
        (n : ℝ) / 2 ≤ ‖HpolyDiffFactor n (Fβ β) u v₁ v₂‖ := by
    intro β hβ u hu v₁ hv₁ v₂ hv₂
    have hu_le : ‖u‖ ≤ r₀ := by simpa [mem_closedBall_zero_iff] using hu
    have hv₁_le : ‖v₁ - 1‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hv₁
    have hv₂_le : ‖v₂ - 1‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hv₂
    have hv₁_n : ‖v₁‖ ≤ 2 := by have := norm_sub_norm_le v₁ 1; simp only [norm_one] at this; linarith
    have hv₂_n : ‖v₂‖ ≤ 2 := by have := norm_sub_norm_le v₂ 1; simp only [norm_one] at this; linarith
    have hD_bound : ‖HpolyDiffFactor n (Fβ β) u v₁ v₂ - (n : ℂ)‖ ≤ (n : ℝ) / 2 := by
      unfold HpolyDiffFactor
      have hsplit : (∑ j ∈ Finset.range n, v₁ ^ j * v₂ ^ (n - 1 - j)) +
          (∑ k ∈ Finset.range n, (Fβ β).coeff k * u ^ (n - k) *
            ∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j)) - (n : ℂ) =
          (∑ j ∈ Finset.range n, (v₁ ^ j * v₂ ^ (n - 1 - j) - 1)) +
          (∑ k ∈ Finset.range n, (Fβ β).coeff k * u ^ (n - k) *
            ∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        ring
      rw [hsplit]
      have hterm1 : ‖∑ j ∈ Finset.range n, (v₁ ^ j * v₂ ^ (n - 1 - j) - 1)‖ ≤ (n : ℝ) / 4 := by
        calc ‖∑ j ∈ Finset.range n, (v₁ ^ j * v₂ ^ (n - 1 - j) - 1)‖
            ≤ ∑ j ∈ Finset.range n, ‖v₁ ^ j * v₂ ^ (n - 1 - j) - 1‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range n, (2 * ε * (n : ℝ) * 4 ^ n) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_lt : j < n := Finset.mem_range.mp hj
              have hdecomp : v₁ ^ j * v₂ ^ (n - 1 - j) - 1 =
                  (v₁ ^ j - 1) * v₂ ^ (n - 1 - j) + (v₂ ^ (n - 1 - j) - 1) := by ring
              rw [hdecomp]
              have h1 := norm_pow_sub_one_le hε_pos.le hε_le_1 hv₁_le j
              have h2 := norm_pow_sub_one_le hε_pos.le hε_le_1 hv₂_le (n - 1 - j)
              have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_lt.le
              have hnj_le : ((n - 1 - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 - j ≤ n by omega)
              have h2j : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj_lt.le
              have h2nj : (2 : ℝ) ^ (n - 1 - j) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
              have hv₂_pow : ‖v₂ ^ (n - 1 - j)‖ ≤ 2 ^ n := by
                rw [norm_pow]
                exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hv₂_n _) h2nj
              have h4n : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
                rw [← mul_pow]; norm_num
              have h2le4 : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
              calc ‖(v₁ ^ j - 1) * v₂ ^ (n - 1 - j) + (v₂ ^ (n - 1 - j) - 1)‖
                  ≤ ‖v₁ ^ j - 1‖ * ‖v₂ ^ (n - 1 - j)‖ + ‖v₂ ^ (n - 1 - j) - 1‖ :=
                    le_trans (norm_add_le _ _) (by rw [norm_mul])
                _ ≤ (ε * (n : ℝ) * 2 ^ n) * 2 ^ n + (ε * (n : ℝ) * 2 ^ n) := by
                    have h1' : ‖v₁ ^ j - 1‖ ≤ ε * (n : ℝ) * 2 ^ n := le_trans h1 (by gcongr)
                    have h2' : ‖v₂ ^ (n - 1 - j) - 1‖ ≤ ε * (n : ℝ) * 2 ^ n := le_trans h2 (by gcongr)
                    gcongr
                _ = ε * (n : ℝ) * (2 ^ n * 2 ^ n) + ε * (n : ℝ) * 2 ^ n := by ring
                _ ≤ ε * (n : ℝ) * 4 ^ n + ε * (n : ℝ) * 4 ^ n := by rw [h4n]; gcongr
                _ = 2 * ε * (n : ℝ) * 4 ^ n := by ring
          _ = (n : ℝ) * (2 * ε * (n : ℝ) * 4 ^ n) := by simp
          _ ≤ (n : ℝ) / 4 := by
              have hpos4 : (0 : ℝ) < 8 * (n : ℝ) * 4 ^ n := by positivity
              have hε_mul : ε * (8 * (n : ℝ) * 4 ^ n) ≤ 1 := (le_div_iff₀ hpos4).mp hε_le_bound
              nlinarith
      have hterm2 : ‖∑ k ∈ Finset.range n, (Fβ β).coeff k * u ^ (n - k) *
          ∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j)‖ ≤ (n : ℝ) / 4 := by
        calc ‖∑ k ∈ Finset.range n, (Fβ β).coeff k * u ^ (n - k) *
                ∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j)‖
            ≤ ∑ k ∈ Finset.range n, ‖(Fβ β).coeff k * u ^ (n - k) *
                ∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range n, (M * r₀ * ((n : ℝ) * 2 ^ n)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_lt : k < n := Finset.mem_range.mp hk
              have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
              rw [norm_mul, norm_mul, norm_pow]
              have hu_pow : ‖u‖ ^ (n - k) ≤ r₀ := by
                calc ‖u‖ ^ (n - k) ≤ r₀ ^ (n - k) := pow_le_pow_left₀ (norm_nonneg _) hu_le _
                  _ ≤ r₀ ^ 1 := pow_le_pow_of_le_one hr₀_pos.le hr₀_le_1 (by omega)
                  _ = r₀ := pow_one r₀
              have hinner : ‖∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j)‖ ≤ (n : ℝ) * 2 ^ n := by
                calc ‖∑ j ∈ Finset.range k, v₁ ^ j * v₂ ^ (k - 1 - j)‖
                    ≤ ∑ j ∈ Finset.range k, ‖v₁ ^ j * v₂ ^ (k - 1 - j)‖ := norm_sum_le _ _
                  _ ≤ ∑ _j ∈ Finset.range k, (2 : ℝ) ^ n := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      have hj_lt : j < k := Finset.mem_range.mp hj
                      rw [norm_mul, norm_pow, norm_pow]
                      calc ‖v₁‖ ^ j * ‖v₂‖ ^ (k - 1 - j)
                          ≤ 2 ^ j * 2 ^ (k - 1 - j) := by gcongr
                        _ = 2 ^ (k - 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
                        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
                  _ = (k : ℝ) * 2 ^ n := by simp
                  _ ≤ (n : ℝ) * 2 ^ n := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) (by positivity)
              have hcoeff_le : ‖(Fβ β).coeff k‖ ≤ M := hM β hβ k hk_mem
              gcongr
          _ = (n : ℝ) * (M * r₀ * ((n : ℝ) * 2 ^ n)) := by simp
          _ ≤ (n : ℝ) / 4 := by
              have hposD : (0 : ℝ) < 4 * M * (n : ℝ) * 2 ^ n := by positivity
              have hr_mul : r₀ * (4 * M * (n : ℝ) * 2 ^ n) ≤ 1 := (le_div_iff₀ hposD).mp hr₀_le_D
              nlinarith
      exact le_trans (norm_add_le _ _) (by linarith)
    have h2 := norm_sub_norm_le (n : ℂ) (HpolyDiffFactor n (Fβ β) u v₁ v₂)
    rw [norm_sub_rev] at h2
    simp only [Complex.norm_natCast] at h2
    linarith
  refine ⟨hD_lower, ?_⟩
  intro β hβ u hu v hv
  have hv_cl : v ∈ closedBall (1 : ℂ) ε := sphere_subset_closedBall hv
  have hv_norm : ‖v - 1‖ = ε := by simpa [mem_sphere_iff_norm] using hv
  have h1_cl : (1 : ℂ) ∈ closedBall (1 : ℂ) ε := mem_closedBall_self hε_pos.le
  have hsub := Hpoly_sub_eq_mul (hFβ_md β hβ).1 (hFβ_md β hβ).2 u v 1
  have hdiff_lb : (n : ℝ) / 2 * ε ≤ ‖Hpoly n (Fβ β) u v - Hpoly n (Fβ β) u 1‖ := by
    rw [hsub, norm_mul, hv_norm]
    calc (n : ℝ) / 2 * ε = ε * ((n : ℝ) / 2) := mul_comm _ _
      _ ≤ ε * ‖HpolyDiffFactor n (Fβ β) u v 1‖ :=
          mul_le_mul_of_nonneg_left (hD_lower β hβ u hu v hv_cl 1 h1_cl) hε_pos.le
  have hH1_ub : ‖Hpoly n (Fβ β) u 1 - 1‖ ≤ (n : ℝ) * M * r₀ := by
    have hGn : (Fβ β).coeff n = 1 := by
      rw [← (hFβ_md β hβ).2]; exact (hFβ_md β hβ).1.leadingCoeff
    have hH1 : Hpoly n (Fβ β) u 1 - 1 =
        ∑ k ∈ Finset.range n, (Fβ β).coeff k * u ^ (n - k) := by
      unfold Hpoly
      rw [Finset.sum_range_succ, hGn, Nat.sub_self, pow_zero, one_pow, one_mul, one_mul,
        add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hH1]
    have hu_le : ‖u‖ ≤ r₀ := by simpa [mem_closedBall_zero_iff] using hu
    calc ‖∑ k ∈ Finset.range n, (Fβ β).coeff k * u ^ (n - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖(Fβ β).coeff k * u ^ (n - k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, (M * r₀) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < n := Finset.mem_range.mp hk
          rw [norm_mul, norm_pow]
          have hu_pow : ‖u‖ ^ (n - k) ≤ r₀ :=
            le_trans (pow_le_pow_left₀ (norm_nonneg _) hu_le _)
              (le_trans (pow_le_pow_of_le_one hr₀_pos.le hr₀_le_1 (by omega)) (le_of_eq (pow_one _)))
          exact mul_le_mul (hM β hβ k (Finset.mem_range.mpr (by omega))) hu_pow
            (pow_nonneg (norm_nonneg u) (n - k)) hM_pos.le
      _ = (n : ℝ) * M * r₀ := by simp [mul_assoc]
  have hdecomp : Hpoly n (Fβ β) u v - 1 =
      (Hpoly n (Fβ β) u v - Hpoly n (Fβ β) u 1) + (Hpoly n (Fβ β) u 1 - 1) := by ring
  have hlb : 0 < ‖Hpoly n (Fβ β) u v - 1‖ := by
    have htri := norm_sub_norm_le (Hpoly n (Fβ β) u v - Hpoly n (Fβ β) u 1)
      (-(Hpoly n (Fβ β) u 1 - 1))
    rw [sub_neg_eq_add, norm_neg, ← hdecomp] at htri
    have hMr : M * r₀ ≤ ε / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp hr₀_le_S
      linarith
    nlinarith
  exact norm_pos_iff.mp hlb

/-- Local holomorphy of the exterior Taylor coefficient `h (j + 2)` at any point `β₀ ∈ ball 0 (2/5)`. -/
lemma differentiableAt_h_of_data {n : ℕ} (hn : 2 ≤ n) {Fβ : ℂ → ℂ[X]}
    {r53 : ℝ} (hr53_pos : 0 < r53)
    {φ_of g_of : ℂ → ℂ → ℂ} {h : ℕ → ℂ → ℂ}
    (hFβ_md : ∀ β ∈ ball (0 : ℂ) (2 / 5), (Fβ β).Monic ∧ (Fβ β).natDegree = n)
    (hFβ_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun β => (Fβ β).coeff k) (ball (0 : ℂ) (2 / 5)))
    (hdata : ∀ β ∈ ball (0 : ℂ) (2 / 5),
      DifferentiableOn ℂ (φ_of β) (ball (0 : ℂ) r53) ∧
      φ_of β 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) r53, Hpoly n (Fβ β) u (φ_of β u) = 1) ∧
      DifferentiableOn ℂ (g_of β) (ball (0 : ℂ) r53) ∧
      g_of β 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) r53, g_of β u ^ 2 = φ_of β u - u * deriv (φ_of β) u) ∧
      (∀ u ∈ ball (0 : ℂ) r53, HasSum (fun k : ℕ => h k β * u ^ k) (g_of β u)))
    (j : ℕ) {β₀ : ℂ} (hβ₀ : β₀ ∈ ball (0 : ℂ) (2 / 5)) :
    DifferentiableAt ℂ (h (j + 2)) β₀ := by
  rw [mem_ball_zero_iff] at hβ₀
  set δ : ℝ := (2 / 5 - ‖β₀‖) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hball_sub : ball β₀ (2 * δ) ⊆ ball (0 : ℂ) (2 / 5) := by
    intro β hβ
    rw [mem_ball, dist_eq_norm] at hβ
    rw [mem_ball_zero_iff]
    calc ‖β‖ = ‖(β - β₀) + β₀‖ := by ring_nf
      _ ≤ ‖β - β₀‖ + ‖β₀‖ := norm_add_le _ _
      _ < 2 * δ + ‖β₀‖ := by linarith
      _ < 2 / 5 := by dsimp only [δ]; linarith
  have hcl_sub : closedBall β₀ (3 * δ / 2) ⊆ ball β₀ (2 * δ) :=
    closedBall_subset_ball (by linarith)
  have hcoeff_bdd : ∃ M : ℝ, 1 ≤ M ∧
      ∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ k ∈ Finset.range (n + 1), ‖(Fβ β).coeff k‖ ≤ M := by
    have hcomp : IsCompact (closedBall β₀ (3 * δ / 2)) := isCompact_closedBall β₀ _
    have hbound_k : ∀ k : ℕ, ∃ Mk : ℝ, ∀ β ∈ closedBall β₀ (3 * δ / 2), ‖(Fβ β).coeff k‖ ≤ Mk := by
      intro k
      exact hcomp.exists_bound_of_continuousOn
        ((hFβ_diff k).continuousOn.mono (hcl_sub.trans hball_sub))
    choose Mk hMk using hbound_k
    refine ⟨max 1 (∑ k ∈ Finset.range (n + 1), max (Mk k) 0), le_max_left _ _, fun β hβ k hk => ?_⟩
    exact le_trans (le_trans (hMk k β hβ) (le_max_left _ _))
      (le_trans (Finset.single_le_sum (f := fun i => max (Mk i) 0)
        (fun i _ => le_max_right _ _) hk) (le_max_right _ _))
  obtain ⟨M, hM1, hM⟩ := hcoeff_bdd
  have hM_pos : 0 < M := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set ε : ℝ := min (1 / 4 : ℝ) (1 / (8 * (n : ℝ) * 4 ^ n))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_1 : ε ≤ 1 := le_trans hε_le_quarter (by norm_num)
  have hε_le_bound : ε ≤ 1 / (8 * (n : ℝ) * 4 ^ n) := min_le_right _ _
  set r₀ : ℝ := min (min (r53 / 2) 1)
    (min (min (1 / (4 * M * (n : ℝ) * 2 ^ n)) (ε / (4 * M)))
         (1 / (16 * M * ((n + 1 : ℕ) : ℝ) * 2 ^ n)))
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    refine lt_min (lt_min (by positivity) zero_lt_one) (lt_min (lt_min ?_ ?_) ?_) <;> positivity
  have hr₀_lt_r53 : r₀ < r53 :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hr₀_le_1 : r₀ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr₀_le_D : r₀ ≤ 1 / (4 * M * (n : ℝ) * 2 ^ n) :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr₀_le_S : r₀ ≤ ε / (4 * M) :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr₀_le_ψ : r₀ ≤ 1 / (16 * M * ((n + 1 : ℕ) : ℝ) * 2 ^ n) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨hD_lower, hH_sphere_ne⟩ := local_Hpoly_bounds hn hM1 hε_pos hε_le_1 hε_le_bound
    hr₀_pos hr₀_le_1 hr₀_le_D hr₀_le_S
    (fun β hβ => hFβ_md β (hball_sub (hcl_sub hβ))) hM
  -- φ_of β u ∈ ball 1 ε by IVT
  have hφ_in_ball : ∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ u ∈ closedBall (0 : ℂ) r₀,
      φ_of β u ∈ ball (1 : ℂ) ε := by
    intro β hβ u hu
    have hβ_ball : β ∈ ball (0 : ℂ) (2 / 5) := hball_sub (hcl_sub hβ)
    obtain ⟨hφ_diff, hφ_0, hφ_H, _, _, _, _⟩ := hdata β hβ_ball
    by_contra hnot
    rw [mem_ball, dist_eq_norm, not_lt] at hnot
    let f : ℝ → ℝ := fun t => ‖φ_of β ((t : ℂ) * u) - 1‖
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by
      have hmul : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (Icc (0 : ℝ) 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * u) (Icc (0 : ℝ) 1) (ball (0 : ℂ) r53) := by
        intro t ht
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hu_le : ‖u‖ ≤ r₀ := by simpa [mem_closedBall_zero_iff] using hu
        calc t * ‖u‖ ≤ 1 * r₀ := mul_le_mul ht.2 hu_le (norm_nonneg _) zero_le_one
          _ < r53 := by linarith
      exact ((hφ_diff.continuousOn.comp hmul hmaps).sub continuousOn_const).norm
    have hmem_img : ε ∈ f '' Icc (0 : ℝ) 1 := by
      apply intermediate_value_Icc zero_le_one hf_cont
      refine ⟨?_, ?_⟩
      · simp [f, hφ_0, hε_pos.le]
      · simpa [f] using hnot
    obtain ⟨t, ht, hft⟩ := hmem_img
    have htu_cl : (t : ℂ) * u ∈ closedBall (0 : ℂ) r₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hu_le : ‖u‖ ≤ r₀ := by simpa [mem_closedBall_zero_iff] using hu
      calc t * ‖u‖ ≤ 1 * r₀ := mul_le_mul ht.2 hu_le (norm_nonneg _) zero_le_one
        _ = r₀ := one_mul _
    have htu_r53 : (t : ℂ) * u ∈ ball (0 : ℂ) r53 :=
      Metric.closedBall_subset_ball hr₀_lt_r53 htu_cl
    have hsph : φ_of β ((t : ℂ) * u) ∈ sphere (1 : ℂ) ε := by
      rw [mem_sphere_iff_norm]; exact hft
    exact hH_sphere_ne β hβ ((t : ℂ) * u) htu_cl (φ_of β ((t : ℂ) * u)) hsph
      (sub_eq_zero.mpr (hφ_H _ htu_r53))
  -- Cauchy integral representation of φ_of
  let φ_int : ℂ → ℂ → ℂ := fun β u =>
    (2 * Real.pi * Complex.I)⁻¹ •
      ∮ v in C(1, ε), v * Hpoly_v n (Fβ β) u v / (Hpoly n (Fβ β) u v - 1)
  have hφ_eq_int : ∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ u ∈ closedBall (0 : ℂ) r₀,
      φ_of β u = φ_int β u := by
    intro β hβ u hu
    have hβ_ball : β ∈ ball (0 : ℂ) (2 / 5) := hball_sub (hcl_sub hβ)
    obtain ⟨_, _, hφ_H, _, _, _, _⟩ := hdata β hβ_ball
    let P : ℂ[X] := (∑ k ∈ Finset.range (n + 1), C ((Fβ β).coeff k * u ^ (n - k)) * X ^ k) - 1
    have hP_eval : ∀ v : ℂ, P.eval v = Hpoly n (Fβ β) u v - 1 := by
      intro v
      simp [P, Hpoly, Polynomial.eval_finsetSum]
    have hP'_eval : ∀ v : ℂ, P.derivative.eval v = Hpoly_v n (Fβ β) u v := by
      intro v
      have hd : P.derivative = ∑ k ∈ Finset.range (n + 1),
          C ((Fβ β).coeff k * u ^ (n - k)) * (C (k : ℂ) * X ^ (k - 1)) := by
        dsimp only [P]
        rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      rw [hd]
      simp [Hpoly_v, Polynomial.eval_finsetSum]
    have hroot : P.eval (φ_of β u) = 0 := by
      rw [hP_eval, hφ_H u (Metric.closedBall_subset_ball hr₀_lt_r53 hu), sub_self]
    have huniq : ∀ v ∈ closedBall (1 : ℂ) ε, v ≠ φ_of β u → P.eval v ≠ 0 := by
      intro v hv hne
      rw [hP_eval]
      have hsub := Hpoly_sub_eq_mul (hFβ_md β hβ_ball).1 (hFβ_md β hβ_ball).2 u v (φ_of β u)
      rw [hφ_H u (Metric.closedBall_subset_ball hr₀_lt_r53 hu)] at hsub
      rw [hsub]
      refine mul_ne_zero (sub_ne_zero.mpr hne) ?_
      have hlb := hD_lower β hβ u hu v hv (φ_of β u) (ball_subset_closedBall (hφ_in_ball β hβ u hu))
      exact norm_pos_iff.mp (by linarith)
    have hsimple : P.derivative.eval (φ_of β u) ≠ 0 := by
      rw [hP'_eval, ← HpolyDiffFactor_diag (hFβ_md β hβ_ball).1 (hFβ_md β hβ_ball).2]
      have hlb := hD_lower β hβ u hu (φ_of β u) (ball_subset_closedBall (hφ_in_ball β hβ u hu))
        (φ_of β u) (ball_subset_closedBall (hφ_in_ball β hβ u hu))
      exact norm_pos_iff.mp (by linarith)
    have hci := root_eq_circleIntegral_of_unique_simple hε_pos (hφ_in_ball β hβ u hu)
      hroot huniq hsimple
    rw [hci]
    dsimp only [φ_int]
    congr 1
    refine circleIntegral.integral_congr hε_pos.le fun v _ => by rw [hP_eval, hP'_eval]
  -- Joint continuity and β-holomorphy of φ_int
  have hH_cont : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => Hpoly n (Fβ p.1.1) p.1.2 p.2)
      ((closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) ×ˢ sphere (1 : ℂ) ε) := by
    unfold Hpoly
    refine continuousOn_finsetSum _ fun k _ => ?_
    have hc : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (Fβ p.1.1).coeff k)
        ((closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) ×ˢ sphere (1 : ℂ) ε) :=
      ((hFβ_diff k).continuousOn.mono (hcl_sub.trans hball_sub)).comp
        (continuousOn_fst.comp continuousOn_fst (fun _ h => h.1))
        (fun p hp => hp.1.1)
    exact (hc.mul ((continuousOn_snd.comp continuousOn_fst (fun _ h => h.1)).pow _)).mul
      (continuousOn_snd.pow _)
  have hHv_cont : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => Hpoly_v n (Fβ p.1.1) p.1.2 p.2)
      ((closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) ×ˢ sphere (1 : ℂ) ε) := by
    unfold Hpoly_v
    refine continuousOn_finsetSum _ fun k _ => ?_
    have hc : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (Fβ p.1.1).coeff k)
        ((closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) ×ˢ sphere (1 : ℂ) ε) :=
      ((hFβ_diff k).continuousOn.mono (hcl_sub.trans hball_sub)).comp
        (continuousOn_fst.comp continuousOn_fst (fun _ h => h.1))
        (fun p hp => hp.1.1)
    exact (hc.mul ((continuousOn_snd.comp continuousOn_fst (fun _ h => h.1)).pow _)).mul
      (continuousOn_const.mul (continuousOn_snd.pow _))
  have hker_cont : ContinuousOn (fun p : (ℂ × ℂ) × ℂ =>
      p.2 * Hpoly_v n (Fβ p.1.1) p.1.2 p.2 / (Hpoly n (Fβ p.1.1) p.1.2 p.2 - 1))
      ((closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) ×ˢ sphere (1 : ℂ) ε) :=
    (continuousOn_snd.mul hHv_cont).div (hH_cont.sub continuousOn_const)
      (fun p hp => hH_sphere_ne p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2)
  have hφ_int_cont : ContinuousOn (fun p : ℂ × ℂ => φ_int p.1 p.2)
      (closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) := by
    have hci_cont : ContinuousOn (fun p : ℂ × ℂ =>
        ∮ v in C(1, ε), v * Hpoly_v n (Fβ p.1) p.2 v / (Hpoly n (Fβ p.1) p.2 v - 1))
        (closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) :=
      continuousOn_circleIntegral ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
        hε_pos hker_cont
    dsimp only [φ_int]
    simp only [smul_eq_mul]
    exact continuousOn_const.mul hci_cont
  have hφ_int_diff : ∀ u ∈ closedBall (0 : ℂ) r₀,
      DifferentiableOn ℂ (fun β => φ_int β u) (ball β₀ δ) := by
    intro u hu β hβ
    refine DifferentiableAt.differentiableWithinAt ?_
    set δ' : ℝ := (δ - dist β β₀) / 4
    have hδ'_pos : 0 < δ' := by
      dsimp only [δ']; rw [mem_ball] at hβ; linarith
    have hb2_sub : ball β (2 * δ') ⊆ closedBall β₀ (3 * δ / 2) := by
      intro w hw
      rw [mem_ball] at hw hβ
      rw [mem_closedBall]
      calc dist w β₀ ≤ dist w β + dist β β₀ := dist_triangle _ _ _
        _ ≤ 2 * δ' + dist β β₀ := by linarith
        _ ≤ 3 * δ / 2 := by dsimp only [δ']; linarith
    have hφ_da : DifferentiableAt ℂ (fun w =>
        ∮ v in C(1, ε), v * Hpoly_v n (Fβ w) u v / (Hpoly n (Fβ w) u v - 1)) β := by
      refine differentiableAt_circleIntegral hδ'_pos hε_pos ?_ ?_
      · intro v hv
        have hH_d : DifferentiableOn ℂ (fun w => Hpoly n (Fβ w) u v) (ball β (2 * δ')) := by
          unfold Hpoly
          refine DifferentiableOn.fun_sum fun k _ => ?_
          exact (((hFβ_diff k).mono (hb2_sub.trans (hcl_sub.trans hball_sub))).mul
            (differentiableOn_const _)).mul (differentiableOn_const _)
        have hHv_d : DifferentiableOn ℂ (fun w => Hpoly_v n (Fβ w) u v) (ball β (2 * δ')) := by
          unfold Hpoly_v
          refine DifferentiableOn.fun_sum fun k _ => ?_
          exact (((hFβ_diff k).mono (hb2_sub.trans (hcl_sub.trans hball_sub))).mul
            (differentiableOn_const _)).mul (differentiableOn_const _)
        exact ((differentiableOn_const v).mul hHv_d).div (hH_d.sub (differentiableOn_const 1))
          (fun w hw => hH_sphere_ne w (hb2_sub hw) u hu v hv)
      · have hcl' : closedBall β (3 * δ' / 2) ⊆ closedBall β₀ (3 * δ / 2) :=
          (closedBall_subset_ball (by linarith)).trans hb2_sub
        exact hker_cont.comp (f := fun p : ℂ × ℂ => ((p.1, u), p.2))
          ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
          (fun p hp => ⟨⟨hcl' hp.1, hu⟩, hp.2⟩)
    dsimp only [φ_int]
    simp only [smul_eq_mul]
    exact hφ_da.const_mul _
  -- Algebraic formula for ψ and principal-branch square root for g
  let ψ_alg : ℂ → ℂ → ℂ := fun β u =>
    φ_int β u + u * Hpoly_u n (Fβ β) u (φ_int β u) / Hpoly_v n (Fβ β) u (φ_int β u)
  let g_alg : ℂ → ℂ → ℂ := fun β u => Complex.exp (Complex.log (ψ_alg β u) / 2)
  have hHv_φ_lb : ∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ u ∈ closedBall (0 : ℂ) r₀,
      (n : ℝ) / 2 ≤ ‖Hpoly_v n (Fβ β) u (φ_int β u)‖ := by
    intro β hβ u hu
    have hβ_ball : β ∈ ball (0 : ℂ) (2 / 5) := hball_sub (hcl_sub hβ)
    rw [← HpolyDiffFactor_diag (hFβ_md β hβ_ball).1 (hFβ_md β hβ_ball).2, ← hφ_eq_int β hβ u hu]
    exact hD_lower β hβ u hu (φ_of β u) (ball_subset_closedBall (hφ_in_ball β hβ u hu))
      (φ_of β u) (ball_subset_closedBall (hφ_in_ball β hβ u hu))
  have hψ_slit : ∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ u ∈ closedBall (0 : ℂ) r₀,
      ψ_alg β u ∈ Complex.slitPlane := by
    intro β hβ u hu
    have hu_le : ‖u‖ ≤ r₀ := by simpa [mem_closedBall_zero_iff] using hu
    have hφ_cl : ‖φ_int β u - 1‖ < ε := by
      rw [← hφ_eq_int β hβ u hu]
      simpa [mem_ball, dist_eq_norm] using hφ_in_ball β hβ u hu
    have hφ_n : ‖φ_int β u‖ ≤ 2 := by
      have := norm_sub_norm_le (φ_int β u) 1; simp only [norm_one] at this; linarith
    have hHu_ub : ‖Hpoly_u n (Fβ β) u (φ_int β u)‖ ≤ M * ((n + 1 : ℕ) : ℝ) * (n : ℝ) * 2 ^ n := by
      unfold Hpoly_u
      calc ‖∑ k ∈ Finset.range (n + 1),
              (Fβ β).coeff k * ((n - k : ℕ) : ℂ) * u ^ (n - k - 1) * (φ_int β u) ^ k‖
          ≤ ∑ k ∈ Finset.range (n + 1),
              ‖(Fβ β).coeff k * ((n - k : ℕ) : ℂ) * u ^ (n - k - 1) * (φ_int β u) ^ k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (M * (n : ℝ) * 2 ^ n) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
            have hu_p : ‖u‖ ^ (n - k - 1) ≤ 1 :=
              pow_le_one₀ (norm_nonneg _) (le_trans hu_le hr₀_le_1)
            have hφ_p : ‖φ_int β u‖ ^ k ≤ 2 ^ n :=
              le_trans (pow_le_pow_left₀ (norm_nonneg _) hφ_n k)
                (pow_le_pow_right₀ (by norm_num) hk_le)
            have hnk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
            have h1 := hM β hβ k hk
            calc ‖(Fβ β).coeff k‖ * ((n - k : ℕ) : ℝ) * ‖u‖ ^ (n - k - 1) * ‖φ_int β u‖ ^ k
                ≤ M * (n : ℝ) * 1 * 2 ^ n := by gcongr
              _ = M * (n : ℝ) * 2 ^ n := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (M * (n : ℝ) * 2 ^ n) := by simp
        _ = M * ((n + 1 : ℕ) : ℝ) * (n : ℝ) * 2 ^ n := by ring
    have hHv_lb := hHv_φ_lb β hβ u hu
    have hdiv_ub : ‖u * Hpoly_u n (Fβ β) u (φ_int β u) / Hpoly_v n (Fβ β) u (φ_int β u)‖ ≤ 1 / 8 := by
      rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
      have hposψ : (0 : ℝ) < 16 * M * ((n + 1 : ℕ) : ℝ) * 2 ^ n := by positivity
      have hr_mul : r₀ * (16 * M * ((n + 1 : ℕ) : ℝ) * 2 ^ n) ≤ 1 :=
        (le_div_iff₀ hposψ).mp hr₀_le_ψ
      calc ‖u‖ * ‖Hpoly_u n (Fβ β) u (φ_int β u)‖
          ≤ r₀ * (M * ((n + 1 : ℕ) : ℝ) * (n : ℝ) * 2 ^ n) := by gcongr
        _ ≤ (n : ℝ) / 16 := by nlinarith
        _ = 1 / 8 * ((n : ℝ) / 2) := by ring
        _ ≤ 1 / 8 * ‖Hpoly_v n (Fβ β) u (φ_int β u)‖ := by gcongr
    have hclose : ‖ψ_alg β u - 1‖ < 1 / 2 := by
      have hdecomp : ψ_alg β u - 1 =
          (φ_int β u - 1) + u * Hpoly_u n (Fβ β) u (φ_int β u) / Hpoly_v n (Fβ β) u (φ_int β u) := by
        dsimp only [ψ_alg]; ring
      rw [hdecomp]
      calc ‖(φ_int β u - 1) + u * Hpoly_u n (Fβ β) u (φ_int β u) / Hpoly_v n (Fβ β) u (φ_int β u)‖
          ≤ ‖φ_int β u - 1‖ + ‖u * Hpoly_u n (Fβ β) u (φ_int β u) / Hpoly_v n (Fβ β) u (φ_int β u)‖ :=
            norm_add_le _ _
        _ < ε + 1 / 8 := by linarith
        _ < 1 / 2 := by linarith
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : |(ψ_alg β u - 1).re| ≤ ‖ψ_alg β u - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re, abs_le] at hre
    linarith
  -- Show g_of β u = g_alg β u on ball 0 r₀
  have hg_eq_alg : ∀ β ∈ closedBall β₀ (3 * δ / 2), ∀ u ∈ ball (0 : ℂ) r₀,
      g_of β u = g_alg β u := by
    intro β hβ u hu
    have hβ_ball : β ∈ ball (0 : ℂ) (2 / 5) := hball_sub (hcl_sub hβ)
    obtain ⟨hφ_diff, hφ_0, hφ_H, hg_diff, hg_0, hg_sq, _⟩ := hdata β hβ_ball
    have hψ_eq : ∀ w ∈ ball (0 : ℂ) r₀, ψ_alg β w = φ_of β w - w * deriv (φ_of β) w := by
      intro w hw
      have hw_cl : w ∈ closedBall (0 : ℂ) r₀ := ball_subset_closedBall hw
      have hw_r53 : w ∈ ball (0 : ℂ) r53 := Metric.ball_subset_ball hr₀_lt_r53.le hw
      have hφ_da : HasDerivAt (φ_of β) (deriv (φ_of β) w) w :=
        hφ_diff.hasDerivAt (isOpen_ball.mem_nhds hw_r53)
      have hH_da : HasDerivAt (fun z => Hpoly n (Fβ β) z (φ_of β z))
          (Hpoly_u n (Fβ β) w (φ_of β w) + Hpoly_v n (Fβ β) w (φ_of β w) * deriv (φ_of β) w) w := by
        unfold Hpoly Hpoly_u Hpoly_v
        have hterm : ∀ k ∈ Finset.range (n + 1),
            HasDerivAt (fun z => (Fβ β).coeff k * z ^ (n - k) * (φ_of β z) ^ k)
              ((Fβ β).coeff k * ((n - k : ℕ) : ℂ) * w ^ (n - k - 1) * (φ_of β w) ^ k +
                (Fβ β).coeff k * w ^ (n - k) * ((k : ℂ) * (φ_of β w) ^ (k - 1)) * deriv (φ_of β) w) w := by
          intro k _
          have h1 : HasDerivAt (fun z => (Fβ β).coeff k * z ^ (n - k))
              ((Fβ β).coeff k * ((n - k : ℕ) : ℂ) * w ^ (n - k - 1)) w := by
            simpa [mul_assoc] using (hasDerivAt_pow (n - k) w).const_mul ((Fβ β).coeff k)
          have h2 : HasDerivAt (fun z => (φ_of β z) ^ k)
              ((k : ℂ) * (φ_of β w) ^ (k - 1) * deriv (φ_of β) w) w :=
            (hasDerivAt_pow k (φ_of β w)).comp w hφ_da
          exact (h1.mul h2).congr_deriv (by ring)
        exact (HasDerivAt.fun_sum hterm).congr_deriv (by rw [Finset.sum_add_distrib, Finset.sum_mul])
      have hconst_da : HasDerivAt (fun z => Hpoly n (Fβ β) z (φ_of β z)) 0 w :=
        (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_r53) fun z hz => hφ_H z hz)
      have heq0 := hH_da.unique hconst_da
      have hHv_ne : Hpoly_v n (Fβ β) w (φ_of β w) ≠ 0 := by
        rw [hφ_eq_int β hβ w hw_cl]
        exact norm_pos_iff.mp (by linarith [hHv_φ_lb β hβ w hw_cl])
      dsimp only [ψ_alg]
      rw [← hφ_eq_int β hβ w hw_cl]
      have hderiv_val : deriv (φ_of β) w =
          -(Hpoly_u n (Fβ β) w (φ_of β w) / Hpoly_v n (Fβ β) w (φ_of β w)) := by
        field_simp [hHv_ne]
        linear_combination heq0
      rw [hderiv_val]; ring
    have hg_alg_sq : ∀ w ∈ ball (0 : ℂ) r₀, g_alg β w ^ 2 = g_of β w ^ 2 := by
      intro w hw
      have hψ_ne : ψ_alg β w ≠ 0 :=
        Complex.slitPlane_ne_zero (hψ_slit β hβ w (ball_subset_closedBall hw))
      dsimp only [g_alg]
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hψ_ne, hψ_eq w hw,
        hg_sq w (Metric.ball_subset_ball hr₀_lt_r53.le hw)]
    have hg_alg_cont : ContinuousOn (g_alg β) (ball (0 : ℂ) r₀) := by
      have hψ_cont : ContinuousOn (ψ_alg β) (ball (0 : ℂ) r₀) := by
        have h1 : ContinuousOn (fun w => φ_of β w - w * deriv (φ_of β) w) (ball (0 : ℂ) r₀) :=
          (hφ_diff.continuousOn.mono (Metric.ball_subset_ball hr₀_lt_r53.le)).sub
            (continuousOn_id.mul ((hφ_diff.deriv isOpen_ball).continuousOn.mono
              (Metric.ball_subset_ball hr₀_lt_r53.le)))
        exact h1.congr fun w hw => hψ_eq w hw
      refine ContinuousOn.cexp ((ContinuousOn.clog hψ_cont ?_).div_const 2)
      intro w hw; exact hψ_slit β hβ w (ball_subset_closedBall hw)
    have hq_cont : ContinuousOn (fun w => g_of β w / g_alg β w) (ball (0 : ℂ) r₀) :=
      (hg_diff.continuousOn.mono (Metric.ball_subset_ball hr₀_lt_r53.le)).div hg_alg_cont
        (fun w _ => Complex.exp_ne_zero _)
    have hq_0 : g_of β 0 / g_alg β 0 = 1 := by
      have hψ0 : ψ_alg β 0 = 1 := by rw [hψ_eq 0 (mem_ball_self hr₀_pos), hφ_0]; ring
      simp [g_alg, hg_0, hψ0]
    have hq_eq1 : g_of β u / g_alg β u = 1 := by
      have hconn : IsPreconnected ((fun w => g_of β w / g_alg β w) '' ball (0 : ℂ) r₀) :=
        (convex_ball (0 : ℂ) r₀).isPreconnected.image _ hq_cont
      have hsub_pair : (fun w => g_of β w / g_alg β w) '' ball (0 : ℂ) r₀ ⊆ {(1 : ℂ), -1} := by
        rintro z ⟨w, hw, rfl⟩
        have h1 : (g_of β w / g_alg β w) ^ 2 = 1 := by
          rw [div_pow, ← hg_alg_sq w hw, div_self (pow_ne_zero 2 (Complex.exp_ne_zero _))]
        have hfac : (g_of β w / g_alg β w - 1) * (g_of β w / g_alg β w + 1) = 0 := by
          linear_combination h1
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact sub_eq_zero.mp h
        · right; exact Set.mem_singleton_iff.mpr (by linear_combination h)
      have h0_mem : (1 : ℂ) ∈ (fun w => g_of β w / g_alg β w) '' ball (0 : ℂ) r₀ :=
        ⟨0, mem_ball_self hr₀_pos, hq_0⟩
      have hu_mem : g_of β u / g_alg β u ∈ (fun w => g_of β w / g_alg β w) '' ball (0 : ℂ) r₀ :=
        ⟨u, hu, rfl⟩
      rcases hsub_pair hu_mem with h1 | hm1
      · exact h1
      · exfalso
        have hcover : (fun w => g_of β w / g_alg β w) '' ball (0 : ℂ) r₀ ⊆
            ball (1 : ℂ) 1 ∪ ball (-1 : ℂ) 1 := by
          intro z hz
          rcases hsub_pair hz with rfl | rfl
          · left; exact mem_ball_self zero_lt_one
          · right; exact mem_ball_self zero_lt_one
        have hne_inter := hconn (ball (1 : ℂ) 1) (ball (-1 : ℂ) 1) isOpen_ball isOpen_ball
          hcover ⟨1, h0_mem, mem_ball_self zero_lt_one⟩
          ⟨-1, hm1 ▸ hu_mem, mem_ball_self zero_lt_one⟩
        obtain ⟨z, _, hz1, hz2⟩ := hne_inter
        rw [mem_ball, dist_eq_norm] at hz1 hz2
        have h2 : ‖(1 : ℂ) - (-1)‖ ≤ ‖(1 : ℂ) - z‖ + ‖z - (-1)‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) z (-1)
        rw [norm_sub_rev (1 : ℂ) z] at h2
        have : ‖(1 : ℂ) - (-1)‖ = 2 := by
          have : (1 : ℂ) - (-1) = (2 : ℂ) := by ring
          rw [this]; norm_num
        linarith
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hq_eq1
  -- Express h (j + 2) β as a circle integral of g_alg β u / u^(j+3) on C(0, r₀/2)
  have hh_eq_int : ∀ β ∈ closedBall β₀ (3 * δ / 2),
      h (j + 2) β = (2 * Real.pi * Complex.I)⁻¹ •
        ∮ u in C(0, r₀ / 2), g_alg β u / u ^ (j + 3) := by
    intro β hβ
    have hβ_ball : β ∈ ball (0 : ℂ) (2 / 5) := hball_sub (hcl_sub hβ)
    obtain ⟨_, _, _, hg_diff, _, _, hg_sum⟩ := hdata β hβ_ball
    rw [coeff_eq_circleIntegral (by positivity : 0 < r₀ / 2)
      (by linarith : r₀ / 2 < r53) hg_diff hg_sum (j + 2)]
    congr 1
    refine circleIntegral.integral_congr (by positivity) fun u hu => ?_
    have hu_ball : u ∈ ball (0 : ℂ) r₀ := by
      rw [mem_sphere_iff_norm, sub_zero] at hu
      rw [mem_ball_zero_iff, hu]; linarith
    rw [hg_eq_alg β hβ u hu_ball]
  -- Continuity and holomorphy of g_alg
  have hHu_cont_all : ContinuousOn (fun p : ℂ × ℂ => Hpoly_u n (Fβ p.1) p.2 (φ_int p.1 p.2))
      (closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) := by
    unfold Hpoly_u
    refine continuousOn_finsetSum _ fun k _ => ?_
    have hc : ContinuousOn (fun p : ℂ × ℂ => (Fβ p.1).coeff k)
        (closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) :=
      ((hFβ_diff k).continuousOn.mono (hcl_sub.trans hball_sub)).comp
        continuousOn_fst (fun p hp => hp.1)
    exact ((hc.mul continuousOn_const).mul (continuousOn_snd.pow _)).mul (hφ_int_cont.pow _)
  have hHv_cont_all : ContinuousOn (fun p : ℂ × ℂ => Hpoly_v n (Fβ p.1) p.2 (φ_int p.1 p.2))
      (closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) := by
    unfold Hpoly_v
    refine continuousOn_finsetSum _ fun k _ => ?_
    have hc : ContinuousOn (fun p : ℂ × ℂ => (Fβ p.1).coeff k)
        (closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) :=
      ((hFβ_diff k).continuousOn.mono (hcl_sub.trans hball_sub)).comp
        continuousOn_fst (fun p hp => hp.1)
    exact (hc.mul (continuousOn_snd.pow _)).mul (continuousOn_const.mul (hφ_int_cont.pow _))
  have hψ_cont_all : ContinuousOn (fun p : ℂ × ℂ => ψ_alg p.1 p.2)
      (closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) := by
    refine hφ_int_cont.add ((continuousOn_snd.mul hHu_cont_all).div hHv_cont_all ?_)
    intro p hp
    exact norm_pos_iff.mp (by linarith [hHv_φ_lb p.1 hp.1 p.2 hp.2])
  have hg_cont_all : ContinuousOn (fun p : ℂ × ℂ => g_alg p.1 p.2)
      (closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀) :=
    ContinuousOn.cexp ((ContinuousOn.clog hψ_cont_all
      (fun p hp => hψ_slit p.1 hp.1 p.2 hp.2)).div_const 2)
  set δ₁ : ℝ := δ / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hda_int : DifferentiableAt ℂ (fun β =>
      (2 * Real.pi * Complex.I)⁻¹ • ∮ u in C(0, r₀ / 2), g_alg β u / u ^ (j + 3)) β₀ := by
    simp only [smul_eq_mul]
    refine DifferentiableAt.const_mul ?_ _
    refine differentiableAt_circleIntegral hδ₁_pos (by positivity : 0 < r₀ / 2) ?_ ?_
    · intro u hu
      have hu_cl : u ∈ closedBall (0 : ℂ) r₀ := by
        rw [mem_sphere_iff_norm, sub_zero] at hu
        rw [mem_closedBall_zero_iff, hu]; linarith
      have h2δ₁ : ball β₀ (2 * δ₁) = ball β₀ δ := by dsimp only [δ₁]; ring_nf
      rw [h2δ₁]
      have hsub_cl : ball β₀ δ ⊆ closedBall β₀ (3 * δ / 2) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
      have hφ_d := hφ_int_diff u hu_cl
      have hHu_d : DifferentiableOn ℂ (fun β => Hpoly_u n (Fβ β) u (φ_int β u)) (ball β₀ δ) := by
        unfold Hpoly_u
        refine DifferentiableOn.fun_sum fun k _ => ?_
        exact ((((hFβ_diff k).mono (hsub_cl.trans (hcl_sub.trans hball_sub))).mul
          (differentiableOn_const _)).mul (differentiableOn_const _)).mul (hφ_d.pow _)
      have hHv_d : DifferentiableOn ℂ (fun β => Hpoly_v n (Fβ β) u (φ_int β u)) (ball β₀ δ) := by
        unfold Hpoly_v
        refine DifferentiableOn.fun_sum fun k _ => ?_
        exact (((hFβ_diff k).mono (hsub_cl.trans (hcl_sub.trans hball_sub))).mul
          (differentiableOn_const _)).mul ((differentiableOn_const _).mul (hφ_d.pow _))
      have hψ_d : DifferentiableOn ℂ (fun β => ψ_alg β u) (ball β₀ δ) := by
        refine hφ_d.add (((differentiableOn_const u).mul hHu_d).div hHv_d fun β hβ => ?_)
        exact norm_pos_iff.mp (by linarith [hHv_φ_lb β (hsub_cl hβ) u hu_cl])
      have hg_d : DifferentiableOn ℂ (fun β => g_alg β u) (ball β₀ δ) := by
        intro β hβ
        have hψ_da : DifferentiableAt ℂ (fun w => ψ_alg w u) β :=
          hψ_d.differentiableAt (isOpen_ball.mem_nhds hβ)
        have hlog_da : DifferentiableAt ℂ (fun w => Complex.log (ψ_alg w u)) β :=
          hψ_da.clog (hψ_slit β (hsub_cl hβ) u hu_cl)
        exact (hlog_da.div_const 2).cexp.differentiableWithinAt
      exact hg_d.div_const _
    · have hsub_prod : closedBall β₀ (3 * δ₁ / 2) ×ˢ sphere (0 : ℂ) (r₀ / 2) ⊆
          closedBall β₀ (3 * δ / 2) ×ˢ closedBall (0 : ℂ) r₀ := by
        intro p hp
        refine ⟨closedBall_subset_closedBall (by dsimp only [δ₁]; linarith) hp.1, ?_⟩
        have h2 := hp.2
        rw [mem_sphere_iff_norm, sub_zero] at h2
        rw [mem_closedBall_zero_iff, h2]; linarith
      refine (hg_cont_all.mono hsub_prod).div (continuousOn_snd.pow _) ?_
      intro p hp
      have h2 := hp.2
      rw [mem_sphere_iff_norm, sub_zero] at h2
      exact pow_ne_zero _ (norm_pos_iff.mp (by linarith))
  refine hda_int.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with β hβ
  exact hh_eq_int β (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hβ)

theorem H2_proof :
    ∀ n : ℕ, 2 ≤ n → ∀ Fβ : ℂ → ℂ[X],
      (∀ β ∈ Metric.ball (0 : ℂ) (2 / 5), (Fβ β).Monic ∧ (Fβ β).natDegree = n) →
      (∀ k : ℕ, DifferentiableOn ℂ (fun β => (Fβ β).coeff k) (Metric.ball (0 : ℂ) (2 / 5))) →
      (∀ β ∈ Metric.ball (0 : ℂ) (2 / 5), ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
        ‖(Fβ β).eval x‖ ≤ 5 / 3) →
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
        ‖(Fβ β).eval x‖ ≤ 3 / 2) →
      let S : ℂ[X] → ℂ → ℝ := fun Q w =>
        ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
      ∃ h : ℕ → ℂ → ℂ,
        (∀ j : ℕ, DifferentiableOn ℂ (h (j + 2)) (Metric.ball (0 : ℂ) (2 / 5))) ∧
        (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ ρ : ℝ, (3 / 2 : ℝ) < ρ →
          Summable (fun j : ℕ =>
            ‖h (j + 2) β‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))))) ∧
        (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ ρ : ℝ, (3 / 2 : ℝ) < ρ → ∀ θ : ℝ,
          S (Fβ β) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
            (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
              ∑ ν : Fin n,
                ‖(1 : ℂ) + ∑' j : ℕ,
                  h (j + 2) β *
                    ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                    Complex.exp (-Complex.I *
                      ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                        (n : ℝ) : ℝ) : ℂ))‖ ^ 2) := by
  intro n hn Fβ hFβ_md hFβ_diff hcrit_ball hcrit_closed S
  have h53_pos : (0 : ℝ) < 5 / 3 := by norm_num
  have h32_pos : (0 : ℝ) < 3 / 2 := by norm_num
  let r53 : ℝ := (5 / 3 : ℝ) ^ (-(1 / (n : ℝ)))
  have hr53_pos : 0 < r53 := Real.rpow_pos_of_pos h53_pos _
  have hex53 : ∀ β ∈ ball (0 : ℂ) (2 / 5),
      ∃ (φ g : ℂ → ℂ) (hc : ℕ → ℂ),
        DifferentiableOn ℂ φ (ball (0 : ℂ) r53) ∧
        φ 0 = 1 ∧
        (∀ u ∈ ball (0 : ℂ) r53, Hpoly n (Fβ β) u (φ u) = 1) ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) r53) ∧
        g 0 = 1 ∧
        (∀ u ∈ ball (0 : ℂ) r53, g u ^ 2 = φ u - u * deriv φ u) ∧
        (∀ u ∈ ball (0 : ℂ) r53, HasSum (fun k : ℕ => hc k * u ^ k) (g u)) := by
    intro β hβ
    obtain ⟨φ, g, hc, h1, h2, h3, h4, h5, h6, h7, _, _⟩ :=
      exterior_fibre_average_scaled hn h53_pos (hFβ_md β hβ).1 (hFβ_md β hβ).2 (hcrit_ball β hβ)
    exact ⟨φ, g, hc, h1, h2, h3, h4, h5, h6, h7⟩
  classical
  let φ_of : ℂ → ℂ → ℂ := fun β =>
    if hβ : β ∈ ball (0 : ℂ) (2 / 5) then (hex53 β hβ).choose else fun _ => 0
  let g_of : ℂ → ℂ → ℂ := fun β =>
    if hβ : β ∈ ball (0 : ℂ) (2 / 5) then (hex53 β hβ).choose_spec.choose else fun _ => 0
  let h : ℕ → ℂ → ℂ := fun k β =>
    if hβ : β ∈ ball (0 : ℂ) (2 / 5) then
      (hex53 β hβ).choose_spec.choose_spec.choose k
    else 0
  have hdata : ∀ β ∈ ball (0 : ℂ) (2 / 5),
      DifferentiableOn ℂ (φ_of β) (ball (0 : ℂ) r53) ∧
      φ_of β 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) r53, Hpoly n (Fβ β) u (φ_of β u) = 1) ∧
      DifferentiableOn ℂ (g_of β) (ball (0 : ℂ) r53) ∧
      g_of β 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) r53, g_of β u ^ 2 = φ_of β u - u * deriv (φ_of β) u) ∧
      (∀ u ∈ ball (0 : ℂ) r53, HasSum (fun k : ℕ => h k β * u ^ k) (g_of β u)) := by
    intro β hβ
    have hspec := (hex53 β hβ).choose_spec.choose_spec.choose_spec
    simpa only [φ_of, g_of, h, dif_pos hβ] using hspec
  have hclosed_sub : closedBall (0 : ℂ) (1 / 3) ⊆ ball (0 : ℂ) (2 / 5) :=
    Metric.closedBall_subset_ball (by norm_num)
  have h32_match : ∀ β ∈ closedBall (0 : ℂ) (1 / 3),
      (∀ ρ : ℝ, (3 / 2 : ℝ) < ρ →
        Summable (fun j : ℕ => ‖h (j + 2) β‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))))) ∧
      (∀ ρ : ℝ, (3 / 2 : ℝ) < ρ → ∀ θ : ℝ,
        S (Fβ β) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) β *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2) := by
    intro β hβ
    have hβ_ball : β ∈ ball (0 : ℂ) (2 / 5) := hclosed_sub hβ
    obtain ⟨hφ1, hφ1_0, hφ1_H, hg1, hg1_0, hg1_sq, hg1_sum⟩ := hdata β hβ_ball
    obtain ⟨φ2, g2, h2, hφ2, hφ2_0, hφ2_H, hg2, hg2_0, hg2_sq, hg2_sum, h2_summ, h2_fibre⟩ :=
      exterior_fibre_average_scaled hn h32_pos (hFβ_md β hβ_ball).1 (hFβ_md β hβ_ball).2
        (hcrit_closed β hβ)
    have heq_h : ∀ k : ℕ, h k β = h2 k :=
      exterior_coeff_unique hn (hFβ_md β hβ_ball).1 (hFβ_md β hβ_ball).2
        hr53_pos (Real.rpow_pos_of_pos h32_pos _)
        hφ1 hφ1_0 hφ1_H hg1 hg1_0 hg1_sq hg1_sum
        hφ2 hφ2_0 hφ2_H hg2 hg2_0 hg2_sq hg2_sum
    refine ⟨fun ρ hρ => ?_, fun ρ hρ θ => ?_⟩
    · exact (h2_summ ρ hρ).congr fun j => by rw [heq_h (j + 2)]
    · simpa only [heq_h] using h2_fibre ρ hρ θ
  refine ⟨h, fun j β₀ hβ₀ => ?_, fun β hβ => (h32_match β hβ).1, fun β hβ => (h32_match β hβ).2⟩
  exact (differentiableAt_h_of_data hn hr53_pos hFβ_md hFβ_diff hdata j hβ₀).differentiableWithinAt

end MainH2



end ExteriorFamily

end Erdos114H2Proof

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  Erdos114H2Proof.H2_proof
