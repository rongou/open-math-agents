import FormalConjectures.Wikipedia.Transcendental
import Mathlib

/-!
# The hexagonal Epstein zeta function and the value of Γ(1/6)

The discriminant −3 Epstein zeta factors as six times the Riemann zeta function
times the quadratic Dirichlet L-function. Its first-order expansion at zero and
Lerch's formula give an eta value without inverting the Weierstrass function.
The normalization uses the quadratic form m² + mn + n². The Nesterenko input
is shared with @psufka's reduction in PR #112469. The specializations of the
weight-two and weight-four transformation laws follow that computation.

Differentiation gives 6π ‖η(ρ)‖⁴ = (Γ(1/3) / Γ(2/3))³. The Gamma duplication
formula then gives Γ(1/6)¹⁸ = 24⁶ π¹⁵ ‖Δ(ρ)‖. At the hexagonal point Δ is real
and E₆² = −1728 Δ, so algebraicity of Γ(1/6) contradicts the independent triple.

References include Nesterenko, "Modular functions and transcendence questions"
(DOI 10.1070/SM1996v187n09ABEH000158), Chowla and Selberg, "On Epstein's Zeta
Function (I)" (DOI 10.1073/pnas.35.7.371), and Lerch's formula (DLMF 25.11.18).
Credit: @kasugan0-haruka.
-/

namespace OMA.R_Transcendental_transcendental_gamma_one_div_six_R3

open Real UpperHalfPlane ModularForm EisensteinSeries HurwitzZeta
open scoped ModularForm

/-- Nesterenko's modular independence theorem at the negative real hexagonal nome. -/
def H1 : Prop :=
  let f : Fin 4 → ℂ := ![-Complex.ofReal (Real.exp (-π * Real.sqrt 3)), E2 ρ, E₄ ρ, E₆ ρ]
  ∃ s : Finset (Fin 4), s.card = 3 ∧ AlgebraicIndependent ℚ (fun i : s => f i)

/-- The Kronecker limit formula at zero for the factorized hexagonal Epstein zeta. -/
def H2 : Prop :=
  let Z := fun s : ℂ => 6 * riemannZeta s * Complex.exp (-s * (Real.log 3 : ℂ)) *
    (hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) s -
      hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s)
  Z 0 = -1 ∧ HasDerivAt Z
    ((-2 * Real.log (2 * π) - 4 * Real.log ‖eta ρ‖ : ℝ) : ℂ) 0

/-- The three values of Lerch's derivative formula used in the factorization. -/
def H3 : Prop :=
  ∀ a ∈ ({1, 1 / 3, 2 / 3} : Set ℝ), HasDerivAt (hurwitzZeta (a : UnitAddCircle))
    ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) 0

lemma hexagonal_log_eta (hK : H2) (hL : H3) :
    Real.log (2 * π) + Real.log 3 + 4 * Real.log ‖eta ρ‖ =
      3 * (Real.log (Real.Gamma (1 / 3)) - Real.log (Real.Gamma (2 / 3))) := by
  obtain ⟨hv, hd⟩ := hK
  let A := hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle)
  let B := hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle)
  change 6 * riemannZeta 0 * Complex.exp (-(0 : ℂ) * (Real.log 3 : ℂ)) *
    (A 0 - B 0) = -1 at hv
  rw [riemannZeta_zero, neg_zero, zero_mul, Complex.exp_zero] at hv
  have hab : A 0 - B 0 = 1 / 3 := by linear_combination -1 / 3 * hv
  have dR := hL 1 (by simp)
  rw [AddCircle.coe_period, hurwitzZeta_zero, Real.Gamma_one, Real.log_one] at dR
  have dA := hL (1/3) (by simp)
  have dB := hL (2/3) (by simp)
  have dE := (((hasDerivAt_id (0 : ℂ)).neg.mul_const (Real.log 3 : ℂ)).cexp)
  have d := (((dR.const_mul (6 : ℂ)).mul dE).mul (dA.sub dB)).unique hd
  change _ = ((-2 * Real.log (2 * π) - 4 * Real.log ‖eta ρ‖ : ℝ) : ℂ) at d
  change hurwitzZeta ((1/3 : ℝ) : UnitAddCircle) 0 -
    hurwitzZeta ((2/3 : ℝ) : UnitAddCircle) 0 = 1 / 3 at hab
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, id_eq, neg_zero, zero_mul,
    Complex.exp_zero, mul_one, one_mul, riemannZeta_zero, hab] at d
  apply Complex.ofReal_injective
  push_cast
  push_cast at d
  linear_combination d

lemma hexagonal_eta_value (hK : H2) (hL : H3) :
    (6 * π) * ‖eta ρ‖ ^ 4 =
      (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) ^ 3 := by
  have he : 0 < ‖eta ρ‖ := norm_pos_iff.mpr (eta_ne_zero ρ.2)
  have ha : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hb : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  apply Real.log_injOn_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos he 4))
    (pow_pos (div_pos ha hb) 3)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div ha.ne' hb.ne', show (6 : ℝ) * π = (2 * π) * 3 by ring,
    Real.log_mul (by positivity) (by norm_num)]
  exact hexagonal_log_eta hK hL

lemma gamma_discriminant (hK : H2) (hL : H3) :
    Real.Gamma (1 / 6) ^ 18 = 24 ^ 6 * π ^ 15 * ‖discriminant ρ‖ := by
  have hb : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hd := Real.Gamma_mul_Gamma_add_half (1/6)
  rw [show (1 : ℝ) / 6 + 1/2 = 2/3 by norm_num,
      show 2 * ((1 : ℝ)/6) = 1/3 by norm_num,
      show (1 : ℝ) - 1/3 = 2/3 by norm_num] at hd
  have hg : Real.Gamma (1/6) =
      (Real.Gamma (1/3) / Real.Gamma (2/3)) * (2:ℝ)^(2/3:ℝ) * √π := by
    field_simp [hb]
    linear_combination hd
  have hc : ((2 : ℝ) ^ (2/3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc
    _ = ((Real.Gamma (1/3) / Real.Gamma (2/3)) ^ 3) ^ 6 *
        (((2 : ℝ) ^ (2/3 : ℝ)) ^ 3) ^ 6 * ((√π) ^ 2) ^ 9 := by rw [hg]; ring
    _ = _ := by
      rw [← hexagonal_eta_value hK hL, hc, Real.sq_sqrt Real.pi_pos.le, discriminant, norm_pow]
      ring

/-- The discriminant is real on the hexagonal lattice because its nome is real. -/
lemma discriminant_real_at_rho : ∃ d : ℝ, discriminant ρ = (d : ℂ) := by
  let q := -Real.exp (-π * Real.sqrt 3)
  have hexp : 2 * (π : ℂ) * Complex.I * (ρ : ℂ) =
      Complex.ofReal (-π * Real.sqrt 3) - (π : ℂ) * Complex.I := by
    apply Complex.ext <;> norm_num [ρ, Complex.mul_re, Complex.mul_im] <;> ring
  have hq : Function.Periodic.qParam 1 (ρ : ℂ) = (q : ℂ) := by
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, hexp, Complex.exp_sub,
      ← Complex.ofReal_exp, Complex.exp_pi_mul_I]
    simp [q, div_neg]
  let f := fun n : ℕ => (1 - q ^ (n + 1)) ^ 24
  have hprod : ((∏' n, f n : ℝ) : ℂ) = ∏' n, (f n : ℂ) :=
    Topology.IsClosedEmbedding.map_tprod f (g := Complex.ofRealHom)
      Complex.isUniformEmbedding_ofReal.isClosedEmbedding
  refine ⟨q * ∏' n, f n, ?_⟩
  rw [discriminant_eq_q_prod, hq, Complex.ofReal_mul, hprod]
  simp [eta_q, hq, f]

open ModularGroup
open scoped MatrixGroups

lemma rho_fixed : (S * T) • ρ = ρ := stabilizer_ρ.mpr (by simp)

lemma rho_denom : UpperHalfPlane.denom ((S * T : SL(2, ℤ)) : GL (Fin 2) ℝ) ρ = (ρ : ℂ) + 1 := by
  rw [ModularGroup.denom_apply, show (S * T) 1 0 = 1 by decide, show (S * T) 1 1 = 1 by decide]
  simp

lemma rho_shift_sq : ((ρ : ℂ) + 1) ^ 2 = ρ := by linear_combination ρ_sq

lemma rho_add_real_ne_zero (x : ℝ) : (ρ : ℂ) + (x : ℂ) ≠ 0 := by
  intro h
  exact (ne_of_gt ρ.im_pos) (by simpa using congrArg Complex.im h)

/-- At the elliptic fixed point the anomaly in the weight-two transformation
law evaluates π times E₂ to an algebraic nonzero real. -/
lemma weight_two_at_rho : E2 ρ * (π : ℂ) = 2 * (Real.sqrt 3 : ℂ) := by
  let t := (ρ : ℂ) + 1
  have ht : t ≠ 0 := by simpa [t] using rho_add_real_ne_zero 1
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (1 / (2 * riemannZeta 2) : ℂ) = 3 / (π : ℂ)^2 := by
    rw [riemannZeta_two]
    field_simp
    ring
  have transformation := congrFun (E2_slash_action (S * T)) ρ
  rw [ModularForm.SL_slash_apply, rho_fixed, rho_denom] at transformation
  have raw : E2 ρ / t^2 = E2 ρ - (3 / (π : ℂ)^2) * (2 * π * Complex.I / t) := by
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, rho_denom,
      show (S * T) 1 0 = 1 by decide, Int.cast_one, mul_one, hc, zpow_neg, zpow_ofNat,
      div_eq_mul_inv, t] using transformation
  have divided : E2 ρ / t^2 = E2 ρ - 6 * Complex.I / ((π : ℂ) * t) := by
    rw [raw]
    field_simp [ht, hp]
    ring
  have e := (div_eq_iff (pow_ne_zero 2 ht)).mp divided
  have rearranged : E2 ρ * (t^2 - 1) = 6 * Complex.I * t / (π : ℂ) := by
    calc
      _ = (6 * Complex.I / ((π : ℂ) * t)) * t^2 := by linear_combination -e
      _ = _ := by field_simp [ht, hp]
  have hmul : (E2 ρ * (π : ℂ)) * ((ρ : ℂ) - 1) = 6 * Complex.I * t := by
    rw [show (ρ : ℂ) = t^2 from rho_shift_sq.symm]
    linear_combination (eq_div_iff hp).mp rearranged
  have value : (2 * (Real.sqrt 3 : ℂ)) * ((ρ : ℂ) - 1) = 6 * Complex.I * t := by
    apply Complex.ext <;> norm_num [t, ρ, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]
  exact mul_right_cancel₀ (by simpa [sub_eq_add_neg] using rho_add_real_ne_zero (-1))
    (hmul.trans value.symm)

/-- The order-three stabilizer forces a weight-four form to vanish at ρ. -/
lemma weight_four_at_rho : E₄ ρ = 0 := by
  have h := SlashInvariantForm.slash_action_eqn'' E₄
    (γ := ((S * T : SL(2, ℤ)) : GL (Fin 2) ℝ)) (show _ ∈ 𝒮ℒ from ⟨S * T, rfl⟩) ρ
  change E₄ ((S * T : SL(2, ℤ)) • ρ) = _ at h
  rw [rho_fixed, rho_denom] at h
  norm_num only [zpow_ofNat] at h
  have h4 : ((ρ : ℂ) + 1) ^ 4 = -(ρ : ℂ) - 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, rho_shift_sq, ρ_sq]
  rw [h4] at h
  exact (mul_eq_zero.mp (show ((ρ : ℂ) + 2) * E₄ ρ = 0 by linear_combination h)).resolve_left
    (by simpa using rho_add_real_ne_zero 2)

/-- Once the weight-four value vanishes, the independent triple must contain
both the weight-two and weight-six values. -/
lemma weight_six_over_weight_two (h : H1) :
    Transcendental (IntermediateField.adjoin ℚ ({E2 ρ} : Set ℂ)) (E₆ ρ) := by
  obtain ⟨s, hs, hi⟩ := h
  have out : (2 : Fin 4) ∉ s := by
    intro hmem
    apply hi.transcendental ⟨2, hmem⟩
    change IsAlgebraic ℚ (E₄ ρ)
    rw [weight_four_at_rho]
    exact isAlgebraic_zero
  have heq : s = Finset.univ.erase (2 : Fin 4) := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun i hmem => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hmem), Finset.mem_univ i⟩
    · rw [hs]
      decide
  let i : s := ⟨1, by rw [heq]; decide⟩
  let j : s := ⟨3, by rw [heq]; decide⟩
  have distinct : j ∉ ({i} : Set s) := by simp [i, j]
  have hin := hi.transcendental_adjoin distinct
  rw [Set.image_singleton] at hin
  rw [IntermediateField.transcendental_adjoin_iff]
  exact hin

theorem main : H1 → H2 → H3 → type_of% @Transcendental.transcendental_gamma_one_div_six := by
  intro hn hk hl hg
  let K := IntermediateField.adjoin ℚ ({E2 ρ} : Set ℂ)
  apply weight_six_over_weight_two hn
  have hE : IsAlgebraic K (E2 ρ) :=
    isAlgebraic_algebraMap (⟨E2 ρ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ : K)
  have hs : IsAlgebraic K (Real.sqrt 3 : ℂ) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    exact isAlgebraic_natCast 3
  have hE0 : E2 ρ ≠ 0 := by
    intro h
    have hp := weight_two_at_rho
    rw [h, zero_mul] at hp
    exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.mpr (by positivity))) hp.symm
  have hπ : IsAlgebraic K (π : ℂ) := by
    have eq : (π : ℂ) = 2 * (Real.sqrt 3 : ℂ) / E2 ρ :=
      (eq_div_iff hE0).mpr (by simpa only [mul_comm (π : ℂ)] using weight_two_at_rho)
    rw [eq, div_eq_mul_inv]
    exact ((isAlgebraic_natCast (R := K) (A := ℂ) 2).mul hs).mul hE.inv
  have hG : IsAlgebraic K (Real.Gamma (1/6) : ℂ) :=
    (IsAlgebraic.algebraMap (A := ℂ) hg).extendScalars (algebraMap ℚ K).injective
  have deq := congrArg Complex.ofReal (gamma_discriminant hk hl)
  push_cast at deq
  have hden : (24 : ℂ) ^ 6 * (π : ℂ) ^ 15 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have norm_eq : (‖discriminant ρ‖ : ℂ) =
      (Real.Gamma (1/6) : ℂ) ^ 18 / (24 ^ 6 * (π : ℂ) ^ 15) :=
    (eq_div_iff hden).mpr (by rw [deq]; ring)
  have hnorm : IsAlgebraic K (‖discriminant ρ‖ : ℂ) := by
    rw [norm_eq, div_eq_mul_inv]
    exact (hG.pow 18).mul ((((isAlgebraic_natCast (R := K) (A := ℂ) 24).pow 6).mul (hπ.pow 15)).inv)
  obtain ⟨d, hd⟩ := discriminant_real_at_rho
  have hdisc : IsAlgebraic K (discriminant ρ) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    simpa only [hd, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs] using hnorm.pow 2
  have h6 : E₆ ρ ^ 2 = -(1728 : ℂ) * discriminant ρ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, weight_four_at_rho]
    ring
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [h6]
  exact (isAlgebraic_natCast (R := K) (A := ℂ) 1728).neg.mul hdisc

end OMA.R_Transcendental_transcendental_gamma_one_div_six_R3
