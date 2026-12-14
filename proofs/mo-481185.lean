import OMAStatements.S_mo_481185
import Mathlib

open OMA.S_mo_481185 Filter Topology

namespace OMA.H481185

private lemma dist_ne {x q : Fin 4 → ℝ} (h : x ≠ q) : distSq4 x q ≠ 0 := by
  intro hz
  unfold distSq4 at hz
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at hz
  apply h
  funext i
  have hi := hz i (Finset.mem_univ _)
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hi)

private lemma energy_split (F : Fin 6 → ℝ) :
    formNormSq F - formInner F (hodgeStar4 F) = 2 * formNormSq (asdPart F) := by
  simp [formNormSq, formInner, asdPart, hodgeStar4, Fin.sum_univ_six]
  ring

private lemma asd_norm_zero (F : Fin 6 → ℝ) :
    formNormSq (asdPart F) = 0 ↔ hodgeStar4 F = F := by
  constructor
  · intro h
    unfold formNormSq at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at h
    funext i
    have hi : asdPart F i = 0 := (pow_eq_zero_iff two_ne_zero).mp (h i (Finset.mem_univ _))
    unfold asdPart at hi
    linarith
  · intro h
    simp [formNormSq, asdPart, h]

private lemma hodge_identities (F : Fin 6 → ℝ) :
    hodgeStar4 (hodgeStar4 F) = F ∧
    formNormSq F - formInner F (hodgeStar4 F) = 2 * formNormSq (asdPart F) ∧
    (formNormSq F = formInner F (hodgeStar4 F) ↔ hodgeStar4 F = F) := by
  refine ⟨?_, energy_split F, ?_⟩
  · funext i
    fin_cases i <;> rfl
  · rw [← asd_norm_zero]
    have h := energy_split F
    constructor <;> intro he <;> linarith

private lemma deriv_mul_at_zero {g h : ℝ → ℝ} {d : ℝ}
    (hg0 : g 0 = 0) (hg : HasDerivAt g d 0) (hh : ContinuousAt h 0) :
    HasDerivAt (fun t => g t * h t) (d * h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hasDerivAt_iff_tendsto_slope.mp hg).mul
    (hh.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards with t
  simp [slope_def_field, hg0]
  ring

private lemma deriv_asd {F F' : ℝ → Fin 6 → ℝ}
    (hF : ∀ t : ℝ, ∀ i : Fin 6, HasDerivAt (fun s => F s i) (F' t i) t)
    (t : ℝ) (i : Fin 6) :
    HasDerivAt (fun s => asdPart (F s) i) (asdPart (F' t) i) t := by
  have hs : HasDerivAt (fun s => hodgeStar4 (F s) i) (hodgeStar4 (F' t) i) t := by
    fin_cases i <;> exact hF t _
  exact ((hF t i).sub hs).div_const 2

private lemma continuous_asd {F' : ℝ → Fin 6 → ℝ}
    (hF' : ∀ i : Fin 6, ContinuousAt (fun s => F' s i) 0) (i : Fin 6) :
    ContinuousAt (fun s => asdPart (F' s) i) 0 := by
  have hs : ContinuousAt (fun s => hodgeStar4 (F' s) i) 0 := by
    fin_cases i <;> exact hF' _
  exact ((hF' i).sub hs).div_const 2

private lemma energy_derivatives (F F' : ℝ → Fin 6 → ℝ) (Q : ℝ)
    (hF : ∀ t : ℝ, ∀ i : Fin 6, HasDerivAt (fun s => F s i) (F' t i) t)
    (hF' : ∀ i : Fin 6, ContinuousAt (fun s => F' s i) 0)
    (hQ : ∀ t : ℝ, formInner (F t) (hodgeStar4 (F t)) = Q)
    (h0 : hodgeStar4 (F 0) = F 0) :
    (∀ t : ℝ, HasDerivAt (fun s => formNormSq (F s))
      (4 * formInner (asdPart (F t)) (asdPart (F' t))) t) ∧
    HasDerivAt (fun t => formNormSq (F t)) 0 0 ∧
    HasDerivAt (fun t => 4 * formInner (asdPart (F t)) (asdPart (F' t)))
      (4 * formNormSq (asdPart (F' 0))) 0 ∧
    (4 * formNormSq (asdPart (F' 0)) = 0 ↔ hodgeStar4 (F' 0) = F' 0) := by
  have hnorm (s : ℝ) : formNormSq (F s) = Q + 2 * formNormSq (asdPart (F s)) := by
    linarith [energy_split (F s), hQ s]
  have haz (i : Fin 6) : asdPart (F 0) i = 0 := by simp [asdPart, h0]
  have hd (t : ℝ) : HasDerivAt (fun s => formNormSq (F s))
      (4 * formInner (asdPart (F t)) (asdPart (F' t))) t := by
    have hsum : HasDerivAt (fun s => ∑ i : Fin 6, asdPart (F s) i ^ 2)
        (∑ i : Fin 6, 2 * (asdPart (F t) i * asdPart (F' t) i)) t := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide,
        pow_one, mul_assoc] using! (deriv_asd hF t i).pow 2
    have heq : (fun s => formNormSq (F s)) =
        (fun s => Q + 2 * ∑ i : Fin 6, asdPart (F s) i ^ 2) := funext hnorm
    rw [heq]
    apply ((hsum.const_mul 2).const_add Q).congr_deriv
    unfold formInner
    rw [← Finset.mul_sum]
    ring
  refine ⟨hd, ?_, ?_, ?_⟩
  · simpa [formInner, haz] using hd 0
  · have hsum : HasDerivAt (fun t => ∑ i : Fin 6, asdPart (F t) i * asdPart (F' t) i)
        (∑ i : Fin 6, asdPart (F' 0) i * asdPart (F' 0) i) 0 :=
      HasDerivAt.fun_sum (fun i _ =>
        deriv_mul_at_zero (haz i) (deriv_asd hF 0 i) (continuous_asd hF' i))
    simpa only [formNormSq, formInner, pow_two] using hsum.const_mul 4
  · rw [← asd_norm_zero, mul_eq_zero]
    norm_num

private lemma radial_integral (lam : ℝ) (hlam : 0 < lam) :
    (∀ R : ℝ, 0 ≤ R →
      (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
        1 / 12 - lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3)) ∧
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  have hne (r : ℝ) : lam ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hint (R : ℝ) :
      (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
        1 / 12 - lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3) := by
    let G (r : ℝ) := -(lam ^ 4 * (3 * r ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + r ^ 2) ^ 3))
    have hg (r : ℝ) : HasDerivAt G (lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) r := by
      have hr : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have hu := (((hr.const_mul 3).add_const (lam ^ 2)).const_mul (lam ^ 4))
      have hv := (((hr.const_add (lam ^ 2)).pow 3).const_mul 12)
      have hd : (12 : ℝ) * (lam ^ 2 + r ^ 2) ^ 3 ≠ 0 := by positivity
      refine ((hu.div hv hd).neg).congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp [hne r]
      ring
    have hc : Continuous (fun r : ℝ => lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun r => pow_ne_zero _ (hne r))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg r)
      (hc.intervalIntegrable 0 R)]
    dsimp [G]
    field_simp [hne R, hlam.ne']
    ring
  refine ⟨fun R _ => hint R, ?_⟩
  have ht : Tendsto (fun R : ℝ => lam ^ 2 + R ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (n := 2) (by decide))
  have hi : Tendsto (fun R : ℝ => (lam ^ 2 + R ^ 2)⁻¹) atTop (𝓝 0) :=
    ht.inv_tendsto_atTop
  have hlim : Tendsto (fun R : ℝ =>
      (1 / 12 : ℝ) + (lam ^ 6 / 6) * ((lam ^ 2 + R ^ 2)⁻¹) ^ 3 -
        (lam ^ 4 / 4) * ((lam ^ 2 + R ^ 2)⁻¹) ^ 2) atTop (𝓝 (1 / 12 : ℝ)) := by
    simpa using
      ((tendsto_const_nhds.add ((hi.pow 3).const_mul (lam ^ 6 / 6))).sub
        ((hi.pow 2).const_mul (lam ^ 4 / 4)) :
      Tendsto (fun R : ℝ =>
        (1 / 12 : ℝ) + (lam ^ 6 / 6) * ((lam ^ 2 + R ^ 2)⁻¹) ^ 3 -
          (lam ^ 4 / 4) * ((lam ^ 2 + R ^ 2)⁻¹) ^ 2)
        atTop (𝓝 ((1 / 12 : ℝ) + (lam ^ 6 / 6) * 0 ^ 3 - (lam ^ 4 / 4) * 0 ^ 2)))
  apply hlim.congr' (Eventually.of_forall fun R => ?_)
  rw [hint R]
  field_simp [hne R]
  ring

private lemma dist_update (x q : Fin 4 → ℝ) (i : Fin 4) (s : ℝ) :
    distSq4 (Function.update x i s) q = distSq4 x q - (x i - q i) ^ 2 + (s - q i) ^ 2 := by
  unfold distSq4
  fin_cases i <;> simp [Fin.sum_univ_four, Function.update_apply] <;> ring

private lemma deriv_dist_update (x q : Fin 4 → ℝ) (i : Fin 4) (s : ℝ) :
    HasDerivAt (fun t => distSq4 (Function.update x i t) q) (2 * (s - q i)) s := by
  rw [show (fun t => distSq4 (Function.update x i t) q) =
      (fun t => distSq4 x q - (x i - q i) ^ 2 + (t - q i) ^ 2) from
    funext (dist_update x q i)]
  simpa using
    ((((hasDerivAt_id s).sub_const (q i)).pow 2).const_add (distSq4 x q - (x i - q i) ^ 2))

private lemma harmonic_potential (k : ℕ) (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (x : Fin 4 → ℝ) (hx : ∀ a : Fin k, x ≠ p a) :
    (∀ μ : Fin 4,
      HasDerivAt (fun s => tHooftPotential p lam (Function.update x μ s))
        (∑ a : Fin k, -(2 * lam a ^ 2 * (x μ - p a μ) / distSq4 x (p a) ^ 2)) (x μ)) ∧
    (∀ μ : Fin 4,
      HasDerivAt
        (fun s => ∑ a : Fin k,
          -(2 * lam a ^ 2 * (Function.update x μ s μ - p a μ) /
            distSq4 (Function.update x μ s) (p a) ^ 2))
        (∑ a : Fin k,
          2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
            distSq4 x (p a) ^ 3)
        (x μ)) ∧
    (∑ μ : Fin 4, ∑ a : Fin k,
      2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
        distSq4 x (p a) ^ 3) = 0 := by
  have hn (a : Fin k) := dist_ne (hx a)
  have he (a : Fin k) (i : Fin 4) :
      distSq4 (Function.update x i (x i)) (p a) ≠ 0 := by
    simpa only [Function.update_eq_self] using hn a
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold tHooftPotential
    refine HasDerivAt.const_add 1 (HasDerivAt.fun_sum fun a _ => ?_)
    apply ((hasDerivAt_const (x i) (lam a ^ 2)).div
      (deriv_dist_update x (p a) i (x i)) (he a i)).congr_deriv
    simp only [Function.update_eq_self, zero_mul, zero_sub]
    ring
  · intro i
    apply HasDerivAt.fun_sum
    intro a _
    have hu : HasDerivAt
        (fun s : ℝ => 2 * lam a ^ 2 * (Function.update x i s i - p a i)) (2 * lam a ^ 2) (x i) := by
      simpa only [Function.update_self, mul_one, id_eq] using
        ((hasDerivAt_id (x i)).sub_const (p a i)).const_mul (2 * lam a ^ 2)
    have hv := (deriv_dist_update x (p a) i (x i)).pow 2
    apply ((hu.div hv (pow_ne_zero 2 (he a i))).neg).congr_deriv
    simp only [Pi.pow_apply, Function.update_self, Function.update_eq_self]
    field_simp [hn a]
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    let c := 2 * lam a ^ 2 / distSq4 x (p a) ^ 3
    calc
      _ = ∑ i : Fin 4, c * (4 * (x i - p a i) ^ 2 - distSq4 x (p a)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [c]
        ring
      _ = c * (4 * distSq4 x (p a) - 4 * distSq4 x (p a)) := by
        rw [← Finset.mul_sum]
        congr 1
        unfold distSq4
        simp only [Fin.sum_univ_four]
        ring
      _ = 0 := by ring

private noncomputable def axis (q : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) (j : Fin 4) : ℝ :=
  q j + if j = i then t else 0

private lemma axis_zero (q : Fin 4 → ℝ) (i : Fin 4) : axis q i 0 = q := by
  funext j
  simp [axis]

private lemma axis_dist (q : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    distSq4 (axis q i t) q = t ^ 2 := by
  unfold distSq4
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis, hj]
  · simp

private lemma value_zero {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (hz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t = 0) : f 0 = 0 :=
  tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))

private lemma deformations_independent (k : ℕ) (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (hp : Function.Injective p) (hlam : ∀ a : Fin k, 0 < lam a)
    (α : Fin k → ℝ) (β : Fin k → Fin 4 → ℝ)
    (H : ∀ x : Fin 4 → ℝ, (∀ a : Fin k, x ≠ p a) →
      (∑ a : Fin k, α a * tHooftScaleDef p lam a x) +
        (∑ a : Fin k, ∑ μ : Fin 4, β a μ * tHooftCenterDef p lam a μ x) = 0) :
    (∀ a : Fin k, α a = 0) ∧ (∀ a : Fin k, ∀ μ : Fin 4, β a μ = 0) := by
  have coeff (a : Fin k) (i : Fin 4) : α a = 0 ∧ β a i = 0 := by
    let x := axis (p a) i
    let A := α a * (2 * lam a)
    let B := β a i * (2 * lam a ^ 2)
    let term (b : Fin k) (t : ℝ) :=
      α b * tHooftScaleDef p lam b (x t) +
        ∑ j : Fin 4, β b j * tHooftCenterDef p lam b j (x t)
    let rest (t : ℝ) := ∑ b ∈ Finset.univ.erase a, term b t
    have hc (j : Fin 4) : Continuous (fun t => x t j) := by
      by_cases hj : j = i
      · simp only [x, axis, if_pos hj]
        fun_prop
      · simp [x, axis, hj, continuous_const]
    have hcd (b : Fin k) : Continuous (fun t => distSq4 (x t) (p b)) :=
      continuous_finsetSum _ fun j _ => ((hc j).sub continuous_const).pow 2
    have hd (b : Fin k) (hb : b ≠ a) : distSq4 (x 0) (p b) ≠ 0 := by
      rw [show x 0 = p a from axis_zero _ _]
      exact dist_ne (hp.ne hb.symm)
    have hrest : ContinuousAt rest 0 := by
      change Tendsto rest (𝓝 0) (𝓝 (rest 0))
      unfold rest
      apply tendsto_finsetSum
      intro b hb
      have hdb := hd b (Finset.ne_of_mem_erase hb)
      have hs : ContinuousAt (fun t => α b * tHooftScaleDef p lam b (x t)) 0 := by
        unfold tHooftScaleDef
        exact continuousAt_const.mul (continuousAt_const.div (hcd b).continuousAt hdb)
      apply hs.tendsto.add
      apply tendsto_finsetSum
      intro j _
      unfold tHooftCenterDef
      exact (continuousAt_const.mul
        ((continuousAt_const.mul ((hc j).continuousAt.sub continuousAt_const)).div
          ((hcd b).continuousAt.pow 2) (pow_ne_zero _ hdb))).tendsto
    have havoids : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ b : Fin k, x t ≠ p b := by
      rw [Filter.eventually_all]
      intro b
      by_cases hb : b = a
      · subst b
        filter_upwards [self_mem_nhdsWithin] with t ht
        intro h
        apply ht
        simpa [x, axis] using congrFun h i
      · have hv : ∀ᶠ t in 𝓝 (0 : ℝ), distSq4 (x t) (p b) ≠ 0 :=
          (hcd b).tendsto 0 |>.eventually (eventually_ne_nhds (hd b hb))
        filter_upwards [hv.filter_mono nhdsWithin_le_nhds] with t ht
        intro h
        exact ht (by simp [h, distSq4])
    have hpole (t : ℝ) : term a t = A / t ^ 2 + B * t / (t ^ 2) ^ 2 := by
      unfold term tHooftScaleDef tHooftCenterDef x
      rw [axis_dist, Finset.sum_eq_single i]
      · simp [axis, A, B]
        ring
      · intro j _ hj
        simp [axis, hj]
      · simp
    have hbalance : ∀ᶠ t in 𝓝[≠] (0 : ℝ), A / t ^ 2 + B * t / (t ^ 2) ^ 2 + rest t = 0 := by
      filter_upwards [havoids] with t ht
      calc
        _ = rest t + term a t := by rw [hpole, add_comm]
        _ = ∑ b, term b t := Finset.sum_erase_add _ _ (Finset.mem_univ _)
        _ = 0 := by simpa only [term, Finset.sum_add_distrib] using H (x t) ht
    have hB : B = 0 := by
      have hh : ContinuousAt (fun t : ℝ => A * t + B + t ^ 3 * rest t) 0 :=
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const).add
          ((continuousAt_id.pow 3).mul hrest)
      have hz := value_zero hh (by
        filter_upwards [hbalance, self_mem_nhdsWithin] with t he ht
        have hn : t ≠ 0 := ht
        calc
          _ = t ^ 3 * (A / t ^ 2 + B * t / (t ^ 2) ^ 2 + rest t) := by
            field_simp [hn]
          _ = 0 := by rw [he, mul_zero])
      simpa using hz
    have hA : A = 0 := by
      have hh : ContinuousAt (fun t : ℝ => A + t ^ 2 * rest t) 0 :=
        continuousAt_const.add ((continuousAt_id.pow 2).mul hrest)
      have hz := value_zero hh (by
        filter_upwards [hbalance, self_mem_nhdsWithin] with t he ht
        have hn : t ≠ 0 := ht
        calc
          _ = t ^ 2 * (A / t ^ 2 + B * t / (t ^ 2) ^ 2 + rest t) := by
            rw [hB]
            field_simp [hn]
            ring
          _ = 0 := by rw [he, mul_zero])
      simpa using hz
    have ha := hlam a
    exact ⟨(mul_eq_zero.mp hA).resolve_right (by positivity),
      (mul_eq_zero.mp hB).resolve_right (by positivity)⟩
  exact ⟨fun a => (coeff a 0).1, fun a i => (coeff a i).2⟩

end OMA.H481185

theorem OMA.solution : type_of% @OMA.S_mo_481185.main := by
  refine ⟨⟨OMA.H481185.hodge_identities, OMA.H481185.energy_derivatives⟩,
    OMA.H481185.radial_integral, OMA.H481185.harmonic_potential,
    OMA.H481185.deformations_independent, ?_, ?_, ?_⟩
  all_goals intro k hk; omega
