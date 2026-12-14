import OMAStatements.S_mo_405958

/-!
Proof of `OMA.S_mo_405958.main` (MathOverflow 405958):
Adding one available spin per site weakly increases the disorder-averaged Gibbs energy
for every `n ≥ 1`, `k ≥ 2`, and `β ≥ 0`.

Proof outline:
1. Factorize the `n`-site Boltzmann average into the sum of `n` independent single-site
   Gibbs energies `singleEnergy (z i) β`.
2. Prove the exact pointwise leave-one-out inequality: for any `x : Fin (k + 1) → ℝ` and
   `β ≥ 0`, the average of the `k + 1` leave-one-out single-site energies is at most
   `singleEnergy x β`, via Chebyshev symmetrization of `(x r - x s) * (exp (β * x r) - exp (β * x s)) ≥ 0`.
3. Integrate using integrability of `singleEnergy` and measure-preservation of coordinate
   projections (`measurePreserving_eval`, `measurePreserving_piFinSuccAbove`).
-/

namespace OMAProof_mo_405958

open MeasureTheory ProbabilityTheory Finset
open OMA.S_mo_405958

private noncomputable def singleEnergy {k : ℕ} (x : Fin k → ℝ) (β : ℝ) : ℝ :=
  (∑ s : Fin k, x s * Real.exp (β * x s)) / (∑ s : Fin k, Real.exp (β * x s))

private noncomputable abbrev siteMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => gaussianReal 0 1)

private noncomputable abbrev fullMeasure (n k : ℕ) : Measure (Fin n → Fin k → ℝ) :=
  Measure.pi (fun _ : Fin n => siteMeasure k)

private lemma sum_exp_pos {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (β : ℝ) :
    0 < ∑ s : Fin k, Real.exp (β * x s) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty

/-- The `n`-site Gibbs mean energy equals the sum of the single-site Gibbs mean energies. -/
private lemma gibbs_factorization {n k : ℕ} (hk : 0 < k) (z : Fin n → Fin k → ℝ) (β : ℝ) :
    (∑ j : Fin n → Fin k, energy z j * Real.exp (β * energy z j)) /
      (∑ j : Fin n → Fin k, Real.exp (β * energy z j)) =
      ∑ i : Fin n, singleEnergy (z i) β := by
  have hexp : ∀ j : Fin n → Fin k,
      Real.exp (β * energy z j) = ∏ i : Fin n, Real.exp (β * z i (j i)) := by
    intro j
    rw [energy, Finset.mul_sum, Real.exp_sum]
  have hden :
      (∑ j : Fin n → Fin k, Real.exp (β * energy z j)) =
        ∏ i : Fin n, ∑ s : Fin k, Real.exp (β * z i s) := by
    simp_rw [hexp]
    exact (Fintype.prod_sum (fun i s => Real.exp (β * z i s))).symm
  have hnum :
      (∑ j : Fin n → Fin k, energy z j * Real.exp (β * energy z j)) =
        ∑ i : Fin n, ∏ l : Fin n,
          ∑ s : Fin k, if l = i then z l s * Real.exp (β * z l s) else Real.exp (β * z l s) := by
    simp_rw [hexp, energy, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ∀ j : Fin n → Fin k,
        z i (j i) * (∏ l : Fin n, Real.exp (β * z l (j l))) =
          ∏ l : Fin n,
            (if l = i then z l (j l) * Real.exp (β * z l (j l)) else Real.exp (β * z l (j l))) := by
      intro j
      rw [← Finset.mul_prod_erase Finset.univ (fun l => Real.exp (β * z l (j l))) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun l => if l = i then z l (j l) * Real.exp (β * z l (j l)) else Real.exp (β * z l (j l)))
        (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun l hl => ?_
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      simp [hli]
    simp_rw [hterm]
    exact (Fintype.prod_sum
      (fun l s => if l = i then z l s * Real.exp (β * z l s) else Real.exp (β * z l s))).symm
  rw [hnum, hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_div_distrib]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      (∏ l ∈ Finset.univ.erase i,
        (∑ s : Fin k, if l = i then z l s * Real.exp (β * z l s) else Real.exp (β * z l s)) /
          (∑ s : Fin k, Real.exp (β * z l s))) = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    simp only [hli, ↓reduceIte]
    exact div_self (sum_exp_pos hk (z l) β).ne'
  rw [hrest, mul_one]
  simp only [↓reduceIte, singleEnergy]

/-- Pointwise leave-one-out inequality: for `k ≥ 1`, `β ≥ 0`, and any `x : Fin (k + 1) → ℝ`,
the sum of the `k + 1` leave-one-out single-site energies is at most `(k + 1) * singleEnergy x β`. -/
private lemma pointwise_leave_one_out {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (hβ : 0 ≤ β)
    (x : Fin (k + 1) → ℝ) :
    (∑ r : Fin (k + 1), singleEnergy (x ∘ r.succAbove) β) ≤
      ((k + 1 : ℕ) : ℝ) * singleEnergy x β := by
  let w : Fin (k + 1) → ℝ := fun s => Real.exp (β * x s)
  let W : ℝ := ∑ s : Fin (k + 1), w s
  let E : ℝ := singleEnergy x β
  have hw_pos : ∀ s, 0 < w s := fun s => Real.exp_pos _
  have hW_pos : 0 < W := sum_exp_pos (Nat.succ_pos k) x β
  have hWr_eq : ∀ r : Fin (k + 1), (∑ j : Fin k, w (r.succAbove j)) = W - w r := by
    intro r
    have h := Fin.sum_univ_succAbove w r
    dsimp only [W]
    linarith
  have hWr_pos : ∀ r : Fin (k + 1), 0 < W - w r := by
    intro r
    rw [← hWr_eq r]
    exact sum_exp_pos hk (x ∘ r.succAbove) β
  have hNr_eq : ∀ r : Fin (k + 1),
      (∑ j : Fin k, x (r.succAbove j) * w (r.succAbove j)) = W * E - x r * w r := by
    intro r
    have h := Fin.sum_univ_succAbove (fun s => x s * w s) r
    have hWE : W * E = ∑ s : Fin (k + 1), x s * w s := by
      dsimp only [E, singleEnergy, W, w]
      exact mul_div_cancel₀ _ hW_pos.ne'
    linarith
  have hdiff : ∀ r : Fin (k + 1),
      E - singleEnergy (x ∘ r.succAbove) β = w r * (x r - E) / (W - w r) := by
    intro r
    have h1 : singleEnergy (x ∘ r.succAbove) β = (W * E - x r * w r) / (W - w r) := by
      dsimp only [singleEnergy, Function.comp_apply]
      rw [hNr_eq r, hWr_eq r]
    rw [h1]
    have hne : W - w r ≠ 0 := (hWr_pos r).ne'
    field_simp [hne]
    ring
  have hsum_nonneg : 0 ≤ 2 * W * ∑ r : Fin (k + 1), (E - singleEnergy (x ∘ r.succAbove) β) := by
    have h1 :
        W * (∑ r : Fin (k + 1), (E - singleEnergy (x ∘ r.succAbove) β)) =
          ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), w r * w s * (x r - x s) / (W - w r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdiff r]
      have hWE : W * E = ∑ s : Fin (k + 1), x s * w s := by
        dsimp only [E, singleEnergy, W, w]
        exact mul_div_cancel₀ _ hW_pos.ne'
      have hsub : W * (x r - E) = ∑ s : Fin (k + 1), w s * (x r - x s) := by
        calc
          W * (x r - E) = W * x r - W * E := by ring
          _ = (∑ s : Fin (k + 1), w s) * x r - ∑ s : Fin (k + 1), x s * w s := by rw [hWE]
          _ = ∑ s : Fin (k + 1), (w s * x r - x s * w s) := by
                rw [Finset.sum_mul, Finset.sum_sub_distrib]
          _ = ∑ s : Fin (k + 1), w s * (x r - x s) := by
                refine Finset.sum_congr rfl fun s _ => by ring
      calc
        W * (w r * (x r - E) / (W - w r))
            = w r * (W * (x r - E)) / (W - w r) := by ring
        _ = w r * (∑ s : Fin (k + 1), w s * (x r - x s)) / (W - w r) := by rw [hsub]
        _ = (∑ s : Fin (k + 1), w r * w s * (x r - x s)) / (W - w r) := by
              rw [Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s : Fin (k + 1), w r * w s * (x r - x s) / (W - w r) := by
              rw [Finset.sum_div]
    have h2 :
        2 * W * (∑ r : Fin (k + 1), (E - singleEnergy (x ∘ r.succAbove) β)) =
          ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
            w r * w s * ((x r - x s) * (w r - w s)) / ((W - w r) * (W - w s)) := by
      have hswap :
          (∑ r : Fin (k + 1), ∑ s : Fin (k + 1), w r * w s * (x r - x s) / (W - w r)) =
            ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), w s * w r * (x s - x r) / (W - w s) := by
        rw [Finset.sum_comm]
      calc
        2 * W * (∑ r : Fin (k + 1), (E - singleEnergy (x ∘ r.succAbove) β))
            = W * (∑ r : Fin (k + 1), (E - singleEnergy (x ∘ r.succAbove) β)) +
              W * (∑ r : Fin (k + 1), (E - singleEnergy (x ∘ r.succAbove) β)) := by ring
        _ = (∑ r : Fin (k + 1), ∑ s : Fin (k + 1), w r * w s * (x r - x s) / (W - w r)) +
            (∑ r : Fin (k + 1), ∑ s : Fin (k + 1), w s * w r * (x s - x r) / (W - w s)) := by
              rw [h1]; nth_rw 2 [hswap]
        _ = ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
              (w r * w s * (x r - x s) / (W - w r) + w s * w r * (x s - x r) / (W - w s)) := by
              simp_rw [← Finset.sum_add_distrib]
        _ = ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
              w r * w s * ((x r - x s) * (w r - w s)) / ((W - w r) * (W - w s)) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              have hne1 : W - w r ≠ 0 := (hWr_pos r).ne'
              have hne2 : W - w s ≠ 0 := (hWr_pos s).ne'
              field_simp [hne1, hne2]
              ring
    rw [h2]
    refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
    have hmono : 0 ≤ (x r - x s) * (w r - w s) := by
      rcases le_total (x s) (x r) with hle | hle
      · have hwle : w s ≤ w r := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hβ)
        exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hwle)
      · have hwle : w r ≤ w s := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hβ)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hwle)
    exact div_nonneg (mul_nonneg (mul_nonneg (hw_pos r).le (hw_pos s).le) hmono)
      (mul_nonneg (hWr_pos r).le (hWr_pos s).le)
  have hsum_ge : 0 ≤ ∑ r : Fin (k + 1), (E - singleEnergy (x ∘ r.succAbove) β) :=
    nonneg_of_mul_nonneg_right hsum_nonneg (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
  linarith

private lemma singleEnergy_continuous {k : ℕ} (hk : 0 < k) (β : ℝ) :
    Continuous (fun x : Fin k → ℝ => singleEnergy x β) := by
  unfold singleEnergy
  refine Continuous.div ?_ ?_ (fun x => (sum_exp_pos hk x β).ne')
  · exact continuous_finsetSum _ fun s _ =>
      (continuous_apply s).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_apply s)))
  · exact continuous_finsetSum _ fun s _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply s))

private lemma singleEnergy_norm_le {k : ℕ} (hk : 0 < k) (β : ℝ) (x : Fin k → ℝ) :
    ‖singleEnergy x β‖ ≤ ∑ s : Fin k, ‖x s‖ := by
  have hW : 0 < ∑ s : Fin k, Real.exp (β * x s) := sum_exp_pos hk x β
  rw [singleEnergy, Real.norm_eq_abs, abs_div, abs_of_pos hW, div_le_iff₀ hW]
  calc
    |∑ s : Fin k, x s * Real.exp (β * x s)|
        ≤ ∑ s : Fin k, |x s * Real.exp (β * x s)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin k, ‖x s‖ * Real.exp (β * x s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    _ ≤ ∑ s : Fin k, (∑ t : Fin k, ‖x t‖) * Real.exp (β * x s) := by
          refine Finset.sum_le_sum fun s _ => ?_
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun t _ => norm_nonneg (x t)) (Finset.mem_univ s))
            (Real.exp_pos _).le
    _ = (∑ t : Fin k, ‖x t‖) * ∑ s : Fin k, Real.exp (β * x s) := by
          rw [← Finset.mul_sum]

private lemma integrable_singleEnergy {k : ℕ} (hk : 0 < k) (β : ℝ) :
    Integrable (fun x : Fin k → ℝ => singleEnergy x β) (siteMeasure k) := by
  have hbound_int : Integrable (fun x : Fin k → ℝ => ∑ s : Fin k, ‖x s‖) (siteMeasure k) := by
    refine integrable_finsetSum _ fun s _ => ?_
    have hid : Integrable (fun y : ℝ => ‖y‖) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    have hmp : MeasurePreserving (fun x : Fin k → ℝ => x s) (siteMeasure k) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) s
    exact hmp.integrable_comp_of_integrable hid
  refine hbound_int.mono' (singleEnergy_continuous hk β).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (singleEnergy_norm_le hk β)

private lemma expectedEnergy_eq_mul_single {n k : ℕ} (hk : 0 < k) (β : ℝ) :
    expectedEnergy n k β = (n : ℝ) * ∫ x : Fin k → ℝ, singleEnergy x β ∂(siteMeasure k) := by
  have hfun :
      (fun z : Fin n → Fin k → ℝ =>
        (∑ j : Fin n → Fin k, energy z j * Real.exp (β * energy z j)) /
          (∑ j : Fin n → Fin k, Real.exp (β * energy z j))) =
        fun z => ∑ i : Fin n, singleEnergy (z i) β := by
    ext z
    exact gibbs_factorization hk z β
  have hint_i : ∀ i : Fin n,
      Integrable (fun z : Fin n → Fin k → ℝ => singleEnergy (z i) β) (fullMeasure n k) := by
    intro i
    have hmp : MeasurePreserving (fun z : Fin n → Fin k → ℝ => z i)
        (fullMeasure n k) (siteMeasure k) :=
      measurePreserving_eval (fun _ : Fin n => siteMeasure k) i
    exact hmp.integrable_comp_of_integrable (integrable_singleEnergy hk β)
  change ∫ z, _ ∂(fullMeasure n k) = _
  rw [hfun, integral_finsetSum _ (fun i _ => hint_i i)]
  have heach : ∀ i : Fin n,
      (∫ z : Fin n → Fin k → ℝ, singleEnergy (z i) β ∂(fullMeasure n k)) =
        ∫ x : Fin k → ℝ, singleEnergy x β ∂(siteMeasure k) := by
    intro i
    have hmp : MeasurePreserving (fun z : Fin n → Fin k → ℝ => z i)
        (fullMeasure n k) (siteMeasure k) :=
      measurePreserving_eval (fun _ : Fin n => siteMeasure k) i
    have hmap := integral_map (μ := fullMeasure n k) (φ := fun z : Fin n → Fin k → ℝ => z i)
      hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (singleEnergy_continuous hk β).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma measurePreserving_drop {k : ℕ} (r : Fin (k + 1)) :
    MeasurePreserving (fun x : Fin (k + 1) → ℝ => x ∘ r.succAbove)
      (siteMeasure (k + 1)) (siteMeasure k) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) r)
      (siteMeasure (k + 1)) ((gaussianReal 0 1).prod (siteMeasure k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) r
  have h2 : MeasurePreserving Prod.snd ((gaussianReal 0 1).prod (siteMeasure k)) (siteMeasure k) :=
    measurePreserving_snd
  exact h2.comp h1

private lemma single_integral_mono {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (hβ : 0 ≤ β) :
    (∫ x : Fin k → ℝ, singleEnergy x β ∂(siteMeasure k)) ≤
      ∫ x : Fin (k + 1) → ℝ, singleEnergy x β ∂(siteMeasure (k + 1)) := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by omega)
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  have hint_drop : ∀ r : Fin (k + 1),
      Integrable (fun x : Fin (k + 1) → ℝ => singleEnergy (x ∘ r.succAbove) β)
        (siteMeasure (k + 1)) := fun r =>
    (measurePreserving_drop r).integrable_comp_of_integrable (integrable_singleEnergy hk0 β)
  have hint_rhs : Integrable
      (fun x : Fin (k + 1) → ℝ => ((k + 1 : ℕ) : ℝ) * singleEnergy x β)
      (siteMeasure (k + 1)) :=
    (integrable_singleEnergy hk1 β).const_mul _
  have hle :
      (∫ x : Fin (k + 1) → ℝ,
        ∑ r : Fin (k + 1), singleEnergy (x ∘ r.succAbove) β ∂(siteMeasure (k + 1))) ≤
      ∫ x : Fin (k + 1) → ℝ,
        ((k + 1 : ℕ) : ℝ) * singleEnergy x β ∂(siteMeasure (k + 1)) :=
    integral_mono (integrable_finsetSum _ (fun r _ => hint_drop r)) hint_rhs
      (pointwise_leave_one_out hk β hβ)
  rw [integral_finsetSum _ (fun r _ => hint_drop r), integral_const_mul] at hle
  have hterm : ∀ r : Fin (k + 1),
      (∫ x : Fin (k + 1) → ℝ, singleEnergy (x ∘ r.succAbove) β ∂(siteMeasure (k + 1))) =
        ∫ x : Fin k → ℝ, singleEnergy x β ∂(siteMeasure k) := by
    intro r
    have hmp := measurePreserving_drop r
    have hmap := integral_map (μ := siteMeasure (k + 1))
      (φ := fun x : Fin (k + 1) → ℝ => x ∘ r.succAbove)
      hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (singleEnergy_continuous hk0 β).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  simp_rw [hterm] at hle
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  exact le_of_mul_le_mul_left hle hkpos

end OMAProof_mo_405958

theorem OMA.solution : type_of% @OMA.S_mo_405958.main := by
  intro n k _ hk β hβ
  have hk1 : 1 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hk1_pos : 0 < k + 1 := Nat.succ_pos k
  rw [OMAProof_mo_405958.expectedEnergy_eq_mul_single hk0 β,
      OMAProof_mo_405958.expectedEnergy_eq_mul_single hk1_pos β]
  exact mul_le_mul_of_nonneg_left (OMAProof_mo_405958.single_integral_mono hk1 β hβ) (Nat.cast_nonneg n)
