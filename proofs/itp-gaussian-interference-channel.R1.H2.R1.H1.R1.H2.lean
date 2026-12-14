import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1

-- Step itp-gaussian-interference-channel.R1.H2.R1.H1.R1.H2
-- Operational converse for strong cross gains.
-- The auxiliary randomization is integrated over the product of two noise laws.
-- Centering removes the cross term without restricting the means of the codebooks.

open MeasureTheory ProbabilityTheory OMA.S_itp_gaussian_interference_channel
open scoped ENNReal NNReal Classical BigOperators
noncomputable section
namespace GaussianIC

abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

abbrev normal (m : V n) (v : ℝ≥0) := Measure.pi (fun i => gaussianReal (m i) v)
abbrev G (n : ℕ) := normal (0 : V n) 1
abbrev J (n : ℕ) := (G n).prod (G n)

def pdf (m : V n) (v : ℝ≥0) (x : V n) := ∏ i, gaussianPDFReal (m i) v (x i)

lemma pdf_meas (m : V n) (v : ℝ≥0) : Measurable (pdf m v) := by
  unfold pdf
  exact Finset.measurable_prod _ (fun i _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply _))

lemma pdf_nn (m : V n) (v : ℝ≥0) (x : V n) : 0 ≤ pdf m v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma normal_dens (m : V n) {v : ℝ≥0} (hv : v ≠ 0) :
    normal m v = volume.withDensity (fun x => ENNReal.ofReal (pdf m v x)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hms : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi hs
  have hInt : Integrable (pdf m v) volume :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun i => gaussianPDFReal (m i) v)
      fun i => integrable_gaussianPDFReal _ _
  rw [withDensity_apply _ hms, ← ofReal_integral_eq_lintegral_ofReal
    hInt.integrableOn (Filter.Eventually.of_forall (pdf_nn _ _)), ← integral_indicator hms]
  have hInd : (Set.univ.pi s).indicator (pdf m v) =
      fun x => ∏ i, (s i).indicator (gaussianPDFReal (m i) v) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi] at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hInd, integral_fintype_prod_volume_eq_prod (fun i => (s i).indicator (gaussianPDFReal (m i) v))]
  simp_rw [integral_indicator (hs _), gaussianReal_apply_eq_integral _ hv]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _

lemma joint_event {E : Set (V n × V n)} (hE : MeasurableSet E) :
    (J n).real E =
    (∫⁻ z : V n, ∫⁻ w : V n, if (z,w) ∈ E then ENNReal.ofReal
      ((∏ i, gaussianPdf1D 1 (z i)) * (∏ i, gaussianPdf1D 1 (w i))) else 0).toReal := by
  have hm := (pdf_meas (0 : V n) 1).ennreal_ofReal
  unfold J G
  rw [Measure.real_def, normal_dens _ one_ne_zero, prod_withDensity hm hm,
    withDensity_apply _ hE, ← lintegral_indicator hE, lintegral_prod (E.indicator (fun a => ENNReal.ofReal (pdf 0 1 a.1) * ENNReal.ofReal (pdf 0 1 a.2)))
      ((((hm.comp measurable_fst).mul (hm.comp measurable_snd)).indicator hE).aemeasurable)]
  congr 1
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro w
  simp only [Set.indicator]
  have he : ∀ z : V n, pdf 0 1 z = ∏ i, gaussianPdf1D 1 (z i) := by
    intro z
    simp [pdf, gaussianPDFReal_def, gaussianPdf1D]
  rw [← he z, ← he w, ENNReal.ofReal_mul (pdf_nn _ _ _)]

/-- Log of the density ratio at one coordinate of the unshifted noise. -/
def score (v x z : ℝ) := Real.log v / 2 + (x + z)^2 / (2 * v) - z^2 / 2

def total (v : ℝ) (x z : V n) := ∑ i, score v (x i) (z i)

lemma change_one {v : ℝ≥0} (hv : v ≠ 0) (x z : ℝ) :
    gaussianPDFReal 0 1 z * Real.exp (-score v x z) = gaussianPDFReal (-x) v z := by
  have h : 0 < (v : ℝ) := by exact_mod_cast (pos_of_ne_zero hv)
  have hp := Real.pi_pos
  have h2 : 0 < 2 * Real.pi := by positivity
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, sub_neg_eq_add]
  rw [Real.sqrt_mul h2.le, mul_inv, ← Real.exp_log (Real.sqrt_pos_of_pos h), Real.log_sqrt h.le,
      ← Real.exp_neg, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  unfold score
  congr 2
  ring

lemma change (x : V n) {v : ℝ≥0} (hv : v ≠ 0) :
    (G n).withDensity (fun z => ENNReal.ofReal (Real.exp (-total v x z))) = normal (-x) v := by
  rw [G, normal_dens _ one_ne_zero, normal_dens _ hv,
    ← withDensity_mul volume (pdf_meas _ _).ennreal_ofReal (by unfold total score; fun_prop)]
  congr 1
  funext z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (pdf_nn _ _ _)]
  simp only [total, ← Finset.sum_neg_distrib,
    Real.exp_sum, pdf, ← Finset.prod_mul_distrib, Pi.neg_apply, Pi.zero_apply, change_one hv]

lemma normal_translate (x : V n) (v : ℝ≥0) :
    MeasurePreserving (fun z => x + z) (normal (-x) v) (normal 0 v) := by
  refine ⟨by fun_prop, ?_⟩
  change Measure.map (fun z i => x i + z i) (Measure.pi fun i => gaussianReal ((-x) i) v) = _
  unfold normal
  rw [Measure.pi_map_pi (f := fun i y => x i + y) (fun i => by fun_prop)]
  simp only [Pi.neg_apply, Pi.zero_apply, gaussianReal_map_const_add, neg_add_cancel]

lemma one_moment (v x : ℝ) :
    Integrable (score v x) (gaussianReal 0 1) ∧
    (∫ z, score v x z ∂gaussianReal 0 1) = Real.log v / 2 + (x^2 + 1) / (2 * v) - 1 / 2 := by
  have hm : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hi := hm.integrable (by norm_num)
  have hs := hm.integrable_sq
  have h0 : (∫ z, z ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have h1 : (∫ z, z^2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), h0] at h
    simpa using h
  have hd : (fun z : ℝ => (x+z)^2) = fun z => (x^2 + 2*x*z) + z^2 := by
    funext; ring
  have hx : Integrable (fun z => (x+z)^2) (gaussianReal 0 1) := by
    rw [hd]
    exact ((integrable_const _).add (hi.const_mul _)).add hs
  constructor
  · exact ((integrable_const _).add (hx.div_const _)).sub (hs.div_const _)
  · unfold score
    rw [integral_sub (f := fun z => Real.log v / 2 + (x+z)^2 / (2*v)) ((integrable_const _).add (hx.div_const _)) (hs.div_const _),
      integral_add (integrable_const _) (hx.div_const _), integral_div, integral_div, integral_div,
      h1, hd, integral_add (f := fun z => x^2 + 2*x*z) ((integrable_const _).add (hi.const_mul _)) hs,
      integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, h0, h1]
    simp

def energy (x : V n) := ∑ i, x i ^ 2

lemma full_moment (v : ℝ) (x : V n) :
    Integrable (fun z => total v x z.1) (J n) ∧
    (∫ z, total v x z.1 ∂J n) =
      n * (Real.log v / 2) + (energy x + n) / (2 * v) - n / 2 := by
  have hi : ∀ i, Integrable (fun z : V n => score v (x i) (z i)) (G n) :=
    fun i => integrable_comp_eval (i := i) (μ := fun _ => gaussianReal 0 1)
      (one_moment v (x i)).1
  have he (i : Fin n) : (∫ z, score v (x i) (z i) ∂G n) =
      Real.log v / 2 + ((x i)^2 + 1) / (2*v) - 1/2 := by
    exact (integral_comp_eval (i := i) (μ := fun _ => gaussianReal 0 1)
      (one_moment v (x i)).1.aestronglyMeasurable).trans (one_moment _ _).2
  have h : Integrable (total v x) (G n) := integrable_finsetSum _ fun i _ => hi i
  refine ⟨(measurePreserving_fst.integrable_comp h.aestronglyMeasurable).mpr h, ?_⟩
  rw [J, integral_fun_fst (total v x)]
  simp only [probReal_univ, one_smul, total]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, energy]
  ring

/-- A likelihood-ratio test against a reference probability. Each decoding
    cell is charged its reference mass, so the charges add up to one. -/
lemma test {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : Ω → ℝ} (hL : Integrable L μ) (hm : Measurable L)
    (hd : μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-L z))) = ν)
    {A : Set Ω} (hA : MeasurableSet A) {M : ℝ} (hM : 0 < M) :
    Real.log M * μ.real A ≤ (∫ z, L z ∂μ) + M * ν.real A := by
  let f := fun z => Real.exp (-L z)
  have hf : Measurable f := hm.neg.exp
  have hn : ∀ z, 0 ≤ f z := fun z => (Real.exp_pos _).le
  have he (B : Set Ω) (hB : MeasurableSet B) :
      (∫⁻ z in B, ENNReal.ofReal (f z) ∂μ) = ν B := by
    rw [← hd, withDensity_apply _ hB]
  have hI : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hn)).mpr ?_⟩
    simpa using (he Set.univ MeasurableSet.univ).trans_lt (measure_lt_top _ _)
  have hev (B : Set Ω) (hB : MeasurableSet B) : ∫ z in B, f z ∂μ = ν.real B := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
        hI.integrableOn.aestronglyMeasurable, he B hB, Measure.real_def]
  have h1 : ∫ z, f z ∂μ = 1 := by simpa using hev Set.univ MeasurableSet.univ
  have hc : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hA
  have hh : (∫ z, Real.log M * A.indicator 1 z - L z + 1 ∂μ) ≤
      (∫ z, f z + M * A.indicator f z ∂μ) := by
    refine integral_mono (((hc.const_mul _).sub hL).add (integrable_const _))
      (hI.add ((hI.indicator hA).const_mul _)) fun z => ?_
    by_cases hz : z ∈ A
    · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
      have h := Real.add_one_le_exp (Real.log M - L z)
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hM] at h
      exact (by simpa only [sub_eq_add_neg] using h : Real.log M - L z + 1 ≤ M * f z).trans
        (le_add_of_nonneg_left (hn z))
    · simp only [Set.indicator_of_notMem hz, mul_zero, zero_sub, add_zero]
      exact Real.add_one_le_exp _
  rw [integral_add (f := fun z => Real.log M * A.indicator 1 z - L z)
    ((hc.const_mul _).sub hL) (integrable_const _), integral_sub (hc.const_mul _) hL,
    integral_const_mul, integral_indicator_one hA, integral_add hI ((hI.indicator hA).const_mul _),
    h1, integral_const_mul, integral_indicator hA, hev A hA] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  linarith

lemma gaussian_test (x : V n) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (V n × V n)} (hA : MeasurableSet A) {M : ℝ} (hM : 0 < M) :
    Real.log M * (1 - (J n).real {z | (x + z.1,z.2) ∉ A}) ≤
      n * (Real.log v / 2) + (energy x + n) / (2 * v) - n / 2 +
      M * ((normal (0 : V n) v).prod (G n)).real A := by
  have ht := (normal_translate x v).prod (MeasurePreserving.id (G n))
  let B := Prod.map (fun z => x + z) (id : V n → V n) ⁻¹' A
  have hb : MeasurableSet B := ht.measurable hA
  have hD : (J n).withDensity (fun z => ENNReal.ofReal (Real.exp (-total v x z.1))) =
      (normal (-x) v).prod (G n) := by
    rw [← change x hv, prod_withDensity_left (by unfold total score; fun_prop)]
  have h := test (full_moment v x).1 (by unfold total score; fun_prop) hD hb hM
  rw [(full_moment v x).2, ht.measureReal_preimage hA.nullMeasurableSet] at h
  change Real.log M * (1 - (J n).real Bᶜ) ≤ _
  rwa [measureReal_compl hb, probReal_univ, sub_sub_cancel]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma sum_cells {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : ι → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (∑ i, ν.real (A i)) ≤ 1 := by
  rw [← measureReal_biUnion_finset (f := A) (s := Finset.univ)
    (fun i _ j _ hij => hd i j hij) (fun i _ => hm i)]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- A one-block converse. The auxiliary noise coordinate allows a randomized
    decoder. The power hypothesis is only an average over the message set. -/
lemma block [Nonempty ι] {P ε : ℝ} (hP : 0 ≤ P) (x : ι → V n)
    (A : ι → Set (V n × V n)) (hm : ∀ i, MeasurableSet (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hp : ∑ i, energy (x i) ≤ (Fintype.card ι : ℝ) * (n * P))
    (he : ∑ i, (J n).real {z | (x i + z.1,z.2) ∉ A i} ≤ (Fintype.card ι : ℝ) * ε) :
    Real.log (Fintype.card ι) * (1 - ε) ≤ n * (Real.log (1 + P) / 2) + 1 := by
  let M : ℝ := Fintype.card ι
  have hM : 0 < M := by unfold M; positivity
  have hl : 0 ≤ Real.log M := Real.log_natCast_nonneg _
  let v : ℝ≥0 := ⟨1 + P, by positivity⟩
  have hv : v ≠ 0 := by unfold v; exact ne_of_gt (show (0 : ℝ) < 1 + P by positivity)
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => gaussian_test (x i) hv (hm i) hM)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hb
  have hc := mul_le_mul_of_nonneg_left (sum_cells ((normal (0 : V n) v).prod (G n)) A hm hd) hM.le
  have hx : ((∑ i, energy (x i)) + M * n) / (2 * (v : ℝ)) ≤ M * n / 2 := by
    change _ / (2 * (1 + P)) ≤ _
    rw [div_le_iff₀ (by positivity)]
    unfold M
    linarith
  apply le_of_mul_le_mul_left _ hM
  have ha := mul_le_mul_of_nonneg_left he hl
  simp only [show (v : ℝ) = 1+P by rfl, M] at hb hx hc ha ⊢
  linarith only [hb,hx,hc,ha]

/-- Degrade an amplified observation by adding independent Gaussian noise. -/
lemma rotate {u v : ℝ} (huv : u^2 + v^2 = 1) :
    MeasurePreserving (fun z : V n × V n => fun i => u * z.1 i + v * z.2 i) (J n) (G n) := by
  let μ := gaussianReal 0 1
  have hf : HasLaw Prod.fst μ (μ.prod μ) := measurePreserving_fst.hasLaw
  have hs : HasLaw Prod.snd μ (μ.prod μ) := measurePreserving_snd.hasLaw
  have huLaw := gaussianReal_const_mul hf u
  have hvLaw := gaussianReal_const_mul hs v
  have hind : IndepFun (fun z : ℝ × ℝ => u * z.1) (fun z => v * z.2) (μ.prod μ) :=
    indepFun_prod (X := fun x : ℝ => u * x) (Y := fun x : ℝ => v * x)
      (by fun_prop) (by fun_prop)
  have h : (μ.prod μ).map ((fun z : ℝ × ℝ => u * z.1) + (fun z => v * z.2)) =
      gaussianReal (u * 0 + v * 0)
        (NNReal.mk (u^2) (sq_nonneg _) * 1 + NNReal.mk (v^2) (sq_nonneg _) * 1) := by
    rw [hind.map_add_eq_map_conv_map₀ huLaw.aemeasurable hvLaw.aemeasurable,
      huLaw.map_eq, hvLaw.map_eq, gaussianReal_conv_gaussianReal]
  have hv : NNReal.mk (u^2) (sq_nonneg _) + NNReal.mk (v^2) (sq_nonneg _) = 1 :=
    NNReal.eq huv
  simp only [mul_zero, zero_add, mul_one, hv] at h
  let f : ℝ × ℝ → ℝ := fun z => u * z.1 + v * z.2
  have h' : (μ.prod μ).map f = μ := h
  have hp : MeasurePreserving (fun z : Fin n → ℝ × ℝ => fun i => f (z i))
      (Measure.pi fun _ => μ.prod μ) (G n) := by
    refine ⟨by unfold f; fun_prop, ?_⟩
    rw [Measure.pi_map_pi (f := fun _ => f) (fun _ => by unfold f; fun_prop)]
    simp only [h']
    rfl
  exact hp.comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => μ) (fun _ => μ)).symm

def center (X : ι → V n) : V n := fun k => (∑ i, X i k) / Fintype.card ι

def signal (a : ℝ) (x y : V n) : V n := fun k => x k + a * y k

lemma center_sum [Nonempty ι] (X : ι → V n) (k : Fin n) :
    ∑ i, (X i k - center X k) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold center
  rw [mul_div_cancel₀ _ (by positivity), sub_self]

lemma centered_power [Nonempty ι] (X : ι → V n) (a : ℝ) (y : V n) :
    ∑ i, energy (signal a (X i) y - center X) ≤
      ∑ i, (energy (X i) + a^2 * energy y) := by
  simp only [energy, signal, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => (X i k)^2 + a^2 * (y k)^2)]
  refine Finset.sum_le_sum fun k _ => ?_
  have hz := center_sum X k
  calc
    _ = ∑ i, ((X i k)^2 + a^2 * (y k)^2 +
        (2 * a * y k - 2 * center X k) * (X i k - center X k) - (center X k)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma power_pair [Nonempty ι] {P Q : ℝ} (X : ι → V n) (Y : κ → V n) (a : ℝ)
    (hx : ∀ i, energy (X i) ≤ n * P) (hy : ∀ j, energy (Y j) ≤ n * Q) :
    ∑ k : ι × κ, energy (signal a (X k.1) (Y k.2) - center X) ≤
      (Fintype.card (ι × κ) : ℝ) * (n * (P + a^2 * Q)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ ∑ _j : κ, ∑ _i : ι, (n * P + a^2 * (n * Q)) := by
      refine Finset.sum_le_sum fun j _ => (centered_power X a (Y j)).trans ?_
      exact Finset.sum_le_sum fun i _ =>
        add_le_add (hx i) (mul_le_mul_of_nonneg_left (hy j) (sq_nonneg a))
    _ = _ := by simp; ring

def err {ι : Type} (D : V n → ι) (s : V n) (i : ι) : Set (V n) :=
  {z | D (s + z) ≠ i}

omit [Fintype ι] in
lemma err_meas [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {D : V n → ι} (hd : Measurable D) (s : V n) (i : ι) : MeasurableSet (err D s i) :=
  ((hd.comp (measurable_const.add measurable_id)) (measurableSet_singleton i)).compl

/-- Grant the receiver the interfering message and fix one good column. -/
lemma individual [Nonempty ι] [Nonempty κ] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P ε : ℝ} (hP : 0 ≤ P) (X : ι → V n) (Y : κ → V n) (a : ℝ) (D : V n → ι)
    (hd : Measurable D) (hx : ∀ i, energy (X i) ≤ n * P)
    (he : ∑ i, ∑ j, (G n).real (err D (signal a (X i) (Y j)) i) ≤
      (Fintype.card ι : ℝ) * Fintype.card κ * ε) :
    Real.log (Fintype.card ι) * (1-ε) ≤ n * (Real.log (1+P) / 2) + 1 := by
  have hex : ∃ j, ∑ i, (G n).real (err D (signal a (X i) (Y j)) i) ≤ (Fintype.card ι : ℝ) * ε := by
    by_contra! h
    rw [Finset.sum_comm] at he
    have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun j _ => h j)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨j,hj⟩ := hex
  let d := fun z : V n × V n => D (signal a z.1 (Y j))
  have hd' : Measurable d := hd.comp (by unfold signal; fun_prop)
  refine block hP X (fun i => d ⁻¹' {i}) (fun i => hd' (measurableSet_singleton _))
    (fun i k hik => Set.disjoint_left.mpr fun z hi hk => hik ((show d z = i from hi).symm.trans hk))
    ?_ ?_
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hj
    rw [← (measurePreserving_fst (ν := G n)).measureReal_preimage (err_meas hd _ _).nullMeasurableSet]
    refine measureReal_mono ?_
    intro z hz
    change D (signal a (X i + z.1) (Y j)) ≠ i at hz
    change D (signal a (X i) (Y j) + z.1) ≠ i
    rwa [show signal a (X i) (Y j) + z.1 = signal a (X i + z.1) (Y j) by ext; simp [signal]; ring]

/-- If the first receiver is correct, its observation also permits simulation of
    the second receiver. This residual has unit variance including at gain one. -/
def simulate (a b t : ℝ) (x y w : V n) : V n :=
  fun k => b * x k + a⁻¹ * (y k - x k) + t * w k

lemma simulate_ok {a : ℝ} (ha : 1 ≤ a) (b t : ℝ) (x y z w : V n) :
    simulate a b t x (signal a x y + z) w =
      signal b y x + (fun k => a⁻¹ * z k + t * w k) := by
  have h : a ≠ 0 := by linarith
  ext k
  simp only [simulate, Pi.add_apply, signal]
  field_simp
  ring

lemma pair_bound [Nonempty ι] [Nonempty κ] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {P Q ε a : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (ha : 1 ≤ a) (b : ℝ) (X : ι → V n) (Y : κ → V n) (D : V n → ι) (E : V n → κ)
    (hd : Measurable D) (he : Measurable E)
    (hx : ∀ i, energy (X i) ≤ n * P) (hy : ∀ j, energy (Y j) ≤ n * Q)
    (h1 : ∑ i, ∑ j, (G n).real (err D (signal a (X i) (Y j)) i) ≤
      (Fintype.card ι : ℝ) * Fintype.card κ * ε)
    (h2 : ∑ j, ∑ i, (G n).real (err E (signal b (Y j) (X i)) j) ≤
      (Fintype.card κ : ℝ) * Fintype.card ι * ε) :
    (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) * (1-2*ε) ≤
      n * (Real.log (1+P+a^2*Q) / 2) + 1 := by
  let t := Real.sqrt (1 - (a⁻¹)^2)
  have hpos : 0 < a := by linarith
  have hp : 0 ≤ 1 - (a⁻¹)^2 := by
    have h : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    nlinarith [inv_pos.mpr hpos]
  have hr := rotate (n := n) (u := a⁻¹) (v := t) (by unfold t; rw [Real.sq_sqrt hp]; ring)
  let obs := fun z : V n × V n => z.1 + center X
  let A := fun k : ι × κ => {z : V n × V n |
    D (obs z) = k.1 ∧ E (simulate a b t (X k.1) (obs z) z.2) = k.2}
  have hm (k : ι × κ) : MeasurableSet (A k) := by
    exact ((hd.comp (show Measurable obs by unfold obs; fun_prop)) (measurableSet_singleton k.1)).inter
      ((he.comp (show Measurable (fun z : V n × V n =>
        simulate a b t (X k.1) (obs z) z.2) by unfold simulate obs; fun_prop)) (measurableSet_singleton k.2))
  have hdis (i j : ι × κ) (hne : i ≠ j) : Disjoint (A i) (A j) := by
    refine Set.disjoint_left.mpr fun z hi hj => hne ?_
    have eq : i.1 = j.1 := hi.1.symm.trans hj.1
    refine Prod.ext eq ?_
    have hl := hi.2
    rw [eq] at hl
    exact hl.symm.trans hj.2
  have herr (i : ι) (j : κ) :
      (J n).real {z | (signal a (X i) (Y j) - center X + z.1,z.2) ∉ A (i,j)} ≤
      (G n).real (err D (signal a (X i) (Y j)) i) +
      (G n).real (err E (signal b (Y j) (X i)) j) := by
    rw [← (measurePreserving_fst (ν := G n)).measureReal_preimage (err_meas hd _ _).nullMeasurableSet,
        ← hr.measureReal_preimage (err_meas he _ _).nullMeasurableSet]
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro z hz
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, err, Set.mem_ofPred_eq, not_or, ne_eq, not_not] at h
    apply hz
    have ho : obs (signal a (X i) (Y j) - center X + z.1, z.2) = signal a (X i) (Y j) + z.1 := by
      simp only [obs]; abel
    simp only [A, Set.mem_ofPred_eq, ho, simulate_ok ha]
    exact h
  have hpow := power_pair X Y a hx hy
  have h := block (ε := 2*ε) (show 0 ≤ P + a^2*Q by positivity)
    (fun k : ι × κ => signal a (X k.1) (Y k.2) - center X) A hm hdis hpow
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ← add_assoc] at h
  apply h
  rw [Fintype.sum_prod_type]
  apply le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => herr i j)))
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm] at h2
  linarith only [h1, h2]

abbrev count (n : ℕ) (r : ℝ) := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))

lemma count_pos (n : ℕ) (r : ℝ) : 0 < count n r := Nat.le_max_left _ _

lemma rounding (n : ℕ) (r : ℝ) :
    n * r * Real.log 2 - Real.log 2 ≤ Real.log (Fintype.card (Fin (count n r))) := by
  have h₁ : (1 : ℝ) ≤ count n r := by exact_mod_cast count_pos n r
  have h₂ : ((Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))) : ℝ) ≤ count n r := by
    exact_mod_cast Nat.le_max_right 1 _
  have h₃ : (2 : ℝ) ^ ((n : ℝ) * r) ≤ 2 * count n r := by
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * r))]
  have h := Real.log_le_log (by positivity) h₃
  rw [Real.log_rpow (by norm_num), Real.log_mul (by norm_num) (by linarith)] at h
  rw [Fintype.card_fin]
  linarith

def finiteBound (n : ℕ) (ε r c : ℝ) : Prop :=
  (n * r * Real.log 2 - 2 * Real.log 2) * (1-2*ε) ≤ n * (Real.log c / 2) + 1

lemma one_round {ε r c : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (h : Real.log (Fintype.card (Fin (count n r))) * (1-ε) ≤ n * (Real.log c / 2) + 1) :
    finiteBound n ε r c := by
  refine (mul_le_mul_of_nonneg_right (show n*r*Real.log 2 - 2*Real.log 2 ≤
    Real.log (Fintype.card (Fin (count n r))) by
      linarith [rounding n r, Real.log_pos (show (1:ℝ) < 2 by norm_num)])
    (show 0 ≤ 1 - 2*ε by linarith)).trans ?_
  exact (mul_le_mul_of_nonneg_left (by linarith : 1-2*ε ≤ 1-ε)
    (Real.log_natCast_nonneg _)).trans h

lemma both_round {ε r s c : ℝ} (he' : ε < 1/2)
    (h : (Real.log (Fintype.card (Fin (count n r))) +
      Real.log (Fintype.card (Fin (count n s)))) * (1-2*ε) ≤ n * (Real.log c / 2) + 1) :
    finiteBound n ε (r+s) c := by
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [rounding n r, rounding n s])
    (by linarith)) h

lemma asymptotic {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ N : ℕ, ∀ n ≥ N, finiteBound n ε r c) :
    r ≤ 1/2 * log2 c := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn (ε : ℝ) (he : 0 < ε) (he' : ε < 1/2) :
      r * Real.log 2 * (1-2*ε) ≤ Real.log c / 2 := by
    obtain ⟨N, hN⟩ := h ε he he'
    by_contra! hbad
    have hd := sub_pos.mpr hbad
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 + 2 * Real.log 2 * (1 - 2*ε)) /
      (r * Real.log 2 * (1-2*ε) - Real.log c / 2))
    have hbig := (div_lt_iff₀ hd).mp (hk.trans_le
      (show (k : ℝ) ≤ (↑(max k N) : ℝ) by exact_mod_cast le_max_left _ _))
    have hb := hN (max k N) (le_max_right _ _)
    unfold finiteBound at hb
    linarith only [hb, hbig]
  have hfin : r * Real.log 2 ≤ Real.log c / 2 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hp : 0 < 2 * r * Real.log 2 + 1 := by positivity
    let ε := min (1/4 : ℝ) (δ / (2 * r * Real.log 2 + 1))
    have he : 0 < ε := lt_min (by norm_num) (div_pos hδ hp)
    have he' : ε < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
    have hsmall : ε * (2 * r * Real.log 2 + 1) ≤ δ := (le_div_iff₀ hp).mp (min_le_right _ _)
    linarith only [hn ε he he', he, hsmall]
  unfold log2
  rw [← mul_div_assoc, le_div_iff₀ h2]
  linarith

def bad (D : V n → ι) (E : V n → κ) (x y : V n) (i : ι) (j : κ) : Set (V n × V n) :=
  (Prod.fst ⁻¹' err D x i) ∪ (Prod.snd ⁻¹' err E y j)

lemma marginals [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {a b ε : ℝ} (X : ι → V n) (Y : κ → V n) (D : V n → ι) (E : V n → κ)
    (hd : Measurable D) (he : Measurable E)
    (h : (∑ i, ∑ j, (J n).real (bad D E (signal a (X i) (Y j)) (signal b (Y j) (X i)) i j)) ≤
      (Fintype.card ι : ℝ) * Fintype.card κ * ε) :
    (∑ i, ∑ j, (G n).real (err D (signal a (X i) (Y j)) i) ≤
      (Fintype.card ι : ℝ) * Fintype.card κ * ε) ∧
    (∑ j, ∑ i, (G n).real (err E (signal b (Y j) (X i)) j) ≤
      (Fintype.card κ : ℝ) * Fintype.card ι * ε) := by
  constructor
  · refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) h
    rw [← (measurePreserving_fst (ν := G n)).measureReal_preimage (err_meas hd _ _).nullMeasurableSet]
    exact measureReal_mono Set.subset_union_left
  · rw [Finset.sum_comm, mul_comm (Fintype.card κ : ℝ)]
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) h
    rw [← (measurePreserving_snd (μ := G n)).measureReal_preimage (err_meas he _ _).nullMeasurableSet]
    exact measureReal_mono Set.subset_union_right

set_option maxHeartbeats 800000 in
lemma operational {a b P Q r s : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (h : InGaussianICAchievable a b P Q r s) (ε : ℝ) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ N : ℕ, ∀ n ≥ N,
      finiteBound n ε r (1+P) ∧ finiteBound n ε s (1+Q) ∧
      (1 ≤ a → finiteBound n ε (r+s) (1+P+a^2*Q)) ∧
      (1 ≤ b → finiteBound n ε (r+s) (1+Q+b^2*P)) := by
  obtain ⟨N,hN⟩ := h.2.2 ε he
  refine ⟨N, fun n hn => ?_⟩
  have : NeZero (count n r) := ⟨(count_pos n r).ne'⟩
  have : NeZero (count n s) := ⟨(count_pos n s).ne'⟩
  obtain ⟨X,Y,D,E,hd,heD,hx,hy,herr⟩ := hN n hn
  let I := Fin (count n r)
  let K := Fin (count n s)
  have hpos : 0 < ((((count n r) * (count n s) : ℕ)) : ℝ) :=
    by exact_mod_cast Nat.mul_pos (count_pos n r) (count_pos n s)
  have hb : ∑ i : I, ∑ j : K, (J n).real
      (bad D E (signal a (X i) (Y j)) (signal b (Y j) (X i)) i j) ≤
      (Fintype.card I : ℝ) * Fintype.card K * ε := by
    dsimp only [I,K]
    rw [Fintype.card_fin, Fintype.card_fin, ← Nat.cast_mul, mul_comm _ ε, ← div_le_iff₀ hpos, div_eq_inv_mul]
    simp only [one_div] at herr
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hpos.le)) herr
    have hm : MeasurableSet (bad D E (signal a (X i) (Y j)) (signal b (Y j) (X i)) i j) :=
      (measurable_fst (err_meas hd _ _)).union (measurable_snd (err_meas heD _ _))
    rw [joint_event hm]
    have hv : signal b (Y j) (X i) = fun k => b * X i k + Y j k := by
      ext k
      exact add_comm _ _
    rw [hv]
    apply le_of_eq
    apply congrArg ENNReal.toReal
    refine lintegral_congr fun z => lintegral_congr fun w => ?_
    split <;> split
    · rfl
    · rename_i hyes hno
      exact (hno hyes).elim
    · rename_i hno hyes
      exact (hno hyes).elim
    · rfl
  obtain ⟨h1,h2⟩ := marginals (a := a) (b := b) (ε := ε)
    (X : I → V n) (Y : K → V n) D E hd heD hb
  refine ⟨one_round he he' (individual (ι := I) (κ := K) hp.le X Y a D hd hx h1),
    one_round he he' (individual (ι := K) (κ := I) hq.le Y X b E heD hy h2), ?_, ?_⟩
  · intro ha
    exact both_round he' (pair_bound (ι := I) (κ := K) hp.le hq.le ha b X Y D E hd heD hx hy h1 h2)
  · intro hb'
    rw [add_comm r s]
    exact both_round he' (pair_bound (ι := K) (κ := I) hq.le hp.le hb' a Y X E D heD hd hy hx h2 h1)

/-- Single-user bounds and the two conditional sum bounds. No assumption
    at all is needed on the opposite cross gain. -/
theorem converse {a b P Q r s : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (h : InGaussianICAchievable a b P Q r s) :
    0 ≤ r ∧ 0 ≤ s ∧
    r ≤ 1/2 * log2 (1+P) ∧ s ≤ 1/2 * log2 (1+Q) ∧
    (1 ≤ a → r+s ≤ 1/2 * log2 (1+P+a^2*Q)) ∧
    (1 ≤ b → r+s ≤ 1/2 * log2 (1+Q+b^2*P)) := by
  have ho := operational hp hq h
  refine ⟨h.1, h.2.1, asymptotic h.1 ?_, asymptotic h.2.1 ?_,
    fun ha => asymptotic (add_nonneg h.1 h.2.1) ?_,
    fun hb => asymptotic (add_nonneg h.1 h.2.1) ?_⟩
  · intro ε he he'
    obtain ⟨N,hN⟩ := ho ε he he'
    exact ⟨N, fun n hn => (hN n hn).1⟩
  · intro ε he he'
    obtain ⟨N,hN⟩ := ho ε he he'
    exact ⟨N, fun n hn => (hN n hn).2.1⟩
  · intro ε he he'
    obtain ⟨N,hN⟩ := ho ε he he'
    exact ⟨N, fun n hn => (hN n hn).2.2.1 ha⟩
  · intro ε he he'
    obtain ⟨N,hN⟩ := ho ε he he'
    exact ⟨N, fun n hn => (hN n hn).2.2.2 hb⟩

end GaussianIC
end

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1.H2 := by
  intro a b P Q r s _ _ hp hq h
  exact GaussianIC.converse hp hq h
