import OMAStatements.S_mo_162235

namespace OMA.P_mo_162235

open MeasureTheory Set Filter Topology
open OMA.S_mo_162235

noncomputable section

-- Positive centers s i go to infinity and t j approach zero.
-- On the diagonal s i * t i is small. On the adjacent diagonal
-- s i * t (i - 1) compensates exactly for the ratio of the two weights.
def c (i : ℕ) : ℝ := ((i : ℝ) + 1)^2
def d (i : ℕ) : ℝ := 2 * i + 1
def r (i : ℕ) : ℝ := Real.exp (-2 * i - 2)
def s (i : ℕ) : ℝ := d i * Real.exp ((i : ℝ)^2)
def t (i : ℕ) : ℝ := Real.exp (-c i)

lemma c_sub (i : ℕ) : c i - (i : ℝ)^2 = d i := by
  unfold c d
  ring

lemma c_sep {i j : ℕ} (h : i < j) : (i : ℝ) + j + 2 ≤ c j - c i := by
  have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ j - i by linarith)
    (show 0 ≤ (i : ℝ) + j + 2 by positivity)
  unfold c
  nlinarith only [hm]

lemma r_le_one (i : ℕ) : r i ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have : (0 : ℝ) ≤ i := by positivity
  linarith

lemma r_pos (i : ℕ) : 0 < r i := Real.exp_pos _

lemma s_pos (i : ℕ) : 0 < s i := by unfold s d; positivity
lemma t_pos (i : ℕ) : 0 < t i := Real.exp_pos _

lemma s_separated {i j : ℕ} (h : i < j) : s i * (1 + r i) < s j := by
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have hi : (0 : ℝ) ≤ i := by positivity
  have hj : (0 : ℝ) ≤ j := by positivity
  have hsq : (i : ℝ)^2 + 1 ≤ (j : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - i - 1 by linarith) (show 0 ≤ (j : ℝ) + i by positivity)]
  have he : 2 * Real.exp ((i : ℝ)^2) ≤ Real.exp ((j : ℝ)^2) := by
    calc
      _ ≤ Real.exp 1 * Real.exp ((i : ℝ)^2) := by
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp ((i : ℝ)^2 + 1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hsq
  calc
    _ ≤ s i * 2 := by nlinarith [mul_nonneg (s_pos i).le (sub_nonneg.mpr (r_le_one i))]
    _ = d i * (2 * Real.exp ((i : ℝ)^2)) := by unfold s; ring
    _ < d j * Real.exp ((j : ℝ)^2) := by
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (by unfold d; linarith) he (by unfold d; positivity) (Real.exp_pos _)

lemma t_separated {i j : ℕ} (h : i < j) : t j * (1 + r j) < t i := by
  have hc := c_sep h
  have he : Real.exp 1 * Real.exp (-c j) < Real.exp (-c i) := by
    rw [← Real.exp_add, Real.exp_lt_exp]
    have hi : (0 : ℝ) ≤ i := by positivity
    have hj : (0 : ℝ) ≤ j := by positivity
    linarith
  calc
    _ ≤ t j * 2 := by nlinarith [mul_nonneg (t_pos j).le (sub_nonneg.mpr (r_le_one j))]
    _ ≤ Real.exp 1 * Real.exp (-c j) := by
      rw [mul_comm]
      unfold t
      gcongr
      linarith [Real.add_one_le_exp (1 : ℝ)]
    _ < _ := he

structure Boxes where
  left : ℕ → ℝ
  right : ℕ → ℝ
  pos : ∀ i, 0 < left i
  lt : ∀ i, left i < right i
  disj : Pairwise (fun i j => Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j)))

def sBoxes : Boxes where
  left := s
  right i := s i * (1 + r i)
  pos := s_pos
  lt i := by nlinarith [mul_pos (s_pos i) (r_pos i)]
  disj i j hij := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2) ((s_separated h).trans hy.1)
    · exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hy.2) ((s_separated h).trans hx.1)

def tBoxes : Boxes where
  left := t
  right i := t i * (1 + r i)
  pos := t_pos
  lt i := by nlinarith [mul_pos (t_pos i) (r_pos i)]
  disj i j hij := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hy.2) ((t_separated h).trans hx.1)
    · exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2) ((t_separated h).trans hy.1)

def Boxes.cell (B : Boxes) (i : ℕ) : Set ℝ := Ioc (B.left i) (B.right i)

def scale (i j : ℕ) : ℝ := Real.exp (-((i : ℝ) + j) / 2)

def model (i j : ℕ) : ℝ := if i = j ∨ i = j + 1 then 1 else 0

def weight (i j : ℕ) (x y : ℝ) : ℝ := Real.exp (c i - c j - x * y)

lemma st_eq (i j : ℕ) : s i * t j = d i * Real.exp ((i : ℝ)^2 - c j) := by
  unfold s t
  rw [mul_assoc, ← Real.exp_add]
  rfl

-- The errors on all cells have a summable product bound.
lemma weight_estimate {i j : ℕ} {x y : ℝ}
    (hx : x ∈ sBoxes.cell i) (hy : y ∈ tBoxes.cell j) :
    |weight i j x y - model i j| ≤ 8 * scale i j := by
  have hx' : s i < x ∧ x ≤ s i * (1 + r i) := hx
  have hy' : t j < y ∧ y ≤ t j * (1 + r j) := hy
  have hxp := (s_pos i).trans hx'.1
  have hyp := (t_pos j).trans hy'.1
  have hlow : s i * t j ≤ x * y :=
    mul_le_mul hx'.1.le hy'.1.le (t_pos j).le hxp.le
  have hhigh : x * y ≤ s i * t j * ((1 + r i) * (1 + r j)) := by
    rw [← mul_mul_mul_comm]
    exact mul_le_mul hx'.2 hy'.2 hyp.le (hxp.le.trans hx'.2)
  have hdi : 0 < d i := by unfold d; positivity
  have hii : (0 : ℝ) ≤ i := by positivity
  have hjj : (0 : ℝ) ≤ j := by positivity
  have hb : d i ≤ 2 * Real.exp i := by
    unfold d
    linarith [Real.add_one_le_exp (i : ℝ)]
  have hsmall : d i * Real.exp (-2 * i) ≤ 2 * Real.exp (-(i : ℝ)) := by
    calc
      _ ≤ (2 * Real.exp i) * Real.exp (-2 * i) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  by_cases he : i = j
  · subst j
    have hst : s i * t i = d i * Real.exp (-d i) := by rw [st_eq]; congr 2; linarith [c_sub i]
    have hxy : x * y ≤ 8 * Real.exp (-(i : ℝ)) := calc
      _ ≤ s i * t i * ((1 + r i) * (1 + r i)) := hhigh
      _ ≤ (d i * Real.exp (-2 * i)) * 4 := by
        rw [hst]
        have hr : 1 + r i ≤ 2 := by linarith [r_le_one i]
        have hr0 : 0 ≤ 1 + r i := by linarith [r_pos i]
        have hprod := mul_le_mul hr hr hr0 (by norm_num : (0 : ℝ) ≤ 2)
        have hexp : Real.exp (-d i) ≤ Real.exp (-2 * i) := by
          apply Real.exp_le_exp.mpr
          unfold d
          linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hdi.le) (by norm_num at hprod ⊢; exact hprod)
          (mul_nonneg hr0 hr0) (mul_nonneg hdi.le (Real.exp_pos _).le)
      _ ≤ _ := by linarith
    have hE : Real.exp (-(x * y)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hxp.le hyp.le))
    have he2 : 1 - Real.exp (-(x * y)) ≤ x * y := by
      linarith [Real.add_one_le_exp (-(x * y))]
    have hs : scale i i = Real.exp (-(i : ℝ)) := by unfold scale; congr 1; ring
    simpa [model, weight, hs, abs_of_nonpos (sub_nonpos.mpr hE)] using
      (show |Real.exp (-(x * y)) - 1| ≤ 8 * Real.exp (-(i : ℝ)) by
        rw [abs_of_nonpos (sub_nonpos.mpr hE)]
        linarith)
  · by_cases hn : i = j + 1
    · have hcast : (i : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hn
      have hc : c j = (i : ℝ)^2 := by unfold c; rw [hcast]
      have hst : s i * t j = d i := by rw [st_eq, hc, sub_self, Real.exp_zero, mul_one]
      have hr (k : ℕ) (hk : (i : ℝ) ≤ (k : ℝ) + 1) :
          r k ≤ Real.exp (-2 * i) := Real.exp_le_exp.mpr (by linarith)
      have hri := hr i (by linarith)
      have hrj := hr j (by linarith)
      have hrr : (1 + r i) * (1 + r j) ≤ 1 + 3 * Real.exp (-2 * i) := by
        have hm : r i * r j ≤ r i * 1 := mul_le_mul_of_nonneg_left (r_le_one j) (r_pos i).le
        nlinarith only [hm, hri, hrj]
      have hdelta : x * y - d i ≤ 6 * Real.exp (-(i : ℝ)) := by
        rw [hst] at hhigh
        have hh := mul_le_mul_of_nonneg_left hrr hdi.le
        linarith [hsmall]
      have hnon : 0 ≤ x * y - d i := by rw [hst] at hlow; linarith
      have hex : c i - c j - x * y = -(x * y - d i) := by rw [hc]; linarith [c_sub i]
      have hE : Real.exp (-(x * y - d i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hscale : Real.exp (-(i : ℝ)) ≤ scale i j := Real.exp_le_exp.mpr (by linarith)
      rw [weight, model, if_pos (Or.inr hn), hex, abs_of_nonpos (sub_nonpos.mpr hE)]
      linarith [Real.add_one_le_exp (-(x * y - d i)), Real.exp_pos (-(i : ℝ))]
    · have hk : c i - c j - x * y ≤ -((i : ℝ) + j) / 2 := by
        rcases lt_or_gt_of_ne he with hij | hij
        · linarith [c_sep hij, mul_pos hxp hyp]
        · have hj' : j + 1 < i := by omega
          have hcast : (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
            have hi : 1 ≤ i := by omega
            rw [Nat.cast_sub hi]; push_cast; ring
          have hm : (i : ℝ)^2 - c j ≥ (i : ℝ) + j := by
            have hl := c_sep (show j < i - 1 by omega)
            have hc : c (i - 1) = (i : ℝ)^2 := by unfold c; rw [← hcast]
            rw [hc] at hl
            linarith
          have hmult := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((i : ℝ)^2 - c j)) hdi.le
          rw [st_eq] at hlow
          have hp : (i : ℝ)^2 - c j ≤ d i * ((i : ℝ)^2 - c j) - ((i : ℝ)^2 - c j) := by
            have h2 : 2 ≤ d i := by
              have hi : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
              unfold d
              linarith
            nlinarith only [mul_nonneg (show 0 ≤ d i - 2 by linarith)
              (show 0 ≤ (i : ℝ)^2 - c j by linarith)]
          linarith [c_sub i]
      rw [weight, model, if_neg (not_or.mpr ⟨he, hn⟩), sub_zero, abs_of_pos (Real.exp_pos _)]
      have ht : Real.exp (c i - c j - x * y) ≤ scale i j := Real.exp_le_exp.mpr hk
      have hscale : 0 < scale i j := Real.exp_pos _
      linarith

namespace Boxes

variable (B : Boxes)

def support : Set ℝ := ⋃ i, B.cell i

lemma cell_measurable (i : ℕ) : MeasurableSet (B.cell i) := measurableSet_Ioc

lemma support_measurable : MeasurableSet B.support :=
  MeasurableSet.iUnion B.cell_measurable

def index (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ i, x ∈ B.cell i then Nat.find h else 0

lemma index_on {x : ℝ} {i : ℕ} (h : x ∈ B.cell i) : B.index x = i := by
  classical
  unfold index
  rw [dif_pos ⟨i, h⟩]
  by_contra hn
  have hf := Nat.find_spec (p := fun j => x ∈ B.cell j) ⟨i, h⟩
  exact Set.disjoint_left.mp (B.disj hn) hf h

lemma index_mem {x : ℝ} (h : x ∈ B.support) : x ∈ B.cell (B.index x) := by
  classical
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  rwa [B.index_on hi]

lemma index_off {x : ℝ} (h : x ∉ B.support) : B.index x = 0 := by
  classical
  exact dif_neg (fun hi => h (Set.mem_iUnion.mpr hi))

lemma index_measurable : Measurable B.index := by
  classical
  apply measurable_to_countable
  intro a
  generalize B.index a = i
  have he : B.index ⁻¹' {i} = B.cell i ∪ (if i = 0 then B.supportᶜ else ∅) := by
    ext x
    by_cases h : x ∈ B.support
    · have hcell := B.index_mem h
      constructor
      · intro hx
        have hx' : B.index x = i := hx
        exact Or.inl (hx' ▸ hcell)
      · rintro (hx | hx)
        · exact B.index_on hx
        · split at hx
          · exact False.elim (hx h)
          · exact False.elim hx
    · have hcell : x ∉ B.cell i := fun hx => h (Set.mem_iUnion.mpr ⟨i, hx⟩)
      simp [B.index_off h, hcell, h, eq_comm]
  rw [he]
  apply (B.cell_measurable i).union
  split
  · exact B.support_measurable.compl
  · exact MeasurableSet.empty

def height (i : ℕ) : NNReal :=
  ⟨(B.right i - B.left i)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr (B.lt i).le)⟩

def density : ℝ → NNReal := B.support.indicator (fun x => B.height (B.index x))

lemma density_measurable : Measurable B.density :=
  ((measurable_of_countable B.height).comp B.index_measurable).indicator B.support_measurable

def block (i : ℕ) : Measure ℝ :=
  (B.height i : ENNReal) • volume.restrict (B.cell i)

def mass : Measure ℝ := Measure.sum B.block

instance block_probability (i : ℕ) : IsProbabilityMeasure (B.block i) where
  measure_univ := by
    rw [block, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    change (B.height i : ENNReal) * volume (Ioc (B.left i) (B.right i)) = 1
    rw [Real.volume_Ioc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p := (B.height i : ℝ)) (B.height i).2]
    change ENNReal.ofReal ((B.right i - B.left i)⁻¹ * (B.right i - B.left i)) = 1
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr (B.lt i).ne'), ENNReal.ofReal_one]

instance mass_sfinite : SFinite B.mass := by unfold mass; infer_instance

lemma ae_block_cell (i : ℕ) : ∀ᵐ x ∂B.block i, x ∈ B.cell i := by
  rw [ae_iff]
  change ((B.height i : ENNReal) • volume.restrict (B.cell i)) _ = 0
  rw [Measure.smul_apply, smul_eq_mul, ae_iff.mp (ae_restrict_mem (B.cell_measurable i)), mul_zero]

lemma ae_mass_support : ∀ᵐ x ∂B.mass, x ∈ B.support := by
  apply Measure.ae_sum_iff.mpr
  intro i
  filter_upwards [B.ae_block_cell i] with x hx
  exact Set.mem_iUnion.mpr ⟨i, hx⟩

lemma mass_cell (i : ℕ) : B.mass (B.cell i) = 1 := by
  rw [mass, Measure.sum_apply (B.block) (B.cell_measurable i), tsum_eq_single i]
  · have h : B.block i (B.cell i)ᶜ = 0 := ae_iff.mp (B.ae_block_cell i)
    have h' := measure_add_measure_compl (μ := B.block i) (B.cell_measurable i)
    rw [h, add_zero, measure_univ] at h'
    exact h'
  · intro j hj
    have h : ∀ᵐ x ∂B.block j, x ∉ B.cell i := by
      filter_upwards [B.ae_block_cell j] with x hx
      exact fun h => Set.disjoint_left.mp (B.disj hj) hx h
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using h

lemma mass_eq_density : B.mass = volume.withDensity (fun x => (B.density x : ENNReal)) := by
  classical
  let f (i : ℕ) : ℝ → ENNReal := (B.cell i).indicator (fun _ => (B.height i : ENNReal))
  have hm (i : ℕ) : Measurable (f i) := measurable_const.indicator (B.cell_measurable i)
  have he : (fun x => (B.density x : ENNReal)) = ∑' i, f i := by
    funext x
    have hsum : Summable f := by
      refine ⟨fun x => ∑' i, f i x, ?_⟩
      apply tendsto_pi_nhds.mpr
      intro x
      simpa only [HasSum, Finset.sum_apply] using (ENNReal.summable (f := fun i => f i x)).hasSum
    rw [tsum_apply hsum]
    by_cases h : x ∈ B.support
    · have hc := B.index_mem h
      rw [tsum_eq_single (B.index x)]
      · simp [f, density, h, hc]
      · intro j hj
        exact Set.indicator_of_notMem (fun hjx => hj (B.index_on hjx).symm) _
    · have hcell (i : ℕ) : x ∉ B.cell i := fun hx => h (Set.mem_iUnion.mpr ⟨i, hx⟩)
      simp [density, h, f, hcell]
  rw [he, withDensity_tsum hm]
  unfold mass
  congr with i
  rw [show f i = (B.cell i).indicator (fun _ => (B.height i : ENNReal)) from rfl,
    withDensity_indicator (B.cell_measurable i), withDensity_const, block]

def original (a : ℕ → ℂ) (x : ℝ) : ℂ := B.density x • a (B.index x)

lemma original_off (a : ℕ → ℂ) {x : ℝ} (hx : x ≤ 0) : B.original a x = 0 := by
  have hn : x ∉ B.support := by
    intro hm
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
    exact (not_lt_of_ge hx) ((B.pos i).trans hi.1)
  simp [original, density, hn]

lemma lift_integrable {h : ℝ → ℂ} (hh : Integrable h B.mass) :
    Integrable (fun x => B.density x • h x) := by
  rw [B.mass_eq_density] at hh
  exact (integrable_withDensity_iff_integrable_smul B.density_measurable).mp hh

lemma lift_integral (h : ℝ → ℂ) :
    ∫ x, B.density x • h x = ∫ x, h x ∂B.mass := by
  rw [B.mass_eq_density, integral_withDensity_eq_integral_smul B.density_measurable]

def decay (x : ℝ) : ℝ := Real.exp (-(B.index x : ℝ) / 2)

lemma decay_measurable : Measurable B.decay :=
  (measurable_of_countable (fun i : ℕ => Real.exp (-(i : ℝ) / 2))).comp B.index_measurable

lemma decay_integrable : Integrable B.decay B.mass := by
  have h (i : ℕ) : B.decay =ᵐ[B.block i] fun _ => Real.exp (-(i : ℝ) / 2) := by
    filter_upwards [B.ae_block_cell i] with x hx
    simp [decay, B.index_on hx]
  apply integrable_sum_measure (fun i => (integrable_const _).congr (h i).symm)
  have he (i : ℕ) : (∫ x, ‖B.decay x‖ ∂B.block i) = Real.exp (-(i : ℝ) / 2) := by
    rw [integral_congr_ae ((h i).mono fun _ he => congrArg norm he)]
    simp [integral_const, measureReal_def, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [he]
  have hg : ‖Real.exp (-(1 : ℝ) / 2)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    norm_num
  have hpow (i : ℕ) : Real.exp (-(i : ℝ) / 2) = Real.exp (-(1 : ℝ) / 2) ^ i := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  exact summable_geometric_of_norm_lt_one hg

def unit (i : ℕ) : ℝ → ℂ := (B.cell i).indicator (fun _ => 1)

lemma unit_integrable (i : ℕ) : Integrable (B.unit i) B.mass := by
  apply (integrable_indicator_iff (B.cell_measurable i)).mpr
  exact integrableOn_const (by rw [B.mass_cell]; exact ENNReal.one_ne_top)

lemma unit_integral (i : ℕ) : ∫ x, B.unit i x ∂B.mass = 1 := by
  rw [unit, integral_indicator (B.cell_measurable i), integral_const,
    measureReal_def, Measure.restrict_apply_univ, B.mass_cell]
  simp

lemma unit_ae (i : ℕ) :
    (fun x => if B.index x = i then (1 : ℂ) else 0) =ᵐ[B.mass] B.unit i := by
  filter_upwards [B.ae_mass_support] with x hx
  by_cases h : B.index x = i
  · have hc : x ∈ B.cell i := h ▸ B.index_mem hx
    simp [h, unit, hc]
  · have hc : x ∉ B.cell i := fun hc => h (B.index_on hc)
    simp [h, unit, hc]

end Boxes

def phase (i : ℕ) : ℂ := (-1)^i

def a (i : ℕ) : ℂ := phase i * (Real.exp (c i) : ℂ)

def b (j : ℕ) : ℂ := phase j * (Real.exp (-c j) : ℂ)

-- Each block has unit mass. The alternating phases give the adjacent cells opposite signs.
def K (x y : ℝ) : ℂ :=
  a (sBoxes.index x) * b (tBoxes.index y) * (Real.exp (-(x * y)) : ℂ)

def M (x y : ℝ) : ℂ :=
  (if sBoxes.index x = tBoxes.index y then 1 else 0) -
    (if sBoxes.index x = tBoxes.index y + 1 then 1 else 0)

def E (x y : ℝ) : ℂ := K x y - M x y

lemma phase_norm (i : ℕ) : ‖phase i‖ = 1 := by simp [phase]

lemma phase_sq (i : ℕ) : phase i * phase i = 1 := by
  rw [← pow_two, phase, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

lemma signed_model (i j : ℕ) : phase i * phase j * (model i j : ℂ) =
    (if i = j then 1 else 0) - (if i = j + 1 then 1 else 0) := by
  by_cases h : i = j
  · subst j
    simp [model, phase_sq]
  · by_cases hn : i = j + 1
    · subst i
      simp only [model, h, false_or, if_true, Complex.ofReal_one, mul_one, if_false, zero_sub]
      rw [phase, pow_succ, ← phase]
      calc
        phase j * (-1) * phase j = (phase j * phase j) * (-1) := by ring
        _ = -1 := by rw [phase_sq, one_mul]
    · simp [model, h, hn]

lemma error_bound {x y : ℝ} (hx : x ∈ sBoxes.support) (hy : y ∈ tBoxes.support) :
    ‖E x y‖ ≤ 8 * sBoxes.decay x * tBoxes.decay y := by
  let i := sBoxes.index x
  let j := tBoxes.index y
  have hw := weight_estimate (sBoxes.index_mem hx) (tBoxes.index_mem hy)
  have he : K x y = phase i * phase j * (weight i j x y : ℂ) := by
    have hex : c i - c j - x * y = c i + -c j + -(x * y) := by ring
    simp only [K, a, b, weight, ← show i = sBoxes.index x from rfl,
      ← show j = tBoxes.index y from rfl, hex, Real.exp_add, Complex.ofReal_mul]
    ring
  have hM : M x y = phase i * phase j * (model i j : ℂ) := (signed_model i j).symm
  have hs : scale i j = sBoxes.decay x * tBoxes.decay y := by
    rw [Boxes.decay, Boxes.decay, ← Real.exp_add]
    unfold scale i j
    congr 1
    ring
  rw [E, he, hM, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul,
    phase_norm, phase_norm, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  simpa only [← hs] using hw

lemma K_measurable : Measurable (Function.uncurry K) := by
  have hi : Measurable (fun z : ℝ × ℝ => sBoxes.index z.1) := sBoxes.index_measurable.comp measurable_fst
  have hj : Measurable (fun z : ℝ × ℝ => tBoxes.index z.2) := tBoxes.index_measurable.comp measurable_snd
  exact (((measurable_of_countable a).comp hi).mul ((measurable_of_countable b).comp hj)).mul
    (Complex.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg))

lemma M_measurable : Measurable (Function.uncurry M) := by
  let v : ℕ × ℕ → ℂ := fun z =>
    (if z.1 = z.2 then 1 else 0) - (if z.1 = z.2 + 1 then 1 else 0)
  exact (measurable_of_countable v).comp
    ((sBoxes.index_measurable.comp measurable_fst).prodMk
      (tBoxes.index_measurable.comp measurable_snd))

lemma E_measurable : Measurable (Function.uncurry E) := K_measurable.sub M_measurable

lemma column_model (y : ℝ) :
    Integrable (fun x => M x y) sBoxes.mass ∧ (∫ x, M x y ∂sBoxes.mass) = 0 := by
  let j := tBoxes.index y
  have hh : (fun x => M x y) =ᵐ[sBoxes.mass]
      (fun x => sBoxes.unit j x - sBoxes.unit (j + 1) x) :=
    (sBoxes.unit_ae j).sub (sBoxes.unit_ae (j + 1))
  have h₁ := sBoxes.unit_integrable j
  have h₂ := sBoxes.unit_integrable (j + 1)
  refine ⟨(h₁.sub h₂).congr hh.symm, ?_⟩
  rw [integral_congr_ae hh, integral_sub h₁ h₂, sBoxes.unit_integral, sBoxes.unit_integral, sub_self]

lemma row_model (x : ℝ) :
    Integrable (M x) tBoxes.mass ∧
    (∫ y, M x y ∂tBoxes.mass) = (if sBoxes.index x = 0 then 1 else 0) := by
  cases hi : sBoxes.index x with
  | zero =>
    have hh : M x =ᵐ[tBoxes.mass] tBoxes.unit 0 := by
      filter_upwards [tBoxes.unit_ae 0] with y hy
      simpa [M, hi, eq_comm] using hy
    exact ⟨(tBoxes.unit_integrable 0).congr hh.symm,
      by rw [integral_congr_ae hh, tBoxes.unit_integral, if_pos rfl]⟩
  | succ i =>
    have hh : M x =ᵐ[tBoxes.mass]
        (fun y => tBoxes.unit (i + 1) y - tBoxes.unit i y) := by
      filter_upwards [tBoxes.unit_ae (i + 1), tBoxes.unit_ae i] with y h₁ h₂
      change (if tBoxes.index y = i + 1 then (1 : ℂ) else 0) = _ at h₁
      change (if tBoxes.index y = i then (1 : ℂ) else 0) = _ at h₂
      simp only [M, hi, Nat.add_right_cancel_iff]
      simpa only [eq_comm] using congrArg₂ (fun z w : ℂ => z - w) h₁ h₂
    have h₁ := tBoxes.unit_integrable (i + 1)
    have h₂ := tBoxes.unit_integrable i
    refine ⟨(h₁.sub h₂).congr hh.symm, ?_⟩
    rw [integral_congr_ae hh, integral_sub h₁ h₂, tBoxes.unit_integral, tBoxes.unit_integral]
    simp

lemma column_error {y : ℝ} (hy : y ∈ tBoxes.support) :
    Integrable (fun x => E x y) sBoxes.mass := by
  have hb : Integrable (fun x => 8 * sBoxes.decay x * tBoxes.decay y) sBoxes.mass :=
    (sBoxes.decay_integrable.const_mul 8).mul_const _
  refine hb.mono' (E_measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [sBoxes.ae_mass_support] with x hx
  exact error_bound hx hy

lemma error_integrable : Integrable (Function.uncurry E) (sBoxes.mass.prod tBoxes.mass) := by
  have hb := (sBoxes.decay_integrable.const_mul 8).mul_prod tBoxes.decay_integrable
  refine hb.mono' E_measurable.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae sBoxes.ae_mass_support,
      Measure.quasiMeasurePreserving_snd.ae tBoxes.ae_mass_support] with z hx hy
  exact error_bound hx hy

lemma column_K {y : ℝ} (hy : y ∈ tBoxes.support) :
    Integrable (fun x => K x y) sBoxes.mass := by
  apply ((column_error hy).add (column_model y).1).congr
  exact Eventually.of_forall (fun x => by simp [E])

def leftMarginal (x : ℝ) : ℂ := ∫ y, K x y ∂tBoxes.mass
def rightMarginal (y : ℝ) : ℂ := ∫ x, K x y ∂sBoxes.mass

-- The error has equal iterated integrals by Fubini. The model contributes one
-- to the integral of the row sums and zero to the integral of the column sums.
lemma marginal_results :
    Integrable leftMarginal sBoxes.mass ∧ Integrable rightMarginal tBoxes.mass ∧
    (∫ x, leftMarginal x ∂sBoxes.mass) = (∫ y, rightMarginal y ∂tBoxes.mass) + 1 := by
  have hE := error_integrable
  have hL : leftMarginal =ᵐ[sBoxes.mass]
      (fun x => (∫ y, E x y ∂tBoxes.mass) + sBoxes.unit 0 x) := by
    filter_upwards [hE.prod_right_ae, sBoxes.unit_ae 0] with x hx hu
    have hh : K x = fun y => E x y + M x y := by funext y; simp [E]
    change Integrable (E x) tBoxes.mass at hx
    rw [leftMarginal, hh, integral_add hx (row_model x).1, (row_model x).2]
    exact congrArg _ hu
  have hR : rightMarginal =ᵐ[tBoxes.mass] fun y => ∫ x, E x y ∂sBoxes.mass := by
    filter_upwards [tBoxes.ae_mass_support] with y hy
    have hh : (fun x => K x y) = fun x => E x y + M x y := by funext x; simp [E]
    rw [rightMarginal, hh, integral_add (column_error hy) (column_model y).1, (column_model y).2, add_zero]
  have hLI : Integrable (fun x => ∫ y, E x y ∂tBoxes.mass) sBoxes.mass := hE.integral_prod_left
  have hRI : Integrable (fun y => ∫ x, E x y ∂sBoxes.mass) tBoxes.mass := hE.integral_prod_right
  have hu := sBoxes.unit_integrable 0
  refine ⟨(hLI.add hu).congr hL.symm, hRI.congr hR.symm, ?_⟩
  rw [integral_congr_ae hL, integral_congr_ae hR, integral_add hLI hu, sBoxes.unit_integral,
    integral_integral_swap hE]

def exponential (p : ℂ) (x : ℝ) : ℂ := Complex.exp (-p * (x : ℂ))

lemma exponential_norm (p : ℂ) (x : ℝ) :
    ‖exponential p x‖ = Real.exp (-(p.re * x)) := by
  simp [exponential, Complex.norm_exp, Complex.mul_re]

lemma a_norm (i : ℕ) : ‖a i‖ = Real.exp (c i) := by
  rw [a, norm_mul, phase_norm, one_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]

lemma b_norm (j : ℕ) : ‖b j‖ = Real.exp (-c j) := by
  rw [b, norm_mul, phase_norm, one_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]

lemma small_t (σ : ℝ) (hσ : 0 < σ) : ∃ y ∈ tBoxes.support, y < σ := by
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / σ)
  have hj' : 2 / σ < (j : ℝ) + 1 := by linarith
  have hj0 : 0 < (j : ℝ) + 1 := by positivity
  have hce : (j : ℝ) + 1 ≤ Real.exp (c j) := by
    have h := Real.add_one_le_exp (c j)
    unfold c at h ⊢
    nlinarith [sq_nonneg (j : ℝ), show (0 : ℝ) ≤ j by positivity]
  have ht : t j ≤ 1 / ((j : ℝ) + 1) := by
    unfold t
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hj0 hce
  refine ⟨tBoxes.right j, Set.mem_iUnion.mpr ⟨j, tBoxes.lt j, le_rfl⟩, ?_⟩
  have hex : 2 / ((j : ℝ) + 1) < σ := by
    apply (div_lt_iff₀ hj0).mpr
    have hh := (div_lt_iff₀ hσ).mp hj'
    nlinarith only [hh]
  apply lt_of_le_of_lt ?_ hex
  change t j * (1 + r j) ≤ _
  calc
    _ ≤ t j * 2 := by
      nlinarith [mul_nonneg (t_pos j).le (sub_nonneg.mpr (r_le_one j))]
    _ = 2 * t j := mul_comm _ _
    _ ≤ 2 * (1 / ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = _ := by ring

lemma a_weighted (p : ℂ) (hp : 0 < p.re) :
    Integrable (fun x => a (sBoxes.index x) * exponential p x) sBoxes.mass := by
  obtain ⟨y, hy, hy'⟩ := small_t p.re hp
  let j := tBoxes.index y
  have hb := (column_K hy).norm.mul_const (Real.exp (c j))
  refine hb.mono' ?_ ?_
  · exact (((measurable_of_countable a).comp sBoxes.index_measurable).mul
      (by unfold exponential; fun_prop)).aestronglyMeasurable
  · filter_upwards [sBoxes.ae_mass_support] with x hx
    have hx0 : 0 < x := (sBoxes.pos _).trans (sBoxes.index_mem hx).1
    have hc : ‖K x y‖ * Real.exp (c j) =
        Real.exp (c (sBoxes.index x)) * Real.exp (-(x * y)) := by
      rw [K, norm_mul, norm_mul, a_norm, b_norm, Complex.norm_of_nonneg (Real.exp_pos _).le]
      change (Real.exp (c (sBoxes.index x)) * Real.exp (-c j)) * Real.exp (-(x * y)) *
          Real.exp (c j) = _
      rw [show (Real.exp (c (sBoxes.index x)) * Real.exp (-c j)) * Real.exp (-(x * y)) *
          Real.exp (c j) = (Real.exp (c (sBoxes.index x)) * Real.exp (-(x * y))) *
          (Real.exp (-c j) * Real.exp (c j)) by ring,
        ← Real.exp_add (-c j) (c j), neg_add_cancel, Real.exp_zero, mul_one]
    rw [norm_mul, a_norm, exponential_norm, hc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hy'.le)]

lemma b_weighted (p : ℂ) (hp : 0 < p.re) :
    Integrable (fun x => b (tBoxes.index x) * exponential p x) tBoxes.mass := by
  refine tBoxes.decay_integrable.mono' ?_ ?_
  · exact (((measurable_of_countable b).comp tBoxes.index_measurable).mul
      (by unfold exponential; fun_prop)).aestronglyMeasurable
  · filter_upwards [tBoxes.ae_mass_support] with x hx
    have hx0 : 0 < x := (tBoxes.pos _).trans (tBoxes.index_mem hx).1
    rw [norm_mul, b_norm, exponential_norm, ← Real.exp_add, Boxes.decay, Real.exp_le_exp]
    have hn : (0 : ℝ) ≤ tBoxes.index x := by positivity
    unfold c
    nlinarith [sq_nonneg (tBoxes.index x : ℝ), mul_nonneg hp.le hx0.le]

lemma original_weighted {B : Boxes} {v : ℕ → ℂ} {p : ℂ}
    (h : Integrable (fun x => v (B.index x) * exponential p x) B.mass) :
    Integrable (fun x => B.original v x * exponential p x) := by
  simpa only [Boxes.original, NNReal.smul_def, smul_mul_assoc] using B.lift_integrable h

lemma interval_limit {ι : Type} {L : Filter ι} [L.IsCountablyGenerated]
    {lo hi : ι → ℝ} (hl : Tendsto lo L (𝓝 0)) (hh : Tendsto hi L atTop)
    {f : ℝ → ℂ} (hf : Integrable f) (hf0 : ∀ x ≤ 0, f x = 0) :
    Tendsto (fun u => ∫ x in lo u..hi u, f x) L (𝓝 (∫ x, f x)) := by
  let A (u : ι) := Ioc (lo u) (hi u)
  have hlim : Tendsto (fun u => ∫ x, (A u).indicator f x) L (𝓝 (∫ x, f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    · exact Eventually.of_forall fun u => (hf.indicator measurableSet_Ioc).aestronglyMeasurable
    · exact Eventually.of_forall fun u => Eventually.of_forall fun x => by
        by_cases hx : x ∈ A u <;> simp [hx]
    · exact hf.norm
    · apply Eventually.of_forall
      intro x
      by_cases hx : 0 < x
      · have hv : ∀ᶠ u in L, x ∈ A u := by
          filter_upwards [hl.eventually (Iio_mem_nhds hx), hh.eventually (Ici_mem_atTop x)] with u h₁ h₂
          exact ⟨h₁, h₂⟩
        have hconst : (fun u => (A u).indicator f x) =ᶠ[L] fun _ => f x :=
          hv.mono fun u hu => Set.indicator_of_mem hu f
        exact hconst.tendsto
      · have hconst : (fun u => (A u).indicator f x) =ᶠ[L] fun _ => f x := by
          apply Eventually.of_forall
          intro u
          simp [hf0 x (le_of_not_gt hx)]
        exact hconst.tendsto
  apply hlim.congr'
  filter_upwards [hl.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hh.eventually (Ici_mem_atTop (1 : ℝ))] with u hu hv
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (hu.le.trans hv)]

def transform (g : ℝ → ℂ) (p : ℂ) : ℂ := ∫ x, g x * exponential p x

lemma has_transform {B : Boxes} {v : ℕ → ℂ}
    (hv : ∀ p : ℂ, 0 < p.re → Integrable (fun x => v (B.index x) * exponential p x) B.mass) :
    HasLaplace (B.original v) (transform (B.original v)) := by
  have h1 := (original_weighted (hv 1 (by simp))).locallyIntegrable
  have he : Continuous (fun x : ℝ => Complex.exp (x : ℂ)) := by fun_prop
  have hl := h1.mul_continuous he
  have hloc : LocallyIntegrable (B.original v) := by
    have hfun : (fun x : ℝ => B.original v x * exponential 1 x * Complex.exp (x : ℂ)) =
        B.original v := by
      funext x
      rw [exponential, neg_mul, one_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]
    rwa [hfun] at hl
  refine ⟨hloc.locallyIntegrableOn _, fun p hp => ?_⟩
  exact interval_limit (lo := fun _ : ℝ => 0) (hi := id) tendsto_const_nhds tendsto_id
    (original_weighted (hv p hp)) (fun x hx => by rw [B.original_off v hx, zero_mul])

lemma has_improper {f : ℝ → ℂ} (hf : Integrable f) (hf0 : ∀ x ≤ 0, f x = 0) :
    HasImproperIntegral f (∫ x, f x) :=
  interval_limit (tendsto_fst.mono_right nhdsWithin_le_nhds) tendsto_snd hf hf0

lemma exponential_real (x y : ℝ) : exponential (x : ℂ) y = (Real.exp (-(x * y)) : ℂ) := by
  rw [exponential, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]

lemma left_formula (x : ℝ) :
    sBoxes.original a x * transform (tBoxes.original b) (x : ℂ) =
      sBoxes.density x • leftMarginal x := by
  have h : transform (tBoxes.original b) (x : ℂ) =
      ∫ y, b (tBoxes.index y) * exponential (x : ℂ) y ∂tBoxes.mass := by
    unfold transform
    simpa only [Boxes.original, NNReal.smul_def, smul_mul_assoc] using
      tBoxes.lift_integral (fun y => b (tBoxes.index y) * exponential (x : ℂ) y)
  rw [Boxes.original, h, NNReal.smul_def, smul_mul_assoc, ← integral_const_mul, leftMarginal]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [exponential_real, K, mul_assoc]

lemma right_formula (y : ℝ) :
    tBoxes.original b y * transform (sBoxes.original a) (y : ℂ) =
      tBoxes.density y • rightMarginal y := by
  have h : transform (sBoxes.original a) (y : ℂ) =
      ∫ x, a (sBoxes.index x) * exponential (y : ℂ) x ∂sBoxes.mass := by
    unfold transform
    simpa only [Boxes.original, NNReal.smul_def, smul_mul_assoc] using
      sBoxes.lift_integral (fun x => a (sBoxes.index x) * exponential (y : ℂ) x)
  rw [Boxes.original, h, NNReal.smul_def, smul_mul_assoc, ← integral_const_mul, rightMarginal]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [exponential_real, mul_comm y x, K, mul_assoc,
      mul_left_comm (b (tBoxes.index y)) (a (sBoxes.index x))]

end

end OMA.P_mo_162235

open OMA.P_mo_162235 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162235.main) := by
  intro h
  obtain ⟨hL, hR, hdiff⟩ := marginal_results
  let f := sBoxes.original a
  let g := tBoxes.original b
  let L : ℝ → ℂ := fun x => f x * transform g (x : ℂ)
  let R : ℝ → ℂ := fun x => g x * transform f (x : ℂ)
  have hLeq : L = fun x => sBoxes.density x • leftMarginal x := funext left_formula
  have hReq : R = fun x => tBoxes.density x • rightMarginal x := funext right_formula
  have hl : Integrable L := hLeq ▸ sBoxes.lift_integrable hL
  have hr : Integrable R := hReq ▸ tBoxes.lift_integrable hR
  have hleft := has_improper hl (fun x hx => by dsimp [L, f]; rw [sBoxes.original_off a hx, zero_mul])
  have hright := has_improper hr (fun x hx => by dsimp [R, g]; rw [tBoxes.original_off b hx, zero_mul])
  have he := h f g (transform f) (transform g) (has_transform a_weighted)
    (has_transform b_weighted) (∫ x, L x) (∫ x, R x) hleft hright
  rw [hLeq, hReq, sBoxes.lift_integral, tBoxes.lift_integral] at he
  rw [he] at hdiff
  exact one_ne_zero (add_left_cancel (hdiff.symm.trans (add_zero _).symm))
