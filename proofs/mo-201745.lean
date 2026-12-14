import OMAStatements.S_mo_201745
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_201745

private theorem packet_mono_radius {n : ℕ} {μ ν : Measure (Space n)} {s r : ℝ}
    {c : Space n} (h : packet s c μ ν) (hs : s ≤ r) : packet r c μ ν := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · exact measure_mono_null (compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hs))
      h.2.2.2.1
  · exact measure_mono_null (compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hs))
      h.2.2.2.2

/-- The product of the two packet densities refines both decompositions of the shared measure. -/
private theorem common_refinement {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (a b : ℕ → Measure X)
    (ha : Measure.sum a = μ) (hb : Measure.sum b = μ) :
    ∃ c : ℕ → ℕ → Measure X,
      (∀ i, Measure.sum (c i) = a i) ∧ (∀ j, Measure.sum (fun i => c i j) = b j) := by
  have ha_le i : a i ≤ μ := ha ▸ Measure.le_sum a i
  have hb_le j : b j ≤ μ := hb ▸ Measure.le_sum b j
  let (i : ℕ) : SigmaFinite (a i) := Measure.sigmaFinite_of_le μ (ha_le i)
  let (j : ℕ) : SigmaFinite (b j) := Measure.sigmaFinite_of_le μ (hb_le j)
  let f i := (a i).rnDeriv μ
  let g j := (b j).rnDeriv μ
  have hf i : Measurable (f i) := Measure.measurable_rnDeriv _ _
  have hg j : Measurable (g j) := Measure.measurable_rnDeriv _ _
  have hFa i : μ.withDensity (f i) = a i :=
    Measure.withDensity_rnDeriv_eq _ _ (ha_le i).absolutelyContinuous
  have hGb j : μ.withDensity (g j) = b j :=
    Measure.withDensity_rnDeriv_eq _ _ (hb_le j).absolutelyContinuous
  have hF : (fun x => ∑' i, f i x) =ᵐ[μ] fun _ => 1 := by
    apply (withDensity_eq_iff_of_sigmaFinite (Measurable.tsum hf).aemeasurable
      measurable_const.aemeasurable).mp
    have hsum : (fun x => ∑' i, f i x) = ∑' i, f i :=
      funext (fun _ => ENNReal.tsum_apply.symm)
    rw [hsum, withDensity_tsum hf, withDensity_const, one_smul]
    exact (congrArg Measure.sum (funext hFa)).trans ha
  have hG : (fun x => ∑' j, g j x) =ᵐ[μ] fun _ => 1 := by
    apply (withDensity_eq_iff_of_sigmaFinite (Measurable.tsum hg).aemeasurable
      measurable_const.aemeasurable).mp
    have hsum : (fun x => ∑' i, g i x) = ∑' i, g i :=
      funext (fun _ => ENNReal.tsum_apply.symm)
    rw [hsum, withDensity_tsum hg, withDensity_const, one_smul]
    exact (congrArg Measure.sum (funext hGb)).trans hb
  refine ⟨fun i j => μ.withDensity (fun x => f i x * g j x), ?_, ?_⟩
  · intro i
    change Measure.sum (fun j => μ.withDensity (f i * g j)) = a i
    rw [← withDensity_tsum (fun j => (hf i).mul (hg j)), ← hFa i]
    apply withDensity_congr_ae
    filter_upwards [hG] with x hx
    rw [ENNReal.tsum_apply]
    change (∑' j, f i x * g j x) = f i x
    rw [ENNReal.tsum_mul_left, hx, mul_one]
  · intro j
    change Measure.sum (fun i => μ.withDensity (f i * g j)) = b j
    rw [← withDensity_tsum (fun i => (hf i).mul (hg j)), ← hGb j]
    apply withDensity_congr_ae
    filter_upwards [hF] with x hx
    rw [ENNReal.tsum_apply]
    change (∑' i, f i x * g j x) = g j x
    rw [ENNReal.tsum_mul_right, hx, one_mul]

private theorem id_integrable {n : ℕ} {μ : Measure (Space n)} [IsFiniteMeasure μ]
    {c : Space n} {r : ℝ} (h : μ (Metric.closedBall c r)ᶜ = 0) :
    Integrable (fun x => x) μ := by
  have ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall c r := by rwa [ae_iff]
  apply (integrable_const (r + ‖c‖)).mono' (by fun_prop)
  filter_upwards [ha] with x hx
  have hr : ‖x - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  calc
    ‖x‖ = ‖x - c + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ r + ‖c‖ := add_le_add_left hr _

private theorem centroid_near {n : ℕ} {μ : Measure (Space n)} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {c : Space n} {r : ℝ} (h : μ (Metric.closedBall c r)ᶜ = 0) :
    dist ((μ.real univ)⁻¹ • moment μ) c ≤ r := by
  have hfin := measure_ne_top μ univ
  have hpos : 0 < μ.real univ :=
    ENNReal.toReal_pos (by simpa using Measure.measure_univ_ne_zero.mpr hμ) hfin
  have ha : ∀ᵐ x ∂μ, ‖x - c‖ ≤ r := by
    have ha' : ∀ᵐ x ∂μ, x ∈ Metric.closedBall c r := by rwa [ae_iff]
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha'
  have H := norm_integral_le_of_norm_le_const ha
  rw [integral_sub (id_integrable h) (integrable_const _), integral_const] at H
  change ‖moment μ - μ.real univ • c‖ ≤ r * μ.real univ at H
  rw [dist_eq_norm, ← inv_smul_smul₀ hpos.ne' c, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hpos.le)).trans
    (by rw [mul_comm r, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])


private theorem fresh_pairs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (c : ℕ → E) :
    ∃ (p q : ℕ → E), (∀ i, dist (p i) (c i) < 1 ∧ dist (q i) (c i) < 1 ∧
        p i + q i = c i + c i) ∧
      Function.Injective (fun k : ℕ × Bool => if k.2 then p k.1 else q k.1) := by
  classical
  have choosePair (i : ℕ) (s : Finset E) :
      ∃ x : E, dist x (c i) < 1 ∧ x ∉ s ∧ c i + c i - x ∉ s ∧
        x ≠ c i + c i - x := by
    let bad : Set E := (s : Set E) ∪ (fun y => c i + c i - y) '' (s : Set E) ∪ {c i}
    have hf : bad.Finite := (s.finite_toSet.union (s.finite_toSet.image _)).union
      (finite_singleton _)
    have hi : (Metric.ball (c i) 1).Infinite :=
      infinite_of_mem_nhds (c i) (Metric.ball_mem_nhds _ zero_lt_one)
    obtain ⟨x, hx, hn⟩ := (hi.sdiff hf).nonempty
    have hc : x ≠ c i := fun h => hn (by simp [bad, h])
    refine ⟨x, hx, fun h => hn (by simp [bad, h]), ?_, ?_⟩
    · intro h
      apply hn
      exact Or.inl (Or.inr ⟨_, h, by abel_nf⟩)
    · intro h
      apply hc
      have h' : x + x = c i + c i := by
        calc
          x + x = c i + c i - x + x := congrArg (· + x) h
          _ = _ := sub_add_cancel _ _
      have h'' : (2 : ℝ) • x = (2 : ℝ) • c i := by simpa [two_smul] using h'
      simpa using congrArg (fun y : E => (2 : ℝ)⁻¹ • y) h''
  choose g hg using choosePair
  let history : ℕ → Finset E := fun i => Nat.rec ∅
    (fun j s => insert (g j s) (insert (c j + c j - g j s) s)) i
  let p i := g i (history i)
  let q i := c i + c i - p i
  have bags i : history (i + 1) = insert (p i) (insert (q i) (history i)) := rfl
  have hmono : Monotone history := monotone_nat_of_le_succ (by
    intro i x hx
    rw [bags]
    simp [hx])
  have good i : dist (p i) (c i) < 1 ∧ p i ∉ history i ∧ q i ∉ history i ∧ p i ≠ q i :=
    hg i (history i)
  refine ⟨p, q, ?_, ?_⟩
  · intro i
    refine ⟨(good i).1, ?_, by dsimp [q]; abel_nf⟩
    have he : q i - c i = -(p i - c i) := by dsimp [q]; abel_nf
    simpa only [dist_eq_norm, he, norm_neg] using (good i).1
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have mem k (b : Bool) : (if b then p k else q k) ∈ history (k + 1) := by
      rw [bags]
      cases b <;> simp
    have not_mem k (b : Bool) : (if b then p k else q k) ∉ history k := by
      cases b <;> simp [(good k).2.1, (good k).2.2.1]
    change (if a then p i else q i) = (if b then p j else q j) at h
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact False.elim (not_mem j b (h ▸ hmono hlt (mem i a)))
      · exact he
      · exact False.elim (not_mem i a (h.symm ▸ hmono hgt (mem j b)))
    subst j
    have hbool : a = b := by
      by_contra hab
      cases a <;> cases b <;> simp_all [(good i).2.2.2, Ne.symm (good i).2.2.2]
    subst b
    rfl

private theorem pointMeasure_of_support {n : ℕ} (μ : Measure (Space n))
    {s : Set (Space n)} (hs : s.Countable) (hμ : μ sᶜ = 0) :
    ∃ w : ℕ → ℝ≥0∞, ∃ x : ℕ → Space n, μ = pointMeasure w x := by
  classical
  let : Countable s := hs.to_subtype
  let f : s → Space n := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hs.measurableSet
  let τ := Measure.comap f μ
  have hmap : τ.map f = μ := by
    rw [show τ.map f = μ.restrict s from map_comap_subtype_coe hs.measurableSet μ]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  obtain ⟨e, he⟩ := Countable.exists_injective_nat s
  let w : s → ℝ≥0∞ := fun i => τ {i}
  let w' := Function.extend e w 0
  let x' := Function.extend e f 0
  have hseries : μ = Measure.sum (fun i : s => w i • Measure.dirac (f i)) := by
    conv_lhs => rw [← hmap, ← Measure.sum_smul_dirac τ]
    rw [Measure.map_sum hf.measurable.aemeasurable]
    simp only [Measure.map_smul, Measure.map_dirac' hf.measurable, w]
  refine ⟨w', x', ?_⟩
  have hfun : (fun j => w' j • Measure.dirac (x' j)) =
      Function.extend e (fun i : s => w i • Measure.dirac (f i)) 0 := by
    funext j
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [w', x', he.extend_apply]
    · simp [w', x', Function.extend_apply' _ _ _ (show ¬ ∃ i, e i = j from hj)]
  rw [pointMeasure, hfun, Measure.sum_extend_zero he, hseries]

private theorem support_mono {n : ℕ} {μ ν : Measure (Space n)}
    (h : μ ≤ ν) {s : Set (Space n)} (hs : ν s = 0) : μ s = 0 :=
  le_antisymm (hs ▸ h s) bot_le

/-- Replace each finite packet by a symmetric pair around its centroid. Using distinct
points keeps the sum sigma-finite even when infinitely many packets have the same centroid. -/
private theorem round_pieces {n : ℕ} (a : ℕ → Measure (Space n))
    (ha : ∀ i, a i univ < ∞) [SigmaFinite (Measure.sum a)] :
    ∃ (b : ℕ → Measure (Space n)) (s : Set (Space n)),
      s.Countable ∧ SigmaFinite (Measure.sum b) ∧ (Measure.sum b) sᶜ = 0 ∧
      (∀ i, b i univ = a i univ ∧ moment (b i) = moment (a i)) ∧
      (∀ i (c : Space n) (r : ℝ), a i (Metric.closedBall c r)ᶜ = 0 →
        b i (Metric.closedBall c (r + 1))ᶜ = 0) := by
  classical
  rcases subsingleton_or_nontrivial (Space n) with h | h
  · let := h
    refine ⟨a, univ, Set.to_countable _, inferInstance, by simp, fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro i c r hi
    exact measure_mono_null
      (compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (by linarith))) hi
  let := h
  let (i : ℕ) : IsFiniteMeasure (a i) := ⟨ha i⟩
  let center i := ((a i).real univ)⁻¹ • moment (a i)
  obtain ⟨p, q, hpq, huniq⟩ := fresh_pairs center
  let point (k : ℕ × Bool) := if k.2 then p k.1 else q k.1
  let s := range point
  let w i := ENNReal.ofReal ((a i).real univ / 2)
  let b i := w i • Measure.dirac (p i) + w i • Measure.dirac (q i)
  have finite_w i : w i ≠ ∞ := ENNReal.ofReal_ne_top
  have hmass (i : ℕ) : b i univ = a i univ := by
    simp only [b, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
      mem_univ, smul_eq_mul, mul_one]
    simp only [w, ← ENNReal.ofReal_add (by positivity : 0 ≤ (a i).real univ / 2)
      (by positivity : 0 ≤ (a i).real univ / 2)]
    rw [show (a i).real univ / 2 + (a i).real univ / 2 = (a i).real univ by ring,
      measureReal_def, ENNReal.ofReal_toReal (ha i).ne]
  have hmom (i : ℕ) : moment (b i) = moment (a i) := by
    by_cases hzero : a i = 0
    · simp [b, w, moment, hzero]
    have hpos : 0 < (a i).real univ :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hzero) (ha i).ne
    change (∫ x, x ∂(w i • Measure.dirac (p i) + w i • Measure.dirac (q i))) = moment (a i)
    rw [integral_add_measure]
    · rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ← smul_add, (hpq i).2.2]
      rw [show (w i).toReal = (a i).real univ / 2 from ENNReal.toReal_ofReal (by positivity)]
      rw [← two_smul ℝ, smul_smul]
      have hh : (a i).real univ / 2 * 2 = (a i).real univ := by ring
      rw [hh]
      change (a i).real univ • ((a i).real univ)⁻¹ • moment (a i) = moment (a i)
      rw [smul_inv_smul₀ hpos.ne']
    · exact (integrable_dirac (by simp)).smul_measure (finite_w i)
    · exact (integrable_dirac (by simp)).smul_measure (finite_w i)
  have hs : (Measure.sum b) sᶜ = 0 := by
    apply Measure.sum_apply_eq_zero.mpr
    intro i
    have hleft : p i ∈ s := ⟨(i, true), rfl⟩
    have hright : q i ∈ s := ⟨(i, false), rfl⟩
    simp [b, hleft, hright]
  have hsfin : SigmaFinite (Measure.sum b) := by
    have hsingle (k : ℕ × Bool) : Measure.sum b {point k} < ∞ := by
      have hother (i : ℕ) (hi : i ≠ k.1) : b i {point k} = 0 := by
        have hleft : p i ≠ point k := fun he => hi (congrArg Prod.fst (huniq (show point (i, true) = point k from he)))
        have hright : q i ≠ point k := fun he => hi (congrArg Prod.fst (huniq (show point (i, false) = point k from he)))
        simp [b, hleft, hright]
      rw [Measure.sum_apply_of_countable, tsum_eq_single k.1 hother]
      exact (measure_mono (subset_univ _)).trans_lt (hmass k.1 ▸ ha k.1)
    apply Measure.sigmaFinite_of_countable
      (S := insert sᶜ (range (fun k => ({point k} : Set (Space n)))))
    · exact (countable_range _).insert _
    · rintro u (rfl | ⟨k, rfl⟩)
      · simp [hs]
      · exact hsingle k
    · apply eq_univ_of_forall
      intro x
      apply mem_sUnion.mpr
      by_cases hx : x ∈ s
      · obtain ⟨k, rfl⟩ := hx
        exact ⟨_, Or.inr ⟨k, rfl⟩, by simp⟩
      · exact ⟨sᶜ, Or.inl rfl, hx⟩
  refine ⟨b, s, countable_range _, hsfin, hs, fun i => ⟨hmass i, hmom i⟩, ?_⟩
  intro i c r hi
  by_cases hz : a i = 0
  · simp [b, w, hz]
  have hc : dist (center i) c ≤ r := centroid_near hz hi
  have hp : p i ∈ Metric.closedBall c (r + 1) :=
    (dist_triangle (p i) (center i) c).trans (by linarith [(hpq i).1])
  have hq : q i ∈ Metric.closedBall c (r + 1) :=
    (dist_triangle (q i) (center i) c).trans (by linarith [(hpq i).2.1])
  simp [b, hp, hq]


private theorem preserve_sum {n : ℕ} (a b : ℕ → Measure (Space n)) {r : ℝ} {c : Space n}
    (ha : Measure.sum a univ < ∞) (hs : Measure.sum a (Metric.closedBall c r)ᶜ = 0)
    (h : ∀ j, b j univ = a j univ ∧ moment (b j) = moment (a j))
    (hb : ∀ j, b j (Metric.closedBall c (r + 1))ᶜ = 0) :
    Measure.sum b univ = Measure.sum a univ ∧ moment (Measure.sum b) = moment (Measure.sum a) ∧
      Measure.sum b (Metric.closedBall c (r + 1))ᶜ = 0 := by
  have hm : Measure.sum b univ = Measure.sum a univ := by
    simp_rw [Measure.sum_apply _ MeasurableSet.univ, fun j => (h j).1]
  have hs' := Measure.sum_apply_eq_zero.mpr hb
  let : IsFiniteMeasure (Measure.sum a) := ⟨ha⟩
  let : IsFiniteMeasure (Measure.sum b) := ⟨hm ▸ ha⟩
  refine ⟨hm, ?_, hs'⟩
  simp only [moment]
  rw [integral_sum_measure (id_integrable hs'), integral_sum_measure (id_integrable hs)]
  exact tsum_congr (fun i => (h i).2)

/-- The row and column sums of the rounded refinement give the two decompositions
of the point-mass measure at the join. -/
private theorem atomic_seam {n : ℕ} {μ : Measure (Space n)} [SigmaFinite μ]
    {r s : ℝ} {c d : ℕ → Space n} {a b e f : ℕ → Measure (Space n)}
    (hL : ∀ i, packet r (c i) (a i) (b i))
    (hR : ∀ i, packet s (d i) (e i) (f i))
    (hb : Measure.sum b = μ) (he : Measure.sum e = μ) :
    ∃ b' e' : ℕ → Measure (Space n),
      (∀ i, packet (r + 1) (c i) (a i) (b' i)) ∧
      (∀ i, packet (s + 1) (d i) (e' i) (f i)) ∧
      Measure.sum b' = Measure.sum e' ∧ SigmaFinite (Measure.sum b') ∧
      (∀ i, ∃ w : ℕ → ℝ≥0∞, ∃ x : ℕ → Space n, b' i = pointMeasure w x) ∧
      (∀ i, ∃ w : ℕ → ℝ≥0∞, ∃ x : ℕ → Space n, e' i = pointMeasure w x) := by
  obtain ⟨g, hgL, hgR⟩ := common_refinement μ b e hb he
  let α k := g (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
  have ha : Measure.sum α = μ := by
    change Measure.sum ((fun k : ℕ × ℕ => g k.1 k.2) ∘ Nat.pairEquiv.symm) = μ
    rw [Measure.sum_comp_equiv, ← Measure.sum_sum]
    simpa only [hgL] using hb
  let : SigmaFinite (Measure.sum α) := ha ▸ inferInstanceAs (SigmaFinite μ)
  have ha_fin (k : ℕ) : α k univ < ∞ := by
    let i := (Nat.pairEquiv.symm k).1
    let j := (Nat.pairEquiv.symm k).2
    have hle : g i j ≤ b i := hgL i ▸ Measure.le_sum (g i) j
    exact (hle univ).trans_lt ((hL i).2.1 ▸ (hL i).1)
  obtain ⟨β, S, hS, hsf, hS₀, hβ, hball⟩ := round_pieces α ha_fin
  let v (i j : ℕ) := β (Nat.pairEquiv (i, j))
  have hv i j : v i j univ = g i j univ ∧ moment (v i j) = moment (g i j) := by
    simpa [v, α] using hβ (Nat.pairEquiv (i, j))
  have hvs i j (x : Space n) (t : ℝ) (h0 : g i j (Metric.closedBall x t)ᶜ = 0) :
      v i j (Metric.closedBall x (t + 1))ᶜ = 0 := by
    exact hball (Nat.pairEquiv (i, j)) x t (by simpa [α] using h0)
  let b' i := Measure.sum (v i)
  let e' j := Measure.sum (fun i => v i j)
  have hL' i : packet (r + 1) (c i) (a i) (b' i) := by
    have h₁ := hL i
    have hbfin : b i univ < ∞ := h₁.2.1 ▸ h₁.1
    obtain ⟨hm, hmoment, hsupport⟩ := preserve_sum (g i) (v i)
      (hgL i ▸ hbfin) (hgL i ▸ h₁.2.2.2.2) (hv i)
      (fun j => hvs i j _ _ (support_mono (hgL i ▸ Measure.le_sum (g i) j) h₁.2.2.2.2))
    rw [hgL i] at hm hmoment
    exact ⟨h₁.1, h₁.2.1.trans hm.symm, h₁.2.2.1.trans hmoment.symm,
      (packet_mono_radius h₁ (by linarith)).2.2.2.1, hsupport⟩
  have hR' j : packet (s + 1) (d j) (e' j) (f j) := by
    have h₁ := hR j
    obtain ⟨hm, hmoment, hsupport⟩ := preserve_sum (fun i => g i j) (fun i => v i j)
      (hgR j ▸ h₁.1) (hgR j ▸ h₁.2.2.2.1) (fun i => hv i j)
      (fun i => hvs i j _ _ (support_mono (hgR j ▸ Measure.le_sum (fun i => g i j) i) h₁.2.2.2.1))
    rw [hgR j] at hm hmoment
    exact ⟨hm ▸ h₁.1, hm.trans h₁.2.1, hmoment.trans h₁.2.2.1, hsupport,
      (packet_mono_radius h₁ (by linarith)).2.2.2.2⟩
  have hsumL : Measure.sum b' = Measure.sum β := by
    change Measure.sum (fun i => Measure.sum (v i)) = Measure.sum β
    rw [Measure.sum_sum]
    exact Measure.sum_comp_equiv Nat.pairEquiv β
  have hsumR : Measure.sum e' = Measure.sum b' := (Measure.sum_comm v).symm
  refine ⟨b', e', hL', hR', hsumR.symm, hsumL ▸ hsf, ?_, ?_⟩
  · intro i
    exact pointMeasure_of_support _ hS (support_mono (hsumL ▸ Measure.le_sum b' i) hS₀)
  · intro j
    exact pointMeasure_of_support _ hS (support_mono (hsumR.trans hsumL ▸ Measure.le_sum e' j) hS₀)

private theorem balanced_refl {n : ℕ} (μ : Distribution n) : balanced μ μ := by
  classical
  let m := μ.val
  let : SigmaFinite m := μ.property
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq (Space n)
  let c k := x (Nat.pairEquiv.symm k).2
  let t k := spanningSets m (Nat.pairEquiv.symm k).1 ∩ Metric.closedBall (c k) 1
  have ht (k : ℕ) : MeasurableSet (t k) :=
    (measurableSet_spanningSets m _).inter Metric.isClosed_closedBall.measurableSet
  have hc : (⋃ k, t k) = univ := by
    apply eq_univ_of_forall
    intro y
    have hcov : y ∈ ⋃ j, spanningSets m j := by simp only [iUnion_spanningSets, mem_univ]
    obtain ⟨j, hj⟩ := mem_iUnion.mp hcov
    obtain ⟨i, hi⟩ := hx.exists_dist_lt y zero_lt_one
    refine mem_iUnion.mpr ⟨Nat.pairEquiv (j, i), ?_⟩
    simpa [t, c, Metric.mem_closedBall, dist_comm (x i) y] using (show
      y ∈ spanningSets m j ∧ dist y (x i) ≤ 1 from ⟨hj, hi.le⟩)
  let a k := m.restrict (disjointed t k)
  have hab : Measure.sum a = m := by
    ext1 u hu
    rw [Measure.sum_apply _ hu]
    simp_rw [a, Measure.restrict_apply hu]
    rw [← measure_iUnion]
    · rw [← inter_iUnion, iUnion_disjointed, hc, inter_univ]
    · intro i j hij
      exact (disjoint_disjointed t hij).mono inter_subset_right inter_subset_right
    · exact fun k => hu.inter (MeasurableSet.disjointed ht k)
  refine ⟨1, zero_lt_one, c, a, a, hab, hab, ?_⟩
  intro k
  have hsub : disjointed t k ⊆ t k := disjointed_subset _ _
  have hfinite : a k univ < ∞ := by
    change m.restrict (disjointed t k) univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (hsub.trans inter_subset_left)).trans_lt
      (measure_spanningSets_lt_top m _)
  have hsupport : a k (Metric.closedBall (c k) 1)ᶜ = 0 := by
    change m.restrict (disjointed t k) (Metric.closedBall (c k) 1)ᶜ = 0
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl,
      Disjoint.inter_eq (disjoint_compl_left_iff_subset.mpr (hsub.trans inter_subset_right)),
      measure_empty]
  exact ⟨hfinite, rfl, rfl, hsupport, hsupport⟩

private theorem network_single {n : ℕ} {μ ν : Distribution n} (h : balanced μ ν) :
    network μ ν := by
  obtain ⟨r, hr, c, a, b, ha, hb, hp⟩ := h
  exact ⟨0, r, hr, fun _ => c, fun _ => a, fun _ => b, ha, hb, fun _ _ => hp,
    fun _ ht => (Nat.not_lt_zero _ ht).elim⟩

private theorem network_tail {n : ℕ} {μ ν ξ : Distribution n}
    (h : network μ ν) (h' : balanced ν ξ) : network μ ξ := by
  obtain ⟨k, r, hr, c, a, b, ha, hb, hp, hs⟩ := h
  obtain ⟨s, hspos, d, e, f, he, hf, hq⟩ := h'
  let : SigmaFinite ν.val := ν.property
  obtain ⟨b', e', hL, hR, hab, hsfin, hAtomL, hAtomR⟩ := atomic_seam (hp k le_rfl) hq hb he
  let C j := if j ≤ k then c j else d
  let A j := if j ≤ k then a j else e'
  let B j := if j < k then b j else if j = k then b' else f
  have hradL : r + 1 ≤ max r s + 1 := add_le_add_left (le_max_left r s) _
  have hradR : s + 1 ≤ max r s + 1 := add_le_add_left (le_max_right r s) _
  refine ⟨k + 1, max r s + 1, by linarith [le_max_left r s],
    C, A, B, by simpa [A] using ha, by simpa [B] using hf, ?_, ?_⟩
  · intro j hj i
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · simpa [C, A, B, hlt, hlt.le] using packet_mono_radius (hp j hlt.le i)
        (by linarith [le_max_left r s] : r ≤ max r s + 1)
    · simpa [C, A, B] using packet_mono_radius (hL i) hradL
    · simpa [C, A, B, hgt.not_ge, hgt.ne', hgt.not_gt] using packet_mono_radius (hR i) hradR
  · intro j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · have hjk : j + 1 ≤ k := hlt
      simpa [A, B, hlt, hjk] using hs j hlt
    · simpa [A, B] using And.intro hab (And.intro hsfin (And.intro hAtomL hAtomR))

private theorem chain_network {n : ℕ} {μ ν : Distribution n}
    (h : Relation.ReflTransGen balanced μ ν) : network μ ν := by
  induction h with
  | refl => exact network_single (balanced_refl μ)
  | tail _ h ih => exact network_tail ih h

private theorem network_chain {n : ℕ} {μ ν : Distribution n}
    (h : network μ ν) : Relation.ReflTransGen balanced μ ν := by
  obtain ⟨k, r, hr, c, a, b, ha, hb, hp, hs⟩ := h
  induction k generalizing ν with
  | zero =>
    exact Relation.ReflTransGen.single ⟨r, hr, c 0, a 0, b 0, ha, hb, hp 0 le_rfl⟩
  | succ k ih =>
    obtain ⟨heq, hfin, _, _⟩ := hs k (Nat.lt_succ_self _)
    let mid : Distribution n := ⟨Measure.sum (b k), hfin⟩
    exact (ih (ν := mid) rfl (fun j hj => hp j (hj.trans (Nat.le_succ _)))
      (fun j hj => hs j (hj.trans (Nat.lt_succ_self _)))).tail
        ⟨r, hr, c (k + 1), a (k + 1), b (k + 1), heq.symm, hb, hp (k + 1) le_rfl⟩

end OMA.S_mo_201745

theorem OMA.solution : type_of% @OMA.S_mo_201745.main := by
  intro n μ ν
  constructor <;> intro h ε hε
  · obtain ⟨a, b, hc, htv⟩ := h ε hε
    exact ⟨a, b, OMA.S_mo_201745.chain_network hc, htv⟩
  · obtain ⟨a, b, hn, htv⟩ := h ε hε
    exact ⟨a, b, OMA.S_mo_201745.network_chain hn, htv⟩
