import OMAReductions.R_mo_188161_R1

-- Credit: @longvvy

/-!
A projection of a cube cut in half along one coordinate is the union
of two translates of the projected half-box. Their intersection is exactly
the projection of the middle section, by convexity of each fiber.

Iterating this identity gives the required face average without a formula
for the volume of a zonotope. In codimension k the bound on the number of
sign patterns in one fiber is (4/3)^m / 2^k.
-/

open MeasureTheory Metric
open scoped Pointwise

namespace CubeFiber188161

noncomputable section

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- S lists the halved coordinates and I the coordinates fixed at zero.
private def rad (S I : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ I then 0 else if j ∈ S then 1 / 2 else 1

private def box (S I : Finset (Fin m)) : Set (Fin m → ℝ) :=
  Set.Icc (-rad S I) (rad S I)

private lemma mem_box {S I : Finset (Fin m)} {x : Fin m → ℝ} :
    x ∈ box S I ↔ ∀ j, |x j| ≤ rad S I j :=
  ⟨fun h j => abs_le.mpr ⟨h.1 j, h.2 j⟩, fun h =>
    ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩⟩

private lemma mem_cube {x : Fin m → ℝ} : x ∈ box ∅ ∅ ↔ ‖x‖ ≤ 1 := by
  simp only [mem_box, rad, Finset.notMem_empty, if_false,
    pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]

variable (q : (Fin m → ℝ) →ₗ[ℝ] E)

private def proj (S I : Finset (Fin m)) : Set E := q '' box S I

private lemma compact_proj (S I : Finset (Fin m)) : IsCompact (proj q S I) :=
  isCompact_Icc.image q.continuous_of_finiteDimensional

private lemma shift_iff (S I : Finset (Fin m)) (v : Fin m → ℝ) (c : E) :
    c ∈ q v +ᵥ proj q S I ↔ ∃ x, x - v ∈ box S I ∧ q x = c := by
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨v + y, by simpa using hy, by rw [map_add]; rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨q (x - v), ⟨_, hx, rfl⟩, ?_⟩
    change q v + q (x - v) = q x
    rw [map_sub]; abel

private lemma half_iff {S I : Finset (Fin m)} {j : Fin m}
    (hj : j ∉ S) (hi : j ∉ I) (a : ℝ) (ha : a = 1 / 2 ∨ a = -(1 / 2))
    (x : Fin m → ℝ) :
    x - Pi.single j a ∈ box (insert j S) I ↔ x ∈ box S I ∧ 0 ≤ a * x j := by
  rw [mem_box, mem_box]
  have off (l : Fin m) (hl : l ≠ j) :
      |(x - Pi.single j a : Fin m → ℝ) l| ≤ rad (insert j S) I l ↔ |x l| ≤ rad S I l := by
    simp [rad, hl]
  have on : |(x - Pi.single j a : Fin m → ℝ) j| ≤ rad (insert j S) I j ↔
      |x j| ≤ rad S I j ∧ 0 ≤ a * x j := by
    simp only [Pi.sub_apply, Pi.single_eq_same, rad, hi, hj, Finset.mem_insert_self,
      if_false, if_true, abs_le]
    rcases ha with rfl | rfl <;> constructor <;> intro h <;> constructor <;>
      first | constructor <;> linarith | linarith
  constructor
  · intro h
    exact ⟨fun l => if hl : l = j then hl.symm ▸ (on.mp (h j)).1
      else (off l hl).mp (h l), (on.mp (h j)).2⟩
  · rintro ⟨h, hx⟩ l
    by_cases hl : l = j
    · subst l
      exact on.mpr ⟨h j, hx⟩
    · exact (off l hl).mpr (h l)

section Volumes

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private lemma split_volume {S I : Finset (Fin m)} {j : Fin m}
    (hj : j ∉ S) (hi : j ∉ I) :
    2 * μ.real (proj q (insert j S) I) =
      μ.real (proj q S I) + μ.real (proj q S (insert j I)) := by
  let half := proj q (insert j S) I
  let side (a : ℝ) := q (Pi.single j a) +ᵥ half
  have hs (a : ℝ) (ha : a = 1 / 2 ∨ a = -(1 / 2)) (c : E) :
      c ∈ side a ↔ ∃ x ∈ box S I, 0 ≤ a * x j ∧ q x = c := by
    simp only [side, half, shift_iff, half_iff hj hi a ha, and_assoc]
  have pos := hs (1 / 2) (Or.inl rfl)
  have neg := hs (-(1 / 2)) (Or.inr rfl)
  have hu : side (1 / 2) ∪ side (-(1 / 2)) = proj q S I := by
    ext c
    rw [Set.mem_union, pos, neg]
    constructor
    · rintro (⟨x, hx, -, eq⟩ | ⟨x, hx, -, eq⟩) <;> exact ⟨x, hx, eq⟩
    · rintro ⟨x, hx, eq⟩
      rcases le_total 0 (x j) with h | h
      · exact Or.inl ⟨x, hx, by linarith, eq⟩
      · exact Or.inr ⟨x, hx, by linarith, eq⟩
  have middle (x : Fin m → ℝ) :
      x ∈ box S (insert j I) ↔ x ∈ box S I ∧ x j = 0 := by
    simp only [mem_box]
    constructor
    · intro h
      have hz : x j = 0 := by simpa [rad] using h j
      refine ⟨fun l => ?_, hz⟩
      by_cases hl : l = j
      · subst l
        simp [rad, hz, hi, hj]
      · simpa [rad, hl] using h l
    · rintro ⟨h, hz⟩ l
      by_cases hl : l = j
      · simp [hl, hz, rad]
      · simpa [rad, hl] using h l
  have he : side (1 / 2) ∩ side (-(1 / 2)) = proj q S (insert j I) := by
    ext c
    rw [Set.mem_inter_iff, pos, neg]
    constructor
    · rintro ⟨⟨x, hx, hpx, ex⟩, ⟨y, hy, hny, ey⟩⟩
      have cv : Convex ℝ (box S I ∩ q ⁻¹' {c}) :=
        (convex_Icc _ _).inter ((convex_singleton c).linear_preimage q)
      obtain ⟨z, ⟨hz, ez⟩, hz0⟩ := cv.isPreconnected.intermediate_value
        (show y ∈ box S I ∩ q ⁻¹' {c} from ⟨hy, ey⟩)
        (show x ∈ box S I ∩ q ⁻¹' {c} from ⟨hx, ex⟩)
        (continuous_apply j).continuousOn (show (0 : ℝ) ∈ Set.Icc (y j) (x j) from
          ⟨by linarith, by linarith⟩)
      exact ⟨z, (middle z).mpr ⟨hz, hz0⟩, ez⟩
    · rintro ⟨x, hx, eq⟩
      obtain ⟨h, hz⟩ := (middle x).mp hx
      exact ⟨⟨x, h, by simp [hz], eq⟩, ⟨x, h, by simp [hz], eq⟩⟩
  have hc (a : ℝ) : IsCompact (side a) :=
    (compact_proj q _ _).vadd _
  have hv (a : ℝ) : μ.real (side a) = μ.real half := by
    unfold side
    rw [measureReal_def, measure_vadd, measureReal_def]
  have hv' := measureReal_union_add_inter (μ := μ)
    (hc (-(1 / 2))).measurableSet (hc (1 / 2)).measure_ne_top (hc _).measure_ne_top
  rw [hu, he, hv, hv] at hv'
  rw [two_mul]
  exact hv'.symm

-- A uniform bound on the volumes of all projected central sections
-- propagates through each bisection with a factor of 3/4.
private lemma iterate_bound {b : ℝ}
    (hb : ∀ I : Finset (Fin m), 2 ^ I.card * μ.real (proj q ∅ I) < b)
    (S I : Finset (Fin m)) (hd : Disjoint S I) :
    2 ^ I.card * μ.real (proj q S I) < b * (3 / 4) ^ S.card := by
  induction S using Finset.induction_on generalizing I with
  | empty => simpa using hb I
  | @insert j S hj ih =>
    obtain ⟨hi, hd'⟩ := Finset.disjoint_insert_left.mp hd
    have ha := ih I hd'
    have hc := ih (insert j I) (Finset.disjoint_insert_right.mpr ⟨hj, hd'⟩)
    rw [Finset.card_insert_of_notMem hi, pow_succ] at hc
    rw [Finset.card_insert_of_notMem hj, pow_succ]
    have eq := congrArg (fun x : ℝ => (2 : ℝ) ^ I.card * x) (split_volume q μ hj hi)
    linarith only [ha, hc, eq]

end Volumes

private lemma half_proj :
    proj q Finset.univ ∅ = (1 / 2 : ℝ) • proj q ∅ ∅ := by
  ext c
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨q ((2 : ℝ) • x), ⟨_, ?_, rfl⟩, ?_⟩
    · apply mem_box.mpr
      intro j
      have hj : |x j| ≤ 1 / 2 := by simpa [rad] using mem_box.mp hx j
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, rad, Finset.notMem_empty, if_false]
      norm_num
      linarith
    · rw [map_smul, smul_smul]
      norm_num
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • x, mem_box.mpr (fun j => ?_), map_smul q _ _⟩
    have hj : |x j| ≤ 1 := by simpa [rad] using mem_box.mp hx j
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, rad, Finset.notMem_empty,
      Finset.mem_univ, if_false, if_true]
    norm_num
    linarith

private def corner (I : Finset (Fin m)) (w : I → Bool) : Fin m → ℝ :=
  fun j => if h : j ∈ I then (if w ⟨j,h⟩ then 1 else -1) else 0

private lemma on_face (I : Finset (Fin m)) (w : I → Bool) {c : E}
    (hc : c ∈ q (corner I w) +ᵥ proj q ∅ I) :
    ∃ z : Fin m → ℝ, q z = c ∧ ‖z‖ ≤ 1 ∧ ∀ j : I, z j = if w j then 1 else -1 := by
  obtain ⟨z, hz, eq⟩ := (shift_iff q ∅ I _ _).mp hc
  have hj (j : Fin m) (h : j ∈ I) : z j = if w ⟨j,h⟩ then 1 else -1 := by
    have ht : |z j - corner I w j| ≤ 0 := by simpa [rad, h] using mem_box.mp hz j
    simpa [corner, h] using sub_eq_zero.mp (abs_nonpos_iff.mp ht)
  refine ⟨z, eq, (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_, fun j => hj j j.property⟩
  intro j
  by_cases h : j ∈ I
  · rw [hj j h]
    split <;> norm_num
  · simpa [Real.norm_eq_abs, corner, rad, h] using mem_box.mp hz j

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

-- Count the signed faces containing a point of the quotient. The integral
-- of this multiplicity is the sum of the translated section volumes.
private lemma many_faces {n : ℕ} (I : Finset (Fin m))
    (hp : 0 < μ.real (proj q ∅ ∅))
    (h : (n : ℝ) * μ.real (proj q ∅ ∅) ≤ 2 ^ I.card * μ.real (proj q ∅ I)) :
    ∃ (w : Fin n → (I → Bool)) (c : E), Function.Injective w ∧
      ∀ i, ∃ z : Fin m → ℝ, q z = c ∧ ‖z‖ ≤ 1 ∧ ∀ j : I, z j = if w i j then 1 else -1 := by
  classical
  let face (w : I → Bool) := q (corner I w) +ᵥ proj q ∅ I
  let patterns (c : E) := Finset.univ.filter (fun w => c ∈ face w)
  have hc (w : I → Bool) : IsCompact (face w) := (compact_proj q ∅ I).vadd _
  have hs (w : I → Bool) : face w ⊆ proj q ∅ ∅ := by
    intro c hmem
    obtain ⟨z, eq, hz, -⟩ := on_face q I w hmem
    exact ⟨z, mem_cube.mpr hz, eq⟩
  obtain ⟨c, hmax⟩ := Nat.findGreatest_spec
    (P := fun b : ℕ => ∃ y : E, (patterns y).card = b)
    (Finset.card_le_univ (patterns 0)) ⟨0, rfl⟩
  have bound (y : E) : (patterns y).card ≤ (patterns c).card := by
    rw [hmax]
    exact Nat.le_findGreatest (Finset.card_le_univ (patterns y)) ⟨y, rfl⟩
  let f (w : I → Bool) := (face w).indicator (1 : E → ℝ)
  have hf (w : I → Bool) : Integrable (f w) μ :=
    (integrable_indicator_iff (hc w).measurableSet).mpr (integrableOn_const (hc w).measure_ne_top)
  have hle : (fun y => ∑ w, f w y) ≤
      (proj q ∅ ∅).indicator (fun _ : E => ((patterns c).card : ℝ)) := by
    intro y
    have hy : (∑ w, f w y) = ((patterns y).card : ℝ) := by
      simp [f, patterns, Set.indicator_apply, Finset.sum_boole]
    change (∑ w, f w y) ≤ _
    rw [hy]
    by_cases hm : y ∈ proj q ∅ ∅
    · rw [Set.indicator_of_mem hm]
      exact_mod_cast bound y
    · have hempty : patterns y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hm (hs w (Finset.mem_filter.mp hw).2)
      rw [Set.indicator_of_notMem hm, hempty]
      simp
  have hC := compact_proj q ∅ ∅
  have hint := integral_mono (integrable_finsetSum Finset.univ fun w _ => hf w)
    ((integrable_indicator_iff hC.measurableSet).mpr
      (integrableOn_const (μ := μ) hC.measure_ne_top)) hle
  have hv (w : I → Bool) : (∫ y, f w y ∂μ) = μ.real (proj q ∅ I) := by
    unfold f
    rw [integral_indicator_one (hc w).measurableSet]
    unfold face
    rw [measureReal_def, measure_vadd, measureReal_def]
  rw [integral_finsetSum _ fun w _ => hf w, integral_indicator_const _ hC.measurableSet] at hint
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul] at hint
  have hcard : n ≤ (patterns c).card := by
    have hh : (n : ℝ) ≤ (patterns c).card := by
      apply le_of_mul_le_mul_right _ hp
      exact h.trans (by rwa [mul_comm ((patterns c).card : ℝ)])
    exact_mod_cast hh
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := ↥(patterns c)) (by simpa using hcard)
  exact ⟨fun i => (e i).val, c, Subtype.val_injective.comp e.injective,
    fun i => on_face q I _ (Finset.mem_filter.mp (e i).property).2⟩

private lemma find_section [FiniteDimensional ℝ E] {n : ℕ}
    (hp : 0 < μ.real (proj q ∅ ∅))
    (h : (n : ℝ) * (3 / 4) ^ m ≤ (1 / 2 : ℝ) ^ Module.finrank ℝ E) :
    ∃ I : Finset (Fin m),
      (n : ℝ) * μ.real (proj q ∅ ∅) ≤ 2 ^ I.card * μ.real (proj q ∅ I) := by
  by_contra! bad
  have ht := iterate_bound q μ bad Finset.univ ∅ (by simp)
  rw [Finset.card_empty, pow_zero, one_mul, Finset.card_univ, Fintype.card_fin,
    half_proj, measureReal_def, Measure.addHaar_smul_of_nonneg μ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right h hp.le]

private lemma growth {n k : ℕ} (hn : 2 ≤ n) (hk : 3 * k ≤ m)
    (hm : 3 / Real.log (32 / 27) * Real.log n ≤ m) :
    (n : ℝ) * (3 / 4) ^ m ≤ (1 / 2 : ℝ) ^ k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log (32 / 27) := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ hl] at hm
  have ht : Real.log (32 / 27) = -(3 * Real.log (3 / 4)) + Real.log (1 / 2) := by
    rw [show (32 / 27 : ℝ) = (1 / 2) / (3 / 4) ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [ht] at hm
  have hk' : 3 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
  have hc := mul_le_mul_of_nonpos_right hk' (Real.log_nonpos
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hn'.ne' (by positivity), Real.log_pow, Real.log_pow]
  linarith only [hc, hm]

end

end CubeFiber188161

open CubeFiber188161

theorem OMA.solution : OMA.R_mo_188161_R1.H1 := by
  refine ⟨3 / Real.log (32 / 27), div_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  intro m n V _r hn _ _ hk hm _
  let : IsClosed (V : Set (Fin m → ℝ)) := V.closed_of_finiteDimensional
  let E := (Fin m → ℝ) ⧸ V
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hp : 0 < μ.real (proj V.mkQ ∅ ∅) := by
    have sub : ball (0 : E) 1 ⊆ proj V.mkQ ∅ ∅ := by
      intro c hc
      rw [mem_ball, dist_zero_right] at hc
      obtain ⟨x, hx, hnorm⟩ := Submodule.Quotient.norm_mk_lt c (sub_pos.mpr hc)
      exact ⟨x, mem_cube.mpr (by linarith), hx⟩
    exact lt_of_lt_of_le
      (ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_ne_top)
      (measureReal_mono sub (compact_proj V.mkQ ∅ ∅).measure_ne_top)
  obtain ⟨I, hI⟩ := find_section V.mkQ μ hp (growth hn hk hm)
  exact ⟨I, many_faces V.mkQ μ I hp hI⟩
