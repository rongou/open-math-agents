import OMAStatements.S_mo_418768
import Mathlib
-- Credit: @pankajarm

namespace OMA.X89W1C

open MeasureTheory

lemma part1 (N : ℕ) (B : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (s k l : ℝ)
    (hB : MeasurableSet B) (hu : Measurable u) (hkl : k < l) :
    2 * ENNReal.ofReal (l - k) * OMA.S_mo_418768.levelSetInteraction B u ((N : ℝ) + s) k l ≤
      OMA.S_mo_418768.gagliardoSeminorm B u ((N : ℝ) + s) := by
  unfold OMA.S_mo_418768.gagliardoSeminorm OMA.S_mo_418768.levelSetInteraction
  set p : ℝ := (N : ℝ) + s
  set E := {x ∈ B | u x < k} with hEdef
  set F := {y ∈ B | l < u y} with hFdef
  have hE : MeasurableSet E := hB.inter (measurableSet_lt hu measurable_const)
  have hF : MeasurableSet F := hB.inter (measurableSet_lt measurable_const hu)
  have hdisj : Disjoint E F := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hpt : ∀ x y, (u x < k ∧ l < u y) ∨ (l < u x ∧ u y < k) →
      ENNReal.ofReal (l - k) * ENNReal.ofReal (1 / ‖x - y‖ ^ p) ≤
        ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p) := by
    intro x y h
    rw [← ENNReal.ofReal_mul (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_one_div |u x - u y|]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hK : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin N) =>
      ENNReal.ofReal (1 / ‖x - y‖ ^ p)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div measurable_const
    exact ((measurable_fst.sub measurable_snd).norm).pow_const p
  have step1 : ∫⁻ x in E, ∫⁻ y in F, ENNReal.ofReal (l - k) * ENNReal.ofReal (1 / ‖x - y‖ ^ p)
      ≤ ∫⁻ x in E, ∫⁻ y in B, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p) := by
    apply setLIntegral_mono' hE
    intro x hx
    calc _ ≤ ∫⁻ y in F, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p) :=
          setLIntegral_mono' hF (fun y hy => hpt x y (Or.inl ⟨hx.2, hy.2⟩))
      _ ≤ _ := lintegral_mono_set (fun y hy => hy.1)
  have step2 : ∫⁻ x in F, ∫⁻ y in E, ENNReal.ofReal (l - k) * ENNReal.ofReal (1 / ‖x - y‖ ^ p)
      ≤ ∫⁻ x in F, ∫⁻ y in B, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p) := by
    apply setLIntegral_mono' hF
    intro x hx
    calc _ ≤ ∫⁻ y in E, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p) :=
          setLIntegral_mono' hE (fun y hy => hpt x y (Or.inr ⟨hx.2, hy.2⟩))
      _ ≤ _ := lintegral_mono_set (fun y hy => hy.1)
  have swap : ∫⁻ x in F, ∫⁻ y in E, ENNReal.ofReal (1 / ‖x - y‖ ^ p) =
      ∫⁻ x in E, ∫⁻ y in F, ENNReal.ofReal (1 / ‖x - y‖ ^ p) := by
    rw [lintegral_lintegral_swap hK.aemeasurable]
    congr 1; ext x; congr 1; ext y
    rw [norm_sub_rev]
  have hsplit : (∫⁻ x in E, ∫⁻ y in B, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p)) +
      ∫⁻ x in F, ∫⁻ y in B, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p) ≤
      ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p) := by
    rw [← lintegral_union hF hdisj]
    exact lintegral_mono_set (Set.union_subset (fun x hx => hx.1) (fun x hx => hx.1))
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at step1 step2
  rw [swap] at step2
  rw [two_mul, add_mul]
  exact le_trans (add_le_add step1 step2) hsplit

end OMA.X89W1C

namespace OMA.X89W1C

open MeasureTheory

noncomputable def psi (t : ℝ) : ℝ := |t - round t|

lemma psi_periodic (t : ℝ) (m : ℤ) : psi (t + m) = psi t := by
  unfold psi
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma psi_lip (a b : ℝ) : |psi a - psi b| ≤ |a - b| := by
  unfold psi
  have h1 := round_le a (round b)
  have h2 := round_le b (round a)
  rw [abs_sub_le_iff]
  constructor
  · calc |a - round a| - |b - round b| ≤ |a - round b| - |b - round b| := by linarith
      _ ≤ |a - round b - (b - round b)| := abs_sub_abs_le_abs_sub _ _
      _ = |a - b| := by ring_nf
  · calc |b - round b| - |a - round a| ≤ |b - round a| - |a - round a| := by linarith
      _ ≤ |b - round a - (a - round a)| := abs_sub_abs_le_abs_sub _ _
      _ = |a - b| := by rw [abs_sub_comm]; ring_nf

lemma psi_cont : Continuous psi := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) (f := psi) _).continuous
  intro a b
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact psi_lip a b

lemma psi_lo (r : ℝ) (h0 : 0 ≤ r) (h : r < 1 / 2) : psi r = r := by
  unfold psi
  rw [round_eq, show ⌊r + 1 / 2⌋ = 0 from Int.floor_eq_iff.2 ⟨by push_cast; linarith,
    by push_cast; linarith⟩]
  simp [abs_of_nonneg h0]

lemma psi_hi (r : ℝ) (h0 : 1 / 2 ≤ r) (h : r < 1) : psi r = 1 - r := by
  unfold psi
  rw [round_eq, show ⌊r + 1 / 2⌋ = 1 from Int.floor_eq_iff.2 ⟨by push_cast; linarith,
    by push_cast; linarith⟩]
  push_cast
  rw [abs_of_neg (by linarith)]
  ring

lemma psi_mid (t : ℝ) (m : ℤ) (h1 : 3 / 8 < t - m) (h2 : t - m < 5 / 8) : 3 / 8 < psi t := by
  have := psi_periodic (t - m) m
  rw [sub_add_cancel] at this
  rw [this]
  by_cases h : t - m < 1 / 2
  · rw [psi_lo _ (by linarith) h]; exact h1
  · rw [psi_hi _ (by linarith) (by linarith)]; linarith

lemma vol_periodic (A : Set ℝ) (hA : MeasurableSet A)
    (hper : ∀ (t : ℝ) (m : ℤ), t + m ∈ A ↔ t ∈ A) (n : ℕ) :
    volume (A ∩ Set.Ico 0 (n : ℝ)) = n * volume (A ∩ Set.Ico 0 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : A ∩ Set.Ico 0 ((n + 1 : ℕ) : ℝ) =
        (A ∩ Set.Ico 0 (n : ℝ)) ∪ ((fun t => t + (-(n : ℝ))) ⁻¹' (A ∩ Set.Ico 0 1)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union, Set.mem_preimage]
      have := hper (t + -(n : ℝ)) n
      push_cast at this ⊢
      rw [show t + -(n : ℝ) + n = t by ring] at this
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hc : t < n
        · exact Or.inl ⟨h1, h2, hc⟩
        · exact Or.inr ⟨this.1 h1, by linarith, by linarith⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h2, by linarith⟩
        · refine ⟨this.2 h1, ?_, by linarith⟩
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
    have hdisj : Disjoint (A ∩ Set.Ico 0 (n : ℝ))
        ((fun t => t + (-(n : ℝ))) ⁻¹' (A ∩ Set.Ico 0 1)) := by
      rw [Set.disjoint_left]
      rintro t ⟨_, _, h1⟩ ⟨_, h2, _⟩
      linarith
    rw [hsplit, measure_union hdisj ((hA.inter measurableSet_Ico).preimage (measurable_add_const _)),
      measure_preimage_add_right, ih]
    push_cast
    ring

end OMA.X89W1C

namespace OMA.X89W1C

open MeasureTheory

lemma volA : volume ({t | psi t < 1 / 8} ∩ Set.Ico 0 1) = ENNReal.ofReal (1 / 4) := by
  have : {t | psi t < 1 / 8} ∩ Set.Ico 0 1 = Set.Ico 0 (1 / 8) ∪ Set.Ioo (7 / 8) 1 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : t < 1 / 2
      · rw [psi_lo t h2 h] at h1; exact Or.inl ⟨h2, h1⟩
      · rw [psi_hi t (by linarith) h3] at h1; exact Or.inr ⟨by linarith, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by rw [psi_lo t h1 (by linarith)]; exact h2, h1, by linarith⟩
      · exact ⟨by rw [psi_hi t (by linarith) h2]; linarith, by linarith, h2⟩
  rw [this, measure_union _ measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  · norm_num
  · rw [Set.disjoint_left]
    rintro t ⟨_, h1⟩ ⟨h2, _⟩
    linarith

lemma volB : volume ({t | 3 / 8 < psi t} ∩ Set.Ico 0 1) = ENNReal.ofReal (1 / 4) := by
  have : {t | 3 / 8 < psi t} ∩ Set.Ico 0 1 = Set.Ioo (3 / 8) (5 / 8) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : t < 1 / 2
      · rw [psi_lo t h2 h] at h1; exact ⟨h1, by linarith⟩
      · rw [psi_hi t (by linarith) h3] at h1; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linarith, by linarith⟩
      by_cases h : t < 1 / 2
      · rw [psi_lo t (by linarith) h]; exact h1
      · rw [psi_hi t (by linarith) (by linarith)]; linarith
  rw [this, Real.volume_Ioo]
  norm_num

lemma vol_scaled (A : Set ℝ) (hA : MeasurableSet A)
    (hper : ∀ (t : ℝ) (m : ℤ), t + m ∈ A ↔ t ∈ A) (n : ℕ) (hn : 1 ≤ n)
    (h4 : volume (A ∩ Set.Ico 0 1) = ENNReal.ofReal (1 / 4)) :
    volume ((fun x : ℝ => (n : ℝ) / 2 * x + n / 2) ⁻¹' (A ∩ Set.Ioo 0 n)) =
      ENNReal.ofReal (1 / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (fun x : ℝ => (n : ℝ) / 2 * x + n / 2) ⁻¹' (A ∩ Set.Ioo 0 n) =
      (fun x : ℝ => (n : ℝ) / 2 * x) ⁻¹' ((fun t => t + (n : ℝ) / 2) ⁻¹' (A ∩ Set.Ioo 0 n)) := rfl
  rw [e, Real.volume_preimage_mul_left (by positivity), measure_preimage_add_right,
    measure_congr ((Filter.EventuallyEq.refl _ A).inter (Ioo_ae_eq_Ico (μ := volume))),
    vol_periodic A hA hper n, h4, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by positivity)]
  field_simp
  ring

lemma perA : ∀ (t : ℝ) (m : ℤ), t + m ∈ {t | psi t < 1 / 8} ↔ t ∈ {t | psi t < 1 / 8} := by
  intro t m
  simp only [Set.mem_setOf_eq, psi_periodic]

lemma perB : ∀ (t : ℝ) (m : ℤ), t + m ∈ {t | 3 / 8 < psi t} ↔ t ∈ {t | 3 / 8 < psi t} := by
  intro t m
  simp only [Set.mem_setOf_eq, psi_periodic]

end OMA.X89W1C

namespace OMA.X89W1C

open MeasureTheory

lemma gag_fin (u : ℝ → ℝ) (L s : ℝ) (hL : 0 ≤ L) (hs1 : s < 1)
    (hu : ∀ x y, |u x - u y| ≤ L * |x - y|) :
    OMA.S_mo_418768.gagliardoSeminorm (Metric.ball (0 : ℝ) 1) u (1 + s) < ⊤ := by
  unfold OMA.S_mo_418768.gagliardoSeminorm
  set g : ℝ → ENNReal := fun z => ENNReal.ofReal (L * |z| ^ (-s))
  have hint : IntegrableOn (fun z : ℝ => L * |z| ^ (-s)) (Metric.ball 0 2) volume := by
    apply integrableOn_ball_of_norm_le_rpow (E := ℝ) (μ := volume) (by simp) (α := s)
      (by simpa using hs1)
    · exact Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · exact (measurable_const.mul (continuous_abs.measurable.pow_const _)).aestronglyMeasurable
  have hC : ∫⁻ z in Metric.ball 0 2, g z < ⊤ := hint.setLIntegral_lt_top
  have hpt : ∀ x y : ℝ, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) ≤ g (x - y) := by
    intro x y
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs]
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, abs_zero, zero_div]; positivity
    · have hd : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
      calc |u x - u y| / |x - y| ^ (1 + s) ≤ L * |x - y| / |x - y| ^ (1 + s) :=
            div_le_div_of_nonneg_right (hu x y) (by positivity)
        _ = L * |x - y| ^ (-s) := by
            rw [Real.rpow_add hd, Real.rpow_one, Real.rpow_neg hd.le]
            field_simp
  have hinner : ∀ x ∈ Metric.ball (0 : ℝ) 1,
      ∫⁻ y in Metric.ball (0 : ℝ) 1, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 + s)) ≤
        ∫⁻ z in Metric.ball 0 2, g z := by
    intro x hx
    calc _ ≤ ∫⁻ y in Metric.ball (0 : ℝ) 1, (Metric.ball (0 : ℝ) 2).indicator g (x - y) := by
          apply setLIntegral_mono' measurableSet_ball
          intro y hy
          rw [Set.indicator_of_mem]
          · exact hpt x y
          · rw [mem_ball_zero_iff] at hx hy ⊢
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ < 2 := by linarith
      _ ≤ ∫⁻ y, (Metric.ball (0 : ℝ) 2).indicator g (x - y) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ z, (Metric.ball (0 : ℝ) 2).indicator g z :=
          lintegral_sub_left_eq_self (fun z => (Metric.ball (0 : ℝ) 2).indicator g z) x
      _ = ∫⁻ z in Metric.ball 0 2, g z := lintegral_indicator measurableSet_ball _
  calc _ ≤ ∫⁻ x in Metric.ball (0 : ℝ) 1, ∫⁻ z in Metric.ball 0 2, g z :=
        setLIntegral_mono' measurableSet_ball hinner
    _ = (∫⁻ z in Metric.ball 0 2, g z) * volume (Metric.ball (0 : ℝ) 1) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top hC measure_ball_lt_top

lemma inner_core (n s x a : ℝ) (hn : 0 < n) (hs : 0 < s) (Fset : Set ℝ)
    (hsub : Set.Ioo a (a + 1 / (2 * n)) ⊆ Fset)
    (hdist : ∀ y ∈ Set.Ioo a (a + 1 / (2 * n)), |x - y| ≤ 3 / (2 * n) ∧ 0 < |x - y|) :
    ENNReal.ofReal (1 / (3 / (2 * n)) ^ (1 + s)) * ENNReal.ofReal (1 / (2 * n)) ≤
      ∫⁻ y in Fset, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
  calc _ = ∫⁻ y in Set.Ioo a (a + 1 / (2 * n)), ENNReal.ofReal (1 / (3 / (2 * n)) ^ (1 + s)) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        congr 2
        ring
    _ ≤ ∫⁻ y in Set.Ioo a (a + 1 / (2 * n)), ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro y hy
        obtain ⟨h1, h2⟩ := hdist y hy
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_eq_abs]
        apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos h2 _)
        exact Real.rpow_le_rpow h2.le h1 (by linarith)
    _ ≤ _ := lintegral_mono_set hsub

lemma phi_bounds (n c y : ℝ) (hn : 0 < n) (h1 : 2 / n * c - 1 < y)
    (h2 : y < 2 / n * c - 1 + 1 / (2 * n)) : c < n / 2 * y + n / 2 ∧ n / 2 * y + n / 2 < c + 1 / 4 := by
  have e : n / 2 * y + n / 2 - c = n / 2 * (y - (2 / n * c - 1)) := by field_simp; ring
  have p1 : 0 < y - (2 / n * c - 1) := by linarith
  have p2 : y - (2 / n * c - 1) < 1 / (2 * n) := by linarith
  have q : n / 2 * (1 / (2 * n)) = 1 / 4 := by field_simp; ring
  constructor
  · have := mul_pos (by positivity : 0 < n / 2) p1
    linarith
  · have := mul_lt_mul_of_pos_left p2 (by positivity : 0 < n / 2)
    linarith

end OMA.X89W1C

namespace OMA.X89W1C

open MeasureTheory

lemma part2 (s k l M : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hkl : k < l) :
    ∃ u : ℝ → ℝ,
      Measurable u ∧
      OMA.S_mo_418768.gagliardoSeminorm (Metric.ball (0 : ℝ) 1) u (1 + s) < ⊤ ∧
      volume {x ∈ Metric.ball (0 : ℝ) 1 | u x < k} = ENNReal.ofReal (1 / 2) ∧
      volume {y ∈ Metric.ball (0 : ℝ) 1 | l < u y} = ENNReal.ofReal (1 / 2) ∧
      ENNReal.ofReal M <
        OMA.S_mo_418768.levelSetInteraction (Metric.ball (0 : ℝ) 1) u (1 + s) k l := by
  set Y : ℝ := 6 * |M| + 1 with hY
  have hY0 : 0 < Y := by positivity
  set n : ℕ := ⌈3 / 2 * Y ^ s⁻¹⌉₊ + 1 with hndef
  have hn1 : 1 ≤ n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnY : 3 / 2 * Y ^ s⁻¹ ≤ n := by
    have := Nat.le_ceil (3 / 2 * Y ^ s⁻¹)
    rw [hndef]; push_cast; linarith
  set φ : ℝ → ℝ := fun x => (n : ℝ) / 2 * x + n / 2 with hφ
  set u : ℝ → ℝ := fun x => k + (l - k) * (4 * psi (φ x) - 1 / 2) with hu
  have hlk : 0 < l - k := by linarith
  have hball : ∀ x : ℝ, x ∈ Metric.ball (0 : ℝ) 1 ↔ φ x ∈ Set.Ioo 0 (n : ℝ) := by
    intro x
    rw [Real.ball_eq_Ioo]
    simp only [Set.mem_Ioo, hφ]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  have hEset : {x ∈ Metric.ball (0 : ℝ) 1 | u x < k} =
      φ ⁻¹' ({t | psi t < 1 / 8} ∩ Set.Ioo 0 (n : ℝ)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, hball, hu]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by nlinarith⟩
  have hFset : {y ∈ Metric.ball (0 : ℝ) 1 | l < u y} =
      φ ⁻¹' ({t | 3 / 8 < psi t} ∩ Set.Ioo 0 (n : ℝ)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, hball, hu]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by nlinarith⟩
  have hmA : MeasurableSet {t : ℝ | psi t < 1 / 8} := measurableSet_lt psi_cont.measurable measurable_const
  have hmB : MeasurableSet {t : ℝ | 3 / 8 < psi t} := measurableSet_lt measurable_const psi_cont.measurable
  have hvE : volume {x ∈ Metric.ball (0 : ℝ) 1 | u x < k} = ENNReal.ofReal (1 / 2) := by
    rw [hEset]; exact vol_scaled _ hmA perA n hn1 volA
  have hvF : volume {y ∈ Metric.ball (0 : ℝ) 1 | l < u y} = ENNReal.ofReal (1 / 2) := by
    rw [hFset]; exact vol_scaled _ hmB perB n hn1 volB
  refine ⟨u, ?_, ?_, hvE, hvF, ?_⟩
  · exact (continuous_const.add (continuous_const.mul ((continuous_const.mul
      (psi_cont.comp (by fun_prop))).sub continuous_const))).measurable
  · apply gag_fin u (4 * (l - k) * (n / 2)) s (by positivity) hs1
    intro x y
    simp only [hu, hφ]
    have := psi_lip (n / 2 * x + n / 2) (n / 2 * y + n / 2)
    have e1 : k + (l - k) * (4 * psi (n / 2 * x + n / 2) - 1 / 2) -
        (k + (l - k) * (4 * psi (n / 2 * y + n / 2) - 1 / 2)) =
        4 * (l - k) * (psi (n / 2 * x + n / 2) - psi (n / 2 * y + n / 2)) := by ring
    have e2 : n / 2 * x + n / 2 - (n / 2 * y + n / 2) = n / 2 * (x - y) := by ring
    rw [e1, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * (l - k))]
    rw [e2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < n / 2)] at this
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 4 * (l - k))
    linarith
  · unfold OMA.S_mo_418768.levelSetInteraction
    set c0 : ENNReal := ENNReal.ofReal (1 / (3 / (2 * n)) ^ (1 + s)) *
      ENNReal.ofReal (1 / (2 * n))
    have hlow : ∀ x ∈ {x ∈ Metric.ball (0 : ℝ) 1 | u x < k},
        c0 ≤ ∫⁻ y in {y ∈ Metric.ball (0 : ℝ) 1 | l < u y}, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
      intro x hx
      rw [hEset] at hx
      obtain ⟨hx1, hx2, hx3⟩ := hx
      simp only [Set.mem_setOf_eq] at hx1
      set t := φ x with ht
      set j := round t with hj
      have hjt : |t - j| < 1 / 8 := hx1
      rw [abs_lt] at hjt
      have hj0 : (0 : ℝ) ≤ j := by
        have : (-1 : ℤ) < j := by exact_mod_cast (by linarith : (-1 : ℝ) < j)
        exact_mod_cast (by omega : (0 : ℤ) ≤ j)
      -- choose c and m
      obtain ⟨c, m, hc0, hcn, hcm1, hcm2, hd1, hd2⟩ : ∃ (c : ℝ) (m : ℤ), 0 ≤ c ∧ c + 1 / 4 ≤ n ∧
          c - m = 3 / 8 ∧ True ∧ (∀ r, c < r → r < c + 1 / 4 → |t - r| ≤ 3 / 4) ∧
          (∀ r, c < r → r < c + 1 / 4 → 1 / 4 < |t - r|) := by
        by_cases hcase : (j : ℝ) + 1 ≤ n
        · refine ⟨j + 3 / 8, j, by linarith, by linarith, by ring, trivial, ?_, ?_⟩
          · intro r h1 h2; rw [abs_le]; constructor <;> linarith
          · intro r h1 h2; rw [lt_abs]; right; linarith
        · have hjn : (j : ℝ) = n := by
            have a1 : (n : ℤ) - 1 < j := by
              have : ((n : ℤ) : ℝ) - 1 < j := by push_cast; linarith
              exact_mod_cast this
            have a2 : j < (n : ℤ) + 1 := by
              have : (j : ℝ) < ((n : ℤ) : ℝ) + 1 := by push_cast; linarith
              exact_mod_cast this
            have : j = (n : ℤ) := by omega
            rw [this]; push_cast; rfl
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          refine ⟨j - 5 / 8, j - 1, by linarith, by linarith, by push_cast; ring, trivial, ?_, ?_⟩
          · intro r h1 h2; rw [abs_le]; constructor <;> linarith
          · intro r h1 h2; rw [lt_abs]; left; linarith
      apply inner_core (n : ℝ) s x (2 / n * c - 1) hn hs0
      · intro y hy
        obtain ⟨b1, b2⟩ := phi_bounds n c y hn hy.1 hy.2
        rw [hFset]
        refine ⟨?_, ?_, ?_⟩
        · show 3 / 8 < psi (φ y)
          exact psi_mid _ m (by simp only [hφ]; linarith) (by simp only [hφ]; linarith)
        · show 0 < φ y
          simp only [hφ]; linarith
        · show φ y < n
          simp only [hφ]; linarith
      · intro y hy
        obtain ⟨b1, b2⟩ := phi_bounds n c y hn hy.1 hy.2
        have hxy : x - y = 2 / n * (t - φ y) := by
          simp only [ht, hφ]; field_simp; ring
        have q1 := hd1 (φ y) b1 b2
        have q2 := hd2 (φ y) b1 b2
        rw [hxy, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / n)]
        constructor
        · calc 2 / n * |t - φ y| ≤ 2 / n * (3 / 4) :=
                mul_le_mul_of_nonneg_left q1 (by positivity)
            _ = 3 / (2 * n) := by field_simp; ring
        · have : (0 : ℝ) < |t - φ y| := by linarith
          positivity
    calc ENNReal.ofReal M < c0 * ENNReal.ofReal (1 / 2) := by
          simp only [c0]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have hX : 0 < 2 * (n : ℝ) / 3 := by positivity
          have e : 1 / (3 / (2 * (n : ℝ))) ^ (1 + s) * (1 / (2 * n)) * (1 / 2) =
              (2 * (n : ℝ) / 3) ^ s / 6 := by
            rw [one_div, ← Real.inv_rpow (by positivity), inv_div, Real.rpow_add hX,
              Real.rpow_one]
            field_simp
            ring
          rw [e]
          have hb : Y ≤ (2 * (n : ℝ) / 3) ^ s := by
            calc Y = (Y ^ s⁻¹) ^ s := (Real.rpow_inv_rpow hY0.le hs0.ne').symm
              _ ≤ (2 * (n : ℝ) / 3) ^ s := by
                apply Real.rpow_le_rpow (by positivity) _ hs0.le
                linarith
          have : M ≤ |M| := le_abs_self M
          linarith
      _ = ∫⁻ x in {x ∈ Metric.ball (0 : ℝ) 1 | u x < k}, c0 := by
          rw [setLIntegral_const, hvE]
      _ ≤ _ := by
          apply setLIntegral_mono' _ hlow
          rw [hEset]
          exact (hmA.inter measurableSet_Ioo).preimage (by fun_prop)

end OMA.X89W1C

theorem OMA.solution : type_of% @OMA.S_mo_418768.main := by
  refine ⟨?_, ?_⟩
  · intro N B u s k l hB hu _ hkl
    exact OMA.X89W1C.part1 N B u s k l hB hu hkl
  · intro s k l M hs0 hs1 hkl
    exact OMA.X89W1C.part2 s k l M hs0 hs1 hkl
