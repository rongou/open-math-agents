import OMAStatements.S_mo_210098
import Mathlib

-- Credit: @chaselario
-- Source: Richard Stanley, https://mathoverflow.net/questions/210098
-- Original reduction: use affine normalization by the mean and one plus
-- the mean absolute deviation. Only finite permutation averages occur
-- in the hypotheses; no proposed limit law or continuity is assumed.

namespace OMA.R_mo_210098_R1

open OMA.S_mo_210098 Filter Topology

-- The open threshold gap is essential: pointwise convergence is not
-- required at atoms. Take the right regularization of the upper envelope.
private lemma envelope (f : ℕ → ℝ → ℝ)
    (mono : ∀ n, Monotone (f n))
    (bounds : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1)
    (tails : ∀ R : ℝ, 0 < R → ∀ n, f n (-R) ≤ 1 / R ∧ 1 - 1 / R ≤ f n R)
    (spread : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ f n (-δ) ∧ f n δ ≤ 1 - δ)
    (gap : ∀ x y : ℝ, x < y → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ᶠ m in atTop, f m x ≤ f n y + ε) :
    ∃ F, IsNondegenerateCDF F ∧ ∀ t, ContinuousAt F t →
      Tendsto (fun n => f n t) atTop (𝓝 (F t)) := by
  let U := fun x : ℝ => {z : ℝ | ∃ y : ℝ, x < y ∧ ∀ᶠ n in atTop, f n y ≤ z}
  let F := fun x => sInf (U x)
  have ne (x : ℝ) : (U x).Nonempty :=
    ⟨1, x + 1, by linarith, Eventually.of_forall fun n => (bounds n _).2⟩
  have lower {x z : ℝ} (h : ∀ᶠ n in atTop, z ≤ f n x) : z ≤ F x := by
    apply le_csInf (ne x)
    rintro b ⟨y, hxy, hy⟩
    obtain ⟨n, hn, hn'⟩ := (h.and hy).exists
    exact hn.trans ((mono n hxy.le).trans hn')
  have bdd (x : ℝ) : BddBelow (U x) := by
    refine ⟨0, ?_⟩
    rintro b ⟨y, _, hy⟩
    obtain ⟨n, hn⟩ := hy.exists
    exact (bounds n y).1.trans hn
  have upper {x y z : ℝ} (hxy : x < y) (h : ∀ᶠ n in atTop, f n y ≤ z) :
      F x ≤ z := csInf_le (bdd x) ⟨y, hxy, h⟩
  have inc : Monotone F := by
    intro x y hxy
    apply le_csInf (ne y)
    rintro b ⟨z, hyz, hz⟩
    exact upper (hxy.trans_lt hyz) hz
  have unit (x : ℝ) : 0 ≤ F x ∧ F x ≤ 1 :=
    ⟨lower (Eventually.of_forall fun n => (bounds n _).1),
      upper (show x < x + 1 by linarith) (Eventually.of_forall fun n => (bounds n _).2)⟩
  have right (x : ℝ) : ContinuousWithinAt F (Set.Ici x) x := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ha.trans_le (inc hy)
    · intro b hb
      obtain ⟨z, ⟨y, hxy, hy⟩, hz⟩ := exists_lt_of_csInf_lt (ne x) hb
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)] with t ht
      exact (upper (show t < y from ht) hy).trans_lt hz
  have leftTail : Tendsto F atBot (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun x => ha.trans_le (unit x).1, ?_⟩
    intro a ha
    let R := 2 / a
    have hR : 0 < R := by unfold R; positivity
    have hsmall : 1 / R < a := by
      rw [div_lt_iff₀ hR]
      unfold R
      field_simp
      norm_num
    filter_upwards [eventually_lt_atBot (-R)] with x hx
    exact (upper hx (Eventually.of_forall fun n => (tails R hR n).1)).trans_lt hsmall
  have rightTail : Tendsto F atTop (𝓝 1) := by
    apply tendsto_order.mpr
    refine ⟨?_, fun a ha => Eventually.of_forall fun x => (unit x).2.trans_lt ha⟩
    intro a ha
    let R := 2 / (1 - a)
    have hp : 0 < 1 - a := by linarith
    have hR : 0 < R := by unfold R; positivity
    have hsmall : 1 / R < 1 - a := by
      rw [div_lt_iff₀ hR]
      unfold R
      field_simp
      norm_num
    filter_upwards [eventually_ge_atTop R] with x hx
    have hl : 1 - 1 / R ≤ F R := lower (Eventually.of_forall fun n => (tails R hR n).2)
    exact lt_of_lt_of_le (by linarith : a < F R) (inc hx)
  obtain ⟨δ, hδ, hd⟩ := spread
  have mid : 0 < F 0 ∧ F 0 < 1 := by
    have hl : δ ≤ F (-δ) := lower (hd.mono fun _ h => h.1)
    have hu : F 0 ≤ 1 - δ := upper hδ (hd.mono fun _ h => h.2)
    exact ⟨hδ.trans_le (hl.trans (inc (by linarith))), by linarith⟩
  refine ⟨F, ⟨inc, right, leftTail, rightTail, 0, mid⟩, ?_⟩
  intro t ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he : ∀ᶠ x in 𝓝[<] t, a < F x :=
      (ht.continuousWithinAt (s := Set.Iio t)).eventually (lt_mem_nhds ha)
    obtain ⟨x, hx, ht'⟩ := (he.and self_mem_nhdsWithin).exists
    obtain ⟨y, hxy, hyt⟩ := exists_between (show x < t from ht')
    filter_upwards [gap y t hyt ((F x - a) / 2) (by linarith)] with n hn
    have h := upper hxy hn
    linarith
  · intro b hb
    obtain ⟨z, ⟨y, hty, hy⟩, hz⟩ := exists_lt_of_csInf_lt (ne t) hb
    filter_upwards [hy] with n hn
    exact ((mono n hty.le).trans hn).trans_lt hz

-- Markov bounds for both tails are automatic in this normalization.
private lemma empirical (blocks : ℕ → ℕ) (c : ℕ → ℝ) :
    let s := fun n : ℕ => 1 +
      (∑ w : Equiv.Perm (Fin n), |(longest w (blocks n) : ℝ) - c n|) / n.factorial
    (∀ n, 0 < s n) ∧
    (∀ n, Monotone (normalizedCDF blocks c s n)) ∧
    (∀ n t, 0 ≤ normalizedCDF blocks c s n t ∧ normalizedCDF blocks c s n t ≤ 1) ∧
    (∀ R : ℝ, 0 < R → ∀ n, normalizedCDF blocks c s n (-R) ≤ 1 / R ∧
      1 - 1 / R ≤ normalizedCDF blocks c s n R) := by
  classical
  intro s
  have hs (n : ℕ) : 0 < s n := by
    dsimp [s]
    positivity
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro n x y hxy
    unfold normalizedCDF
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    apply Finset.monotone_filter_right
    intro w _ hw
    exact le_trans hw hxy
  · intro n t
    unfold normalizedCDF
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    norm_cast
    exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_perm])
  · intro R hR n
    let Z := fun w : Equiv.Perm (Fin n) => ((longest w (blocks n) : ℝ) - c n) / s n
    let I := fun (t : ℝ) (w : Equiv.Perm (Fin n)) => if Z w ≤ t then (1 : ℝ) else 0
    have repr (t : ℝ) : normalizedCDF blocks c s n t =
        (∑ w, I t w) / (n.factorial : ℝ) := by
      unfold normalizedCDF
      dsimp [I, Z]
      rw [← Finset.sum_filter]
      simp
    have hp : 0 < (n.factorial : ℝ) := by positivity
    have dev : ∑ w, |Z w| ≤ (n.factorial : ℝ) := by
      simp only [Z, abs_div, abs_of_pos (hs n), ← Finset.sum_div]
      rw [div_le_iff₀ (hs n)]
      dsimp [s]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
      linarith
    constructor
    · have h : R * (∑ w, I (-R) w) ≤ (n.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum ?_) dev
        intro w _
        dsimp [I]
        split_ifs with h
        · linarith [neg_le_abs (Z w)]
        · simp
      rw [repr, div_le_div_iff₀ hp hR]
      linarith
    · have h : R * ((n.factorial : ℝ) - ∑ w, I R w) ≤ (n.factorial : ℝ) := by
        have ones : (n.factorial : ℝ) = ∑ _w : Equiv.Perm (Fin n), (1 : ℝ) := by
          simp [Fintype.card_perm]
        conv_lhs => rw [ones, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum ?_) dev
        intro w _
        dsimp [I]
        split_ifs with h
        · simp
        · linarith [le_abs_self (Z w)]
      rw [repr, le_div_iff₀ hp]
      field_simp
      linarith

-- The rational ramps form a countable family of bounded Lipschitz tests.
-- Each one sandwiches two CDF values even if both thresholds carry mass.
private lemma from_ramps (blocks : ℕ → ℕ) (c s : ℕ → ℝ)
    (hm : ∀ n, Monotone (normalizedCDF blocks c s n))
    (h : ∀ a b : ℚ, a < b → CauchySeq (fun n : ℕ =>
      (∑ w : Equiv.Perm (Fin n), min 1 (max 0 (((b : ℝ) -
        ((longest w (blocks n) : ℝ) - c n) / s n) / ((b : ℝ) - a)))) / (n.factorial : ℝ))) :
    ∀ x y : ℝ, x < y → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      normalizedCDF blocks c s m x ≤ normalizedCDF blocks c s n y + ε := by
  classical
  intro x y hxy ε hε
  obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hxy
  obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
  have hp := sub_pos.mpr hab
  let ramp := fun z : ℝ => min 1 (max 0 (((b : ℝ) - z) / ((b : ℝ) - a)))
  let avg := fun n : ℕ => (∑ w : Equiv.Perm (Fin n),
    ramp (((longest w (blocks n) : ℝ) - c n) / s n)) / (n.factorial : ℝ)
  have sand (n : ℕ) : normalizedCDF blocks c s n a ≤ avg n ∧
      avg n ≤ normalizedCDF blocks c s n b := by
    let Z := fun w : Equiv.Perm (Fin n) => ((longest w (blocks n) : ℝ) - c n) / s n
    have repr (t : ℝ) : normalizedCDF blocks c s n t =
        (∑ w, if Z w ≤ t then (1 : ℝ) else 0) / (n.factorial : ℝ) := by
      rw [← Finset.sum_filter]
      simp [normalizedCDF, Z]
    rw [repr, repr]
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      refine Finset.sum_le_sum fun w _ => ?_
      change (if Z w ≤ (a : ℝ) then (1 : ℝ) else 0) ≤ ramp (Z w)
      dsimp [ramp]
      split_ifs with hw
      · exact le_min le_rfl (le_max_of_le_right ((le_div_iff₀ hp).mpr (by linarith)))
      · exact le_min zero_le_one (le_max_left _ _)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      refine Finset.sum_le_sum fun w _ => ?_
      change ramp (Z w) ≤ if Z w ≤ (b : ℝ) then (1 : ℝ) else 0
      dsimp [ramp]
      split_ifs with hw
      · exact min_le_left _ _
      · exact min_le_of_right_le (max_le le_rfl (div_nonpos_of_nonpos_of_nonneg
          (by linarith) hp.le))
  have hc : CauchySeq avg := h a b (by exact_mod_cast hab)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  filter_upwards [eventually_ge_atTop N] with m hm'
  have hdist := hN m hm' n hn
  rw [Real.dist_eq] at hdist
  have left := (hm m hxa.le).trans (sand m).1
  have right := (sand n).2.trans (hm n hby.le)
  linarith [(abs_lt.mp hdist).2]

/-- Both sides of the mean carry a positive proportion of permutations
at a fixed fraction of the deviation scale. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, (f = (fun n : ℕ => max 1 ⌊Real.log (n : ℝ)⌋₊) ∨
      f = (fun n : ℕ => max 1 n.sqrt)) →
    let c := fun n : ℕ =>
      (∑ w : Equiv.Perm (Fin n), (longest w (f n) : ℝ)) / (n.factorial : ℝ)
    let s := fun n : ℕ => 1 +
      (∑ w : Equiv.Perm (Fin n), |(longest w (f n) : ℝ) - c n|) / n.factorial
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      δ ≤ normalizedCDF f c s n (-δ) ∧ normalizedCDF f c s n δ ≤ 1 - δ

/-- Stabilization of bounded piecewise-linear permutation statistics.
Only ramps with rational endpoints need to be estimated. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, (f = (fun n : ℕ => max 1 ⌊Real.log (n : ℝ)⌋₊) ∨
      f = (fun n : ℕ => max 1 n.sqrt)) →
    let c := fun n : ℕ =>
      (∑ w : Equiv.Perm (Fin n), (longest w (f n) : ℝ)) / (n.factorial : ℝ)
    let s := fun n : ℕ => 1 +
      (∑ w : Equiv.Perm (Fin n), |(longest w (f n) : ℝ) - c n|) / n.factorial
    ∀ a b : ℚ, a < b → CauchySeq (fun n : ℕ =>
      (∑ w : Equiv.Perm (Fin n), min 1 (max 0 (((b : ℝ) -
        ((longest w (f n) : ℝ) - c n) / s n) / ((b : ℝ) - a)))) / (n.factorial : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_210098.main := by
  intro mass ramps
  have law (f : ℕ → ℕ) (hf : f = (fun n : ℕ => max 1 ⌊Real.log (n : ℝ)⌋₊) ∨
      f = (fun n : ℕ => max 1 n.sqrt)) : HasLimitingLaw f := by
    let c := fun n : ℕ =>
      (∑ w : Equiv.Perm (Fin n), (longest w (f n) : ℝ)) / (n.factorial : ℝ)
    let s := fun n : ℕ => 1 +
      (∑ w : Equiv.Perm (Fin n), |(longest w (f n) : ℝ) - c n|) / n.factorial
    obtain ⟨hs, hm, hb, ht⟩ := empirical f c
    obtain ⟨F, hF, hconv⟩ := envelope (normalizedCDF f c s) hm hb ht (mass f hf)
      (from_ramps f c s hm (ramps f hf))
    exact ⟨c, s, F, hs, hF, hconv⟩
  exact ⟨law _ (.inl rfl), law _ (.inr rfl)⟩

end OMA.R_mo_210098_R1
