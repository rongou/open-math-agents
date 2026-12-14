import OMAStatements.S_mo_314398

/-!
# The Hausdorff dimension of the weighted Jarník set for exponents above 3

The result is known; see Wang and Wu, arXiv:1909.00924v2, Section 10.1,
case (1), with the two weights max(α,β)-1 and min(α,β)-1. See also
B. P. Rynne, Bull. London Math. Soc. 30 (1998), 365-376.

This proof is direct and does not assume the mass transference principle.
An arbitrarily cheap ball cover would allow a descent through rectangles
centred on prime-denominator grid points. The key is to clip each ball's
cost at the s-power of the rectangle's longer semiaxis. Averaging over
the children then preserves the relative budget while each prescribed
ball is avoided in turn.
-/

/-! ## Target and auxiliary notation -/

section
namespace Jarnik

def target (α β : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    Set.Infinite {q : ℕ | 0 < q ∧
      |(q : ℝ) * z.1 - round ((q : ℝ) * z.1)| ≤ (q : ℝ) ^ (1 - α) ∧
      |(q : ℝ) * z.2 - round ((q : ℝ) * z.2)| ≤ (q : ℝ) ^ (1 - β)}}

def gridPt (I : Finset ℕ) (x : ℝ × ℝ) : Prop :=
  ∃ q ∈ I, ∃ i j : ℤ, x.1 = (i : ℝ) / (q : ℝ) ∧ x.2 = (j : ℝ) / (q : ℝ)

noncomputable def near (S : Finset (ℝ × ℝ)) (z : ℝ × ℝ) (r : ℝ) : ℝ :=
  ((S.filter (fun x => dist x z ≤ 2 * r)).card : ℝ)

end Jarnik
end

/-! ## The convergent covering bound -/

section
namespace Jarnik

open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal Topology BigOperators NNReal

private theorem upperCoordinate {q : ℕ} (hq : 0 < q) {a x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1)
    (h : |(q : ℝ) * x - round ((q : ℝ) * x)| ≤ (q : ℝ) ^ (1 - a)) :
    ∃ i : Fin (q + 1), dist x ((i.val : ℝ) / q) ≤ (q : ℝ) ^ (-a) := by
  let z : ℤ := round ((q : ℝ) * x)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 ≤ (q : ℝ) * x := mul_nonneg hqR.le hx.1
  have hq1 : (q : ℝ) * x ≤ q := by simpa using mul_le_mul_of_nonneg_left hx.2 hqR.le
  have hz0R : (-1 : ℝ) < (z : ℝ) := by
    have h' := sub_half_lt_round ((q : ℝ) * x)
    change (q : ℝ) * x - 1 / 2 < (z : ℝ) at h'
    linarith
  have hz1R : (z : ℝ) < (q : ℝ) + 1 := by
    have h' := round_le_add_half ((q : ℝ) * x)
    change (z : ℝ) ≤ (q : ℝ) * x + 1 / 2 at h'
    linarith
  have hz0 : (-1 : ℤ) < z := by exact_mod_cast hz0R
  have hz1 : z < (q : ℤ) + 1 := by exact_mod_cast hz1R
  have hz : 0 ≤ z := by omega
  have hzq : z.toNat < q + 1 := by omega
  refine ⟨⟨z.toNat, hzq⟩, ?_⟩
  change dist x ((z.toNat : ℝ) / q) ≤ (q : ℝ) ^ (-a)
  have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz)
  rw [hcast, Real.dist_eq]
  apply (mul_le_mul_iff_right₀ hqR).mp
  have hh : (q : ℝ) * (x - (z : ℝ) / q) = (q : ℝ) * x - z := by
    field_simp
  have hr : (q : ℝ) ^ (1 - a) = (q : ℝ) * (q : ℝ) ^ (-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hqR, Real.rpow_one]
  change |(q : ℝ) * x - (z : ℝ)| ≤ _ at h
  calc
    (q : ℝ) * |x - (z : ℝ) / q| = |(q : ℝ) * (x - (z : ℝ) / q)| := by
      rw [abs_mul, abs_of_pos hqR]
    _ = |(q : ℝ) * x - (z : ℝ)| := by rw [hh]
    _ ≤ (q : ℝ) ^ (1 - a) := h
    _ = _ := hr

private def upperIndex (n : ℕ) := Σ j : ℕ, Fin (j + (n + 1) + 1) × Fin (j + (n + 1) + 1)

private instance (n : ℕ) : Countable (upperIndex n) := by
  unfold upperIndex
  infer_instance

private noncomputable def upperCenter {n : ℕ} (i : upperIndex n) : ℝ × ℝ :=
  ((i.2.1.val : ℝ) / ((i.1 + (n + 1) : ℕ) : ℝ),
   (i.2.2.val : ℝ) / ((i.1 + (n + 1) : ℕ) : ℝ))

private noncomputable def upperBall (α : ℝ) (n : ℕ) (i : upperIndex n) : Set (ℝ × ℝ) :=
  Metric.closedBall (upperCenter i) (((i.1 + (n + 1) : ℕ) : ℝ) ^ (-α))

private theorem upperCover {α β : ℝ} (hab : α ≤ β) (n : ℕ) :
    target α β ⊆ ⋃ i : upperIndex n, upperBall α n i := by
  intro z hz
  obtain ⟨hx, hy, hz⟩ := hz
  obtain ⟨q, ⟨hq, hqx, hqy⟩, hnq⟩ := hz.exists_gt n
  obtain ⟨i, hi⟩ := upperCoordinate hq hx hqx
  obtain ⟨j, hj⟩ := upperCoordinate hq hy hqy
  have he : q - (n+1) + (n+1) = q := by omega
  let e : upperIndex n := ⟨q - (n+1), Fin.cast (congrArg (· + 1) he.symm) i,
    Fin.cast (congrArg (· + 1) he.symm) j⟩
  refine mem_iUnion.mpr ⟨e, ?_⟩
  simp only [upperBall, Metric.mem_closedBall, upperCenter, e, Fin.val_cast, he, Prod.dist_eq]
  exact max_le hi (hj.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
    (by linarith)))

private theorem upperDiam (α : ℝ) (n : ℕ) (i : upperIndex n) :
    ediam (upperBall α n i) ≤ ENNReal.ofReal (2 * (((i.1 + (n + 1) : ℕ) : ℝ) ^ (-α))) := by
  rw [ediam_le_iff]
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hx' := Metric.mem_closedBall.mp hx
  have hy' := Metric.mem_closedBall.mp hy
  calc
    dist x y ≤ dist x (upperCenter i) + dist y (upperCenter i) := dist_triangle_right _ _ _
    _ ≤ _ := by linarith

private noncomputable def upperCost (α s : ℝ) (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * (2 : ℝ) ^ s * (q : ℝ) ^ (2 - α * s))

private theorem upperCost_finite {α s : ℝ} (h : 3 < α * s) :
    (∑' q : ℕ, upperCost α s q) ≠ ∞ := by
  unfold upperCost
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((Real.summable_nat_rpow.mpr (by linarith : 2 - α * s < -1)).mul_left _)]
  exact ENNReal.ofReal_ne_top

private theorem upperDiameterCost {α s : ℝ} (hs : 0 < s) (n j : ℕ) :
    (∑' i : Fin (j + (n + 1) + 1) × Fin (j + (n + 1) + 1),
        ediam (upperBall α n ⟨j, i⟩) ^ s) ≤ upperCost α s (j + (n+1)) := by
  set q := j + (n + 1) with hqdef
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  calc
    _ ≤ ∑' _ : Fin (q + 1) × Fin (q + 1),
        ENNReal.ofReal (2 * (q : ℝ) ^ (-α)) ^ s := by
        apply ENNReal.tsum_le_tsum
        intro i
        exact ENNReal.rpow_le_rpow (upperDiam α n ⟨j,i⟩) hs.le
    _ = ENNReal.ofReal (((q : ℝ) + 1)^2 * (2 * (q : ℝ) ^ (-α)) ^ s) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), tsum_fintype]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        ring_nf
    _ ≤ upperCost α s q := by
        unfold upperCost
        apply ENNReal.ofReal_le_ofReal
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (Real.rpow_nonneg hq.le _),
          ← Real.rpow_mul hq.le]
        have hp : ((q : ℝ) + 1)^2 ≤ 4 * (q : ℝ)^2 := by nlinarith
        calc
          ((q : ℝ) + 1)^2 * ((2 : ℝ)^s * (q : ℝ)^(-α * s))
            ≤ (4 * (q : ℝ)^2) * ((2 : ℝ)^s * (q : ℝ)^(-α * s)) :=
              mul_le_mul_of_nonneg_right hp (by positivity)
          _ = _ := by
            rw [show 2 - α * s = (2 : ℝ) + (-α * s) by ring,
              Real.rpow_add hq, Real.rpow_two]
            ring

private theorem upper_zero {α β s : ℝ} (ha : 0 < α) (hab : α ≤ β) (hs : 0 < s)
    (h : 3 < α * s) : μH[s] (target α β) = 0 := by
  let rad : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (2 * (((n + 1 : ℕ) : ℝ) ^ (-α)))
  have hnat : Tendsto (fun n : ℕ => (n + 1 : ℕ)) atTop atTop := tendsto_add_atTop_nat 1
  have hreal : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnat
  have hrad : Tendsto rad atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop ha).comp hreal).const_mul (2 : ℝ)
    simpa [rad, Function.comp_def] using ENNReal.tendsto_ofReal ht
  have hdiam (n : ℕ) (i : upperIndex n) : ediam (upperBall α n i) ≤ rad n := by
    refine (upperDiam α n i).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_nonpos _ _ (by linarith)
    · exact_mod_cast (show 0 < n + 1 by omega)
    · exact_mod_cast (show n+1 ≤ i.1 + (n+1) by omega)
  have hM := hausdorffMeasure_le_liminf_tsum s (target α β) rad hrad (upperBall α)
    (Eventually.of_forall hdiam) (Eventually.of_forall (upperCover hab))
  have htail : Tendsto (fun n : ℕ => ∑' j : ℕ, upperCost α s (j + (n + 1))) atTop (𝓝 0) :=
    (ENNReal.tendsto_sum_nat_add _ (upperCost_finite h)).comp hnat
  apply le_antisymm _ bot_le
  calc
    μH[s] (target α β) ≤ liminf (fun n => ∑' i, ediam (upperBall α n i) ^ s) atTop := hM
    _ ≤ liminf (fun n : ℕ => ∑' j : ℕ, upperCost α s (j + (n + 1))) atTop := by
      apply liminf_le_liminf (Eventually.of_forall _)
      intro n
      change (∑' i : Σ j : ℕ, Fin (j+(n+1)+1) × Fin (j+(n+1)+1),
        ediam (upperBall α n i)^s) ≤ _
      rw [ENNReal.tsum_sigma']
      exact ENNReal.tsum_le_tsum (upperDiameterCost hs n)
    _ = 0 := htail.liminf_eq

theorem upper {α β : ℝ} (ha : 3 < α) (hab : α ≤ β) :
    dimH (target α β) ≤ ENNReal.ofReal (3 / α) := by
  have ha0 : 0 < α := by linarith
  apply dimH_le
  intro d hd
  by_contra! h
  have h' : ENNReal.ofReal (3 / α) < ENNReal.ofReal (d : ℝ) := by
    simpa using h
  have hs := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ 3 / α)).mp h'
  have hs0 : 0 < (d : ℝ) := (div_pos (by norm_num) ha0).trans hs
  have ht : 3 < α * (d : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ ha0).mp hs
  have hh := upper_zero ha0 hab hs0 ht
  rw [hd] at hh
  simp at hh

end Jarnik
end

/-! ## From small Hausdorff dimension to an open ball cover -/

section
open Set MeasureTheory
open scoped ENNReal

namespace Jarnik

theorem tinyCover (S : Set (ℝ × ℝ)) {s ε : ℝ} (hs : 0 < s) (he : 0 < ε)
    (h : dimH S < ENNReal.ofReal s) :
    ∃ (c : ℕ → ℝ × ℝ) (r : ℕ → ℝ), (∀ i, 0 < r i) ∧
      Summable (fun i => (r i) ^ s) ∧ (∑' i, (r i) ^ s) < ε ∧
      ∀ z ∈ S, ∃ i, dist z (c i) < r i := by
  classical
  have hd : μH[s] S = 0 := by
    have hh : dimH S < (Real.toNNReal s : ℝ≥0∞) := h
    simpa only [Real.coe_toNNReal _ hs.le] using hausdorffMeasure_of_dimH_lt hh
  have hh : (⨅ (t : ℕ → Set (ℝ × ℝ)) (_ : S ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ (1 : ℝ≥0∞)),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) < ENNReal.ofReal (ε / 2) := by
    apply lt_of_le_of_lt ?_ (by positivity : 0 < ENNReal.ofReal (ε / 2))
    rw [← hd, Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le 1 zero_lt_one le_rfl
  simp only [iInf_lt_iff] at hh
  obtain ⟨t, ht, ht1, hsum⟩ := hh
  have htotal : (∑' i, Metric.ediam (t i) ^ s) < ENNReal.ofReal (ε / 2) := by
    convert hsum using 1
    congr 1
    ext i
    by_cases hi : (t i).Nonempty
    · simp [hi]
    · have hz : t i = ∅ := Set.not_nonempty_iff_eq_empty.mp hi
      simp [hz, ENNReal.zero_rpow_of_pos hs]
  have hfin : (∑' i, Metric.ediam (t i) ^ s) ≠ ∞ :=
    ne_top_of_lt (htotal.trans_le le_top)
  let a : ℕ → ℝ := fun i => (Metric.diam (t i)) ^ s
  have ha (i : ℕ) : a i = ((Metric.ediam (t i)) ^ s).toReal := by
    exact ENNReal.toReal_rpow _ _
  have has : HasSum a ((∑' i, Metric.ediam (t i) ^ s).toReal) := by
    -- Convert the summable nonnegative extended-real weights to ordinary reals.
    have haux := ENNReal.hasSum_toReal hfin
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin)] at haux
    rw [show a = (fun i : ℕ => (Metric.ediam (t i) ^ s).toReal) from funext ha]
    exact haux
  let g : ℕ → ℝ := fun i => (ε / 4) * (1 / 2 : ℝ) ^ i
  have hg : HasSum g (ε / 2) := by
    have hgeom : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i) 2 := by
      have hge := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).hasSum
      rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)] at hge
      norm_num at hge
      exact hge
    have hp : ε / 4 * 2 = ε / 2 := by ring
    simpa only [hp] using hgeom.mul_left (ε / 4)
  have hgp (i : ℕ) : 0 < g i := by dsimp [g]; positivity
  have hpos (i : ℕ) : 0 < a i + g i := by
    exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg Metric.diam_nonneg _) (hgp i)
  let r : ℕ → ℝ := fun i => (a i + g i) ^ s⁻¹
  have hr (i : ℕ) : 0 < r i := Real.rpow_pos_of_pos (hpos i) _
  have hrpow (i : ℕ) : (r i) ^ s = a i + g i := by
    dsimp [r]
    rw [← Real.rpow_mul (hpos i).le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  let c : ℕ → ℝ × ℝ := fun i => if hi : (t i).Nonempty then hi.choose else 0
  have hrs : HasSum (fun i => (r i) ^ s)
      ((∑' i, Metric.ediam (t i) ^ s).toReal + ε / 2) := by
    simpa only [hrpow] using has.add hg
  refine ⟨c, r, hr, hrs.summable, ?_, ?_⟩
  · rw [hrs.tsum_eq]
    have hlt := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr htotal
    rw [ENNReal.toReal_ofReal (by positivity)] at hlt
    linarith
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hz)
    have hni : (t i).Nonempty := ⟨z, hi⟩
    have hci : c i ∈ t i := by simpa [c, dif_pos hni] using hni.choose_spec
    refine ⟨i, (Metric.dist_le_diam_of_mem' (ne_top_of_le_ne_top ENNReal.one_ne_top (ht1 i))
      hi hci).trans_lt ?_⟩
    apply (Real.rpow_lt_rpow_iff Metric.diam_nonneg (hr i).le hs).mp
    rw [hrpow]
    exact lt_add_of_pos_right _ (hgp i)

end Jarnik
end

/-! ## Compact nested descent -/

section
open Set

namespace Jarnik

theorem descend {α β : ℝ} {F : Set (ℝ × ℝ) → Prop}
    {R : ℕ → Set (ℝ × ℝ) → Prop}
    (p0 : Set (ℝ × ℝ)) (h0 : F p0)
    (hc : ∀ p, F p → IsCompact p ∧ p.Nonempty ∧
      ∀ x ∈ p, x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2 ∈ Set.Icc (0 : ℝ) 1)
    (step : ∀ (p : Set (ℝ × ℝ)), F p → ∀ N : ℕ,
      ∃ p' : Set (ℝ × ℝ), F p' ∧ p' ⊆ p ∧ R N p' ∧
      ∃ q : ℕ, N < q ∧ ∀ x ∈ p',
        |(q : ℝ) * x.1 - round ((q : ℝ) * x.1)| ≤ (q : ℝ) ^ (1 - α) ∧
        |(q : ℝ) * x.2 - round ((q : ℝ) * x.2)| ≤ (q : ℝ) ^ (1 - β)) :
    ∃ x ∈ target α β, ∀ N : ℕ, ∃ p, F p ∧ x ∈ p ∧ R N p := by
  classical
  let next : ℕ → {p : Set (ℝ × ℝ) // F p} → {p : Set (ℝ × ℝ) // F p} :=
    fun N p => ⟨(step p.1 p.2 N).choose, (step p.1 p.2 N).choose_spec.1⟩
  let chain : ℕ → {p : Set (ℝ × ℝ) // F p} := Nat.rec ⟨p0, h0⟩ next
  let P : ℕ → Set (ℝ × ℝ) := fun i => (chain i).1
  have hp (i : ℕ) : F (P i) := (chain i).2
  have hnext (i : ℕ) :
      P (i+1) ⊆ P i ∧ R i (P (i+1)) ∧ ∃ q : ℕ, i < q ∧ ∀ z ∈ P (i+1),
        |(q : ℝ) * z.1 - round ((q : ℝ) * z.1)| ≤ (q : ℝ) ^ (1 - α) ∧
        |(q : ℝ) * z.2 - round ((q : ℝ) * z.2)| ≤ (q : ℝ) ^ (1 - β) :=
    (step (P i) (hp i) i).choose_spec.2
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    P (fun i => (hnext i).1) (fun i => (hc _ (hp i)).2.1) (hc _ (hp 0)).1
    (fun i => (hc _ (hp i)).1.isClosed)
  have hxp (i : ℕ) : x ∈ P i := Set.mem_iInter.mp hx i
  have hxy := (hc _ (hp 0)).2.2 x (hxp 0)
  refine ⟨x, ⟨hxy.1, hxy.2, ?_⟩, fun i => ⟨P (i+1), hp (i+1), hxp (i+1), (hnext i).2.1⟩⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro i
  obtain ⟨q, hq, hq'⟩ := (hnext i).2.2
  exact ⟨q, ⟨(Nat.zero_le i).trans_lt hq, hq' x (hxp (i+1))⟩, hq⟩

end Jarnik
end

/-! ## Prime denominators in a long interval -/

section
namespace Jarnik
open Filter
open scoped Topology

def qs (Q : ℕ) : Finset ℕ := (Finset.Icc Q (100 * Q)).filter Nat.Prime

private theorem prime_card (Q : ℕ) :
    Nat.primeCounting (100 * Q) ≤ (qs Q).card + Nat.primeCounting Q := by
  let U := Nat.primesLE (100 * Q)
  let L := Nat.primesLE Q
  have hsub : U \ L ⊆ qs Q := by
    intro p hp
    simp only [U, L, Finset.mem_sdiff, Nat.mem_primesLE] at hp
    simp only [qs, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by by_contra hn; exact hp.2 ⟨by omega, hp.1.2⟩, hp.1.1⟩, hp.1.2⟩
  have hh : U.card ≤ (U \ L).card + L.card := Finset.card_le_card_sdiff_add_card
  simpa [U, L] using hh.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)

private theorem prime_lower (Q : ℕ) (hQ : 101 ≤ Q) :
    5 * (Q : ℝ) / Real.log (Q : ℝ) ≤ (Nat.primeCounting (100 * Q) : ℝ) := by
  have hx : (101 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hxp : (0 : ℝ) < Q := by linarith
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hlogbig : 0 < Real.log (100 * (Q : ℝ)) := Real.log_pos (by linarith)
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (show 0 < (2 : ℝ) by norm_num) using 1 <;> norm_num
  have hsq1 : 100 * (Q : ℝ) + 1 ≤ (Q : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (Q : ℝ)-101 by linarith) (show 0 ≤ (Q : ℝ) by linarith)]
  have hlogbig_le : Real.log (100 * (Q : ℝ)) ≤ 2 * Real.log (Q : ℝ) := by
    calc Real.log (100 * (Q : ℝ)) ≤ Real.log ((Q : ℝ)^2) :=
          Real.log_le_log (by positivity) (by linarith)
       _ = 2 * Real.log (Q : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogbig1_le : Real.log (100 * (Q : ℝ) + 1) ≤ 2 * (Q : ℝ) := by
    calc Real.log (100 * (Q : ℝ) + 1) ≤ Real.log ((Q : ℝ)^2) :=
          Real.log_le_log (by positivity) hsq1
       _ = 2 * Real.log (Q : ℝ) := by rw [Real.log_pow]; norm_num
       _ ≤ 2 * (Q : ℝ) := by linarith [Real.log_le_sub_one_of_pos hxp]
  have hh := Chebyshev.pi_ge (100 * Q)
  push_cast at hh
  apply le_trans _ hh
  apply (le_div_iff₀ hlogbig).2
  calc 5 * (Q : ℝ) / Real.log (Q : ℝ) * Real.log (100 * (Q : ℝ)) ≤
        5 * (Q : ℝ) / Real.log (Q : ℝ) * (2 * Real.log (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogbig_le (by positivity)
     _ = 10 * (Q : ℝ) := by field_simp <;> norm_num
     _ ≤ 100 * (Q : ℝ) * Real.log 2 - Real.log (100 * (Q : ℝ) + 1) := by
        nlinarith [mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ (Q : ℝ) by positivity)]

theorem qs_large {c : ℝ} (hc : c < 1) :
    ∀ᶠ Q : ℕ in atTop, (Q : ℝ) ^ c ≤ ((qs Q).card : ℝ) := by
  have hup := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hpow := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hc)).bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop (101 : ℕ), hup, hpow] with Q hQ hup hpow
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  have hQp : (0 : ℝ) < Q := by linarith
  have hlog := Real.log_pos hQ1
  have hU : (Nat.primeCounting Q : ℝ) ≤ 4 * (Q : ℝ) / Real.log (Q : ℝ) := by
    simp only [Nat.floor_natCast] at hup
    exact hup.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show 0 < (4 : ℝ) by norm_num)])
        (by positivity)) hlog.le)
  have hg := prime_lower Q hQ
  have hcard : (Nat.primeCounting (100 * Q) : ℝ) ≤
      ((qs Q).card : ℝ) + (Nat.primeCounting Q : ℝ) := by exact_mod_cast prime_card Q
  have hdiff : (Q : ℝ) / Real.log (Q : ℝ) ≤ ((qs Q).card : ℝ) := by
    rw [show (Q : ℝ) / Real.log (Q : ℝ) =
      5 * (Q : ℝ) / Real.log (Q : ℝ) - 4 * (Q : ℝ) / Real.log (Q : ℝ) by ring]
    linarith
  apply le_trans _ hdiff
  apply (le_div_iff₀ hlog).2
  have hlogpow : Real.log (Q : ℝ) ≤ (Q : ℝ) ^ (1-c) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlog,
      abs_of_pos (Real.rpow_pos_of_pos hQp _), one_mul] using hpow
  calc (Q : ℝ) ^ c * Real.log (Q : ℝ) ≤ (Q : ℝ) ^ c * (Q : ℝ) ^ (1-c) :=
        mul_le_mul_of_nonneg_left hlogpow (by positivity)
     _ = (Q : ℝ) := by
        rw [← Real.rpow_add hQp, show c + (1-c) = 1 by ring, Real.rpow_one]

end Jarnik
end

/-! ## Choosing the next denominator scale -/

section
open Filter
open scoped Topology

namespace Jarnik

private theorem eventuallyLarge {e K L : ℝ} (he : 0 < e) (hK : 0 < K) :
    ∀ᶠ Q : ℕ in atTop, L ≤ K * (Q : ℝ) ^ e := by
  exact (((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).const_mul_atTop hK).eventually
    (eventually_ge_atTop L)

private theorem eventuallySmall {e K L : ℝ} (he : 0 < e) (hL : 0 < L) :
    ∀ᶠ Q : ℕ in atTop, K * (Q : ℝ) ^ (-e) < L := by
  have h := tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop he).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun Q : ℕ => (Q : ℝ)) atTop atTop))
    (f := fun _ : ℕ => K)
  have h' : Tendsto (fun Q : ℕ => K * (Q : ℝ) ^ (-e)) atTop (𝓝 0) := by simpa using h
  exact h'.eventually (gt_mem_nhds hL)

theorem chooseScale {α s a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 3 < α)
    (hs : 0 < s) (hs1 : s < 1) (hcrit : α*s < 3) (N : ℕ) :
    ∃ Q : ℕ, N < Q ∧ 4 ≤ a * (Q:ℝ) ∧ 4 ≤ b * (Q:ℝ) ∧
      (100*(Q:ℝ)) ^ (-α) ≤ b / 2 ∧
      100000 * ((100*(Q:ℝ)) ^ (-α)) * (Q:ℝ)^2 < 1 ∧
      a^s ≤ ((qs Q).card:ℝ)*a*b*(Q:ℝ)^2 / 16 * ((100*(Q:ℝ)) ^ (-α)) ^ s ∧
      1000000 * a^s ≤ a*b*(Q:ℝ)^2 / 16 * ((100000:ℝ) * (Q:ℝ)^2) ^ (-s) := by
  let c := (α * s - 1) / 2
  have hc : c < 1 := by dsimp [c]; linarith
  have hd : 0 < c + 2 - α*s := by dsimp [c]; linarith
  have hA : 0 < α := by linarith
  have hsmall1 := eventuallySmall (K := (100 : ℝ)^(-α)) (L := b/2) hA (by positivity)
  have hsmall2 := eventuallySmall (K := 100000 * (100 : ℝ)^(-α)) (L := 1)
    (e := α - 2) (by linarith) zero_lt_one
  have hlarge1 := eventuallyLarge (L := a^s) (K := a*b/16 * (100:ℝ)^(-α*s)) hd (by positivity)
  have hlarge2 := eventuallyLarge (L := 1000000*a^s) (K := a*b/16 * (100000:ℝ)^(-s))
    (e := 2 - 2*s) (by linarith) (by positivity)
  have hseca : ∀ᶠ Q : ℕ in atTop, 4 ≤ a * (Q : ℝ) := by
    simpa only [Real.rpow_one] using eventuallyLarge (e := 1) (K := a) (L := 4) zero_lt_one ha
  have hsecb : ∀ᶠ Q : ℕ in atTop, 4 ≤ b * (Q : ℝ) := by
    simpa only [Real.rpow_one] using eventuallyLarge (e := 1) (K := b) (L := 4) zero_lt_one hb
  have hh : ∀ᶠ Q : ℕ in atTop, N < Q ∧ 4 ≤ a * (Q:ℝ) ∧ 4 ≤ b * (Q:ℝ) ∧
      (100*(Q:ℝ)) ^ (-α) ≤ b / 2 ∧
      100000 * ((100*(Q:ℝ)) ^ (-α)) * (Q:ℝ)^2 < 1 ∧
      a^s ≤ ((qs Q).card:ℝ)*a*b*(Q:ℝ)^2 / 16 * ((100*(Q:ℝ)) ^ (-α)) ^ s ∧
      1000000 * a^s ≤ a*b*(Q:ℝ)^2 / 16 * ((100000:ℝ) * (Q:ℝ)^2) ^ (-s) := by
    filter_upwards [eventually_gt_atTop N, hseca, hsecb, hsmall1, hsmall2, hlarge1, hlarge2,
      qs_large hc] with Q hN hqa hqb h1 h2 h3 h4 hp
    have hx : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have hr : (100*(Q : ℝ)) ^ (-α) = (100 : ℝ) ^ (-α) * (Q : ℝ) ^ (-α) :=
      Real.mul_rpow (by norm_num) hx.le
    have ht : (Q : ℝ) ^ (2 : ℝ) = (Q : ℝ)^2 := by
      exact_mod_cast Real.rpow_natCast (Q : ℝ) 2
    refine ⟨hN, hqa, hqb, hr ▸ h1.le, ?_, ?_, ?_⟩
    · convert h2 using 1
      rw [hr, show -(α-2) = -α+2 by ring, Real.rpow_add hx, ht]
      ring
    · apply le_trans h3
      have hident : a*b/16 * (100 : ℝ)^(-α*s) * (Q : ℝ)^(c+2-α*s) =
          (Q : ℝ)^c * a*b*(Q : ℝ)^2 / 16 * ((100*(Q : ℝ))^(-α))^s := by
        rw [show c + 2 - α * s = c + 2 + (-α*s) by ring, Real.rpow_add hx,
          Real.rpow_add hx, ht, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hx.le]
        ring
      rw [hident]
      gcongr
    · convert h4 using 1
      rw [Real.mul_rpow (by norm_num) (by positivity), ← ht, ← Real.rpow_mul hx.le,
        show 2-2*s = 2+2*(-s) by ring, Real.rpow_add hx, ht]
      ring
  exact hh.exists

end Jarnik
end

/-! ## The margin for the largest test balls -/

section
namespace Jarnik

theorem margin {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ a r : ℝ, 0 < a → 0 < r →
      min (r^s) (a^s) < ε * a^s → 16000000 * r * a^s ≤ a * r^s := by
  let e : ℝ := (1 / 16000000 : ℝ) ^ (s / (1-s))
  have hep : 0 < e := Real.rpow_pos_of_pos (by norm_num) _
  have he1 : e < 1 := by
    simpa only [Real.one_rpow] using
      (Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1/16000000)
        (by norm_num : (1/16000000 : ℝ) < 1) (div_pos hs (sub_pos.mpr hs1)))
  refine ⟨e, hep, he1, ?_⟩
  intro a r ha hr h
  have haS : 0 < a^s := Real.rpow_pos_of_pos ha _
  have hmin : min (r^s) (a^s) < a^s := h.trans
    (by simpa using mul_lt_mul_of_pos_right he1 haS)
  have hra : r^s < a^s := by
    by_contra! hh
    rw [min_eq_right hh] at hmin
    exact (lt_irrefl _) hmin
  rw [min_eq_left hra.le] at h
  let x : ℝ := r/a
  have hx : 0 < x := div_pos hr ha
  have hxs : x^s < e := by
    rw [show x = r/a from rfl, Real.div_rpow hr.le ha.le]
    exact (div_lt_iff₀ haS).2 h
  have hk : 0 < (1-s)/s := div_pos (sub_pos.mpr hs1) hs
  have hh := Real.rpow_lt_rpow (Real.rpow_nonneg hx.le s) hxs hk
  have hleft : s*((1-s)/s) = 1-s := by field_simp
  have hright : (s/(1-s))*((1-s)/s) = 1 := by
    field_simp [hs.ne', (sub_pos.mpr hs1).ne']
  rw [← Real.rpow_mul hx.le, hleft, show e = (1/16000000 : ℝ) ^ (s/(1-s)) from rfl,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/16000000), hright, Real.rpow_one] at hh
  have hxr : x^(1-s)*x^s = x := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hh2 := mul_le_mul_of_nonneg_right hh.le (Real.rpow_nonneg hx.le s)
  rw [hxr] at hh2
  rw [show x = r/a from rfl, Real.div_rpow hr.le ha.le] at hh2
  have H := (div_le_div_iff₀ ha haS).1 (show r/a ≤ ((1/16000000 : ℝ)*r^s)/(a^s) by
    rw [mul_div_assoc]; exact hh2)
  linarith

theorem chooseBase {α r : ℝ} (hα : 3 < α) (hr : 0 < r) (N : ℕ) :
    ∃ B : ℕ, N ≤ B ∧ ∀ Q : ℕ, B < Q → (100*(Q:ℝ))^(-α) ≤ r := by
  obtain ⟨b, hb⟩ := exists_nat_gt (max 1 r⁻¹)
  refine ⟨max N b, le_max_left _ _, ?_⟩
  intro Q hQ
  have hbQ : (b : ℝ) < Q := by exact_mod_cast (le_max_right N b).trans_lt hQ
  have h1 : 1 < (Q : ℝ) := ((le_max_left (1 : ℝ) r⁻¹).trans_lt hb).trans hbQ
  have h2 : r⁻¹ < (Q : ℝ) := ((le_max_right (1 : ℝ) r⁻¹).trans_lt hb).trans hbQ
  have hX : 1 ≤ 100 * (Q : ℝ) := by linarith
  have hXr : r⁻¹ ≤ 100 * (Q : ℝ) := by linarith
  calc
    (100*(Q:ℝ))^(-α) ≤ (100*(Q:ℝ))^(-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    _ = (100*(Q:ℝ))⁻¹ := Real.rpow_neg_one _
    _ ≤ r := by rw [← inv_inv r]; exact inv_anti₀ (inv_pos.mpr hr) hXr

end Jarnik
end

/-! ## A large grid inside a rectangle -/

section
namespace Jarnik

private noncomputable def intStrip (c a : ℝ) (q : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(c - a / 2) * q⌉ ⌊(c + a / 2) * q⌋

private theorem mem_strip {c a : ℝ} {q : ℕ} {u : ℤ}
    (hq : 0 < q) (hu : u ∈ intStrip c a q) :
    c - a/2 ≤ (u : ℝ) / q ∧ (u : ℝ) / q ≤ c + a/2 := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  rcases Finset.mem_Icc.mp hu with ⟨hl,hr⟩
  exact ⟨(le_div_iff₀ hqr).2 (Int.ceil_le.mp hl), (div_le_iff₀ hqr).2 (Int.le_floor.mp hr)⟩

private theorem strip_card {c a : ℝ} {q : ℕ} (h : 4 ≤ a * q) :
    a * q / 4 ≤ ((intStrip c a q).card : ℝ) := by
  let l : ℝ := (c-a/2)*q
  let r : ℝ := (c+a/2)*q
  have hl : (⌈l⌉ : ℝ) < l + 1 := Int.ceil_lt_add_one l
  have hr : r - 1 < (⌊r⌋ : ℝ) := by linarith [Int.lt_floor_add_one r]
  have hw : r - l = a * q := by dsimp [r,l]; ring
  have hleR : (⌈l⌉ : ℝ) ≤ (⌊r⌋ : ℝ) + 1 := by linarith
  have hle : ⌈l⌉ ≤ ⌊r⌋ + 1 := by exact_mod_cast hleR
  have he : (((Finset.Icc ⌈l⌉ ⌊r⌋).card : ℤ) : ℝ) =
      (⌊r⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by exact_mod_cast Int.card_Icc_of_le _ _ hle
  rw [Int.cast_natCast] at he
  change a*q/4 ≤ ((Finset.Icc ⌈l⌉ ⌊r⌋).card : ℝ)
  linarith

private theorem prime_grid_unique {q s : ℕ} (hq : q.Prime) (hs : s.Prime)
    {u v : ℤ} (hu0 : 0 < (u:ℝ)/q) (hu1 : (u:ℝ)/q < 1)
    (hv0 : 0 < (v:ℝ)/s) (hv1 : (v:ℝ)/s < 1)
    (he : (u:ℝ)/q = (v:ℝ)/s) : q = s := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hsr : (0:ℝ) < s := by exact_mod_cast hs.pos
  have hur0 : (0:ℝ) < u := by simpa using (lt_div_iff₀ hqr).1 hu0
  have hur1 : (u:ℝ) < q := by simpa using (div_lt_iff₀ hqr).1 hu1
  have hvr0 : (0:ℝ) < v := by simpa using (lt_div_iff₀ hsr).1 hv0
  have hvr1 : (v:ℝ) < s := by simpa using (div_lt_iff₀ hsr).1 hv1
  have huz : (0:ℤ) < u := by exact_mod_cast hur0
  have hvz : (0:ℤ) < v := by exact_mod_cast hvr0
  have hu : ((u.toNat : ℕ):ℤ) = u := Int.toNat_of_nonneg huz.le
  have hv : ((v.toNat : ℕ):ℤ) = v := Int.toNat_of_nonneg hvz.le
  have hu_lt_z : u < (q:ℤ) := by exact_mod_cast hur1
  have hu_lt : u.toNat < q := by exact_mod_cast (hu ▸ hu_lt_z)
  have hu_pos : 0 < u.toNat := by exact_mod_cast (hu ▸ huz)
  have hmulR := (div_eq_div_iff hqr.ne' hsr.ne').1 he
  have hmulZ : u * (s:ℤ) = v * (q:ℤ) := by exact_mod_cast hmulR
  rw [← hu, ← hv] at hmulZ
  have hmul : u.toNat * s = v.toNat * q := by exact_mod_cast hmulZ
  rcases hq.dvd_mul.mp (hmul ▸ dvd_mul_left q v.toNat : q ∣ u.toNat * s) with hd | hd
  · exact (not_le_of_gt hu_lt (Nat.le_of_dvd hu_pos hd)).elim
  · exact (Nat.dvd_prime hs |>.1 hd).resolve_left hq.ne_one


theorem gridLower {Q : ℕ} {I : Finset ℕ} {p : ℝ × ℝ} {a b : ℝ}
    (hQ : 1 ≤ Q) (hI : ∀ q ∈ I, Q ≤ q ∧ q ≤ 100 * Q ∧ q.Prime)
    (hl : 0 < p.1 - a / 2) (hr : p.1 + a / 2 < 1)
    (ha : 4 ≤ a * (Q : ℝ)) (hb : 4 ≤ b * (Q : ℝ)) :
    ∃ S : Finset (ℝ × ℝ), (I.card : ℝ)*a*b*(Q : ℝ)^2 / 16 ≤ (S.card : ℝ) ∧
      (∀ x ∈ S, gridPt I x) ∧
      (∀ x ∈ S, |x.1 - p.1| ≤ a/2 ∧ |x.2 - p.2| ≤ b/2) := by
  classical
  let T : ℕ → Finset (ℤ × ℤ) := fun q => intStrip p.1 a q ×ˢ intStrip p.2 b q
  let P : Finset (Σ _ : ℕ, ℤ × ℤ) := I.sigma T
  let f : (Σ _ : ℕ, ℤ × ℤ) → ℝ × ℝ :=
    fun x => ((x.2.1 : ℝ) / x.1, (x.2.2 : ℝ) / x.1)
  have hbds (q : ℕ) (i j : ℤ) (hq : q ∈ I) (hij : (i,j) ∈ T q) :
      (p.1-a/2 ≤ (i : ℝ)/q ∧ (i : ℝ)/q ≤ p.1+a/2) ∧
      (p.2-b/2 ≤ (j : ℝ)/q ∧ (j : ℝ)/q ≤ p.2+b/2) := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    exact ⟨mem_strip (hI q hq).2.2.pos hi, mem_strip (hI q hq).2.2.pos hj⟩
  have hf : Set.InjOn f P := by
    rintro ⟨q,i,j⟩ hx ⟨r,u,v⟩ hy he
    obtain ⟨hq,hij⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hr',huv⟩ := Finset.mem_sigma.mp hy
    have hi := (hbds q i j hq hij).1
    have hu := (hbds r u v hr' huv).1
    have he1 : (i:ℝ)/q = (u:ℝ)/r := congrArg Prod.fst he
    have he2 : (j:ℝ)/q = (v:ℝ)/r := congrArg Prod.snd he
    have hqr := prime_grid_unique (hI q hq).2.2 (hI r hr').2.2
      (hl.trans_le hi.1) (hi.2.trans_lt hr) (hl.trans_le hu.1) (hu.2.trans_lt hr) he1
    subst r
    have hqn : (q : ℝ) ≠ 0 := by exact_mod_cast (hI q hq).2.2.ne_zero
    have h1r : (i : ℝ) = u := (div_left_inj' hqn).mp he1
    have h2r : (j : ℝ) = v := (div_left_inj' hqn).mp he2
    have h1 : i = u := by exact_mod_cast h1r
    have h2 : j = v := by exact_mod_cast h2r
    subst u; subst v; rfl
  refine ⟨P.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hf, Finset.card_sigma, Nat.cast_sum]
    have hQr : 0 ≤ (Q:ℝ) := by positivity
    have hapos : 0 ≤ a := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn.le hQr
      linarith
    have hbpos : 0 ≤ b := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn.le hQr
      linarith
    have hs := Finset.sum_le_sum (s := I) (fun q hq => show
        a*b*(Q:ℝ)^2 / 16 ≤ ((T q).card : ℝ) from by
      have hQq : (Q:ℝ) ≤ q := by exact_mod_cast (hI q hq).1
      have ha' := mul_le_mul_of_nonneg_left hQq hapos
      have hb' := mul_le_mul_of_nonneg_left hQq hbpos
      have hax := (div_le_div_of_nonneg_right ha' (by norm_num : (0:ℝ) ≤ 4)).trans
        (strip_card (ha.trans ha') (c := p.1))
      have hbx := (div_le_div_of_nonneg_right hb' (by norm_num : (0:ℝ) ≤ 4)).trans
        (strip_card (hb.trans hb') (c := p.2))
      have hmul := mul_le_mul hax hbx (by positivity : 0 ≤ b * (Q:ℝ) / 4)
        (by positivity : 0 ≤ ((intStrip p.1 a q).card : ℝ))
      change a*b*(Q:ℝ)^2 / 16 ≤ ((intStrip p.1 a q ×ˢ intStrip p.2 b q).card : ℝ)
      rw [Finset.card_product, Nat.cast_mul]
      rw [show a*b*(Q:ℝ)^2/16 = (a*(Q:ℝ)/4)*(b*(Q:ℝ)/4) by ring]
      exact hmul)
    simp only [Finset.sum_const, nsmul_eq_mul] at hs
    calc
      (I.card : ℝ)*a*b*(Q:ℝ)^2/16 = (I.card : ℝ)*(a*b*(Q:ℝ)^2/16) := by ring
      _ ≤ _ := hs
  · intro x hx
    obtain ⟨⟨q,i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨q,(Finset.mem_sigma.mp hm).1,i,j,rfl,rfl⟩
  · intro x hx
    obtain ⟨⟨q,i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq,hij⟩ := Finset.mem_sigma.mp hm
    have h := hbds q i j hq hij
    constructor <;> apply abs_le.mpr <;> change _ ≤ _ ∧ _ ≤ _ <;>
      constructor <;> dsimp [f] <;> linarith [h.1.1,h.1.2,h.2.1,h.2.2]

end Jarnik
end

/-! ## Local point counts on three ranges of radii -/

section
namespace Jarnik
open scoped BigOperators

private noncomputable def intBand (l u : ℝ) : Finset ℤ := Finset.Icc ⌈l⌉ ⌊u⌋

private theorem mem_intBand (l u : ℝ) (j : ℤ) :
    j ∈ intBand l u ↔ l ≤ (j : ℝ) ∧ (j : ℝ) ≤ u := by
  simp [intBand, Int.ceil_le, Int.le_floor]

private theorem card_intBand {l u : ℝ} (h : l ≤ u) :
    ((intBand l u).card : ℝ) ≤ u - l + 1 := by
  by_cases hnil : intBand l u = ∅
  · simp [hnil]
    linarith
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hnil
    have hle : ⌈l⌉ ≤ ⌊u⌋ + 1 := by
      have hh := Finset.mem_Icc.mp hi
      omega
    have hc : (((intBand l u).card : ℤ) : ℝ) = ((⌊u⌋ + 1 - ⌈l⌉ : ℤ) : ℝ) :=
      congrArg (fun x : ℤ => (x : ℝ)) (Int.card_Icc_of_le ⌈l⌉ ⌊u⌋ hle)
    push_cast at hc
    linarith [Int.floor_le u, Int.le_ceil l]

private noncomputable def meshAt (q : ℕ) (x y a b : ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact ((intBand ((x-a)*q) ((x+a)*q)).product
      (intBand ((y-b)*q) ((y+b)*q))).image
    (fun m : ℤ × ℤ => ((m.1 : ℝ) / q, (m.2 : ℝ) / q))

private theorem mem_meshAt {q : ℕ} (hq : 0 < (q : ℝ)) {x y a b : ℝ} {u v : ℤ}
    (hu : |(u : ℝ)/q-x| ≤ a) (hv : |(v : ℝ)/q-y| ≤ b) :
    ((u : ℝ) / q, (v : ℝ) / q) ∈ meshAt q x y a b := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(u,v), Finset.mem_product.mpr ⟨?_,?_⟩, rfl⟩
  · rw [mem_intBand]
    have hu' := abs_le.mp hu
    exact ⟨(le_div_iff₀ hq).mp (by linarith [hu'.1]), (div_le_iff₀ hq).mp (by linarith [hu'.2])⟩
  · rw [mem_intBand]
    have hv' := abs_le.mp hv
    exact ⟨(le_div_iff₀ hq).mp (by linarith [hv'.1]), (div_le_iff₀ hq).mp (by linarith [hv'.2])⟩

private theorem card_meshAt (q : ℕ) (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((meshAt q x y a b).card : ℝ) ≤ (2*a*q+1)*(2*b*q+1) := by
  classical
  let X := intBand ((x-a)*q) ((x+a)*q)
  let Y := intBand ((y-b)*q) ((y+b)*q)
  have hx : (X.card : ℝ) ≤ 2*a*q+1 := by
    have h := card_intBand (show (x-a)*(q:ℝ) ≤ (x+a)*q by gcongr <;> linarith)
    dsimp [X]
    linarith
  have hy : (Y.card : ℝ) ≤ 2*b*q+1 := by
    have h := card_intBand (show (y-b)*(q:ℝ) ≤ (y+b)*q by gcongr <;> linarith)
    dsimp [Y]
    linarith
  have hc : (meshAt q x y a b).card ≤ (X.product Y).card :=
    Finset.card_image_le
  have hp : (X.product Y).card = X.card * Y.card := Finset.card_product X Y
  rw [hp] at hc
  exact (show ((meshAt q x y a b).card : ℝ) ≤ (X.card : ℝ)*(Y.card : ℝ) by exact_mod_cast hc).trans
    (mul_le_mul hx hy (by positivity) (by positivity))

theorem gridRectCount (I : Finset ℕ) (S : Finset (ℝ × ℝ)) {Q x y a b : ℝ}
    (hQ : 1 ≤ Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hI : ∀ q ∈ I, Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ 100*Q)
    (hS : ∀ p ∈ S, ∃ q ∈ I, ∃ u v : ℤ, p = ((u : ℝ)/(q : ℝ), (v : ℝ)/(q : ℝ)))
    (hrect : ∀ p ∈ S, |p.1 - x| ≤ a ∧ |p.2 - y| ≤ b) :
    (S.card : ℝ) ≤ (I.card : ℝ) * ((200*a*Q+1)*(200*b*Q+1)) := by
  classical
  let G := fun q => meshAt q x y a b
  have hsub : S ⊆ I.biUnion G := by
    intro p hp
    have hr := hrect p hp
    obtain ⟨q,hq,u,v,rfl⟩ := hS p hp
    exact Finset.mem_biUnion.mpr ⟨q,hq,mem_meshAt (by linarith [(hI q hq).1]) hr.1 hr.2⟩
  have hc : S.card ≤ ∑ q ∈ I, (G q).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    (S.card : ℝ) ≤ ∑ q ∈ I, ((G q).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ q ∈ I, (200*a*Q+1)*(200*b*Q+1) := by
      apply Finset.sum_le_sum
      intro q hq
      apply (card_meshAt q x y a b ha hb).trans
      have hqa : 2*a*(q:ℝ)+1 ≤ 200*a*Q+1 := by
        nlinarith [mul_le_mul_of_nonneg_left (hI q hq).2 ha]
      have hqb : 2*b*(q:ℝ)+1 ≤ 200*b*Q+1 := by
        nlinarith [mul_le_mul_of_nonneg_left (hI q hq).2 hb]
      exact mul_le_mul hqa hqb (by positivity) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]


private theorem sameGridCoord {Q r : ℝ} {q s : ℕ} (hQ : 1 ≤ Q) (hr : 0 < r)
    (hsml : 100000*r*Q^2 < 1)
    (hq : 0 < (q : ℝ)) (hs : 0 < (s : ℝ))
    (hqu : (q : ℝ) ≤ 100*Q) (hsu : (s : ℝ) ≤ 100*Q)
    (u v : ℤ) (hd : |(u : ℝ)/q - (v : ℝ)/s| ≤ 4*r) :
    (u : ℝ)/q = (v : ℝ)/s := by
  have hprod : (q : ℝ) * s ≤ 10000 * Q^2 := by
    have h := mul_le_mul hqu hsu hs.le (by positivity : 0 ≤ 100*Q)
    nlinarith
  have hclear : (u : ℝ)*s - (v : ℝ)*q =
      ((u : ℝ)/q - (v : ℝ)/s) * ((q : ℝ)*s) := by
    field_simp
  have hlt : |(u : ℝ)*s - (v : ℝ)*q| < 1 := calc
    |(u : ℝ)*s - (v : ℝ)*q| =
        |(u : ℝ)/q - (v : ℝ)/s| * ((q : ℝ)*s) := by
          rw [hclear, abs_mul, abs_of_nonneg (mul_nonneg hq.le hs.le)]
    _ ≤ (4*r)*(10000*Q^2) :=
      mul_le_mul hd hprod (mul_nonneg hq.le hs.le) (by positivity)
    _ < 1 := by nlinarith
  have hi : |u * (s : ℤ) - v * (q : ℤ)| < (1 : ℤ) := by exact_mod_cast hlt
  rw [abs_lt] at hi
  have he : u * (s : ℤ) - v * (q : ℤ) = 0 := by omega
  apply (div_eq_div_iff hq.ne' hs.ne').mpr
  exact sub_eq_zero.mp (by exact_mod_cast he)

theorem countNear {Q : ℕ} {I : Finset ℕ} {S : Finset (ℝ × ℝ)} {t b : ℝ}
    (hQ : 1 ≤ Q) (hI : ∀ q ∈ I, Q ≤ q ∧ q ≤ 100 * Q)
    (hS : ∀ x ∈ S, gridPt I x) (hB : ∀ x ∈ S, |x.2 - t| ≤ b)
    (hb : 1 ≤ b * (Q : ℝ)) (z : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    (1 ≤ r * (Q : ℝ) → near S z r ≤ 1000000 * (I.card : ℝ) * b * (Q : ℝ)^2 * r) ∧
    (r * (Q : ℝ) < 1 → near S z r ≤ 1000000 * (I.card : ℝ)) ∧
    (100000 * r * (Q : ℝ)^2 < 1 → near S z r ≤ 1) := by
  classical
  let T := S.filter (fun p => dist p z ≤ 2*r)
  have hQt : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hbp : 0 ≤ b := by
    by_contra h
    have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity : 0 ≤ (Q : ℝ))
    linarith
  have hI' (q : ℕ) (hq : q ∈ I) : (Q : ℝ) ≤ q ∧ (q : ℝ) ≤ 100*(Q : ℝ) := by
    exact_mod_cast hI q hq
  have hS' (p : ℝ × ℝ) (hp : p ∈ T) :
      ∃ q ∈ I, ∃ u v : ℤ, p = ((u : ℝ)/(q : ℝ), (v : ℝ)/(q : ℝ)) := by
    obtain ⟨q,hq,u,v,hu,hv⟩ := hS p (Finset.mem_filter.mp hp).1
    exact ⟨q,hq,u,v,Prod.ext hu hv⟩
  have hT (p : ℝ × ℝ) (hp : p ∈ T) : |p.1 - z.1| ≤ 2*r ∧ |p.2 - z.2| ≤ 2*r := by
    have ht := (Finset.mem_filter.mp hp).2
    rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at ht
  refine ⟨?_,?_,?_⟩ <;> intro h
  · change (T.card : ℝ) ≤ _
    have hz := gridRectCount I T hQt (a := 2*r) (by positivity) hbp hI' hS' (by
      intro p hp
      exact ⟨(hT p hp).1,hB p (Finset.mem_filter.mp hp).1⟩)
    have h1 : 200*(2*r)*(Q:ℝ)+1 ≤ 401*(r*Q) := by linarith
    have h2 : 200*b*(Q:ℝ)+1 ≤ 201*(b*Q) := by linarith
    have hh : (200*(2*r)*(Q:ℝ)+1)*(200*b*Q+1) ≤ (401*(r*Q))*(201*(b*Q)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hh' : (401*(r*Q))*(201*(b*Q)) ≤ 1000000*(b*(Q:ℝ)^2*r) := by
      calc
        _ = 80601*(b*(Q:ℝ)^2*r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc
      (T.card : ℝ) ≤ _ := hz
      _ ≤ (I.card : ℝ) * (1000000*(b*(Q:ℝ)^2*r)) :=
        mul_le_mul_of_nonneg_left (hh.trans hh') (by positivity)
      _ = _ := by ring
  · change (T.card : ℝ) ≤ _
    have hz := gridRectCount I T hQt (a := 2*r) (b := 2*r) (by positivity) (by positivity) hI' hS' hT
    have h1 : 200*(2*r)*(Q:ℝ)+1 ≤ 401 := by linarith
    have hh : (200*(2*r)*(Q:ℝ)+1)*(200*(2*r)*Q+1) ≤ (401:ℝ)*401 :=
      mul_le_mul h1 h1 (by positivity) (by norm_num)
    calc
      (T.card : ℝ) ≤ _ := hz
      _ ≤ (I.card : ℝ) * 1000000 :=
        mul_le_mul_of_nonneg_left (hh.trans (by norm_num)) (by positivity)
      _ = _ := mul_comm _ _
  · change (T.card : ℝ) ≤ 1
    have hc : T.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp p' hp'
      have hd : dist p p' ≤ 4*r := by
        have h1 := (Finset.mem_filter.mp hp).2
        have h2 := (Finset.mem_filter.mp hp').2
        calc
          dist p p' ≤ dist p z + dist p' z := dist_triangle_right p p' z
          _ ≤ _ := by linarith
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hd
      obtain ⟨q,hq,u,v,rfl⟩ := hS' p hp
      obtain ⟨s,hs,u',v',rfl⟩ := hS' p' hp'
      have hqp : 0 < (q : ℝ) := by linarith [(hI' q hq).1]
      have hsp : 0 < (s : ℝ) := by linarith [(hI' s hs).1]
      exact Prod.ext
        (sameGridCoord hQt hr h hqp hsp (hI' q hq).2 (hI' s hs).2 u u' hd.1)
        (sameGridCoord hQt hr h hqp hsp (hI' q hq).2 (hI' s hs).2 v v' hd.2)
    exact_mod_cast hc

end Jarnik
end

/-! ## Rectangles and simultaneous weak approximation -/

section
namespace Jarnik

def box (p : ℝ × ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1 - p.1| ≤ a ∧ |z.2 - p.2| ≤ b}

theorem compact_box (p : ℝ × ℝ) (a b : ℝ) : IsCompact (box p a b) := by
  have he : box p a b = Set.Icc (p.1-a) (p.1+a) ×ˢ Set.Icc (p.2-b) (p.2+b) := by
    ext z
    simp only [box, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

theorem box_dist {x p : ℝ × ℝ} {a b : ℝ} (hx : x ∈ box p a b) (hba : b ≤ a) :
    dist p x ≤ a := by
  rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  exact ⟨hx.1,hx.2.trans hba⟩

theorem box_nest {x p : ℝ × ℝ} {a b A B : ℝ} (hx : x ∈ box p (a/2) (b/2))
    (ha : A ≤ a/2) (hb : B ≤ b/2) : box x A B ⊆ box p a b := by
  intro z hz
  change |z.1-p.1| ≤ a ∧ |z.2-p.2| ≤ b
  constructor
  · rw [show z.1-p.1 = (z.1-x.1)+(x.1-p.1) by linarith]
    have he := abs_add_le (z.1-x.1) (x.1-p.1)
    linarith [hz.1, hx.1]
  · rw [show z.2-p.2 = (z.2-x.2)+(x.2-p.2) by linarith]
    have he := abs_add_le (z.2-x.2) (x.2-p.2)
    linarith [hz.2, hx.2]

theorem box_approx {α β : ℝ} {N Q : ℕ} (hα : 3 < α) (hβ : 3 < β) (hQ : N < Q)
    {I : Finset ℕ} (hI : ∀ q ∈ I, Q ≤ q ∧ q ≤ 100 * Q) {x : ℝ × ℝ}
    (hx : gridPt I x) : ∃ q : ℕ, N < q ∧
      ∀ z ∈ box x ((100*(Q:ℝ)) ^ (-α)) ((100*(Q:ℝ)) ^ (-β)),
        |(q:ℝ) * z.1 - round ((q:ℝ) * z.1)| ≤ (q:ℝ) ^ (1-α) ∧
        |(q:ℝ) * z.2 - round ((q:ℝ) * z.2)| ≤ (q:ℝ) ^ (1-β) := by
  obtain ⟨q,hq,i,j,hi,hj⟩ := hx
  have hnq := hQ.trans_le (hI q hq).1
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Nat.zero_le N).trans_lt hnq
  have hqL : (q:ℝ) ≤ 100*(Q:ℝ) := by exact_mod_cast (hI q hq).2
  have aux (r s t : ℝ) (k : ℤ) (ht : 3 < t) (hr : r = (k:ℝ)/q)
      (hs : |s-r| ≤ (100*(Q:ℝ))^(-t)) :
      |(q:ℝ)*s-round ((q:ℝ)*s)| ≤ (q:ℝ)^(1-t) := by
    have hc : (q:ℝ)*r = k := by
      rw [hr, mul_comm, div_mul_cancel₀ _ hq0.ne']
    have hpow := Real.rpow_le_rpow_of_nonpos hq0 hqL (show -t ≤ 0 by linarith)
    calc
      |(q:ℝ)*s-round ((q:ℝ)*s)| ≤ |(q:ℝ)*s-k| := round_le _ _
      _ = (q:ℝ)*|s-r| := by rw [← hc, ← mul_sub, abs_mul, abs_of_pos hq0]
      _ ≤ (q:ℝ)*((q:ℝ)^(-t)) := mul_le_mul_of_nonneg_left (hs.trans hpow) hq0.le
      _ = (q:ℝ)^(1-t) := by rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]
  exact ⟨q,hnq,fun z hz => ⟨aux _ _ _ i hα hi hz.1, aux _ _ _ j hβ hj hz.2⟩⟩

end Jarnik
end

/-! ## The local estimate after clipping each cost -/

section
namespace Jarnik

theorem profile {Q : ℕ} {I : Finset ℕ} {S : Finset (ℝ × ℝ)} {t a b A s r : ℝ}
    (hQ : 1 ≤ Q) (hI : ∀ q ∈ I, Q ≤ q ∧ q ≤ 100 * Q) (hS : ∀ x ∈ S, gridPt I x)
    (hB : ∀ x ∈ S, |x.2 - t| ≤ b) (ha : 0 < a) (hb : 1 ≤ b * (Q : ℝ))
    (hs : 0 < s) (hgrid : (I.card : ℝ)*a*b*(Q : ℝ)^2 / 16 ≤ (S.card : ℝ))
    (hA : 0 < A) (hsep : 100000 * A * (Q:ℝ)^2 < 1)
    (hvol : a^s ≤ (I.card:ℝ)*a*b*(Q:ℝ)^2 / 16 * A^s)
    (hmed : 1000000 * a^s ≤ a*b*(Q:ℝ)^2 / 16 * ((100000:ℝ) * (Q:ℝ)^2) ^ (-s))
    (z : ℝ × ℝ) (hr : 0 < r) (htiny : 16000000 * r * a^s ≤ a * r^s) :
    near S z (max r A) * (min (r^s) (A^s)) * a^s ≤ (S.card:ℝ) * A^s * r^s := by
  have hq1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hqp : (0 : ℝ) < Q := by linarith
  have hbp : 0 < b := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h hqp.le
    linarith
  have hAp := Real.rpow_pos_of_pos hA s
  have hrp := Real.rpow_pos_of_pos hr s
  have hap := Real.rpow_pos_of_pos ha s
  have hmx : 0 < max r A := hr.trans_le (le_max_left _ _)
  by_cases hsmall : 100000 * max r A * (Q : ℝ)^2 < 1
  · have hc := (countNear hQ hI hS hB hb z hmx).2.2 hsmall
    have hm : 0 ≤ min (r^s) (A^s) := le_min hrp.le hAp.le
    calc
      _ ≤ 1 * (r^s) * a^s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hc (min_le_left _ _) hm zero_le_one) hap.le
      _ ≤ (S.card:ℝ) * A^s * r^s := by
        have hh := mul_le_mul_of_nonneg_right
          (hvol.trans (mul_le_mul_of_nonneg_right hgrid hAp.le)) hrp.le
        simpa only [one_mul, mul_comm (r^s)] using hh
  · have hAr : A < r := by
      by_contra! h
      exact hsmall (by simpa only [max_eq_right h] using hsep)
    rw [max_eq_left hAr.le, min_eq_right (Real.rpow_le_rpow hA.le hAr.le hs.le)]
    have hmain : near S z r * a^s ≤ (S.card : ℝ) * r^s := by
      by_cases hmid : r * (Q : ℝ) < 1
      · have hnear := (countNear hQ hI hS hB hb z hr).2.1 hmid
        have hpr : 0 < (100000 : ℝ) * (Q : ℝ)^2 := by positivity
        have hlow : ((100000 : ℝ) * (Q : ℝ)^2)⁻¹ ≤ r := by
          rw [← one_div]
          apply (div_le_iff₀ hpr).2
          rw [max_eq_left hAr.le] at hsmall
          have hh := le_of_not_gt hsmall
          convert hh using 1 <;> ring
        have hneg : ((100000 : ℝ) * (Q : ℝ)^2)^(-s) ≤ r^s := by
          rw [Real.rpow_neg_eq_inv_rpow]
          exact Real.rpow_le_rpow (inv_nonneg.mpr hpr.le) hlow hs.le
        have hcoef := hmed.trans
          (mul_le_mul_of_nonneg_left hneg (show 0 ≤ a*b*(Q:ℝ)^2 / 16 by positivity))
        calc
          _ ≤ (1000000 * (I.card : ℝ)) * a^s := mul_le_mul_of_nonneg_right hnear hap.le
          _ = (I.card : ℝ) * (1000000 * a^s) := by ring
          _ ≤ (I.card : ℝ) * (a*b*(Q : ℝ)^2 / 16 * r^s) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
          _ = ((I.card : ℝ)*a*b*(Q : ℝ)^2 / 16) * r^s := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hgrid hrp.le
      · have hnear := (countNear hQ hI hS hB hb z hr).1 (le_of_not_gt hmid)
        calc
          _ ≤ (1000000 * (I.card : ℝ) * b * (Q : ℝ)^2 * r) * a^s :=
            mul_le_mul_of_nonneg_right hnear hap.le
          _ = ((I.card : ℝ)*b*(Q : ℝ)^2 / 16) * (16000000 * r * a^s) := by ring
          _ ≤ ((I.card : ℝ)*b*(Q : ℝ)^2 / 16) * (a * r^s) :=
            mul_le_mul_of_nonneg_left htiny (by positivity)
          _ = ((I.card : ℝ)*a*b*(Q : ℝ)^2 / 16) * r^s := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hgrid hrp.le
    calc
      _ = (near S z r * a^s) * A^s := by ring
      _ ≤ ((S.card : ℝ) * r^s) * A^s := mul_le_mul_of_nonneg_right hmain hAp.le
      _ = _ := by ring

end Jarnik
end

/-! ## Averaging the relative budget -/

section
namespace Jarnik

/- A ball's cost inside a rectangle is clipped at the s-power of the long
semiaxis. This lets the same budget descend through arbitrarily many scales. -/
def touched (P : Set (ℝ × ℝ)) (z : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ x ∈ P, dist x z < r

noncomputable def fee (P : Set (ℝ × ℝ)) (a s : ℝ) (z : ℝ × ℝ) (r : ℝ) : ℝ := by
  classical
  exact if touched P z r then min (r ^ s) (a ^ s) else 0

theorem fee_bound (P : Set (ℝ × ℝ)) {a : ℝ} (ha : 0 < a)
    (s : ℝ) (z : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ fee P a s z r ∧ fee P a s z r ≤ r ^ s := by
  classical
  unfold fee
  split
  · exact ⟨le_min (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg ha.le _), min_le_left _ _⟩
  · exact ⟨le_rfl, Real.rpow_nonneg hr.le _⟩

theorem fee_sum (P : Set (ℝ × ℝ)) {a s : ℝ} (ha : 0 < a) (c : ℕ → ℝ × ℝ)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Summable (fun i => r i ^ s)) :
    Summable (fun i => fee P a s (c i) (r i)) :=
  Summable.of_nonneg_of_le (fun i => (fee_bound P ha s (c i) (hr i)).1)
    (fun i => (fee_bound P ha s (c i) (hr i)).2) ht

theorem touched_cost {P : Set (ℝ × ℝ)} {a s ε : ℝ} (ha : 0 < a) (c : ℕ → ℝ × ℝ)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Summable (fun i => r i ^ s))
    (hcheap : (∑' i, fee P a s (c i) (r i)) < ε * a ^ s)
    (i : ℕ) (hi : touched P (c i) (r i)) :
    min (r i ^ s) (a ^ s) < ε * a ^ s := by
  have hf := (fee_sum P ha c hr ht).le_tsum i
    (fun j _ => (fee_bound P ha s (c j) (hr j)).1)
  refine lt_of_le_of_lt ?_ (hf.trans_lt hcheap)
  simp [fee, hi]

theorem fee_aggregate (S : Finset (ℝ × ℝ)) {A B s : ℝ} (hA : 0 < A) (hBA : B ≤ A)
    (z : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    (∑ x ∈ S, fee (box x A B) A s z r) ≤ near S z (max r A) * min (r^s) (A^s) := by
  classical
  let d := min (r^s) (A^s)
  have hd : 0 ≤ d := le_min (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hA.le _)
  have he : near S z (max r A) * d =
      ∑ x ∈ S, if dist x z ≤ 2 * max r A then d else 0 := by
    rw [← Finset.sum_filter]
    simp [near]
  rw [show near S z (max r A) * min (r^s) (A^s) = _ from he]
  refine Finset.sum_le_sum ?_
  intro x _
  unfold fee
  split
  · next hx =>
      obtain ⟨y,hy,hyz⟩ := hx
      have hdist : dist x z ≤ 2 * max r A := by
        have hxy := box_dist hy hBA
        linarith [dist_triangle x y z, le_max_left r A, le_max_right r A]
      rw [if_pos hdist]
  · split
    · exact hd
    · exact le_rfl

theorem cheap_child {P : Set (ℝ × ℝ)} {a A B s ε : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hBA : B ≤ A) (he : ε < 1) (c : ℕ → ℝ × ℝ) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (ht : Summable (fun i => r i ^ s))
    (hcheap : (∑' i, fee P a s (c i) (r i)) < ε * a ^ s)
    (S : Finset (ℝ × ℝ)) (hS : 0 < (S.card : ℝ))
    (hnest : ∀ x ∈ S, box x A B ⊆ P)
    (hprofile : ∀ i, min (r i^s) (a^s) < ε * a^s →
      near S (c i) (max (r i) A) * min (r i^s) (A^s) * a^s ≤
        (S.card : ℝ) * A^s * r i^s) :
    ∃ x ∈ S, (∑' i, fee (box x A B) A s (c i) (r i)) < ε * A ^ s := by
  classical
  let f := fun i => fee P a s (c i) (r i)
  let g := fun x i => fee (box x A B) A s (c i) (r i)
  have ha' := Real.rpow_pos_of_pos ha s
  have hA' := Real.rpow_pos_of_pos hA s
  have hfs : Summable f := fee_sum P ha c hr ht
  have hgs (x) (_ : x ∈ S) : Summable (g x) := fee_sum _ hA c hr ht
  have hpt (i : ℕ) : (∑ x ∈ S, g x i) * a^s ≤ (S.card : ℝ) * A^s * f i := by
    by_cases hi : touched P (c i) (r i)
    · have hf := touched_cost ha c hr ht hcheap i hi
      have hlt : min (r i^s) (a^s) < a^s := hf.trans (mul_lt_of_lt_one_left ha' he)
      have hmin : r i ^ s < a ^ s := (min_lt_iff.mp hlt).resolve_right (lt_irrefl _)
      rw [show f i = r i ^ s by simp [f, fee, hi, min_eq_left hmin.le]]
      exact (mul_le_mul_of_nonneg_right (fee_aggregate S hA hBA (c i) (hr i)) ha'.le).trans
        (hprofile i hf)
    · have hz (x) (hx : x ∈ S) : g x i = 0 := by
        have hno : ¬ touched (box x A B) (c i) (r i) := by
          rintro ⟨u,hu,huc⟩
          exact hi ⟨u,hnest x hx hu,huc⟩
        simp [g, fee, hno]
      rw [Finset.sum_eq_zero hz, zero_mul]
      exact mul_nonneg (mul_nonneg hS.le hA'.le) (fee_bound P ha s (c i) (hr i)).1
  have hsum := ((summable_sum hgs).mul_right (a^s)).tsum_le_tsum hpt
    (hfs.mul_left ((S.card : ℝ) * A^s))
  rw [tsum_mul_right, Summable.tsum_finsetSum hgs, tsum_mul_left] at hsum
  refine Finset.exists_lt_of_sum_lt (s := S)
    (f := fun x => ∑' i, g x i) (g := fun _ => ε * A ^ s) ?_
  apply lt_of_mul_lt_mul_right _ ha'.le
  refine lt_of_le_of_lt hsum ?_
  calc (S.card : ℝ) * A^s * (∑' i, f i) < (S.card : ℝ) * A^s * (ε * a ^ s) :=
        mul_lt_mul_of_pos_left hcheap (mul_pos hS hA')
    _ = (∑ _x ∈ S, ε * A^s) * a^s := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Jarnik
end

/-! ## The divergence side by contradiction -/

section
open MeasureTheory
namespace Jarnik

/-- The lower bound via selection, with no construction of a limiting measure. -/
theorem lower {α β s : ℝ} (hα : 3 < α) (hαβ : α ≤ β) (hs : 0 < s)
    (hs1 : s < 1) (hcrit : α * s < 3) :
    ENNReal.ofReal s ≤ dimH (target α β) := by
  classical
  by_contra! hdim
  obtain ⟨ε,hε,hε1,hmargin⟩ := margin hs hs1
  obtain ⟨c,r,hr,ht,hcheap,hcover⟩ :=
    tinyCover (target α β) hs (show 0 < ε * (1/2 : ℝ)^s by positivity) hdim
  let F (P : Set (ℝ × ℝ)) : Prop :=
    ∃ (p : ℝ × ℝ) (a b : ℝ), 0 < b ∧ b ≤ a ∧ P = box p a b ∧
      (∀ z ∈ P, z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑' i, fee P a s (c i) (r i)) < ε * a ^ s
  let P0 := box ((1/2 : ℝ), (1/2 : ℝ)) (1/2) (1/2)
  have h0 : F P0 := by
    refine ⟨(1/2,1/2),1/2,1/2,by norm_num,le_rfl,rfl,?_,?_⟩
    · intro x hx
      change |x.1 - 1/2| ≤ 1/2 ∧ |x.2 - 1/2| ≤ 1/2 at hx
      rw [abs_le,abs_le] at hx
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · exact ((fee_sum P0 (by norm_num : (0 : ℝ) < 1/2) c hr ht).tsum_le_tsum
        (fun i => (fee_bound P0 (by norm_num : (0 : ℝ) < 1/2) s (c i) (hr i)).2)
        ht).trans_lt hcheap
  have hc : ∀ P, F P → IsCompact P ∧ P.Nonempty ∧
      ∀ x ∈ P, x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨p,a,b,hb,hba,rfl,hunit,_⟩
    exact ⟨compact_box p a b, ⟨p,by simp [box,hb.le,hb.le.trans hba]⟩,hunit⟩
  let R (N : ℕ) (P : Set (ℝ × ℝ)) := ¬ touched P (c N) (r N)
  suffices h : ∃ x ∈ target α β, ∀ N : ℕ, ∃ P, F P ∧ x ∈ P ∧ R N P by
    obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨N,hN⟩ := hcover x hx
    obtain ⟨P,_,hp,havoid⟩ := hx' N
    exact havoid ⟨x,hp,hN⟩
  apply descend (F := F) (R := R) P0 h0 hc
  rintro _ ⟨p,a,b,hb,hba,rfl,hunit,hpay⟩ N
  have ha := hb.trans_le hba
  have hpL := (hunit (p.1-a,p.2) (by
    simp [box,show p.1 - a - p.1 = -a by ring,abs_of_pos ha,hb.le])).1.1
  have hpR := (hunit (p.1+a,p.2) (by
    simp [box,abs_of_pos ha,hb.le])).1.2
  change 0 ≤ p.1-a at hpL
  change p.1+a ≤ 1 at hpR
  obtain ⟨N',hNN',hwidth⟩ := chooseBase hα (hr N) N
  obtain ⟨Q,hQ,haQ,hbQ,hfit,hsep,hvol,hmed⟩ := chooseScale ha hb hα hs hs1 hcrit N'
  have hQ0 : 1 ≤ Q := by omega
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ0
  have hq : ∀ q ∈ qs Q, Q ≤ q ∧ q ≤ 100 * Q ∧ q.Prime := by
    intro q hq
    simp only [qs,Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨hq.1.1,hq.1.2,hq.2⟩
  have hI : ∀ q ∈ qs Q, Q ≤ q ∧ q ≤ 100 * Q := fun q h => ⟨(hq q h).1,(hq q h).2.1⟩
  obtain ⟨S,hgrid,hS,hxy⟩ := gridLower (p := p) hQ0 hq (by linarith) (by linarith) haQ hbQ
  let A := (100*(Q:ℝ)) ^ (-α)
  let B := (100*(Q:ℝ)) ^ (-β)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBA : B ≤ A :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 100*(Q:ℝ)) (neg_le_neg hαβ)
  have hnest : ∀ x ∈ S, box x A B ⊆ box p a b := by
    intro x hx
    exact box_nest (hxy x hx) (hfit.trans (by linarith)) (hBA.trans hfit)
  have hSp : 0 < (S.card : ℝ) := by
    have h1 : 0 < (S.card : ℝ) * A ^ s :=
      ((Real.rpow_pos_of_pos ha s).trans_le hvol).trans_le
        (mul_le_mul_of_nonneg_right hgrid (Real.rpow_nonneg hA.le _))
    exact pos_of_mul_pos_left h1 (Real.rpow_nonneg hA.le _)
  have hband : ∀ x ∈ S, |x.2 - p.2| ≤ b := fun x hx => (hxy x hx).2.trans (by linarith)
  obtain ⟨x,hx,hcost⟩ := cheap_child ha hA hBA hε1 c hr ht hpay S hSp hnest
    (fun i hi => profile hQ0 hI hS hband ha (by linarith) hs hgrid hA hsep hvol hmed
      (c i) (hr i) (hmargin a (r i) ha (hr i) hi))
  refine ⟨box x A B, ⟨x,A,B,hB,hBA,rfl,
    fun u hu => hunit u (hnest x hx hu),hcost⟩, hnest x hx, ?_,
    box_approx hα (hα.trans_le hαβ) (hNN'.trans_lt hQ) hI (hS x hx)⟩
  intro hhit
  have hc' := touched_cost hA c hr ht hcost N hhit
  rw [min_eq_right (Real.rpow_le_rpow hA.le (hwidth Q hQ) hs.le)] at hc'
  exact (lt_irrefl _) (hc'.trans (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hA s) hε1))

end Jarnik
end

/-! ## Order of coordinates and conclusion -/

section
namespace Jarnik
open Set
open scoped ENNReal

theorem conclude (low : ∀ {α β s : ℝ}, 3 < α → α ≤ β → 0 < s → s < 1 →
    α * s < 3 → ENNReal.ofReal s ≤ dimH (target α β)) :
    ∀ α β : ℝ, 3 < α → 3 < β →
      dimH (target α β) = ENNReal.ofReal (3 / min α β) := by
  have ordered {a b : ℝ} (ha : 3 < a) (hab : a ≤ b) :
      dimH (target a b) = ENNReal.ofReal (3 / a) := by
    refine le_antisymm (upper ha hab) ?_
    by_contra! h
    have hfin : dimH (target a b) ≠ ⊤ := ne_of_lt (h.trans ENNReal.ofReal_lt_top)
    have apos : 0 < a := by linarith
    have hh : (dimH (target a b)).toReal < 3 / a := by
      have ht := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 h
      rwa [ENNReal.toReal_ofReal (div_nonneg (by norm_num) apos.le)] at ht
    obtain ⟨s, hs, hs'⟩ := exists_between hh
    have hs0 : 0 < s := ENNReal.toReal_nonneg.trans_lt hs
    have hs1 : s < 1 := hs'.trans ((div_lt_iff₀ apos).2 (by simpa using ha))
    have hsa : a * s < 3 := by
      rw [mul_comm]
      exact (lt_div_iff₀ apos).1 hs'
    exact (not_lt_of_ge (low ha hab hs0 hs1 hsa)) (by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hs)
  intro α β ha hb
  rcases le_total α β with h | h
  · rw [min_eq_left h]
    exact ordered ha h
  · rw [min_eq_right h]
    have hiso : Isometry (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
      apply Isometry.of_dist_eq
      intro x y
      simp [Prod.dist_eq, max_comm]
    have ht : Prod.swap '' target α β = target β α := by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        change x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 ∧ _ at hx
        obtain ⟨hx1,hx2,hq⟩ := hx
        refine ⟨hx2,hx1,?_⟩
        convert hq using 1
        ext q
        simp only [mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
        tauto
      · intro hz
        refine ⟨z.swap, ⟨hz.2.1,hz.1,?_⟩, Prod.swap_swap z⟩
        have hq := hz.2.2
        convert hq using 1
        ext q
        simp only [mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
        tauto
    rw [← hiso.dimH_image (target α β), ht]
    exact ordered hb h

end Jarnik
end

theorem OMA.solution : type_of% @OMA.S_mo_314398.main := by
  exact Jarnik.conclude Jarnik.lower
