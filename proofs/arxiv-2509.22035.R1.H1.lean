import OMAReductions.R_arxiv_2509_22035_R1
import Mathlib

-- Step arxiv-2509.22035.R1.H1 of reduction arxiv-2509.22035.R1.
-- The body below is the ACCEPTED root proof proofs/arxiv-2509.22035.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_arxiv_2509_22035, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_arxiv_2509_22035).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).
/- Proof of arxiv-2509.22035 (Instanes): sharp L^p point evaluation on the unit circle. -/
namespace ProofArxiv250922035
open MeasureTheory hiding integral_const_mul integral_mul_const integral_const integral_nonneg norm_integral_le_integral_norm integral_finsetSum
open intervalIntegral Polynomial
open Finset hiding pi Icc uIcc
open Real hiding exp
open scoped Real
open Complex (I exp)
open Set (Icc uIcc)
private abbrev mlL {α : Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_left h hc
private abbrev mlR {α : Type*} [Mul α] [Zero α] [Preorder α] [MulPosMono α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
private abbrev dlR {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := div_le_div_of_nonneg_right h hc
private abbrev dlL {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] {a b c : α} (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) := div_le_div_of_nonneg_left ha hc h
private abbrev rpn {x : ℝ} (hx : 0 ≤ x) (y : ℝ) := Real.rpow_nonneg hx y
private abbrev rpl {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {z : ℝ} (hz : 0 ≤ z) := Real.rpow_le_rpow hx hxy hz
private abbrev llt {α : Type*} [Preorder α] {a b : α} (h : a < b) := le_of_lt h
private abbrev ngt {α : Type*} [Preorder α] {a b : α} (h : a < b) := ne_of_gt h
private abbrev abn (a : ℝ) := abs_nonneg a
private abbrev abA (a b : ℝ) := abs_add_le a b
private abbrev abS (a b c : ℝ) := abs_sub_le a b c
private abbrev odl {a b : ℝ} (ha : 0 < a) (h : a ≤ b) := one_div_le_one_div_of_le ha h
noncomputable def L0 (f : ℝ → ℝ) : ℝ :=
 (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), f θ
noncomputable def L1 (K : ℝ → ℂ) (q : ℝ) : ℝ :=
 L0 (fun θ => ‖K θ‖ ^ q)
noncomputable def L2 (K : ℝ → ℂ) (p : ℝ) : ℝ :=
 (L1 K (p / (p - 1))) ^ (p - 1)
lemma L3 {f : ℝ → ℝ} (hf : ∀ θ ∈ Icc (0 : ℝ) (2 * π), 0 ≤ f θ) :
   0 ≤ L0 f := by
 unfold L0
 apply mul_nonneg
 · positivity
 · apply integral_nonneg (by positivity)
   exact fun θ hθ => hf θ hθ
lemma L4 (c : ℝ) : L0 (fun _ => c) = c := by
 unfold L0
 rw [integral_const, sub_zero, smul_eq_mul]
 have hpi : (2 * π : ℝ) ≠ 0 := by positivity
 field_simp [hpi]
lemma L5 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
   (hfg : ∀ θ ∈ Icc (0 : ℝ) (2 * π), f θ ≤ g θ) :
   L0 f ≤ L0 g := by
 unfold L0
 apply mlL _ (by positivity)
 exact integral_mono_on (by positivity)
   (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hfg
lemma L6 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
   L0 (fun θ => f θ + g θ) = L0 f + L0 g := by
 unfold L0
 rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
   mul_add]
lemma L7 (c : ℝ) {f : ℝ → ℝ} :
   L0 (fun θ => c * f θ) = c * L0 f := by
 unfold L0
 rw [integral_const_mul]
 ring
lemma L8 {f : ℝ → ℝ} (hf : Continuous f)
   (hf0 : ∀ θ ∈ Icc (0 : ℝ) (2 * π), 0 ≤ f θ) :
   L0 f = 0 ↔ ∀ θ ∈ Icc (0 : ℝ) (2 * π), f θ = 0 := by
 unfold L0
 have hpi : (1 / (2 * π) : ℝ) ≠ 0 := by positivity
 rw [mul_eq_zero, or_iff_right hpi]
 constructor
 · intro h θ hθ
   by_contra hne
   have hpos : 0 < f θ := lt_of_le_of_ne (hf0 θ hθ) (Ne.symm hne)
   obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hf θ (f θ / 2) (by linarith)
   set a := max 0 (θ - δ / 2)
   set b := min (2 * π) (θ + δ / 2)
   have ha0 : 0 ≤ a := le_max_left _ _
   have hb2pi : b ≤ 2 * π := min_le_left _ _
   have hab : a < b := by
     simp only [a, b, lt_min_iff, max_lt_iff]
     refine ⟨⟨by positivity, by linarith [hθ.2]⟩, ⟨by linarith [hθ.1], by linarith⟩⟩
   have hsplit : ∫ x in (0 : ℝ)..(2 * π), f x =
       (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..b, f x) + (∫ x in b..(2 * π), f x) := by
     rw [integral_add_adjacent_intervals
           (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
         integral_add_adjacent_intervals
           (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
   have h1 : 0 ≤ ∫ x in (0 : ℝ)..a, f x :=
     integral_nonneg ha0 fun x hx => hf0 x ⟨hx.1, le_trans hx.2 (le_trans (llt hab) hb2pi)⟩
   have h3 : 0 ≤ ∫ x in b..(2 * π), f x :=
     integral_nonneg hb2pi fun x hx => hf0 x ⟨le_trans (le_trans ha0 (llt hab)) hx.1, hx.2⟩
   have h2 : (b - a) * (f θ / 2) ≤ ∫ x in a..b, f x := by
     have hconst : ∫ _x in a..b, (f θ / 2) = (b - a) * (f θ / 2) := by
       rw [integral_const, smul_eq_mul]
     rw [← hconst]
     refine integral_mono_on (llt hab)
       (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) ?_
     intro x hx
     have hx1 : θ - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
     have hx2 : x ≤ θ + δ / 2 := le_trans hx.2 (min_le_right _ _)
     have hd : dist x θ < δ := by
       rw [Real.dist_eq, abs_lt]; constructor <;> linarith
     have hb := hball x hd
     rw [Real.dist_eq, abs_lt] at hb
     linarith
   have hpos_int : 0 < (b - a) * (f θ / 2) := mul_pos (sub_pos.mpr hab) (by linarith)
   linarith
 · intro h
   rw [integral_congr (g := fun _ => (0 : ℝ)) (fun θ hθ => by
     rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hθ
     exact h θ hθ)]
   simp
lemma L9 {p : ℝ} (hp : 1 < p) {f g : ℝ → ℝ}
   (hf : Continuous f) (hg : Continuous g)
   (hf0 : ∀ θ, 0 ≤ f θ) (hg0 : ∀ θ, 0 ≤ g θ) :
   (L0 (fun θ => f θ * g θ)) ^ p ≤
     L0 (fun θ => f θ ^ p) * (L0 (fun θ => g θ ^ (p / (p - 1)))) ^ (p - 1) := by
 set q := p / (p - 1)
 have hp0 : 0 < p := by linarith
 have hp1 : 0 < p - 1 := by linarith
 have hq0 : 0 < q := div_pos hp0 hp1
 have h1p : 0 ≤ 1 / p := by positivity
 have h1q : 0 ≤ 1 / q := by positivity
 have hpq : 1 / p + 1 / q = 1 := by
   simp only [q]
   field_simp [ngt hp0, ngt hp1]
   ring
 have hfp_cont : Continuous (fun θ => f θ ^ p) :=
   hf.rpow_const (fun _ => Or.inr (llt hp0))
 have hgq_cont : Continuous (fun θ => g θ ^ q) :=
   hg.rpow_const (fun _ => Or.inr (llt hq0))
 set A := L0 (fun θ => f θ ^ p)
 set B := L0 (fun θ => g θ ^ q)
 have hA0 : 0 ≤ A := L3 fun θ _ => rpn (hf0 θ) _
 have hB0 : 0 ≤ B := L3 fun θ _ => rpn (hg0 θ) _
 by_cases hA : A = 0
 · have hfz : ∀ θ ∈ Icc (0 : ℝ) (2 * π), f θ = 0 := by
     intro θ hθ
     have := (L8 hfp_cont (fun x _ => rpn (hf0 x) _)).mp hA θ hθ
     exact (Real.rpow_eq_zero (hf0 θ) (ngt hp0)).mp this
   have hfg0 : L0 (fun θ => f θ * g θ) = 0 :=
     (L8 (f := fun θ => f θ * g θ) (hf.mul hg)
       (fun x _ => mul_nonneg (hf0 x) (hg0 x))).mpr
       (fun θ hθ => by rw [hfz θ hθ, zero_mul])
   rw [hfg0, zero_rpow (ngt hp0), hA, zero_mul]
 · by_cases hB : B = 0
   · have hgz : ∀ θ ∈ Icc (0 : ℝ) (2 * π), g θ = 0 := by
       intro θ hθ
       have := (L8 hgq_cont (fun x _ => rpn (hg0 x) _)).mp hB θ hθ
       exact (Real.rpow_eq_zero (hg0 θ) (ngt hq0)).mp this
     have hfg0 : L0 (fun θ => f θ * g θ) = 0 :=
       (L8 (f := fun θ => f θ * g θ) (hf.mul hg)
         (fun x _ => mul_nonneg (hf0 x) (hg0 x))).mpr
         (fun θ hθ => by rw [hgz θ hθ, mul_zero])
     rw [hfg0, zero_rpow (ngt hp0), hB, zero_rpow (ngt hp1), mul_zero]
   · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
     have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
     have hstep : L0 (fun θ => (f θ / A ^ (1 / p)) * (g θ / B ^ (1 / q))) ≤ 1 := by
       have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
           (f θ / A ^ (1 / p)) * (g θ / B ^ (1 / q)) ≤
             (1 / p) * (f θ ^ p / A) + (1 / q) * (g θ ^ q / B) := by
         intro θ _
         have hu : 0 ≤ f θ ^ p / A := div_nonneg (rpn (hf0 θ) _) (llt hApos)
         have hv : 0 ≤ g θ ^ q / B := div_nonneg (rpn (hg0 θ) _) (llt hBpos)
         have hgm := Real.geom_mean_le_arith_mean2_weighted h1p h1q hu hv hpq
         have hl1 : (f θ ^ p / A) ^ (1 / p) = f θ / A ^ (1 / p) := by
           rw [div_rpow (rpn (hf0 θ) _) (llt hApos),
             ← rpow_mul (hf0 θ), mul_one_div_cancel (ngt hp0), rpow_one]
         have hl2 : (g θ ^ q / B) ^ (1 / q) = g θ / B ^ (1 / q) := by
           rw [div_rpow (rpn (hg0 θ) _) (llt hBpos),
             ← rpow_mul (hg0 θ), mul_one_div_cancel (ngt hq0), rpow_one]
         rwa [hl1, hl2] at hgm
       have hle := L5
         ((hf.div_const _).mul (hg.div_const _))
         (((hfp_cont.div_const _).const_mul _).add ((hgq_cont.div_const _).const_mul _)) hpt
       calc L0 (fun θ => (f θ / A ^ (1 / p)) * (g θ / B ^ (1 / q)))
           ≤ L0 (fun θ => (1 / p) * (f θ ^ p / A) + (1 / q) * (g θ ^ q / B)) := hle
         _ = (1 / p) * ((1 / A) * A) + (1 / q) * ((1 / B) * B) := by
             rw [L6 ((hfp_cont.div_const _).const_mul _) ((hgq_cont.div_const _).const_mul _)]
             have h1 : (fun θ => (1 / p) * (f θ ^ p / A)) = (fun θ => (1 / p * (1 / A)) * f θ ^ p) := by
               ext θ; ring
             have h2 : (fun θ => (1 / q) * (g θ ^ q / B)) = (fun θ => (1 / q * (1 / B)) * g θ ^ q) := by
               ext θ; ring
             rw [h1, h2, L7, L7]
             ring
         _ = 1 := by
             rw [one_div_mul_cancel (ngt hApos), one_div_mul_cancel (ngt hBpos)]
             linarith [hpq]
     have hrew : L0 (fun θ => (f θ / A ^ (1 / p)) * (g θ / B ^ (1 / q))) =
         (1 / (A ^ (1 / p) * B ^ (1 / q))) * L0 (fun θ => f θ * g θ) := by
       have hfun : (fun θ => (f θ / A ^ (1 / p)) * (g θ / B ^ (1 / q))) =
           (fun θ => (1 / (A ^ (1 / p) * B ^ (1 / q))) * (f θ * g θ)) := by
         ext θ; ring
       rw [hfun, L7]
     rw [hrew] at hstep
     have hdenom_pos : 0 < A ^ (1 / p) * B ^ (1 / q) :=
       mul_pos (rpow_pos_of_pos hApos _) (rpow_pos_of_pos hBpos _)
     have hprod : L0 (fun θ => f θ * g θ) ≤ A ^ (1 / p) * B ^ (1 / q) := by
       have hstep' : L0 (fun θ => f θ * g θ) / (A ^ (1 / p) * B ^ (1 / q)) ≤ 1 := by
         have : 1 / (A ^ (1 / p) * B ^ (1 / q)) * L0 (fun θ => f θ * g θ) =
             L0 (fun θ => f θ * g θ) / (A ^ (1 / p) * B ^ (1 / q)) := by ring
         linarith
       exact (div_le_one hdenom_pos).mp hstep'
     have havg0 : 0 ≤ L0 (fun θ => f θ * g θ) :=
       L3 fun θ _ => mul_nonneg (hf0 θ) (hg0 θ)
     calc (L0 (fun θ => f θ * g θ)) ^ p
         ≤ (A ^ (1 / p) * B ^ (1 / q)) ^ p := rpl havg0 hprod (llt hp0)
       _ = (A ^ (1 / p)) ^ p * (B ^ (1 / q)) ^ p :=
           mul_rpow (rpn hA0 _) (rpn hB0 _)
       _ = A * B ^ (p - 1) := by
           rw [← rpow_mul hA0, one_div_mul_cancel (ngt hp0), rpow_one,
             ← rpow_mul hB0]
           congr 2
           simp only [q]
           field_simp [ngt hp0, ngt hp1]
lemma L10 {K : ℝ → ℂ} (hK : Continuous K)
   {p₁ p p₂ A₁ A₂ : ℝ} (hp₁ : 1 < p₁) (hle₁ : p₁ ≤ p) (hle₂ : p ≤ p₂)
   (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
   (hb₁ : L2 K p₁ ≤ A₁) (hb₂ : L2 K p₂ ≤ A₂) :
   L2 K p ≤
     (if p₁ = p₂ then A₁
      else ((p₂ - p) / (p₂ - p₁)) * A₁ + ((p - p₁) / (p₂ - p₁)) * A₂) := by
 by_cases heq : p₁ = p₂
 · rw [if_pos heq]
   have hpp : p = p₁ := le_antisymm (heq ▸ hle₂) hle₁
   rwa [hpp]
 · rw [if_neg heq]
   have hlt12 : p₁ < p₂ := lt_of_le_of_ne (le_trans hle₁ hle₂) heq
   set t := (p - p₁) / (p₂ - p₁)
   have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
   have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
   have h1mt : 1 - t = (p₂ - p) / (p₂ - p₁) := by
     simp only [t]; field_simp [ngt (sub_pos.mpr hlt12)]; ring
   rw [← h1mt]
   by_cases ht0' : t = 0
   · have hpp : p = p₁ := by
       have : p - p₁ = 0 := (div_eq_zero_iff.mp ht0').resolve_right (ngt (sub_pos.mpr hlt12))
       linarith
     rw [ht0', sub_zero, one_mul, zero_mul, add_zero, hpp]
     exact hb₁
   · by_cases ht1' : t = 1
     · have hpp : p = p₂ := by
         have : p - p₁ = p₂ - p₁ := (div_eq_one_iff_eq (ngt (sub_pos.mpr hlt12))).mp ht1'
         linarith
       rw [ht1', sub_self, zero_mul, one_mul, zero_add, hpp]
       exact hb₂
     · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
       have h1mt_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht1')
       have hp1_gt0 : 0 < p₁ - 1 := by linarith
       have hp_gt0 : 0 < p - 1 := by linarith
       have hp2_gt0 : 0 < p₂ - 1 := by linarith
       have hp_eq : p = (1 - t) * p₁ + t * p₂ := by
         simp only [t]; field_simp [ngt (sub_pos.mpr hlt12)]; ring
       set α := (1 - t) * (p₁ - 1) / (p - 1)
       set β := t * (p₂ - 1) / (p - 1)
       have hα_pos : 0 < α := div_pos (mul_pos h1mt_pos hp1_gt0) hp_gt0
       have hβ_pos : 0 < β := div_pos (mul_pos ht_pos hp2_gt0) hp_gt0
       have hαβ : α + β = 1 := by
         simp only [α, β]
         rw [← add_div, div_eq_one_iff_eq (ngt hp_gt0)]
         linarith [hp_eq]
       have hr_gt1 : 1 < 1 / α := by
         rw [one_lt_div hα_pos]; linarith
       have hr_conj : (1 / α) / (1 / α - 1) = 1 / β := by
         have h1 : 1 / α - 1 = β / α := by
           field_simp [ngt hα_pos]; linarith [hαβ]
         rw [h1]
         field_simp [ngt hα_pos, ngt hβ_pos]
       set q₁ := p₁ / (p₁ - 1)
       set q := p / (p - 1)
       set q₂ := p₂ / (p₂ - 1)
       have hq₁_pos : 0 < q₁ := div_pos (by linarith) hp1_gt0
       have hq₂_pos : 0 < q₂ := div_pos (by linarith) hp2_gt0
       have hq_comb : α * q₁ + β * q₂ = q := by
         simp only [α, β, q₁, q₂, q]
         field_simp [ngt hp1_gt0, ngt hp2_gt0, ngt hp_gt0]
         nlinarith [hp_eq]
       have hf_cont : Continuous (fun θ => ‖K θ‖ ^ (α * q₁)) :=
         hK.norm.rpow_const (fun _ => Or.inr (llt (mul_pos hα_pos hq₁_pos)))
       have hg_cont : Continuous (fun θ => ‖K θ‖ ^ (β * q₂)) :=
         hK.norm.rpow_const (fun _ => Or.inr (llt (mul_pos hβ_pos hq₂_pos)))
       have hhold := L9 hr_gt1 hf_cont hg_cont
         (fun θ => rpn (norm_nonneg _) _)
         (fun θ => rpn (norm_nonneg _) _)
       have hfg_eq : (fun θ => ‖K θ‖ ^ (α * q₁) * ‖K θ‖ ^ (β * q₂)) = (fun θ => ‖K θ‖ ^ q) := by
         ext θ
         by_cases h0 : ‖K θ‖ = 0
         · rw [h0, zero_rpow (ngt (mul_pos hα_pos hq₁_pos)),
             zero_rpow (ngt (mul_pos hβ_pos hq₂_pos)), zero_mul,
             zero_rpow (ngt (div_pos (by linarith) hp_gt0))]
         · rw [← rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)), hq_comb]
       have hfp_eq : (fun θ => (‖K θ‖ ^ (α * q₁)) ^ (1 / α)) = (fun θ => ‖K θ‖ ^ q₁) := by
         ext θ
         rw [← rpow_mul (norm_nonneg _), mul_assoc, mul_comm q₁, ← mul_assoc,
           mul_one_div_cancel (ngt hα_pos), one_mul]
       have hgq_eq : (fun θ => (‖K θ‖ ^ (β * q₂)) ^ ((1 / α) / (1 / α - 1))) =
           (fun θ => ‖K θ‖ ^ q₂) := by
         ext θ
         rw [hr_conj, ← rpow_mul (norm_nonneg _), mul_assoc, mul_comm q₂, ← mul_assoc,
           mul_one_div_cancel (ngt hβ_pos), one_mul]
       rw [hfg_eq, hfp_eq, hgq_eq] at hhold
       have hN_nn : 0 ≤ L1 K q :=
         L3 fun θ _ => rpn (norm_nonneg _) _
       have hN1_nn : 0 ≤ L1 K q₁ :=
         L3 fun θ _ => rpn (norm_nonneg _) _
       have hN2_nn : 0 ≤ L1 K q₂ :=
         L3 fun θ _ => rpn (norm_nonneg _) _
       have hpow_le : L1 K q ≤ L1 K q₁ ^ α * L1 K q₂ ^ β := by
         have hhold' : L1 K q ^ (1 / α) ≤
             L1 K q₁ * L1 K q₂ ^ (1 / α - 1) := hhold
         have h1 := rpl (rpn hN_nn _) hhold' (llt hα_pos)
         rw [← rpow_mul hN_nn, one_div_mul_cancel (ngt hα_pos), rpow_one,
           mul_rpow hN1_nn (rpn hN2_nn _), ← rpow_mul hN2_nn] at h1
         have hexp : (1 / α - 1) * α = β := by
           field_simp [ngt hα_pos]; linarith [hαβ]
         rwa [hexp] at h1
       have hJ_le : L2 K p ≤ L2 K p₁ ^ (1 - t) * L2 K p₂ ^ t := by
         unfold L2
         calc (L1 K q) ^ (p - 1)
             ≤ (L1 K q₁ ^ α * L1 K q₂ ^ β) ^ (p - 1) :=
               rpl hN_nn hpow_le (llt hp_gt0)
           _ = (L1 K q₁ ^ α) ^ (p - 1) * (L1 K q₂ ^ β) ^ (p - 1) :=
               mul_rpow (rpn hN1_nn _) (rpn hN2_nn _)
           _ = (L1 K q₁ ^ (p₁ - 1)) ^ (1 - t) * (L1 K q₂ ^ (p₂ - 1)) ^ t := by
               rw [← rpow_mul hN1_nn, ← rpow_mul hN1_nn,
                 ← rpow_mul hN2_nn, ← rpow_mul hN2_nn]
               have e1 : α * (p - 1) = (p₁ - 1) * (1 - t) := by
                 simp only [α]; field_simp [ngt hp_gt0]
               have e2 : β * (p - 1) = (p₂ - 1) * t := by
                 simp only [β]; field_simp [ngt hp_gt0]
               rw [e1, e2]
       have hJ1_nn : 0 ≤ L2 K p₁ := rpn hN1_nn _
       have hJ2_nn : 0 ≤ L2 K p₂ := rpn hN2_nn _
       calc L2 K p
           ≤ L2 K p₁ ^ (1 - t) * L2 K p₂ ^ t := hJ_le
         _ ≤ A₁ ^ (1 - t) * A₂ ^ t :=
             mul_le_mul (rpl hJ1_nn hb₁ (llt h1mt_pos))
               (rpl hJ2_nn hb₂ (llt ht_pos))
               (rpn hJ2_nn _) (rpn hA₁ _)
         _ ≤ (1 - t) * A₁ + t * A₂ :=
             Real.geom_mean_le_arith_mean2_weighted (llt h1mt_pos) (llt ht_pos)
               hA₁ hA₂ (by ring)
lemma L11 {K : ℝ → ℂ} (hK : Continuous K) {d : ℕ}
   {p₁ p p₂ : ℝ} (hp₁ : 1 < p₁) (hle₁ : p₁ ≤ p) (hle₂ : p ≤ p₂)
   (hb₁ : L2 K p₁ ≤ (d : ℝ) * p₁ / 2 + 1)
   (hb₂ : L2 K p₂ ≤ (d : ℝ) * p₂ / 2 + 1) :
   L2 K p ≤ (d : ℝ) * p / 2 + 1 := by
 have hA₁ : 0 ≤ (d : ℝ) * p₁ / 2 + 1 := by positivity
 have hA₂ : 0 ≤ (d : ℝ) * p₂ / 2 + 1 := by
   have : 0 ≤ p₂ := by linarith
   positivity
 have h := L10 hK hp₁ hle₁ hle₂ hA₁ hA₂ hb₁ hb₂
 by_cases heq : p₁ = p₂
 · rw [if_pos heq] at h
   have hpp : p = p₁ := le_antisymm (heq ▸ hle₂) hle₁
   rwa [hpp]
 · rw [if_neg heq] at h
   have hne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
   have hlin : (p₂ - p) / (p₂ - p₁) * ((d : ℝ) * p₁ / 2 + 1) +
       (p - p₁) / (p₂ - p₁) * ((d : ℝ) * p₂ / 2 + 1) = (d : ℝ) * p / 2 + 1 := by
     field_simp [hne]; ring
   rwa [hlin] at h
lemma L12 {d : ℕ} {K : ℝ → ℂ} (hK : Continuous K)
   (hrep : ∀ k ≤ d,
     (1 / (2 * π) : ℂ) *
       ∫ θ in (0 : ℝ)..(2 * π),
         exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (K θ) = 1)
   {p : ℝ} (hp : 1 < p) (P : Polynomial ℂ) (hP : P.natDegree ≤ d) :
   ‖P.eval 1‖ ^ p ≤ L2 K p * OMA.S_arxiv_2509_22035.lpPow P p := by
 have hPeval : P.eval 1 =
     (1 / (2 * π) : ℂ) *
       ∫ θ in (0 : ℝ)..(2 * π),
         P.eval (exp ((θ : ℂ) * I)) * starRingEnd ℂ (K θ) := by
   have hexp : ∀ θ : ℝ, P.eval (exp ((θ : ℂ) * I)) * starRingEnd ℂ (K θ) =
       ∑ k ∈ Finset.range (d + 1),
         P.coeff k * (exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (K θ)) := by
     intro θ
     rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), sum_mul]
     refine sum_congr rfl fun k _ => ?_
     rw [← Complex.exp_nat_mul]
     ring
   simp_rw [hexp]
   rw [integral_finsetSum]
   · rw [mul_sum]
     have h1 : P.eval 1 = ∑ k ∈ Finset.range (d + 1), P.coeff k := by
       rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
       simp
     rw [h1]
     refine sum_congr rfl fun k hk => ?_
     rw [integral_const_mul]
     have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
     have hr := hrep k hkd
     calc P.coeff k = P.coeff k * 1 := (mul_one _).symm
       _ = P.coeff k * ((1 / (2 * π) : ℂ) *
             ∫ θ in (0 : ℝ)..(2 * π),
               exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (K θ)) := by rw [hr]
       _ = (1 / (2 * π) : ℂ) * (P.coeff k *
             ∫ θ in (0 : ℝ)..(2 * π),
               exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (K θ)) := by ring
   · intro k _
     have hc : Continuous (fun θ : ℝ =>
         P.coeff k * (exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (K θ))) := by
       fun_prop
     exact hc.intervalIntegrable _ _
 have hnorm_le : ‖P.eval 1‖ ≤
     L0 (fun θ => ‖P.eval (exp ((θ : ℂ) * I))‖ * ‖K θ‖) := by
   rw [hPeval, norm_mul]
   have hcnorm : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
     have hpos : (0 : ℝ) < 2 * π := by positivity
     rw [one_div, norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
       Complex.norm_real, Real.norm_of_nonneg (llt hpos), one_div]
   rw [hcnorm]
   unfold L0
   apply mlL _ (by positivity)
   have htri := norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 2 * π)
     (μ := volume)
     (f := fun θ => P.eval (exp ((θ : ℂ) * I)) * starRingEnd ℂ (K θ))
     (by positivity)
   refine le_trans htri (le_of_eq ?_)
   congr 1; ext θ
   rw [norm_mul, Complex.norm_conj]
 have hPcont : Continuous (fun θ : ℝ => ‖P.eval (exp ((θ : ℂ) * I))‖) := by
   have : Continuous (fun θ : ℝ => P.eval (exp ((θ : ℂ) * I))) :=
     P.continuous.comp (by fun_prop)
   exact this.norm
 have hhold := L9 hp hPcont hK.norm
   (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
 have hp0 : 0 < p := by linarith
 calc ‖P.eval 1‖ ^ p
     ≤ (L0 (fun θ => ‖P.eval (exp ((θ : ℂ) * I))‖ * ‖K θ‖)) ^ p :=
       rpl (norm_nonneg _) hnorm_le (llt hp0)
   _ ≤ L0 (fun θ => ‖P.eval (exp ((θ : ℂ) * I))‖ ^ p) *
         (L0 (fun θ => ‖K θ‖ ^ (p / (p - 1)))) ^ (p - 1) := hhold
   _ = L2 K p * OMA.S_arxiv_2509_22035.lpPow P p := by
       rw [mul_comm]; rfl
lemma reduce_theta_zero {d : ℕ} {p : ℝ}
   (h0 : ∀ Q : Polynomial ℂ, Q.natDegree ≤ d →
     ‖Q.eval 1‖ ^ p ≤ ((d : ℝ) * p / 2 + 1) * OMA.S_arxiv_2509_22035.lpPow Q p)
   (P : Polynomial ℂ) (hP : P.natDegree ≤ d) (θ : ℝ) :
   ‖P.eval (exp ((θ : ℂ) * I))‖ ^ p ≤
     ((d : ℝ) * p / 2 + 1) * OMA.S_arxiv_2509_22035.lpPow P p := by
 set w := exp ((θ : ℂ) * I)
 set Q := P.comp (Polynomial.C w * Polynomial.X)
 have hQdeg : Q.natDegree ≤ d := by
   calc Q.natDegree ≤ P.natDegree * (Polynomial.C w * Polynomial.X).natDegree :=
         Polynomial.natDegree_comp_le
     _ ≤ P.natDegree * 1 := by
         apply Nat.mul_le_mul_left
         exact le_trans Polynomial.natDegree_mul_le (by simp)
     _ = P.natDegree := mul_one _
     _ ≤ d := hP
 have hQeval1 : Q.eval 1 = P.eval w := by
   simp [Q, Polynomial.eval_comp]
 have hQlp : OMA.S_arxiv_2509_22035.lpPow Q p = OMA.S_arxiv_2509_22035.lpPow P p := by
   unfold OMA.S_arxiv_2509_22035.lpPow
   congr 1
   have hfun : (fun t : ℝ => ‖Q.eval (exp ((t : ℂ) * I))‖ ^ p) =
       (fun t : ℝ => ‖P.eval (exp (((t + θ : ℝ) : ℂ) * I))‖ ^ p) := by
     ext t
     simp only [Q, w, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
       Polynomial.eval_X, ← Complex.exp_add]
     congr 3; push_cast; ring
   rw [hfun]
   have hper : Function.Periodic
       (fun t : ℝ => ‖P.eval (exp ((t : ℂ) * I))‖ ^ p) (2 * π) := by
     intro t
     dsimp only
     have he : exp (((t + 2 * π : ℝ) : ℂ) * I) =
         exp ((t : ℂ) * I) := by
       push_cast
       rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
     rw [he]
   have hshift : ∫ t in (0 : ℝ)..(2 * π),
       ‖P.eval (exp (((t + θ : ℝ) : ℂ) * I))‖ ^ p =
       ∫ u in θ..(2 * π + θ),
         ‖P.eval (exp ((u : ℂ) * I))‖ ^ p := by
     simpa [zero_add] using integral_comp_add_right
       (f := fun u : ℝ => ‖P.eval (exp ((u : ℂ) * I))‖ ^ p)
       θ (a := (0 : ℝ)) (b := 2 * π)
   rw [hshift]
   have := hper.intervalIntegral_add_eq θ 0
   simpa [add_comm] using this
 have hres := h0 Q hQdeg
 rwa [hQeval1, hQlp] at hres
lemma reduce_p_to_2_4
   (h24 : ∀ (d : ℕ) (r : ℝ), 2 ≤ r → r ≤ 4 → ∀ Q : Polynomial ℂ, Q.natDegree ≤ d →
     ‖Q.eval 1‖ ^ r ≤ ((d : ℝ) * r / 2 + 1) * OMA.S_arxiv_2509_22035.lpPow Q r)
   (d : ℕ) (p : ℝ) (hp : 2 ≤ p) (P : Polynomial ℂ) (hP : P.natDegree ≤ d) :
   ‖P.eval 1‖ ^ p ≤ ((d : ℝ) * p / 2 + 1) * OMA.S_arxiv_2509_22035.lpPow P p := by
 set k : ℕ := Nat.floor (p / 2)
 have hk_ge1 : 1 ≤ k := Nat.le_floor (by linarith)
 have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
 have hk_le : (k : ℝ) ≤ p / 2 := Nat.floor_le (by linarith)
 have hk_lt : p / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (p / 2)
 set r : ℝ := p / (k : ℝ)
 have hr2 : 2 ≤ r := (le_div_iff₀ hk_pos).mpr (by linarith)
 have hr4 : r ≤ 4 := by
   rw [div_le_iff₀ hk_pos]
   have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
   linarith
 have hkr : (k : ℝ) * r = p := mul_div_cancel₀ p (ngt hk_pos)
 have hQdeg : (P ^ k).natDegree ≤ k * d :=
   le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hP)
 have hres := h24 (k * d) r hr2 hr4 (P ^ k) hQdeg
 have hpow : ∀ z : ℂ, ‖(P ^ k).eval z‖ ^ r = ‖P.eval z‖ ^ p := by
   intro z
   rw [Polynomial.eval_pow, norm_pow, ← rpow_natCast, ← rpow_mul (norm_nonneg _), hkr]
 have hlp : OMA.S_arxiv_2509_22035.lpPow (P ^ k) r = OMA.S_arxiv_2509_22035.lpPow P p := by
   unfold OMA.S_arxiv_2509_22035.lpPow
   congr 1
   exact integral_congr fun θ _ => hpow _
 have hconst : ((k * d : ℕ) : ℝ) * r / 2 + 1 = (d : ℝ) * p / 2 + 1 := by
   push_cast
   rw [mul_assoc, mul_comm (d : ℝ) r, ← mul_assoc, hkr]
   ring
 rwa [hpow 1, hlp, hconst] at hres
lemma case_d_zero {p : ℝ} (P : Polynomial ℂ) (hP : P.natDegree ≤ 0) :
   ‖P.eval 1‖ ^ p ≤ ((0 : ℕ) * p / 2 + 1) * OMA.S_arxiv_2509_22035.lpPow P p := by
 have hdeg : P.natDegree = 0 := Nat.eq_zero_of_le_zero hP
 rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
 simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, one_mul, Polynomial.eval_C]
 unfold OMA.S_arxiv_2509_22035.lpPow
 simp only [Polynomial.eval_C]
 have h := L4 (‖P.coeff 0‖ ^ p)
 unfold L0 at h
 linarith
lemma L13 (n : ℤ) :
   (1 / (2 * π) : ℂ) *
     ∫ θ in (0 : ℝ)..(2 * π), exp ((n : ℂ) * (θ : ℂ) * I) =
     if n = 0 then 1 else 0 := by
 have hpi : (2 * π : ℂ) ≠ 0 := by
   exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
 split_ifs with hn
 · subst hn
   simp only [Int.cast_zero, zero_mul, Complex.exp_zero, integral_const,
     sub_zero]
   rw [Complex.real_smul]
   push_cast
   field_simp [hpi]
 · have hni : (n : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
   have hint : ∫ θ in (0 : ℝ)..(2 * π), exp ((n : ℂ) * (θ : ℂ) * I) = 0 := by
     have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
         HasDerivAt (fun x : ℝ => exp ((n : ℂ) * I * (x : ℂ)) / ((n : ℂ) * I))
           (exp ((n : ℂ) * (θ : ℂ) * I)) θ := by
       intro θ _
       have h1 : HasDerivAt (fun x : ℝ => (n : ℂ) * I * (x : ℂ)) ((n : ℂ) * I) θ := by
         simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((n : ℂ) * I)
       have h2 := (h1.cexp).div_const ((n : ℂ) * I)
       have hval : exp ((n : ℂ) * I * (θ : ℂ)) * ((n : ℂ) * I) /
           ((n : ℂ) * I) = exp ((n : ℂ) * (θ : ℂ) * I) := by
         rw [mul_div_cancel_right₀ _ hni]
         congr 1; ring
       rwa [hval] at h2
     rw [integral_eq_sub_of_hasDerivAt hderiv
       (Continuous.intervalIntegrable (by fun_prop) _ _)]
     have h2pi : exp ((n : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
       have : (n : ℂ) * I * ((2 * π : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) := by
         push_cast; ring
       rw [this, Complex.exp_int_mul_two_pi_mul_I]
     rw [h2pi]
     simp
   rw [hint, mul_zero]
noncomputable def L14 (d : ℕ) (θ : ℝ) : ℂ :=
 ∑ k ∈ Finset.range (d + 1), exp ((k : ℂ) * (θ : ℂ) * I)
lemma L15 (d : ℕ) : Continuous (L14 d) := by
 unfold L14
 fun_prop
lemma L16 (d : ℕ) :
   ∀ k ≤ d, (1 / (2 * π) : ℂ) *
     ∫ θ in (0 : ℝ)..(2 * π),
       exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (L14 d θ) = 1 := by
 intro k hk
 unfold L14
 have hfun : ∀ θ : ℝ, exp ((k : ℂ) * (θ : ℂ) * I) *
     starRingEnd ℂ (∑ j ∈ Finset.range (d + 1), exp ((j : ℂ) * (θ : ℂ) * I)) =
     ∑ j ∈ Finset.range (d + 1), exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
   intro θ
   rw [map_sum, mul_sum]
   refine sum_congr rfl fun j _ => ?_
   rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_natCast, Complex.conj_ofReal,
     Complex.conj_I, ← Complex.exp_add]
   congr 1; push_cast; ring
 simp_rw [hfun]
 rw [integral_finsetSum]
 · rw [mul_sum]
   have hsum : ∑ j ∈ Finset.range (d + 1),
       (1 / (2 * π) : ℂ) *
         ∫ θ in (0 : ℝ)..(2 * π),
           exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) =
       ∑ j ∈ Finset.range (d + 1), if (k : ℤ) - (j : ℤ) = 0 then (1 : ℂ) else 0 := by
     refine sum_congr rfl fun j _ => L13 ((k : ℤ) - (j : ℤ))
   rw [hsum]
   have hkmem : k ∈ Finset.range (d + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
   rw [Finset.sum_eq_single k]
   · simp
   · intro j _ hjk
     rw [if_neg (sub_ne_zero.mpr (by exact_mod_cast hjk.symm))]
   · intro h; exact absurd hkmem h
 · intro j _
   exact (Continuous.intervalIntegrable (by fun_prop) _ _)
lemma L17 (d : ℕ) :
   L2 (L14 d) 2 = (d : ℝ) * 2 / 2 + 1 := by
 have h2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
 have h21 : (2 : ℝ) - 1 = 1 := by norm_num
 unfold L2 L1
 rw [h2, h21, rpow_one]
 have hnormsq : ∀ θ : ℝ, ‖L14 d θ‖ ^ (2 : ℝ) =
     (L14 d θ * starRingEnd ℂ (L14 d θ)).re := by
   intro θ
   rw [rpow_two, Complex.mul_conj, Complex.normSq_eq_norm_sq]
   exact (Complex.ofReal_re _).symm
 have havg : L0 (fun θ => ‖L14 d θ‖ ^ (2 : ℝ)) = (d : ℝ) + 1 := by
   have hcomplex : (1 / (2 * π) : ℂ) *
       ∫ θ in (0 : ℝ)..(2 * π),
         L14 d θ * starRingEnd ℂ (L14 d θ) = (d : ℂ) + 1 := by
     have hfun : ∀ θ : ℝ, L14 d θ * starRingEnd ℂ (L14 d θ) =
         ∑ k ∈ Finset.range (d + 1),
           exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (L14 d θ) := by
       intro θ; unfold L14; rw [sum_mul]
     simp_rw [hfun]
     rw [integral_finsetSum]
     · rw [mul_sum]
       have hsum : ∑ k ∈ Finset.range (d + 1),
           (1 / (2 * π) : ℂ) *
             ∫ θ in (0 : ℝ)..(2 * π),
               exp ((k : ℂ) * (θ : ℂ) * I) *
                 starRingEnd ℂ (L14 d θ) =
           ∑ _k ∈ Finset.range (d + 1), (1 : ℂ) := by
         refine sum_congr rfl fun k hk =>
           L16 d k (Nat.lt_succ_iff.mp (mem_range.mp hk))
       rw [hsum, sum_const, card_range, nsmul_eq_mul, mul_one]
       push_cast; ring
     · intro k _
       have hD := L15 d
       exact (Continuous.intervalIntegrable (by fun_prop) _ _)
   have hre := congr_arg Complex.re hcomplex
   have hre_lhs : ((1 / (2 * π) : ℂ) *
       ∫ θ in (0 : ℝ)..(2 * π),
         L14 d θ * starRingEnd ℂ (L14 d θ)).re =
       L0 (fun θ => ‖L14 d θ‖ ^ (2 : ℝ)) := by
     have hcast : (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; rfl
     rw [hcast, Complex.re_ofReal_mul]
     unfold L0
     congr 1
     have hint : IntervalIntegrable
         (fun θ => L14 d θ * starRingEnd ℂ (L14 d θ))
         volume (0 : ℝ) (2 * π) :=
       ((L15 d).mul
         (Complex.continuous_conj.comp (L15 d))).intervalIntegrable _ _
     change Complex.reCLM (∫ θ in (0 : ℝ)..(2 * π),
       L14 d θ * starRingEnd ℂ (L14 d θ)) = _
     rw [← Complex.reCLM.intervalIntegral_comp_comm hint]
     exact integral_congr fun θ _ => (hnormsq θ).symm
   rw [hre_lhs] at hre
   simpa using hre
 rw [havg]
 ring
lemma L18 {f g : ℝ → ℝ}
   (hf : Continuous f) (_hg : Continuous g)
   (h1 : ∀ t ∈ Set.Ioo (0 : ℝ) (π / 2), f (2 * t) = g t)
   (h2 : ∀ t ∈ Set.Ioo (0 : ℝ) (π / 2), f (2 * (π - t)) = g t) :
   L0 f = (2 / π) * ∫ t in (0 : ℝ)..(π / 2), g t := by
 unfold L0
 have hsub : ∫ θ in (0 : ℝ)..(2 * π), f θ = 2 * ∫ t in (0 : ℝ)..π, f (2 * t) := by
   have h := integral_comp_mul_left (a := (0 : ℝ)) (b := π) (f := f) (c := (2 : ℝ))
     (by norm_num)
   simp only [mul_zero, smul_eq_mul] at h
   have h2ne : (2 : ℝ) ≠ 0 := by norm_num
   have := congr_arg (fun x => 2 * x) h
   simp only [← mul_assoc] at this
   rw [mul_inv_cancel₀ h2ne, one_mul] at this
   exact this.symm
 rw [hsub]
 have hsplit : ∫ t in (0 : ℝ)..π, f (2 * t) =
     (∫ t in (0 : ℝ)..(π / 2), f (2 * t)) +
     (∫ t in (π / 2)..π, f (2 * t)) :=
   (integral_add_adjacent_intervals
     ((hf.comp (continuous_const_mul 2)).intervalIntegrable _ _)
     ((hf.comp (continuous_const_mul 2)).intervalIntegrable _ _)).symm
 rw [hsplit]
 have hpart1 : ∫ t in (0 : ℝ)..(π / 2), f (2 * t) = ∫ t in (0 : ℝ)..(π / 2), g t := by
   apply intervalIntegral.integral_congr_ae
   have hne : ∀ᵐ t ∂volume, t ≠ π / 2 := by
     rw [ae_iff]; simp
   filter_upwards [hne] with t ht hmem
   rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hmem
   exact h1 t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
 have hpart2 : ∫ t in (π / 2)..π, f (2 * t) = ∫ t in (0 : ℝ)..(π / 2), g t := by
   have hflip : ∫ t in (π / 2)..π, f (2 * t) =
       ∫ u in (0 : ℝ)..(π / 2), f (2 * (π - u)) := by
     have h := intervalIntegral.integral_comp_sub_left (f := fun x => f (2 * x))
       (a := (0 : ℝ)) (b := π / 2) π
     have h1' : π - π / 2 = π / 2 := by ring
     rw [sub_zero, h1'] at h
     exact h.symm
   rw [hflip]
   apply intervalIntegral.integral_congr_ae
   have hne : ∀ᵐ t ∂volume, t ≠ π / 2 := by
     rw [ae_iff]; simp
   filter_upwards [hne] with t ht hmem
   rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hmem
   exact h2 t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
 rw [hpart1, hpart2]
 have hpi : π ≠ 0 := Real.pi_ne_zero
 field_simp [hpi]
 ring
noncomputable def L19 (s : ℝ) : ℝ := sqrt (1 + s ^ 2)
noncomputable def L20 (s : ℝ) : ℝ := L19 s - s
lemma L21 (s : ℝ) : L19 s ^ 2 = 1 + s ^ 2 :=
 sq_sqrt (by positivity)
lemma L22 {s : ℝ} (hs : 0 < s) : 1 < L19 s := by
 unfold L19
 rw [Real.lt_sqrt (by norm_num)]
 nlinarith
lemma L23 {s : ℝ} (hs : 0 < s) : s < L19 s := by
 unfold L19
 rw [Real.lt_sqrt (llt hs)]
 linarith
lemma L24 {s : ℝ} (hs : 0 < s) : 0 < L20 s :=
 sub_pos.mpr (L23 hs)
lemma L25 (s : ℝ) : L20 s * (L19 s + s) = 1 := by
 unfold L20
 have h := L21 s
 nlinarith
lemma L26 {s : ℝ} (hs : 0 < s) : L20 s < 1 := by
 have h1 := L25 s
 have h2 : 1 < L19 s + s := by linarith [L22 hs]
 nlinarith [L24 hs]
lemma L27 {s : ℝ} (hs : 0 < s) : L20 s ^ 2 < 1 := by
 have h0 := L24 hs
 have h1 := L26 hs
 nlinarith
lemma L28 {s : ℝ} (hs : 0 < s) : (1 - L20 s ^ 2) / (2 * L20 s) = s := by
 have hr : L20 s ≠ 0 := ngt (L24 hs)
 have hsq : L19 s ^ 2 = 1 + s ^ 2 := L21 s
 unfold L20 at hr ⊢
 field_simp [hr]
 nlinarith
lemma L29 {s : ℝ} (hs : 0 < s) : (1 + L20 s ^ 2) / (2 * L20 s) = L19 s := by
 have hr : L20 s ≠ 0 := ngt (L24 hs)
 have hsq : L19 s ^ 2 = 1 + s ^ 2 := L21 s
 unfold L20 at hr ⊢
 field_simp [hr]
 nlinarith
noncomputable def L30 (ρ : ℝ) (θ : ℝ) : ℂ :=
 ((ρ : ℂ) * exp ((θ : ℂ) * I)) /
   (1 - (ρ : ℂ) * exp ((θ : ℂ) * I))
noncomputable def L31 (ρ : ℝ) (θ : ℝ) : ℂ :=
 ((ρ : ℂ) * exp (-(θ : ℂ) * I)) /
   (1 - (ρ : ℂ) * exp (-(θ : ℂ) * I))
lemma L32 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (α : ℝ) :
   1 - (ρ : ℂ) * exp ((α : ℂ) * I) ≠ 0 := by
 intro h
 have heq : (ρ : ℂ) * exp ((α : ℂ) * I) = 1 := (sub_eq_zero.mp h).symm
 have hn := congr_arg norm heq
 rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I,
   mul_one, norm_one] at hn
 linarith
lemma L33 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : Continuous (L30 ρ) := by
 unfold L30
 refine Continuous.div (by fun_prop) (by fun_prop) ?_
 intro θ
 exact L32 hρ0 hρ1 θ
lemma L34 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : Continuous (L31 ρ) := by
 unfold L31
 refine Continuous.div (by fun_prop) (by fun_prop) ?_
 intro θ
 have := L32 hρ0 hρ1 (-θ)
 simpa using this
lemma L35 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (sgn : ℤ) (a : ℤ)
   (hnonzero : ∀ m : ℕ, a + sgn * ((m : ℤ) + 1) ≠ 0) :
   (1 / (2 * π) : ℂ) *
     ∫ θ in (0 : ℝ)..(2 * π),
       exp ((a : ℂ) * (θ : ℂ) * I) *
         (((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) /
           (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I))) = 0 := by
 set Ival : ℂ := (1 / (2 * π) : ℂ) *
     ∫ θ in (0 : ℝ)..(2 * π),
       exp ((a : ℂ) * (θ : ℂ) * I) *
         (((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) /
           (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)))
 have hbound : ∀ M : ℕ, ‖Ival‖ ≤ ρ ^ (M + 1) / (1 - ρ) := by
   intro M
   have hdenom_ne : ∀ θ : ℝ, 1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I) ≠ 0 := by
     intro θ
     have := L32 hρ0 hρ1 ((sgn : ℝ) * θ)
     convert this using 3; push_cast; ring
   have hgeom : ∀ θ : ℝ,
       ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) /
           (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) -
         ∑ m ∈ Finset.range M, ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (m + 1) =
       ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (M + 1) /
         (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) := by
     intro θ
     set z : ℂ := (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)
     have hz1 : 1 - z ≠ 0 := hdenom_ne θ
     have hsum : (∑ m ∈ Finset.range M, z ^ (m + 1)) * (1 - z) = z - z ^ (M + 1) := by
       have h1 : ∑ m ∈ Finset.range M, z ^ (m + 1) = z * ∑ m ∈ Finset.range M, z ^ m := by
         rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
       rw [h1, mul_assoc]
       have hgs := mul_geom_sum z M
       have hgs' : (∑ m ∈ Finset.range M, z ^ m) * (1 - z) = 1 - z ^ M := by
         linear_combination -hgs
       rw [hgs']; ring
     field_simp [hz1]
     linear_combination -hsum
   have hpartial_zero : (1 / (2 * π) : ℂ) *
       ∫ θ in (0 : ℝ)..(2 * π),
         exp ((a : ℂ) * (θ : ℂ) * I) *
           ∑ m ∈ Finset.range M,
             ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (m + 1) = 0 := by
     have hrew : ∀ θ : ℝ,
         exp ((a : ℂ) * (θ : ℂ) * I) *
           ∑ m ∈ Finset.range M,
             ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (m + 1) =
         ∑ m ∈ Finset.range M,
           ((ρ : ℂ) ^ (m + 1)) *
             exp (((a + sgn * ((m : ℤ) + 1) : ℤ) : ℂ) * (θ : ℂ) * I) := by
       intro θ
       rw [mul_sum]
       refine sum_congr rfl fun m _ => ?_
       rw [mul_pow, ← Complex.exp_nat_mul]
       calc exp ((a : ℂ) * (θ : ℂ) * I) *
             ((ρ : ℂ) ^ (m + 1) * exp (((m + 1 : ℕ) : ℂ) * ((sgn : ℂ) * (θ : ℂ) * I)))
           = (ρ : ℂ) ^ (m + 1) *
             (exp ((a : ℂ) * (θ : ℂ) * I) *
              exp (((m + 1 : ℕ) : ℂ) * ((sgn : ℂ) * (θ : ℂ) * I))) := by ring
         _ = (ρ : ℂ) ^ (m + 1) *
             exp (((a + sgn * ((m : ℤ) + 1) : ℤ) : ℂ) * (θ : ℂ) * I) := by
             rw [← Complex.exp_add]; congr 2; push_cast; ring
     simp_rw [hrew]
     rw [integral_finsetSum]
     · rw [mul_sum]
       refine Finset.sum_eq_zero fun m _ => ?_
       rw [integral_const_mul]
       have ho := L13 (a + sgn * ((m : ℤ) + 1))
       rw [if_neg (hnonzero m)] at ho
       calc (1 / (2 * π) : ℂ) *
             ((ρ : ℂ) ^ (m + 1) *
               ∫ θ in (0 : ℝ)..(2 * π),
                 exp (((a + sgn * ((m : ℤ) + 1) : ℤ) : ℂ) * (θ : ℂ) * I))
           = (ρ : ℂ) ^ (m + 1) *
             ((1 / (2 * π) : ℂ) *
               ∫ θ in (0 : ℝ)..(2 * π),
                 exp (((a + sgn * ((m : ℤ) + 1) : ℤ) : ℂ) * (θ : ℂ) * I)) := by ring
         _ = 0 := by rw [ho, mul_zero]
     · intro m _
       exact (Continuous.intervalIntegrable (by fun_prop) _ _)
   have hcont_full : Continuous (fun θ : ℝ =>
       exp ((a : ℂ) * (θ : ℂ) * I) *
         (((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) /
           (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)))) := by
     refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) hdenom_ne)
   have hcont_part : Continuous (fun θ : ℝ =>
       exp ((a : ℂ) * (θ : ℂ) * I) *
         ∑ m ∈ Finset.range M,
           ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (m + 1)) := by
     fun_prop
   have hIval_eq : Ival = (1 / (2 * π) : ℂ) *
       ∫ θ in (0 : ℝ)..(2 * π),
         exp ((a : ℂ) * (θ : ℂ) * I) *
           (((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (M + 1) /
             (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I))) := by
     calc Ival = Ival - 0 := (sub_zero _).symm
       _ = Ival - (1 / (2 * π) : ℂ) *
             ∫ θ in (0 : ℝ)..(2 * π),
               exp ((a : ℂ) * (θ : ℂ) * I) *
                 ∑ m ∈ Finset.range M,
                   ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (m + 1) := by
             rw [hpartial_zero]
       _ = (1 / (2 * π) : ℂ) *
             ∫ θ in (0 : ℝ)..(2 * π),
               (exp ((a : ℂ) * (θ : ℂ) * I) *
                 (((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) /
                   (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I))) -
                exp ((a : ℂ) * (θ : ℂ) * I) *
                 ∑ m ∈ Finset.range M,
                   ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (m + 1)) := by
             rw [← mul_sub, ← intervalIntegral.integral_sub
               (hcont_full.intervalIntegrable _ _) (hcont_part.intervalIntegrable _ _)]
       _ = _ := by
             congr 1
             refine integral_congr fun θ _ => ?_
             rw [← mul_sub, hgeom θ]
   rw [hIval_eq, norm_mul]
   have hcnorm : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
     have hpos : (0 : ℝ) < 2 * π := by positivity
     rw [one_div, norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
       Complex.norm_real, Real.norm_of_nonneg (llt hpos), one_div]
   rw [hcnorm]
   have htri := norm_integral_le_integral_norm (μ := volume)
     (a := (0 : ℝ)) (b := 2 * π)
     (f := fun θ => exp ((a : ℂ) * (θ : ℂ) * I) *
       (((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (M + 1) /
         (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I))))
     (by positivity)
   have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
       ‖exp ((a : ℂ) * (θ : ℂ) * I) *
         (((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (M + 1) /
           (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)))‖ ≤
         ρ ^ (M + 1) / (1 - ρ) := by
     intro θ _
     rw [norm_mul, norm_div, norm_pow, norm_mul]
     have hn1 : ‖exp ((a : ℂ) * (θ : ℂ) * I)‖ = 1 := by
       have : (a : ℂ) * (θ : ℂ) * I = (((a : ℝ) * θ : ℝ) : ℂ) * I := by
         push_cast; ring
       rw [this, Complex.norm_exp_ofReal_mul_I]
     have hn2 : ‖exp ((sgn : ℂ) * (θ : ℂ) * I)‖ = 1 := by
       have : (sgn : ℂ) * (θ : ℂ) * I = (((sgn : ℝ) * θ : ℝ) : ℂ) * I := by
         push_cast; ring
       rw [this, Complex.norm_exp_ofReal_mul_I]
     have hnρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]
     have hden : 1 - ρ ≤ ‖1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)‖ := by
       have hrev := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I))
       rw [norm_one, norm_mul, hnρ, hn2, mul_one] at hrev
       exact hrev
     rw [hn1, hnρ, hn2, mul_one, one_mul]
     exact dlL (pow_nonneg hρ0 _) (sub_pos.mpr hρ1) hden
   have hcont_rem : Continuous (fun θ : ℝ =>
       ‖exp ((a : ℂ) * (θ : ℂ) * I) *
         (((ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)) ^ (M + 1) /
           (1 - (ρ : ℂ) * exp ((sgn : ℂ) * (θ : ℂ) * I)))‖) := by
     refine Continuous.norm (Continuous.mul (by fun_prop)
       (Continuous.div (by fun_prop) (by fun_prop) hdenom_ne))
   calc (1 / (2 * π)) * ‖∫ θ in (0 : ℝ)..(2 * π), _‖
       ≤ (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), _ :=
         mlL htri (by positivity)
     _ ≤ (1 / (2 * π)) * ∫ _θ in (0 : ℝ)..(2 * π), (ρ ^ (M + 1) / (1 - ρ)) :=
         mlL
           (integral_mono_on (by positivity)
             (hcont_rem.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hpt)
           (by positivity)
     _ = ρ ^ (M + 1) / (1 - ρ) := L4 _
 have htend : Filter.Tendsto (fun M : ℕ => ρ ^ (M + 1) / (1 - ρ)) Filter.atTop (nhds 0) := by
   have h0 : Filter.Tendsto (fun M : ℕ => ρ ^ M) Filter.atTop (nhds 0) :=
     tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
   have h1 : Filter.Tendsto (fun M : ℕ => ρ ^ (M + 1)) Filter.atTop (nhds 0) :=
     h0.comp (Filter.tendsto_add_atTop_nat 1)
   simpa [zero_div] using h1.div_const (1 - ρ)
 have hle0 : ‖Ival‖ ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
 exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
noncomputable def L36 (d : ℕ) (s lam : ℝ) (θ : ℝ) : ℂ :=
 L14 d θ +
   ((lam / L20 s : ℝ) : ℂ) *
     (L31 (L20 s ^ 2) θ +
      exp ((d : ℂ) * (θ : ℂ) * I) * L30 (L20 s ^ 2) θ)
noncomputable def Kone (d : ℕ) (s : ℝ) (θ : ℝ) : ℂ :=
 L14 d θ +
   (L31 (L20 s ^ 2) θ +
    exp ((d : ℂ) * (θ : ℂ) * I) * L30 (L20 s ^ 2) θ)
lemma L37 (d : ℕ) {s : ℝ} (hs : 0 < s) (lam : ℝ) : Continuous (L36 d s lam) := by
 unfold L36
 have hρ0 : 0 ≤ L20 s ^ 2 := sq_nonneg _
 have hρ1 : L20 s ^ 2 < 1 := L27 hs
 exact (L15 d).add
   (continuous_const.mul ((L34 hρ0 hρ1).add
     ((by fun_prop : Continuous fun θ : ℝ => exp ((d : ℂ) * (θ : ℂ) * I)).mul
       (L33 hρ0 hρ1))))
lemma L38 (d : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (Kone d s) := by
 unfold Kone
 have hρ0 : 0 ≤ L20 s ^ 2 := sq_nonneg _
 have hρ1 : L20 s ^ 2 < 1 := L27 hs
 exact (L15 d).add
   ((L34 hρ0 hρ1).add
     ((by fun_prop : Continuous fun θ : ℝ => exp ((d : ℂ) * (θ : ℂ) * I)).mul
       (L33 hρ0 hρ1)))
lemma L39 (d : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) (hk : k ≤ d) :
   (1 / (2 * π) : ℂ) *
     ∫ θ in (0 : ℝ)..(2 * π),
       exp ((k : ℂ) * (θ : ℂ) * I) *
         starRingEnd ℂ (L31 ρ θ +
           exp ((d : ℂ) * (θ : ℂ) * I) * L30 ρ θ) = 0 := by
 have hconj_neg : ∀ θ : ℝ, starRingEnd ℂ (L31 ρ θ) =
     ((ρ : ℂ) * exp ((1 : ℤ) * (θ : ℂ) * I)) /
       (1 - (ρ : ℂ) * exp ((1 : ℤ) * (θ : ℂ) * I)) := by
   intro θ
   unfold L31
   rw [map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
     map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
   simp
 have hconj_pos : ∀ θ : ℝ,
     exp ((k : ℂ) * (θ : ℂ) * I) *
       starRingEnd ℂ (exp ((d : ℂ) * (θ : ℂ) * I) * L30 ρ θ) =
     exp ((((k : ℤ) - (d : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) *
       (((ρ : ℂ) * exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * I)) /
         (1 - (ρ : ℂ) * exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * I))) := by
   intro θ
   unfold L30
   rw [map_mul, map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal,
     ← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_mul, map_mul,
     Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
   rw [← mul_assoc, ← Complex.exp_add]
   congr 1
   · congr 1; push_cast; ring
   · congr 1
     · congr 1; push_cast; ring
     · congr 1; congr 1; push_cast; ring
 have h1 := L35 hρ0 hρ1 1 (k : ℤ) (fun m => by omega)
 have h2 := L35 hρ0 hρ1 (-1) ((k : ℤ) - (d : ℤ)) (fun m => by omega)
 have hsplit : ∀ θ : ℝ,
     exp ((k : ℂ) * (θ : ℂ) * I) *
       starRingEnd ℂ (L31 ρ θ +
         exp ((d : ℂ) * (θ : ℂ) * I) * L30 ρ θ) =
     exp (((k : ℤ) : ℂ) * (θ : ℂ) * I) *
       (((ρ : ℂ) * exp (((1 : ℤ) : ℂ) * (θ : ℂ) * I)) /
         (1 - (ρ : ℂ) * exp (((1 : ℤ) : ℂ) * (θ : ℂ) * I))) +
     exp ((((k : ℤ) - (d : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) *
       (((ρ : ℂ) * exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * I)) /
         (1 - (ρ : ℂ) * exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * I))) := by
   intro θ
   rw [map_add, mul_add, hconj_neg θ, hconj_pos θ]
   norm_cast
 simp_rw [hsplit]
 have hc1 : Continuous (fun θ : ℝ =>
     exp (((k : ℤ) : ℂ) * (θ : ℂ) * I) *
       (((ρ : ℂ) * exp (((1 : ℤ) : ℂ) * (θ : ℂ) * I)) /
         (1 - (ρ : ℂ) * exp (((1 : ℤ) : ℂ) * (θ : ℂ) * I)))) := by
   refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_)
   have := L32 hρ0 hρ1 θ
   simpa using this
 have hc2 : Continuous (fun θ : ℝ =>
     exp ((((k : ℤ) - (d : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) *
       (((ρ : ℂ) * exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * I)) /
         (1 - (ρ : ℂ) * exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * I)))) := by
   refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_)
   have := L32 hρ0 hρ1 (-θ)
   simpa using this
 rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
   mul_add, h1, h2, add_zero]
lemma L40 (d : ℕ) {s : ℝ} (hs : 0 < s) (lam : ℝ) :
   ∀ k ≤ d, (1 / (2 * π) : ℂ) *
     ∫ θ in (0 : ℝ)..(2 * π),
       exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (L36 d s lam θ) = 1 := by
 intro k hk
 unfold L36
 have hρ0 : 0 ≤ L20 s ^ 2 := sq_nonneg _
 have hρ1 : L20 s ^ 2 < 1 := L27 hs
 have hD := L15 d
 have hexp_d : Continuous (fun θ : ℝ => exp ((d : ℂ) * (θ : ℂ) * I)) := by fun_prop
 have hexp_k : Continuous (fun θ : ℝ => exp ((k : ℂ) * (θ : ℂ) * I)) := by fun_prop
 set T : ℝ → ℂ := fun θ => L31 (L20 s ^ 2) θ +
     exp ((d : ℂ) * (θ : ℂ) * I) * L30 (L20 s ^ 2) θ
 have hT : Continuous T :=
   (L34 hρ0 hρ1).add (hexp_d.mul (L33 hρ0 hρ1))
 have hsplit : ∀ θ : ℝ,
     exp ((k : ℂ) * (θ : ℂ) * I) *
       starRingEnd ℂ (L14 d θ + ((lam / L20 s : ℝ) : ℂ) * T θ) =
     exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (L14 d θ) +
     ((lam / L20 s : ℝ) : ℂ) *
       (exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (T θ)) := by
   intro θ
   rw [map_add, map_mul, Complex.conj_ofReal]
   ring
 rw [integral_congr (fun θ _ => hsplit θ)]
 have hc1 : Continuous (fun θ : ℝ => exp ((k : ℂ) * (θ : ℂ) * I) *
     starRingEnd ℂ (L14 d θ)) := hexp_k.mul (Complex.continuous_conj.comp hD)
 have hc2 : Continuous (fun θ : ℝ => ((lam / L20 s : ℝ) : ℂ) *
     (exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (T θ))) :=
   continuous_const.mul (hexp_k.mul (Complex.continuous_conj.comp hT))
 rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
   mul_add, L16 d k hk, integral_const_mul]
 have hz : (1 / (2 * π) : ℂ) *
     ∫ θ in (0 : ℝ)..(2 * π),
       exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (T θ) = 0 :=
   L39 d hρ0 hρ1 k hk
 calc 1 + (1 / (2 * π) : ℂ) * (((lam / L20 s : ℝ) : ℂ) *
         ∫ θ in (0 : ℝ)..(2 * π),
           exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (T θ))
     = 1 + ((lam / L20 s : ℝ) : ℂ) * ((1 / (2 * π) : ℂ) *
         ∫ θ in (0 : ℝ)..(2 * π),
           exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (T θ)) := by ring
   _ = 1 := by rw [hz, mul_zero, add_zero]
lemma L41 (d : ℕ) {s : ℝ} (hs : 0 < s) :
   ∀ k ≤ d, (1 / (2 * π) : ℂ) *
     ∫ θ in (0 : ℝ)..(2 * π),
       exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (Kone d s θ) = 1 := by
 intro k hk
 unfold Kone
 have hρ0 : 0 ≤ L20 s ^ 2 := sq_nonneg _
 have hρ1 : L20 s ^ 2 < 1 := L27 hs
 have hD := L15 d
 have hexp_d : Continuous (fun θ : ℝ => exp ((d : ℂ) * (θ : ℂ) * I)) := by fun_prop
 have hexp_k : Continuous (fun θ : ℝ => exp ((k : ℂ) * (θ : ℂ) * I)) := by fun_prop
 set T : ℝ → ℂ := fun θ => L31 (L20 s ^ 2) θ +
     exp ((d : ℂ) * (θ : ℂ) * I) * L30 (L20 s ^ 2) θ
 have hT : Continuous T :=
   (L34 hρ0 hρ1).add (hexp_d.mul (L33 hρ0 hρ1))
 have hsplit : ∀ θ : ℝ,
     exp ((k : ℂ) * (θ : ℂ) * I) *
       starRingEnd ℂ (L14 d θ + T θ) =
     exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (L14 d θ) +
     exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (T θ) := by
   intro θ; rw [map_add, mul_add]
 rw [integral_congr (fun θ _ => hsplit θ)]
 have hc1 : Continuous (fun θ : ℝ => exp ((k : ℂ) * (θ : ℂ) * I) *
     starRingEnd ℂ (L14 d θ)) := hexp_k.mul (Complex.continuous_conj.comp hD)
 have hc2 : Continuous (fun θ : ℝ => exp ((k : ℂ) * (θ : ℂ) * I) *
     starRingEnd ℂ (T θ)) := hexp_k.mul (Complex.continuous_conj.comp hT)
 rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
   mul_add, L16 d k hk, L39 d hρ0 hρ1 k hk, add_zero]
noncomputable def Dreal (d : ℕ) (t : ℝ) : ℝ :=
 ∑ k ∈ Finset.range (d + 1), cos (((2 * (k : ℝ) - (d : ℝ)) * t))
lemma L42 (d : ℕ) : Continuous (Dreal d) := by
 unfold Dreal; fun_prop
lemma L43 (d : ℕ) : Dreal d 0 = (d : ℝ) + 1 := by
 unfold Dreal
 simp
lemma L44 (d : ℕ) (t : ℝ) :
   exp (-(d : ℂ) * (t : ℂ) * I) * L14 d (2 * t) = (Dreal d t : ℂ) := by
 unfold L14 Dreal
 rw [mul_sum, Complex.ofReal_sum]
 have hre : (∑ k ∈ Finset.range (d + 1),
     exp (-(d : ℂ) * (t : ℂ) * I) *
       exp ((k : ℂ) * ((2 * t : ℝ) : ℂ) * I)) =
     ∑ k ∈ Finset.range (d + 1),
       exp (((((2 * (k : ℝ) - (d : ℝ)) * t : ℝ) : ℂ)) * I) := by
   refine sum_congr rfl fun k _ => ?_
   rw [← Complex.exp_add]; congr 1; push_cast; ring
 rw [hre]
 apply Complex.ext
 · rw [Complex.re_sum, Complex.re_sum]
   refine sum_congr rfl fun k _ => ?_
   rw [Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
 · rw [Complex.im_sum, Complex.im_sum]
   have him : ∑ k ∈ Finset.range (d + 1),
       (exp ((((2 * (k : ℝ) - (d : ℝ)) * t : ℝ) : ℂ) * I)).im =
       ∑ k ∈ Finset.range (d + 1), sin ((2 * (k : ℝ) - (d : ℝ)) * t) := by
     refine sum_congr rfl fun k _ => Complex.exp_ofReal_mul_I_im _
   have hzero : ∑ k ∈ Finset.range (d + 1), sin ((2 * (k : ℝ) - (d : ℝ)) * t) = 0 := by
     have href := Finset.sum_range_reflect (fun k => sin ((2 * (k : ℝ) - (d : ℝ)) * t)) (d + 1)
     have hneg : ∑ k ∈ Finset.range (d + 1),
         sin ((2 * (((d + 1 - 1 - k : ℕ) : ℝ)) - (d : ℝ)) * t) =
         - ∑ k ∈ Finset.range (d + 1), sin ((2 * (k : ℝ) - (d : ℝ)) * t) := by
       rw [← Finset.sum_neg_distrib]
       refine sum_congr rfl fun k hk => ?_
       have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
       have hcast : ((d + 1 - 1 - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := by
         have : d + 1 - 1 - k = d - k := by omega
         rw [this, Nat.cast_sub hkd]
       rw [hcast, ← sin_neg]
       congr 1; ring
     linarith
   rw [him, hzero]
   symm
   exact Finset.sum_eq_zero fun k _ => Complex.ofReal_im _
lemma L45 {d : ℕ} {t : ℝ} (hst : sin t ≠ 0) :
   Dreal d t = sin (((d : ℝ) + 1) * t) / sin t := by
 have hmul : sin t * Dreal d t = sin (((d : ℝ) + 1) * t) := by
   unfold Dreal
   rw [mul_sum]
   have htele : ∀ k ∈ Finset.range (d + 1),
       2 * (sin t * cos ((2 * (k : ℝ) - (d : ℝ)) * t)) =
         sin ((2 * ((k + 1 : ℕ) : ℝ) - (d : ℝ) - 1) * t) -
         sin ((2 * (k : ℝ) - (d : ℝ) - 1) * t) := by
     intro k _
     have h1 := sin_add ((2 * (k : ℝ) - (d : ℝ)) * t) t
     have h2 := sin_sub ((2 * (k : ℝ) - (d : ℝ)) * t) t
     push_cast
     have e1 : (2 * (k : ℝ) - (d : ℝ)) * t + t = (2 * ((k : ℝ) + 1) - (d : ℝ) - 1) * t := by ring
     have e2 : (2 * (k : ℝ) - (d : ℝ)) * t - t = (2 * (k : ℝ) - (d : ℝ) - 1) * t := by ring
     rw [e1] at h1; rw [e2] at h2
     linarith
   have h2 : 2 * ∑ k ∈ Finset.range (d + 1), sin t * cos ((2 * (k : ℝ) - (d : ℝ)) * t) =
       2 * sin (((d : ℝ) + 1) * t) := by
     rw [mul_sum, sum_congr rfl htele,
       Finset.sum_range_sub (fun k => sin ((2 * (k : ℝ) - (d : ℝ) - 1) * t)) (d + 1)]
     push_cast
     have e1 : (2 * ((d : ℝ) + 1) - (d : ℝ) - 1) * t = ((d : ℝ) + 1) * t := by ring
     have e2 : (2 * (0 : ℝ) - (d : ℝ) - 1) * t = -(((d : ℝ) + 1) * t) := by ring
     rw [e1, e2, sin_neg]
     ring
   linarith
 exact (eq_div_iff hst).mpr (by linarith)
lemma L46 (d : ℕ) (t : ℝ) :
   ‖L14 d (2 * t)‖ = |Dreal d t| := by
 have h := congr_arg norm (L44 d t)
 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
 have hphase : ‖exp (-(d : ℂ) * (t : ℂ) * I)‖ = 1 := by
   have : -(d : ℂ) * (t : ℂ) * I = (((-(d : ℝ) * t : ℝ) : ℂ) * I) := by
     push_cast; ring
   rw [this, Complex.norm_exp_ofReal_mul_I]
 rwa [hphase, one_mul] at h
noncomputable def L47 (d : ℕ) (s t : ℝ) : ℝ :=
 (s * cos t * cos (((d : ℝ) + 1) * t) -
  L19 s * sin t * sin (((d : ℝ) + 1) * t)) / (s ^ 2 + sin t ^ 2)
lemma L48 (d : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (L47 d s) := by
 unfold L47
 refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
 positivity
lemma L49 (d : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
   exp (-(d : ℂ) * (t : ℂ) * I) *
     (((1 / L20 s : ℝ) : ℂ) *
       (L31 (L20 s ^ 2) (2 * t) +
        exp ((d : ℂ) * ((2 * t : ℝ) : ℂ) * I) *
          L30 (L20 s ^ 2) (2 * t))) = (L47 d s t : ℂ) := by
 set r := L20 s
 set c := L19 s
 have hr_pos : 0 < r := L24 hs
 have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast ngt hr_pos
 have hρ0 : 0 ≤ r ^ 2 := sq_nonneg r
 have hρ1 : r ^ 2 < 1 := L27 hs
 have hden_pos : 1 - ((r ^ 2 : ℝ) : ℂ) * exp (((2 * t : ℝ) : ℂ) * I) ≠ 0 :=
   L32 hρ0 hρ1 (2 * t)
 have hden_neg : 1 - ((r ^ 2 : ℝ) : ℂ) * exp (-((2 * t : ℝ) : ℂ) * I) ≠ 0 := by
   have := L32 hρ0 hρ1 (-(2 * t))
   simpa using this
 have hinv_r : (1 / r : ℝ) = c + s := by
   have h := L25 s
   exact (div_eq_iff (ngt hr_pos)).mpr (by linarith)
 have hsub_r : r = c - s := rfl
 have hfact_pos : 1 - ((r ^ 2 : ℝ) : ℂ) * exp (((2 * t : ℝ) : ℂ) * I) =
     2 * (r : ℂ) * exp ((t : ℂ) * I) *
       (((s * cos t : ℝ) : ℂ) - ((c * sin t : ℝ) : ℂ) * I) := by
   have h1 : exp (((2 * t : ℝ) : ℂ) * I) =
       exp ((t : ℂ) * I) * exp ((t : ℂ) * I) := by
     rw [← Complex.exp_add]; congr 1; push_cast; ring
   have h2 : (1 : ℂ) = exp ((t : ℂ) * I) * exp (-(t : ℂ) * I) := by
     rw [← Complex.exp_add]; simp
   have hcos_sin_pos : exp ((t : ℂ) * I) =
       (cos t : ℂ) + (sin t : ℂ) * I := by
     rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
   have hcos_sin_neg : exp (-(t : ℂ) * I) =
       (cos t : ℂ) - (sin t : ℂ) * I := by
     have : -(t : ℂ) * I = ((-t : ℝ) : ℂ) * I := by push_cast; ring
     rw [this, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
     simp [sub_eq_add_neg]
   have hs_eq : (1 - r ^ 2 : ℝ) = 2 * r * s := by
     have := (div_eq_iff (by positivity : (2 * r : ℝ) ≠ 0)).mp (L28 hs)
     linarith
   have hc_eq : (1 + r ^ 2 : ℝ) = 2 * r * c := by
     have := (div_eq_iff (by positivity : (2 * r : ℝ) ≠ 0)).mp (L29 hs)
     linarith
   have hsc : (1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) = 2 * (r : ℂ) * (s : ℂ) := by
     have : ((1 - r ^ 2 : ℝ) : ℂ) = ((2 * r * s : ℝ) : ℂ) := by exact_mod_cast hs_eq
     simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using this
   have hcc : (1 : ℂ) + ((r ^ 2 : ℝ) : ℂ) = 2 * (r : ℂ) * (c : ℂ) := by
     have : ((1 + r ^ 2 : ℝ) : ℂ) = ((2 * r * c : ℝ) : ℂ) := by exact_mod_cast hc_eq
     simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using this
   have hinner : exp (-(t : ℂ) * I) -
       ((r ^ 2 : ℝ) : ℂ) * exp ((t : ℂ) * I) =
       2 * (r : ℂ) * (((s * cos t : ℝ) : ℂ) - ((c * sin t : ℝ) : ℂ) * I) := by
     rw [hcos_sin_pos, hcos_sin_neg, Complex.ofReal_mul, Complex.ofReal_mul]
     linear_combination (cos t : ℂ) * hsc - (sin t : ℂ) * I * hcc
   calc 1 - ((r ^ 2 : ℝ) : ℂ) * exp (((2 * t : ℝ) : ℂ) * I)
       = exp ((t : ℂ) * I) *
           (exp (-(t : ℂ) * I) -
            ((r ^ 2 : ℝ) : ℂ) * exp ((t : ℂ) * I)) := by
           rw [h1, h2]; ring
     _ = exp ((t : ℂ) * I) *
           (2 * (r : ℂ) * (((s * cos t : ℝ) : ℂ) - ((c * sin t : ℝ) : ℂ) * I)) := by
           rw [hinner]
     _ = 2 * (r : ℂ) * exp ((t : ℂ) * I) *
           (((s * cos t : ℝ) : ℂ) - ((c * sin t : ℝ) : ℂ) * I) := by ring
 have hfact_neg : 1 - ((r ^ 2 : ℝ) : ℂ) * exp (-((2 * t : ℝ) : ℂ) * I) =
     2 * (r : ℂ) * exp (-(t : ℂ) * I) *
       (((s * cos t : ℝ) : ℂ) + ((c * sin t : ℝ) : ℂ) * I) := by
   have h := congr_arg (starRingEnd ℂ) hfact_pos
   have hconj_l : starRingEnd ℂ (1 - ((r ^ 2 : ℝ) : ℂ) * exp (((2 * t : ℝ) : ℂ) * I)) =
       1 - ((r ^ 2 : ℝ) : ℂ) * exp (-((2 * t : ℝ) : ℂ) * I) := by
     rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
       Complex.conj_ofReal, Complex.conj_I]
     congr 2; push_cast; ring
   have hconj_r : starRingEnd ℂ (2 * (r : ℂ) * exp ((t : ℂ) * I) *
       (((s * cos t : ℝ) : ℂ) - ((c * sin t : ℝ) : ℂ) * I)) =
       2 * (r : ℂ) * exp (-(t : ℂ) * I) *
       (((s * cos t : ℝ) : ℂ) + ((c * sin t : ℝ) : ℂ) * I) := by
     rw [map_mul, map_mul, map_mul, map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
       Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
       map_mul, Complex.conj_ofReal, Complex.conj_I]
     ring_nf
   rw [hconj_l, hconj_r] at h
   exact h
 set z : ℂ := ((s * cos t : ℝ) : ℂ) - ((c * sin t : ℝ) : ℂ) * I
 set zbar : ℂ := ((s * cos t : ℝ) : ℂ) + ((c * sin t : ℝ) : ℂ) * I
 have hzzbar : z * zbar = ((s ^ 2 + sin t ^ 2 : ℝ) : ℂ) := by
   simp only [z, zbar]
   have hcsq : c ^ 2 = 1 + s ^ 2 := L21 s
   have htrig : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
   have hreal : (s * cos t) ^ 2 + (c * sin t) ^ 2 = s ^ 2 + sin t ^ 2 := by
     nlinarith
   have hrealC : ((s * cos t : ℝ) : ℂ) ^ 2 + ((c * sin t : ℝ) : ℂ) ^ 2 =
       ((s ^ 2 + sin t ^ 2 : ℝ) : ℂ) := by
     have : (((s * cos t) ^ 2 + (c * sin t) ^ 2 : ℝ) : ℂ) =
         ((s ^ 2 + sin t ^ 2 : ℝ) : ℂ) := by exact_mod_cast hreal
     simpa only [Complex.ofReal_add, Complex.ofReal_pow] using this
   have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
   linear_combination hrealC - ((c * sin t : ℝ) : ℂ) ^ 2 * hI2
 have hden_real_pos : (0 : ℝ) < s ^ 2 + sin t ^ 2 := by positivity
 have hz_ne : z ≠ 0 := by
   intro hz0
   have := hzzbar
   rw [hz0, zero_mul] at this
   exact ngt hden_real_pos (by exact_mod_cast this.symm)
 have hzbar_ne : zbar ≠ 0 := by
   intro hz0
   have := hzzbar
   rw [hz0, mul_zero] at this
   exact ngt hden_real_pos (by exact_mod_cast this.symm)
 set N : ℝ := (d : ℝ) + 1
 have hterm_pos : exp (-(d : ℂ) * (t : ℂ) * I) *
     (((1 / r : ℝ) : ℂ) * (exp ((d : ℂ) * ((2 * t : ℝ) : ℂ) * I) *
       L30 (r ^ 2) (2 * t))) =
     exp ((N : ℂ) * (t : ℂ) * I) / (2 * z) := by
   unfold L30
   rw [hfact_pos]
   have hexp_pos : exp ((t : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
   have hnum : exp (-(d : ℂ) * (t : ℂ) * I) *
       (exp ((d : ℂ) * ((2 * t : ℝ) : ℂ) * I) *
        exp (((2 * t : ℝ) : ℂ) * I)) =
       exp ((N : ℂ) * (t : ℂ) * I) * exp ((t : ℂ) * I) := by
     rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
     congr 1; simp only [N]; push_cast; ring
   have hr1 : ((1 / r : ℝ) : ℂ) = 1 / (r : ℂ) := by push_cast; rfl
   have hr2 : ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 := by push_cast; rfl
   rw [hr1, hr2]
   have hrearr : exp (-(d : ℂ) * (t : ℂ) * I) *
       (1 / (r : ℂ) * (exp ((d : ℂ) * ((2 * t : ℝ) : ℂ) * I) *
         ((r : ℂ) ^ 2 * exp (((2 * t : ℝ) : ℂ) * I) /
           (2 * (r : ℂ) * exp ((t : ℂ) * I) * z)))) =
       (exp (-(d : ℂ) * (t : ℂ) * I) *
         (exp ((d : ℂ) * ((2 * t : ℝ) : ℂ) * I) *
          exp (((2 * t : ℝ) : ℂ) * I))) /
       (2 * exp ((t : ℂ) * I) * z) := by
     field_simp [hr_ne, hexp_pos, hz_ne]
   rw [hrearr, hnum]
   field_simp [hexp_pos, hz_ne]
 have hterm_neg : exp (-(d : ℂ) * (t : ℂ) * I) *
     (((1 / r : ℝ) : ℂ) * L31 (r ^ 2) (2 * t)) =
     exp (-(N : ℂ) * (t : ℂ) * I) / (2 * zbar) := by
   unfold L31
   rw [hfact_neg]
   have hexp_neg : exp (-(t : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
   have hnum : exp (-(d : ℂ) * (t : ℂ) * I) *
       exp (-((2 * t : ℝ) : ℂ) * I) =
       exp (-(N : ℂ) * (t : ℂ) * I) * exp (-(t : ℂ) * I) := by
     rw [← Complex.exp_add, ← Complex.exp_add]
     congr 1; simp only [N]; push_cast; ring
   have hr1 : ((1 / r : ℝ) : ℂ) = 1 / (r : ℂ) := by push_cast; rfl
   have hr2 : ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 := by push_cast; rfl
   rw [hr1, hr2]
   have hrearr : exp (-(d : ℂ) * (t : ℂ) * I) *
       (1 / (r : ℂ) * ((r : ℂ) ^ 2 * exp (-((2 * t : ℝ) : ℂ) * I) /
         (2 * (r : ℂ) * exp (-(t : ℂ) * I) * zbar))) =
       (exp (-(d : ℂ) * (t : ℂ) * I) *
         exp (-((2 * t : ℝ) : ℂ) * I)) /
       (2 * exp (-(t : ℂ) * I) * zbar) := by
     field_simp [hr_ne, hexp_neg, hzbar_ne]
   rw [hrearr, hnum]
   field_simp [hexp_neg, hzbar_ne]
 have hsum : exp (-(d : ℂ) * (t : ℂ) * I) *
     (((1 / r : ℝ) : ℂ) *
       (L31 (r ^ 2) (2 * t) +
        exp ((d : ℂ) * ((2 * t : ℝ) : ℂ) * I) *
          L30 (r ^ 2) (2 * t))) =
     exp (-(N : ℂ) * (t : ℂ) * I) / (2 * zbar) +
     exp ((N : ℂ) * (t : ℂ) * I) / (2 * z) := by
   rw [mul_add, mul_add, hterm_neg, hterm_pos]
 rw [hsum]
 have hcomb : exp (-(N : ℂ) * (t : ℂ) * I) / (2 * zbar) +
     exp ((N : ℂ) * (t : ℂ) * I) / (2 * z) =
     (exp (-(N : ℂ) * (t : ℂ) * I) * z +
      exp ((N : ℂ) * (t : ℂ) * I) * zbar) / (2 * (z * zbar)) := by
   field_simp [hz_ne, hzbar_ne]
 rw [hcomb, hzzbar]
 have he_pos : exp ((N : ℂ) * (t : ℂ) * I) =
     (cos (N * t) : ℂ) + (sin (N * t) : ℂ) * I := by
   have : (N : ℂ) * (t : ℂ) * I = ((N * t : ℝ) : ℂ) * I := by push_cast; ring
   rw [this, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
 have he_neg : exp (-(N : ℂ) * (t : ℂ) * I) =
     (cos (N * t) : ℂ) - (sin (N * t) : ℂ) * I := by
   have : -(N : ℂ) * (t : ℂ) * I = ((-(N * t) : ℝ) : ℂ) * I := by push_cast; ring
   rw [this, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
   simp [sub_eq_add_neg]
 rw [he_pos, he_neg]
 unfold L47
 simp only [z, zbar, N, c]
 have hden_ne : ((s ^ 2 + sin t ^ 2 : ℝ) : ℂ) ≠ 0 := by
   exact_mod_cast ngt hden_real_pos
 have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
 rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
   Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
 field_simp [hden_ne]
 linear_combination 2 * (sin (((d : ℝ) + 1) * t) : ℂ) * (L19 s : ℂ) * (sin t : ℂ) * hI2
noncomputable def L50 (d : ℕ) (s t : ℝ) : ℝ :=
 Dreal d t + L47 d s t
noncomputable def L51 (d : ℕ) (s lam t : ℝ) : ℝ :=
 Dreal d t + lam * L47 d s t
noncomputable def L52 (d : ℕ) (s t : ℝ) : ℝ :=
 Dreal d t + L20 s * L47 d s t
lemma L53 (d : ℕ) {s : ℝ} (hs : 0 < s) (lam : ℝ) :
   Continuous (L51 d s lam) :=
 (L42 d).add (continuous_const.mul (L48 d hs))
lemma L54 (d : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (L52 d s) :=
 (L42 d).add (continuous_const.mul (L48 d hs))
lemma L55 (d : ℕ) {s : ℝ} (hs : 0 < s) (lam t : ℝ) :
   ‖L36 d s lam (2 * t)‖ = |L51 d s lam t| := by
 have hmul : exp (-(d : ℂ) * (t : ℂ) * I) * L36 d s lam (2 * t) =
     (L51 d s lam t : ℂ) := by
   unfold L36 L51
   rw [mul_add, L44 d t]
   set G : ℂ := L31 (L20 s ^ 2) (2 * t) +
     exp ((d : ℂ) * ((2 * t : ℝ) : ℂ) * I) * L30 (L20 s ^ 2) (2 * t)
   have ht : exp (-(d : ℂ) * (t : ℂ) * I) * (((1 / L20 s : ℝ) : ℂ) * G) =
       (L47 d s t : ℂ) := L49 d hs t
   have hlam : ((lam / L20 s : ℝ) : ℂ) = (lam : ℂ) * ((1 / L20 s : ℝ) : ℂ) := by
     push_cast; ring
   rw [hlam]
   calc (Dreal d t : ℂ) + exp (-(d : ℂ) * (t : ℂ) * I) *
         ((lam : ℂ) * ((1 / L20 s : ℝ) : ℂ) * G)
       = (Dreal d t : ℂ) + (lam : ℂ) * (exp (-(d : ℂ) * (t : ℂ) * I) *
         (((1 / L20 s : ℝ) : ℂ) * G)) := by ring
     _ = (Dreal d t : ℂ) + (lam : ℂ) * (L47 d s t : ℂ) := by rw [ht]
     _ = ((Dreal d t + lam * L47 d s t : ℝ) : ℂ) := by push_cast; ring
 have h := congr_arg norm hmul
 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
 have hphase : ‖exp (-(d : ℂ) * (t : ℂ) * I)‖ = 1 := by
   have : -(d : ℂ) * (t : ℂ) * I = (((-(d : ℝ) * t : ℝ) : ℂ) * I) := by
     push_cast; ring
   rw [this, Complex.norm_exp_ofReal_mul_I]
 rwa [hphase, one_mul] at h
lemma L56 (d : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
   ‖Kone d s (2 * t)‖ = |L52 d s t| := by
 have hmul : exp (-(d : ℂ) * (t : ℂ) * I) * Kone d s (2 * t) =
     (L52 d s t : ℂ) := by
   unfold Kone L52
   rw [mul_add, L44 d t]
   set G : ℂ := L31 (L20 s ^ 2) (2 * t) +
     exp ((d : ℂ) * ((2 * t : ℝ) : ℂ) * I) * L30 (L20 s ^ 2) (2 * t)
   have ht : exp (-(d : ℂ) * (t : ℂ) * I) * (((1 / L20 s : ℝ) : ℂ) * G) =
       (L47 d s t : ℂ) := L49 d hs t
   have hr : (L20 s : ℂ) * ((1 / L20 s : ℝ) : ℂ) = 1 := by
     have hne : (L20 s : ℂ) ≠ 0 := by exact_mod_cast ngt (L24 hs)
     push_cast; field_simp [hne]
   calc (Dreal d t : ℂ) + exp (-(d : ℂ) * (t : ℂ) * I) * G
       = (Dreal d t : ℂ) + (L20 s : ℂ) * (exp (-(d : ℂ) * (t : ℂ) * I) *
         (((1 / L20 s : ℝ) : ℂ) * G)) := by
           congr 1
           calc exp (-(d : ℂ) * (t : ℂ) * I) * G
               = ((L20 s : ℂ) * ((1 / L20 s : ℝ) : ℂ)) *
                   (exp (-(d : ℂ) * (t : ℂ) * I) * G) := by rw [hr, one_mul]
             _ = _ := by ring
     _ = (Dreal d t : ℂ) + (L20 s : ℂ) * (L47 d s t : ℂ) := by rw [ht]
     _ = ((Dreal d t + L20 s * L47 d s t : ℝ) : ℂ) := by push_cast; ring
 have h := congr_arg norm hmul
 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
 have hphase : ‖exp (-(d : ℂ) * (t : ℂ) * I)‖ = 1 := by
   have : -(d : ℂ) * (t : ℂ) * I = (((-(d : ℝ) * t : ℝ) : ℂ) * I) := by
     push_cast; ring
   rw [this, Complex.norm_exp_ofReal_mul_I]
 rwa [hphase, one_mul] at h
lemma L57 {d : ℕ} {s t : ℝ} (hs : 0 < s) (hst : sin t ≠ 0) :
   L50 d s t =
     (s ^ 2 * (sin (((d : ℝ) + 1) * t) / sin t) +
      s * cos t * cos (((d : ℝ) + 1) * t) -
      (L19 s - 1) * sin t * sin (((d : ℝ) + 1) * t)) /
       (s ^ 2 + sin t ^ 2) := by
 unfold L50 L47
 rw [L45 hst]
 have hden : s ^ 2 + sin t ^ 2 ≠ 0 := by positivity
 field_simp [hst, hden]
 ring
lemma L58 (d : ℕ) (s lam t : ℝ) :
   L51 d s lam t = (1 - lam) * Dreal d t + lam * L50 d s t := by
 unfold L51 L50; ring
lemma L59 {d : ℕ} {s t : ℝ} (hs : 0 < s) (hst : sin t ≠ 0) :
   L52 d s t =
     s * (L19 s * cos ((d : ℝ) * t) +
          s * (cos t / sin t) * sin ((d : ℝ) * t)) /
       (s ^ 2 + sin t ^ 2) := by
 unfold L52 L47 L20
 rw [L45 hst]
 have hden : s ^ 2 + sin t ^ 2 ≠ 0 := by positivity
 have hsin : sin (((d : ℝ) + 1) * t) =
     sin ((d : ℝ) * t) * cos t + cos ((d : ℝ) * t) * sin t := by
   have : ((d : ℝ) + 1) * t = (d : ℝ) * t + t := by ring
   rw [this, sin_add]
 have hcos : cos (((d : ℝ) + 1) * t) =
     cos ((d : ℝ) * t) * cos t - sin ((d : ℝ) * t) * sin t := by
   have : ((d : ℝ) + 1) * t = (d : ℝ) * t + t := by ring
   rw [this, cos_add]
 have hcsq : L19 s ^ 2 = 1 + s ^ 2 := L21 s
 have htrig : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
 rw [hsin, hcos]
 field_simp [hst, hden]
 linear_combination
   -(sin ((d : ℝ) * t) * cos t * sin t ^ 2 +
     cos ((d : ℝ) * t) * sin t ^ 3) * hcsq +
   (cos ((d : ℝ) * t) * sin t * s * (L19 s - s)) * htrig
lemma L60 (d : ℕ) (t : ℝ) : Dreal d (π - t) = (-1 : ℝ) ^ d * Dreal d t := by
 unfold Dreal
 rw [mul_sum]
 refine sum_congr rfl fun k _ => ?_
 have heq : (2 * (k : ℝ) - (d : ℝ)) * (π - t) =
     (2 * (k : ℝ) - (d : ℝ)) * π - (2 * (k : ℝ) - (d : ℝ)) * t := by ring
 rw [heq, cos_sub]
 have hsin_pi : sin ((2 * (k : ℝ) - (d : ℝ)) * π) = 0 := by
   have : (2 * (k : ℝ) - (d : ℝ)) * π = (((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * π) := by
     push_cast; ring
   rw [this, Real.sin_int_mul_pi]
 have hcos_pi : cos ((2 * (k : ℝ) - (d : ℝ)) * π) = (-1 : ℝ) ^ d := by
   have h1 : (2 * (k : ℝ) - (d : ℝ)) * π =
       (((2 * k : ℕ) : ℝ) * π) - (d : ℝ) * π := by push_cast; ring
   rw [h1, cos_sub, sin_nat_mul_pi, cos_nat_mul_pi, cos_nat_mul_pi]
   have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
   rw [heven]; ring
 rw [hsin_pi, hcos_pi]
 ring
lemma L61 (d : ℕ) (s t : ℝ) :
   L47 d s (π - t) = (-1 : ℝ) ^ d * L47 d s t := by
 unfold L47
 rw [Real.sin_pi_sub, Real.cos_pi_sub]
 have hsinN : sin (((d : ℝ) + 1) * (π - t)) =
     (-1 : ℝ) ^ d * sin (((d : ℝ) + 1) * t) := by
   have h1 : ((d : ℝ) + 1) * (π - t) =
       (((d + 1 : ℕ) : ℝ) * π) - ((d : ℝ) + 1) * t := by push_cast; ring
   rw [h1, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi]
   ring
 have hcosN : cos (((d : ℝ) + 1) * (π - t)) =
     -((-1 : ℝ) ^ d) * cos (((d : ℝ) + 1) * t) := by
   have h1 : ((d : ℝ) + 1) * (π - t) =
       (((d + 1 : ℕ) : ℝ) * π) - ((d : ℝ) + 1) * t := by push_cast; ring
   rw [h1, cos_sub, sin_nat_mul_pi, cos_nat_mul_pi]
   ring
 rw [hsinN, hcosN]
 ring
lemma L62 (d : ℕ) {q : ℝ} (hq : 0 < q) :
   L1 (L14 d) q =
     (2 / π) * ∫ t in (0 : ℝ)..(π / 2), |Dreal d t| ^ q := by
 unfold L1
 apply L18
 · exact (L15 d).norm.rpow_const (fun _ => Or.inr (llt hq))
 · exact (L42 d).abs.rpow_const (fun _ => Or.inr (llt hq))
 · intro t _
   rw [L46]
 · intro t _
   rw [L46, L60, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
lemma L63 (d : ℕ) {s : ℝ} (hs : 0 < s) (lam : ℝ) {q : ℝ} (hq : 0 < q) :
   L1 (L36 d s lam) q =
     (2 / π) * ∫ t in (0 : ℝ)..(π / 2), |L51 d s lam t| ^ q := by
 unfold L1
 apply L18
 · exact (L37 d hs lam).norm.rpow_const (fun _ => Or.inr (llt hq))
 · exact (L53 d hs lam).abs.rpow_const (fun _ => Or.inr (llt hq))
 · intro t _
   rw [L55 d hs]
 · intro t _
   rw [L55 d hs]
   have hsym : L51 d s lam (π - t) = (-1 : ℝ) ^ d * L51 d s lam t := by
     unfold L51; rw [L60, L61]; ring
   rw [hsym, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
lemma L64 (d : ℕ) {s : ℝ} (hs : 0 < s) {q : ℝ} (hq : 0 < q) :
   L1 (Kone d s) q =
     (2 / π) * ∫ t in (0 : ℝ)..(π / 2), |L52 d s t| ^ q := by
 unfold L1
 apply L18
 · exact (L38 d hs).norm.rpow_const (fun _ => Or.inr (llt hq))
 · exact (L54 d hs).abs.rpow_const (fun _ => Or.inr (llt hq))
 · intro t _
   rw [L56 d hs]
 · intro t _
   rw [L56 d hs]
   have hsym : L52 d s (π - t) = (-1 : ℝ) ^ d * L52 d s t := by
     unfold L52; rw [L60, L61]; ring
   rw [hsym, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
lemma L65 {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (1 / x) ^ p = 1 / x ^ p := by
 rw [div_rpow zero_le_one hx, one_rpow]
lemma L66 (t : ℝ) : 1 - t ^ 2 / 2 ≤ cos t :=
 Real.one_sub_sq_div_two_le_cos
lemma L67 {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ sin t := by
 have hmono : MonotoneOn (fun x => sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
   apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
   · fun_prop
   · fun_prop
   · intro x _
     have hd : HasDerivAt (fun y => sin y - (y - y ^ 3 / 6)) (cos x - (1 - x ^ 2 / 2)) x := by
       have h1 := hasDerivAt_sin x
       have h2 : HasDerivAt (fun y => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
         have h0 := (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)
         have hv : (1 : ℝ) - (3 : ℕ) * x ^ (3 - 1) / 6 = 1 - x ^ 2 / 2 := by norm_num; ring
         rwa [hv] at h0
       exact h1.sub h2
     rw [hd.deriv]
     linarith [L66 x]
 have h := hmono (le_refl (0 : ℝ)) ht ht
 simp only [sin_zero] at h
 linarith
lemma L68 {t : ℝ} (ht : 0 ≤ t) :
   cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
 have hmono : MonotoneOn (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x) (Set.Ici 0) := by
   apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
   · fun_prop
   · fun_prop
   · intro x hx
     have hx0 : 0 ≤ x := llt (by simpa using hx)
     have hd : HasDerivAt (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - cos y)
         ((-x + x ^ 3 / 6) - (-sin x)) x := by
       have h1 : HasDerivAt (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24) (-x + x ^ 3 / 6) x := by
         have h0 := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
           ((hasDerivAt_pow 4 x).div_const 24)
         have hv : (0 : ℝ) - (2 : ℕ) * x ^ (2 - 1) / 2 + (4 : ℕ) * x ^ (4 - 1) / 24 = -x + x ^ 3 / 6 := by
           norm_num; ring
         rwa [hv] at h0
       exact h1.sub (hasDerivAt_cos x)
     rw [hd.deriv]
     linarith [L67 hx0]
 have h := hmono (le_refl (0 : ℝ)) ht ht
 simp only [cos_zero] at h
 linarith
lemma L69 {t : ℝ} (ht : 0 ≤ t) :
   sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
 have hmono : MonotoneOn (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - sin x) (Set.Ici 0) := by
   apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
   · fun_prop
   · fun_prop
   · intro x hx
     have hx0 : 0 ≤ x := llt (by simpa using hx)
     have hd : HasDerivAt (fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - sin y)
         ((1 - x ^ 2 / 2 + x ^ 4 / 24) - cos x) x := by
       have h1 : HasDerivAt (fun y => y - y ^ 3 / 6 + y ^ 5 / 120) (1 - x ^ 2 / 2 + x ^ 4 / 24) x := by
         have h0 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
           ((hasDerivAt_pow 5 x).div_const 120)
         have hv : (1 : ℝ) - (3 : ℕ) * x ^ (3 - 1) / 6 + (5 : ℕ) * x ^ (5 - 1) / 120 =
             1 - x ^ 2 / 2 + x ^ 4 / 24 := by norm_num; ring
         rwa [hv] at h0
       exact h1.sub (hasDerivAt_sin x)
     rw [hd.deriv]
     linarith [L68 hx0]
 have h := hmono (le_refl (0 : ℝ)) ht ht
 simp only [sin_zero] at h
 linarith
lemma L70 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
   (5 / 6 : ℝ) * t ≤ sin t := by
 have h := L67 ht0
 have ht2 : t ^ 2 ≤ 1 := by nlinarith
 have ht3 : t ^ 3 ≤ t := by nlinarith
 linarith
lemma L71 {t : ℝ} (ht1 : 1 ≤ t) (htpi : t ≤ π / 2) :
   (5 / 6 : ℝ) ≤ sin t := by
 have h1 : (5 / 6 : ℝ) ≤ sin 1 := by
   simpa using L70 (by norm_num) (le_refl 1)
 have h2 : sin 1 ≤ sin t :=
   sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) htpi ht1
 linarith
lemma L72 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
   0 ≤ 1 / sin t - 1 / t ∧ 1 / sin t - 1 / t ≤ t / 5 := by
 have hst_pos : 0 < sin t := by linarith [L70 (llt ht0) ht1]
 have hst_le : sin t ≤ t := Real.sin_le (llt ht0)
 have hst_ge : (5 / 6 : ℝ) * t ≤ sin t := L70 (llt ht0) ht1
 have hst_c : t - t ^ 3 / 6 ≤ sin t := L67 (llt ht0)
 constructor
 · rw [sub_nonneg]
   exact odl hst_pos hst_le
 · have hsub : 1 / sin t - 1 / t = (t - sin t) / (sin t * t) := by
     field_simp [ngt hst_pos, ngt ht0]
   rw [hsub, div_le_div_iff₀ (mul_pos hst_pos ht0) (by norm_num)]
   nlinarith
lemma L73 {t : ℝ} (ht0 : 0 ≤ t) :
   0 ≤ t ^ 2 - sin t ^ 2 ∧ t ^ 2 - sin t ^ 2 ≤ t ^ 4 / 3 := by
 have hle : sin t ≤ t := Real.sin_le ht0
 have hge : t - t ^ 3 / 6 ≤ sin t := L67 ht0
 have hsin_nn : -t ≤ sin t := by
   have := Real.neg_one_le_sin t
   by_cases h1 : t ≤ 1
   · linarith [L70 ht0 h1]
   · linarith
 constructor
 · nlinarith
 · have hprod : (t - sin t) * (t + sin t) ≤ (t ^ 3 / 6) * (2 * t) :=
     mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
   nlinarith
lemma L74 {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ π / 2) :
   0 ≤ sin t - t * cos t ∧ sin t - t * cos t ≤ t ^ 3 / 3 := by
 constructor
 · have hmono : MonotoneOn (fun x => sin x - x * cos x) (Icc 0 (π / 2)) := by
     apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
     · fun_prop
     · fun_prop
     · intro x hx
       have hx' : x ∈ Set.Ioo 0 (π / 2) := by simpa [interior_Icc] using hx
       have hd : HasDerivAt (fun y => sin y - y * cos y) (x * sin x) x := by
         have h0 : HasDerivAt (fun y => sin y - y * cos y)
             (cos x - (1 * cos x + x * (-sin x))) x :=
           (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))
         have hv : cos x - (1 * cos x + x * (-sin x)) = x * sin x := by ring
         rwa [hv] at h0
       rw [hd.deriv]
       exact mul_nonneg (llt hx'.1) (sin_nonneg_of_nonneg_of_le_pi (llt hx'.1) (by linarith [hx'.2]))
   have h := hmono ⟨le_refl 0, by positivity⟩ ⟨ht0, htpi⟩ ht0
   simp only [sin_zero, zero_mul, sub_zero] at h
   exact h
 · have hmono : MonotoneOn (fun x => x ^ 3 / 3 - (sin x - x * cos x)) (Set.Ici 0) := by
     apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
     · fun_prop
     · fun_prop
     · intro x hx
       have hx0 : 0 ≤ x := llt (by simpa using hx)
       have hd : HasDerivAt (fun y => y ^ 3 / 3 - (sin y - y * cos y))
           (x ^ 2 - x * sin x) x := by
         have h1 : HasDerivAt (fun y => y ^ 3 / 3) (x ^ 2) x := by
           have h0 := (hasDerivAt_pow 3 x).div_const 3
           have hv : (3 : ℕ) * x ^ (3 - 1) / 3 = x ^ 2 := by
             push_cast; norm_num
           rwa [hv] at h0
         have h2 : HasDerivAt (fun y => sin y - y * cos y) (x * sin x) x := by
           have h0 : HasDerivAt (fun y => sin y - y * cos y)
               (cos x - (1 * cos x + x * (-sin x))) x :=
             (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))
           have hv : cos x - (1 * cos x + x * (-sin x)) = x * sin x := by ring
           rwa [hv] at h0
         exact h1.sub h2
       rw [hd.deriv]
       have := Real.sin_le hx0
       nlinarith
   have h := hmono (le_refl (0 : ℝ)) ht0 ht0
   simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, sin_zero, zero_mul, sub_zero] at h
   linarith
lemma L75 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
   0 ≤ sin t ^ 2 - t ^ 2 * cos t ∧ sin t ^ 2 - t ^ 2 * cos t ≤ t ^ 4 / 4 := by
 have hsin_lo : t - t ^ 3 / 6 ≤ sin t := L67 ht0
 have hsin_hi : sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := L69 ht0
 have hcos_lo : 1 - t ^ 2 / 2 ≤ cos t := L66 t
 have hcos_hi : cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := L68 ht0
 have hsin_nn : 0 ≤ sin t := by linarith [L70 ht0 ht1]
 have hsin_lo_nn : 0 ≤ t - t ^ 3 / 6 := by
   have : t ^ 2 ≤ 1 := by nlinarith
   have : t ^ 3 ≤ t := by nlinarith
   linarith
 have hsq_lo : (t - t ^ 3 / 6) ^ 2 ≤ sin t ^ 2 := by nlinarith
 have hsq_hi : sin t ^ 2 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) ^ 2 := by nlinarith
 set u := t ^ 2
 have hu0 : 0 ≤ u := sq_nonneg t
 have hu1 : u ≤ 1 := by simp only [u]; nlinarith
 constructor
 · have h1 : t ^ 2 * cos t ≤ u * (1 - u / 2 + u ^ 2 / 24) := by
     have := mlL hcos_hi (sq_nonneg t)
     have heq : t ^ 2 * (1 - t ^ 2 / 2 + t ^ 4 / 24) = u * (1 - u / 2 + u ^ 2 / 24) := by
       simp only [u]; ring
     linarith
   have h2 : (t - t ^ 3 / 6) ^ 2 = u * (1 - u / 6) ^ 2 := by simp only [u]; ring
   have h3 : 0 ≤ u * (1 - u / 6) ^ 2 - u * (1 - u / 2 + u ^ 2 / 24) := by
     have hfac : u * (1 - u / 6) ^ 2 - u * (1 - u / 2 + u ^ 2 / 24) =
         u ^ 2 * (1 / 6 - u / 72) := by ring
     rw [hfac]; exact mul_nonneg (sq_nonneg u) (by linarith)
   linarith
 · have h1 : u * (1 - u / 2) ≤ t ^ 2 * cos t := by
     have := mlL hcos_lo (sq_nonneg t)
     have heq : t ^ 2 * (1 - t ^ 2 / 2) = u * (1 - u / 2) := by simp only [u]
     linarith
   have h2 : (t - t ^ 3 / 6 + t ^ 5 / 120) ^ 2 = u * (1 - u / 6 + u ^ 2 / 120) ^ 2 := by
     simp only [u]; ring
   have h3 : u * (1 - u / 6 + u ^ 2 / 120) ^ 2 - u * (1 - u / 2) ≤ u ^ 2 / 4 := by
     have hfac : u ^ 2 / 4 - (u * (1 - u / 6 + u ^ 2 / 120) ^ 2 - u * (1 - u / 2)) =
         u ^ 2 * ((1 / 12 - (2 / 45) * u) + u ^ 2 * (1 / 360 - u / 14400)) := by ring
     have ha : 0 ≤ 1 / 12 - (2 / 45) * u := by linarith
     have hb : 0 ≤ u ^ 2 * (1 / 360 - u / 14400) := mul_nonneg (sq_nonneg u) (by linarith)
     have hc : 0 ≤ u ^ 2 * ((1 / 12 - (2 / 45) * u) + u ^ 2 * (1 / 360 - u / 14400)) :=
       mul_nonneg (sq_nonneg u) (add_nonneg ha hb)
     linarith
   have hu2 : u ^ 2 = t ^ 4 := by simp only [u]; ring
   linarith
lemma L76 {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ π / 2) :
   (1 / 3 : ℝ) ≤ 1 / sin t ^ 2 - 1 / t ^ 2 := by
 have hst_pos : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
 have hsub : 1 / sin t ^ 2 - 1 / t ^ 2 = (t ^ 2 - sin t ^ 2) / (sin t ^ 2 * t ^ 2) := by
   field_simp [ngt (sq_pos_of_pos hst_pos), ngt (sq_pos_of_pos ht0)]
 rw [hsub, div_le_div_iff₀ (by norm_num) (mul_pos (sq_pos_of_pos hst_pos) (sq_pos_of_pos ht0))]
 have hsin_hi : sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := L69 (llt ht0)
 have hsq_hi : sin t ^ 2 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) ^ 2 := by nlinarith
 have hu_le : t ^ 2 ≤ 5 / 2 := by
   have hpi : π < 3.15 := by linarith [pi_lt_d2]
   nlinarith
 set u := t ^ 2
 have hu0 : 0 ≤ u := sq_nonneg t
 have hpoly : (3 + u) * (1 - u / 6 + u ^ 2 / 120) ^ 2 ≤ 3 := by
   have hdiff : 3 - (3 + u) * (1 - u / 6 + u ^ 2 / 120) ^ 2 =
       u ^ 2 * (1 / 5 - (13 / 360) * u) + u ^ 4 * (37 - u) / 14400 := by ring
   have h1 : 0 ≤ u ^ 2 * (1 / 5 - (13 / 360) * u) := mul_nonneg (sq_nonneg u) (by linarith)
   have h2 : 0 ≤ u ^ 4 * (37 - u) / 14400 := by
     apply div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
   linarith
 have hmain : (3 + t ^ 2) * sin t ^ 2 ≤ 3 * t ^ 2 := by
   calc (3 + t ^ 2) * sin t ^ 2
       ≤ (3 + t ^ 2) * (t - t ^ 3 / 6 + t ^ 5 / 120) ^ 2 :=
         mlL hsq_hi (by positivity)
     _ = t ^ 2 * ((3 + u) * (1 - u / 6 + u ^ 2 / 120) ^ 2) := by simp only [u]; ring
     _ ≤ t ^ 2 * 3 := mlL hpoly (sq_nonneg t)
     _ = 3 * t ^ 2 := by ring
 linarith
lemma L77 {t : ℝ} (ht0 : t ≠ 0) (ht : |t| ≤ π / 2) :
   1 / sin t ^ 2 ≤ 1 / t ^ 2 + 1 := by
 set u := |t|
 have hu0 : 0 < u := abs_pos.mpr ht0
 have hsin_eq : sin u ^ 2 = sin t ^ 2 := by
   simp only [u]
   rcases le_or_gt 0 t with h | h
   · rw [abs_of_nonneg h]
   · rw [abs_of_neg h, sin_neg, neg_sq]
 have hsq_eq : u ^ 2 = t ^ 2 := sq_abs t
 rw [← hsin_eq, ← hsq_eq]
 have hsu_pos : 0 < sin u := sin_pos_of_pos_of_lt_pi hu0 (by linarith [pi_pos])
 have hsu2 : 0 < sin u ^ 2 := sq_pos_of_pos hsu_pos
 have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
 have hadd : 1 / u ^ 2 + 1 = (1 + u ^ 2) / u ^ 2 := by field_simp [ngt hu2]
 rw [hadd, div_le_div_iff₀ hsu2 hu2]
 by_cases h1 : u ≤ 6 / 5
 · have hsin_lo : u - u ^ 3 / 6 ≤ sin u := L67 (llt hu0)
   have hsq_lo : (u - u ^ 3 / 6) ^ 2 ≤ sin u ^ 2 := by
     have : u ^ 2 ≤ 36 / 25 := by nlinarith
     have : 0 ≤ u - u ^ 3 / 6 := by nlinarith
     nlinarith
   have hpoly : u ^ 2 ≤ (1 + u ^ 2) * (u - u ^ 3 / 6) ^ 2 := by
     have hdiff : (1 + u ^ 2) * (u - u ^ 3 / 6) ^ 2 - u ^ 2 =
         u ^ 4 * (2 / 3 - (11 / 36) * u ^ 2 + u ^ 4 / 36) := by ring
     have : u ^ 2 ≤ 36 / 25 := by nlinarith
     have : 0 ≤ 2 / 3 - (11 / 36) * u ^ 2 + u ^ 4 / 36 := by nlinarith [sq_nonneg (u ^ 2)]
     have : 0 ≤ u ^ 4 * (2 / 3 - (11 / 36) * u ^ 2 + u ^ 4 / 36) := mul_nonneg (by positivity) this
     linarith
   nlinarith
 · have hgt : 6 / 5 < u := lt_of_not_ge h1
   have hsin12 : (9 / 10 : ℝ) ≤ sin (6 / 5) := by
     have h := L67 (by norm_num : (0 : ℝ) ≤ 6 / 5)
     linarith
   have hmono : sin (6 / 5) ≤ sin u :=
     sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht (llt hgt)
   have hsq : (81 / 100 : ℝ) ≤ sin u ^ 2 := by nlinarith
   have hpi : u ≤ 1.6 := by linarith [pi_lt_d2]
   nlinarith
lemma L78 {d : ℕ} {s t : ℝ} (hs : 0 < s) (hst : sin t ≠ 0) :
   |L50 d s t| ≤ s / sin t ^ 2 := by
 rw [L57 hs hst]
 set N : ℝ := (d : ℝ) + 1
 set c := L19 s
 have hcsq : c ^ 2 = 1 + s ^ 2 := L21 s
 have hc1 : 1 < c := L22 hs
 set A := s * cos t
 set B := s ^ 2 / sin t - (c - 1) * sin t
 have hnum : s ^ 2 * (sin (N * t) / sin t) + s * cos t * cos (N * t) -
     (c - 1) * sin t * sin (N * t) = A * cos (N * t) + B * sin (N * t) := by
   simp only [A, B]; ring
 rw [hnum]
 have hden_pos : 0 < s ^ 2 + sin t ^ 2 := by positivity
 have hst2_pos : 0 < sin t ^ 2 := sq_pos_of_ne_zero hst
 have hcs : (A * cos (N * t) + B * sin (N * t)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
   have h1 := cos_sq_add_sin_sq (N * t)
   have h2 : 0 ≤ (A * sin (N * t) - B * cos (N * t)) ^ 2 := sq_nonneg _
   nlinarith
 have hAB : (A ^ 2 + B ^ 2) * sin t ^ 2 ≤ s ^ 2 * (s ^ 2 + sin t ^ 2) := by
   have htrig : cos t ^ 2 = 1 - sin t ^ 2 := by linarith [cos_sq_add_sin_sq t]
   have hLHS : (A ^ 2 + B ^ 2) * sin t ^ 2 =
       s ^ 2 * sin t ^ 2 * cos t ^ 2 + (s ^ 2 - (c - 1) * sin t ^ 2) ^ 2 := by
     simp only [A, B]; field_simp [hst]
   rw [hLHS, htrig]
   have hdiff : s ^ 2 * (s ^ 2 + sin t ^ 2) -
       (s ^ 2 * sin t ^ 2 * (1 - sin t ^ 2) + (s ^ 2 - (c - 1) * sin t ^ 2) ^ 2) =
       2 * (c - 1) * sin t ^ 2 * (s ^ 2 + sin t ^ 2) := by
     linear_combination -sin t ^ 4 * hcsq
   have hnn : 0 ≤ 2 * (c - 1) * sin t ^ 2 * (s ^ 2 + sin t ^ 2) := by
     have : 0 ≤ c - 1 := by linarith
     positivity
   linarith
 have hsq : ((A * cos (N * t) + B * sin (N * t)) / (s ^ 2 + sin t ^ 2)) ^ 2 ≤
     (s / sin t ^ 2) ^ 2 := by
   rw [div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_pos hden_pos) (by positivity)]
   calc (A * cos (N * t) + B * sin (N * t)) ^ 2 * (sin t ^ 2) ^ 2
       ≤ (A ^ 2 + B ^ 2) * (sin t ^ 2) ^ 2 :=
         mlR hcs (sq_nonneg _)
     _ = (A ^ 2 + B ^ 2) * sin t ^ 2 * sin t ^ 2 := by ring
     _ ≤ s ^ 2 * (s ^ 2 + sin t ^ 2) * sin t ^ 2 :=
         mlR hAB (llt hst2_pos)
     _ ≤ s ^ 2 * (s ^ 2 + sin t ^ 2) * (s ^ 2 + sin t ^ 2) :=
         mlL (by linarith [sq_nonneg s]) (by positivity)
     _ = s ^ 2 * (s ^ 2 + sin t ^ 2) ^ 2 := by ring
 have hrhs_nn : 0 ≤ s / sin t ^ 2 := by positivity
 rw [← sq_abs] at hsq
 exact le_of_sq_le_sq hsq hrhs_nn
lemma L79 {d : ℕ} {s t : ℝ} (hs : 0 < s) (hst : sin t ≠ 0) :
   |L52 d s t| ≤ s / sin t ^ 2 := by
 rw [L59 hs hst]
 set c := L19 s
 have hcsq : c ^ 2 = 1 + s ^ 2 := L21 s
 have hden_pos : 0 < s ^ 2 + sin t ^ 2 := by positivity
 have hst2_pos : 0 < sin t ^ 2 := sq_pos_of_ne_zero hst
 set A := c
 set B := s * (cos t / sin t)
 have hcs : (A * cos ((d : ℝ) * t) + B * sin ((d : ℝ) * t)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
   have h1 := cos_sq_add_sin_sq ((d : ℝ) * t)
   have h2 : 0 ≤ (A * sin ((d : ℝ) * t) - B * cos ((d : ℝ) * t)) ^ 2 := sq_nonneg _
   nlinarith
 have hAB : (A ^ 2 + B ^ 2) * sin t ^ 2 = s ^ 2 + sin t ^ 2 := by
   have htrig : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
   simp only [A, B]
   field_simp [hst]
   linear_combination sin t ^ 2 * hcsq + s ^ 2 * htrig
 have hsq : (s * (A * cos ((d : ℝ) * t) + B * sin ((d : ℝ) * t)) /
     (s ^ 2 + sin t ^ 2)) ^ 2 ≤ (s / sin t ^ 2) ^ 2 := by
   rw [div_pow, div_pow, mul_pow, div_le_div_iff₀ (sq_pos_of_pos hden_pos) (by positivity)]
   calc s ^ 2 * (A * cos ((d : ℝ) * t) + B * sin ((d : ℝ) * t)) ^ 2 * (sin t ^ 2) ^ 2
       ≤ s ^ 2 * (A ^ 2 + B ^ 2) * (sin t ^ 2) ^ 2 :=
         mlR (mlL hcs (sq_nonneg s)) (sq_nonneg _)
     _ = s ^ 2 * ((A ^ 2 + B ^ 2) * sin t ^ 2) * sin t ^ 2 := by ring
     _ = s ^ 2 * (s ^ 2 + sin t ^ 2) * sin t ^ 2 := by rw [hAB]
     _ ≤ s ^ 2 * (s ^ 2 + sin t ^ 2) * (s ^ 2 + sin t ^ 2) :=
         mlL (by linarith [sq_nonneg s]) (by positivity)
     _ = s ^ 2 * (s ^ 2 + sin t ^ 2) ^ 2 := by ring
 have hrhs_nn : 0 ≤ s / sin t ^ 2 := by positivity
 rw [← sq_abs] at hsq
 exact le_of_sq_le_sq hsq hrhs_nn
noncomputable def L80 (x : ℝ) : ℝ :=
 if x = 0 then 1 else sin x / x
noncomputable def gOne (a x : ℝ) : ℝ :=
 (a ^ 2 * L80 x + 2 * a * cos x) / (a ^ 2 + 4 * x ^ 2)
noncomputable def gMix (a lam x : ℝ) : ℝ :=
 (1 - lam) * L80 x + lam * gOne a x
lemma L81 : Continuous L80 := by
 have heq : L80 = Real.sinc := by
   ext x; unfold L80 Real.sinc; rfl
 rw [heq]
 exact Real.continuous_sinc
lemma L82 {a : ℝ} (ha : 0 < a) : Continuous (gOne a) := by
 unfold gOne
 refine Continuous.div ?_ (by fun_prop) (fun x => by positivity)
 exact (continuous_const.mul L81).add (by fun_prop)
lemma L83 {a : ℝ} (ha : 0 < a) (lam : ℝ) : Continuous (gMix a lam) :=
 (continuous_const.mul L81).add (continuous_const.mul (L82 ha))
lemma L84 {a M t : ℝ} (ha : 0 < a) (hM : 0 < M) (ht : 0 < t) :
   M * gOne a (M * t) =
     ((a / (2 * M)) ^ 2 * (sin (M * t) / t) + (a / (2 * M)) * cos (M * t)) /
       ((a / (2 * M)) ^ 2 + t ^ 2) := by
 unfold gOne L80
 have hMt : M * t ≠ 0 := ngt (mul_pos hM ht)
 rw [if_neg hMt]
 have h1 : a ^ 2 + 4 * (M * t) ^ 2 ≠ 0 := by positivity
 have h2 : (a / (2 * M)) ^ 2 + t ^ 2 ≠ 0 := by positivity
 have hMne : M ≠ 0 := ngt hM
 have htne : t ≠ 0 := ngt ht
 field_simp [h1, h2, hMne, htne]
 ring
lemma L85 {d : ℕ} {a t : ℝ} (ha : 0 < a) (ht0 : 0 < t) (ht1 : t ≤ 1) :
   let N : ℝ := (d : ℝ) + 1
   let s : ℝ := a / (2 * N)
   |L50 d s t - N * gOne a (N * t)| ≤ (17 / 25 : ℝ) * s := by
 intro N s
 have hNpos : 0 < N := by positivity
 have hspos : 0 < s := by positivity
 have hst_pos : 0 < sin t := by linarith [L70 (llt ht0) ht1]
 have hst_ne : sin t ≠ 0 := ngt hst_pos
 rw [L57 hspos hst_ne, L84 ha hNpos ht0]
 change |((s ^ 2 * (sin (N * t) / sin t) + s * cos t * cos (N * t) -
     (L19 s - 1) * sin t * sin (N * t)) / (s ^ 2 + sin t ^ 2)) -
     ((s ^ 2 * (sin (N * t) / t) + s * cos (N * t)) / (s ^ 2 + t ^ 2))| ≤ (17 / 25) * s
 set Fcos := s * cos t / (s ^ 2 + sin t ^ 2) - s / (s ^ 2 + t ^ 2)
 set Fsin := (s ^ 2 / sin t - (L19 s - 1) * sin t) / (s ^ 2 + sin t ^ 2) -
     (s ^ 2 / t) / (s ^ 2 + t ^ 2)
 have hsplit : ((s ^ 2 * (sin (N * t) / sin t) + s * cos t * cos (N * t) -
     (L19 s - 1) * sin t * sin (N * t)) / (s ^ 2 + sin t ^ 2)) -
     ((s ^ 2 * (sin (N * t) / t) + s * cos (N * t)) / (s ^ 2 + t ^ 2)) =
     Fcos * cos (N * t) + Fsin * sin (N * t) := by
   simp only [Fcos, Fsin]; ring
 rw [hsplit]
 have hden1 : 0 < s ^ 2 + sin t ^ 2 := by positivity
 have hden2 : 0 < s ^ 2 + t ^ 2 := by positivity
 have h56 : (5 / 6 : ℝ) * t ≤ sin t := L70 (llt ht0) ht1
 have hden_cmp : (25 / 36 : ℝ) * (s ^ 2 + t ^ 2) ≤ s ^ 2 + sin t ^ 2 := by nlinarith
 have hFcos : |Fcos| ≤ (9 / 25 : ℝ) * s := by
   have hrew : Fcos = -(s * (s ^ 2 * (1 - cos t) + (sin t ^ 2 - t ^ 2 * cos t)) /
       ((s ^ 2 + sin t ^ 2) * (s ^ 2 + t ^ 2))) := by
     simp only [Fcos]; field_simp [ngt hden1, ngt hden2]; ring
   rw [hrew, abs_neg]
   have h1mc_nn : 0 ≤ 1 - cos t := by linarith [Real.cos_le_one t]
   have h1mc_le : 1 - cos t ≤ t ^ 2 / 2 := by linarith [L66 t]
   have hsc := L75 (llt ht0) ht1
   have hnum_nn : 0 ≤ s * (s ^ 2 * (1 - cos t) + (sin t ^ 2 - t ^ 2 * cos t)) :=
     mul_nonneg (llt hspos) (add_nonneg (mul_nonneg (sq_nonneg s) h1mc_nn) hsc.1)
   rw [abs_of_nonneg (div_nonneg hnum_nn (mul_nonneg (llt hden1) (llt hden2)))]
   rw [div_le_iff₀ (mul_pos hden1 hden2)]
   have hnum_le : s ^ 2 * (1 - cos t) + (sin t ^ 2 - t ^ 2 * cos t) ≤
       (1 / 4 : ℝ) * (s ^ 2 + t ^ 2) ^ 2 := by
     have h1 : s ^ 2 * (1 - cos t) ≤ s ^ 2 * (t ^ 2 / 2) :=
       mlL h1mc_le (sq_nonneg s)
     have h2 : (1 / 4 : ℝ) * (s ^ 2 + t ^ 2) ^ 2 - (s ^ 2 * (t ^ 2 / 2) + t ^ 4 / 4) =
         s ^ 4 / 4 := by ring
     have : 0 ≤ s ^ 4 / 4 := by positivity
     linarith [hsc.2]
   have hden_prod : (25 / 36 : ℝ) * (s ^ 2 + t ^ 2) ^ 2 ≤ (s ^ 2 + sin t ^ 2) * (s ^ 2 + t ^ 2) := by
     nlinarith
   nlinarith [sq_nonneg (s ^ 2 + t ^ 2)]
 have hFsin : |Fsin| ≤ (8 / 25 : ℝ) * s := by
   have hrew : Fsin = (s ^ 2 * (1 / sin t - 1 / t) +
       s ^ 2 * (t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) -
       (L19 s - 1) * sin t) / (s ^ 2 + sin t ^ 2) := by
     simp only [Fsin]
     field_simp [hst_ne, ngt ht0, ngt hden1, ngt hden2]
     ring
   rw [hrew, abs_div, abs_of_pos hden1]
   have hinv := L72 ht0 ht1
   have hsqd := L73 (llt ht0)
   have hterm1_nn : 0 ≤ s ^ 2 * (1 / sin t - 1 / t) := mul_nonneg (sq_nonneg s) hinv.1
   have hterm1_le : s ^ 2 * (1 / sin t - 1 / t) ≤ s ^ 2 * (t / 5) :=
     mlL hinv.2 (sq_nonneg s)
   have hterm2_nn : 0 ≤ s ^ 2 * (t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) :=
     div_nonneg (mul_nonneg (sq_nonneg s) hsqd.1) (mul_nonneg (llt ht0) (llt hden2))
   have hterm2_le : s ^ 2 * (t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) ≤ s ^ 2 * (t / 3) := by
     rw [div_le_iff₀ (mul_pos ht0 hden2)]
     have : s ^ 2 * (t ^ 2 - sin t ^ 2) ≤ s ^ 2 * (t ^ 4 / 3) :=
       mlL hsqd.2 (sq_nonneg s)
     nlinarith [sq_nonneg s, sq_nonneg t]
   have hc_lo : 0 ≤ L19 s - 1 := llt (sub_pos.mpr (L22 hspos))
   have hc_hi : L19 s - 1 ≤ s ^ 2 / 2 := by
     have hcsq : L19 s ^ 2 = 1 + s ^ 2 := L21 s
     have hc1 : 1 < L19 s := L22 hspos
     nlinarith
   have hterm3_nn : 0 ≤ (L19 s - 1) * sin t := mul_nonneg hc_lo (llt hst_pos)
   have hterm3_le : (L19 s - 1) * sin t ≤ (s ^ 2 / 2) * t :=
     mul_le_mul hc_hi (Real.sin_le (llt ht0)) (llt hst_pos) (by positivity)
   have hbrack : |s ^ 2 * (1 / sin t - 1 / t) +
       s ^ 2 * (t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) -
       (L19 s - 1) * sin t| ≤ (8 / 15 : ℝ) * s ^ 2 * t := by
     rw [abs_le]
     constructor <;> linarith
   have ht_sin : t ≤ (6 / 5 : ℝ) * sin t := by linarith
   have hamgm : s * sin t ≤ (1 / 2 : ℝ) * (s ^ 2 + sin t ^ 2) := by
     nlinarith [sq_nonneg (s - sin t)]
   rw [div_le_iff₀ hden1]
   calc |s ^ 2 * (1 / sin t - 1 / t) +
         s ^ 2 * (t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) -
         (L19 s - 1) * sin t|
       ≤ (8 / 15 : ℝ) * s ^ 2 * t := hbrack
     _ ≤ (8 / 15 : ℝ) * s ^ 2 * ((6 / 5 : ℝ) * sin t) :=
         mlL ht_sin (by positivity)
     _ = (16 / 25 : ℝ) * s * (s * sin t) := by ring
     _ ≤ (16 / 25 : ℝ) * s * ((1 / 2 : ℝ) * (s ^ 2 + sin t ^ 2)) :=
         mlL hamgm (by positivity)
     _ = (8 / 25 : ℝ) * s * (s ^ 2 + sin t ^ 2) := by ring
 calc |Fcos * cos (N * t) + Fsin * sin (N * t)|
     ≤ |Fcos * cos (N * t)| + |Fsin * sin (N * t)| := abA _ _
   _ = |Fcos| * |cos (N * t)| + |Fsin| * |sin (N * t)| := by rw [abs_mul, abs_mul]
   _ ≤ |Fcos| * 1 + |Fsin| * 1 :=
       add_le_add (mlL (abs_cos_le_one _) (abn _))
         (mlL (abs_sin_le_one _) (abn _))
   _ ≤ (9 / 25 : ℝ) * s + (8 / 25 : ℝ) * s := by linarith
   _ = (17 / 25 : ℝ) * s := by ring
lemma L86 {d : ℕ} {a lam t : ℝ} (ha : 0 < a)
   (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
   let N : ℝ := (d : ℝ) + 1
   let s : ℝ := a / (2 * N)
   |L51 d s lam t - N * gMix a lam (N * t)| ≤
     (1 - lam) * (t / 5) + lam * ((17 / 25 : ℝ) * s) := by
 intro N s
 have hNpos : 0 < N := by positivity
 have hst_pos : 0 < sin t := by linarith [L70 (llt ht0) ht1]
 have hst_ne : sin t ≠ 0 := ngt hst_pos
 rw [L58]
 unfold gMix
 have hD : |Dreal d t - N * L80 (N * t)| ≤ t / 5 := by
   rw [L45 hst_ne]
   unfold L80
   rw [if_neg (ngt (mul_pos hNpos ht0))]
   have hrew : sin (N * t) / sin t - N * (sin (N * t) / (N * t)) =
       sin (N * t) * (1 / sin t - 1 / t) := by
     field_simp [ngt hNpos, ngt ht0, hst_ne]
   rw [hrew, abs_mul]
   have hinv := L72 ht0 ht1
   rw [abs_of_nonneg hinv.1]
   calc |sin (N * t)| * (1 / sin t - 1 / t)
       ≤ 1 * (t / 5) := mul_le_mul (abs_sin_le_one _) hinv.2 hinv.1 (by norm_num)
     _ = t / 5 := one_mul _
 have hK := L85 (d := d) ha ht0 ht1
 have hrew : (1 - lam) * Dreal d t + lam * L50 d s t -
     N * ((1 - lam) * L80 (N * t) + lam * gOne a (N * t)) =
     (1 - lam) * (Dreal d t - N * L80 (N * t)) +
     lam * (L50 d s t - N * gOne a (N * t)) := by ring
 rw [hrew]
 calc |(1 - lam) * (Dreal d t - N * L80 (N * t)) +
       lam * (L50 d s t - N * gOne a (N * t))|
     ≤ |(1 - lam) * (Dreal d t - N * L80 (N * t))| +
       |lam * (L50 d s t - N * gOne a (N * t))| := abA _ _
   _ = (1 - lam) * |Dreal d t - N * L80 (N * t)| +
       lam * |L50 d s t - N * gOne a (N * t)| := by
       rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
   _ ≤ (1 - lam) * (t / 5) + lam * ((17 / 25 : ℝ) * s) :=
       add_le_add (mlL hD (by linarith))
         (mlL hK hlam0)
lemma L87 {d : ℕ} (hd : 1 ≤ d) {a t : ℝ} (ha : 0 < a) (ht0 : 0 < t) (ht1 : t ≤ 1) :
   let s : ℝ := a / (2 * (d : ℝ))
   |L52 d s t - (d : ℝ) * gOne a ((d : ℝ) * t)| ≤ (37 / 50 : ℝ) * s := by
 intro s
 have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
 have hspos : 0 < s := by positivity
 have hst_pos : 0 < sin t := by linarith [L70 (llt ht0) ht1]
 have hst_ne : sin t ≠ 0 := ngt hst_pos
 rw [L59 hspos hst_ne, L84 ha hdpos ht0]
 change |s * (L19 s * cos ((d : ℝ) * t) + s * (cos t / sin t) * sin ((d : ℝ) * t)) /
     (s ^ 2 + sin t ^ 2) -
     (s ^ 2 * (sin ((d : ℝ) * t) / t) + s * cos ((d : ℝ) * t)) / (s ^ 2 + t ^ 2)| ≤
     (37 / 50 : ℝ) * s
 set Ecos := s * L19 s / (s ^ 2 + sin t ^ 2) - s / (s ^ 2 + t ^ 2)
 set Esin := s ^ 2 * (cos t / sin t) / (s ^ 2 + sin t ^ 2) -
     s ^ 2 / t / (s ^ 2 + t ^ 2)
 have hsplit : s * (L19 s * cos ((d : ℝ) * t) +
     s * (cos t / sin t) * sin ((d : ℝ) * t)) / (s ^ 2 + sin t ^ 2) -
     (s ^ 2 * (sin ((d : ℝ) * t) / t) + s * cos ((d : ℝ) * t)) / (s ^ 2 + t ^ 2) =
     Ecos * cos ((d : ℝ) * t) + Esin * sin ((d : ℝ) * t) := by
   simp only [Ecos, Esin]; ring
 rw [hsplit]
 have hden1 : 0 < s ^ 2 + sin t ^ 2 := by positivity
 have hden2 : 0 < s ^ 2 + t ^ 2 := by positivity
 have h56 : (5 / 6 : ℝ) * t ≤ sin t := L70 (llt ht0) ht1
 have hsqd := L73 (llt ht0)
 have hc_lo : 0 ≤ L19 s - 1 := llt (sub_pos.mpr (L22 hspos))
 have hc_hi : L19 s - 1 ≤ s ^ 2 / 2 := by
   have hcsq : L19 s ^ 2 = 1 + s ^ 2 := L21 s
   have hc1 : 1 < L19 s := L22 hspos
   nlinarith
 have hEcos : |Ecos| ≤ (1 / 2 : ℝ) * s := by
   have hrew : Ecos = s * ((L19 s - 1) + (t ^ 2 - sin t ^ 2) / (s ^ 2 + t ^ 2)) /
       (s ^ 2 + sin t ^ 2) := by
     simp only [Ecos]; field_simp [ngt hden1, ngt hden2]; ring
   rw [hrew]
   have hnn : 0 ≤ s * ((L19 s - 1) + (t ^ 2 - sin t ^ 2) / (s ^ 2 + t ^ 2)) /
       (s ^ 2 + sin t ^ 2) := by
     have : 0 ≤ (t ^ 2 - sin t ^ 2) / (s ^ 2 + t ^ 2) := div_nonneg hsqd.1 (llt hden2)
     positivity
   rw [abs_of_nonneg hnn, div_le_iff₀ hden1]
   have hterm : (t ^ 2 - sin t ^ 2) / (s ^ 2 + t ^ 2) ≤ sin t ^ 2 / 2 := by
     rw [div_le_iff₀ hden2]
     have h23 : (2 / 3 : ℝ) * t ^ 2 ≤ sin t ^ 2 := by nlinarith
     nlinarith [hsqd.2, sq_nonneg s, sq_nonneg t]
   nlinarith
 have hEsin : |Esin| ≤ (6 / 25 : ℝ) * s := by
   have hrew : Esin = s ^ 2 * ((t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) -
       (1 / t - cos t / sin t)) / (s ^ 2 + sin t ^ 2) := by
     simp only [Esin]; field_simp [hst_ne, ngt ht0, ngt hden1, ngt hden2]; ring
   rw [hrew, abs_div, abs_of_pos hden1, abs_mul, abs_of_nonneg (sq_nonneg s)]
   have hA_nn : 0 ≤ (t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) :=
     div_nonneg hsqd.1 (mul_nonneg (llt ht0) (llt hden2))
   have hA_le : (t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) ≤ (2 / 5 : ℝ) * t := by
     rw [div_le_iff₀ (mul_pos ht0 hden2)]
     nlinarith [hsqd.2, sq_nonneg s, sq_nonneg t]
   have hsc := L74 (llt ht0) (by linarith [pi_gt_three])
   have hB_eq : 1 / t - cos t / sin t = (sin t - t * cos t) / (t * sin t) := by
     field_simp [ngt ht0, hst_ne]
   have hB_nn : 0 ≤ 1 / t - cos t / sin t := by
     rw [hB_eq]; exact div_nonneg hsc.1 (mul_nonneg (llt ht0) (llt hst_pos))
   have hB_le : 1 / t - cos t / sin t ≤ (2 / 5 : ℝ) * t := by
     rw [hB_eq, div_le_iff₀ (mul_pos ht0 hst_pos)]
     nlinarith [hsc.2]
   have hdiff : |(t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) -
       (1 / t - cos t / sin t)| ≤ (2 / 5 : ℝ) * t := by
     rw [abs_le]; constructor <;> linarith
   have ht_sin : t ≤ (6 / 5 : ℝ) * sin t := by linarith
   have hamgm : s * sin t ≤ (1 / 2 : ℝ) * (s ^ 2 + sin t ^ 2) := by
     nlinarith [sq_nonneg (s - sin t)]
   rw [div_le_iff₀ hden1]
   calc s ^ 2 * |(t ^ 2 - sin t ^ 2) / (t * (s ^ 2 + t ^ 2)) -
         (1 / t - cos t / sin t)|
       ≤ s ^ 2 * ((2 / 5 : ℝ) * t) := mlL hdiff (sq_nonneg s)
     _ ≤ s ^ 2 * ((2 / 5 : ℝ) * ((6 / 5 : ℝ) * sin t)) :=
         mlL (mlL ht_sin (by norm_num)) (sq_nonneg s)
     _ = (12 / 25 : ℝ) * s * (s * sin t) := by ring
     _ ≤ (12 / 25 : ℝ) * s * ((1 / 2 : ℝ) * (s ^ 2 + sin t ^ 2)) :=
         mlL hamgm (by positivity)
     _ = (6 / 25 : ℝ) * s * (s ^ 2 + sin t ^ 2) := by ring
 calc |Ecos * cos ((d : ℝ) * t) + Esin * sin ((d : ℝ) * t)|
     ≤ |Ecos * cos ((d : ℝ) * t)| + |Esin * sin ((d : ℝ) * t)| := abA _ _
   _ = |Ecos| * |cos ((d : ℝ) * t)| + |Esin| * |sin ((d : ℝ) * t)| := by
       rw [abs_mul, abs_mul]
   _ ≤ |Ecos| * 1 + |Esin| * 1 :=
       add_le_add (mlL (abs_cos_le_one _) (abn _))
         (mlL (abs_sin_le_one _) (abn _))
   _ ≤ (1 / 2 : ℝ) * s + (6 / 25 : ℝ) * s := by linarith
   _ = (37 / 50 : ℝ) * s := by ring
lemma L88 {q a b : ℝ} (hq : 1 ≤ q) (hab : a ≤ b)
   {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
   (∫ x in a..b, |f x + g x| ^ q) ^ (1 / q) ≤
     (∫ x in a..b, |f x| ^ q) ^ (1 / q) + (∫ x in a..b, |g x| ^ q) ^ (1 / q) := by
 have hq0 : 0 < q := by linarith
 have h1q : 0 < 1 / q := div_pos one_pos hq0
 have hfq_cont : Continuous (fun x => |f x| ^ q) := hf.abs.rpow_const (fun _ => Or.inr (llt hq0))
 have hgq_cont : Continuous (fun x => |g x| ^ q) := hg.abs.rpow_const (fun _ => Or.inr (llt hq0))
 have hfgq_cont : Continuous (fun x => |f x + g x| ^ q) :=
   (hf.add hg).abs.rpow_const (fun _ => Or.inr (llt hq0))
 set If := ∫ x in a..b, |f x| ^ q
 set Ig := ∫ x in a..b, |g x| ^ q
 set Ifg := ∫ x in a..b, |f x + g x| ^ q
 have hIf0 : 0 ≤ If := integral_nonneg hab (fun x _ => rpn (abn _) _)
 have hIg0 : 0 ≤ Ig := integral_nonneg hab (fun x _ => rpn (abn _) _)
 have hIfg0 : 0 ≤ Ifg := integral_nonneg hab (fun x _ => rpn (abn _) _)
 set A := If ^ (1 / q)
 set B := Ig ^ (1 / q)
 have hA0 : 0 ≤ A := rpn hIf0 _
 have hB0 : 0 ≤ B := rpn hIg0 _
 by_cases hab_eq : a = b
 · subst hab_eq
   simp only [Ifg, If, Ig, A, B, intervalIntegral.integral_same, zero_rpow (ngt h1q), add_zero, le_refl]
 · have hlt : a < b := lt_of_le_of_ne hab hab_eq
   have hzero_on : ∀ {h : ℝ → ℝ}, Continuous h → (∀ x, 0 ≤ h x) → (∫ x in a..b, h x) = 0 →
       ∀ x ∈ Icc a b, h x = 0 := by
     intro h hh hh0 hint x hx
     by_contra hne
     have hpos : 0 < h x := lt_of_le_of_ne (hh0 x) (Ne.symm hne)
     obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hh x (h x / 2) (by linarith)
     set u := max a (x - δ / 2)
     set v := min b (x + δ / 2)
     have hau : a ≤ u := le_max_left _ _
     have hvb : v ≤ b := min_le_left _ _
     have huv : u < v := by
       simp only [u, v, lt_min_iff, max_lt_iff]
       refine ⟨⟨hlt, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
     have hsplit : ∫ y in a..b, h y = (∫ y in a..u, h y) + (∫ y in u..v, h y) + (∫ y in v..b, h y) := by
       rw [integral_add_adjacent_intervals
             (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
           integral_add_adjacent_intervals
             (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
     have h1 : 0 ≤ ∫ y in a..u, h y := integral_nonneg hau (fun y _ => hh0 y)
     have h3 : 0 ≤ ∫ y in v..b, h y := integral_nonneg hvb (fun y _ => hh0 y)
     have h2 : (v - u) * (h x / 2) ≤ ∫ y in u..v, h y := by
       have hc : ∫ _y in u..v, (h x / 2) = (v - u) * (h x / 2) := by
         rw [integral_const, smul_eq_mul]
       rw [← hc]
       refine integral_mono_on (llt huv)
         (continuous_const.intervalIntegrable _ _) (hh.intervalIntegrable _ _) fun y hy => ?_
       have hd : dist y x < δ := by
         rw [Real.dist_eq, abs_lt]
         have := le_trans (le_max_right a (x - δ / 2)) hy.1
         have := le_trans hy.2 (min_le_right b (x + δ / 2))
         constructor <;> linarith
       have hb := hball y hd
       rw [Real.dist_eq, abs_lt] at hb
       linarith
     have : 0 < (v - u) * (h x / 2) := mul_pos (sub_pos.mpr huv) (by linarith)
     linarith
   by_cases hA : A = 0
   · have hIf_zero : If = 0 := by
       have := congr_arg (fun y => y ^ q) hA
       rw [zero_rpow (ngt hq0), ← rpow_mul hIf0, one_div_mul_cancel (ngt hq0),
         rpow_one] at this
       exact this
     have hfz : ∀ x ∈ Icc a b, f x = 0 := by
       intro x hx
       have := hzero_on hfq_cont (fun y => rpn (abn _) _) hIf_zero x hx
       exact abs_eq_zero.mp ((Real.rpow_eq_zero (abn _) (ngt hq0)).mp this)
     have heq : Ifg = Ig := by
       apply integral_congr
       intro x hx
       rw [Set.uIcc_of_le hab] at hx
       dsimp only; rw [hfz x hx, zero_add]
     rw [hA, zero_add, heq]
   · by_cases hB : B = 0
     · have hIg_zero : Ig = 0 := by
         have := congr_arg (fun y => y ^ q) hB
         rw [zero_rpow (ngt hq0), ← rpow_mul hIg0, one_div_mul_cancel (ngt hq0),
           rpow_one] at this
         exact this
       have hgz : ∀ x ∈ Icc a b, g x = 0 := by
         intro x hx
         have := hzero_on hgq_cont (fun y => rpn (abn _) _) hIg_zero x hx
         exact abs_eq_zero.mp ((Real.rpow_eq_zero (abn _) (ngt hq0)).mp this)
       have heq : Ifg = If := by
         apply integral_congr
         intro x hx
         rw [Set.uIcc_of_le hab] at hx
         dsimp only; rw [hgz x hx, add_zero]
       rw [hB, add_zero, heq]
     · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
       have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
       have hABpos : 0 < A + B := add_pos hApos hBpos
       have hAq : A ^ q = If := by
         simp only [A]; rw [← rpow_mul hIf0, one_div_mul_cancel (ngt hq0), rpow_one]
       have hBq : B ^ q = Ig := by
         simp only [B]; rw [← rpow_mul hIg0, one_div_mul_cancel (ngt hq0), rpow_one]
       set t := A / (A + B)
       have ht0 : 0 ≤ t := div_nonneg (llt hApos) (llt hABpos)
       have h1mt : 1 - t = B / (A + B) := by
         simp only [t]; field_simp [ngt hABpos]; ring
       have h1mt0 : 0 ≤ 1 - t := by rw [h1mt]; exact div_nonneg (llt hBpos) (llt hABpos)
       have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ => y ^ q) := convexOn_rpow hq
       have hpt : ∀ x ∈ Icc a b,
           |f x + g x| ^ q ≤
             (A + B) ^ q * (t * (|f x| ^ q / If) + (1 - t) * (|g x| ^ q / Ig)) := by
         intro x _
         have htri : |f x + g x| ≤ (A + B) * (t * (|f x| / A) + (1 - t) * (|g x| / B)) := by
           have h1 : (A + B) * (t * (|f x| / A) + (1 - t) * (|g x| / B)) = |f x| + |g x| := by
             rw [h1mt]; simp only [t]; field_simp [ngt hApos, ngt hBpos, ngt hABpos]
           rw [h1]; exact abA _ _
         have hcvx := hconv.2 (div_nonneg (abn (f x)) (llt hApos))
           (div_nonneg (abn (g x)) (llt hBpos)) ht0 h1mt0 (by ring)
         simp only [smul_eq_mul] at hcvx
         rw [div_rpow (abn _) (llt hApos), hAq,
           div_rpow (abn _) (llt hBpos), hBq] at hcvx
         calc |f x + g x| ^ q
             ≤ ((A + B) * (t * (|f x| / A) + (1 - t) * (|g x| / B))) ^ q :=
               rpl (abn _) htri (llt hq0)
           _ = (A + B) ^ q * (t * (|f x| / A) + (1 - t) * (|g x| / B)) ^ q :=
               mul_rpow (llt hABpos) (add_nonneg (mul_nonneg ht0 (div_nonneg (abn _) (llt hApos)))
                 (mul_nonneg h1mt0 (div_nonneg (abn _) (llt hBpos))))
           _ ≤ (A + B) ^ q * (t * (|f x| ^ q / If) + (1 - t) * (|g x| ^ q / Ig)) :=
               mlL hcvx (rpn (llt hABpos) _)
       have hIf_pos : 0 < If := by
         rw [← hAq]; exact rpow_pos_of_pos hApos _
       have hIg_pos : 0 < Ig := by
         rw [← hBq]; exact rpow_pos_of_pos hBpos _
       have hrhs1 : Continuous (fun x => t * (|f x| ^ q / If)) :=
         continuous_const.mul (hfq_cont.div_const _)
       have hrhs2 : Continuous (fun x => (1 - t) * (|g x| ^ q / Ig)) :=
         continuous_const.mul (hgq_cont.div_const _)
       have hrhs_cont : Continuous (fun x =>
           (A + B) ^ q * (t * (|f x| ^ q / If) + (1 - t) * (|g x| ^ q / Ig))) :=
         continuous_const.mul (hrhs1.add hrhs2)
       have hint_le : Ifg ≤ (A + B) ^ q := by
         calc Ifg ≤ ∫ x in a..b, (A + B) ^ q * (t * (|f x| ^ q / If) + (1 - t) * (|g x| ^ q / Ig)) :=
               integral_mono_on hab (hfgq_cont.intervalIntegrable _ _)
                 (hrhs_cont.intervalIntegrable _ _) hpt
           _ = (A + B) ^ q * (t * (If / If) + (1 - t) * (Ig / Ig)) := by
               rw [integral_const_mul,
                 intervalIntegral.integral_add (hrhs1.intervalIntegrable _ _) (hrhs2.intervalIntegrable _ _),
                 integral_const_mul, integral_const_mul,
                 intervalIntegral.integral_div, intervalIntegral.integral_div]
           _ = (A + B) ^ q := by
               rw [div_self (ngt hIf_pos), div_self (ngt hIg_pos)]; ring
       calc Ifg ^ (1 / q) ≤ ((A + B) ^ q) ^ (1 / q) :=
             rpl hIfg0 hint_le (llt h1q)
         _ = A + B := by
             rw [← rpow_mul (llt hABpos), mul_one_div_cancel (ngt hq0), rpow_one]
lemma L89 {p a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
   {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
   (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
   ∫ x in a..b, f x * g x ≤
     (∫ x in a..b, f x ^ p) ^ (1 / p) * (∫ x in a..b, g x ^ (p / (p - 1))) ^ (1 - 1 / p) := by
 set q := p / (p - 1)
 have hp0 : 0 < p := by linarith
 have hp1 : 0 < p - 1 := by linarith
 have hq0 : 0 < q := div_pos hp0 hp1
 have h1q_eq : 1 - 1 / p = 1 / q := by
   simp only [q]; field_simp [ngt hp0, ngt hp1]
 rw [h1q_eq]
 have hpq : 1 / p + 1 / q = 1 := by linarith [h1q_eq]
 have hfp_cont : Continuous (fun x => f x ^ p) := hf.rpow_const (fun _ => Or.inr (llt hp0))
 have hgq_cont : Continuous (fun x => g x ^ q) := hg.rpow_const (fun _ => Or.inr (llt hq0))
 set A := ∫ x in a..b, f x ^ p
 set B := ∫ x in a..b, g x ^ q
 have hA0 : 0 ≤ A := integral_nonneg hab (fun x _ => rpn (hf0 x) _)
 have hB0 : 0 ≤ B := integral_nonneg hab (fun x _ => rpn (hg0 x) _)
 have hε : ∀ ε > 0, ∫ x in a..b, f x * g x ≤ (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q) := by
   intro ε hε0
   have hAε : 0 < A + ε := by linarith
   have hBε : 0 < B + ε := by linarith
   have hpt : ∀ x ∈ Icc a b,
       (f x / (A + ε) ^ (1 / p)) * (g x / (B + ε) ^ (1 / q)) ≤
         (1 / p) * (f x ^ p / (A + ε)) + (1 / q) * (g x ^ q / (B + ε)) := by
     intro x _
     have hu : 0 ≤ f x ^ p / (A + ε) := div_nonneg (rpn (hf0 x) _) (llt hAε)
     have hv : 0 ≤ g x ^ q / (B + ε) := div_nonneg (rpn (hg0 x) _) (llt hBε)
     have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : (0 : ℝ) ≤ 1 / p)
       (by positivity : (0 : ℝ) ≤ 1 / q) hu hv hpq
     rw [div_rpow (rpn (hf0 x) _) (llt hAε),
       ← rpow_mul (hf0 x), mul_one_div_cancel (ngt hp0), rpow_one,
       div_rpow (rpn (hg0 x) _) (llt hBε),
       ← rpow_mul (hg0 x), mul_one_div_cancel (ngt hq0), rpow_one] at hgm
     exact hgm
   have hint : ∫ x in a..b, (f x / (A + ε) ^ (1 / p)) * (g x / (B + ε) ^ (1 / q)) ≤
       ∫ x in a..b, ((1 / p) * (f x ^ p / (A + ε)) + (1 / q) * (g x ^ q / (B + ε))) :=
     integral_mono_on hab
       (((hf.div_const _).mul (hg.div_const _)).intervalIntegrable (μ := volume) _ _)
       ((((hfp_cont.div_const _).const_mul _).add ((hgq_cont.div_const _).const_mul _)).intervalIntegrable (μ := volume) _ _)
       hpt
   have hlhs : ∫ x in a..b, (f x / (A + ε) ^ (1 / p)) * (g x / (B + ε) ^ (1 / q)) =
       (∫ x in a..b, f x * g x) / ((A + ε) ^ (1 / p) * (B + ε) ^ (1 / q)) := by
     have hfun : (fun x => (f x / (A + ε) ^ (1 / p)) * (g x / (B + ε) ^ (1 / q))) =
         (fun x => (f x * g x) / ((A + ε) ^ (1 / p) * (B + ε) ^ (1 / q))) := by ext x; ring
     rw [hfun, intervalIntegral.integral_div]
   have hrhs : ∫ x in a..b, ((1 / p) * (f x ^ p / (A + ε)) + (1 / q) * (g x ^ q / (B + ε))) ≤ 1 := by
     rw [intervalIntegral.integral_add
           (((hfp_cont.div_const _).const_mul _).intervalIntegrable _ _)
           (((hgq_cont.div_const _).const_mul _).intervalIntegrable _ _),
         integral_const_mul, integral_const_mul,
         intervalIntegral.integral_div, intervalIntegral.integral_div]
     have h1 : A / (A + ε) ≤ 1 := (div_le_one hAε).mpr (by linarith)
     have h2 : B / (B + ε) ≤ 1 := (div_le_one hBε).mpr (by linarith)
     nlinarith [hpq, show (0 : ℝ) ≤ 1 / p by positivity, show (0 : ℝ) ≤ 1 / q by positivity]
   rw [hlhs] at hint
   have hden_pos : 0 < (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q) :=
     mul_pos (rpow_pos_of_pos hAε _) (rpow_pos_of_pos hBε _)
   exact (div_le_one hden_pos).mp (le_trans hint hrhs)
 have htend : Filter.Tendsto (fun n : ℕ => (A + 1 / ((n : ℝ) + 1)) ^ (1 / p) *
     (B + 1 / ((n : ℝ) + 1)) ^ (1 / q)) Filter.atTop (nhds (A ^ (1 / p) * B ^ (1 / q))) := by
   have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
     tendsto_one_div_add_atTop_nhds_zero_nat
   have hA_t : Filter.Tendsto (fun n : ℕ => (A + 1 / ((n : ℝ) + 1)) ^ (1 / p)) Filter.atTop
       (nhds (A ^ (1 / p))) := by
     have h1 : Filter.Tendsto (fun n : ℕ => (A + 1 / ((n : ℝ) + 1)) ^ (1 / p)) Filter.atTop
         (nhds ((A + 0) ^ (1 / p))) :=
       ((tendsto_const_nhds (x := A)).add h0).rpow_const (p := 1 / p) (Or.inr (by positivity))
     rwa [add_zero] at h1
   have hB_t : Filter.Tendsto (fun n : ℕ => (B + 1 / ((n : ℝ) + 1)) ^ (1 / q)) Filter.atTop
       (nhds (B ^ (1 / q))) := by
     have h1 : Filter.Tendsto (fun n : ℕ => (B + 1 / ((n : ℝ) + 1)) ^ (1 / q)) Filter.atTop
         (nhds ((B + 0) ^ (1 / q))) :=
       ((tendsto_const_nhds (x := B)).add h0).rpow_const (p := 1 / q) (Or.inr (by positivity))
     rwa [add_zero] at h1
   exact hA_t.mul hB_t
 exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n => hε _ (by positivity))
noncomputable def L90 (M q : ℝ) : ℝ :=
 (2 / π) *
   ((M ^ (1 - q) / (2 * (q - 1)) + 1 / (2 * M ^ q)) ^ (q / 2) *
    (M ^ (1 - q) / (q - 1)) ^ (1 - q / 2))
lemma L91 {M R q : ℝ} (hM : 0 < M) (hMR : M ≤ R) (hq1 : 1 < q) (hq2 : q < 2) :
   (2 / π) * ∫ u in M..R, |sin u / u| ^ q ≤ L90 M q := by
 unfold L90
 apply mlL _ (by positivity)
 have hq0 : 0 < q := by linarith
 have hq1_pos : 0 < q - 1 := by linarith
 have h2q : 1 < 2 / q := (one_lt_div hq0).mpr hq2
 have hconj : (2 / q) / (2 / q - 1) = 2 / (2 - q) := by
   field_simp [ngt hq0, show (2 : ℝ) - q ≠ 0 by linarith]
 have hint_pow : ∫ u in M..R, u ^ (-q) = (M ^ (1 - q) - R ^ (1 - q)) / (q - 1) := by
   have hderiv : ∀ u ∈ uIcc M R,
       HasDerivAt (fun x : ℝ => x ^ (1 - q) / (1 - q)) (u ^ (-q)) u := by
     intro u hu
     rw [Set.uIcc_of_le hMR] at hu
     have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
     have h1 := (hasDerivAt_rpow_const (Or.inl (ngt hu_pos)) (p := 1 - q)).div_const (1 - q)
     have hne : 1 - q ≠ 0 := by linarith
     have hexp : 1 - q - 1 = -q := by ring
     rw [hexp, mul_div_cancel_left₀ _ hne] at h1
     exact h1
   have hcont : ContinuousOn (fun u : ℝ => u ^ (-q)) (uIcc M R) := by
     rw [Set.uIcc_of_le hMR]
     exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ngt (lt_of_lt_of_le hM hu.1)))
   rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
   have hne : 1 - q ≠ 0 := by linarith
   have hne' : q - 1 ≠ 0 := by linarith
   field_simp [hne, hne']; ring
 have hpow_le : ∫ u in M..R, u ^ (-q) ≤ M ^ (1 - q) / (q - 1) := by
   rw [hint_pow]
   have hRnn : 0 ≤ R ^ (1 - q) := rpn (le_trans (llt hM) hMR) _
   exact dlR (by linarith) (llt hq1_pos)
 have hcos_ibp : |∫ u in M..R, cos (2 * u) * u ^ (-q)| ≤ M ^ (-q) := by
   have hderiv : ∀ u ∈ uIcc M R,
       HasDerivAt (fun x : ℝ => (sin (2 * x) / 2) * x ^ (-q))
         (cos (2 * u) * u ^ (-q) + (-q / 2) * (sin (2 * u) * u ^ (-q - 1))) u := by
     intro u hu
     rw [Set.uIcc_of_le hMR] at hu
     have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
     have h1 : HasDerivAt (fun x : ℝ => sin (2 * x) / 2) (cos (2 * u)) u := by
       have h0 := ((hasDerivAt_sin (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).div_const 2
       have hval : cos (2 * u) * (2 * 1) / 2 = cos (2 * u) := by ring
       rwa [hval] at h0
     have h2 := hasDerivAt_rpow_const (Or.inl (ngt hu_pos)) (p := -q)
     have hm := h1.mul h2
     have hval : cos (2 * u) * u ^ (-q) + sin (2 * u) / 2 * (-q * u ^ (-q - 1)) =
         cos (2 * u) * u ^ (-q) + (-q / 2) * (sin (2 * u) * u ^ (-q - 1)) := by ring
     rwa [hval] at hm
   have hc1 : ContinuousOn (fun u : ℝ => cos (2 * u) * u ^ (-q)) (uIcc M R) := by
     rw [Set.uIcc_of_le hMR]
     exact (by fun_prop : Continuous fun u => cos (2 * u)).continuousOn.mul
       (ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ngt (lt_of_lt_of_le hM hu.1))))
   have hc2 : ContinuousOn (fun u : ℝ => (-q / 2) * (sin (2 * u) * u ^ (-q - 1))) (uIcc M R) := by
     rw [Set.uIcc_of_le hMR]
     exact continuousOn_const.mul ((by fun_prop : Continuous fun u => sin (2 * u)).continuousOn.mul
       (ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ngt (lt_of_lt_of_le hM hu.1)))))
   have hftc := integral_eq_sub_of_hasDerivAt hderiv
     ((hc1.add hc2).intervalIntegrable)
   rw [intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
     integral_const_mul] at hftc
   have hEq : ∫ u in M..R, cos (2 * u) * u ^ (-q) =
       (sin (2 * R) / 2) * R ^ (-q) - (sin (2 * M) / 2) * M ^ (-q) +
       (q / 2) * ∫ u in M..R, sin (2 * u) * u ^ (-q - 1) := by linarith
   have hint_rem : ∫ u in M..R, u ^ (-q - 1) = (M ^ (-q) - R ^ (-q)) / q := by
     have hd' : ∀ u ∈ uIcc M R,
         HasDerivAt (fun x : ℝ => x ^ (-q) / (-q)) (u ^ (-q - 1)) u := by
       intro u hu
       rw [Set.uIcc_of_le hMR] at hu
       have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
       have h1 := (hasDerivAt_rpow_const (Or.inl (ngt hu_pos)) (p := -q)).div_const (-q)
       have hne : -q ≠ 0 := by linarith
       rwa [mul_div_cancel_left₀ _ hne] at h1
     have hcr : ContinuousOn (fun u : ℝ => u ^ (-q - 1)) (uIcc M R) := by
       rw [Set.uIcc_of_le hMR]
       exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ngt (lt_of_lt_of_le hM hu.1)))
     rw [integral_eq_sub_of_hasDerivAt hd' hcr.intervalIntegrable]
     field_simp [ngt hq0]; ring
   have hrem_abs : |∫ u in M..R, sin (2 * u) * u ^ (-q - 1)| ≤ (M ^ (-q) - R ^ (-q)) / q := by
     have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hMR
       (f := fun u => sin (2 * u) * u ^ (-q - 1))
     have hc_abs : ContinuousOn (fun u : ℝ => |sin (2 * u) * u ^ (-q - 1)|) (uIcc M R) := by
       rw [Set.uIcc_of_le hMR]
       exact ((by fun_prop : Continuous fun u => sin (2 * u)).continuousOn.mul
         (ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ngt (lt_of_lt_of_le hM hu.1))))).abs
     have hc_up : ContinuousOn (fun u : ℝ => u ^ (-q - 1)) (uIcc M R) := by
       rw [Set.uIcc_of_le hMR]
       exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ngt (lt_of_lt_of_le hM hu.1)))
     have h2 : ∫ u in M..R, |sin (2 * u) * u ^ (-q - 1)| ≤ ∫ u in M..R, u ^ (-q - 1) := by
       refine integral_mono_on hMR hc_abs.intervalIntegrable hc_up.intervalIntegrable ?_
       intro u hu
       have hu_nn : 0 ≤ u ^ (-q - 1) := rpn (le_trans (llt hM) hu.1) _
       rw [abs_mul, abs_of_nonneg hu_nn]
       calc |sin (2 * u)| * u ^ (-q - 1) ≤ 1 * u ^ (-q - 1) :=
             mlR (abs_sin_le_one _) hu_nn
         _ = u ^ (-q - 1) := one_mul _
     rw [hint_rem] at h2
     exact le_trans h1 h2
   have hRpos : 0 < R := lt_of_lt_of_le hM hMR
   have hb1 : |(sin (2 * R) / 2) * R ^ (-q)| ≤ (1 / 2) * R ^ (-q) := by
     rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
       abs_of_nonneg (rpn (llt hRpos) _)]
     have := abs_sin_le_one (2 * R)
     have : 0 ≤ R ^ (-q) := rpn (llt hRpos) _
     nlinarith
   have hb2 : |(sin (2 * M) / 2) * M ^ (-q)| ≤ (1 / 2) * M ^ (-q) := by
     rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
       abs_of_nonneg (rpn (llt hM) _)]
     have := abs_sin_le_one (2 * M)
     have : 0 ≤ M ^ (-q) := rpn (llt hM) _
     nlinarith
   rw [hEq]
   calc |(sin (2 * R) / 2) * R ^ (-q) - (sin (2 * M) / 2) * M ^ (-q) +
         (q / 2) * ∫ u in M..R, sin (2 * u) * u ^ (-q - 1)|
       ≤ |(sin (2 * R) / 2) * R ^ (-q) - (sin (2 * M) / 2) * M ^ (-q)| +
         |(q / 2) * ∫ u in M..R, sin (2 * u) * u ^ (-q - 1)| := abA _ _
     _ ≤ (|(sin (2 * R) / 2) * R ^ (-q)| + |(sin (2 * M) / 2) * M ^ (-q)|) +
         (q / 2) * |∫ u in M..R, sin (2 * u) * u ^ (-q - 1)| := by
         rw [abs_mul, abs_of_pos (by positivity : 0 < q / 2)]
         exact add_le_add (abs_sub _ _) le_rfl
     _ ≤ ((1 / 2) * R ^ (-q) + (1 / 2) * M ^ (-q)) + (q / 2) * ((M ^ (-q) - R ^ (-q)) / q) :=
         add_le_add (add_le_add hb1 hb2) (mlL hrem_abs (by positivity))
     _ = M ^ (-q) := by field_simp [ngt hq0]; ring
 have hsin2_le : ∫ u in M..R, sin u ^ 2 * u ^ (-q) ≤
     M ^ (1 - q) / (2 * (q - 1)) + 1 / (2 * M ^ q) := by
   have htrig : ∀ u : ℝ, sin u ^ 2 * u ^ (-q) =
       (1 / 2) * u ^ (-q) - (1 / 2) * (cos (2 * u) * u ^ (-q)) := by
     intro u
     have hsq : sin u ^ 2 = (1 - cos (2 * u)) / 2 := by
       have h2 := Real.cos_two_mul' u
       have h1 := cos_sq_add_sin_sq u
       linarith
     rw [hsq]; ring
   simp_rw [htrig]
   have hc1 : ContinuousOn (fun u : ℝ => (1 / 2 : ℝ) * u ^ (-q)) (uIcc M R) := by
     rw [Set.uIcc_of_le hMR]
     exact continuousOn_const.mul
       (ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ngt (lt_of_lt_of_le hM hu.1))))
   have hc2 : ContinuousOn (fun u : ℝ => (1 / 2 : ℝ) * (cos (2 * u) * u ^ (-q))) (uIcc M R) := by
     rw [Set.uIcc_of_le hMR]
     exact continuousOn_const.mul ((by fun_prop : Continuous fun u => cos (2 * u)).continuousOn.mul
       (ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ngt (lt_of_lt_of_le hM hu.1)))))
   rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
     integral_const_mul, integral_const_mul]
   have hcos_neg : -(∫ u in M..R, cos (2 * u) * u ^ (-q)) ≤ M ^ (-q) := by
     linarith [neg_abs_le (∫ u in M..R, cos (2 * u) * u ^ (-q))]
   have hMq : M ^ (-q) = 1 / M ^ q := by rw [rpow_neg (llt hM), one_div]
   rw [hMq] at hcos_neg
   have hrew_rhs : (1 / 2 : ℝ) * (M ^ (1 - q) / (q - 1)) + (1 / 2 : ℝ) * (1 / M ^ q) =
       M ^ (1 - q) / (2 * (q - 1)) + 1 / (2 * M ^ q) := by
     field_simp [ngt (rpow_pos_of_pos hM q), ngt hq1_pos]
   linarith [hpow_le]
 set f : ℝ → ℝ := fun u => (sin u ^ 2 * (max u M) ^ (-q)) ^ (q / 2)
 set g : ℝ → ℝ := fun u => ((max u M) ^ (-q)) ^ (1 - q / 2)
 have hmax_pos : ∀ u : ℝ, 0 < max u M := fun u => lt_of_lt_of_le hM (le_max_right u M)
 have hf_cont : Continuous f := by
   have hbase : Continuous (fun u : ℝ => sin u ^ 2 * (max u M) ^ (-q)) :=
     (by fun_prop : Continuous fun u : ℝ => sin u ^ 2).mul
       ((continuous_id.max continuous_const).rpow_const
         (fun u => Or.inl (ngt (hmax_pos u))))
   exact hbase.rpow_const (fun _ => Or.inr (by positivity))
 have hg_cont : Continuous g := by
   have hbase : Continuous (fun u : ℝ => (max u M) ^ (-q)) :=
     (continuous_id.max continuous_const).rpow_const (fun u => Or.inl (ngt (hmax_pos u)))
   exact hbase.rpow_const (fun _ => Or.inr (by linarith))
 have hhold := L89 h2q hMR hf_cont hg_cont
   (fun _ => rpn (mul_nonneg (sq_nonneg _) (rpn (llt (hmax_pos _)) _)) _)
   (fun _ => rpn (rpn (llt (hmax_pos _)) _) _)
 have h1p' : 1 / (2 / q) = q / 2 := by field_simp [ngt hq0]
 have hfg_eq : ∫ u in M..R, |sin u / u| ^ q = ∫ u in M..R, f u * g u := by
   refine integral_congr fun u hu => ?_
   rw [Set.uIcc_of_le hMR] at hu
   have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
   have hmax_u : max u M = u := max_eq_left hu.1
   simp only [f, g, hmax_u]
   rw [mul_rpow (sq_nonneg _) (rpn (llt hu_pos) _), mul_assoc,
     ← rpow_add (rpow_pos_of_pos hu_pos _), add_sub_cancel, rpow_one,
     ← sq_abs (sin u), ← rpow_natCast, ← rpow_mul (abn _),
     show ((2 : ℕ) : ℝ) * (q / 2) = q by push_cast; ring,
     abs_div, abs_of_pos hu_pos, div_rpow (abn _) (llt hu_pos),
     rpow_neg (llt hu_pos), div_eq_mul_inv]
 have hf_eq : ∫ u in M..R, f u ^ (2 / q) = ∫ u in M..R, sin u ^ 2 * u ^ (-q) := by
   refine integral_congr fun u hu => ?_
   rw [Set.uIcc_of_le hMR] at hu
   have hmax_u : max u M = u := max_eq_left hu.1
   simp only [f, hmax_u]
   rw [← rpow_mul (mul_nonneg (sq_nonneg _) (rpn (le_trans (llt hM) hu.1) _)),
     show (q / 2) * (2 / q) = 1 by field_simp [ngt hq0], rpow_one]
 have hg_eq : ∫ u in M..R, g u ^ ((2 / q) / (2 / q - 1)) = ∫ u in M..R, u ^ (-q) := by
   refine integral_congr fun u hu => ?_
   rw [Set.uIcc_of_le hMR] at hu
   have hmax_u : max u M = u := max_eq_left hu.1
   simp only [g, hmax_u]
   rw [hconj, ← rpow_mul (rpn (le_trans (llt hM) hu.1) _),
     show (1 - q / 2) * (2 / (2 - q)) = 1 by field_simp [show (2 : ℝ) - q ≠ 0 by linarith],
     rpow_one]
 rw [← hfg_eq, hf_eq, hg_eq, h1p'] at hhold
 have hI1_nn : 0 ≤ ∫ u in M..R, sin u ^ 2 * u ^ (-q) :=
   integral_nonneg hMR fun u hu =>
     mul_nonneg (sq_nonneg _) (rpn (le_trans (llt hM) hu.1) _)
 have hI2_nn : 0 ≤ ∫ u in M..R, u ^ (-q) :=
   integral_nonneg hMR fun u hu =>
     rpn (le_trans (llt hM) hu.1) _
 exact le_trans hhold (mul_le_mul
   (rpl hI1_nn hsin2_le (by positivity))
   (rpl hI2_nn hpow_le (by linarith))
   (rpn hI2_nn _)
   (rpn (by positivity) _))
lemma L92 {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
   (x + y) ^ α ≤ x ^ α + y ^ α - (2 - 2 ^ α) * (min x y) ^ α := by
 have hordered : ∀ a b : ℝ, 0 ≤ b → b ≤ a → (a + b) ^ α ≤ a ^ α + (2 ^ α - 1) * b ^ α := by
   intro a b hb hba
   by_cases ha0 : a = 0
   · have hb0 : b = 0 := le_antisymm (ha0 ▸ hba) hb
     subst ha0 hb0; simp [zero_rpow (ngt hα0)]
   · have ha_pos : 0 < a := lt_of_le_of_ne (le_trans hb hba) (Ne.symm ha0)
     have hab_pos : 0 < a + b := by linarith
     set u := b / (a + b)
     have hu0 : 0 ≤ u := div_nonneg hb (llt hab_pos)
     have hu_half : u ≤ 1 / 2 := by
       rw [div_le_div_iff₀ hab_pos (by norm_num)]; linarith
     have h1mu : 1 - u = a / (a + b) := by
       simp only [u]; field_simp [ngt hab_pos]; ring
     have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ α) :=
       StrictConcaveOn.concaveOn (strictConcaveOn_rpow hα0 hα1)
     have h2a_ge1 : (0 : ℝ) ≤ (2 : ℝ) ^ α - 1 := by
       have : (1 : ℝ) = (1 : ℝ) ^ α := (one_rpow α).symm
       rw [sub_nonneg, this]
       exact rpl (by norm_num) (by norm_num) (llt hα0)
     have hw1 : 0 ≤ 1 - 2 * u := by linarith
     have hw2 : 0 ≤ 2 * u := by linarith
     have hsumw : (1 - 2 * u) + 2 * u = 1 := by ring
     have hc1 := hconc.2 (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0)
       hw1 hw2 hsumw
     have hc2 := hconc.2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0)
       hw1 hw2 hsumw
     simp only [smul_eq_mul, mul_zero, zero_add, zero_rpow (ngt hα0), one_rpow] at hc1 hc2
     have harg1 : 2 * u * (1 / 2) = u := by ring
     have harg2 : (1 - 2 * u) * 1 + 2 * u * (1 / 2) = 1 - u := by ring
     rw [harg1] at hc1
     rw [harg2] at hc2
     have hhalf : (1 / 2 : ℝ) ^ α * (2 : ℝ) ^ α = 1 := by
       rw [← mul_rpow (by norm_num) (by norm_num)]
       norm_num
     have hcomb : 1 ≤ (1 - u) ^ α + ((2 : ℝ) ^ α - 1) * u ^ α := by
       have hmul := mlL hc1 h2a_ge1
       have hlin : (1 - 2 * u) * 1 + 2 * u * (1 / 2 : ℝ) ^ α +
           ((2 : ℝ) ^ α - 1) * (2 * u * (1 / 2 : ℝ) ^ α) = 1 := by
         linear_combination 2 * u * hhalf
       linarith
     have hscale := mlL hcomb (rpn (llt hab_pos) α)
     rw [mul_one, mul_add, ← mul_assoc, mul_comm ((a + b) ^ α) ((2 : ℝ) ^ α - 1), mul_assoc,
       ← mul_rpow (llt hab_pos) (by rw [h1mu]; exact div_nonneg (llt ha_pos) (llt hab_pos)),
       ← mul_rpow (llt hab_pos) hu0, h1mu,
       mul_div_cancel₀ a (ngt hab_pos), mul_div_cancel₀ b (ngt hab_pos)] at hscale
     exact hscale
 rcases le_total y x with h | h
 · rw [min_eq_right h]; linarith [hordered x y hy h]
 · rw [min_eq_left h, add_comm x y]; linarith [hordered y x hx h]
lemma L93 {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
   (x + y) ^ α ≤ x ^ α + y ^ α := by
 have h := L92 hα0 hα1 hx hy
 have h2 : (0 : ℝ) ≤ 2 - (2 : ℝ) ^ α := by
   have : (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (llt hα1)
   rw [rpow_one] at this; linarith
 have hmin : 0 ≤ (min x y) ^ α := rpn (le_min hx hy) _
 nlinarith
lemma L94 {ι : Type*} (s : Finset ι) (f : ι → ℝ) {α : ℝ}
   (hα0 : 0 < α) (hα1 : α < 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
   (∑ i ∈ s, f i) ^ α ≤ ∑ i ∈ s, (f i) ^ α := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [zero_rpow (ngt hα0)]
 | @insert a s ha ih =>
   rw [Finset.sum_insert ha, Finset.sum_insert ha]
   have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
   have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
   have h1 := L93 hα0 hα1 ha0 hs0
   have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
   linarith
lemma L95 {t : ℝ} (hst : sin t ≠ 0) :
   1 / sin t ^ 2 =
     (1 / 4 : ℝ) * (1 / sin (t / 2) ^ 2 + 1 / sin ((t + π) / 2) ^ 2) := by
 have hsin_half : sin ((t + π) / 2) = cos (t / 2) := by
   have : (t + π) / 2 = t / 2 + π / 2 := by ring
   rw [this, sin_add_pi_div_two]
 rw [hsin_half]
 have h2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by
   have := sin_two_mul (t / 2)
   have h2' : 2 * (t / 2) = t := by ring
   rwa [h2'] at this
 have hne_s : sin (t / 2) ≠ 0 := by
   intro h; rw [h, mul_zero, zero_mul] at h2; exact hst h2
 have hne_c : cos (t / 2) ≠ 0 := by
   intro h; rw [h, mul_zero] at h2; exact hst h2
 have htrig : sin (t / 2) ^ 2 + cos (t / 2) ^ 2 = 1 := sin_sq_add_cos_sq (t / 2)
 rw [h2]
 field_simp [hne_s, hne_c]
 linarith
lemma L96 (m : ℕ) : ∀ {t : ℝ}, 0 < t → t < π →
   1 / sin t ^ 2 =
     (1 / (4 : ℝ) ^ m) * ∑ j ∈ Finset.range (2 ^ m),
       1 / sin ((t + (j : ℝ) * π) / (2 : ℝ) ^ m) ^ 2 := by
 induction m with
 | zero =>
   intro t _ _
   simp
 | succ m ih =>
   intro t ht0 htpi
   have hst : sin t ≠ 0 := ngt (sin_pos_of_pos_of_lt_pi ht0 htpi)
   rw [L95 hst]
   have ht1_0 : 0 < t / 2 := by linarith
   have ht1_pi : t / 2 < π := by linarith [pi_pos]
   have ht2_0 : 0 < (t + π) / 2 := by linarith [pi_pos]
   have ht2_pi : (t + π) / 2 < π := by linarith
   rw [ih ht1_0 ht1_pi, ih ht2_0 ht2_pi]
   have hsplit : ∑ j ∈ Finset.range (2 ^ (m + 1)),
       1 / sin ((t + (j : ℝ) * π) / (2 : ℝ) ^ (m + 1)) ^ 2 =
       (∑ j ∈ Finset.range (2 ^ m),
         1 / sin ((t / 2 + (j : ℝ) * π) / (2 : ℝ) ^ m) ^ 2) +
       (∑ j ∈ Finset.range (2 ^ m),
         1 / sin (((t + π) / 2 + (j : ℝ) * π) / (2 : ℝ) ^ m) ^ 2) := by
     have hsum2 : ∀ (k : ℕ) (f : ℕ → ℝ),
         ∑ j ∈ Finset.range (2 * k), f j =
           (∑ j ∈ Finset.range k, f (2 * j)) + (∑ j ∈ Finset.range k, f (2 * j + 1)) := by
       intro k f
       induction k with
       | zero => simp
       | succ k ihk =>
         rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
           sum_range_succ, sum_range_succ, ihk,
           sum_range_succ, sum_range_succ]
         ring
     have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
     rw [hpow, hsum2]
     congr 1
     · refine sum_congr rfl fun j _ => ?_
       congr 2; push_cast; ring
     · refine sum_congr rfl fun j _ => ?_
       congr 2; push_cast; ring
   rw [hsplit]
   ring
lemma L97 (m : ℕ) (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ π / 2) :
   1 / sin t ^ 2 ≤
     (∑ k ∈ Finset.Ico (-(2 ^ (m - 1) : ℤ)) (2 ^ (m - 1) : ℤ), 1 / (t + (k : ℝ) * π) ^ 2) +
       1 / (2 : ℝ) ^ m := by
 rw [L96 m ht0 (by linarith [pi_pos])]
 set H : ℕ := 2 ^ (m - 1)
 have h2m : 2 ^ m = H + H := by
   have : m = (m - 1) + 1 := by omega
   conv_lhs => rw [this, pow_succ]
   simp only [H]; ring
 have hbound : ∀ j ∈ Finset.range (2 ^ m),
     (1 / (4 : ℝ) ^ m) * (1 / sin ((t + (j : ℝ) * π) / (2 : ℝ) ^ m) ^ 2) ≤
       1 / (t + ((if j < H then (j : ℤ) else (j : ℤ) - (2 ^ m : ℤ) : ℤ) : ℝ) * π) ^ 2 +
         1 / (4 : ℝ) ^ m := by
   intro j hj
   have hj_lt : j < 2 ^ m := mem_range.mp hj
   have h2mp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
   have hHcast : (H : ℝ) = (2 : ℝ) ^ m / 2 := by
     have : (2 : ℝ) ^ m = 2 * (H : ℝ) := by exact_mod_cast (by omega : 2 ^ m = 2 * H)
     linarith
   split_ifs with hlt
   · set v := (t + (j : ℝ) * π) / (2 : ℝ) ^ m
     have hv0 : 0 < v := div_pos (by positivity) h2mp
     have hvpi : v ≤ π / 2 := by
       rw [div_le_div_iff₀ h2mp (by norm_num)]
       have hj1 : (j : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast hlt
       nlinarith [pi_pos]
     have h1 := L77 (ngt hv0) (by rw [abs_of_pos hv0]; exact hvpi)
     have hmul := mlL h1 (by positivity : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ m)
     have hvsq : (1 / (4 : ℝ) ^ m) * (1 / v ^ 2) = 1 / (t + (j : ℝ) * π) ^ 2 := by
       simp only [v]
       have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
       rw [h4]; field_simp [ngt h2mp]
     rw [mul_add, hvsq, mul_one] at hmul
     exact hmul
   · have hlt : H ≤ j := Nat.le_of_not_lt hlt
     set v := (t + ((j : ℝ) - (2 : ℝ) ^ m) * π) / (2 : ℝ) ^ m
     have hsin_eq : sin ((t + (j : ℝ) * π) / (2 : ℝ) ^ m) ^ 2 = sin v ^ 2 := by
       have hshift : (t + (j : ℝ) * π) / (2 : ℝ) ^ m = v + π := by
         simp only [v]; field_simp [ngt h2mp]; ring
       rw [hshift, sin_add_pi, neg_sq]
     rw [hsin_eq]
     have hv_neg : v < 0 := by
       apply div_neg_of_neg_of_pos _ h2mp
       have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hj_lt
       nlinarith [pi_pos]
     have hv_ge : -(π / 2) ≤ v := by
       rw [le_div_iff₀ h2mp]
       have hjH : (H : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
       nlinarith [pi_pos]
     have h1 := L77 (ne_of_lt hv_neg)
       (by rw [abs_of_neg hv_neg]; linarith)
     have hmul := mlL h1 (by positivity : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ m)
     have hvsq : (1 / (4 : ℝ) ^ m) * (1 / v ^ 2) =
         1 / (t + (((j : ℤ) - (2 ^ m : ℤ) : ℤ) : ℝ) * π) ^ 2 := by
       simp only [v]
       have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
       rw [h4]; push_cast; field_simp [ngt h2mp]
     rw [mul_add, hvsq, mul_one] at hmul
     exact hmul
 rw [mul_sum]
 calc ∑ j ∈ Finset.range (2 ^ m),
       (1 / (4 : ℝ) ^ m) * (1 / sin ((t + (j : ℝ) * π) / (2 : ℝ) ^ m) ^ 2)
     ≤ ∑ j ∈ Finset.range (2 ^ m),
       (1 / (t + ((if j < H then (j : ℤ) else (j : ℤ) - (2 ^ m : ℤ) : ℤ) : ℝ) * π) ^ 2 +
        1 / (4 : ℝ) ^ m) := sum_le_sum hbound
   _ = (∑ j ∈ Finset.range (2 ^ m),
         1 / (t + ((if j < H then (j : ℤ) else (j : ℤ) - (2 ^ m : ℤ) : ℤ) : ℝ) * π) ^ 2) +
       (∑ _j ∈ Finset.range (2 ^ m), (1 / (4 : ℝ) ^ m)) := sum_add_distrib
   _ = (∑ k ∈ Finset.Ico (-(2 ^ (m - 1) : ℤ)) (2 ^ (m - 1) : ℤ), 1 / (t + (k : ℝ) * π) ^ 2) +
       1 / (2 : ℝ) ^ m := by
       have hHint : (H : ℤ) = (2 ^ (m - 1) : ℤ) := by simp [H]
       have h2mint : (2 ^ m : ℤ) = 2 * (H : ℤ) := by exact_mod_cast (by omega : 2 ^ m = 2 * H)
       congr 1
       · refine Finset.sum_nbij (fun j => if j < H then (j : ℤ) else (j : ℤ) - (2 ^ m : ℤ))
           ?_ ?_ ?_ (fun _ _ => rfl)
         · intro j hj
           have hj_lt : j < 2 ^ m := mem_range.mp hj
           rw [Finset.mem_Ico]
           split_ifs with hlt <;> omega
         · intro j₁ hj₁ j₂ hj₂ heq
           have h1 : j₁ < 2 ^ m := mem_range.mp (Finset.mem_coe.mp hj₁)
           have h2 : j₂ < 2 ^ m := mem_range.mp (Finset.mem_coe.mp hj₂)
           dsimp only at heq
           split_ifs at heq <;> omega
         · intro k hk
           rw [Finset.mem_coe, Finset.mem_Ico] at hk
           by_cases hk0 : 0 ≤ k
           · refine ⟨k.toNat, Finset.mem_coe.mpr (mem_range.mpr (by omega)), ?_⟩
             dsimp only
             rw [if_pos (by omega)]; omega
           · refine ⟨(k + (2 ^ m : ℤ)).toNat, Finset.mem_coe.mpr (mem_range.mpr (by omega)), ?_⟩
             dsimp only
             rw [if_neg (by omega)]; omega
       · rw [sum_const, card_range, nsmul_eq_mul]
         have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
         rw [h4]; push_cast; field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
lemma L98 {N : ℕ} (hN : 1 ≤ N) {t₀ q : ℝ}
   (ht0 : 0 ≤ t₀) (htpi : t₀ ≤ π / 2) (_hq0 : 0 < q) (k : ℤ) (hk : k ≠ 0 ∨ 0 < t₀) :
   ∫ t in t₀..(π / 2), |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q =
     (N : ℝ) ^ (q - 1) *
       if 0 ≤ k then
         ∫ u in ((N : ℝ) * (t₀ + (k : ℝ) * π))..((N : ℝ) * (π / 2 + (k : ℝ) * π)),
           |sin u / u| ^ q
       else
         ∫ u in ((N : ℝ) * (-(k : ℝ) * π - π / 2))..((N : ℝ) * (-(k : ℝ) * π - t₀)),
           |sin u / u| ^ q := by
 have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
 have hsin_shift : ∀ t : ℝ, |sin ((N : ℝ) * (t + (k : ℝ) * π))| = |sin ((N : ℝ) * t)| := by
   intro t
   have : (N : ℝ) * (t + (k : ℝ) * π) = (N : ℝ) * t + (((N : ℤ) * k : ℤ) : ℝ) * π := by
     push_cast; ring
   rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
 split_ifs with hk0
 ·
   have hfun : ∀ t ∈ uIcc t₀ (π / 2),
       |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q =
         (N : ℝ) ^ q * |sin ((N : ℝ) * (t + (k : ℝ) * π)) /
           ((N : ℝ) * (t + (k : ℝ) * π))| ^ q := by
     intro t ht
     rw [Set.uIcc_of_le htpi] at ht
     have hpos : 0 < t + (k : ℝ) * π := by
       rcases hk with hkne | ht0p
       · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
         nlinarith [ht.1, pi_pos]
       · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
         nlinarith [ht.1, pi_pos]
     rw [abs_div, hsin_shift t, div_rpow (abn _) (abn _),
       abs_mul, abs_of_pos hNp, mul_rpow (llt hNp) (abn _),
       abs_of_pos hpos]
     have hNq : (N : ℝ) ^ q ≠ 0 := ngt (rpow_pos_of_pos hNp q)
     field_simp [hNq]
   rw [integral_congr hfun, integral_const_mul]
   have hsub := integral_comp_add_right
     (f := fun x => |sin ((N : ℝ) * x) / ((N : ℝ) * x)| ^ q)
     ((k : ℝ) * π) (a := t₀) (b := π / 2)
   have hsub2 := integral_comp_mul_left
     (f := fun u => |sin u / u| ^ q)
     (a := t₀ + (k : ℝ) * π) (b := π / 2 + (k : ℝ) * π) (c := (N : ℝ))
     (ngt hNp)
   rw [hsub, hsub2, smul_eq_mul, ← mul_assoc]
   congr 1
   rw [← rpow_neg_one (N : ℝ), ← rpow_add hNp, sub_eq_add_neg]
 ·
   have hkle : k ≤ -1 := by omega
   have hk_neg : (1 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -k by omega)
   have hfun : ∀ t ∈ uIcc t₀ (π / 2),
       |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q =
         (N : ℝ) ^ q * |sin ((N : ℝ) * (-(k : ℝ) * π - t)) /
           ((N : ℝ) * (-(k : ℝ) * π - t))| ^ q := by
     intro t ht
     rw [Set.uIcc_of_le htpi] at ht
     have hpos : 0 < -(k : ℝ) * π - t := by nlinarith [ht.2, pi_pos]
     have hsin_neg : |sin ((N : ℝ) * (-(k : ℝ) * π - t))| = |sin ((N : ℝ) * t)| := by
       have : (N : ℝ) * (-(k : ℝ) * π - t) = -((N : ℝ) * (t + (k : ℝ) * π)) := by ring
       rw [this, sin_neg, abs_neg, hsin_shift t]
     have habs_neg : |t + (k : ℝ) * π| = -(k : ℝ) * π - t := by
       rw [abs_of_neg (by linarith)]; ring
     rw [abs_div, hsin_neg, div_rpow (abn _) (abn _),
       abs_mul, abs_of_pos hNp, mul_rpow (llt hNp) (abn _),
       abs_of_pos hpos, habs_neg]
     have hNq : (N : ℝ) ^ q ≠ 0 := ngt (rpow_pos_of_pos hNp q)
     field_simp [hNq]
   rw [integral_congr hfun, integral_const_mul]
   have hsub := intervalIntegral.integral_comp_sub_left
     (f := fun x => |sin ((N : ℝ) * x) / ((N : ℝ) * x)| ^ q)
     (a := t₀) (b := π / 2) (-(k : ℝ) * π)
   have hsub2 := integral_comp_mul_left
     (f := fun u => |sin u / u| ^ q)
     (a := -(k : ℝ) * π - π / 2) (b := -(k : ℝ) * π - t₀) (c := (N : ℝ))
     (ngt hNp)
   rw [hsub, hsub2, smul_eq_mul, ← mul_assoc]
   congr 1
   rw [← rpow_neg_one (N : ℝ), ← rpow_add hNp, sub_eq_add_neg]
lemma L99 {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
   (n : ℕ) (a b : ℕ → ℝ) (L R : ℝ)
   (hstep : ∀ j < n, a j ≤ b j)
   (hord : ∀ j, j + 1 < n → b j ≤ a (j + 1))
   (hL : n = 0 → L ≤ R)
   (hL' : 0 < n → L ≤ a 0)
   (hR' : 0 < n → b (n - 1) ≤ R) :
   ∑ j ∈ Finset.range n, ∫ x in a j..b j, f x ≤ ∫ x in L..R, f x := by
 induction n generalizing R with
 | zero =>
   simp only [Finset.range_zero, Finset.sum_empty]
   exact integral_nonneg (hL rfl) (fun x _ => hf0 x)
 | succ m ih =>
   rw [sum_range_succ]
   by_cases hm : m = 0
   · subst hm
     simp only [Finset.range_zero, Finset.sum_empty, zero_add]
     have hLa : L ≤ a 0 := hL' (by omega)
     have hab : a 0 ≤ b 0 := hstep 0 (by omega)
     have hbR : b 0 ≤ R := hR' (by omega)
     have h1 : ∫ x in L..R, f x =
         (∫ x in L..a 0, f x) + (∫ x in a 0..b 0, f x) + (∫ x in b 0..R, f x) := by
       rw [integral_add_adjacent_intervals
             (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
           integral_add_adjacent_intervals
             (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
     have hnn1 : 0 ≤ ∫ x in L..a 0, f x := integral_nonneg hLa (fun x _ => hf0 x)
     have hnn3 : 0 ≤ ∫ x in b 0..R, f x := integral_nonneg hbR (fun x _ => hf0 x)
     linarith
   · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
     have hbm : b (m - 1) ≤ a m := by
       have := hord (m - 1) (by omega)
       have heq : m - 1 + 1 = m := by omega
       rwa [heq] at this
     have ham_bm : a m ≤ b m := hstep m (by omega)
     have hbm_R : b m ≤ R := hR' (by omega)
     have hIH := ih (a m) (fun j hj => hstep j (by omega))
       (fun j hj => hord j (by omega))
       (fun h => absurd h hm)
       (fun _ => hL' (by omega))
       (fun _ => hbm)
     have hsplit : ∫ x in L..R, f x =
         (∫ x in L..a m, f x) + (∫ x in a m..b m, f x) + (∫ x in b m..R, f x) := by
       rw [integral_add_adjacent_intervals
             (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
           integral_add_adjacent_intervals
             (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
     have hnn3 : 0 ≤ ∫ x in b m..R, f x := integral_nonneg hbm_R (fun x _ => hf0 x)
     linarith
lemma L100 {N : ℕ} (hN : 1 ≤ N) (H : ℕ) (hH : 1 ≤ H)
   {t₀ q : ℝ} (ht0 : 0 ≤ t₀) (htpi : t₀ ≤ π / 2) (hq0 : 0 < q) (ht_pos : 0 < t₀) :
   ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
     ∫ t in t₀..(π / 2), |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q ≤
   (N : ℝ) ^ (q - 1) * ∫ u in ((N : ℝ) * t₀)..((N : ℝ) * ((H : ℝ) * π)), |L80 u| ^ q := by
 have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
 let a : ℕ → ℝ := fun j =>
   if j % 2 = 0 then (N : ℝ) * (((j / 2 : ℕ) : ℝ) * π + t₀)
   else (N : ℝ) * (((j / 2 + 1 : ℕ) : ℝ) * π - π / 2)
 let b : ℕ → ℝ := fun j =>
   if j % 2 = 0 then (N : ℝ) * (((j / 2 : ℕ) : ℝ) * π + π / 2)
   else (N : ℝ) * (((j / 2 + 1 : ℕ) : ℝ) * π - t₀)
 have hf_cont : Continuous (fun u : ℝ => |L80 u| ^ q) :=
   L81.abs.rpow_const (fun _ => Or.inr (llt hq0))
 have hsum_eq : ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
     ∫ t in t₀..(π / 2), |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q =
     (N : ℝ) ^ (q - 1) * ∑ j ∈ Finset.range (2 * H), ∫ u in a j..b j, |L80 u| ^ q := by
   rw [mul_sum]
   refine Finset.sum_nbij (fun k => if 0 ≤ k then 2 * k.toNat else 2 * ((-k).toNat - 1) + 1)
     ?_ ?_ ?_ ?_
   · intro k hk
     rw [Finset.mem_Ico] at hk; rw [mem_range]
     split_ifs <;> omega
   · intro k₁ hk₁ k₂ hk₂ heq
     rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at heq
     split_ifs at heq <;> omega
   · intro j hj
     rw [Finset.mem_coe, mem_range] at hj
     by_cases hev : j % 2 = 0
     · refine ⟨(j / 2 : ℤ), Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), ?_⟩
       dsimp only; rw [if_pos (by omega)]; omega
     · refine ⟨-((j / 2 + 1 : ℕ) : ℤ), Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), ?_⟩
       dsimp only; rw [if_neg (by omega)]; omega
   · intro k hk
     rw [Finset.mem_Ico] at hk
     rw [L98 hN ht0 htpi hq0 k (Or.inr ht_pos)]
     congr 1
     by_cases hk0 : 0 ≤ k
     · rw [if_pos hk0, if_pos hk0]
       set j := 2 * k.toNat
       have hjmod : j % 2 = 0 := by omega
       have hjdiv : j / 2 = k.toNat := by omega
       have hkcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
         have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
         exact_mod_cast this
       simp only [a, b, hjmod, if_true, hjdiv, hkcast]
       have ha_eq : (N : ℝ) * (t₀ + (k : ℝ) * π) = (N : ℝ) * ((k : ℝ) * π + t₀) := by ring
       have hb_eq : (N : ℝ) * (π / 2 + (k : ℝ) * π) =
           (N : ℝ) * ((k : ℝ) * π + π / 2) := by ring
       rw [ha_eq, hb_eq]
       refine integral_congr fun u hu => ?_
       have hle_ab : (N : ℝ) * ((k : ℝ) * π + t₀) ≤ (N : ℝ) * ((k : ℝ) * π + π / 2) :=
         mlL (by linarith) (llt hNp)
       rw [Set.uIcc_of_le hle_ab] at hu
       have hu0 : 0 < u := by
         have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
         have hpos_l : 0 < (N : ℝ) * ((k : ℝ) * π + t₀) :=
           mul_pos hNp (by linarith [mul_nonneg hkr (llt pi_pos)])
         linarith [hu.1]
       unfold L80; rw [if_neg (ngt hu0)]
     · rw [if_neg hk0, if_neg hk0]
       set j := 2 * ((-k).toNat - 1) + 1
       have hjmod : j % 2 ≠ 0 := by omega
       have hjdiv : j / 2 + 1 = (-k).toNat := by omega
       have hkcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
         have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
         exact_mod_cast this
       simp only [a, b, hjmod, if_false, hjdiv, hkcast]
       refine integral_congr fun u hu => ?_
       have hle_ab : (N : ℝ) * (-(k : ℝ) * π - π / 2) ≤ (N : ℝ) * (-(k : ℝ) * π - t₀) :=
         mlL (by linarith) (llt hNp)
       rw [Set.uIcc_of_le hle_ab] at hu
       have hu0 : 0 < u := by
         have hkr : (1 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -k by omega)
         have hpos_l : 0 < (N : ℝ) * (-(k : ℝ) * π - π / 2) :=
           mul_pos hNp (by nlinarith [pi_pos])
         linarith [hu.1]
       unfold L80; rw [if_neg (ngt hu0)]
 rw [hsum_eq]
 apply mlL _ (rpn (llt hNp) _)
 refine L99 hf_cont (fun _ => rpn (abn _) _)
   (2 * H) a b ((N : ℝ) * t₀) ((N : ℝ) * ((H : ℝ) * π)) ?_ ?_ ?_ ?_ ?_
 · intro j _
   simp only [a, b]
   split_ifs <;> exact mlL (by linarith) (llt hNp)
 · intro j _
   simp only [a, b]
   by_cases hev : j % 2 = 0
   · have hodd : (j + 1) % 2 ≠ 0 := by omega
     have hdiv : (j + 1) / 2 = j / 2 := by omega
     rw [if_pos hev, if_neg hodd, hdiv]
     apply mlL _ (llt hNp)
     push_cast; linarith
   · have hev' : (j + 1) % 2 = 0 := by omega
     have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
     rw [if_neg hev, if_pos hev', hdiv]
     apply mlL _ (llt hNp)
     push_cast; linarith
 · intro h; omega
 · intro _
   simp only [a]
   apply mlL _ (llt hNp)
   simp
 · intro _
   have hodd : (2 * H - 1) % 2 ≠ 0 := by omega
   have hdiv : (2 * H - 1) / 2 + 1 = H := by omega
   simp only [b, hodd, if_false, hdiv]
   exact mlL (by linarith) (llt hNp)
lemma L101 {d : ℕ} {M q : ℝ} (hM : 0 < M) (hMN : M / ((d : ℝ) + 1) ≤ π / 2)
   (hq1 : 1 < q) (hq2 : q < 2) :
   (2 / π) * ∫ t in (M / ((d : ℝ) + 1))..(π / 2), |Dreal d t| ^ q ≤
     ((d : ℝ) + 1) ^ (q - 1) * L90 M q := by
 set N : ℕ := d + 1
 have hN1 : 1 ≤ N := by omega
 have hNcast : (N : ℝ) = (d : ℝ) + 1 := by simp only [N]; push_cast; rfl
 rw [← hNcast] at hMN ⊢
 set t₀ : ℝ := M / (N : ℝ)
 have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
 have ht0_pos : 0 < t₀ := div_pos hM hNp
 have hq0 : 0 < q := by linarith
 have hα0 : 0 < q / 2 := by linarith
 have hα1 : q / 2 < 1 := by linarith
 have hbound_m : ∀ m : ℕ, 1 ≤ m →
     (2 / π) * ∫ t in t₀..(π / 2), |Dreal d t| ^ q ≤
       (N : ℝ) ^ (q - 1) * L90 M q + (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
   intro m hm
   set H : ℕ := 2 ^ (m - 1)
   have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
   have hHcast_int : (H : ℤ) = (2 ^ (m - 1) : ℤ) := by simp [H]
   have hpt : ∀ t ∈ Icc t₀ (π / 2),
       |Dreal d t| ^ q ≤
         (∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
           |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q) +
         (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
     intro t ht
     have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht.1
     have hst_pos : 0 < sin t := sin_pos_of_pos_of_lt_pi ht_pos (by linarith [ht.2, pi_pos])
     rw [L45 (ngt hst_pos), ← hNcast, abs_div, abs_of_pos hst_pos,
       div_rpow (abn _) (llt hst_pos)]
     have hherg := L97 m hm ht_pos ht.2
     rw [← hHcast_int] at hherg
     have hinvq : (1 / sin t) ^ q = (1 / sin t ^ 2) ^ (q / 2) := by
       rw [L65 (llt hst_pos), L65 (sq_nonneg _),
         ← rpow_natCast (sin t) 2, ← rpow_mul (llt hst_pos)]
       congr 2; push_cast; ring
     have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), 1 / (t + (k : ℝ) * π) ^ 2 :=
       Finset.sum_nonneg fun k _ => by positivity
     have hrpow_le : (1 / sin t) ^ q ≤
         (∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), 1 / |t + (k : ℝ) * π| ^ q) +
         (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
       rw [hinvq]
       calc (1 / sin t ^ 2) ^ (q / 2)
           ≤ ((∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), 1 / (t + (k : ℝ) * π) ^ 2) +
               1 / (2 : ℝ) ^ m) ^ (q / 2) :=
             rpl (by positivity) hherg (llt hα0)
         _ ≤ (∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), 1 / (t + (k : ℝ) * π) ^ 2) ^ (q / 2) +
             (1 / (2 : ℝ) ^ m) ^ (q / 2) :=
             L93 hα0 hα1 hsum_nn (by positivity)
         _ ≤ (∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), (1 / (t + (k : ℝ) * π) ^ 2) ^ (q / 2)) +
             (1 / (2 : ℝ) ^ m) ^ (q / 2) :=
             add_le_add (L94 _ _ hα0 hα1 (fun _ _ => by positivity)) le_rfl
         _ = (∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), 1 / |t + (k : ℝ) * π| ^ q) +
             (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
             congr 1
             refine sum_congr rfl fun k _ => ?_
             rw [← sq_abs (t + (k : ℝ) * π), L65 (sq_nonneg _),
               ← rpow_natCast, ← rpow_mul (abn _)]
             congr 2; push_cast; ring
     have hmul := mlL hrpow_le (rpn (abn (sin ((N : ℝ) * t))) q)
     have hsinq_le1 : |sin ((N : ℝ) * t)| ^ q ≤ 1 := by
       calc |sin ((N : ℝ) * t)| ^ q ≤ 1 ^ q :=
             rpl (abn _) (abs_sin_le_one _) (llt hq0)
         _ = 1 := one_rpow q
     have hlhs : |sin ((N : ℝ) * t)| ^ q / sin t ^ q =
         |sin ((N : ℝ) * t)| ^ q * (1 / sin t) ^ q := by
       rw [L65 (llt hst_pos), mul_one_div]
     rw [hlhs]
     rw [mul_add, mul_sum] at hmul
     have hrew : ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
         |sin ((N : ℝ) * t)| ^ q * (1 / |t + (k : ℝ) * π| ^ q) =
         ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
           |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q := by
       refine sum_congr rfl fun k _ => by ring
     rw [hrew] at hmul
     nlinarith [rpn (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m) (q / 2)]
   have hc_k : ∀ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
       ContinuousOn (fun t : ℝ => |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q)
         (uIcc t₀ (π / 2)) := by
     intro k _
     rw [Set.uIcc_of_le hMN]
     refine ContinuousOn.div ((by fun_prop : Continuous fun t => |sin ((N : ℝ) * t)|).continuousOn.rpow_const
       (fun _ _ => Or.inr (llt hq0)))
       ((by fun_prop : Continuous fun t => |t + (k : ℝ) * π|).continuousOn.rpow_const
       (fun _ _ => Or.inr (llt hq0))) ?_
     intro t ht
     have hne : t + (k : ℝ) * π ≠ 0 := by
       have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht.1
       by_cases hk0 : 0 ≤ k
       · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
         linarith [mul_nonneg hkr (llt pi_pos)]
       · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
         nlinarith [ht.2, pi_pos]
     exact ngt (rpow_pos_of_pos (abs_pos.mpr hne) q)
   have hsum_int : IntervalIntegrable
       (fun t => ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
         |sin ((N : ℝ) * t)| ^ q / |t + (k : ℝ) * π| ^ q) volume t₀ (π / 2) :=
     (continuousOn_finsetSum _ hc_k).intervalIntegrable
   have hD_int : IntervalIntegrable (fun t => |Dreal d t| ^ q) volume t₀ (π / 2) :=
     ((L42 d).abs.rpow_const (fun _ => Or.inr (llt hq0))).intervalIntegrable _ _
   have hint_le := integral_mono_on hMN hD_int
     (hsum_int.add (continuous_const.intervalIntegrable _ _)) hpt
   rw [intervalIntegral.integral_add hsum_int (continuous_const.intervalIntegrable _ _),
     integral_finsetSum (fun k hk => (hc_k k hk).intervalIntegrable),
     integral_const, smul_eq_mul] at hint_le
   have hherg_sum := L100 hN1 H hH1 (llt ht0_pos) hMN hq0 ht0_pos
   have hNt0 : (N : ℝ) * t₀ = M := mul_div_cancel₀ M (ngt hNp)
   rw [hNt0] at hherg_sum
   have hMR : M ≤ (N : ℝ) * ((H : ℝ) * π) := by
     have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
     have : M ≤ (N : ℝ) * (π / 2) := (div_le_iff₀ hNp).mp hMN |> fun h => by linarith
     nlinarith [pi_pos]
   have hsinc_eq : ∫ u in M..((N : ℝ) * ((H : ℝ) * π)), |L80 u| ^ q =
       ∫ u in M..((N : ℝ) * ((H : ℝ) * π)), |sin u / u| ^ q := by
     refine integral_congr fun u hu => ?_
     rw [Set.uIcc_of_le hMR] at hu
     unfold L80; rw [if_neg (ngt (lt_of_lt_of_le hM hu.1))]
   have htail := L91 hM hMR hq1 hq2
   have hconst_le : (2 / π) * ((π / 2 - t₀) * (1 / (2 : ℝ) ^ m) ^ (q / 2)) ≤
       (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
     have hfac : (2 / π) * (π / 2 - t₀) ≤ 1 := by
       have hpi : π ≠ 0 := Real.pi_ne_zero
       have : (2 / π) * (π / 2 - t₀) = 1 - (2 / π) * t₀ := by
         field_simp [hpi]
       rw [this]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / π) (llt ht0_pos)]
     nlinarith [rpn (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m) (q / 2)]
   calc (2 / π) * (∫ t in t₀..(π / 2), |Dreal d t| ^ q)
       ≤ (2 / π) * ((N : ℝ) ^ (q - 1) * (∫ u in M..((N : ℝ) * ((H : ℝ) * π)), |L80 u| ^ q) +
           (π / 2 - t₀) * (1 / (2 : ℝ) ^ m) ^ (q / 2)) :=
         mlL (le_trans hint_le (add_le_add hherg_sum le_rfl)) (by positivity)
     _ = (N : ℝ) ^ (q - 1) * ((2 / π) * ∫ u in M..((N : ℝ) * ((H : ℝ) * π)), |sin u / u| ^ q) +
         (2 / π) * ((π / 2 - t₀) * (1 / (2 : ℝ) ^ m) ^ (q / 2)) := by
         rw [hsinc_eq]; ring
     _ ≤ (N : ℝ) ^ (q - 1) * L90 M q + (1 / (2 : ℝ) ^ m) ^ (q / 2) :=
         add_le_add (mlL htail (rpn (llt hNp) _)) hconst_le
 have htend : Filter.Tendsto (fun m : ℕ => (N : ℝ) ^ (q - 1) * L90 M q +
     (1 / (2 : ℝ) ^ (m + 1)) ^ (q / 2)) Filter.atTop (nhds ((N : ℝ) ^ (q - 1) * L90 M q)) := by
   have h1 : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) Filter.atTop (nhds 0) :=
     (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
       (Filter.tendsto_add_atTop_nat 1)
   have h2 : Filter.Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ (m + 1)) ^ (q / 2)) Filter.atTop (nhds 0) := by
     have heq : (fun m : ℕ => (1 / (2 : ℝ) ^ (m + 1)) ^ (q / 2)) =
         (fun m : ℕ => ((1 / 2 : ℝ) ^ (m + 1)) ^ (q / 2)) := by ext m; rw [one_div_pow]
     rw [heq]
     simpa [zero_rpow (ngt hα0)] using h1.rpow_const (p := q / 2) (Or.inr (llt hα0))
   simpa using tendsto_const_nhds.add h2
 exact ge_of_tendsto htend (Filter.Eventually.of_forall fun m => hbound_m (m + 1) (by omega))
lemma L102 (Nnat : ℕ) (hN1 : 1 ≤ Nnat) {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
   (1 / 2 : ℝ) ≤ (2 / π) * ∫ t in (0 : ℝ)..(π / 2), |sin ((Nnat : ℝ) * t)| ^ q := by
 set N : ℝ := (Nnat : ℝ)
 have hNp : 0 < N := Nat.cast_pos.mpr (by omega)
 have hsin2_exact : (2 / π) * ∫ t in (0 : ℝ)..(π / 2), sin (N * t) ^ 2 = 1 / 2 := by
   have htrig : ∀ t : ℝ, sin (N * t) ^ 2 = (1 / 2 : ℝ) - (1 / 2 : ℝ) * cos (2 * N * t) := by
     intro t
     have h2 := Real.cos_two_mul' (N * t)
     have h1 := cos_sq_add_sin_sq (N * t)
     have : 2 * (N * t) = 2 * N * t := by ring
     rw [this] at h2; linarith
   simp_rw [htrig]
   rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
         ((by fun_prop : Continuous fun t => (1 / 2 : ℝ) * cos (2 * N * t)).intervalIntegrable _ _),
       integral_const, smul_eq_mul, integral_const_mul]
   have hcos_zero : ∫ t in (0 : ℝ)..(π / 2), cos (2 * N * t) = 0 := by
     have hd : ∀ t ∈ uIcc (0 : ℝ) (π / 2),
         HasDerivAt (fun x => sin (2 * N * x) / (2 * N)) (cos (2 * N * t)) t := by
       intro t _
       have h1 := ((hasDerivAt_sin (2 * N * t)).comp t ((hasDerivAt_id t).const_mul (2 * N))).div_const (2 * N)
       have hne : 2 * N ≠ 0 := by positivity
       have hval : cos (2 * N * t) * (2 * N * 1) / (2 * N) = cos (2 * N * t) := by
         field_simp [hne]
       rwa [hval] at h1
     rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
     have hpi : 2 * N * (π / 2) = (Nnat : ℝ) * π := by simp only [N]; ring
     rw [hpi, sin_nat_mul_pi, mul_zero, sin_zero]; ring
   rw [hcos_zero]
   have hpi : π ≠ 0 := Real.pi_ne_zero
   field_simp [hpi]; ring
 rw [← hsin2_exact]
 apply mlL _ (by positivity)
 have hS_cont : Continuous (fun t => |sin (N * t)| ^ q) :=
   (by fun_prop : Continuous fun t => |sin (N * t)|).rpow_const (fun _ => Or.inr (llt hq0))
 refine integral_mono_on (by positivity)
   ((by fun_prop : Continuous fun t => sin (N * t) ^ 2).intervalIntegrable _ _)
   (hS_cont.intervalIntegrable _ _) ?_
 intro t _
 have ha1 : |sin (N * t)| ≤ 1 := abs_sin_le_one _
 rw [← sq_abs (sin (N * t)), ← rpow_natCast]
 by_cases h0 : |sin (N * t)| = 0
 · rw [h0, zero_rpow (by norm_num), zero_rpow (ngt hq0)]
 · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (abn _) (Ne.symm h0)) ha1 (by push_cast; linarith)
lemma L103 (d : ℕ) {M q ε : ℝ} (hM : 0 < M) (hq1 : 1 < q) (hq2 : q < 2)
   (hε0 : 0 < ε) (hεpi : ε ≤ π / 4) (m : ℕ) (hm : 1 ≤ m)
   (hM_le : M ≤ ((d : ℝ) + 1) * ((2 ^ (m - 1) : ℕ) : ℝ) * π) :
   let N : ℝ := (d : ℝ) + 1
   let gapC : ℝ := (2 - (2 : ℝ) ^ (q / 2)) * (1 / 3 : ℝ) ^ (q / 2)
   (2 / π) * ∫ t in ε..(π / 2), |Dreal d t| ^ q ≤
     N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + L90 M q) -
       gapC * ((2 / π) * ∫ t in ε..(π / 2), |sin (N * t)| ^ q) +
       (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
 intro N gapC
 set Nnat : ℕ := d + 1
 have hN1 : 1 ≤ Nnat := by omega
 have hNcast : (Nnat : ℝ) = N := by simp only [Nnat, N]; push_cast; rfl
 have hNp : 0 < N := by positivity
 have hq0 : 0 < q := by linarith
 have hα0 : 0 < q / 2 := by linarith
 have hα1 : q / 2 < 1 := by linarith
 set H : ℕ := 2 ^ (m - 1)
 have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
 have hHcast_int : (H : ℤ) = (2 ^ (m - 1) : ℤ) := by simp [H]
 have hε_le : ε ≤ π / 2 := by linarith [pi_pos]
 have hpt : ∀ t ∈ Icc ε (π / 2),
     |Dreal d t| ^ q ≤
       (∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
         |sin (N * t)| ^ q / |t + (k : ℝ) * π| ^ q) -
       gapC * |sin (N * t)| ^ q + (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
   intro t ht
   have ht_pos : 0 < t := lt_of_lt_of_le hε0 ht.1
   have hst_pos : 0 < sin t := sin_pos_of_pos_of_lt_pi ht_pos (by linarith [ht.2, pi_pos])
   rw [L45 (ngt hst_pos), abs_div, abs_of_pos hst_pos,
     div_rpow (abn _) (llt hst_pos)]
   set A := 1 / t ^ 2
   set B := 1 / sin t ^ 2 - 1 / t ^ 2
   have hA_ge : (1 / 3 : ℝ) ≤ A := by
     simp only [A]
     have hpi : π < 3.2 := by linarith [pi_lt_d2]
     rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos ht_pos)]
     nlinarith [ht.2]
   have hB_ge : (1 / 3 : ℝ) ≤ B := L76 ht_pos ht.2
   have hmin_ge : (1 / 3 : ℝ) ≤ min A B := le_min hA_ge hB_ge
   have h2m_nn : (0 : ℝ) ≤ 2 - (2 : ℝ) ^ (q / 2) := by
     have : (2 : ℝ) ^ (q / 2) ≤ (2 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (llt hα1)
     rw [rpow_one] at this; linarith
   have hgap := L92 hα0 hα1 (by linarith : 0 ≤ A) (by linarith : 0 ≤ B)
   have hAB : A + B = 1 / sin t ^ 2 := by simp only [A, B]; ring
   rw [hAB] at hgap
   have hherg := L97 m hm ht_pos ht.2
   rw [← hHcast_int] at hherg
   have h0mem : (0 : ℤ) ∈ Finset.Ico (-(H : ℤ)) (H : ℤ) := by rw [Finset.mem_Ico]; omega
   have hsplit_sum : ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), 1 / (t + (k : ℝ) * π) ^ 2 =
       A + ∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, 1 / (t + (k : ℝ) * π) ^ 2 := by
     rw [← Finset.add_sum_erase _ _ h0mem]
     simp [A]
   rw [hsplit_sum] at hherg
   have hB_le : B ≤ (∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, 1 / (t + (k : ℝ) * π) ^ 2) +
       1 / (2 : ℝ) ^ m := by linarith
   have hBq_le : B ^ (q / 2) ≤
       (∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, 1 / |t + (k : ℝ) * π| ^ q) +
       (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
     have hs_nn : 0 ≤ ∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, 1 / (t + (k : ℝ) * π) ^ 2 :=
       Finset.sum_nonneg fun _ _ => by positivity
     calc B ^ (q / 2)
         ≤ ((∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, 1 / (t + (k : ℝ) * π) ^ 2) +
             1 / (2 : ℝ) ^ m) ^ (q / 2) :=
           rpl (by linarith) hB_le (llt hα0)
       _ ≤ (∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, 1 / (t + (k : ℝ) * π) ^ 2) ^ (q / 2) +
           (1 / (2 : ℝ) ^ m) ^ (q / 2) :=
           L93 hα0 hα1 hs_nn (by positivity)
       _ ≤ (∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, (1 / (t + (k : ℝ) * π) ^ 2) ^ (q / 2)) +
           (1 / (2 : ℝ) ^ m) ^ (q / 2) :=
           add_le_add (L94 _ _ hα0 hα1 (fun _ _ => by positivity)) le_rfl
       _ = (∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, 1 / |t + (k : ℝ) * π| ^ q) +
           (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
           congr 1
           refine sum_congr rfl fun k _ => ?_
           rw [← sq_abs (t + (k : ℝ) * π), L65 (sq_nonneg _),
             ← rpow_natCast, ← rpow_mul (abn _)]
           congr 2; push_cast; ring
   have hAq : A ^ (q / 2) = 1 / |t + ((0 : ℤ) : ℝ) * π| ^ q := by
     simp only [A, Int.cast_zero, zero_mul, add_zero]
     rw [← sq_abs t, L65 (sq_nonneg _), ← rpow_natCast, ← rpow_mul (abn _)]
     congr 2; push_cast; ring
   have hsum_full : A ^ (q / 2) +
       ∑ k ∈ (Finset.Ico (-(H : ℤ)) (H : ℤ)).erase 0, 1 / |t + (k : ℝ) * π| ^ q =
       ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), 1 / |t + (k : ℝ) * π| ^ q := by
     rw [hAq]
     exact Finset.add_sum_erase (Finset.Ico (-(H : ℤ)) (H : ℤ))
       (fun k : ℤ => 1 / |t + (k : ℝ) * π| ^ q) h0mem
   have hgap_le : gapC ≤ (2 - (2 : ℝ) ^ (q / 2)) * (min A B) ^ (q / 2) :=
     mlL (rpl (by norm_num) hmin_ge (llt hα0)) h2m_nn
   have hinvq : (1 / sin t) ^ q = (1 / sin t ^ 2) ^ (q / 2) := by
     rw [L65 (llt hst_pos), L65 (sq_nonneg _),
       ← rpow_natCast (sin t) 2, ← rpow_mul (llt hst_pos)]
     congr 2; push_cast; ring
   have h1sin_le : (1 / sin t) ^ q ≤
       (∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), 1 / |t + (k : ℝ) * π| ^ q) - gapC +
       (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
     rw [hinvq]; linarith
   have hmul := mlL h1sin_le (rpn (abn (sin (N * t))) q)
   have hsinq_le1 : |sin (N * t)| ^ q ≤ 1 := by
     calc |sin (N * t)| ^ q ≤ 1 ^ q :=
           rpl (abn _) (abs_sin_le_one _) (llt hq0)
       _ = 1 := one_rpow q
   have hlhs : |sin (N * t)| ^ q / sin t ^ q =
       |sin (N * t)| ^ q * (1 / sin t) ^ q := by
     rw [L65 (llt hst_pos), mul_one_div]
   rw [hlhs]
   rw [mul_add, mul_sub, mul_sum] at hmul
   have hrew : ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
       |sin (N * t)| ^ q * (1 / |t + (k : ℝ) * π| ^ q) =
       ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
         |sin (N * t)| ^ q / |t + (k : ℝ) * π| ^ q := by
     refine sum_congr rfl fun k _ => by ring
   rw [hrew] at hmul
   have herr_nn : 0 ≤ (1 / (2 : ℝ) ^ m) ^ (q / 2) := rpn (by positivity) _
   nlinarith
 have hc_k : ∀ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
     ContinuousOn (fun t : ℝ => |sin (N * t)| ^ q / |t + (k : ℝ) * π| ^ q)
       (uIcc ε (π / 2)) := by
   intro k _
   rw [Set.uIcc_of_le hε_le]
   refine ContinuousOn.div ((by fun_prop : Continuous fun t => |sin (N * t)|).continuousOn.rpow_const
     (fun _ _ => Or.inr (llt hq0)))
     ((by fun_prop : Continuous fun t => |t + (k : ℝ) * π|).continuousOn.rpow_const
     (fun _ _ => Or.inr (llt hq0))) ?_
   intro t ht
   have hne : t + (k : ℝ) * π ≠ 0 := by
     have ht_pos : 0 < t := lt_of_lt_of_le hε0 ht.1
     by_cases hk0 : 0 ≤ k
     · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
       linarith [mul_nonneg hkr (llt pi_pos)]
     · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
       nlinarith [ht.2, pi_pos]
   exact ngt (rpow_pos_of_pos (abs_pos.mpr hne) q)
 have hsum_int : IntervalIntegrable
     (fun t => ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ),
       |sin (N * t)| ^ q / |t + (k : ℝ) * π| ^ q) volume ε (π / 2) :=
   (continuousOn_finsetSum _ hc_k).intervalIntegrable
 have hgap_int : IntervalIntegrable (fun t => gapC * |sin (N * t)| ^ q) volume ε (π / 2) :=
   (continuous_const.mul ((by fun_prop : Continuous fun t => |sin (N * t)|).rpow_const
     (fun _ => Or.inr (llt hq0)))).intervalIntegrable _ _
 have hD_int : IntervalIntegrable (fun t => |Dreal d t| ^ q) volume ε (π / 2) :=
   ((L42 d).abs.rpow_const (fun _ => Or.inr (llt hq0))).intervalIntegrable _ _
 have hint_le := integral_mono_on hε_le hD_int
   ((hsum_int.sub hgap_int).add (continuous_const.intervalIntegrable _ _)) hpt
 rw [intervalIntegral.integral_add (hsum_int.sub hgap_int) (continuous_const.intervalIntegrable _ _),
   intervalIntegral.integral_sub hsum_int hgap_int,
   integral_finsetSum (fun k hk => (hc_k k hk).intervalIntegrable),
   integral_const_mul, integral_const, smul_eq_mul] at hint_le
 have hherg_sum := L100 hN1 H hH1 (llt hε0) hε_le hq0 hε0
 rw [hNcast] at hherg_sum
 have hsinc_cont : Continuous (fun u : ℝ => |L80 u| ^ q) :=
   L81.abs.rpow_const (fun _ => Or.inr (llt hq0))
 have h0_le : ∫ u in (N * ε)..(N * ((H : ℝ) * π)), |L80 u| ^ q ≤
     ∫ u in (0 : ℝ)..(N * ((H : ℝ) * π)), |L80 u| ^ q := by
   have hsp := (integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := N * ε)
     (c := N * ((H : ℝ) * π)) (hsinc_cont.intervalIntegrable _ _)
     (hsinc_cont.intervalIntegrable _ _)).symm
   have hnn : 0 ≤ ∫ u in (0 : ℝ)..(N * ε), |L80 u| ^ q :=
     integral_nonneg (by positivity) (fun _ _ => rpn (abn _) _)
   linarith
 have hMR : M ≤ N * ((H : ℝ) * π) := by
   linarith [show N * ((H : ℝ) * π) = N * (H : ℝ) * π by ring]
 have hsplit_M : ∫ u in (0 : ℝ)..(N * ((H : ℝ) * π)), |L80 u| ^ q =
     (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + ∫ u in M..(N * ((H : ℝ) * π)), |L80 u| ^ q :=
   (integral_add_adjacent_intervals
     (hsinc_cont.intervalIntegrable _ _) (hsinc_cont.intervalIntegrable _ _)).symm
 have htail_eq : ∫ u in M..(N * ((H : ℝ) * π)), |L80 u| ^ q =
     ∫ u in M..(N * ((H : ℝ) * π)), |sin u / u| ^ q := by
   refine integral_congr fun u hu => ?_
   rw [Set.uIcc_of_le hMR] at hu
   unfold L80; rw [if_neg (ngt (lt_of_lt_of_le hM hu.1))]
 have htail := L91 hM hMR hq1 hq2
 have hconst_le : (2 / π) * ((π / 2 - ε) * (1 / (2 : ℝ) ^ m) ^ (q / 2)) ≤
     (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
   have hfac : (2 / π) * (π / 2 - ε) ≤ 1 := by
     have hpi : π ≠ 0 := Real.pi_ne_zero
     have : (2 / π) * (π / 2 - ε) = 1 - (2 / π) * ε := by
       field_simp [hpi]
     rw [this]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / π) (llt hε0)]
   nlinarith [rpn (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m) (q / 2)]
 calc (2 / π) * (∫ t in ε..(π / 2), |Dreal d t| ^ q)
     ≤ (2 / π) * (N ^ (q - 1) * ((∫ u in (0 : ℝ)..M, |L80 u| ^ q) +
         (∫ u in M..(N * ((H : ℝ) * π)), |sin u / u| ^ q)) -
         gapC * (∫ t in ε..(π / 2), |sin (N * t)| ^ q) +
         (π / 2 - ε) * (1 / (2 : ℝ) ^ m) ^ (q / 2)) := by
       apply mlL _ (by positivity)
       have hstep : N ^ (q - 1) * (∫ u in (N * ε)..(N * ((H : ℝ) * π)), |L80 u| ^ q) ≤
           N ^ (q - 1) * ((∫ u in (0 : ℝ)..M, |L80 u| ^ q) +
             (∫ u in M..(N * ((H : ℝ) * π)), |sin u / u| ^ q)) := by
         rw [← htail_eq, ← hsplit_M]
         exact mlL h0_le (rpn (llt hNp) _)
       linarith [hint_le, hherg_sum]
   _ = N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) +
         (2 / π) * (∫ u in M..(N * ((H : ℝ) * π)), |sin u / u| ^ q)) -
       gapC * ((2 / π) * (∫ t in ε..(π / 2), |sin (N * t)| ^ q)) +
       (2 / π) * ((π / 2 - ε) * (1 / (2 : ℝ) ^ m) ^ (q / 2)) := by ring
   _ ≤ N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + L90 M q) -
       gapC * ((2 / π) * (∫ t in ε..(π / 2), |sin (N * t)| ^ q)) +
       (1 / (2 : ℝ) ^ m) ^ (q / 2) := by
       have h1 : N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) +
           (2 / π) * (∫ u in M..(N * ((H : ℝ) * π)), |sin u / u| ^ q)) ≤
           N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + L90 M q) :=
         mlL (add_le_add le_rfl htail) (rpn (llt hNp) _)
       linarith [hconst_le]
lemma L104 (d : ℕ) {M q : ℝ} (hM : 0 < M) (hq1 : 1 < q) (hq2 : q < 2) :
   let N : ℝ := (d : ℝ) + 1
   (2 / π) * ∫ t in (0 : ℝ)..(π / 2), |Dreal d t| ^ q ≤
     N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + L90 M q) -
       (2 - (2 : ℝ) ^ (q / 2)) / (2 * (3 : ℝ) ^ (q / 2)) := by
 intro N
 set Nnat : ℕ := d + 1
 have hN1 : 1 ≤ Nnat := by omega
 have hNcast : (Nnat : ℝ) = N := by simp only [Nnat, N]; push_cast; rfl
 have hNp : 0 < N := by positivity
 have hq0 : 0 < q := by linarith
 have hα0 : 0 < q / 2 := by linarith
 have hα1 : q / 2 < 1 := by linarith
 set gapC : ℝ := (2 - (2 : ℝ) ^ (q / 2)) * (1 / 3 : ℝ) ^ (q / 2)
 have hgapC_eq : gapC / 2 = (2 - (2 : ℝ) ^ (q / 2)) / (2 * (3 : ℝ) ^ (q / 2)) := by
   simp only [gapC, L65 (by norm_num : (0 : ℝ) ≤ 3)]; ring
 have hsinq_int : (1 / 2 : ℝ) ≤ (2 / π) * ∫ t in (0 : ℝ)..(π / 2), |sin (N * t)| ^ q := by
   rw [← hNcast]; exact L102 Nnat hN1 hq0 hq2
 have hbound_ε : ∀ ε : ℝ, 0 < ε → ε ≤ π / 4 →
     (2 / π) * ∫ t in ε..(π / 2), |Dreal d t| ^ q ≤
       N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + L90 M q) -
         gapC * ((2 / π) * ∫ t in ε..(π / 2), |sin (N * t)| ^ q) := by
   intro ε hε0 hεpi
   set RHS := N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + L90 M q) -
       gapC * ((2 / π) * ∫ t in ε..(π / 2), |sin (N * t)| ^ q)
   have htend : Filter.Tendsto (fun m : ℕ => RHS + (1 / (2 : ℝ) ^ (m + 1)) ^ (q / 2))
       Filter.atTop (nhds RHS) := by
     have h1 : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) Filter.atTop (nhds 0) :=
       (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
         (Filter.tendsto_add_atTop_nat 1)
     have h2 : Filter.Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ (m + 1)) ^ (q / 2)) Filter.atTop (nhds 0) := by
       have heq : (fun m : ℕ => (1 / (2 : ℝ) ^ (m + 1)) ^ (q / 2)) =
           (fun m : ℕ => ((1 / 2 : ℝ) ^ (m + 1)) ^ (q / 2)) := by ext m; rw [one_div_pow]
       rw [heq]
       simpa [zero_rpow (ngt hα0)] using h1.rpow_const (p := q / 2) (Or.inr (llt hα0))
     simpa using tendsto_const_nhds.add h2
   obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M / (N * π))
   have hev : ∀ᶠ m : ℕ in Filter.atTop,
       (2 / π) * ∫ t in ε..(π / 2), |Dreal d t| ^ q ≤
         RHS + (1 / (2 : ℝ) ^ (m + 1)) ^ (q / 2) := by
     rw [Filter.eventually_atTop]
     refine ⟨m₀, fun m hm => L103 d hM hq1 hq2 hε0 hεpi (m + 1) (by omega) ?_⟩
     simp only [Nat.add_sub_cancel]
     have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
     have hm_ge : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
     have h2m_gt : M / (N * π) < ((2 ^ m : ℕ) : ℝ) := by
       push_cast; linarith
     have := (div_lt_iff₀ (mul_pos hNp pi_pos)).mp h2m_gt
     linarith
   exact ge_of_tendsto htend hev
 have hLHS_cont : Continuous (fun ε : ℝ => (2 / π) * ∫ t in ε..(π / 2), |Dreal d t| ^ q) := by
   have hD_c : Continuous (fun t => |Dreal d t| ^ q) :=
     (L42 d).abs.rpow_const (fun _ => Or.inr (llt hq0))
   exact continuous_const.mul (continuous_primitive (fun a b => hD_c.intervalIntegrable a b)
     (π / 2) |> fun hc => by
       have heq : (fun ε : ℝ => ∫ t in ε..(π / 2), |Dreal d t| ^ q) =
           (fun ε : ℝ => -(∫ t in (π / 2)..ε, |Dreal d t| ^ q)) := by
         ext ε; exact integral_symm _ _
       rw [heq]; exact hc.neg)
 have hSIN_cont : Continuous (fun ε : ℝ => (2 / π) * ∫ t in ε..(π / 2), |sin (N * t)| ^ q) := by
   have hS_c : Continuous (fun t => |sin (N * t)| ^ q) :=
     (by fun_prop : Continuous fun t => |sin (N * t)|).rpow_const (fun _ => Or.inr (llt hq0))
   exact continuous_const.mul (continuous_primitive (fun a b => hS_c.intervalIntegrable a b)
     (π / 2) |> fun hc => by
       have heq : (fun ε : ℝ => ∫ t in ε..(π / 2), |sin (N * t)| ^ q) =
           (fun ε : ℝ => -(∫ t in (π / 2)..ε, |sin (N * t)| ^ q)) := by
         ext ε; exact integral_symm _ _
       rw [heq]; exact hc.neg)
 have h0_seq : Filter.Tendsto (fun n : ℕ => (π / 4) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
   have heq : (fun n : ℕ => (π / 4) / ((n : ℝ) + 1)) =
       (fun n : ℕ => (π / 4) * (1 / ((n : ℝ) + 1))) := by ext n; ring
   rw [heq]
   have h1 : Filter.Tendsto (fun n : ℕ => (π / 4) * (1 / ((n : ℝ) + 1))) Filter.atTop
       (nhds ((π / 4) * 0)) :=
     tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
   rwa [mul_zero] at h1
 have hlim_l := hLHS_cont.continuousAt.tendsto.comp h0_seq
 have hRHS_cont : Continuous (fun ε : ℝ =>
     N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + L90 M q) -
       gapC * ((2 / π) * ∫ t in ε..(π / 2), |sin (N * t)| ^ q)) :=
   continuous_const.sub (continuous_const.mul hSIN_cont)
 have hlim_r := hRHS_cont.continuousAt.tendsto.comp h0_seq
 have hfinal_0 : (2 / π) * ∫ t in (0 : ℝ)..(π / 2), |Dreal d t| ^ q ≤
     N ^ (q - 1) * ((2 / π) * (∫ u in (0 : ℝ)..M, |L80 u| ^ q) + L90 M q) -
       gapC * ((2 / π) * ∫ t in (0 : ℝ)..(π / 2), |sin (N * t)| ^ q) :=
   le_of_tendsto_of_tendsto hlim_l hlim_r (Filter.Eventually.of_forall fun n =>
     hbound_ε _ (by positivity) (div_le_self (by positivity) (by linarith)))
 have hgapC_nn : 0 ≤ gapC := by
   simp only [gapC]
   have h2 : (2 : ℝ) ^ (q / 2) ≤ (2 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (llt hα1)
   rw [rpow_one] at h2
   exact mul_nonneg (by linarith) (rpn (by norm_num) _)
 rw [← hgapC_eq]
 nlinarith [hfinal_0, hsinq_int, hgapC_nn]
noncomputable def L105 (M a q N : ℝ) : ℝ :=
 (2 / π) * (a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) *
   (M ^ (1 - 2 * q) / (2 * q - 1) + (π / 2 - 1) * N ^ (1 - 2 * q))
lemma L106 {M a q N : ℝ} (hM : 0 < M) (ha : 0 < a) (hN : 0 < N)
   (hMN : M / N ≤ 1) (hq1 : 1 < q) {K : ℝ → ℝ} (hKcont : Continuous K)
   (hKbound : ∀ t ∈ Icc (M / N) (π / 2), |K t| ≤ (a / (2 * N)) / sin t ^ 2) :
   (2 / π) * ∫ t in (M / N)..(π / 2), |K t| ^ q ≤
     N ^ (q - 1) * L105 M a q N := by
 have hq0 : 0 < q := by linarith
 have h2q1 : 0 < 2 * q - 1 := by linarith
 have h1pi : (1 : ℝ) ≤ π / 2 := by linarith [pi_gt_three]
 have hMN_pos : 0 < M / N := div_pos hM hN
 have hKpow : Continuous (fun t => |K t| ^ q) := hKcont.abs.rpow_const (fun _ => Or.inr (llt hq0))
 rw [← integral_add_adjacent_intervals (b := (1 : ℝ))
   (hKpow.intervalIntegrable _ _) (hKpow.intervalIntegrable _ _)]
 have hpart1 : ∫ t in (M / N)..(1 : ℝ), |K t| ^ q ≤
     (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) * ((M / N) ^ (1 - 2 * q) / (2 * q - 1)) := by
   have hpt : ∀ t ∈ Icc (M / N) (1 : ℝ),
       |K t| ^ q ≤ (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) * t ^ (-(2 * q)) := by
     intro t ht
     have ht0 : 0 < t := lt_of_lt_of_le hMN_pos ht.1
     have h56 : (5 / 6 : ℝ) * t ≤ sin t := L70 (llt ht0) ht.2
     have hst_pos : 0 < sin t := by linarith
     have hK_le : |K t| ≤ (a / (2 * N)) * (6 / 5 : ℝ) ^ 2 * t ^ (-2 : ℝ) := by
       have h1 := hKbound t ⟨ht.1, le_trans ht.2 h1pi⟩
       have hsin2 : ((5 / 6 : ℝ) * t) ^ 2 ≤ sin t ^ 2 := by nlinarith
       have h2 : (a / (2 * N)) / sin t ^ 2 ≤ (a / (2 * N)) / ((5 / 6 : ℝ) * t) ^ 2 :=
         dlL (by positivity) (by positivity) hsin2
       refine le_trans h1 (le_trans h2 (le_of_eq ?_))
       rw [rpow_neg (llt ht0), rpow_two]
       field_simp [ngt ht0]
     calc |K t| ^ q
         ≤ ((a / (2 * N)) * (6 / 5 : ℝ) ^ 2 * t ^ (-2 : ℝ)) ^ q :=
           rpl (abn _) hK_le (llt hq0)
       _ = (a / (2 * N)) ^ q * ((6 / 5 : ℝ) ^ 2) ^ q * (t ^ (-2 : ℝ)) ^ q := by
           rw [mul_rpow (by positivity) (rpn (llt ht0) _),
             mul_rpow (by positivity) (by positivity)]
       _ = (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) * t ^ (-(2 * q)) := by
           rw [← rpow_natCast (6 / 5 : ℝ) 2, ← rpow_mul (by norm_num),
             ← rpow_mul (llt ht0)]
           congr 2; ring
   have hc_rhs : ContinuousOn (fun t : ℝ => (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) * t ^ (-(2 * q)))
       (uIcc (M / N) 1) := by
     rw [Set.uIcc_of_le hMN]
     exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
       (fun t ht => Or.inl (ngt (lt_of_lt_of_le hMN_pos ht.1))))
   have hint1 := integral_mono_on hMN (hKpow.intervalIntegrable (μ := volume) _ _)
     hc_rhs.intervalIntegrable hpt
   rw [integral_const_mul] at hint1
   have hftc : ∫ t in (M / N)..(1 : ℝ), t ^ (-(2 * q)) =
       ((M / N) ^ (1 - 2 * q) - 1) / (2 * q - 1) := by
     have hd : ∀ t ∈ uIcc (M / N) (1 : ℝ),
         HasDerivAt (fun x => x ^ (1 - 2 * q) / (1 - 2 * q)) (t ^ (-(2 * q))) t := by
       intro t ht
       rw [Set.uIcc_of_le hMN] at ht
       have h1 := (hasDerivAt_rpow_const (Or.inl (ngt (lt_of_lt_of_le hMN_pos ht.1)))
         (p := 1 - 2 * q)).div_const (1 - 2 * q)
       have hne : 1 - 2 * q ≠ 0 := by linarith
       have hexp : 1 - 2 * q - 1 = -(2 * q) := by ring
       rwa [hexp, mul_div_cancel_left₀ _ hne] at h1
     have hct : ContinuousOn (fun t : ℝ => t ^ (-(2 * q))) (uIcc (M / N) 1) := by
       rw [Set.uIcc_of_le hMN]
       exact ContinuousOn.rpow_const continuousOn_id
         (fun t ht => Or.inl (ngt (lt_of_lt_of_le hMN_pos ht.1)))
     rw [integral_eq_sub_of_hasDerivAt hd hct.intervalIntegrable, one_rpow]
     have hne1 : 1 - 2 * q ≠ 0 := by linarith
     have hne2 : 2 * q - 1 ≠ 0 := by linarith
     field_simp [hne1, hne2]; ring
   rw [hftc] at hint1
   have hdrop : ((M / N) ^ (1 - 2 * q) - 1) / (2 * q - 1) ≤ (M / N) ^ (1 - 2 * q) / (2 * q - 1) :=
     dlR (by linarith) (llt h2q1)
   exact le_trans hint1 (mlL hdrop (by positivity))
 have hpart2 : ∫ t in (1 : ℝ)..(π / 2), |K t| ^ q ≤
     (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) * (π / 2 - 1) := by
   have hpt : ∀ t ∈ Icc (1 : ℝ) (π / 2),
       |K t| ^ q ≤ (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) := by
     intro t ht
     have h56 : (5 / 6 : ℝ) ≤ sin t := L71 ht.1 ht.2
     have h1 := hKbound t ⟨le_trans hMN ht.1, ht.2⟩
     have hsin2 : (5 / 6 : ℝ) ^ 2 ≤ sin t ^ 2 := by nlinarith
     have h2 : |K t| ≤ (a / (2 * N)) * (6 / 5 : ℝ) ^ 2 := by
       refine le_trans h1 (le_trans (dlL (by positivity) (by positivity) hsin2) (le_of_eq ?_))
       ring
     calc |K t| ^ q ≤ ((a / (2 * N)) * (6 / 5 : ℝ) ^ 2) ^ q :=
           rpl (abn _) h2 (llt hq0)
       _ = (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) := by
           rw [mul_rpow (by positivity) (by positivity),
             ← rpow_natCast (6 / 5 : ℝ) 2, ← rpow_mul (by norm_num)]
           congr 2
   have hint2 := integral_mono_on h1pi (hKpow.intervalIntegrable (μ := volume) _ _)
     (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
   rw [integral_const, smul_eq_mul, mul_comm] at hint2
   exact hint2
 unfold L105
 have hpow_fac : (a / (2 * N)) ^ q = (a / 2) ^ q * N ^ (-q) := by
   rw [show a / (2 * N) = (a / 2) / N by ring, div_rpow (by positivity) (llt hN),
     rpow_neg (llt hN), div_eq_mul_inv]
 have hMN_pow : (M / N) ^ (1 - 2 * q) = M ^ (1 - 2 * q) * N ^ (2 * q - 1) := by
   rw [div_rpow (llt hM) (llt hN), div_eq_mul_inv,
     ← rpow_neg (llt hN), show -(1 - 2 * q) = 2 * q - 1 by ring]
 have hN_mul1 : N ^ (-q) * N ^ (2 * q - 1) = N ^ (q - 1) := by
   rw [← rpow_add hN]; congr 1; ring
 have hN_mul2 : N ^ (-q) = N ^ (q - 1) * N ^ (1 - 2 * q) := by
   rw [← rpow_add hN]; congr 1; ring
 have hcomb : (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) * ((M / N) ^ (1 - 2 * q) / (2 * q - 1)) +
     (a / (2 * N)) ^ q * (6 / 5 : ℝ) ^ (2 * q) * (π / 2 - 1) =
     N ^ (q - 1) * ((a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) *
       (M ^ (1 - 2 * q) / (2 * q - 1) + (π / 2 - 1) * N ^ (1 - 2 * q))) := by
   rw [hpow_fac, hMN_pow]
   calc (a / 2) ^ q * N ^ (-q) * (6 / 5 : ℝ) ^ (2 * q) *
           (M ^ (1 - 2 * q) * N ^ (2 * q - 1) / (2 * q - 1)) +
         (a / 2) ^ q * N ^ (-q) * (6 / 5 : ℝ) ^ (2 * q) * (π / 2 - 1)
       = (a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) * (N ^ (-q) * N ^ (2 * q - 1)) *
           (M ^ (1 - 2 * q) / (2 * q - 1)) +
         (a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) * N ^ (-q) * (π / 2 - 1) := by ring
     _ = (a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) * N ^ (q - 1) * (M ^ (1 - 2 * q) / (2 * q - 1)) +
         (a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) * (N ^ (q - 1) * N ^ (1 - 2 * q)) * (π / 2 - 1) := by
         rw [hN_mul1, hN_mul2]
     _ = _ := by ring
 have htot := add_le_add hpart1 hpart2
 rw [hcomb] at htot
 calc (2 / π) * ((∫ t in (M / N)..(1 : ℝ), |K t| ^ q) + ∫ t in (1 : ℝ)..(π / 2), |K t| ^ q)
     ≤ (2 / π) * (N ^ (q - 1) * ((a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) *
         (M ^ (1 - 2 * q) / (2 * q - 1) + (π / 2 - 1) * N ^ (1 - 2 * q)))) :=
       mlL htot (by positivity)
   _ = N ^ (q - 1) * ((2 / π) * (a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) *
         (M ^ (1 - 2 * q) / (2 * q - 1) + (π / 2 - 1) * N ^ (1 - 2 * q))) := by ring
lemma L107 {N M₀ M₁ q E Ig : ℝ}
   (hN : 0 < N) (_hM0 : 0 ≤ M₀) (hM01 : M₀ ≤ M₁) (hq : 1 ≤ q) (hE : 0 ≤ E)
   {K g : ℝ → ℝ} (hK : Continuous K) (hg : Continuous g)
   (hdiff : ∀ t ∈ Icc (M₀ / N) (M₁ / N), |K t - N * g (N * t)| ≤ E)
   (hIg : (2 / π) * ∫ x in M₀..M₁, |g x| ^ q ≤ Ig) :
   (2 / π) * ∫ t in (M₀ / N)..(M₁ / N), |K t| ^ q ≤
     N ^ (q - 1) * (Ig ^ (1 / q) + (E / N) * ((2 / π) * (M₁ - M₀)) ^ (1 / q)) ^ q := by
 have hq0 : 0 < q := by linarith
 have h1q : 0 < 1 / q := div_pos one_pos hq0
 have hab : M₀ / N ≤ M₁ / N := dlR hM01 (llt hN)
 have hKeq : (fun t => |K t| ^ q) = (fun t => |N * g (N * t) + (K t - N * g (N * t))| ^ q) := by
   ext t; congr 2; ring
 have hmink := L88 hq hab
   (f := fun t => N * g (N * t)) (g := fun t => K t - N * g (N * t))
   (continuous_const.mul (hg.comp (continuous_const_mul N)))
   (hK.sub (continuous_const.mul (hg.comp (continuous_const_mul N))))
 rw [← hKeq] at hmink
 have hfirst : ∫ t in (M₀ / N)..(M₁ / N), |N * g (N * t)| ^ q =
     N ^ (q - 1) * ∫ x in M₀..M₁, |g x| ^ q := by
   have hfun : ∀ t : ℝ, |N * g (N * t)| ^ q = N ^ q * |g (N * t)| ^ q := fun t => by
     rw [abs_mul, abs_of_pos hN, mul_rpow (llt hN) (abn _)]
   simp_rw [hfun]
   rw [integral_const_mul]
   have hsub := integral_comp_mul_left (f := fun x => |g x| ^ q)
     (a := M₀ / N) (b := M₁ / N) (c := N) (ngt hN)
   rw [mul_div_cancel₀ _ (ngt hN), mul_div_cancel₀ _ (ngt hN), smul_eq_mul] at hsub
   rw [hsub, ← mul_assoc]
   congr 1
   rw [← rpow_neg_one N, ← rpow_add hN, sub_eq_add_neg]
 have hsecond : ∫ t in (M₀ / N)..(M₁ / N), |K t - N * g (N * t)| ^ q ≤
     ((M₁ - M₀) / N) * E ^ q := by
   have hc : Continuous (fun t => |K t - N * g (N * t)| ^ q) :=
     ((hK.sub (continuous_const.mul (hg.comp (continuous_const_mul N)))).abs).rpow_const
       (fun _ => Or.inr (llt hq0))
   have h1 := integral_mono_on hab (hc.intervalIntegrable (μ := volume) _ _)
     (continuous_const.intervalIntegrable (μ := volume) _ _)
     (fun t ht => rpl (abn _) (hdiff t ht) (llt hq0))
   rw [integral_const, smul_eq_mul, ← sub_div] at h1
   exact h1
 have h2pi_pos : 0 < (2 / π : ℝ) := by positivity
 have hK_nn : 0 ≤ ∫ t in (M₀ / N)..(M₁ / N), |K t| ^ q :=
   integral_nonneg hab (fun _ _ => rpn (abn _) _)
 have hIg_nn : 0 ≤ (2 / π) * ∫ x in M₀..M₁, |g x| ^ q :=
   mul_nonneg (llt h2pi_pos) (integral_nonneg hM01 (fun _ _ => rpn (abn _) _))
 have hIg_ge0 : 0 ≤ Ig := le_trans hIg_nn hIg
 have hscale : ((2 / π) * ∫ t in (M₀ / N)..(M₁ / N), |K t| ^ q) ^ (1 / q) ≤
     N ^ ((q - 1) / q) * (Ig ^ (1 / q) + (E / N) * ((2 / π) * (M₁ - M₀)) ^ (1 / q)) := by
   rw [mul_rpow (llt h2pi_pos) hK_nn]
   have h1 := mlL hmink (rpn (llt h2pi_pos) (1 / q))
   rw [mul_add, hfirst, ← mul_rpow (llt h2pi_pos) (mul_nonneg (rpn (llt hN) _)
     (integral_nonneg hM01 (fun _ _ => rpn (abn _) _)))] at h1
   have hA : ((2 / π) * (N ^ (q - 1) * ∫ x in M₀..M₁, |g x| ^ q)) ^ (1 / q) ≤
       N ^ ((q - 1) / q) * Ig ^ (1 / q) := by
     rw [show (2 / π) * (N ^ (q - 1) * ∫ x in M₀..M₁, |g x| ^ q) =
         N ^ (q - 1) * ((2 / π) * ∫ x in M₀..M₁, |g x| ^ q) by ring,
       mul_rpow (rpn (llt hN) _) hIg_nn,
       ← rpow_mul (llt hN), mul_one_div]
     exact mlL (rpl hIg_nn hIg (llt h1q))
       (rpn (llt hN) _)
   have hB : (2 / π) ^ (1 / q) * (∫ t in (M₀ / N)..(M₁ / N), |K t - N * g (N * t)| ^ q) ^ (1 / q) ≤
       N ^ ((q - 1) / q) * ((E / N) * ((2 / π) * (M₁ - M₀)) ^ (1 / q)) := by
     have h2_nn : 0 ≤ ∫ t in (M₀ / N)..(M₁ / N), |K t - N * g (N * t)| ^ q :=
       integral_nonneg hab (fun _ _ => rpn (abn _) _)
     calc (2 / π) ^ (1 / q) * (∫ t in (M₀ / N)..(M₁ / N), |K t - N * g (N * t)| ^ q) ^ (1 / q)
         ≤ (2 / π) ^ (1 / q) * (((M₁ - M₀) / N) * E ^ q) ^ (1 / q) :=
           mlL (rpl h2_nn hsecond (llt h1q))
             (rpn (llt h2pi_pos) _)
       _ = ((2 / π) * (M₁ - M₀)) ^ (1 / q) * (E / N ^ (1 / q)) := by
           rw [mul_rpow (div_nonneg (sub_nonneg.mpr hM01) (llt hN)) (rpn hE _),
             div_rpow (sub_nonneg.mpr hM01) (llt hN),
             ← rpow_mul hE, mul_one_div_cancel (ngt hq0), rpow_one,
             mul_rpow (llt h2pi_pos) (sub_nonneg.mpr hM01)]
           ring
       _ = N ^ ((q - 1) / q) * ((E / N) * ((2 / π) * (M₁ - M₀)) ^ (1 / q)) := by
           have hNexp : N ^ ((q - 1) / q) / N = 1 / N ^ (1 / q) := by
             rw [div_eq_mul_inv, ← rpow_neg_one N, ← rpow_add hN, one_div,
               ← rpow_neg (llt hN)]
             congr 1; field_simp [ngt hq0]; ring
           calc ((2 / π) * (M₁ - M₀)) ^ (1 / q) * (E / N ^ (1 / q))
               = ((2 / π) * (M₁ - M₀)) ^ (1 / q) * (E * (1 / N ^ (1 / q))) := by ring
             _ = ((2 / π) * (M₁ - M₀)) ^ (1 / q) * (E * (N ^ ((q - 1) / q) / N)) := by rw [hNexp]
             _ = _ := by ring
   calc (2 / π) ^ (1 / q) * (∫ t in (M₀ / N)..(M₁ / N), |K t| ^ q) ^ (1 / q)
       ≤ ((2 / π) * (N ^ (q - 1) * ∫ x in M₀..M₁, |g x| ^ q)) ^ (1 / q) +
         (2 / π) ^ (1 / q) * (∫ t in (M₀ / N)..(M₁ / N), |K t - N * g (N * t)| ^ q) ^ (1 / q) := h1
     _ ≤ N ^ ((q - 1) / q) * Ig ^ (1 / q) +
         N ^ ((q - 1) / q) * ((E / N) * ((2 / π) * (M₁ - M₀)) ^ (1 / q)) := add_le_add hA hB
     _ = N ^ ((q - 1) / q) * (Ig ^ (1 / q) + (E / N) * ((2 / π) * (M₁ - M₀)) ^ (1 / q)) := by ring
 have hpow := rpl (rpn (mul_nonneg (llt h2pi_pos) hK_nn) _) hscale (llt hq0)
 rw [← rpow_mul (mul_nonneg (llt h2pi_pos) hK_nn), one_div_mul_cancel (ngt hq0),
   rpow_one, mul_rpow (rpn (llt hN) _) (by positivity),
   ← rpow_mul (llt hN), div_mul_cancel₀ _ (ngt hq0)] at hpow
 exact hpow
lemma L108 {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
   (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
   (hg' : ∀ x ∈ Icc a b, ∃ d2, HasDerivAt g' d2 x ∧ 0 ≤ d2)
   (hga : g a = 0) (hgb : g b = 0) :
   ∀ x ∈ Icc a b, g x ≤ 0 := by
 have hg_cont : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
 have hg'_cont : ContinuousOn g' (Icc a b) := fun x hx => by
   obtain ⟨d2, hd2, _⟩ := hg' x hx
   exact hd2.continuousAt.continuousWithinAt
 have hg'_mono : MonotoneOn g' (Icc a b) := by
   apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hg'_cont
   · intro x hx
     obtain ⟨d2, hd2, _⟩ := hg' x (interior_subset hx)
     exact hd2.differentiableAt.differentiableWithinAt
   · intro x hx
     obtain ⟨d2, hd2, hd2_nn⟩ := hg' x (interior_subset hx)
     rw [hd2.deriv]; exact hd2_nn
 intro x hx
 by_contra hgt
 push Not at hgt
 obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr (llt hab)⟩ hg_cont
 have hgc_pos : 0 < g c := lt_of_lt_of_le hgt (hc_max hx)
 have hca : a < c := lt_of_le_of_ne hc_mem.1 fun heq => by rw [← heq, hga] at hgc_pos; linarith
 have hcb : c < b := lt_of_le_of_ne hc_mem.2 fun heq => by rw [heq, hgb] at hgc_pos; linarith
 have hloc : IsLocalMax g c := hc_max.isLocalMax (Icc_mem_nhds hca hcb)
 have hgc' : g' c = 0 := hloc.hasDerivAt_eq_zero (hg c hc_mem)
 have hg_mono_cb : MonotoneOn g (Icc c b) := by
   apply monotoneOn_of_deriv_nonneg (convex_Icc c b)
   · exact hg_cont.mono (Set.Icc_subset_Icc_left (llt hca))
   · intro y hy
     have hy' : y ∈ Icc a b := Set.Icc_subset_Icc_left (llt hca) (interior_subset hy)
     exact (hg y hy').differentiableAt.differentiableWithinAt
   · intro y hy
     have hy_cb : y ∈ Icc c b := interior_subset hy
     have hy_ab : y ∈ Icc a b := Set.Icc_subset_Icc_left (llt hca) hy_cb
     rw [(hg y hy_ab).deriv, ← hgc']
     exact hg'_mono hc_mem hy_ab hy_cb.1
 have hcb_le := hg_mono_cb ⟨le_rfl, llt hcb⟩ ⟨llt hcb, le_rfl⟩ (llt hcb)
 linarith
lemma L109 {a b M2 : ℝ} (hab : a < b) (hM2 : 0 ≤ M2) {f f' : ℝ → ℝ}
   (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
   (hf' : ∀ x ∈ Icc a b, ∃ d2, HasDerivAt f' d2 x ∧ |d2| ≤ M2) :
   ∀ x ∈ Icc a b,
     |f x - (((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b)| ≤ M2 * (b - a) ^ 2 / 8 := by
 set h := b - a
 have hh_pos : 0 < h := sub_pos.mpr hab
 have hba_ne : b - a ≠ 0 := ngt hh_pos
 set slope := (f b - f a) / h
 have hL_eq : ∀ x : ℝ, ((b - x) / h) * f a + ((x - a) / h) * f b = f a + slope * (x - a) := by
   intro x; simp only [slope, h]; field_simp [hba_ne]; ring
 have hquad_le : ∀ x ∈ Icc a b, (x - a) * (b - x) ≤ h ^ 2 / 4 := by
   intro x _
   have : h ^ 2 / 4 - (x - a) * (b - x) = (x - (a + b) / 2) ^ 2 := by simp only [h]; ring
   nlinarith [sq_nonneg (x - (a + b) / 2)]
 have hupper : ∀ x ∈ Icc a b,
     f x - (f a + slope * (x - a)) ≤ (M2 / 2) * ((x - a) * (b - x)) := by
   set g₁ : ℝ → ℝ := fun x => f x - (f a + slope * (x - a)) + (M2 / 2) * ((x - a) * (x - b))
   set g₁' : ℝ → ℝ := fun x => f' x - slope + M2 * (x - (a + b) / 2)
   have hg₁ : ∀ x ∈ Icc a b, HasDerivAt g₁ (g₁' x) x := by
     intro x hx
     have h1 := hf x hx
     have h2 : HasDerivAt (fun y => f a + slope * (y - a)) slope x := by
       have h0 := (hasDerivAt_const x (f a)).add
         (((hasDerivAt_id x).sub (hasDerivAt_const x a)).const_mul slope)
       have hv : (0 : ℝ) + slope * (1 - 0) = slope := by ring
       rwa [hv] at h0
     have h3 : HasDerivAt (fun y => (M2 / 2) * ((y - a) * (y - b))) (M2 * (x - (a + b) / 2)) x := by
       have h0 := (((hasDerivAt_id x).sub (hasDerivAt_const x a)).mul
         ((hasDerivAt_id x).sub (hasDerivAt_const x b))).const_mul (M2 / 2)
       have hv : (M2 / 2) * ((1 - 0) * (x - b) + (x - a) * (1 - 0)) = M2 * (x - (a + b) / 2) := by ring
       simpa only [Pi.sub_apply, Pi.mul_apply, id_eq, hv] using h0
     exact (h1.sub h2).add h3
   have hg₁' : ∀ x ∈ Icc a b, ∃ d2, HasDerivAt g₁' d2 x ∧ 0 ≤ d2 := by
     intro x hx
     obtain ⟨d2, hd2, hbd⟩ := hf' x hx
     refine ⟨d2 + M2, ?_, by linarith [(abs_le.mp hbd).1]⟩
     have h1 := hd2.sub (hasDerivAt_const x slope)
     have h2 : HasDerivAt (fun y => M2 * (y - (a + b) / 2)) M2 x := by
       have h0 := ((hasDerivAt_id x).sub (hasDerivAt_const x ((a + b) / 2))).const_mul M2
       have hv : M2 * (1 - 0) = M2 := by ring
       rwa [hv] at h0
     have h3 := h1.add h2
     have hv : d2 - 0 + M2 = d2 + M2 := by ring
     rwa [hv] at h3
   have ha0 : g₁ a = 0 := by simp [g₁]
   have hb0 : g₁ b = 0 := by simp only [g₁, slope, h]; field_simp [hba_ne]; ring
   have hle := L108 hab hg₁ hg₁' ha0 hb0
   intro x hx
   have := hle x hx
   simp only [g₁] at this
   linarith
 have hlower : ∀ x ∈ Icc a b,
     -(f x - (f a + slope * (x - a))) ≤ (M2 / 2) * ((x - a) * (b - x)) := by
   set g₂ : ℝ → ℝ := fun x => -(f x - (f a + slope * (x - a))) + (M2 / 2) * ((x - a) * (x - b))
   set g₂' : ℝ → ℝ := fun x => -(f' x - slope) + M2 * (x - (a + b) / 2)
   have hg₂ : ∀ x ∈ Icc a b, HasDerivAt g₂ (g₂' x) x := by
     intro x hx
     have h1 := hf x hx
     have h2 : HasDerivAt (fun y => f a + slope * (y - a)) slope x := by
       have h0 := (hasDerivAt_const x (f a)).add
         (((hasDerivAt_id x).sub (hasDerivAt_const x a)).const_mul slope)
       have hv : (0 : ℝ) + slope * (1 - 0) = slope := by ring
       rwa [hv] at h0
     have h3 : HasDerivAt (fun y => (M2 / 2) * ((y - a) * (y - b))) (M2 * (x - (a + b) / 2)) x := by
       have h0 := (((hasDerivAt_id x).sub (hasDerivAt_const x a)).mul
         ((hasDerivAt_id x).sub (hasDerivAt_const x b))).const_mul (M2 / 2)
       have hv : (M2 / 2) * ((1 - 0) * (x - b) + (x - a) * (1 - 0)) = M2 * (x - (a + b) / 2) := by ring
       simpa only [Pi.sub_apply, Pi.mul_apply, id_eq, hv] using h0
     exact ((h1.sub h2).neg).add h3
   have hg₂' : ∀ x ∈ Icc a b, ∃ d2, HasDerivAt g₂' d2 x ∧ 0 ≤ d2 := by
     intro x hx
     obtain ⟨d2, hd2, hbd⟩ := hf' x hx
     refine ⟨-d2 + M2, ?_, by linarith [(abs_le.mp hbd).2]⟩
     have h1 := (hd2.sub (hasDerivAt_const x slope)).neg
     have h2 : HasDerivAt (fun y => M2 * (y - (a + b) / 2)) M2 x := by
       have h0 := ((hasDerivAt_id x).sub (hasDerivAt_const x ((a + b) / 2))).const_mul M2
       have hv : M2 * (1 - 0) = M2 := by ring
       rwa [hv] at h0
     have h3 := h1.add h2
     have hv : -(d2 - 0) + M2 = -d2 + M2 := by ring
     rwa [hv] at h3
   have ha0 : g₂ a = 0 := by simp [g₂]
   have hb0 : g₂ b = 0 := by simp only [g₂, slope, h]; field_simp [hba_ne]; ring
   have hle := L108 hab hg₂ hg₂' ha0 hb0
   intro x hx
   have := hle x hx
   simp only [g₂] at this
   linarith
 intro x hx
 rw [hL_eq x, abs_le]
 have hq : (M2 / 2) * ((x - a) * (b - x)) ≤ M2 * h ^ 2 / 8 := by
   have := mlL (hquad_le x hx) (by positivity : 0 ≤ M2 / 2)
   linarith
 constructor <;> linarith [hupper x hx, hlower x hx]
lemma L110 {a b M2 q : ℝ} (hab : a < b) (hM2 : 0 ≤ M2) (hq : 1 ≤ q)
   {f f' : ℝ → ℝ}
   (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
   (hf' : ∀ x ∈ Icc a b, ∃ d2, HasDerivAt f' d2 x ∧ |d2| ≤ M2) :
   let h := b - a
   let ε := M2 * h ^ 2 / 8
   ∫ x in a..b, |f x| ^ q ≤ (h / 2) * ((|f a| + ε) ^ q + (|f b| + ε) ^ q) := by
 intro h ε
 have hh_pos : 0 < h := sub_pos.mpr hab
 have hq0 : 0 < q := by linarith
 have hε0 : 0 ≤ ε := by positivity
 have herr := L109 hab hM2 hf hf'
 have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ => y ^ q) := convexOn_rpow hq
 have hpt : ∀ x ∈ Icc a b,
     |f x| ^ q ≤ ((b - x) / h) * (|f a| + ε) ^ q + ((x - a) / h) * (|f b| + ε) ^ q := by
   intro x hx
   set w1 := (b - x) / h
   set w2 := (x - a) / h
   have hw1 : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr hx.2) (llt hh_pos)
   have hw2 : 0 ≤ w2 := div_nonneg (sub_nonneg.mpr hx.1) (llt hh_pos)
   have hwsum : w1 + w2 = 1 := by
     have hba_ne : b - a ≠ 0 := ngt hh_pos
     simp only [w1, w2, h]; field_simp [hba_ne]; ring
   have htri : |f x| ≤ w1 * (|f a| + ε) + w2 * (|f b| + ε) := by
     have h1 : |f x| ≤ |w1 * f a + w2 * f b| + ε := by
       have h_err := herr x hx
       have h2 := abs_sub_abs_le_abs_sub (f x) (w1 * f a + w2 * f b)
       simp only [w1, w2, h, ε] at h2 ⊢
       linarith
     have h2 : |w1 * f a + w2 * f b| ≤ w1 * |f a| + w2 * |f b| := by
       calc |w1 * f a + w2 * f b|
           ≤ |w1 * f a| + |w2 * f b| := abA _ _
         _ = w1 * |f a| + w2 * |f b| := by rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
     have h3 : w1 * |f a| + w2 * |f b| + ε = w1 * (|f a| + ε) + w2 * (|f b| + ε) := by
       linear_combination -ε * hwsum
     linarith
   have hcvx := hconv.2 (add_nonneg (abn (f a)) hε0) (add_nonneg (abn (f b)) hε0)
     hw1 hw2 hwsum
   simp only [smul_eq_mul] at hcvx
   exact le_trans (rpl (abn _) htri (llt hq0)) hcvx
 have hf_cont : ContinuousOn (fun x => |f x| ^ q) (uIcc a b) := by
   rw [Set.uIcc_of_le (llt hab)]
   have hc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
   exact hc.abs.rpow_const (fun _ _ => Or.inr (llt hq0))
 have hrhs_cont : Continuous (fun x => ((b - x) / h) * (|f a| + ε) ^ q + ((x - a) / h) * (|f b| + ε) ^ q) := by
   fun_prop
 have hint_le := integral_mono_on (llt hab) hf_cont.intervalIntegrable
   (hrhs_cont.intervalIntegrable (μ := volume) _ _) hpt
 have hba_ne : b - a ≠ 0 := ngt hh_pos
 have hint_w1 : ∫ x in a..b, (b - x) / h = h / 2 := by
   have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y => -((b - y) ^ 2) / (2 * h)) ((b - x) / h) x := by
     intro x _
     have h0 := ((((hasDerivAt_const x b).fun_sub (hasDerivAt_id x)).fun_pow 2).fun_neg).div_const (2 * h)
     have hv : -((2 : ℕ) * (b - x) ^ (2 - 1) * (0 - 1)) / (2 * h) = (b - x) / h := by
       push_cast; field_simp [ngt hh_pos]; ring
     dsimp only [id_eq] at h0; rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   simp only [h]; field_simp [hba_ne]; ring
 have hint_w2 : ∫ x in a..b, (x - a) / h = h / 2 := by
   have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y => (y - a) ^ 2 / (2 * h)) ((x - a) / h) x := by
     intro x _
     have h0 := (((hasDerivAt_id x).fun_sub (hasDerivAt_const x a)).fun_pow 2).div_const (2 * h)
     have hv : (2 : ℕ) * (x - a) ^ (2 - 1) * (1 - 0) / (2 * h) = (x - a) / h := by
       push_cast; field_simp [ngt hh_pos]; ring
     dsimp only [id_eq] at h0; rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   simp only [h]; field_simp [hba_ne]; ring
 have hrhs_eval : ∫ x in a..b, (((b - x) / h) * (|f a| + ε) ^ q + ((x - a) / h) * (|f b| + ε) ^ q) =
     (h / 2) * ((|f a| + ε) ^ q + (|f b| + ε) ^ q) := by
   rw [intervalIntegral.integral_add
         ((by fun_prop : Continuous fun x => ((b - x) / h) * (|f a| + ε) ^ q).intervalIntegrable _ _)
         ((by fun_prop : Continuous fun x => ((x - a) / h) * (|f b| + ε) ^ q).intervalIntegrable _ _),
       integral_mul_const, integral_mul_const,
       hint_w1, hint_w2]
   ring
 linarith
lemma L111 {a b M2 q : ℝ} (hab : a < b) (hM2 : 0 ≤ M2) (hq : 1 ≤ q)
   (n : ℕ) (hn : 1 ≤ n) {f f' : ℝ → ℝ}
   (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
   (hf' : ∀ x ∈ Icc a b, ∃ d2, HasDerivAt f' d2 x ∧ |d2| ≤ M2)
   (U : ℕ → ℝ)
   (hU : ∀ i ≤ n, (|f (a + (i : ℝ) * ((b - a) / (n : ℝ)))| + M2 * ((b - a) / (n : ℝ)) ^ 2 / 8) ^ q ≤ U i) :
   ∫ x in a..b, |f x| ^ q ≤
     ((b - a) / (2 * (n : ℝ))) *
       ∑ i ∈ Finset.range (n + 1), (if i = 0 ∨ i = n then (1 : ℝ) else 2) * U i := by
 set h := (b - a) / (n : ℝ)
 have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
 have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hn_pos
 have hf_cont : ContinuousOn (fun x => |f x| ^ q) (Icc a b) := by
   have hc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
   exact hc.abs.rpow_const (fun _ _ => Or.inr (by linarith))
 have hsplit : ∀ k ≤ n, ∫ x in a..(a + (k : ℝ) * h), |f x| ^ q =
     ∑ i ∈ Finset.range k, ∫ x in (a + (i : ℝ) * h)..(a + ((i + 1 : ℕ) : ℝ) * h), |f x| ^ q := by
   intro k hk
   induction k with
   | zero => simp
   | succ k ih =>
     rw [sum_range_succ, ← ih (by omega)]
     have hsub1 : uIcc a (a + (k : ℝ) * h) ⊆ Icc a b := by
       rw [Set.uIcc_of_le (by linarith [mul_nonneg (Nat.cast_nonneg k) (llt hh_pos)])]
       intro x hx
       refine ⟨hx.1, le_trans hx.2 ?_⟩
       have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
       have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ _ (ngt hn_pos)
       nlinarith
     have hsub2 : uIcc (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h) ⊆ Icc a b := by
       rw [Set.uIcc_of_le (by push_cast; linarith)]
       intro x hx
       refine ⟨le_trans (by linarith [mul_nonneg (Nat.cast_nonneg k) (llt hh_pos)]) hx.1, le_trans hx.2 ?_⟩
       have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
       have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ _ (ngt hn_pos)
       nlinarith
     exact (integral_add_adjacent_intervals
       ((hf_cont.mono hsub1).intervalIntegrable)
       ((hf_cont.mono hsub2).intervalIntegrable)).symm
 have hfull := hsplit n le_rfl
 have hbn : a + (n : ℝ) * h = b := by
   simp only [h]; rw [mul_div_cancel₀ _ (ngt hn_pos)]; ring
 rw [hbn] at hfull
 rw [hfull]
 have hstep : ∀ i ∈ Finset.range n,
     ∫ x in (a + (i : ℝ) * h)..(a + ((i + 1 : ℕ) : ℝ) * h), |f x| ^ q ≤
       (h / 2) * (U i + U (i + 1)) := by
   intro i hi
   have hi_lt : i < n := mem_range.mp hi
   set x0 := a + (i : ℝ) * h
   set x1 := a + ((i + 1 : ℕ) : ℝ) * h
   have hx01 : x0 < x1 := by simp only [x0, x1]; push_cast; linarith
   have hx_sub : Icc x0 x1 ⊆ Icc a b := by
     intro x hx
     refine ⟨le_trans (by simp only [x0]; linarith [mul_nonneg (Nat.cast_nonneg i) (llt hh_pos)]) hx.1,
       le_trans hx.2 ?_⟩
     simp only [x1]
     have hin : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi_lt
     have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ _ (ngt hn_pos)
     nlinarith
   have hdiff_eq : x1 - x0 = h := by simp only [x0, x1]; push_cast; ring
   have htrap := L110 hx01 hM2 hq
     (fun x hx => hf x (hx_sub hx)) (fun x hx => hf' x (hx_sub hx))
   dsimp only at htrap
   rw [hdiff_eq] at htrap
   have hu0 := hU i (by omega)
   have hu1 := hU (i + 1) (by omega)
   exact le_trans htrap (mlL (add_le_add hu0 hu1) (by positivity))
 have hweights : ∑ i ∈ Finset.range n, (U i + U (i + 1)) =
     ∑ i ∈ Finset.range (n + 1), (if i = 0 ∨ i = n then (1 : ℝ) else 2) * U i := by
   rw [sum_add_distrib]
   have h1 : ∑ i ∈ Finset.range n, U i = U 0 + ∑ i ∈ Finset.Ico 1 n, U i := by
     have : n = (n - 1) + 1 := by omega
     have hmem : (0 : ℕ) ∈ Finset.range n := mem_range.mpr (by omega)
     rw [← Finset.add_sum_erase _ _ hmem]
     congr 1
     refine sum_congr ?_ (fun _ _ => rfl)
     ext j; simp only [Finset.mem_erase, mem_range, Finset.mem_Ico]; omega
   have h2 : ∑ i ∈ Finset.range n, U (i + 1) = (∑ i ∈ Finset.Ico 1 n, U i) + U n := by
     have hshift : ∑ i ∈ Finset.range n, U (i + 1) = ∑ j ∈ Finset.Ico 1 (n + 1), U j := by
       refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
       · intro i hi; rw [mem_range] at hi; rw [Finset.mem_Ico]; omega
       · intro a _ b _ hab; dsimp only at hab; omega
       · intro j hj; rw [Finset.mem_coe, Finset.mem_Ico] at hj
         exact ⟨j - 1, Finset.mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
     rw [hshift, Finset.sum_Ico_succ_top (by omega)]
   have h3 : ∑ i ∈ Finset.range (n + 1), (if i = 0 ∨ i = n then (1 : ℝ) else 2) * U i =
       U 0 + 2 * (∑ i ∈ Finset.Ico 1 n, U i) + U n := by
     rw [sum_range_succ, if_pos (Or.inr rfl), one_mul]
     have hmem : (0 : ℕ) ∈ Finset.range n := mem_range.mpr (by omega)
     rw [← Finset.add_sum_erase _ _ hmem, if_pos (Or.inl rfl), one_mul]
     have herase : ∑ i ∈ (Finset.range n).erase 0, (if i = 0 ∨ i = n then (1 : ℝ) else 2) * U i =
         2 * ∑ i ∈ Finset.Ico 1 n, U i := by
       rw [mul_sum]
       have hset : (Finset.range n).erase 0 = Finset.Ico 1 n := by
         ext j; simp only [Finset.mem_erase, mem_range, Finset.mem_Ico]; omega
       rw [hset]
       refine sum_congr rfl fun j hj => ?_
       rw [Finset.mem_Ico] at hj
       rw [if_neg (by omega)]
     rw [herase]
   linarith
 calc ∑ i ∈ Finset.range n, ∫ x in (a + (i : ℝ) * h)..(a + ((i + 1 : ℕ) : ℝ) * h), |f x| ^ q
     ≤ ∑ i ∈ Finset.range n, (h / 2) * (U i + U (i + 1)) := sum_le_sum hstep
   _ = (h / 2) * ∑ i ∈ Finset.range n, (U i + U (i + 1)) := (mul_sum _ _ _).symm
   _ = ((b - a) / (2 * (n : ℝ))) *
         ∑ i ∈ Finset.range (n + 1), (if i = 0 ∨ i = n then (1 : ℝ) else 2) * U i := by
       rw [hweights]; simp only [h]; ring
lemma L112 (x : ℝ) :
   L80 x = ∫ u in (0 : ℝ)..(1 : ℝ), cos (u * x) := by
 unfold L80
 split_ifs with hx
 · subst hx; simp
 · have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => sin (t * x) / x) (cos (u * x)) u := by
     intro u _
     have h0 := ((hasDerivAt_sin (u * x)).comp u ((hasDerivAt_id u).mul_const x)).div_const x
     have hv : cos (u * x) * (1 * x) / x = cos (u * x) := by field_simp [hx]
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   simp
noncomputable def L113 (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..(1 : ℝ), -u * sin (u * x)
noncomputable def L114 (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..(1 : ℝ), -(u ^ 2) * cos (u * x)
lemma abs_cos_add_sub_lin_le' (y δ : ℝ) :
   |cos (y + δ) - cos y + δ * sin y| ≤ 3 * δ ^ 2 := by
 rw [cos_add]
 have h1 : |cos δ - 1| ≤ δ ^ 2 / 2 := by
   rw [abs_le]; constructor <;> linarith [L66 δ, Real.cos_le_one δ]
 have h2 : |sin δ - δ| ≤ 2 * δ ^ 2 := by
   by_cases hδ : |δ| ≤ 1
   · rcases le_or_gt 0 δ with h0 | h0
     · have hle := Real.sin_le h0
       have hge := L67 h0
       have hδ1 : δ ≤ 1 := by rwa [abs_of_nonneg h0] at hδ
       have : δ ^ 3 ≤ δ ^ 2 := by nlinarith
       rw [abs_le]; constructor <;> linarith
     · have h0' : 0 ≤ -δ := by linarith
       have hle := Real.sin_le h0'
       have hge := L67 h0'
       rw [sin_neg] at hle hge
       have hδ1 : -δ ≤ 1 := by rwa [abs_of_neg h0] at hδ
       have : (-δ) ^ 3 ≤ (-δ) ^ 2 := by nlinarith
       rw [abs_le]; constructor <;> linarith
   · have hgt : 1 < |δ| := lt_of_not_ge hδ
     have hsq : |δ| ≤ δ ^ 2 := by rw [← sq_abs δ]; nlinarith
     have h1sq : 1 ≤ δ ^ 2 := by rw [← sq_abs δ]; nlinarith
     calc |sin δ - δ| ≤ |sin δ| + |δ| := abs_sub _ _
       _ ≤ 1 + |δ| := add_le_add (abs_sin_le_one δ) le_rfl
       _ ≤ 2 * δ ^ 2 := by linarith
 have hrew : cos y * cos δ - sin y * sin δ - cos y + δ * sin y =
     cos y * (cos δ - 1) - sin y * (sin δ - δ) := by ring
 rw [hrew]
 calc |cos y * (cos δ - 1) - sin y * (sin δ - δ)|
     ≤ |cos y * (cos δ - 1)| + |sin y * (sin δ - δ)| := abs_sub _ _
   _ = |cos y| * |cos δ - 1| + |sin y| * |sin δ - δ| := by rw [abs_mul, abs_mul]
   _ ≤ 1 * (δ ^ 2 / 2) + 1 * (2 * δ ^ 2) :=
       add_le_add (mul_le_mul (abs_cos_le_one _) h1 (abn _) zero_le_one)
         (mul_le_mul (abs_sin_le_one _) h2 (abn _) zero_le_one)
   _ ≤ 3 * δ ^ 2 := by nlinarith
lemma L116 (y δ : ℝ) :
   |sin (y + δ) - sin y - δ * cos y| ≤ 3 * δ ^ 2 := by
 have h := abs_cos_add_sub_lin_le' (y - π / 2) δ
 have h1 : cos (y - π / 2 + δ) = sin (y + δ) := by
   rw [show y - π / 2 + δ = (y + δ) - π / 2 by ring, Real.cos_sub_pi_div_two]
 have h2 : cos (y - π / 2) = sin y := Real.cos_sub_pi_div_two y
 have h3 : sin (y - π / 2) = -cos y := Real.sin_sub_pi_div_two y
 rw [h1, h2, h3] at h
 simpa [sub_eq_add_neg] using h
lemma L117 (x : ℝ) : HasDerivAt L80 (L113 x) x := by
 rw [hasDerivAt_iff_tendsto_slope_zero]
 have hbound : ∀ h : ℝ, h ≠ 0 →
     ‖h⁻¹ • (L80 (x + h) - L80 x) - L113 x‖ ≤ 3 * |h| := by
   intro h hh
   simp only [Real.norm_eq_abs, smul_eq_mul, L112, L113]
   have hsub : h⁻¹ * ((∫ u in (0 : ℝ)..(1 : ℝ), cos (u * (x + h))) -
       ∫ u in (0 : ℝ)..(1 : ℝ), cos (u * x)) -
       ∫ u in (0 : ℝ)..(1 : ℝ), -u * sin (u * x) =
       ∫ u in (0 : ℝ)..(1 : ℝ),
         h⁻¹ * (cos (u * x + u * h) - cos (u * x) + (u * h) * sin (u * x)) := by
     rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
           (Continuous.intervalIntegrable (by fun_prop) _ _),
         ← integral_const_mul,
         ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
           (Continuous.intervalIntegrable (by fun_prop) _ _)]
     refine integral_congr fun u _ => ?_
     have harg : u * (x + h) = u * x + u * h := by ring
     rw [harg]; field_simp [hh]; ring
   rw [hsub]
   have htri := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
     (f := fun u => h⁻¹ * (cos (u * x + u * h) - cos (u * x) + (u * h) * sin (u * x)))
   have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
       |h⁻¹ * (cos (u * x + u * h) - cos (u * x) + (u * h) * sin (u * x))| ≤ 3 * |h| := by
     intro u hu
     rw [abs_mul, abs_inv]
     have h1 := abs_cos_add_sub_lin_le' (u * x) (u * h)
     have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
     have habs : |h|⁻¹ * |h| ^ 2 = |h| := by
       rw [sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
     calc |h|⁻¹ * |cos (u * x + u * h) - cos (u * x) + u * h * sin (u * x)|
         ≤ |h|⁻¹ * (3 * (u * h) ^ 2) := mlL h1 (by positivity)
       _ = 3 * u ^ 2 * (|h|⁻¹ * |h| ^ 2) := by rw [mul_pow, sq_abs h]; ring
       _ = 3 * u ^ 2 * |h| := by rw [habs]
       _ ≤ 3 * 1 * |h| := by nlinarith [abn h]
       _ = 3 * |h| := by ring
   have hmono : ∫ u in (0 : ℝ)..(1 : ℝ),
         |h⁻¹ * (cos (u * x + u * h) - cos (u * x) + (u * h) * sin (u * x))| ≤
       ∫ _ in (0 : ℝ)..(1 : ℝ), 3 * |h| :=
     integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
       (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_const.intervalIntegrable _ _) hpt
   rw [integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
   exact le_trans htri hmono
 have htend : Filter.Tendsto (fun h : ℝ => 3 * |h|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
   have h1 : Filter.Tendsto (fun h : ℝ => 3 * |h|) (nhds (0 : ℝ)) (nhds (3 * |(0 : ℝ)|)) :=
     (continuous_const.mul continuous_abs).continuousAt.tendsto
   simp only [abs_zero, mul_zero] at h1
   exact h1.mono_left nhdsWithin_le_nhds
 exact tendsto_sub_nhds_zero_iff.mp
   (squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun h hh => hbound h hh) htend)
lemma L118 (x : ℝ) : HasDerivAt L113 (L114 x) x := by
 rw [hasDerivAt_iff_tendsto_slope_zero]
 have hbound : ∀ h : ℝ, h ≠ 0 →
     ‖h⁻¹ • (L113 (x + h) - L113 x) - L114 x‖ ≤ 3 * |h| := by
   intro h hh
   simp only [Real.norm_eq_abs, smul_eq_mul, L113, L114]
   have hsub : h⁻¹ * ((∫ u in (0 : ℝ)..(1 : ℝ), -u * sin (u * (x + h))) -
       ∫ u in (0 : ℝ)..(1 : ℝ), -u * sin (u * x)) -
       ∫ u in (0 : ℝ)..(1 : ℝ), -(u ^ 2) * cos (u * x) =
       ∫ u in (0 : ℝ)..(1 : ℝ),
         (-u * h⁻¹) * (sin (u * x + u * h) - sin (u * x) - (u * h) * cos (u * x)) := by
     rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
           (Continuous.intervalIntegrable (by fun_prop) _ _),
         ← integral_const_mul,
         ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
           (Continuous.intervalIntegrable (by fun_prop) _ _)]
     refine integral_congr fun u _ => ?_
     have harg : u * (x + h) = u * x + u * h := by ring
     rw [harg]; field_simp [hh]; ring
   rw [hsub]
   have htri := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
     (f := fun u => (-u * h⁻¹) * (sin (u * x + u * h) - sin (u * x) - (u * h) * cos (u * x)))
   have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
       |(-u * h⁻¹) * (sin (u * x + u * h) - sin (u * x) - (u * h) * cos (u * x))| ≤ 3 * |h| := by
     intro u hu
     rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hu.1, abs_inv]
     have h1 := L116 (u * x) (u * h)
     have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
     have hu3 : u ^ 3 ≤ 1 := by nlinarith [hu.1, hu.2]
     have habs : |h|⁻¹ * |h| ^ 2 = |h| := by
       rw [sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
     calc u * |h|⁻¹ * |sin (u * x + u * h) - sin (u * x) - u * h * cos (u * x)|
         ≤ u * |h|⁻¹ * (3 * (u * h) ^ 2) := mlL h1 (mul_nonneg hu.1 (by positivity))
       _ = 3 * u ^ 3 * (|h|⁻¹ * |h| ^ 2) := by rw [mul_pow, sq_abs h]; ring
       _ = 3 * u ^ 3 * |h| := by rw [habs]
       _ ≤ 3 * 1 * |h| := by nlinarith [abn h]
       _ = 3 * |h| := by ring
   have hmono : ∫ u in (0 : ℝ)..(1 : ℝ),
         |(-u * h⁻¹) * (sin (u * x + u * h) - sin (u * x) - (u * h) * cos (u * x))| ≤
       ∫ _ in (0 : ℝ)..(1 : ℝ), 3 * |h| :=
     integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
       (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_const.intervalIntegrable _ _) hpt
   rw [integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
   exact le_trans htri hmono
 have htend : Filter.Tendsto (fun h : ℝ => 3 * |h|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
   have h1 : Filter.Tendsto (fun h : ℝ => 3 * |h|) (nhds (0 : ℝ)) (nhds (3 * |(0 : ℝ)|)) :=
     (continuous_const.mul continuous_abs).continuousAt.tendsto
   simp only [abs_zero, mul_zero] at h1
   exact h1.mono_left nhdsWithin_le_nhds
 exact tendsto_sub_nhds_zero_iff.mp
   (squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun h hh => hbound h hh) htend)
lemma L119 (x : ℝ) : |L80 x| ≤ 1 := by
 rw [L112]
 have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
   (f := fun u => cos (u * x))
 have h2 : ∫ u in (0 : ℝ)..(1 : ℝ), |cos (u * x)| ≤ ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℝ) :=
   integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
     (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_const.intervalIntegrable _ _)
     (fun u _ => abs_cos_le_one (u * x))
 rw [integral_const, sub_zero, smul_eq_mul, one_mul] at h2
 exact le_trans h1 h2
lemma L120 (x : ℝ) : |L113 x| ≤ 1 / 2 := by
 unfold L113
 have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
   (f := fun u => -u * sin (u * x))
 have h2 : ∫ u in (0 : ℝ)..(1 : ℝ), |-u * sin (u * x)| ≤ ∫ u in (0 : ℝ)..(1 : ℝ), u :=
   integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
     (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
     (fun u hu => by
       rw [abs_mul, abs_neg, abs_of_nonneg hu.1]
       exact mul_le_of_le_one_right hu.1 (abs_sin_le_one _))
 have h3 : ∫ u in (0 : ℝ)..(1 : ℝ), u = 1 / 2 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t ^ 2 / 2) u u := by
     intro u _
     have h0 := (hasDerivAt_pow 2 u).div_const 2
     have hv : (2 : ℕ) * u ^ (2 - 1) / 2 = u := by push_cast; norm_num
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   norm_num
 linarith
lemma L121 (x : ℝ) : |L114 x| ≤ 1 / 3 := by
 unfold L114
 have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
   (f := fun u => -(u ^ 2) * cos (u * x))
 have h2 : ∫ u in (0 : ℝ)..(1 : ℝ), |-(u ^ 2) * cos (u * x)| ≤ ∫ u in (0 : ℝ)..(1 : ℝ), u ^ 2 :=
   integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
     (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
     (fun u _ => by
       rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg u)]
       exact mul_le_of_le_one_right (sq_nonneg u) (abs_cos_le_one _))
 have h3 : ∫ u in (0 : ℝ)..(1 : ℝ), u ^ 2 = 1 / 3 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t ^ 3 / 3) (u ^ 2) u := by
     intro u _
     have h0 := (hasDerivAt_pow 3 u).div_const 3
     have hv : (3 : ℕ) * u ^ (3 - 1) / 3 = u ^ 2 := by push_cast; norm_num
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   norm_num
 linarith
lemma L122 {x : ℝ} (hx : 0 < x) :
   L113 x = (x * cos x - sin x) / x ^ 2 := by
 have hd1 := L117 x
 have hd2 : HasDerivAt L80 ((x * cos x - sin x) / x ^ 2) x := by
   have hq : HasDerivAt (fun y => sin y / y) ((cos x * x - sin x * 1) / x ^ 2) x :=
     (hasDerivAt_sin x).div (hasDerivAt_id x) (ngt hx)
   have hev : L80 =ᶠ[nhds x] (fun y => sin y / y) := by
     filter_upwards [lt_mem_nhds hx] with y hy
     unfold L80; rw [if_neg (ngt hy)]
   have h0 := hq.congr_of_eventuallyEq hev
   have hv : (cos x * x - sin x * 1) / x ^ 2 = (x * cos x - sin x) / x ^ 2 := by ring
   rwa [hv] at h0
 exact hd1.unique hd2
lemma L123 {x : ℝ} (hx : 0 < x) :
   L114 x = -sin x / x - 2 * cos x / x ^ 2 + 2 * sin x / x ^ 3 := by
 have hd1 := L118 x
 have hd2 : HasDerivAt L113
     (-sin x / x - 2 * cos x / x ^ 2 + 2 * sin x / x ^ 3) x := by
   have hnum : HasDerivAt (fun y => y * cos y - sin y) (-x * sin x) x := by
     have h0 := ((hasDerivAt_id x).fun_mul (hasDerivAt_cos x)).fun_sub (hasDerivAt_sin x)
     have hv : 1 * cos x + x * (-sin x) - cos x = -x * sin x := by ring
     dsimp only [id_eq] at h0; rwa [hv] at h0
   have hq := hnum.div (hasDerivAt_pow 2 x) (ngt (sq_pos_of_pos hx))
   have hev : L113 =ᶠ[nhds x] (fun y => (y * cos y - sin y) / y ^ 2) := by
     filter_upwards [lt_mem_nhds hx] with y hy
     exact L122 hy
   have h0 := hq.congr_of_eventuallyEq hev
   have hxne : x ≠ 0 := ngt hx
   have hv : (-x * sin x * x ^ 2 - (x * cos x - sin x) * ((2 : ℕ) * x ^ (2 - 1))) /
       (x ^ 2) ^ 2 = -sin x / x - 2 * cos x / x ^ 2 + 2 * sin x / x ^ 3 := by
     push_cast; field_simp [hxne]; ring
   rwa [hv] at h0
 exact hd1.unique hd2
lemma L124 {A x : ℝ} (hA : 0 < A) (hAx : A ≤ x) :
   |L80 x| ≤ 1 / A ∧
   |L113 x| ≤ 1 / A + 1 / A ^ 2 ∧
   |L114 x| ≤ 1 / A + 2 / A ^ 2 + 2 / A ^ 3 := by
 have hx : 0 < x := lt_of_lt_of_le hA hAx
 have h1 : 1 / x ≤ 1 / A := odl hA hAx
 have h2 : 1 / x ^ 2 ≤ 1 / A ^ 2 := odl (sq_pos_of_pos hA) (by nlinarith)
 have h3 : 1 / x ^ 3 ≤ 1 / A ^ 3 := odl (pow_pos hA 3) (pow_le_pow_left₀ (llt hA) hAx 3)
 refine ⟨?_, ?_, ?_⟩
 · unfold L80; rw [if_neg (ngt hx), abs_div, abs_of_pos hx]
   calc |sin x| / x ≤ 1 / x := dlR (abs_sin_le_one x) (llt hx)
     _ ≤ 1 / A := h1
 · rw [L122 hx, sub_div]
   have hxne : x ≠ 0 := ngt hx
   have hrew : x * cos x / x ^ 2 = cos x / x := by field_simp [hxne]
   rw [hrew]
   calc |cos x / x - sin x / x ^ 2|
       ≤ |cos x / x| + |sin x / x ^ 2| := abs_sub _ _
     _ = |cos x| / x + |sin x| / x ^ 2 := by
         rw [abs_div, abs_div, abs_of_pos hx, abs_of_pos (sq_pos_of_pos hx)]
     _ ≤ 1 / x + 1 / x ^ 2 := add_le_add (dlR (abs_cos_le_one _) (llt hx))
         (dlR (abs_sin_le_one _) (sq_nonneg x))
     _ ≤ 1 / A + 1 / A ^ 2 := add_le_add h1 h2
 · rw [L123 hx]
   calc |-sin x / x - 2 * cos x / x ^ 2 + 2 * sin x / x ^ 3|
       ≤ |-sin x / x - 2 * cos x / x ^ 2| + |2 * sin x / x ^ 3| := abA _ _
     _ ≤ (|-sin x / x| + |2 * cos x / x ^ 2|) + |2 * sin x / x ^ 3| :=
         add_le_add (abs_sub _ _) le_rfl
     _ = |sin x| / x + 2 * |cos x| / x ^ 2 + 2 * |sin x| / x ^ 3 := by
         rw [abs_div, abs_neg, abs_of_pos hx, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
           abs_of_pos (sq_pos_of_pos hx), abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
           abs_of_pos (pow_pos hx 3)]
     _ ≤ 1 / x + 2 * (1 / x ^ 2) + 2 * (1 / x ^ 3) := by
         refine add_le_add (add_le_add ?_ ?_) ?_
         · exact dlR (abs_sin_le_one _) (llt hx)
         · rw [← mul_div_assoc, mul_one]; exact dlR (by linarith [abs_cos_le_one x]) (sq_nonneg x)
         · rw [← mul_div_assoc, mul_one]; exact dlR (by linarith [abs_sin_le_one x]) (by positivity)
     _ ≤ 1 / A + 2 * (1 / A ^ 2) + 2 * (1 / A ^ 3) := by linarith
     _ = 1 / A + 2 / A ^ 2 + 2 / A ^ 3 := by ring
noncomputable def L125 (A : ℝ) : ℝ :=
 if A ≤ 0 then 1 / 3 else min (1 / 3) (1 / A + 2 / A ^ 2 + 2 / A ^ 3)
noncomputable def L126 (a A : ℝ) : ℝ :=
 let D := a ^ 2 + 4 * A ^ 2
 let h0 := 1 / D
 let h1 := if A ≤ 0 then 2 / (a * D) else 2 / (max a A * D)
 let h2 := 24 / D ^ 2
 let n0 := if A ≤ 0 then a ^ 2 + 2 * a else a ^ 2 / A + 2 * a
 let n1 := if A ≤ 0 then a ^ 2 / 2 + 2 * a else a ^ 2 * (1 / A + 1 / A ^ 2) + 2 * a
 let n2 := if A ≤ 0 then a ^ 2 / 3 + 2 * a else a ^ 2 * (1 / A + 2 / A ^ 2 + 2 / A ^ 3) + 2 * a
 n2 * h0 + 2 * n1 * h1 + n0 * h2
noncomputable def L127 (a lam A : ℝ) : ℝ :=
 (1 - lam) * L125 A + lam * L126 a A
lemma L128 {u u' u'' v v' v'' : ℝ → ℝ} {x : ℝ}
   (hu : HasDerivAt u (u' x) x) (hu' : HasDerivAt u' (u'' x) x)
   (hv : HasDerivAt v (v' x) x) (hv' : HasDerivAt v' (v'' x) x) :
   HasDerivAt (fun y => u y * v y) (u' x * v x + u x * v' x) x ∧
   HasDerivAt (fun y => u' y * v y + u y * v' y)
     (u'' x * v x + 2 * u' x * v' x + u x * v'' x) x := by
 refine ⟨hu.mul hv, ?_⟩
 have h := (hu'.mul hv).add (hu.mul hv')
 have hval : u'' x * v x + u' x * v' x + (u' x * v' x + u x * v'' x) =
     u'' x * v x + 2 * u' x * v' x + u x * v'' x := by ring
 rwa [hval] at h
lemma L129 {a A : ℝ} (ha : 0 < a) (hA0 : 0 ≤ A) :
   ∃ g1' : ℝ → ℝ,
     (∀ x : ℝ, HasDerivAt (gOne a) (g1' x) x) ∧
     (∀ x : ℝ, A ≤ x → ∃ d2, HasDerivAt g1' d2 x ∧ |d2| ≤ L126 a A) := by
 let num : ℝ → ℝ := fun x => a ^ 2 * L80 x + 2 * a * cos x
 let num' : ℝ → ℝ := fun x => a ^ 2 * L113 x - 2 * a * sin x
 let num'' : ℝ → ℝ := fun x => a ^ 2 * L114 x - 2 * a * cos x
 let h : ℝ → ℝ := fun x => (a ^ 2 + 4 * x ^ 2)⁻¹
 let h' : ℝ → ℝ := fun x => -(8 * x) / (a ^ 2 + 4 * x ^ 2) ^ 2
 let h'' : ℝ → ℝ := fun x => (96 * x ^ 2 - 8 * a ^ 2) / (a ^ 2 + 4 * x ^ 2) ^ 3
 have hD_pos : ∀ x : ℝ, 0 < a ^ 2 + 4 * x ^ 2 := fun x => by positivity
 have hnum : ∀ x : ℝ, HasDerivAt num (num' x) x := fun x => by
   have h0 := ((L117 x).const_mul (a ^ 2)).add
     ((hasDerivAt_cos x).const_mul (2 * a))
   have hv : a ^ 2 * L113 x + 2 * a * (-sin x) = num' x := by simp only [num']; ring
   rwa [hv] at h0
 have hnum' : ∀ x : ℝ, HasDerivAt num' (num'' x) x := fun x => by
   have h0 := ((L118 x).const_mul (a ^ 2)).sub
     ((hasDerivAt_sin x).const_mul (2 * a))
   exact h0
 have hh : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x => by
   have hd : HasDerivAt (fun y => a ^ 2 + 4 * y ^ 2) (8 * x) x := by
     have h0 := (hasDerivAt_const x (a ^ 2)).add ((hasDerivAt_pow 2 x).const_mul 4)
     have hv : (0 : ℝ) + 4 * ((2 : ℕ) * x ^ (2 - 1)) = 8 * x := by push_cast; ring
     rwa [hv] at h0
   have h0 := hd.inv (ngt (hD_pos x))
   have hv : -(8 * x) / (a ^ 2 + 4 * x ^ 2) ^ 2 = h' x := rfl
   rwa [hv] at h0
 have hh' : ∀ x : ℝ, HasDerivAt h' (h'' x) x := fun x => by
   have hd1 : HasDerivAt (fun y => -(8 * y)) (-8) x := by
     have h0 := ((hasDerivAt_id x).const_mul 8).neg
     have hv : -(8 * 1) = (-8 : ℝ) := by norm_num
     rwa [hv] at h0
   have hd2 : HasDerivAt (fun y => (a ^ 2 + 4 * y ^ 2) ^ 2) (16 * x * (a ^ 2 + 4 * x ^ 2)) x := by
     have hinner : HasDerivAt (fun y => a ^ 2 + 4 * y ^ 2) (8 * x) x := by
       have h0 := (hasDerivAt_const x (a ^ 2)).add ((hasDerivAt_pow 2 x).const_mul 4)
       have hv : (0 : ℝ) + 4 * ((2 : ℕ) * x ^ (2 - 1)) = 8 * x := by push_cast; ring
       rwa [hv] at h0
     have h0 := hinner.pow 2
     have hv : (2 : ℕ) * (a ^ 2 + 4 * x ^ 2) ^ (2 - 1) * (8 * x) = 16 * x * (a ^ 2 + 4 * x ^ 2) := by
       push_cast; ring
     rwa [hv] at h0
   have h0 := hd1.div hd2 (ngt (sq_pos_of_pos (hD_pos x)))
   have hDne : a ^ 2 + 4 * x ^ 2 ≠ 0 := ngt (hD_pos x)
   have hv : (-8 * (a ^ 2 + 4 * x ^ 2) ^ 2 - -(8 * x) * (16 * x * (a ^ 2 + 4 * x ^ 2))) /
       ((a ^ 2 + 4 * x ^ 2) ^ 2) ^ 2 = h'' x := by
     simp only [h'']; field_simp [hDne]; ring
   rwa [hv] at h0
 refine ⟨fun x => num' x * h x + num x * h' x, ?_, ?_⟩
 · intro x
   have hmul := (L128 (hnum x) (hnum' x) (hh x) (hh' x)).1
   have heq : (fun y => num y * h y) = gOne a := by
     ext y; unfold gOne; simp only [num, h, div_eq_mul_inv]
   rwa [heq] at hmul
 · intro x hAx
   refine ⟨num'' x * h x + 2 * num' x * h' x + num x * h'' x,
     (L128 (hnum x) (hnum' x) (hh x) (hh' x)).2, ?_⟩
   have hx0 : 0 ≤ x := le_trans hA0 hAx
   set D := a ^ 2 + 4 * A ^ 2
   have hD0 : 0 < D := by positivity
   have hDx : D ≤ a ^ 2 + 4 * x ^ 2 := by simp only [D]; nlinarith
   have hh0_b : |h x| ≤ 1 / D := by
     simp only [h]; rw [abs_inv, abs_of_pos (hD_pos x), ← one_div]
     exact odl hD0 hDx
   have hh2_b : |h'' x| ≤ 24 / D ^ 2 := by
     simp only [h'']
     rw [abs_div, abs_of_pos (pow_pos (hD_pos x) 3)]
     have hnum_le : |96 * x ^ 2 - 8 * a ^ 2| ≤ 24 * (a ^ 2 + 4 * x ^ 2) := by
       rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg a]
     calc |96 * x ^ 2 - 8 * a ^ 2| / (a ^ 2 + 4 * x ^ 2) ^ 3
         ≤ (24 * (a ^ 2 + 4 * x ^ 2)) / (a ^ 2 + 4 * x ^ 2) ^ 3 :=
           dlR hnum_le (by positivity)
       _ = 24 / (a ^ 2 + 4 * x ^ 2) ^ 2 := by field_simp [ngt (hD_pos x)]
       _ ≤ 24 / D ^ 2 := dlL (by norm_num) (sq_pos_of_pos hD0) (by nlinarith)
   have hh1_a : |h' x| ≤ 2 / (a * D) := by
     simp only [h']
     rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hx0,
       abs_of_pos (sq_pos_of_pos (hD_pos x))]
     have hamgm : 4 * a * x ≤ a ^ 2 + 4 * x ^ 2 := by nlinarith [sq_nonneg (a - 2 * x)]
     rw [div_le_div_iff₀ (sq_pos_of_pos (hD_pos x)) (mul_pos ha hD0)]
     nlinarith
   have hh1_b : |h' x| ≤ if A ≤ 0 then 2 / (a * D) else 2 / (max a A * D) := by
     split_ifs with hA_le0
     · exact hh1_a
     · have hA_pos : 0 < A := lt_of_not_ge hA_le0
       rcases le_total a A with haA | hAa
       · rw [max_eq_right haA]
         simp only [h']
         rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hx0,
           abs_of_pos (sq_pos_of_pos (hD_pos x))]
         rw [div_le_div_iff₀ (sq_pos_of_pos (hD_pos x)) (mul_pos hA_pos hD0)]
         have h4x2 : 4 * A * x ≤ a ^ 2 + 4 * x ^ 2 := by nlinarith [sq_nonneg a]
         nlinarith
       · rw [max_eq_left hAa]; exact hh1_a
   have hnums :
       |num x| ≤ (if A ≤ 0 then a ^ 2 + 2 * a else a ^ 2 / A + 2 * a) ∧
       |num' x| ≤ (if A ≤ 0 then a ^ 2 / 2 + 2 * a else a ^ 2 * (1 / A + 1 / A ^ 2) + 2 * a) ∧
       |num'' x| ≤ (if A ≤ 0 then a ^ 2 / 3 + 2 * a else a ^ 2 * (1 / A + 2 / A ^ 2 + 2 / A ^ 3) + 2 * a) := by
     split_ifs with hA_le0
     · refine ⟨?_, ?_, ?_⟩
       · calc |a ^ 2 * L80 x + 2 * a * cos x|
             ≤ a ^ 2 * |L80 x| + 2 * a * |cos x| := by
               have := abA (a ^ 2 * L80 x) (2 * a * cos x)
               rwa [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (by positivity : 0 < 2 * a)] at this
           _ ≤ a ^ 2 * 1 + 2 * a * 1 := add_le_add (mlL (L119 x) (sq_nonneg a))
               (mlL (abs_cos_le_one x) (by positivity))
           _ = a ^ 2 + 2 * a := by ring
       · calc |a ^ 2 * L113 x - 2 * a * sin x|
             ≤ a ^ 2 * |L113 x| + 2 * a * |sin x| := by
               have := abs_sub (a ^ 2 * L113 x) (2 * a * sin x)
               rwa [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (by positivity : 0 < 2 * a)] at this
           _ ≤ a ^ 2 * (1 / 2) + 2 * a * 1 := add_le_add
               (mlL (L120 x) (sq_nonneg a))
               (mlL (abs_sin_le_one x) (by positivity))
           _ = a ^ 2 / 2 + 2 * a := by ring
       · calc |a ^ 2 * L114 x - 2 * a * cos x|
             ≤ a ^ 2 * |L114 x| + 2 * a * |cos x| := by
               have := abs_sub (a ^ 2 * L114 x) (2 * a * cos x)
               rwa [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (by positivity : 0 < 2 * a)] at this
           _ ≤ a ^ 2 * (1 / 3) + 2 * a * 1 := add_le_add
               (mlL (L121 x) (sq_nonneg a))
               (mlL (abs_cos_le_one x) (by positivity))
           _ = a ^ 2 / 3 + 2 * a := by ring
     · have hA_pos : 0 < A := lt_of_not_ge hA_le0
       have haw := L124 hA_pos hAx
       refine ⟨?_, ?_, ?_⟩
       · calc |a ^ 2 * L80 x + 2 * a * cos x|
             ≤ a ^ 2 * |L80 x| + 2 * a * |cos x| := by
               have := abA (a ^ 2 * L80 x) (2 * a * cos x)
               rwa [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (by positivity : 0 < 2 * a)] at this
           _ ≤ a ^ 2 * (1 / A) + 2 * a * 1 := add_le_add
               (mlL haw.1 (sq_nonneg a))
               (mlL (abs_cos_le_one x) (by positivity))
           _ = a ^ 2 / A + 2 * a := by ring
       · calc |a ^ 2 * L113 x - 2 * a * sin x|
             ≤ a ^ 2 * |L113 x| + 2 * a * |sin x| := by
               have := abs_sub (a ^ 2 * L113 x) (2 * a * sin x)
               rwa [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (by positivity : 0 < 2 * a)] at this
           _ ≤ a ^ 2 * (1 / A + 1 / A ^ 2) + 2 * a * 1 := add_le_add
               (mlL haw.2.1 (sq_nonneg a))
               (mlL (abs_sin_le_one x) (by positivity))
           _ = a ^ 2 * (1 / A + 1 / A ^ 2) + 2 * a := by ring
       · calc |a ^ 2 * L114 x - 2 * a * cos x|
             ≤ a ^ 2 * |L114 x| + 2 * a * |cos x| := by
               have := abs_sub (a ^ 2 * L114 x) (2 * a * cos x)
               rwa [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (by positivity : 0 < 2 * a)] at this
           _ ≤ a ^ 2 * (1 / A + 2 / A ^ 2 + 2 / A ^ 3) + 2 * a * 1 := add_le_add
               (mlL haw.2.2 (sq_nonneg a))
               (mlL (abs_cos_le_one x) (by positivity))
           _ = a ^ 2 * (1 / A + 2 / A ^ 2 + 2 / A ^ 3) + 2 * a := by ring
   unfold L126
   dsimp only
   calc |num'' x * h x + 2 * num' x * h' x + num x * h'' x|
       ≤ |num'' x * h x + 2 * num' x * h' x| + |num x * h'' x| := abA _ _
     _ ≤ (|num'' x * h x| + |2 * num' x * h' x|) + |num x * h'' x| := add_le_add (abA _ _) le_rfl
     _ = |num'' x| * |h x| + 2 * |num' x| * |h' x| + |num x| * |h'' x| := by
         rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
     _ ≤ _ := add_le_add (add_le_add
         (mul_le_mul hnums.2.2 hh0_b (abn _) (le_trans (abn _) hnums.2.2))
         (mul_le_mul (mlL hnums.2.1 (by norm_num)) hh1_b (abn _)
           (mul_nonneg (by norm_num) (le_trans (abn _) hnums.2.1))))
         (mul_le_mul hnums.1 hh2_b (abn _) (le_trans (abn _) hnums.1))
lemma L130 {a lam A : ℝ} (ha : 0 < a) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hA0 : 0 ≤ A) :
   ∃ gm' : ℝ → ℝ,
     (∀ x : ℝ, HasDerivAt (gMix a lam) (gm' x) x) ∧
     (∀ x : ℝ, A ≤ x → ∃ d2, HasDerivAt gm' d2 x ∧ |d2| ≤ L127 a lam A) := by
 obtain ⟨g1', hg1, hg1'⟩ := L129 ha hA0
 refine ⟨fun x => (1 - lam) * L113 x + lam * g1' x, ?_, ?_⟩
 · intro x
   exact ((L117 x).const_mul (1 - lam)).add ((hg1 x).const_mul lam)
 · intro x hAx
   obtain ⟨d2_1, hd2_1, hbd_1⟩ := hg1' x hAx
   refine ⟨(1 - lam) * L114 x + lam * d2_1,
     ((L118 x).const_mul (1 - lam)).add (hd2_1.const_mul lam), ?_⟩
   have hsinc_b : |L114 x| ≤ L125 A := by
     unfold L125
     split_ifs with hA_le0
     · exact L121 x
     · exact le_min (L121 x) (L124 (lt_of_not_ge hA_le0) hAx).2.2
   unfold L127
   calc |(1 - lam) * L114 x + lam * d2_1|
       ≤ |(1 - lam) * L114 x| + |lam * d2_1| := abA _ _
     _ = (1 - lam) * |L114 x| + lam * |d2_1| := by
         rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
     _ ≤ (1 - lam) * L125 A + lam * L126 a A :=
         add_le_add (mlL hsinc_b (by linarith))
           (mlL hbd_1 hlam0)
noncomputable def L131 (d : ℕ) (t₀ : ℝ) : ℝ :=
 let N : ℝ := (d : ℝ) + 1
 let m0 : ℝ := (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) / 3
 if t₀ ≤ 0 then m0 else min m0 (N ^ 2 / sin t₀ + 2 * N / sin t₀ ^ 2 + 2 / sin t₀ ^ 3)
noncomputable def L132 (d : ℕ) (s t₀ t₁ : ℝ) : ℝ :=
 let N : ℝ := (d : ℝ) + 1
 let c := L19 s
 let st0 := if t₀ ≤ 0 then (0 : ℝ) else sin t₀
 let st1 := min (1 : ℝ) t₁
 let D := s ^ 2 + st0 ^ 2
 let n0 := s + c * st1
 let n1 := (s + c * N) * st1 + (s * N + c)
 let n2 := (s * (N ^ 2 + 1) + 2 * c * N) + (c * (N ^ 2 + 1) + 2 * s * N) * st1
 let h0 := 1 / D
 let h1 := if t₀ ≤ 0 then min (1 / (s * D)) (2 * st1 / D ^ 2)
           else min (min (1 / (s * D)) (2 * st1 / D ^ 2)) (2 / (st0 * D))
 let h2 := 10 / D ^ 2
 n2 * h0 + 2 * n1 * h1 + n0 * h2
lemma L133 (d : ℕ) :
   ∑ k ∈ Finset.range (d + 1), (2 * (k : ℝ) - (d : ℝ)) ^ 2 =
     (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) / 3 := by
 induction d with
 | zero => simp
 | succ d ih =>
   have hexp : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 =
       (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
     intro n; induction n with
     | zero => simp
     | succ m ihm => rw [sum_range_succ, ihm]; push_cast; ring
   have hlin : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
     intro n; induction n with
     | zero => simp
     | succ m ihm => rw [sum_range_succ, ihm]; push_cast; ring
   have hrew : ∀ k : ℕ, (2 * (k : ℝ) - ((d + 1 : ℕ) : ℝ)) ^ 2 =
       4 * (k : ℝ) ^ 2 - 4 * ((d + 1 : ℕ) : ℝ) * (k : ℝ) + ((d + 1 : ℕ) : ℝ) ^ 2 := fun k => by ring
   simp_rw [hrew]
   rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
     hexp (d + 1), hlin (d + 1), sum_const, card_range, nsmul_eq_mul]
   push_cast; ring
lemma L134 (d : ℕ) {t₀ : ℝ} (_ht0 : 0 ≤ t₀) (htpi : t₀ ≤ π / 2) :
   ∃ dr' : ℝ → ℝ,
     (∀ t : ℝ, HasDerivAt (Dreal d) (dr' t) t) ∧
     (∀ t ∈ Icc t₀ (π / 2), ∃ d2, HasDerivAt dr' d2 t ∧ |d2| ≤ L131 d t₀) := by
 let dr' : ℝ → ℝ := fun t =>
   ∑ k ∈ Finset.range (d + 1), -(2 * (k : ℝ) - (d : ℝ)) * sin ((2 * (k : ℝ) - (d : ℝ)) * t)
 let dr'' : ℝ → ℝ := fun t =>
   ∑ k ∈ Finset.range (d + 1), -((2 * (k : ℝ) - (d : ℝ)) ^ 2) * cos ((2 * (k : ℝ) - (d : ℝ)) * t)
 have hd1 : ∀ t : ℝ, HasDerivAt (Dreal d) (dr' t) t := by
   intro t
   unfold Dreal
   have hterm : ∀ k ∈ Finset.range (d + 1),
       HasDerivAt (fun x => cos ((2 * (k : ℝ) - (d : ℝ)) * x))
         (-(2 * (k : ℝ) - (d : ℝ)) * sin ((2 * (k : ℝ) - (d : ℝ)) * t)) t := by
     intro k _
     have h0 := (hasDerivAt_cos ((2 * (k : ℝ) - (d : ℝ)) * t)).comp t
       ((hasDerivAt_id t).const_mul (2 * (k : ℝ) - (d : ℝ)))
     have hv : -sin ((2 * (k : ℝ) - (d : ℝ)) * t) * ((2 * (k : ℝ) - (d : ℝ)) * 1) =
         -(2 * (k : ℝ) - (d : ℝ)) * sin ((2 * (k : ℝ) - (d : ℝ)) * t) := by ring
     rwa [hv] at h0
   simpa only [dr'] using HasDerivAt.fun_sum hterm
 have hd2 : ∀ t : ℝ, HasDerivAt dr' (dr'' t) t := by
   intro t
   have hterm : ∀ k ∈ Finset.range (d + 1),
       HasDerivAt (fun x => -(2 * (k : ℝ) - (d : ℝ)) * sin ((2 * (k : ℝ) - (d : ℝ)) * x))
         (-((2 * (k : ℝ) - (d : ℝ)) ^ 2) * cos ((2 * (k : ℝ) - (d : ℝ)) * t)) t := by
     intro k _
     have h0 := ((hasDerivAt_sin ((2 * (k : ℝ) - (d : ℝ)) * t)).comp t
       ((hasDerivAt_id t).const_mul (2 * (k : ℝ) - (d : ℝ)))).const_mul (-(2 * (k : ℝ) - (d : ℝ)))
     have hv : -(2 * (k : ℝ) - (d : ℝ)) * (cos ((2 * (k : ℝ) - (d : ℝ)) * t) *
         ((2 * (k : ℝ) - (d : ℝ)) * 1)) =
         -((2 * (k : ℝ) - (d : ℝ)) ^ 2) * cos ((2 * (k : ℝ) - (d : ℝ)) * t) := by ring
     rwa [hv] at h0
   simpa only [dr', dr''] using HasDerivAt.fun_sum hterm
 refine ⟨dr', hd1, fun t ht => ⟨dr'' t, hd2 t, ?_⟩⟩
 have hglob : |dr'' t| ≤ (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) / 3 := by
   rw [← L133 d]
   calc |∑ k ∈ Finset.range (d + 1), -((2 * (k : ℝ) - (d : ℝ)) ^ 2) * cos ((2 * (k : ℝ) - (d : ℝ)) * t)|
       ≤ ∑ k ∈ Finset.range (d + 1), |-((2 * (k : ℝ) - (d : ℝ)) ^ 2) * cos ((2 * (k : ℝ) - (d : ℝ)) * t)| :=
         abs_sum_le_sum_abs _ _
     _ ≤ ∑ k ∈ Finset.range (d + 1), (2 * (k : ℝ) - (d : ℝ)) ^ 2 := by
         refine sum_le_sum fun k _ => ?_
         rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
         exact mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one _)
 unfold L131; dsimp only
 split_ifs with h0
 · exact hglob
 · refine le_min hglob ?_
   have ht0_pos : 0 < t₀ := lt_of_not_ge h0
   have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht.1
   have hst0_pos : 0 < sin t₀ := sin_pos_of_pos_of_lt_pi ht0_pos (by linarith [pi_pos])
   have hst_ge : sin t₀ ≤ sin t :=
     sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht.2 ht.1
   have hst_pos : 0 < sin t := lt_of_lt_of_le hst0_pos hst_ge
   set N : ℝ := (d : ℝ) + 1
   have hu : HasDerivAt (fun x => sin (N * x)) (N * cos (N * t)) t := by
     have h0 := (hasDerivAt_sin (N * t)).comp t ((hasDerivAt_id t).const_mul N)
     have hv : cos (N * t) * (N * 1) = N * cos (N * t) := by ring
     rwa [hv] at h0
   have hu' : HasDerivAt (fun x => N * cos (N * x)) (-(N ^ 2) * sin (N * t)) t := by
     have h0 := ((hasDerivAt_cos (N * t)).comp t ((hasDerivAt_id t).const_mul N)).const_mul N
     have hv : N * (-sin (N * t) * (N * 1)) = -(N ^ 2) * sin (N * t) := by ring
     rwa [hv] at h0
   have hv : HasDerivAt (fun x => (sin x)⁻¹) (-cos t / sin t ^ 2) t :=
     (hasDerivAt_sin t).inv (ngt hst_pos)
   have hv' : HasDerivAt (fun x => -cos x / sin x ^ 2)
       ((1 + cos t ^ 2) / sin t ^ 3) t := by
     have hnum : HasDerivAt (fun x => -cos x) (sin t) t := by
       have h0 := (hasDerivAt_cos t).neg
       have hv0 : -(-sin t) = sin t := by ring
       rwa [hv0] at h0
     have hden : HasDerivAt (fun x => sin x ^ 2) (2 * sin t * cos t) t := by
       have h0 := (hasDerivAt_sin t).pow 2
       have hv0 : (2 : ℕ) * sin t ^ (2 - 1) * cos t = 2 * sin t * cos t := by
         push_cast; ring
       rwa [hv0] at h0
     have hq := hnum.div hden (ngt (sq_pos_of_pos hst_pos))
     have htrig := sin_sq_add_cos_sq t
     have hne := ngt hst_pos
     have hv0 : (sin t * sin t ^ 2 - (-cos t) * (2 * sin t * cos t)) /
         (sin t ^ 2) ^ 2 = (1 + cos t ^ 2) / sin t ^ 3 := by
       field_simp [hne]; nlinarith [htrig]
     rwa [hv0] at hq
   have hprod2 : HasDerivAt (fun x => N * cos (N * x) * (sin x)⁻¹ +
       sin (N * x) * (-cos x / sin x ^ 2))
       ((-(N ^ 2) * sin (N * t)) * (sin t)⁻¹ +
         2 * (N * cos (N * t)) * (-cos t / sin t ^ 2) +
         sin (N * t) * ((1 + cos t ^ 2) / sin t ^ 3)) t := by
     have h0 := (hu'.mul hv).add (hu.mul hv')
     have hv0 : -(N ^ 2) * sin (N * t) * (sin t)⁻¹ +
         N * cos (N * t) * (-cos t / sin t ^ 2) +
         (N * cos (N * t) * (-cos t / sin t ^ 2) +
           sin (N * t) * ((1 + cos t ^ 2) / sin t ^ 3)) =
         (-(N ^ 2) * sin (N * t)) * (sin t)⁻¹ +
           2 * (N * cos (N * t)) * (-cos t / sin t ^ 2) +
           sin (N * t) * ((1 + cos t ^ 2) / sin t ^ 3) := by ring
     rwa [hv0] at h0
   have hev1 : dr' =ᶠ[nhds t] (fun x => N * cos (N * x) * (sin x)⁻¹ +
       sin (N * x) * (-cos x / sin x ^ 2)) := by
     have hopen : Set.Ioo (0 : ℝ) π ∈ nhds t := Ioo_mem_nhds ht_pos (by linarith [ht.2, pi_pos])
     filter_upwards [hopen] with x hx
     have hsx : sin x ≠ 0 := ngt (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
     have hu_x : HasDerivAt (fun y => sin (N * y)) (N * cos (N * x)) x := by
       have h0 := (hasDerivAt_sin (N * x)).comp x ((hasDerivAt_id x).const_mul N)
       have hv0 : cos (N * x) * (N * 1) = N * cos (N * x) := by ring
       rwa [hv0] at h0
     have hv_x : HasDerivAt (fun y => (sin y)⁻¹) (-cos x / sin x ^ 2) x :=
       (hasDerivAt_sin x).inv hsx
     have hev_x : Dreal d =ᶠ[nhds x] (fun y => sin (N * y) * (sin y)⁻¹) := by
       filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
       rw [L45 (ngt (sin_pos_of_pos_of_lt_pi hy.1 hy.2)), div_eq_mul_inv]
     exact (hd1 x).unique ((hu_x.mul hv_x).congr_of_eventuallyEq hev_x)
   have hdr2_eq : dr'' t = (-(N ^ 2) * sin (N * t)) * (sin t)⁻¹ +
       2 * (N * cos (N * t)) * (-cos t / sin t ^ 2) +
       sin (N * t) * ((1 + cos t ^ 2) / sin t ^ 3) :=
     (hd2 t).unique (hprod2.congr_of_eventuallyEq hev1)
   rw [hdr2_eq]
   have h1 : 1 / sin t ≤ 1 / sin t₀ := odl hst0_pos hst_ge
   have h2 : 1 / sin t ^ 2 ≤ 1 / sin t₀ ^ 2 :=
     odl (sq_pos_of_pos hst0_pos) (by nlinarith)
   have h3 : 1 / sin t ^ 3 ≤ 1 / sin t₀ ^ 3 :=
     odl (pow_pos hst0_pos 3) (pow_le_pow_left₀ (llt hst0_pos) hst_ge 3)
   have hb1 : |(-(N ^ 2) * sin (N * t)) * (sin t)⁻¹| ≤ N ^ 2 / sin t₀ := by
     rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg N), abs_inv, abs_of_pos hst_pos, ← div_eq_mul_inv]
     calc N ^ 2 * |sin (N * t)| / sin t ≤ N ^ 2 * 1 / sin t :=
           dlR (mlL (abs_sin_le_one _) (sq_nonneg N)) (llt hst_pos)
       _ = N ^ 2 * (1 / sin t) := by ring
       _ ≤ N ^ 2 * (1 / sin t₀) := mlL h1 (sq_nonneg N)
       _ = N ^ 2 / sin t₀ := by ring
   have hb2 : |2 * (N * cos (N * t)) * (-cos t / sin t ^ 2)| ≤ 2 * N / sin t₀ ^ 2 := by
     rw [abs_mul, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
       abs_of_pos (by positivity : 0 < N), abs_of_pos (sq_pos_of_pos hst_pos)]
     have hc1 := abs_cos_le_one (N * t)
     have hc2 := abs_cos_le_one t
     have hprod_le : |cos (N * t)| * |cos t| ≤ 1 := by nlinarith [abn (cos (N * t)), abn (cos t)]
     calc 2 * (N * |cos (N * t)|) * (|cos t| / sin t ^ 2)
         = 2 * N * (|cos (N * t)| * |cos t|) * (1 / sin t ^ 2) := by ring
       _ ≤ 2 * N * 1 * (1 / sin t₀ ^ 2) := by
           have : 2 * N * (|cos (N * t)| * |cos t|) ≤ 2 * N * 1 :=
             mlL hprod_le (by positivity)
           exact mul_le_mul this h2 (by positivity) (by positivity)
       _ = 2 * N / sin t₀ ^ 2 := by ring
   have hb3 : |sin (N * t) * ((1 + cos t ^ 2) / sin t ^ 3)| ≤ 2 / sin t₀ ^ 3 := by
     rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 + cos t ^ 2),
       abs_of_pos (pow_pos hst_pos 3)]
     have hc2 : 1 + cos t ^ 2 ≤ 2 := by nlinarith [cos_sq_add_sin_sq t, sq_nonneg (sin t)]
     calc |sin (N * t)| * ((1 + cos t ^ 2) / sin t ^ 3)
         ≤ 1 * (2 / sin t ^ 3) :=
           mul_le_mul (abs_sin_le_one _) (dlR hc2 (by positivity))
             (by positivity) zero_le_one
       _ = 2 * (1 / sin t ^ 3) := by ring
       _ ≤ 2 * (1 / sin t₀ ^ 3) := mlL h3 (by norm_num)
       _ = 2 / sin t₀ ^ 3 := by ring
   calc |(-(N ^ 2) * sin (N * t)) * (sin t)⁻¹ +
         2 * (N * cos (N * t)) * (-cos t / sin t ^ 2) +
         sin (N * t) * ((1 + cos t ^ 2) / sin t ^ 3)|
       ≤ |(-(N ^ 2) * sin (N * t)) * (sin t)⁻¹ +
         2 * (N * cos (N * t)) * (-cos t / sin t ^ 2)| +
         |sin (N * t) * ((1 + cos t ^ 2) / sin t ^ 3)| := abA _ _
     _ ≤ (|(-(N ^ 2) * sin (N * t)) * (sin t)⁻¹| +
         |2 * (N * cos (N * t)) * (-cos t / sin t ^ 2)|) +
         |sin (N * t) * ((1 + cos t ^ 2) / sin t ^ 3)| := add_le_add (abA _ _) le_rfl
     _ ≤ N ^ 2 / sin t₀ + 2 * N / sin t₀ ^ 2 + 2 / sin t₀ ^ 3 := by linarith
lemma L135 (d : ℕ) {s t₀ t₁ : ℝ} (hs : 0 < s)
   (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1pi : t₁ ≤ π / 2) :
   ∃ tr' : ℝ → ℝ,
     (∀ t : ℝ, HasDerivAt (L47 d s) (tr' t) t) ∧
     (∀ t ∈ Icc t₀ t₁, ∃ d2, HasDerivAt tr' d2 t ∧ |d2| ≤ L132 d s t₀ t₁) := by
 set N : ℝ := (d : ℝ) + 1
 set c := L19 s
 have hc_pos : 0 < c := lt_trans zero_lt_one (L22 hs)
 let num : ℝ → ℝ := fun t => s * cos t * cos (N * t) - c * sin t * sin (N * t)
 let num' : ℝ → ℝ := fun t => -(s + c * N) * sin t * cos (N * t) -
     (s * N + c) * cos t * sin (N * t)
 let num'' : ℝ → ℝ := fun t => -(s * (N ^ 2 + 1) + 2 * c * N) * cos t * cos (N * t) +
     (c * (N ^ 2 + 1) + 2 * s * N) * sin t * sin (N * t)
 let h : ℝ → ℝ := fun t => (s ^ 2 + sin t ^ 2)⁻¹
 let h' : ℝ → ℝ := fun t => -(2 * sin t * cos t) / (s ^ 2 + sin t ^ 2) ^ 2
 let h'' : ℝ → ℝ := fun t =>
     (8 * sin t ^ 2 * cos t ^ 2 -
      2 * (cos t ^ 2 - sin t ^ 2) * (s ^ 2 + sin t ^ 2)) /
       (s ^ 2 + sin t ^ 2) ^ 3
 have hD_pos : ∀ t : ℝ, 0 < s ^ 2 + sin t ^ 2 := fun t => by positivity
 have hnum : ∀ t : ℝ, HasDerivAt num (num' t) t := fun t => by
   have hc1 := hasDerivAt_cos t
   have hs1 := hasDerivAt_sin t
   have hcN : HasDerivAt (fun x => cos (N * x)) (-N * sin (N * t)) t := by
     have h0 := (hasDerivAt_cos (N * t)).comp t ((hasDerivAt_id t).const_mul N)
     have hv : -sin (N * t) * (N * 1) = -N * sin (N * t) := by ring
     rwa [hv] at h0
   have hsN : HasDerivAt (fun x => sin (N * x)) (N * cos (N * t)) t := by
     have h0 := (hasDerivAt_sin (N * t)).comp t ((hasDerivAt_id t).const_mul N)
     have hv : cos (N * t) * (N * 1) = N * cos (N * t) := by ring
     rwa [hv] at h0
   have h0 := ((hc1.const_mul s).mul hcN).sub ((hs1.const_mul c).mul hsN)
   have hv : s * (-sin t) * cos (N * t) + s * cos t * (-N * sin (N * t)) -
       (c * cos t * sin (N * t) + c * sin t * (N * cos (N * t))) = num' t := by
     simp only [num']; ring
   rwa [hv] at h0
 have hnum' : ∀ t : ℝ, HasDerivAt num' (num'' t) t := fun t => by
   have hc1 := hasDerivAt_cos t
   have hs1 := hasDerivAt_sin t
   have hcN : HasDerivAt (fun x => cos (N * x)) (-N * sin (N * t)) t := by
     have h0 := (hasDerivAt_cos (N * t)).comp t ((hasDerivAt_id t).const_mul N)
     have hv : -sin (N * t) * (N * 1) = -N * sin (N * t) := by ring
     rwa [hv] at h0
   have hsN : HasDerivAt (fun x => sin (N * x)) (N * cos (N * t)) t := by
     have h0 := (hasDerivAt_sin (N * t)).comp t ((hasDerivAt_id t).const_mul N)
     have hv : cos (N * t) * (N * 1) = N * cos (N * t) := by ring
     rwa [hv] at h0
   have h0 := ((hs1.const_mul (-(s + c * N))).mul hcN).sub ((hc1.const_mul (s * N + c)).mul hsN)
   have hv : -(s + c * N) * cos t * cos (N * t) +
       -(s + c * N) * sin t * (-N * sin (N * t)) -
       ((s * N + c) * (-sin t) * sin (N * t) +
        (s * N + c) * cos t * (N * cos (N * t))) = num'' t := by
     simp only [num'']; ring
   rwa [hv] at h0
 have hh : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t => by
   have hsin2 : HasDerivAt (fun x => s ^ 2 + sin x ^ 2) (2 * sin t * cos t) t := by
     have h0 := (hasDerivAt_const t (s ^ 2)).add ((hasDerivAt_sin t).pow 2)
     have hv : (0 : ℝ) + (2 : ℕ) * sin t ^ (2 - 1) * cos t = 2 * sin t * cos t := by
       push_cast; ring
     rwa [hv] at h0
   exact hsin2.inv (ngt (hD_pos t))
 have hh' : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t => by
   have hd1 : HasDerivAt (fun x => -(2 * sin x * cos x))
       (-2 * (cos t ^ 2 - sin t ^ 2)) t := by
     have h0 := (((hasDerivAt_sin t).const_mul 2).mul (hasDerivAt_cos t)).neg
     have hv : -(2 * cos t * cos t + 2 * sin t * (-sin t)) =
         -2 * (cos t ^ 2 - sin t ^ 2) := by ring
     rwa [hv] at h0
   have hd2 : HasDerivAt (fun x => (s ^ 2 + sin x ^ 2) ^ 2)
       (4 * sin t * cos t * (s ^ 2 + sin t ^ 2)) t := by
     have hinner : HasDerivAt (fun x => s ^ 2 + sin x ^ 2) (2 * sin t * cos t) t := by
       have h0 := (hasDerivAt_const t (s ^ 2)).add ((hasDerivAt_sin t).pow 2)
       have hv : (0 : ℝ) + (2 : ℕ) * sin t ^ (2 - 1) * cos t = 2 * sin t * cos t := by
         push_cast; ring
       rwa [hv] at h0
     have h0 := hinner.pow 2
     have hv : (2 : ℕ) * (s ^ 2 + sin t ^ 2) ^ (2 - 1) * (2 * sin t * cos t) =
         4 * sin t * cos t * (s ^ 2 + sin t ^ 2) := by push_cast; ring
     rwa [hv] at h0
   have h0 := hd1.div hd2 (ngt (sq_pos_of_pos (hD_pos t)))
   have hDne : s ^ 2 + sin t ^ 2 ≠ 0 := ngt (hD_pos t)
   have hv : (-2 * (cos t ^ 2 - sin t ^ 2) * (s ^ 2 + sin t ^ 2) ^ 2 -
       -(2 * sin t * cos t) * (4 * sin t * cos t * (s ^ 2 + sin t ^ 2))) /
       ((s ^ 2 + sin t ^ 2) ^ 2) ^ 2 = h'' t := by
     simp only [h'']; field_simp [hDne]; ring
   rwa [hv] at h0
 refine ⟨fun t => num' t * h t + num t * h' t, ?_, ?_⟩
 · intro t
   have hmul := (L128 (hnum t) (hnum' t) (hh t) (hh' t)).1
   have heq : (fun x => num x * h x) = L47 d s := by
     ext x; unfold L47; simp only [num, h, N, c, div_eq_mul_inv]
   rwa [heq] at hmul
 · intro t ht
   refine ⟨num'' t * h t + 2 * num' t * h' t + num t * h'' t,
     (L128 (hnum t) (hnum' t) (hh t) (hh' t)).2, ?_⟩
   have ht_nn : 0 ≤ t := le_trans ht0 ht.1
   have ht_pi : t ≤ π / 2 := le_trans ht.2 ht1pi
   have hst_nn : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht_nn (by linarith [pi_pos])
   have hst_le1 : sin t ≤ min 1 t₁ :=
     le_min (Real.sin_le_one t) (le_trans (Real.sin_le ht_nn) ht.2)
   set st0 := if t₀ ≤ 0 then (0 : ℝ) else sin t₀
   set st1 := min (1 : ℝ) t₁
   set D := s ^ 2 + st0 ^ 2
   have hst0_nn : 0 ≤ st0 := by
     simp only [st0]; split_ifs with h0
     · exact le_rfl
     · exact sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])
   have hst0_le : st0 ≤ sin t := by
     simp only [st0]; split_ifs with h0
     · exact hst_nn
     · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht_pi ht.1
   have hD_le : D ≤ s ^ 2 + sin t ^ 2 := by simp only [D]; nlinarith
   have hD0 : 0 < D := by positivity
   have hn0 : |num t| ≤ s + c * st1 := by
     calc |s * cos t * cos (N * t) - c * sin t * sin (N * t)|
         ≤ |s * cos t * cos (N * t)| + |c * sin t * sin (N * t)| := abs_sub _ _
       _ = s * |cos t| * |cos (N * t)| + c * sin t * |sin (N * t)| := by
           rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hc_pos, abs_of_nonneg hst_nn]
       _ ≤ s * 1 * 1 + c * st1 * 1 := by
           refine add_le_add ?_ ?_
           · have : |cos t| * |cos (N * t)| ≤ 1 := by
               nlinarith [abs_cos_le_one t, abs_cos_le_one (N * t), abn (cos t), abn (cos (N * t))]
             nlinarith
           · have : sin t * |sin (N * t)| ≤ st1 * 1 :=
               mul_le_mul hst_le1 (abs_sin_le_one _) (abn _) (le_trans hst_nn hst_le1)
             nlinarith
       _ = s + c * st1 := by ring
   have hn1 : |num' t| ≤ (s + c * N) * st1 + (s * N + c) := by
     calc |-(s + c * N) * sin t * cos (N * t) - (s * N + c) * cos t * sin (N * t)|
         ≤ |-(s + c * N) * sin t * cos (N * t)| + |(s * N + c) * cos t * sin (N * t)| := abs_sub _ _
       _ = (s + c * N) * sin t * |cos (N * t)| + (s * N + c) * |cos t| * |sin (N * t)| := by
           rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < s + c * N),
             abs_of_nonneg hst_nn, abs_of_pos (by positivity : 0 < s * N + c)]
       _ ≤ (s + c * N) * st1 * 1 + (s * N + c) * 1 * 1 := by
           refine add_le_add ?_ ?_
           · have : sin t * |cos (N * t)| ≤ st1 * 1 :=
               mul_le_mul hst_le1 (abs_cos_le_one _) (abn _) (le_trans hst_nn hst_le1)
             nlinarith [show 0 < s + c * N by positivity]
           · have : |cos t| * |sin (N * t)| ≤ 1 := by
               nlinarith [abs_cos_le_one t, abs_sin_le_one (N * t), abn (cos t), abn (sin (N * t))]
             nlinarith [show 0 < s * N + c by positivity]
       _ = (s + c * N) * st1 + (s * N + c) := by ring
   have hn2 : |num'' t| ≤ (s * (N ^ 2 + 1) + 2 * c * N) + (c * (N ^ 2 + 1) + 2 * s * N) * st1 := by
     calc |-(s * (N ^ 2 + 1) + 2 * c * N) * cos t * cos (N * t) +
           (c * (N ^ 2 + 1) + 2 * s * N) * sin t * sin (N * t)|
         ≤ |-(s * (N ^ 2 + 1) + 2 * c * N) * cos t * cos (N * t)| +
           |(c * (N ^ 2 + 1) + 2 * s * N) * sin t * sin (N * t)| := abA _ _
       _ = (s * (N ^ 2 + 1) + 2 * c * N) * |cos t| * |cos (N * t)| +
           (c * (N ^ 2 + 1) + 2 * s * N) * sin t * |sin (N * t)| := by
           rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
             abs_of_pos (by positivity : 0 < s * (N ^ 2 + 1) + 2 * c * N),
             abs_of_pos (by positivity : 0 < c * (N ^ 2 + 1) + 2 * s * N),
             abs_of_nonneg hst_nn]
       _ ≤ (s * (N ^ 2 + 1) + 2 * c * N) * 1 * 1 + (c * (N ^ 2 + 1) + 2 * s * N) * st1 * 1 := by
           refine add_le_add ?_ ?_
           · have : |cos t| * |cos (N * t)| ≤ 1 := by
               nlinarith [abs_cos_le_one t, abs_cos_le_one (N * t), abn (cos t), abn (cos (N * t))]
             nlinarith [show 0 < s * (N ^ 2 + 1) + 2 * c * N by positivity]
           · have : sin t * |sin (N * t)| ≤ st1 * 1 :=
               mul_le_mul hst_le1 (abs_sin_le_one _) (abn _) (le_trans hst_nn hst_le1)
             nlinarith [show 0 < c * (N ^ 2 + 1) + 2 * s * N by positivity]
       _ = (s * (N ^ 2 + 1) + 2 * c * N) + (c * (N ^ 2 + 1) + 2 * s * N) * st1 := by ring
   have hh0_b : |h t| ≤ 1 / D := by
     simp only [h]; rw [abs_inv, abs_of_pos (hD_pos t), ← one_div]
     exact odl hD0 hD_le
   have hh1_a : |h' t| ≤ 1 / (s * D) := by
     simp only [h']
     rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
       abs_of_nonneg hst_nn, abs_of_pos (sq_pos_of_pos (hD_pos t))]
     have hamgm : 2 * s * sin t ≤ s ^ 2 + sin t ^ 2 := by nlinarith [sq_nonneg (s - sin t)]
     have hnum_le : 2 * sin t * |cos t| ≤ 2 * sin t :=
       mul_le_of_le_one_right (by positivity) (abs_cos_le_one t)
     rw [div_le_div_iff₀ (sq_pos_of_pos (hD_pos t)) (mul_pos hs hD0)]
     calc 2 * sin t * |cos t| * (s * D)
         ≤ 2 * sin t * (s * D) := mlR hnum_le (llt (mul_pos hs hD0))
       _ = (2 * s * sin t) * D := by ring
       _ ≤ (s ^ 2 + sin t ^ 2) * (s ^ 2 + sin t ^ 2) :=
           mul_le_mul hamgm hD_le (llt hD0) (llt (hD_pos t))
       _ = 1 * (s ^ 2 + sin t ^ 2) ^ 2 := by ring
   have hh1_b : |h' t| ≤ 2 * st1 / D ^ 2 := by
     simp only [h']
     rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
       abs_of_nonneg hst_nn, abs_of_pos (sq_pos_of_pos (hD_pos t))]
     have hnum_le : 2 * sin t * |cos t| ≤ 2 * st1 := by
       have := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * sin t) (abs_cos_le_one t)
       linarith
     exact div_le_div₀ (by linarith [hst_nn, hst_le1]) hnum_le (sq_pos_of_pos hD0) (by nlinarith)
   have hh1_all : |h' t| ≤ if t₀ ≤ 0 then min (1 / (s * D)) (2 * st1 / D ^ 2)
       else min (min (1 / (s * D)) (2 * st1 / D ^ 2)) (2 / (st0 * D)) := by
     split_ifs with h0
     · exact le_min hh1_a hh1_b
     · refine le_min (le_min hh1_a hh1_b) ?_
       have hst0_pos : 0 < st0 := by
         simp only [st0, if_neg h0]
         exact sin_pos_of_pos_of_lt_pi (lt_of_not_ge h0) (by linarith [pi_pos])
       simp only [h']
       rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
         abs_of_nonneg hst_nn, abs_of_pos (sq_pos_of_pos (hD_pos t))]
       have hnum_le : 2 * sin t * |cos t| ≤ 2 * sin t :=
         mul_le_of_le_one_right (by positivity) (abs_cos_le_one t)
       have hst_sq : st0 * sin t ≤ s ^ 2 + sin t ^ 2 := by nlinarith [sq_nonneg s]
       rw [div_le_div_iff₀ (sq_pos_of_pos (hD_pos t)) (mul_pos hst0_pos hD0)]
       calc 2 * sin t * |cos t| * (st0 * D)
           ≤ 2 * sin t * (st0 * D) := mlR hnum_le (llt (mul_pos hst0_pos hD0))
         _ = 2 * ((st0 * sin t) * D) := by ring
         _ ≤ 2 * ((s ^ 2 + sin t ^ 2) * (s ^ 2 + sin t ^ 2)) :=
             mlL (mul_le_mul hst_sq hD_le (llt hD0) (llt (hD_pos t))) (by norm_num)
         _ = 2 * (s ^ 2 + sin t ^ 2) ^ 2 := by ring
   have hh2_b : |h'' t| ≤ 10 / D ^ 2 := by
     simp only [h'']
     have hDt := hD_pos t
     rw [abs_div, abs_of_pos (pow_pos hDt 3)]
     have hnum_le : |8 * sin t ^ 2 * cos t ^ 2 -
         2 * (cos t ^ 2 - sin t ^ 2) * (s ^ 2 + sin t ^ 2)| ≤
         10 * (s ^ 2 + sin t ^ 2) := by
       have htrig := cos_sq_add_sin_sq t
       have hc2 : cos t ^ 2 ≤ 1 := by linarith [sq_nonneg (sin t)]
       have hs2_le : sin t ^ 2 ≤ s ^ 2 + sin t ^ 2 := by linarith [sq_nonneg s]
       have hdiff_abs : |cos t ^ 2 - sin t ^ 2| ≤ 1 := by
         rw [abs_le]; constructor <;> linarith [sq_nonneg (cos t), sq_nonneg (sin t)]
       have h1 : |8 * sin t ^ 2 * cos t ^ 2| ≤ 8 * (s ^ 2 + sin t ^ 2) := by
         rw [abs_of_nonneg (by positivity)]
         calc 8 * sin t ^ 2 * cos t ^ 2 ≤ 8 * sin t ^ 2 * 1 :=
               mlL hc2 (by positivity)
           _ = 8 * sin t ^ 2 := by ring
           _ ≤ 8 * (s ^ 2 + sin t ^ 2) := by linarith
       have h2 : |2 * (cos t ^ 2 - sin t ^ 2) * (s ^ 2 + sin t ^ 2)| ≤
           2 * (s ^ 2 + sin t ^ 2) := by
         rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hDt]
         have := mlR (mlL hdiff_abs (by norm_num : (0 : ℝ) ≤ 2)) (llt hDt)
         linarith
       exact le_trans (abs_sub _ _) (by linarith)
     calc |8 * sin t ^ 2 * cos t ^ 2 -
           2 * (cos t ^ 2 - sin t ^ 2) * (s ^ 2 + sin t ^ 2)| /
           (s ^ 2 + sin t ^ 2) ^ 3
         ≤ (10 * (s ^ 2 + sin t ^ 2)) / (s ^ 2 + sin t ^ 2) ^ 3 :=
           dlR hnum_le (by positivity)
       _ = 10 / (s ^ 2 + sin t ^ 2) ^ 2 := by field_simp [ngt hDt]
       _ ≤ 10 / D ^ 2 := dlL (by norm_num) (sq_pos_of_pos hD0) (by nlinarith)
   unfold L132; dsimp only
   calc |num'' t * h t + 2 * num' t * h' t + num t * h'' t|
       ≤ |num'' t * h t + 2 * num' t * h' t| + |num t * h'' t| := abA _ _
     _ ≤ (|num'' t * h t| + |2 * num' t * h' t|) + |num t * h'' t| := add_le_add (abA _ _) le_rfl
     _ = |num'' t| * |h t| + 2 * |num' t| * |h' t| + |num t| * |h'' t| := by
         rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
     _ ≤ _ := add_le_add (add_le_add
         (mul_le_mul hn2 hh0_b (abn _) (le_trans (abn _) hn2))
         (mul_le_mul (mlL hn1 (by norm_num)) hh1_all (abn _)
           (mul_nonneg (by norm_num) (le_trans (abn _) hn1))))
         (mul_le_mul hn0 hh2_b (abn _) (le_trans (abn _) hn0))
lemma L136 {x y : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n)
   (h : x ^ m ≤ y ^ n) : x ^ ((m : ℝ) / (n : ℝ)) ≤ y := by
 have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
 have h1 : (x ^ m) ^ (1 / (n : ℝ)) ≤ (y ^ n) ^ (1 / (n : ℝ)) :=
   rpl (pow_nonneg hx m) h (by positivity)
 have hL : (x ^ m) ^ (1 / (n : ℝ)) = x ^ ((m : ℝ) / (n : ℝ)) := by
   rw [← rpow_natCast x m, ← rpow_mul hx]; ring_nf
 have hR : (y ^ n) ^ (1 / (n : ℝ)) = y := by
   rw [← rpow_natCast y n, ← rpow_mul hy, mul_one_div_cancel (ngt hn_pos), rpow_one]
 linarith
lemma L137 {x y : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n)
   (h : y ^ n ≤ x ^ m) : y ≤ x ^ ((m : ℝ) / (n : ℝ)) := by
 have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
 have h1 : (y ^ n) ^ (1 / (n : ℝ)) ≤ (x ^ m) ^ (1 / (n : ℝ)) :=
   rpl (pow_nonneg hy n) h (by positivity)
 have hL : (y ^ n) ^ (1 / (n : ℝ)) = y := by
   rw [← rpow_natCast y n, ← rpow_mul hy, mul_one_div_cancel (ngt hn_pos), rpow_one]
 have hR : (x ^ m) ^ (1 / (n : ℝ)) = x ^ ((m : ℝ) / (n : ℝ)) := by
   rw [← rpow_natCast x m, ← rpow_mul hx]; ring_nf
 linarith
lemma L138 (a b : ℕ) (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
 have hmod := Nat.div_add_mod (a + b - 1) b
 have hlt := Nat.mod_lt (a + b - 1) hb
 have hcomm : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
 omega
lemma L139 (a b : ℕ) (hb : 0 < b) :
   (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
 have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
 rw [div_le_iff₀ hb']
 exact_mod_cast L138 a b hb
lemma L140 (a b : ℕ) (hb : 0 < b) :
   (((a / b : ℕ) : ℝ)) ≤ (a : ℝ) / (b : ℝ) ∧
   (a : ℝ) / (b : ℝ) < (((a / b : ℕ) : ℝ)) + 1 := by
 have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
 have hmod := Nat.div_add_mod a b
 have hlt := Nat.mod_lt a hb
 have hcomm : b * (a / b) = (a / b) * b := Nat.mul_comm _ _
 constructor
 · rw [le_div_iff₀ hb']
   have : (a / b) * b ≤ a := by omega
   exact_mod_cast this
 · rw [div_lt_iff₀ hb']
   have : a < (a / b + 1) * b := by
     have : (a / b + 1) * b = (a / b) * b + b := Nat.succ_mul _ _
     omega
   exact_mod_cast this
lemma L141 (a : ℤ) (b : ℕ) (hb : 0 < b) :
   |(((a / (b : ℤ) : ℤ) : ℝ)) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
 have hb_int : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
 have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
 have hmod : (b : ℤ) * (a / (b : ℤ)) + a % (b : ℤ) = a := Int.mul_ediv_add_emod a (b : ℤ)
 have hr0 : (0 : ℤ) ≤ a % (b : ℤ) := Int.emod_nonneg a (ngt hb_int)
 have hr1 : a % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos a hb_int
 have hmod_r : (b : ℝ) * ((a / (b : ℤ) : ℤ) : ℝ) + ((a % (b : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
   exact_mod_cast hmod
 have hr0_r : (0 : ℝ) ≤ ((a % (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast hr0
 have hr1_r : ((a % (b : ℤ) : ℤ) : ℝ) < (b : ℝ) := by exact_mod_cast hr1
 have hdiff : ((a / (b : ℤ) : ℤ) : ℝ) - (a : ℝ) / (b : ℝ) = -(((a % (b : ℤ) : ℤ) : ℝ) / (b : ℝ)) := by
   field_simp [ngt hb']; linarith
 rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hr0_r (llt hb')), div_le_one hb']
 exact llt hr1_r
def L142 (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0, lo, len => if len = 0 then 0 else f lo
 | _ + 1, _, 0 => 0
 | _ + 1, lo, 1 => f lo
 | fuel + 1, lo, len =>
     let half := len / 2
     L142 f fuel lo half + L142 f fuel (lo + half) (len - half)
lemma L143 (f : ℕ → ℕ) :
   ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
     L142 f fuel lo len = ∑ i ∈ Finset.range len, f (lo + i)
 | 0, lo, len, hlen => by
     have hle : len ≤ 1 := by simpa using hlen
     rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
     · simp [L142]
     · simp [L142]
 | fuel + 1, lo, 0, _ => by simp [L142]
 | fuel + 1, lo, 1, _ => by simp [L142]
 | fuel + 1, lo, len + 2, hlen => by
     simp only [L142]
     set n := len + 2
     set half := n / 2
     have h1 : half ≤ 2 ^ fuel := by
       have : n ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
       omega
     have h2 : n - half ≤ 2 ^ fuel := by
       have : n ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
       omega
     rw [L143 f fuel lo half h1,
         L143 f fuel (lo + half) (n - half) h2]
     have hsplit : n = half + (n - half) := by omega
     conv_rhs => rw [hsplit, Finset.sum_range_add]
     congr 1
     refine sum_congr rfl fun i _ => ?_
     rw [Nat.add_assoc]
def L144 (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
 | 0, lo, len => if len = 0 then true else p lo
 | _ + 1, _, 0 => true
 | _ + 1, lo, 1 => p lo
 | fuel + 1, lo, len =>
     let half := len / 2
     L144 p fuel lo half && L144 p fuel (lo + half) (len - half)
lemma L145 (p : ℕ → Bool) :
   ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
     (L144 p fuel lo len = true ↔ ∀ i < len, p (lo + i) = true)
 | 0, lo, len, hlen => by
     have hle : len ≤ 1 := by simpa using hlen
     rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
     · simp [L144]
     · simp only [L144, Nat.one_ne_zero, ↓reduceIte]
       constructor
       · intro h i hi; have : i = 0 := by omega
         subst this; simpa using h
       · intro h; simpa using h 0 (by omega)
 | fuel + 1, lo, 0, _ => by simp [L144]
 | fuel + 1, lo, 1, _ => by
     simp only [L144]
     constructor
     · intro h i hi; have : i = 0 := by omega
       subst this; simpa using h
     · intro h; simpa using h 0 (by omega)
 | fuel + 1, lo, len + 2, hlen => by
     simp only [L144, Bool.and_eq_true]
     set n := len + 2
     set half := n / 2
     have h1 : half ≤ 2 ^ fuel := by
       have : n ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
       omega
     have h2 : n - half ≤ 2 ^ fuel := by
       have : n ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
       omega
     rw [L145 p fuel lo half h1, L145 p fuel (lo + half) (n - half) h2]
     constructor
     · rintro ⟨hl, hr⟩ i hi
       by_cases hlt : i < half
       · exact hl i hlt
       · have := hr (i - half) (by omega)
         rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
     · intro hall
       refine ⟨fun i hi => hall i (by omega), fun i hi => ?_⟩
       rw [Nat.add_assoc]
       exact hall (half + i) (by omega)
def T : ℕ := 1000000
def T9 : ℕ := 1000000000
def L146 : ℕ := 1570796327
def L147 : ℕ := 3141592653
lemma T_pos : (0 : ℝ) < (T : ℝ) := by unfold T; norm_num
lemma L148 : (0 : ℝ) < (T9 : ℝ) := by unfold T9; norm_num
lemma L149 : (L147 : ℝ) / (T9 : ℝ) < π := by
 unfold L147 T9; linarith [pi_gt_d20]
lemma L150 : π / 2 < (L146 : ℝ) / (T9 : ℝ) := by
 unfold L146 T9; linarith [pi_lt_d20]
lemma L151 : |(L146 : ℝ) / (T9 : ℝ) - π / 2| ≤ 3 / (10 : ℝ) ^ 10 := by
 unfold L146 T9
 rw [abs_le]; constructor <;> linarith [pi_gt_d20, pi_lt_d20]
def L152 (n x : ℕ) : ℕ :=
 if x = 0 then 0 else (x + (n + x - 1) / x + 1) / 2
lemma L153 (n x : ℕ) (hx : 0 < x) : 0 < L152 n x := by
 unfold L152; rw [if_neg (by omega)]
 have h2 : 2 ≤ x + (n + x - 1) / x + 1 := Nat.succ_le_succ (le_trans hx (Nat.le_add_right _ _))
 exact Nat.div_pos h2 (by norm_num)
lemma L154 (n x : ℕ) (hx : 0 < x) : n ≤ L152 n x * L152 n x := by
 unfold L152; rw [if_neg (by omega)]
 set q := (n + x - 1) / x
 have hqx : n ≤ q * x := L138 n x hx
 set y := (x + q + 1) / 2
 have hy : x + q ≤ 2 * y := by omega
 have hsq : 4 * (q * x) ≤ (x + q) * (x + q) := by
   have : (x : ℤ) * x + q * q ≥ 2 * x * q := by nlinarith [sq_nonneg ((x : ℤ) - q)]
   zify; nlinarith
 have h4 : 4 * n ≤ 4 * (y * y) := by nlinarith
 omega
def L155 (n : ℕ) : ℕ :=
 if n < 10 ^ 10 then
   if n < 10 ^ 5 then
     if n < 10 ^ 2 then 10
     else if n < 10 ^ 3 then 32
     else if n < 10 ^ 4 then 100
     else 317
   else
     if n < 10 ^ 6 then 1000
     else if n < 10 ^ 7 then 3163
     else if n < 10 ^ 8 then 10 ^ 4
     else if n < 10 ^ 9 then 31623
     else 10 ^ 5
 else
   if n < 10 ^ 15 then
     if n < 10 ^ 11 then 316228
     else if n < 10 ^ 12 then 10 ^ 6
     else if n < 10 ^ 13 then 3162278
     else if n < 10 ^ 14 then 10 ^ 7
     else 31622777
   else
     if n < 10 ^ 16 then 10 ^ 8
     else if n < 10 ^ 17 then 316227767
     else if n < 10 ^ 18 then 10 ^ 9
     else if n < 10 ^ 19 then 3162277661
     else 10 ^ 10
lemma L156 (n : ℕ) : 0 < L155 n := by
 unfold L155; split_ifs <;> omega
def L157 (n : ℕ) : ℕ :=
 if n = 0 then 0
 else
   let g := L155 n
   let g1 := L152 n g
   let g2 := L152 n g1
   let g3 := L152 n g2
   L152 n g3
lemma L158 (n : ℕ) : n ≤ L157 n * L157 n := by
 unfold L157
 split_ifs with h0
 · subst h0; simp
 · have hg := L156 n
   have hg1 := L153 n _ hg
   have hg2 := L153 n _ hg1
   have hg3 := L153 n _ hg2
   exact L154 n _ hg3
def L159 (n x : ℕ) : ℕ :=
 if x = 0 then 0 else (2 * x + (n + x * x - 1) / (x * x) + 2) / 3
lemma L160 (n x : ℕ) (hx : 0 < x) : 0 < L159 n x := by
 unfold L159; rw [if_neg (by omega)]
 have h3 : 3 ≤ 2 * x + (n + x * x - 1) / (x * x) + 2 := by
   have : 2 * x ≤ 2 * x + (n + x * x - 1) / (x * x) := Nat.le_add_right _ _
   omega
 exact Nat.div_pos h3 (by norm_num)
lemma L161 (n x : ℕ) (hx : 0 < x) : n ≤ L159 n x ^ 3 := by
 unfold L159; rw [if_neg (by omega)]
 set q := (n + x * x - 1) / (x * x)
 have hqx : n ≤ q * (x * x) := L138 n (x * x) (Nat.mul_pos hx hx)
 set y := (2 * x + q + 2) / 3
 have hy : 2 * x + q ≤ 3 * y := by omega
 have hamgm : 27 * (q * (x * x)) ≤ (2 * x + q) ^ 3 := by
   zify
   have hdiff : (2 * (x : ℤ) + q) ^ 3 - 27 * (q * (x * x)) = (x - q) ^ 2 * (8 * x + q) := by ring
   have hnn : 0 ≤ ((x : ℤ) - q) ^ 2 * (8 * x + q) := mul_nonneg (sq_nonneg _) (by positivity)
   linarith
 have h27 : 27 * n ≤ 27 * y ^ 3 := by
   have h3 : (2 * x + q) ^ 3 ≤ (3 * y) ^ 3 := Nat.pow_le_pow_left hy 3
   have h3eq : (3 * y) ^ 3 = 27 * y ^ 3 := by ring
   omega
 omega
def L162 (n : ℕ) : ℕ :=
 if n < 10 ^ 12 then
   if n < 10 ^ 6 then
     if n < 10 ^ 2 then 5
     else if n < 10 ^ 3 then 10
     else if n < 10 ^ 4 then 22
     else if n < 10 ^ 5 then 47
     else 100
   else
     if n < 10 ^ 7 then 216
     else if n < 10 ^ 8 then 465
     else if n < 10 ^ 9 then 1000
     else if n < 10 ^ 10 then 2155
     else if n < 10 ^ 11 then 4642
     else 10 ^ 4
 else
   if n < 10 ^ 18 then
     if n < 10 ^ 13 then 21545
     else if n < 10 ^ 14 then 46416
     else if n < 10 ^ 15 then 10 ^ 5
     else if n < 10 ^ 16 then 215444
     else if n < 10 ^ 17 then 464159
     else 10 ^ 6
   else
     if n < 10 ^ 19 then 2154435
     else if n < 10 ^ 20 then 4641589
     else if n < 10 ^ 21 then 10 ^ 7
     else if n < 10 ^ 22 then 21544347
     else if n < 10 ^ 23 then 46415889
     else 10 ^ 8
lemma L163 (n : ℕ) : 0 < L162 n := by
 unfold L162; split_ifs <;> omega
def L164 (n : ℕ) : ℕ :=
 if n = 0 then 0
 else
   let g := L162 n
   let g1 := L159 n g
   let g2 := L159 n g1
   let g3 := L159 n g2
   let g4 := L159 n g3
   L159 n g4
lemma L165 (n : ℕ) : n ≤ L164 n ^ 3 := by
 unfold L164
 split_ifs with h0
 · subst h0; simp
 · have hg := L163 n
   have hg1 := L160 n _ hg
   have hg2 := L160 n _ hg1
   have hg3 := L160 n _ hg2
   have hg4 := L160 n _ hg3
   exact L161 n _ hg4
def L166 (u : ℕ) : ℕ :=
 let a := L157 (u * T)
 (u * a + T - 1) / T
def L167 (u : ℕ) : ℕ :=
 let a := L157 (u * T)
 let b := L157 (u * a)
 (u * b + T - 1) / T
def L168 (u : ℕ) : ℕ :=
 let a := L157 (u * T)
 let b := L157 (u * a)
 let c := L157 (u * b)
 (u * c + T - 1) / T
def L169 (u : ℕ) : ℕ :=
 let a := L157 (u * T)
 let d := L157 (a * T)
 let e := L157 (u * d)
 (u * e + T - 1) / T
def L170 (u : ℕ) : ℕ :=
 let a := L164 (u * T * T)
 (u * a + T - 1) / T
lemma L171 (u : ℕ) : ((u : ℝ) / (T : ℝ)) ^ ((3 : ℝ) / 2) ≤ (L166 u : ℝ) / (T : ℝ) := by
 have hT : 0 < T := by unfold T; norm_num
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 apply L136 (m := 3) (n := 2) (by positivity) (by positivity) (by omega)
 unfold L166; dsimp only
 set a := L157 (u * T)
 have ha : u * T ≤ a * a := L158 (u * T)
 have hdiv : u * a ≤ ((u * a + T - 1) / T) * T := L138 (u * a) T hT
 have hnat : u ^ 3 * T ≤ ((u * a + T - 1) / T) ^ 2 * T ^ 2 := by
   have h1 : u ^ 3 * T = u ^ 2 * (u * T) := by ring
   have h2 : u ^ 2 * (u * T) ≤ u ^ 2 * (a * a) := Nat.mul_le_mul_left _ ha
   have h3 : u ^ 2 * (a * a) = (u * a) ^ 2 := by ring
   have h4 : (u * a) ^ 2 ≤ (((u * a + T - 1) / T) * T) ^ 2 := Nat.pow_le_pow_left hdiv 2
   have h5 : (((u * a + T - 1) / T) * T) ^ 2 = ((u * a + T - 1) / T) ^ 2 * T ^ 2 := by ring
   omega
 have hreal : (u : ℝ) ^ 3 * (T : ℝ) ≤ (((u * a + T - 1) / T : ℕ) : ℝ) ^ 2 * (T : ℝ) ^ 2 := by
   exact_mod_cast hnat
 rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hTr 3) (pow_pos hTr 2)]
 nlinarith [sq_pos_of_pos hTr]
lemma L172 (u : ℕ) : ((u : ℝ) / (T : ℝ)) ^ ((7 : ℝ) / 4) ≤ (L167 u : ℝ) / (T : ℝ) := by
 have hT : 0 < T := by unfold T; norm_num
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 apply L136 (m := 7) (n := 4) (by positivity) (by positivity) (by omega)
 unfold L167; dsimp only
 set a := L157 (u * T)
 set b := L157 (u * a)
 have ha : u * T ≤ a ^ 2 := by simpa [sq] using L158 (u * T)
 have hb : u * a ≤ b ^ 2 := by simpa [sq] using L158 (u * a)
 have hb4 : u ^ 3 * T ≤ b ^ 4 := by
   calc u ^ 3 * T = u ^ 2 * (u * T) := by ring
     _ ≤ u ^ 2 * a ^ 2 := Nat.mul_le_mul_left _ ha
     _ = (u * a) ^ 2 := by ring
     _ ≤ (b ^ 2) ^ 2 := Nat.pow_le_pow_left hb 2
     _ = b ^ 4 := by ring
 have hdiv : u * b ≤ ((u * b + T - 1) / T) * T := L138 (u * b) T hT
 have hnat : u ^ 7 * T ≤ ((u * b + T - 1) / T) ^ 4 * T ^ 4 := by
   calc u ^ 7 * T = u ^ 4 * (u ^ 3 * T) := by ring
     _ ≤ u ^ 4 * b ^ 4 := Nat.mul_le_mul_left _ hb4
     _ = (u * b) ^ 4 := by ring
     _ ≤ (((u * b + T - 1) / T) * T) ^ 4 := Nat.pow_le_pow_left hdiv 4
     _ = ((u * b + T - 1) / T) ^ 4 * T ^ 4 := by ring
 have hreal : (u : ℝ) ^ 7 * (T : ℝ) ≤ (((u * b + T - 1) / T : ℕ) : ℝ) ^ 4 * (T : ℝ) ^ 4 := by
   exact_mod_cast hnat
 rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hTr 7) (pow_pos hTr 4)]
 have : (u : ℝ) ^ 7 * (T : ℝ) ^ 4 = ((u : ℝ) ^ 7 * (T : ℝ)) * (T : ℝ) ^ 3 := by ring
 have : (((u * b + T - 1) / T : ℕ) : ℝ) ^ 4 * (T : ℝ) ^ 7 =
     ((((u * b + T - 1) / T : ℕ) : ℝ) ^ 4 * (T : ℝ) ^ 4) * (T : ℝ) ^ 3 := by ring
 nlinarith [pow_pos hTr 3]
lemma L173 (u : ℕ) : ((u : ℝ) / (T : ℝ)) ^ ((15 : ℝ) / 8) ≤ (L168 u : ℝ) / (T : ℝ) := by
 have hT : 0 < T := by unfold T; norm_num
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 apply L136 (m := 15) (n := 8) (by positivity) (by positivity) (by omega)
 unfold L168; dsimp only
 set a := L157 (u * T)
 set b := L157 (u * a)
 set c := L157 (u * b)
 have ha : u * T ≤ a ^ 2 := by simpa [sq] using L158 (u * T)
 have hb : u * a ≤ b ^ 2 := by simpa [sq] using L158 (u * a)
 have hc : u * b ≤ c ^ 2 := by simpa [sq] using L158 (u * b)
 have hb4 : u ^ 3 * T ≤ b ^ 4 := by
   calc u ^ 3 * T = u ^ 2 * (u * T) := by ring
     _ ≤ u ^ 2 * a ^ 2 := Nat.mul_le_mul_left _ ha
     _ = (u * a) ^ 2 := by ring
     _ ≤ (b ^ 2) ^ 2 := Nat.pow_le_pow_left hb 2
     _ = b ^ 4 := by ring
 have hc8 : u ^ 7 * T ≤ c ^ 8 := by
   calc u ^ 7 * T = u ^ 4 * (u ^ 3 * T) := by ring
     _ ≤ u ^ 4 * b ^ 4 := Nat.mul_le_mul_left _ hb4
     _ = (u * b) ^ 4 := by ring
     _ ≤ (c ^ 2) ^ 4 := Nat.pow_le_pow_left hc 4
     _ = c ^ 8 := by ring
 have hdiv : u * c ≤ ((u * c + T - 1) / T) * T := L138 (u * c) T hT
 have hnat : u ^ 15 * T ≤ ((u * c + T - 1) / T) ^ 8 * T ^ 8 := by
   calc u ^ 15 * T = u ^ 8 * (u ^ 7 * T) := by ring
     _ ≤ u ^ 8 * c ^ 8 := Nat.mul_le_mul_left _ hc8
     _ = (u * c) ^ 8 := by ring
     _ ≤ (((u * c + T - 1) / T) * T) ^ 8 := Nat.pow_le_pow_left hdiv 8
     _ = ((u * c + T - 1) / T) ^ 8 * T ^ 8 := by ring
 have hreal : (u : ℝ) ^ 15 * (T : ℝ) ≤ (((u * c + T - 1) / T : ℕ) : ℝ) ^ 8 * (T : ℝ) ^ 8 := by
   exact_mod_cast hnat
 rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hTr 15) (pow_pos hTr 8)]
 have : (u : ℝ) ^ 15 * (T : ℝ) ^ 8 = ((u : ℝ) ^ 15 * (T : ℝ)) * (T : ℝ) ^ 7 := by ring
 have : (((u * c + T - 1) / T : ℕ) : ℝ) ^ 8 * (T : ℝ) ^ 15 =
     ((((u * c + T - 1) / T : ℕ) : ℝ) ^ 8 * (T : ℝ) ^ 8) * (T : ℝ) ^ 7 := by ring
 nlinarith [pow_pos hTr 7]
lemma L174 (u : ℕ) : ((u : ℝ) / (T : ℝ)) ^ ((13 : ℝ) / 8) ≤ (L169 u : ℝ) / (T : ℝ) := by
 have hT : 0 < T := by unfold T; norm_num
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 apply L136 (m := 13) (n := 8) (by positivity) (by positivity) (by omega)
 unfold L169; dsimp only
 set a := L157 (u * T)
 set d := L157 (a * T)
 set e := L157 (u * d)
 have ha : u * T ≤ a ^ 2 := by simpa [sq] using L158 (u * T)
 have hd : a * T ≤ d ^ 2 := by simpa [sq] using L158 (a * T)
 have he : u * d ≤ e ^ 2 := by simpa [sq] using L158 (u * d)
 have hd4 : u * T ^ 3 ≤ d ^ 4 := by
   calc u * T ^ 3 = (u * T) * T ^ 2 := by ring
     _ ≤ a ^ 2 * T ^ 2 := Nat.mul_le_mul_right _ ha
     _ = (a * T) ^ 2 := by ring
     _ ≤ (d ^ 2) ^ 2 := Nat.pow_le_pow_left hd 2
     _ = d ^ 4 := by ring
 have he8 : u ^ 5 * T ^ 3 ≤ e ^ 8 := by
   calc u ^ 5 * T ^ 3 = u ^ 4 * (u * T ^ 3) := by ring
     _ ≤ u ^ 4 * d ^ 4 := Nat.mul_le_mul_left _ hd4
     _ = (u * d) ^ 4 := by ring
     _ ≤ (e ^ 2) ^ 4 := Nat.pow_le_pow_left he 4
     _ = e ^ 8 := by ring
 have hdiv : u * e ≤ ((u * e + T - 1) / T) * T := L138 (u * e) T hT
 have hnat : u ^ 13 * T ^ 3 ≤ ((u * e + T - 1) / T) ^ 8 * T ^ 8 := by
   calc u ^ 13 * T ^ 3 = u ^ 8 * (u ^ 5 * T ^ 3) := by ring
     _ ≤ u ^ 8 * e ^ 8 := Nat.mul_le_mul_left _ he8
     _ = (u * e) ^ 8 := by ring
     _ ≤ (((u * e + T - 1) / T) * T) ^ 8 := Nat.pow_le_pow_left hdiv 8
     _ = ((u * e + T - 1) / T) ^ 8 * T ^ 8 := by ring
 have hreal : (u : ℝ) ^ 13 * (T : ℝ) ^ 3 ≤ (((u * e + T - 1) / T : ℕ) : ℝ) ^ 8 * (T : ℝ) ^ 8 := by
   exact_mod_cast hnat
 rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hTr 13) (pow_pos hTr 8)]
 have : (u : ℝ) ^ 13 * (T : ℝ) ^ 8 = ((u : ℝ) ^ 13 * (T : ℝ) ^ 3) * (T : ℝ) ^ 5 := by ring
 have : (((u * e + T - 1) / T : ℕ) : ℝ) ^ 8 * (T : ℝ) ^ 13 =
     ((((u * e + T - 1) / T : ℕ) : ℝ) ^ 8 * (T : ℝ) ^ 8) * (T : ℝ) ^ 5 := by ring
 nlinarith [pow_pos hTr 5]
lemma L175 (u : ℕ) : ((u : ℝ) / (T : ℝ)) ^ ((4 : ℝ) / 3) ≤ (L170 u : ℝ) / (T : ℝ) := by
 have hT : 0 < T := by unfold T; norm_num
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 apply L136 (m := 4) (n := 3) (by positivity) (by positivity) (by omega)
 unfold L170; dsimp only
 set a := L164 (u * T * T)
 have ha : u * T * T ≤ a ^ 3 := L165 (u * T * T)
 have hdiv : u * a ≤ ((u * a + T - 1) / T) * T := L138 (u * a) T hT
 have hnat : u ^ 4 * T ^ 2 ≤ ((u * a + T - 1) / T) ^ 3 * T ^ 3 := by
   calc u ^ 4 * T ^ 2 = u ^ 3 * (u * T * T) := by ring
     _ ≤ u ^ 3 * a ^ 3 := Nat.mul_le_mul_left _ ha
     _ = (u * a) ^ 3 := by ring
     _ ≤ (((u * a + T - 1) / T) * T) ^ 3 := Nat.pow_le_pow_left hdiv 3
     _ = ((u * a + T - 1) / T) ^ 3 * T ^ 3 := by ring
 have hreal : (u : ℝ) ^ 4 * (T : ℝ) ^ 2 ≤ (((u * a + T - 1) / T : ℕ) : ℝ) ^ 3 * (T : ℝ) ^ 3 := by
   exact_mod_cast hnat
 rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hTr 4) (pow_pos hTr 3)]
 have : (u : ℝ) ^ 4 * (T : ℝ) ^ 3 = ((u : ℝ) ^ 4 * (T : ℝ) ^ 2) * (T : ℝ) := by ring
 have : (((u * a + T - 1) / T : ℕ) : ℝ) ^ 3 * (T : ℝ) ^ 4 =
     ((((u * a + T - 1) / T : ℕ) : ℝ) ^ 3 * (T : ℝ) ^ 3) * (T : ℝ) := by ring
 nlinarith
inductive QTag
 | q3_2 | q7_4 | q15_8 | q13_8 | q4_3
noncomputable def qVal : QTag → ℝ
 | .q3_2 => 3 / 2
 | .q7_4 => 7 / 4
 | .q15_8 => 15 / 8
 | .q13_8 => 13 / 8
 | .q4_3 => 4 / 3
def L176 : QTag → ℕ → ℕ
 | .q3_2 => L166
 | .q7_4 => L167
 | .q15_8 => L168
 | .q13_8 => L169
 | .q4_3 => L170
lemma L177 (qt : QTag) : 1 ≤ qVal qt := by
 cases qt <;> unfold qVal <;> norm_num
lemma L178 (qt : QTag) (u : ℕ) :
   ((u : ℝ) / (T : ℝ)) ^ qVal qt ≤ (L176 qt u : ℝ) / (T : ℝ) := by
 cases qt
 · exact L171 u
 · exact L172 u
 · exact L173 u
 · exact L174 u
 · exact L175 u
lemma L179 (t : ℝ) : ∫ u in (0 : ℝ)..t, sin u = 1 - cos t := by
 have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x => -cos x) (sin u) u := fun u _ => by
   have h := (hasDerivAt_cos u).fun_neg
   simpa only [neg_neg] using h
 rw [integral_eq_sub_of_hasDerivAt hd (continuous_sin.intervalIntegrable _ _),
   cos_zero]
 ring
lemma L180 (t : ℝ) : ∫ u in (0 : ℝ)..t, cos u = sin t := by
 have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt sin (cos u) u := fun u _ => hasDerivAt_sin u
 rw [integral_eq_sub_of_hasDerivAt hd (continuous_cos.intervalIntegrable _ _),
   sin_zero, sub_zero]
lemma L181 {t : ℝ} (ht : 0 ≤ t) :
   1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ cos t := by
 have h1 : ∫ u in (0 : ℝ)..t, sin u ≤
     ∫ u in (0 : ℝ)..t, (u - u ^ 3 / 6 + u ^ 5 / 120) :=
   integral_mono_on ht (continuous_sin.intervalIntegrable _ _)
     (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u hu => L69 hu.1)
 have hL : ∫ u in (0 : ℝ)..t, sin u = 1 - cos t := L179 t
 have hR : ∫ u in (0 : ℝ)..t, (u - u ^ 3 / 6 + u ^ 5 / 120) = t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) t,
       HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720) (u - u ^ 3 / 6 + u ^ 5 / 120) u := by
     intro u _
     have h0 := (((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 4 u).div_const 24)).add
       ((hasDerivAt_pow 6 u).div_const 720)
     have hv : (2 : ℕ) * u ^ (2 - 1) / 2 - (4 : ℕ) * u ^ (4 - 1) / 24 + (6 : ℕ) * u ^ (6 - 1) / 720 =
         u - u ^ 3 / 6 + u ^ 5 / 120 := by push_cast; ring
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   norm_num
 linarith
lemma L182 {t : ℝ} (ht : 0 ≤ t) :
   t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ sin t := by
 have h1 : ∫ u in (0 : ℝ)..t, (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) ≤
     ∫ u in (0 : ℝ)..t, cos u :=
   integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
     (continuous_cos.intervalIntegrable _ _) (fun u hu => L181 hu.1)
 have hR : ∫ u in (0 : ℝ)..t, cos u = sin t := L180 t
 have hL : ∫ u in (0 : ℝ)..t, (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) =
     t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) t,
       HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)
         (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) u := by
     intro u _
     have h0 := ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
       ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040))
     have hv : 1 - (3 : ℕ) * u ^ (3 - 1) / 6 + (5 : ℕ) * u ^ (5 - 1) / 120 -
         (7 : ℕ) * u ^ (7 - 1) / 5040 = 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 := by push_cast; ring
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   norm_num
 linarith
lemma L183 {t : ℝ} (ht : 0 ≤ t) :
   cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
 have h1 : ∫ u in (0 : ℝ)..t, (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) ≤
     ∫ u in (0 : ℝ)..t, sin u :=
   integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
     (continuous_sin.intervalIntegrable _ _) (fun u hu => L182 hu.1)
 have hR : ∫ u in (0 : ℝ)..t, sin u = 1 - cos t := L179 t
 have hL : ∫ u in (0 : ℝ)..t, (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) =
     t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 - t ^ 8 / 40320 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) t,
       HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 - x ^ 8 / 40320)
         (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) u := by
     intro u _
     have h0 := ((((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 4 u).div_const 24)).add
       ((hasDerivAt_pow 6 u).div_const 720)).sub ((hasDerivAt_pow 8 u).div_const 40320)
     have hv : (2 : ℕ) * u ^ (2 - 1) / 2 - (4 : ℕ) * u ^ (4 - 1) / 24 +
         (6 : ℕ) * u ^ (6 - 1) / 720 - (8 : ℕ) * u ^ (8 - 1) / 40320 =
         u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 := by push_cast; ring
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   norm_num
 linarith
lemma L184 {t : ℝ} (ht : 0 ≤ t) :
   sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
 have h1 : ∫ u in (0 : ℝ)..t, cos u ≤
     ∫ u in (0 : ℝ)..t, (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) :=
   integral_mono_on ht (continuous_cos.intervalIntegrable _ _)
     (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u hu => L183 hu.1)
 have hL : ∫ u in (0 : ℝ)..t, cos u = sin t := L180 t
 have hR : ∫ u in (0 : ℝ)..t, (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) =
     t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) t,
       HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)
         (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) u := by
     intro u _
     have h0 := (((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
       ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
       ((hasDerivAt_pow 9 u).div_const 362880))
     have hv : 1 - (3 : ℕ) * u ^ (3 - 1) / 6 + (5 : ℕ) * u ^ (5 - 1) / 120 -
         (7 : ℕ) * u ^ (7 - 1) / 5040 + (9 : ℕ) * u ^ (9 - 1) / 362880 =
         1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by push_cast; ring
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   norm_num
 linarith
lemma L185 {t : ℝ} (ht : 0 ≤ t) :
   1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 ≤ cos t := by
 have h1 : ∫ u in (0 : ℝ)..t, sin u ≤
     ∫ u in (0 : ℝ)..t, (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) :=
   integral_mono_on ht (continuous_sin.intervalIntegrable _ _)
     (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u hu => L184 hu.1)
 have hL : ∫ u in (0 : ℝ)..t, sin u = 1 - cos t := L179 t
 have hR : ∫ u in (0 : ℝ)..t, (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) =
     t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720 - t ^ 8 / 40320 + t ^ 10 / 3628800 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) t,
       HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 - x ^ 8 / 40320 + x ^ 10 / 3628800)
         (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) u := by
     intro u _
     have h0 := (((((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 4 u).div_const 24)).add
       ((hasDerivAt_pow 6 u).div_const 720)).sub ((hasDerivAt_pow 8 u).div_const 40320)).add
       ((hasDerivAt_pow 10 u).div_const 3628800)
     have hv : (2 : ℕ) * u ^ (2 - 1) / 2 - (4 : ℕ) * u ^ (4 - 1) / 24 +
         (6 : ℕ) * u ^ (6 - 1) / 720 - (8 : ℕ) * u ^ (8 - 1) / 40320 +
         (10 : ℕ) * u ^ (10 - 1) / 3628800 =
         u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 := by push_cast; ring
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   norm_num
 linarith
lemma L186 {t : ℝ} (ht : 0 ≤ t) :
   t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 ≤ sin t := by
 have h1 : ∫ u in (0 : ℝ)..t,
       (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800) ≤
     ∫ u in (0 : ℝ)..t, cos u :=
   integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
     (continuous_cos.intervalIntegrable _ _) (fun u hu => L185 hu.1)
 have hR : ∫ u in (0 : ℝ)..t, cos u = sin t := L180 t
 have hL : ∫ u in (0 : ℝ)..t,
       (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800) =
     t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 := by
   have hd : ∀ u ∈ uIcc (0 : ℝ) t,
       HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800)
         (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800) u := by
     intro u _
     have h0 := ((((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
       ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
       ((hasDerivAt_pow 9 u).div_const 362880)).sub ((hasDerivAt_pow 11 u).div_const 39916800))
     have hv : 1 - (3 : ℕ) * u ^ (3 - 1) / 6 + (5 : ℕ) * u ^ (5 - 1) / 120 -
         (7 : ℕ) * u ^ (7 - 1) / 5040 + (9 : ℕ) * u ^ (9 - 1) / 362880 -
         (11 : ℕ) * u ^ (11 - 1) / 39916800 =
         1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800 := by push_cast; ring
     rwa [hv] at h0
   rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
   norm_num
 linarith
def L187 (u : ℕ) : ℤ :=
 let u2 := u * u / T9
 let u3 := u2 * u / T9
 let u5 := u3 * u2 / T9
 let u7 := u5 * u2 / T9
 let u9 := u7 * u2 / T9
 (u : ℤ) - (u3 / 6 : ℕ) + (u5 / 120 : ℕ) - (u7 / 5040 : ℕ) + (u9 / 362880 : ℕ)
def L188 (u : ℕ) : ℤ :=
 let u2 := u * u / T9
 let u4 := u2 * u2 / T9
 let u6 := u4 * u2 / T9
 let u8 := u6 * u2 / T9
 (T9 : ℤ) - (u2 / 2 : ℕ) + (u4 / 24 : ℕ) - (u6 / 720 : ℕ) + (u8 / 40320 : ℕ)
lemma L189 {u : ℕ} (hu : u ≤ 790000000) :
   let x : ℝ := (u : ℝ) / (T9 : ℝ)
   let u2 := u * u / T9
   let u3 := u2 * u / T9
   let u4 := u2 * u2 / T9
   let u5 := u3 * u2 / T9
   let u6 := u4 * u2 / T9
   let u7 := u5 * u2 / T9
   let u8 := u6 * u2 / T9
   let u9 := u7 * u2 / T9
   (0 ≤ x ∧ x ≤ 79 / 100) ∧
   (0 ≤ x ^ 2 - (u2 : ℝ) / T9 ∧ x ^ 2 - (u2 : ℝ) / T9 ≤ 1 / T9) ∧
   (0 ≤ x ^ 3 - (u3 : ℝ) / T9 ∧ x ^ 3 - (u3 : ℝ) / T9 ≤ 2 / T9) ∧
   (0 ≤ x ^ 4 - (u4 : ℝ) / T9 ∧ x ^ 4 - (u4 : ℝ) / T9 ≤ 3 / T9) ∧
   (0 ≤ x ^ 5 - (u5 : ℝ) / T9 ∧ x ^ 5 - (u5 : ℝ) / T9 ≤ 4 / T9) ∧
   (0 ≤ x ^ 6 - (u6 : ℝ) / T9 ∧ x ^ 6 - (u6 : ℝ) / T9 ≤ 5 / T9) ∧
   (0 ≤ x ^ 7 - (u7 : ℝ) / T9 ∧ x ^ 7 - (u7 : ℝ) / T9 ≤ 6 / T9) ∧
   (0 ≤ x ^ 8 - (u8 : ℝ) / T9 ∧ x ^ 8 - (u8 : ℝ) / T9 ≤ 7 / T9) ∧
   (0 ≤ x ^ 9 - (u9 : ℝ) / T9 ∧ x ^ 9 - (u9 : ℝ) / T9 ≤ 8 / T9) := by
 intro x u2 u3 u4 u5 u6 u7 u8 u9
 have hT9 : 0 < T9 := by unfold T9; norm_num
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hx0 : 0 ≤ x := by positivity
 have hx1 : x ≤ 79 / 100 := by
   simp only [x]; rw [div_le_iff₀ hT9r]; unfold T9
   have : (u : ℝ) ≤ 790000000 := by exact_mod_cast hu
   linarith
 have hx_le1 : x ≤ 1 := by linarith
 have step : ∀ (a b : ℕ) (xa xb : ℝ) (ea eb : ℝ),
     0 ≤ xa → xa ≤ 1 → 0 ≤ xb → xb ≤ 1 → 0 ≤ ea → 0 ≤ eb →
     0 ≤ xa - (a : ℝ) / T9 → xa - (a : ℝ) / T9 ≤ ea / T9 →
     0 ≤ xb - (b : ℝ) / T9 → xb - (b : ℝ) / T9 ≤ eb / T9 →
     0 ≤ xa * xb - ((a * b / T9 : ℕ) : ℝ) / T9 ∧
     xa * xb - ((a * b / T9 : ℕ) : ℝ) / T9 ≤ (ea + eb + 1) / T9 := by
   intro a b xa xb ea eb hxa0 hxa1 hxb0 hxb1 hea0 heb0 ha0 ha1 hb0 hb1
   have hdiv := L140 (a * b) T9 hT9
   have ha_nn : 0 ≤ (a : ℝ) / T9 := by positivity
   have ha_le1 : (a : ℝ) / T9 ≤ 1 := by linarith
   have hprod_eq : ((a * b : ℕ) : ℝ) / T9 / T9 = ((a : ℝ) / T9) * ((b : ℝ) / T9) := by
     push_cast; field_simp [ngt hT9r]
   have hdiv1 : ((a * b / T9 : ℕ) : ℝ) / T9 ≤ ((a : ℝ) / T9) * ((b : ℝ) / T9) := by
     rw [← hprod_eq]; exact dlR hdiv.1 (llt hT9r)
   have hdiv2 : ((a : ℝ) / T9) * ((b : ℝ) / T9) - ((a * b / T9 : ℕ) : ℝ) / T9 ≤ 1 / T9 := by
     rw [← hprod_eq]
     have := hdiv.2
     rw [← sub_div]; exact dlR (by linarith) (llt hT9r)
   have hdiff : xa * xb - ((a : ℝ) / T9) * ((b : ℝ) / T9) =
       (xa - (a : ℝ) / T9) * xb + ((a : ℝ) / T9) * (xb - (b : ℝ) / T9) := by ring
   have hterm1 : (xa - (a : ℝ) / T9) * xb ≤ ea / T9 := by
     calc (xa - (a : ℝ) / T9) * xb ≤ (ea / T9) * 1 :=
           mul_le_mul ha1 hxb1 hxb0 (div_nonneg hea0 (llt hT9r))
       _ = ea / T9 := mul_one _
   have hterm2 : ((a : ℝ) / T9) * (xb - (b : ℝ) / T9) ≤ eb / T9 := by
     calc ((a : ℝ) / T9) * (xb - (b : ℝ) / T9) ≤ 1 * (eb / T9) :=
           mul_le_mul ha_le1 hb1 hb0 zero_le_one
       _ = eb / T9 := one_mul _
   have hnn1 : 0 ≤ (xa - (a : ℝ) / T9) * xb := mul_nonneg ha0 hxb0
   have hnn2 : 0 ≤ ((a : ℝ) / T9) * (xb - (b : ℝ) / T9) := mul_nonneg ha_nn hb0
   constructor
   · linarith
   · have : (ea + eb + 1) / T9 = ea / T9 + eb / T9 + 1 / T9 := by ring
     linarith
 have h1 : 0 ≤ x - (u : ℝ) / T9 ∧ x - (u : ℝ) / T9 ≤ 0 / T9 := by simp [x]
 have hp2 : 0 ≤ x ^ 2 - (u2 : ℝ) / T9 ∧ x ^ 2 - (u2 : ℝ) / T9 ≤ 1 / T9 := by
   have h := step u u x x 0 0 hx0 hx_le1 hx0 hx_le1 le_rfl le_rfl h1.1 h1.2 h1.1 h1.2
   rw [show x ^ 2 = x * x by ring, show (1 : ℝ) = 0 + 0 + 1 by norm_num]; exact h
 have hx2_b : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨pow_nonneg hx0 2, pow_le_one₀ hx0 hx_le1⟩
 have hp3 : 0 ≤ x ^ 3 - (u3 : ℝ) / T9 ∧ x ^ 3 - (u3 : ℝ) / T9 ≤ 2 / T9 := by
   have h := step u2 u (x ^ 2) x 1 0 hx2_b.1 hx2_b.2 hx0 hx_le1 (by norm_num) le_rfl hp2.1 hp2.2 h1.1 h1.2
   rw [show x ^ 3 = x ^ 2 * x by ring, show (2 : ℝ) = 1 + 0 + 1 by norm_num]; exact h
 have hx3_b : 0 ≤ x ^ 3 ∧ x ^ 3 ≤ 1 := ⟨pow_nonneg hx0 3, pow_le_one₀ hx0 hx_le1⟩
 have hp4 : 0 ≤ x ^ 4 - (u4 : ℝ) / T9 ∧ x ^ 4 - (u4 : ℝ) / T9 ≤ 3 / T9 := by
   have h := step u2 u2 (x ^ 2) (x ^ 2) 1 1 hx2_b.1 hx2_b.2 hx2_b.1 hx2_b.2 (by norm_num) (by norm_num)
     hp2.1 hp2.2 hp2.1 hp2.2
   rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring, show (3 : ℝ) = 1 + 1 + 1 by norm_num]; exact h
 have hx4_b : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ 1 := ⟨pow_nonneg hx0 4, pow_le_one₀ hx0 hx_le1⟩
 have hp5 : 0 ≤ x ^ 5 - (u5 : ℝ) / T9 ∧ x ^ 5 - (u5 : ℝ) / T9 ≤ 4 / T9 := by
   have h := step u3 u2 (x ^ 3) (x ^ 2) 2 1 hx3_b.1 hx3_b.2 hx2_b.1 hx2_b.2 (by norm_num) (by norm_num)
     hp3.1 hp3.2 hp2.1 hp2.2
   rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring, show (4 : ℝ) = 2 + 1 + 1 by norm_num]; exact h
 have hx5_b : 0 ≤ x ^ 5 ∧ x ^ 5 ≤ 1 := ⟨pow_nonneg hx0 5, pow_le_one₀ hx0 hx_le1⟩
 have hp6 : 0 ≤ x ^ 6 - (u6 : ℝ) / T9 ∧ x ^ 6 - (u6 : ℝ) / T9 ≤ 5 / T9 := by
   have h := step u4 u2 (x ^ 4) (x ^ 2) 3 1 hx4_b.1 hx4_b.2 hx2_b.1 hx2_b.2 (by norm_num) (by norm_num)
     hp4.1 hp4.2 hp2.1 hp2.2
   rw [show x ^ 6 = x ^ 4 * x ^ 2 by ring, show (5 : ℝ) = 3 + 1 + 1 by norm_num]; exact h
 have hx6_b : 0 ≤ x ^ 6 ∧ x ^ 6 ≤ 1 := ⟨pow_nonneg hx0 6, pow_le_one₀ hx0 hx_le1⟩
 have hp7 : 0 ≤ x ^ 7 - (u7 : ℝ) / T9 ∧ x ^ 7 - (u7 : ℝ) / T9 ≤ 6 / T9 := by
   have h := step u5 u2 (x ^ 5) (x ^ 2) 4 1 hx5_b.1 hx5_b.2 hx2_b.1 hx2_b.2 (by norm_num) (by norm_num)
     hp5.1 hp5.2 hp2.1 hp2.2
   rw [show x ^ 7 = x ^ 5 * x ^ 2 by ring, show (6 : ℝ) = 4 + 1 + 1 by norm_num]; exact h
 have hx7_b : 0 ≤ x ^ 7 ∧ x ^ 7 ≤ 1 := ⟨pow_nonneg hx0 7, pow_le_one₀ hx0 hx_le1⟩
 have hp8 : 0 ≤ x ^ 8 - (u8 : ℝ) / T9 ∧ x ^ 8 - (u8 : ℝ) / T9 ≤ 7 / T9 := by
   have h := step u6 u2 (x ^ 6) (x ^ 2) 5 1 hx6_b.1 hx6_b.2 hx2_b.1 hx2_b.2 (by norm_num) (by norm_num)
     hp6.1 hp6.2 hp2.1 hp2.2
   rw [show x ^ 8 = x ^ 6 * x ^ 2 by ring, show (7 : ℝ) = 5 + 1 + 1 by norm_num]; exact h
 have hp9 : 0 ≤ x ^ 9 - (u9 : ℝ) / T9 ∧ x ^ 9 - (u9 : ℝ) / T9 ≤ 8 / T9 := by
   have h := step u7 u2 (x ^ 7) (x ^ 2) 6 1 hx7_b.1 hx7_b.2 hx2_b.1 hx2_b.2 (by norm_num) (by norm_num)
     hp7.1 hp7.2 hp2.1 hp2.2
   rw [show x ^ 9 = x ^ 7 * x ^ 2 by ring, show (8 : ℝ) = 6 + 1 + 1 by norm_num]; exact h
 exact ⟨⟨hx0, hx1⟩, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩
lemma L190 {a c : ℕ} {y e : ℝ} (hc : 0 < c) (hy0 : 0 ≤ y - (a : ℝ) / T9)
   (hy1 : y - (a : ℝ) / T9 ≤ e / T9) :
   0 ≤ y / (c : ℝ) - ((a / c : ℕ) : ℝ) / T9 ∧
   y / (c : ℝ) - ((a / c : ℕ) : ℝ) / T9 ≤ (e / (c : ℝ) + 1) / T9 := by
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hcr : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
 have hdiv := L140 a c hc
 have h1 : ((a / c : ℕ) : ℝ) / T9 ≤ ((a : ℝ) / (c : ℝ)) / T9 :=
   dlR hdiv.1 (llt hT9r)
 have h2 : ((a : ℝ) / (c : ℝ)) / T9 - ((a / c : ℕ) : ℝ) / T9 ≤ 1 / T9 := by
   rw [← sub_div]; exact dlR (by linarith [hdiv.2]) (llt hT9r)
 have hrew : ((a : ℝ) / (c : ℝ)) / T9 = ((a : ℝ) / T9) / (c : ℝ) := by ring
 have h3 : 0 ≤ (y - (a : ℝ) / T9) / (c : ℝ) := div_nonneg hy0 (llt hcr)
 have h4 : (y - (a : ℝ) / T9) / (c : ℝ) ≤ (e / T9) / (c : ℝ) :=
   dlR hy1 (llt hcr)
 have hsub : (y - (a : ℝ) / T9) / (c : ℝ) = y / (c : ℝ) - ((a : ℝ) / T9) / (c : ℝ) := by ring
 have heq : (e / (c : ℝ) + 1) / T9 = (e / T9) / (c : ℝ) + 1 / T9 := by ring
 constructor <;> linarith
lemma L191 {u : ℕ} (hu : u ≤ 790000000) :
   |(L187 u : ℝ) / (T9 : ℝ) - sin ((u : ℝ) / (T9 : ℝ))| ≤ 32 / (T9 : ℝ) := by
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hb := L189 hu
 dsimp only at hb
 set x : ℝ := (u : ℝ) / (T9 : ℝ)
 set u2 := u * u / T9
 set u3 := u2 * u / T9
 set u5 := u3 * u2 / T9
 set u7 := u5 * u2 / T9
 set u9 := u7 * u2 / T9
 have hx0 : 0 ≤ x := hb.1.1
 have hx1 : x ≤ 79 / 100 := hb.1.2
 have h3 := L190 (c := 6) (by norm_num) hb.2.2.1.1 hb.2.2.1.2
 have h5 := L190 (c := 120) (by norm_num) hb.2.2.2.2.1.1 hb.2.2.2.2.1.2
 have h7 := L190 (c := 5040) (by norm_num) hb.2.2.2.2.2.2.1.1 hb.2.2.2.2.2.2.1.2
 have h9 := L190 (c := 362880) (by norm_num) hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2
 have hsin_hi := L184 hx0
 have hsin_lo := L186 hx0
 have hx11 : x ^ 11 / 39916800 ≤ 2 / (T9 : ℝ) := by
   have hpow : x ^ 11 ≤ (79 / 100 : ℝ) ^ 11 := pow_le_pow_left₀ hx0 hx1 11
   unfold T9; norm_num at hpow ⊢; linarith
 have hval : (L187 u : ℝ) / (T9 : ℝ) =
     x - ((u3 / 6 : ℕ) : ℝ) / T9 + ((u5 / 120 : ℕ) : ℝ) / T9 -
       ((u7 / 5040 : ℕ) : ℝ) / T9 + ((u9 / 362880 : ℕ) : ℝ) / T9 := by
   simp only [L187, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_div, sub_div, x, u2, u3, u5, u7, u9]
 have h3_u : x ^ 3 / 6 - ((u3 / 6 : ℕ) : ℝ) / T9 ≤ 2 / (T9 : ℝ) :=
   le_trans h3.2 (dlR (by norm_num) (llt hT9r))
 have h5_u : x ^ 5 / 120 - ((u5 / 120 : ℕ) : ℝ) / T9 ≤ 2 / (T9 : ℝ) :=
   le_trans h5.2 (dlR (by norm_num) (llt hT9r))
 have h7_u : x ^ 7 / 5040 - ((u7 / 5040 : ℕ) : ℝ) / T9 ≤ 2 / (T9 : ℝ) :=
   le_trans h7.2 (dlR (by norm_num) (llt hT9r))
 have h9_u : x ^ 9 / 362880 - ((u9 / 362880 : ℕ) : ℝ) / T9 ≤ 2 / (T9 : ℝ) :=
   le_trans h9.2 (dlR (by norm_num) (llt hT9r))
 have h3_l : (0 : ℝ) ≤ x ^ 3 / 6 - ((u3 / 6 : ℕ) : ℝ) / T9 := by simpa using h3.1
 have h5_l : (0 : ℝ) ≤ x ^ 5 / 120 - ((u5 / 120 : ℕ) : ℝ) / T9 := by simpa using h5.1
 have h7_l : (0 : ℝ) ≤ x ^ 7 / 5040 - ((u7 / 5040 : ℕ) : ℝ) / T9 := by simpa using h7.1
 have h9_l : (0 : ℝ) ≤ x ^ 9 / 362880 - ((u9 / 362880 : ℕ) : ℝ) / T9 := by simpa using h9.1
 rw [hval, abs_le]
 unfold T9 at h3_l h5_l h7_l h9_l h3_u h5_u h7_u h9_u hx11 ⊢
 norm_num at h3_l h5_l h7_l h9_l h3_u h5_u h7_u h9_u hx11 ⊢
 constructor <;> linarith
lemma L192 {u : ℕ} (hu : u ≤ 790000000) :
   |(L188 u : ℝ) / (T9 : ℝ) - cos ((u : ℝ) / (T9 : ℝ))| ≤ 32 / (T9 : ℝ) := by
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hb := L189 hu
 dsimp only at hb
 set x : ℝ := (u : ℝ) / (T9 : ℝ)
 set u2 := u * u / T9
 set u4 := u2 * u2 / T9
 set u6 := u4 * u2 / T9
 set u8 := u6 * u2 / T9
 have hx0 : 0 ≤ x := hb.1.1
 have hx1 : x ≤ 79 / 100 := hb.1.2
 have h2 := L190 (c := 2) (by norm_num) hb.2.1.1 hb.2.1.2
 have h4 := L190 (c := 24) (by norm_num) hb.2.2.2.1.1 hb.2.2.2.1.2
 have h6 := L190 (c := 720) (by norm_num) hb.2.2.2.2.2.1.1 hb.2.2.2.2.2.1.2
 have h8 := L190 (c := 40320) (by norm_num) hb.2.2.2.2.2.2.2.1.1 hb.2.2.2.2.2.2.2.1.2
 have hcos_hi := L183 hx0
 have hcos_lo := L185 hx0
 have hx10 : x ^ 10 / 3628800 ≤ 27 / (T9 : ℝ) := by
   have hpow : x ^ 10 ≤ (79 / 100 : ℝ) ^ 10 := pow_le_pow_left₀ hx0 hx1 10
   unfold T9; norm_num at hpow ⊢; linarith
 have hval : (L188 u : ℝ) / (T9 : ℝ) =
     1 - ((u2 / 2 : ℕ) : ℝ) / T9 + ((u4 / 24 : ℕ) : ℝ) / T9 -
       ((u6 / 720 : ℕ) : ℝ) / T9 + ((u8 / 40320 : ℕ) : ℝ) / T9 := by
   simp only [L188, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_div, sub_div,
     div_self (ngt hT9r), u2, u4, u6, u8]
 have h2_u : x ^ 2 / 2 - ((u2 / 2 : ℕ) : ℝ) / T9 ≤ 2 / (T9 : ℝ) :=
   le_trans h2.2 (dlR (by norm_num) (llt hT9r))
 have h4_u : x ^ 4 / 24 - ((u4 / 24 : ℕ) : ℝ) / T9 ≤ 2 / (T9 : ℝ) :=
   le_trans h4.2 (dlR (by norm_num) (llt hT9r))
 have h6_u : x ^ 6 / 720 - ((u6 / 720 : ℕ) : ℝ) / T9 ≤ 2 / (T9 : ℝ) :=
   le_trans h6.2 (dlR (by norm_num) (llt hT9r))
 have h8_u : x ^ 8 / 40320 - ((u8 / 40320 : ℕ) : ℝ) / T9 ≤ 2 / (T9 : ℝ) :=
   le_trans h8.2 (dlR (by norm_num) (llt hT9r))
 have h2_l : (0 : ℝ) ≤ x ^ 2 / 2 - ((u2 / 2 : ℕ) : ℝ) / T9 := by simpa using h2.1
 have h4_l : (0 : ℝ) ≤ x ^ 4 / 24 - ((u4 / 24 : ℕ) : ℝ) / T9 := by simpa using h4.1
 have h6_l : (0 : ℝ) ≤ x ^ 6 / 720 - ((u6 / 720 : ℕ) : ℝ) / T9 := by simpa using h6.1
 have h8_l : (0 : ℝ) ≤ x ^ 8 / 40320 - ((u8 / 40320 : ℕ) : ℝ) / T9 := by simpa using h8.1
 rw [hval, abs_le]
 unfold T9 at h2_l h4_l h6_l h8_l h2_u h4_u h6_u h8_u hx10 ⊢
 norm_num at h2_l h4_l h6_l h8_l h2_u h4_u h6_u h8_u hx10 ⊢
 constructor <;> linarith
def L193 (k : ℕ) (sr cr : ℤ) : ℤ × ℤ :=
 match k % 4 with
 | 0 => (sr, cr)
 | 1 => (cr, -sr)
 | 2 => (-sr, -cr)
 | _ => (-cr, sr)
lemma L194 (k : ℕ) (r : ℝ) :
   (k % 4 = 0 → sin (r + (k : ℝ) * (π / 2)) = sin r ∧
                cos (r + (k : ℝ) * (π / 2)) = cos r) ∧
   (k % 4 = 1 → sin (r + (k : ℝ) * (π / 2)) = cos r ∧
                cos (r + (k : ℝ) * (π / 2)) = -sin r) ∧
   (k % 4 = 2 → sin (r + (k : ℝ) * (π / 2)) = -sin r ∧
                cos (r + (k : ℝ) * (π / 2)) = -cos r) ∧
   (k % 4 = 3 → sin (r + (k : ℝ) * (π / 2)) = -cos r ∧
                cos (r + (k : ℝ) * (π / 2)) = sin r) := by
 set q := k / 4
 have hk : k = 4 * q + k % 4 := (Nat.div_add_mod k 4).symm
 have hper : ∀ m : ℕ, sin (r + ((4 * q + m : ℕ) : ℝ) * (π / 2)) =
       sin (r + (m : ℝ) * (π / 2)) ∧
     cos (r + ((4 * q + m : ℕ) : ℝ) * (π / 2)) =
       cos (r + (m : ℝ) * (π / 2)) := by
   intro m
   have harg : r + ((4 * q + m : ℕ) : ℝ) * (π / 2) =
       (r + (m : ℝ) * (π / 2)) + (q : ℤ) * (2 * π) := by push_cast; ring
   rw [harg, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
   exact ⟨rfl, rfl⟩
 refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
 · rw [hk, hm]; simpa using hper 0
 · rw [hk, hm]
   have h := hper 1
   simpa [sin_add_pi_div_two, cos_add_pi_div_two] using h
 · rw [hk, hm]
   have h := hper 2
   have h2 : (2 : ℝ) * (π / 2) = π := by ring
   simpa [h2, sin_add_pi, cos_add_pi] using h
 · rw [hk, hm]
   have h := hper 3
   have h3 : r + ((3 : ℕ) : ℝ) * (π / 2) = (r + π) + π / 2 := by push_cast; ring
   rw [h.1, h.2, h3, sin_add_pi_div_two, cos_add_pi_div_two, cos_add_pi, sin_add_pi]
   exact ⟨rfl, neg_neg _⟩
lemma L195 (k : ℕ) {r err : ℝ} {sr cr : ℤ}
   (hs : |(sr : ℝ) / (T9 : ℝ) - sin r| ≤ err)
   (hc : |(cr : ℝ) / (T9 : ℝ) - cos r| ≤ err) :
   |((L193 k sr cr).1 : ℝ) / (T9 : ℝ) - sin (r + (k : ℝ) * (π / 2))| ≤ err ∧
   |((L193 k sr cr).2 : ℝ) / (T9 : ℝ) - cos (r + (k : ℝ) * (π / 2))| ≤ err := by
 have hsc := L194 k r
 have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
 rcases hmod with h | h | h | h
 · rw [(hsc.1 h).1, (hsc.1 h).2]; unfold L193; rw [h]; exact ⟨hs, hc⟩
 · rw [(hsc.2.1 h).1, (hsc.2.1 h).2]; unfold L193; rw [h]
   refine ⟨hc, ?_⟩
   push_cast; rw [neg_div, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]; exact hs
 · rw [(hsc.2.2.1 h).1, (hsc.2.2.1 h).2]; unfold L193; rw [h]
   push_cast
   refine ⟨?_, ?_⟩
   · rw [neg_div, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]; exact hs
   · rw [neg_div, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]; exact hc
 · rw [(hsc.2.2.2 h).1, (hsc.2.2.2 h).2]; unfold L193; rw [h]
   push_cast
   refine ⟨?_, hs⟩
   rw [neg_div, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]; exact hc
def L196 (num den : ℕ) : ℤ × ℤ :=
 let k := (2 * num * T9 + den * L146) / (2 * den * L146)
 let diff9 : ℤ := ((num * T9 / den : ℕ) : ℤ) - (k : ℤ) * (L146 : ℤ)
 if 0 ≤ diff9 then
   let u := diff9.toNat
   L193 k (L187 u) (L188 u)
 else
   let u := (-diff9).toNat
   L193 k (-L187 u) (L188 u)
lemma L197 {num den : ℕ} (hden : 0 < den) (hle : (num : ℝ) / (den : ℝ) ≤ 100) :
   let k := (2 * num * T9 + den * L146) / (2 * den * L146);
   let diff9 : ℤ := ((num * T9 / den : ℕ) : ℤ) - (k : ℤ) * (L146 : ℤ);
   k ≤ 65 ∧ -790000000 ≤ diff9 ∧ diff9 ≤ 790000000 := by
 intro k diff9
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 have hDpos : 0 < 2 * den * L146 := by unfold L146; positivity
 have hk_mul : k * (2 * den * L146) ≤ 2 * num * T9 + den * L146 :=
   Nat.div_mul_le_self _ _
 have hk_mul_hi : 2 * num * T9 + den * L146 < (k + 1) * (2 * den * L146) := by
   have hmod : (2 * den * L146) * k + (2 * num * T9 + den * L146) % (2 * den * L146) =
       2 * num * T9 + den * L146 := Nat.div_add_mod _ _
   have hlt := Nat.mod_lt (2 * num * T9 + den * L146) hDpos
   have hcomm : (k + 1) * (2 * den * L146) = (2 * den * L146) * k + (2 * den * L146) := by ring
   rw [← hmod, hcomm]; exact Nat.add_lt_add_left hlt _
 have hk_le : k ≤ 65 := by
   have hnum_le : num ≤ 100 * den := by
     have : (num : ℝ) ≤ 100 * (den : ℝ) := (div_le_iff₀ hdenr).mp hle
     exact_mod_cast this
   have hc : 200 * T9 + L146 ≤ 130 * L146 := by unfold T9 L146; norm_num
   have hbound : 2 * num * T9 + den * L146 ≤ (2 * den * L146) * 65 := by
     calc 2 * num * T9 + den * L146
         ≤ 2 * (100 * den) * T9 + den * L146 :=
           Nat.add_le_add_right (Nat.mul_le_mul_right T9 (Nat.mul_le_mul_left 2 hnum_le)) _
       _ = den * (200 * T9 + L146) := by ring
       _ ≤ den * (130 * L146) := Nat.mul_le_mul_left den hc
       _ = (2 * den * L146) * 65 := by ring
   exact Nat.div_le_of_le_mul hbound
 refine ⟨hk_le, ?_⟩
 have h1 : (2 * k * den * L146 : ℤ) ≤ 2 * num * T9 + den * L146 := by
   zify at hk_mul ⊢; linarith
 have h2 : (2 * num * T9 : ℤ) < 2 * k * den * L146 + den * L146 := by
   zify at hk_mul_hi ⊢; linarith
 have hdiv_z1 : ((num * T9 / den : ℕ) : ℤ) * den ≤ num * T9 := by
   have := Nat.div_mul_le_self (num * T9) den; exact_mod_cast this
 have hdiv_z2 : (num * T9 : ℤ) < (((num * T9 / den : ℕ) : ℤ) + 1) * den := by
   have : num * T9 < (num * T9 / den + 1) * den := by
     rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hden
   exact_mod_cast this
 have hden_pos_z : (0 : ℤ) < (den : ℤ) := Int.natCast_pos.mpr hden
 have h2den_pos : (0 : ℤ) < 2 * (den : ℤ) := by linarith
 have hH1 : (2 : ℤ) * (-790000000) ≤ -(L146 : ℤ) - 2 := by unfold L146; norm_num
 have hH2 : (L146 : ℤ) ≤ 2 * 790000000 := by unfold L146; norm_num
 have hmul : 2 * (den : ℤ) * diff9 =
     2 * (((num * T9 / den : ℕ) : ℤ) * den) - 2 * k * den * L146 := by
   simp only [diff9]; ring
 constructor
 · refine le_of_mul_le_mul_left ?_ h2den_pos
   have hlo : (den : ℤ) * (2 * (-790000000)) ≤ (den : ℤ) * (-(L146 : ℤ) - 2) :=
     mlL hH1 (llt hden_pos_z)
   linarith
 · refine le_of_mul_le_mul_left ?_ h2den_pos
   have hhi : (den : ℤ) * (L146 : ℤ) ≤ (den : ℤ) * (2 * 790000000) :=
     mlL hH2 (llt hden_pos_z)
   linarith
lemma L198 {num den k : ℕ} (hden : 0 < den) (hk_le : k ≤ 65) :
   let diff9 : ℤ := ((num * T9 / den : ℕ) : ℤ) - (k : ℤ) * (L146 : ℤ);
   let r : ℝ := (num : ℝ) / (den : ℝ) - (k : ℝ) * (π / 2);
   |(diff9 : ℝ) / (T9 : ℝ) - r| ≤ 25 / (T9 : ℝ) := by
 intro diff9 r
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 set x : ℝ := (num : ℝ) / (den : ℝ)
 have hdiv_b := L140 (num * T9) den hden
 have hpi_err := L151
 have hkr : (k : ℝ) ≤ 65 := by exact_mod_cast hk_le
 have hdiv_err : |(((num * T9 / den : ℕ) : ℝ) / T9) - x| ≤ 1 / (T9 : ℝ) := by
   have hinv : (0 : ℝ) < 1 / (T9 : ℝ) := div_pos one_pos hT9r
   rw [abs_le]; constructor
   · have h1 : (num * T9 : ℝ) / den - 1 < ((num * T9 / den : ℕ) : ℝ) := by
       have := hdiv_b.2; push_cast at this; linarith
     have h2 := dlR (llt h1) (llt hT9r)
     rw [sub_div, show (num * T9 : ℝ) / den / T9 = x by
       simp only [x]; field_simp [ngt hT9r, ngt hdenr]] at h2
     linarith
   · have h1 : ((num * T9 / den : ℕ) : ℝ) ≤ (num * T9 : ℝ) / den := by
       have := hdiv_b.1; push_cast at this; linarith
     have h2 := dlR h1 (llt hT9r)
     rw [show (num * T9 : ℝ) / den / T9 = x by
       simp only [x]; field_simp [ngt hT9r, ngt hdenr]] at h2
     linarith
 have hdiff_eq : (diff9 : ℝ) / T9 - r =
     ((((num * T9 / den : ℕ) : ℝ) / T9) - x) - (k : ℝ) * ((L146 : ℝ) / T9 - π / 2) := by
   simp only [diff9, r, x, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div]; ring
 rw [hdiff_eq]
 have hk_abs : |(k : ℝ) * ((L146 : ℝ) / T9 - π / 2)| =
     (k : ℝ) * |(L146 : ℝ) / T9 - π / 2| := by
   rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
 calc |((((num * T9 / den : ℕ) : ℝ) / T9) - x) - (k : ℝ) * ((L146 : ℝ) / T9 - π / 2)|
     ≤ |(((num * T9 / den : ℕ) : ℝ) / T9) - x| + |(k : ℝ) * ((L146 : ℝ) / T9 - π / 2)| := abs_sub _ _
   _ = |(((num * T9 / den : ℕ) : ℝ) / T9) - x| + (k : ℝ) * |(L146 : ℝ) / T9 - π / 2| := by rw [hk_abs]
   _ ≤ 1 / T9 + 65 * (3 / (10 : ℝ) ^ 10) := add_le_add hdiv_err (mul_le_mul hkr hpi_err (abn _) (by norm_num))
   _ ≤ 25 / T9 := by unfold T9; norm_num
lemma L199 (k : ℕ) (diff9 : ℤ) (r : ℝ)
   (hb1 : -790000000 ≤ diff9) (hb2 : diff9 ≤ 790000000)
   (herr_r : |(diff9 : ℝ) / (T9 : ℝ) - r| ≤ 25 / (T9 : ℝ)) :
   let res := if 0 ≤ diff9 then
       L193 k (L187 diff9.toNat) (L188 diff9.toNat)
     else
       L193 k (-L187 (-diff9).toNat) (L188 (-diff9).toNat);
   |(res.1 : ℝ) / (T9 : ℝ) - sin (r + (k : ℝ) * (π / 2))| ≤ 60 / (T9 : ℝ) ∧
   |(res.2 : ℝ) / (T9 : ℝ) - cos (r + (k : ℝ) * (π / 2))| ≤ 60 / (T9 : ℝ) := by
 intro res
 dsimp only [res]
 split_ifs with h0
 · set u := diff9.toNat
   have hu_eq : (u : ℝ) = (diff9 : ℝ) := by
     have : (u : ℤ) = diff9 := Int.toNat_of_nonneg h0
     exact_mod_cast this
   have hu_le : u ≤ 790000000 := Int.toNat_le.mpr hb2
   have hs0 := L191 hu_le
   have hc0 := L192 hu_le
   rw [hu_eq] at hs0 hc0
   have hs : |(L187 u : ℝ) / T9 - sin r| ≤ 60 / T9 := by
     calc |(L187 u : ℝ) / T9 - sin r|
         ≤ |(L187 u : ℝ) / T9 - sin ((diff9 : ℝ) / T9)| +
           |sin ((diff9 : ℝ) / T9) - sin r| := abS _ _ _
       _ ≤ 32 / T9 + |(diff9 : ℝ) / T9 - r| := add_le_add hs0 (abs_sin_sub_sin_le _ _)
       _ ≤ 32 / T9 + 25 / T9 := add_le_add le_rfl herr_r
       _ ≤ 60 / T9 := by unfold T9; norm_num
   have hc : |(L188 u : ℝ) / T9 - cos r| ≤ 60 / T9 := by
     calc |(L188 u : ℝ) / T9 - cos r|
         ≤ |(L188 u : ℝ) / T9 - cos ((diff9 : ℝ) / T9)| +
           |cos ((diff9 : ℝ) / T9) - cos r| := abS _ _ _
       _ ≤ 32 / T9 + |(diff9 : ℝ) / T9 - r| := add_le_add hc0 (abs_cos_sub_cos_le _ _)
       _ ≤ 32 / T9 + 25 / T9 := add_le_add le_rfl herr_r
       _ ≤ 60 / T9 := by unfold T9; norm_num
   exact L195 k hs hc
 · set u := (-diff9).toNat
   have hu_eq : (u : ℝ) = -(diff9 : ℝ) := by
     have : (u : ℤ) = -diff9 := Int.toNat_of_nonneg (by linarith)
     exact_mod_cast this
   have hu_le : u ≤ 790000000 := Int.toNat_le.mpr (by change -diff9 ≤ 790000000; linarith)
   have hs0 := L191 hu_le
   have hc0 := L192 hu_le
   rw [hu_eq, neg_div, sin_neg] at hs0
   rw [hu_eq, neg_div, cos_neg] at hc0
   have hs : |((-L187 u : ℤ) : ℝ) / T9 - sin r| ≤ 60 / T9 := by
     have hs1 : |((-L187 u : ℤ) : ℝ) / T9 - sin ((diff9 : ℝ) / T9)| ≤ 32 / T9 := by
       have hrew : ((-L187 u : ℤ) : ℝ) / T9 - sin ((diff9 : ℝ) / T9) =
           -((L187 u : ℝ) / T9 - (-sin ((diff9 : ℝ) / T9))) := by push_cast; ring
       rw [hrew, abs_neg]; exact hs0
     calc |((-L187 u : ℤ) : ℝ) / T9 - sin r|
         ≤ |((-L187 u : ℤ) : ℝ) / T9 - sin ((diff9 : ℝ) / T9)| +
           |sin ((diff9 : ℝ) / T9) - sin r| := abS _ _ _
       _ ≤ 32 / T9 + |(diff9 : ℝ) / T9 - r| := add_le_add hs1 (abs_sin_sub_sin_le _ _)
       _ ≤ 32 / T9 + 25 / T9 := add_le_add le_rfl herr_r
       _ ≤ 60 / T9 := by unfold T9; norm_num
   have hc : |(L188 u : ℝ) / T9 - cos r| ≤ 60 / T9 := by
     calc |(L188 u : ℝ) / T9 - cos r|
         ≤ |(L188 u : ℝ) / T9 - cos ((diff9 : ℝ) / T9)| +
           |cos ((diff9 : ℝ) / T9) - cos r| := abS _ _ _
       _ ≤ 32 / T9 + |(diff9 : ℝ) / T9 - r| := add_le_add hc0 (abs_cos_sub_cos_le _ _)
       _ ≤ 32 / T9 + 25 / T9 := add_le_add le_rfl herr_r
       _ ≤ 60 / T9 := by unfold T9; norm_num
   exact L195 k hs hc
lemma L200 {num den : ℕ} (hden : 0 < den) (hle : (num : ℝ) / (den : ℝ) ≤ 100) :
   |((L196 num den).1 : ℝ) / (T9 : ℝ) - sin ((num : ℝ) / (den : ℝ))| ≤ 60 / (T9 : ℝ) ∧
   |((L196 num den).2 : ℝ) / (T9 : ℝ) - cos ((num : ℝ) / (den : ℝ))| ≤ 60 / (T9 : ℝ) := by
 obtain ⟨hk_le, hb1, hb2⟩ := L197 hden hle
 set k := (2 * num * T9 + den * L146) / (2 * den * L146)
 set diff9 : ℤ := ((num * T9 / den : ℕ) : ℤ) - (k : ℤ) * (L146 : ℤ)
 set r : ℝ := (num : ℝ) / (den : ℝ) - (k : ℝ) * (π / 2)
 have hx_eq : r + (k : ℝ) * (π / 2) = (num : ℝ) / (den : ℝ) := by simp only [r]; ring
 have herr := L198 (num := num) hden hk_le
 have hcore := L199 k diff9 r hb1 hb2 herr
 simpa only [L196, hx_eq] using hcore
def L201 (num den : ℕ) : ℤ × ℤ :=
 let q := (2 * num + den) / (2 * den)
 let rem : ℤ := (num : ℤ) - (q : ℤ) * (den : ℤ)
 if 0 ≤ rem then
   let u := (rem.toNat * L146) / den
   L193 q (L187 u) (L188 u)
 else
   let u := ((-rem).toNat * L146) / den
   L193 q (-L187 u) (L188 u)
lemma L202 (num : ℕ) {den : ℕ} (hden : 0 < den) :
   |((L201 num den).1 : ℝ) / (T9 : ℝ) - sin (((num : ℝ) / (den : ℝ)) * (π / 2))| ≤
     35 / (T9 : ℝ) ∧
   |((L201 num den).2 : ℝ) / (T9 : ℝ) - cos (((num : ℝ) / (den : ℝ)) * (π / 2))| ≤
     35 / (T9 : ℝ) := by
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 unfold L201; dsimp only
 set q := (2 * num + den) / (2 * den)
 set rem : ℤ := (num : ℤ) - (q : ℤ) * (den : ℤ)
 set r : ℝ := ((rem : ℝ) / (den : ℝ)) * (π / 2)
 have harg : r + (q : ℝ) * (π / 2) = ((num : ℝ) / (den : ℝ)) * (π / 2) := by
   simp only [r, rem]; push_cast; field_simp [ngt hdenr]; ring
 have hrem_abs : 2 * rem.natAbs ≤ den := by
   have h2d : 0 < 2 * den := by omega
   have hmod := Nat.div_add_mod (2 * num + den) (2 * den)
   have hlt := Nat.mod_lt (2 * num + den) h2d
   have h1 : 2 * (q : ℤ) * den ≤ 2 * num + den := by
     have : q * (2 * den) ≤ 2 * num + den := Nat.div_mul_le_self _ _
     zify at this ⊢; linarith
   have h2 : (2 * num + den : ℤ) < 2 * (q + 1) * den := by
     have hmod' : (2 * den) * q + (2 * num + den) % (2 * den) = 2 * num + den := Nat.div_add_mod _ _
     have hcomm : (q + 1) * (2 * den) = (2 * den) * q + 2 * den := by ring
     have : 2 * num + den < (q + 1) * (2 * den) := by omega
     zify at this ⊢; linarith
   have h3 : -(den : ℤ) ≤ 2 * rem ∧ 2 * rem ≤ (den : ℤ) := by simp only [rem]; constructor <;> linarith
   omega
 have hu_bound : ∀ m : ℕ, 2 * m ≤ den →
     (m * L146) / den ≤ 790000000 ∧
     |(((m * L146 / den : ℕ) : ℝ) / T9) - ((m : ℝ) / den) * (π / 2)| ≤ 2 / (T9 : ℝ) := by
   intro m hm
   have hdiv := L140 (m * L146) den hden
   constructor
   · have hH : L146 ≤ 2 * 790000000 := by unfold L146; norm_num
     have hmul : m * L146 ≤ den * 790000000 := by nlinarith
     exact Nat.div_le_of_le_mul hmul
   · have hm_r : (m : ℝ) / den ≤ 1 / 2 := by
       rw [div_le_div_iff₀ hdenr (by norm_num : (0 : ℝ) < 2)]
       have : 2 * (m : ℝ) ≤ (den : ℝ) := by exact_mod_cast hm
       linarith
     have hdiv_e : |(((m * L146 / den : ℕ) : ℝ) / T9) - ((m : ℝ) / den) * ((L146 : ℝ) / T9)| ≤
         1 / (T9 : ℝ) := by
       have hinv : (0 : ℝ) < 1 / (T9 : ℝ) := div_pos one_pos hT9r
       have hrew : ((m * L146 : ℕ) : ℝ) / den / T9 = ((m : ℝ) / den) * ((L146 : ℝ) / T9) := by
         push_cast; ring
       rw [abs_le]; constructor
       · have h1 := dlR (llt hdiv.2) (llt hT9r)
         rw [add_div] at h1; rw [hrew] at h1; linarith
       · have h1 := dlR hdiv.1 (llt hT9r)
         rw [hrew] at h1; linarith
     calc |(((m * L146 / den : ℕ) : ℝ) / T9) - ((m : ℝ) / den) * (π / 2)|
         ≤ |(((m * L146 / den : ℕ) : ℝ) / T9) - ((m : ℝ) / den) * ((L146 : ℝ) / T9)| +
           |((m : ℝ) / den) * ((L146 : ℝ) / T9 - π / 2)| := by
             have := abS ((((m * L146 / den : ℕ) : ℝ) / T9))
               (((m : ℝ) / den) * ((L146 : ℝ) / T9)) (((m : ℝ) / den) * (π / 2))
             simpa [mul_sub] using this
       _ ≤ 1 / T9 + (1 / 2) * (3 / (10 : ℝ) ^ 10) := by
           refine add_le_add hdiv_e ?_
           rw [abs_mul, abs_of_nonneg (by positivity)]
           exact mul_le_mul hm_r L151 (abn _) (by norm_num)
       _ ≤ 2 / T9 := by unfold T9; norm_num
 rw [← harg]
 split_ifs with h0
 · set m := rem.toNat
   have hm_le : 2 * m ≤ den := by omega
   have hm_r : (m : ℝ) = (rem : ℝ) := by
     have : (m : ℤ) = rem := Int.toNat_of_nonneg h0
     exact_mod_cast this
   have hub := hu_bound m hm_le
   set u := (m * L146) / den
   have hs0 := L191 hub.1
   have hc0 := L192 hub.1
   have herr : |(u : ℝ) / T9 - r| ≤ 2 / T9 := by simpa only [r, hm_r, u] using hub.2
   have hs : |(L187 u : ℝ) / T9 - sin r| ≤ 35 / T9 := by
     calc |(L187 u : ℝ) / T9 - sin r|
         ≤ |(L187 u : ℝ) / T9 - sin ((u : ℝ) / T9)| + |sin ((u : ℝ) / T9) - sin r| :=
           abS _ _ _
       _ ≤ 32 / T9 + 2 / T9 := add_le_add hs0 (le_trans (abs_sin_sub_sin_le _ _) herr)
       _ ≤ 35 / T9 := by unfold T9; norm_num
   have hc : |(L188 u : ℝ) / T9 - cos r| ≤ 35 / T9 := by
     calc |(L188 u : ℝ) / T9 - cos r|
         ≤ |(L188 u : ℝ) / T9 - cos ((u : ℝ) / T9)| + |cos ((u : ℝ) / T9) - cos r| :=
           abS _ _ _
       _ ≤ 32 / T9 + 2 / T9 := add_le_add hc0 (le_trans (abs_cos_sub_cos_le _ _) herr)
       _ ≤ 35 / T9 := by unfold T9; norm_num
   exact L195 q hs hc
 · set m := (-rem).toNat
   have hm_le : 2 * m ≤ den := by omega
   have hm_r : (m : ℝ) = -(rem : ℝ) := by
     have : (m : ℤ) = -rem := Int.toNat_of_nonneg (by omega)
     exact_mod_cast this
   have hub := hu_bound m hm_le
   set u := (m * L146) / den
   have hs0 := L191 hub.1
   have hc0 := L192 hub.1
   have herr : |(u : ℝ) / T9 - (-r)| ≤ 2 / T9 := by
     have hr : -r = ((m : ℝ) / den) * (π / 2) := by simp only [r, hm_r]; ring
     simpa only [hr, u] using hub.2
   have hs : |((-L187 u : ℤ) : ℝ) / T9 - sin r| ≤ 35 / T9 := by
     have hs1 : |((-L187 u : ℤ) : ℝ) / T9 - sin (-(u : ℝ) / T9)| ≤ 32 / T9 := by
       rw [neg_div, sin_neg]
       have hrew : ((-L187 u : ℤ) : ℝ) / T9 - (-sin ((u : ℝ) / T9)) =
           -((L187 u : ℝ) / T9 - sin ((u : ℝ) / T9)) := by push_cast; ring
       rw [hrew, abs_neg]; exact hs0
     have herr' : |-(u : ℝ) / T9 - r| ≤ 2 / T9 := by
       have : -(u : ℝ) / T9 - r = -((u : ℝ) / T9 - (-r)) := by ring
       rw [this, abs_neg]; exact herr
     calc |((-L187 u : ℤ) : ℝ) / T9 - sin r|
         ≤ |((-L187 u : ℤ) : ℝ) / T9 - sin (-(u : ℝ) / T9)| +
           |sin (-(u : ℝ) / T9) - sin r| := abS _ _ _
       _ ≤ 32 / T9 + 2 / T9 := add_le_add hs1 (le_trans (abs_sin_sub_sin_le _ _) herr')
       _ ≤ 35 / T9 := by unfold T9; norm_num
   have hc : |(L188 u : ℝ) / T9 - cos r| ≤ 35 / T9 := by
     have herr' : |-(u : ℝ) / T9 - r| ≤ 2 / T9 := by
       have : -(u : ℝ) / T9 - r = -((u : ℝ) / T9 - (-r)) := by ring
       rw [this, abs_neg]; exact herr
     have hc0' : |(L188 u : ℝ) / T9 - cos (-(u : ℝ) / T9)| ≤ 32 / T9 := by
       rwa [neg_div, cos_neg]
     calc |(L188 u : ℝ) / T9 - cos r|
         ≤ |(L188 u : ℝ) / T9 - cos (-(u : ℝ) / T9)| +
           |cos (-(u : ℝ) / T9) - cos r| := abS _ _ _
       _ ≤ 32 / T9 + 2 / T9 := add_le_add hc0' (le_trans (abs_cos_sub_cos_le _ _) herr')
       _ ≤ 35 / T9 := by unfold T9; norm_num
   exact L195 q hs hc
lemma L203 {a b c : ℝ} (hc : 0 ≤ c) : min a b / c = min (a / c) (b / c) := by
 rcases le_total a b with h | h
 · rw [min_eq_left h, min_eq_left (dlR h hc)]
 · rw [min_eq_right h, min_eq_right (dlR h hc)]
lemma L204 (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
 cases z with
 | ofNat n => simp
 | negSucc n =>
   simp only [Int.cast_negSucc, Int.natAbs_negSucc, Nat.cast_succ]
   rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
def L205 (an ad ln ld num den : ℕ) : ℕ :=
 if num = 0 then
   ((an * ld + 2 * ad * ln) * T + an * ld - 1) / (an * ld)
 else
   let sc := L196 num den
   let sinc9 : ℤ := (sc.1 * (den : ℤ)) / (num : ℤ)
   let eSinc9 : ℕ := (60 * den + num - 1) / num + 1
   let D2 : ℕ := an * an * den * den + 4 * ad * ad * num * num
   let totNum : ℤ :=
     ((ld - ln : ℕ) : ℤ) * sinc9 * (D2 : ℤ) +
     (ln : ℤ) * (((an * an : ℕ) : ℤ) * sinc9 + ((2 * an * ad : ℕ) : ℤ) * sc.2) * ((den * den : ℕ) : ℤ)
   let valT : ℕ := (totNum.natAbs * T + ld * D2 * T9 - 1) / (ld * D2 * T9)
   let err9 : ℕ := eSinc9 + (120 * ln * ad + ld * an - 1) / (ld * an)
   valT + (err9 + 999) / 1000
lemma L206 {an ad ln ld num den : ℕ}
   (han : 0 < an) (had : 0 < ad) (hln : ln ≤ ld) (hld : 0 < ld)
   (hden : 0 < den) (hle : (num : ℝ) / (den : ℝ) ≤ 100) :
   |gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) ((num : ℝ) / den)| ≤
     (L205 an ad ln ld num den : ℝ) / (T : ℝ) := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hanr : (0 : ℝ) < (an : ℝ) := Nat.cast_pos.mpr han
 have hadr : (0 : ℝ) < (ad : ℝ) := Nat.cast_pos.mpr had
 have hldr : (0 : ℝ) < (ld : ℝ) := Nat.cast_pos.mpr hld
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 unfold L205
 split_ifs with h0
 · subst h0
   have hg0 : gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) ((0 : ℕ) / (den : ℝ)) =
       ((an : ℝ) * ld + 2 * ad * ln) / ((an : ℝ) * ld) := by
     unfold gMix gOne L80
     simp only [Nat.cast_zero, zero_div, ↓reduceIte, cos_zero]
     field_simp [ngt hanr, ngt hadr, ngt hldr]; ring
   rw [hg0, abs_of_nonneg (by positivity)]
   have hceil := L139 ((an * ld + 2 * ad * ln) * T) (an * ld) (Nat.mul_pos han hld)
   rw [le_div_iff₀ hTr]
   calc ((an : ℝ) * ld + 2 * ad * ln) / ((an : ℝ) * ld) * T
       = (((an * ld + 2 * ad * ln) * T : ℕ) : ℝ) / ((an * ld : ℕ) : ℝ) := by push_cast; ring
     _ ≤ _ := hceil
 · have hnum : 0 < num := Nat.pos_of_ne_zero h0
   have hnumr : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
   have hsc := L200 hden hle
   set sc := L196 num den
   set sinc9 : ℤ := (sc.1 * (den : ℤ)) / (num : ℤ)
   set eSinc9 : ℕ := (60 * den + num - 1) / num + 1
   set D2 : ℕ := an * an * den * den + 4 * ad * ad * num * num
   set totNum : ℤ :=
     ((ld - ln : ℕ) : ℤ) * sinc9 * (D2 : ℤ) +
     (ln : ℤ) * (((an * an : ℕ) : ℤ) * sinc9 + ((2 * an * ad : ℕ) : ℤ) * sc.2) * ((den * den : ℕ) : ℤ)
   have hD2_pos : 0 < D2 := by positivity
   have hD2r : (0 : ℝ) < (D2 : ℝ) := Nat.cast_pos.mpr hD2_pos
   have hx_pos : 0 < (num : ℝ) / den := div_pos hnumr hdenr
   have hsinc_err : |(sinc9 : ℝ) / T9 - L80 ((num : ℝ) / den)| ≤ (eSinc9 : ℝ) / T9 := by
     unfold L80; rw [if_neg (ngt hx_pos)]
     have hed := L141 (sc.1 * (den : ℤ)) num hnum
     have hed' : |(sinc9 : ℝ) / T9 - ((sc.1 : ℝ) / T9) * ((den : ℝ) / num)| ≤ 1 / T9 := by
       have hrew : (sinc9 : ℝ) / T9 - ((sc.1 : ℝ) / T9) * ((den : ℝ) / num) =
           ((sinc9 : ℝ) - ((sc.1 * (den : ℤ) : ℤ) : ℝ) / num) / T9 := by
         simp only [Int.cast_mul, Int.cast_natCast]; ring
       rw [hrew, abs_div, abs_of_pos hT9r]
       exact dlR hed (llt hT9r)
     have hdiv_s : |((sc.1 : ℝ) / T9) * ((den : ℝ) / num) - sin ((num : ℝ) / den) / ((num : ℝ) / den)| ≤
         (60 * (den : ℝ) / num) / T9 := by
       have hrew : ((sc.1 : ℝ) / T9) * ((den : ℝ) / num) - sin ((num : ℝ) / den) / ((num : ℝ) / den) =
           ((sc.1 : ℝ) / T9 - sin ((num : ℝ) / den)) * ((den : ℝ) / num) := by
         field_simp [ngt hnumr, ngt hdenr]
       rw [hrew, abs_mul, abs_of_pos (div_pos hdenr hnumr)]
       calc |(sc.1 : ℝ) / T9 - sin ((num : ℝ) / den)| * ((den : ℝ) / num)
           ≤ (60 / T9) * ((den : ℝ) / num) := mlR hsc.1 (by positivity)
         _ = (60 * (den : ℝ) / num) / T9 := by ring
     have hceil := L139 (60 * den) num hnum
     calc |(sinc9 : ℝ) / T9 - sin ((num : ℝ) / den) / ((num : ℝ) / den)|
         ≤ |(sinc9 : ℝ) / T9 - ((sc.1 : ℝ) / T9) * ((den : ℝ) / num)| +
           |((sc.1 : ℝ) / T9) * ((den : ℝ) / num) - sin ((num : ℝ) / den) / ((num : ℝ) / den)| :=
           abS _ _ _
       _ ≤ 1 / T9 + (60 * (den : ℝ) / num) / T9 := add_le_add hed' hdiv_s
       _ = (60 * (den : ℝ) / num + 1) / T9 := by ring
       _ ≤ (eSinc9 : ℝ) / T9 := by
           apply dlR _ (llt hT9r)
           simp only [eSinc9, Nat.cast_add, Nat.cast_one]
           push_cast at hceil; linarith
   have hg_eq : gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) ((num : ℝ) / den) =
       ((((ld - ln : ℕ) : ℝ) * L80 ((num : ℝ) / den) * D2 +
         (ln : ℝ) * ((an : ℝ) * an * L80 ((num : ℝ) / den) +
           2 * an * ad * cos ((num : ℝ) / den)) * (den * den))) / ((ld : ℝ) * D2) := by
     have hsub : ((ld - ln : ℕ) : ℝ) = (ld : ℝ) - (ln : ℝ) := Nat.cast_sub hln
     have hD2_eq : (D2 : ℝ) = (an : ℝ) * an * (den * den) + 4 * (ad * ad) * (num * num) := by
       simp only [D2]; push_cast; ring
     have hden_pos : ((an : ℝ) / ad) ^ 2 + 4 * ((num : ℝ) / den) ^ 2 ≠ 0 := by positivity
     have hg1 : gOne ((an : ℝ) / ad) ((num : ℝ) / den) =
         (((an : ℝ) * an * L80 ((num : ℝ) / den) +
           2 * an * ad * cos ((num : ℝ) / den)) * (den * den)) / (D2 : ℝ) := by
       unfold gOne
       field_simp [ngt hadr, ngt hdenr, ngt hD2r, hden_pos]
       rw [hD2_eq]; ring
     unfold gMix; rw [hg1, hsub]
     field_simp [ngt hldr, ngt hD2r]
   have htot_eq : (totNum : ℝ) / ((ld : ℝ) * D2 * T9) =
       ((((ld - ln : ℕ) : ℝ) * ((sinc9 : ℝ) / T9) * D2 +
         (ln : ℝ) * ((an : ℝ) * an * ((sinc9 : ℝ) / T9) +
           2 * an * ad * ((sc.2 : ℝ) / T9)) * (den * den))) / ((ld : ℝ) * D2) := by
     simp only [totNum, Int.cast_add, Int.cast_mul, Int.cast_natCast]
     push_cast; field_simp [ngt hldr, ngt hD2r, ngt hT9r]
   have hdiff_le : |gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) ((num : ℝ) / den) -
         (totNum : ℝ) / ((ld : ℝ) * D2 * T9)| ≤
       (((eSinc9 + (120 * ln * ad + ld * an - 1) / (ld * an) + 999) / 1000 : ℕ) : ℝ) / T := by
     rw [hg_eq, htot_eq]
     have hrew :
         ((((ld - ln : ℕ) : ℝ) * L80 ((num : ℝ) / den) * D2 +
           (ln : ℝ) * ((an : ℝ) * an * L80 ((num : ℝ) / den) +
             2 * an * ad * cos ((num : ℝ) / den)) * (den * den))) / ((ld : ℝ) * D2) -
         ((((ld - ln : ℕ) : ℝ) * ((sinc9 : ℝ) / T9) * D2 +
           (ln : ℝ) * ((an : ℝ) * an * ((sinc9 : ℝ) / T9) +
             2 * an * ad * ((sc.2 : ℝ) / T9)) * (den * den))) / ((ld : ℝ) * D2) =
         ((((ld - ln : ℕ) : ℝ) * D2 + (ln : ℝ) * (an * an * (den * den))) / ((ld : ℝ) * D2)) *
           (L80 ((num : ℝ) / den) - (sinc9 : ℝ) / T9) +
         (((ln : ℝ) * (2 * an * ad * (den * den))) / ((ld : ℝ) * D2)) *
           (cos ((num : ℝ) / den) - (sc.2 : ℝ) / T9) := by
       field_simp [ngt hldr, ngt hD2r]; ring
     rw [hrew]
     have hD2_ge : (an : ℝ) * an * (den * den) ≤ (D2 : ℝ) := by
       simp only [D2]; push_cast; nlinarith [sq_nonneg ((ad : ℝ) * num)]
     have hw1 : (((ld - ln : ℕ) : ℝ) * D2 + (ln : ℝ) * (an * an * (den * den))) / ((ld : ℝ) * D2) ≤ 1 := by
       rw [div_le_one (mul_pos hldr hD2r)]
       have hsub : ((ld - ln : ℕ) : ℝ) = (ld : ℝ) - (ln : ℝ) := Nat.cast_sub hln
       rw [hsub]; nlinarith [Nat.cast_nonneg (α := ℝ) ln]
     have hw2 : ((ln : ℝ) * (2 * an * ad * (den * den))) / ((ld : ℝ) * D2) ≤
         2 * (ln : ℝ) * ad / ((ld : ℝ) * an) := by
       rw [div_le_div_iff₀ (mul_pos hldr hD2r) (mul_pos hldr hanr)]
       calc (ln : ℝ) * (2 * an * ad * (den * den)) * ((ld : ℝ) * an)
           = (2 * (ln : ℝ) * ad * ld) * ((an : ℝ) * an * (den * den)) := by ring
         _ ≤ (2 * (ln : ℝ) * ad * ld) * (D2 : ℝ) :=
             mlL hD2_ge (by positivity)
         _ = 2 * (ln : ℝ) * ad * ((ld : ℝ) * D2) := by ring
     have hceil1 := L139 (120 * ln * ad) (ld * an) (Nat.mul_pos hld han)
     have hceil2 := L139 (eSinc9 + (120 * ln * ad + ld * an - 1) / (ld * an)) 1000 (by norm_num)
     calc |((((ld - ln : ℕ) : ℝ) * D2 + (ln : ℝ) * (an * an * (den * den))) / ((ld : ℝ) * D2)) *
             (L80 ((num : ℝ) / den) - (sinc9 : ℝ) / T9) +
           (((ln : ℝ) * (2 * an * ad * (den * den))) / ((ld : ℝ) * D2)) *
             (cos ((num : ℝ) / den) - (sc.2 : ℝ) / T9)|
         ≤ |((((ld - ln : ℕ) : ℝ) * D2 + (ln : ℝ) * (an * an * (den * den))) / ((ld : ℝ) * D2)) *
             (L80 ((num : ℝ) / den) - (sinc9 : ℝ) / T9)| +
           |(((ln : ℝ) * (2 * an * ad * (den * den))) / ((ld : ℝ) * D2)) *
             (cos ((num : ℝ) / den) - (sc.2 : ℝ) / T9)| := abA _ _
       _ = ((((ld - ln : ℕ) : ℝ) * D2 + (ln : ℝ) * (an * an * (den * den))) / ((ld : ℝ) * D2)) *
             |L80 ((num : ℝ) / den) - (sinc9 : ℝ) / T9| +
           (((ln : ℝ) * (2 * an * ad * (den * den))) / ((ld : ℝ) * D2)) *
             |cos ((num : ℝ) / den) - (sc.2 : ℝ) / T9| := by
           have h1_nn : 0 ≤ (((ld - ln : ℕ) : ℝ) * D2 + (ln : ℝ) * (an * an * (den * den))) / ((ld : ℝ) * D2) := by positivity
           have h2_nn : 0 ≤ ((ln : ℝ) * (2 * an * ad * (den * den))) / ((ld : ℝ) * D2) := by positivity
           rw [abs_mul, abs_of_nonneg h1_nn, abs_mul, abs_of_nonneg h2_nn]
       _ ≤ 1 * ((eSinc9 : ℝ) / T9) + (2 * (ln : ℝ) * ad / ((ld : ℝ) * an)) * (60 / T9) := by
           refine add_le_add ?_ ?_
           · exact mul_le_mul hw1 (by rw [abs_sub_comm]; exact hsinc_err) (abn _) zero_le_one
           · exact mul_le_mul hw2 (by rw [abs_sub_comm]; exact hsc.2) (abn _) (by positivity)
       _ = ((eSinc9 : ℝ) + ((120 * ln * ad : ℕ) : ℝ) / ((ld * an : ℕ) : ℝ)) / T9 := by push_cast; ring
       _ ≤ (((eSinc9 + (120 * ln * ad + ld * an - 1) / (ld * an) : ℕ) : ℝ) / 1000) / T := by
           have hT9_eq : (T9 : ℝ) = 1000 * (T : ℝ) := by unfold T9 T; norm_num
           rw [hT9_eq, ← div_div]
           apply dlR _ (llt hTr)
           apply dlR _ (by norm_num)
           simp only [Nat.cast_add]; linarith
       _ ≤ _ := dlR hceil2 (llt hTr)
   have hval_le : |(totNum : ℝ) / ((ld : ℝ) * D2 * T9)| ≤
       (((totNum.natAbs * T + ld * D2 * T9 - 1) / (ld * D2 * T9) : ℕ) : ℝ) / T := by
     have hden_nat : 0 < ld * D2 * T9 := by unfold T9; positivity
     have hceil := L139 (totNum.natAbs * T) (ld * D2 * T9) hden_nat
     rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (ld : ℝ) * D2 * T9), le_div_iff₀ hTr,
       L204 totNum]
     calc (totNum.natAbs : ℝ) / ((ld : ℝ) * D2 * T9) * T
         = ((totNum.natAbs * T : ℕ) : ℝ) / ((ld * D2 * T9 : ℕ) : ℝ) := by push_cast; ring
       _ ≤ _ := hceil
   have htri := abs_sub_abs_le_abs_sub
     (gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) ((num : ℝ) / den))
     ((totNum : ℝ) / ((ld : ℝ) * D2 * T9))
   simp only [Nat.cast_add, add_div]
   linarith
def L207 (qt : QTag) (an ad ln ld A B n epsT : ℕ) : ℕ :=
 L142 (fun i =>
   (if i = 0 ∨ i = n then 1 else 2) *
     L176 qt (L205 an ad ln ld (A * n + i * (B - A)) n + epsT)) 12 0 (n + 1)
lemma L208 (qt : QTag) {an ad ln ld A B n epsT : ℕ}
   (han : 0 < an) (had : 0 < ad) (hln : ln ≤ ld) (hld : 0 < ld)
   (hAB : A < B) (hB : B ≤ 100) (hn1 : 1 ≤ n) (hn_fuel : n + 1 ≤ 2 ^ 12)
   (heps : L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) (A : ℝ) *
     (((B : ℝ) - (A : ℝ)) / (n : ℝ)) ^ 2 / 8 ≤ (epsT : ℝ) / (T : ℝ)) :
   (2 / π) * ∫ x in (A : ℝ)..(B : ℝ),
       |gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) x| ^ qVal qt ≤
     ((T9 : ℝ) * (((B - A : ℕ) : ℝ)) * (L207 qt an ad ln ld A B n epsT : ℝ)) /
       ((L147 : ℝ) * (n : ℝ) * (T : ℝ)) := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
 have hABr : (A : ℝ) < (B : ℝ) := by exact_mod_cast hAB
 have ha_pos : (0 : ℝ) < (an : ℝ) / ad := div_pos (Nat.cast_pos.mpr han) (Nat.cast_pos.mpr had)
 have hlam0 : (0 : ℝ) ≤ (ln : ℝ) / ld := by positivity
 have hlam1 : (ln : ℝ) / (ld : ℝ) ≤ 1 := by
   rw [div_le_one (Nat.cast_pos.mpr hld)]; exact_mod_cast hln
 obtain ⟨gm', hgm, hgm'⟩ := L130 ha_pos hlam0 hlam1 (Nat.cast_nonneg A)
 have hM2_nn : 0 ≤ L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) (A : ℝ) := by
   obtain ⟨d2, _, hd2⟩ := hgm' (A : ℝ) le_rfl
   exact le_trans (abn d2) hd2
 let U : ℕ → ℝ := fun i =>
   (L176 qt (L205 an ad ln ld (A * n + i * (B - A)) n + epsT) : ℝ) / (T : ℝ)
 have hU : ∀ i ≤ n,
     (|gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) ((A : ℝ) + (i : ℝ) * (((B : ℝ) - (A : ℝ)) / (n : ℝ)))| +
       L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) (A : ℝ) * (((B : ℝ) - (A : ℝ)) / (n : ℝ)) ^ 2 / 8) ^ qVal qt ≤
     U i := by
   intro i hi
   have hx_eq : (A : ℝ) + (i : ℝ) * (((B : ℝ) - (A : ℝ)) / (n : ℝ)) =
       ((A * n + i * (B - A) : ℕ) : ℝ) / (n : ℝ) := by
     have hBA : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := Nat.cast_sub (llt hAB)
     push_cast; rw [hBA]; field_simp [ngt hnr]
   have hx_le : ((A * n + i * (B - A) : ℕ) : ℝ) / (n : ℝ) ≤ 100 := by
     rw [div_le_iff₀ hnr]
     have h1 : A * n + i * (B - A) ≤ B * n := by
       have : i * (B - A) ≤ n * (B - A) := Nat.mul_le_mul_right _ hi
       have hBA : A * n + n * (B - A) = B * n := by
         have : B = A + (B - A) := by omega
         calc A * n + n * (B - A) = (A + (B - A)) * n := by ring
           _ = B * n := by rw [← this]
       omega
     have h2 : B * n ≤ 100 * n := Nat.mul_le_mul_right n hB
     exact_mod_cast le_trans h1 h2
   have hpt := L206 han had hln hld (by omega : 0 < n) hx_le
   rw [← hx_eq] at hpt
   have hsum_le : |gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) ((A : ℝ) + (i : ℝ) * (((B : ℝ) - (A : ℝ)) / (n : ℝ)))| +
       L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) (A : ℝ) * (((B : ℝ) - (A : ℝ)) / (n : ℝ)) ^ 2 / 8 ≤
       ((L205 an ad ln ld (A * n + i * (B - A)) n + epsT : ℕ) : ℝ) / (T : ℝ) := by
     simp only [Nat.cast_add, add_div]; linarith
   exact le_trans (rpl (by positivity) hsum_le (by linarith [L177 qt]))
     (L178 qt _)
 have hgrid := L111 hABr hM2_nn (L177 qt) n hn1
   (fun x _ => hgm x) (fun x hx => hgm' x hx.1) U hU
 have hsum_eq : ∑ i ∈ Finset.range (n + 1), (if i = 0 ∨ i = n then (1 : ℝ) else 2) * U i =
     (L207 qt an ad ln ld A B n epsT : ℝ) / (T : ℝ) := by
   unfold L207
   rw [L143 _ 12 0 (n + 1) hn_fuel]
   simp only [Nat.zero_add, Nat.cast_sum, sum_div]
   refine sum_congr rfl fun i _ => ?_
   simp only [U, Nat.cast_mul]
   split_ifs <;> push_cast <;> ring
 rw [hsum_eq] at hgrid
 have hpi : 2 / π ≤ 2 * (T9 : ℝ) / (L147 : ℝ) := by
   have hlo_pos : (0 : ℝ) < (L147 : ℝ) / (T9 : ℝ) := by unfold L147 T9; norm_num
   have h1 := odl hlo_pos (llt L149)
   have h2 : (1 : ℝ) / ((L147 : ℝ) / (T9 : ℝ)) = (T9 : ℝ) / (L147 : ℝ) := by
     field_simp [ngt hT9r]
   rw [h2] at h1
   have h3 := mlL h1 (by norm_num : (0 : ℝ) ≤ 2)
   have hL : 2 / π = 2 * (1 / π) := by ring
   have hR : 2 * (T9 : ℝ) / (L147 : ℝ) = 2 * ((T9 : ℝ) / (L147 : ℝ)) := by ring
   linarith
 have hBA : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := Nat.cast_sub (llt hAB)
 have hint_nn : 0 ≤ ∫ x in (A : ℝ)..(B : ℝ), |gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) x| ^ qVal qt :=
   integral_nonneg (llt hABr) (fun x _ => rpn (abn _) _)
 calc (2 / π) * ∫ x in (A : ℝ)..(B : ℝ), |gMix ((an : ℝ) / ad) ((ln : ℝ) / ld) x| ^ qVal qt
     ≤ (2 * (T9 : ℝ) / (L147 : ℝ)) *
         ((((B : ℝ) - (A : ℝ)) / (2 * (n : ℝ))) * ((L207 qt an ad ln ld A B n epsT : ℝ) / (T : ℝ))) :=
       mul_le_mul hpi hgrid hint_nn (by unfold L147 T9; positivity)
   _ = ((T9 : ℝ) * (((B - A : ℕ) : ℝ)) * (L207 qt an ad ln ld A B n epsT : ℝ)) /
         ((L147 : ℝ) * (n : ℝ) * (T : ℝ)) := by
       rw [hBA]; ring
lemma L209 (d : ℕ) (t : ℝ) : |Dreal d t| ≤ (d : ℝ) + 1 := by
 unfold Dreal
 calc |∑ k ∈ Finset.range (d + 1), cos ((2 * (k : ℝ) - (d : ℝ)) * t)|
     ≤ ∑ k ∈ Finset.range (d + 1), |cos ((2 * (k : ℝ) - (d : ℝ)) * t)| :=
       abs_sum_le_sum_abs _ _
   _ ≤ ∑ _k ∈ Finset.range (d + 1), (1 : ℝ) := sum_le_sum fun k _ => abs_cos_le_one _
   _ = (d : ℝ) + 1 := by simp
lemma L210 (d : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : |L47 d s t| ≤ 1 / s := by
 unfold L47
 set N : ℝ := (d : ℝ) + 1
 set c := L19 s
 have hden : 0 < s ^ 2 + sin t ^ 2 := by positivity
 rw [abs_div, abs_of_pos hden]
 have hcsq : c ^ 2 = 1 + s ^ 2 := L21 s
 have htrig1 := cos_sq_add_sin_sq t
 have htrig2 := cos_sq_add_sin_sq (N * t)
 have hsq : (s * cos t * cos (N * t) - c * sin t * sin (N * t)) ^ 2 ≤
     s ^ 2 + sin t ^ 2 := by
   have hid : (s * cos t * cos (N * t) - c * sin t * sin (N * t)) ^ 2 +
       (s * cos t * sin (N * t) + c * sin t * cos (N * t)) ^ 2 =
       (s ^ 2 * cos t ^ 2 + c ^ 2 * sin t ^ 2) * (cos (N * t) ^ 2 + sin (N * t) ^ 2) := by
     ring
   have hcoeff : s ^ 2 * cos t ^ 2 + c ^ 2 * sin t ^ 2 = s ^ 2 + sin t ^ 2 := by
     linear_combination s ^ 2 * htrig1 + sin t ^ 2 * hcsq
   rw [htrig2, mul_one, hcoeff] at hid
   nlinarith [sq_nonneg (s * cos t * sin (N * t) + c * sin t * cos (N * t))]
 have hnum : |s * cos t * cos (N * t) - c * sin t * sin (N * t)| ≤
     (s ^ 2 + sin t ^ 2) / s := by
   have hmul : s ^ 2 * (s ^ 2 + sin t ^ 2) ≤ (s ^ 2 + sin t ^ 2) ^ 2 := by
     nlinarith [sq_nonneg (sin t)]
   have hsq2 : (s * cos t * cos (N * t) - c * sin t * sin (N * t)) ^ 2 ≤
       ((s ^ 2 + sin t ^ 2) / s) ^ 2 := by
     rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs)]; nlinarith
   exact abs_le_of_sq_le_sq hsq2 (by positivity)
 rw [div_le_div_iff₀ hden hs]
 have := (le_div_iff₀ hs).mp hnum
 linarith
def L211 (s9 : ℕ) : ℕ :=
 let n := T9 * T9 + (s9 + 1) * (s9 + 1)
 let g := T9 + s9 + 1
 let g1 := L152 n g
 let g2 := L152 n g1
 let g3 := L152 n g2
 L152 n g3
lemma L212 (s9 : ℕ) :
   T9 * T9 + (s9 + 1) * (s9 + 1) ≤ L211 s9 * L211 s9 := by
 unfold L211; dsimp only
 have hg : 0 < T9 + s9 + 1 := by omega
 exact L154 _ _ (L153 _ _ (L153 _ _ (L153 _ _ hg)))
def L213 (d num den : ℕ) : ℕ :=
 if num = 0 then (d + 1) * T
 else
   let s1 := (L201 num den).1
   if s1 ≤ 35 then (d + 1) * T
   else
     let sN := (L201 ((d + 1) * num) den).1
     let denom := (s1 - 35).toNat
     ((sN.natAbs + 35) * T + denom - 1) / denom
lemma L214 (d num : ℕ) {den : ℕ} (hden : 0 < den) :
   |Dreal d (((num : ℝ) / den) * (π / 2))| ≤ (L213 d num den : ℝ) / (T : ℝ) := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 unfold L213; dsimp only
 split_ifs with h0 h35
 · calc |Dreal d (((num : ℝ) / den) * (π / 2))| ≤ (d : ℝ) + 1 := L209 d _
     _ = (((d + 1) * T : ℕ) : ℝ) / T := by push_cast; field_simp [ngt hTr]
 · calc |Dreal d (((num : ℝ) / den) * (π / 2))| ≤ (d : ℝ) + 1 := L209 d _
     _ = (((d + 1) * T : ℕ) : ℝ) / T := by push_cast; field_simp [ngt hTr]
 · set s1 := (L201 num den).1
   set sN := (L201 ((d + 1) * num) den).1
   set denom := (s1 - 35).toNat
   have hdenom_pos : 0 < denom := by omega
   have hdenom_r : (denom : ℝ) = (s1 : ℝ) - 35 := by
     have : (denom : ℤ) = s1 - 35 := Int.toNat_of_nonneg (by omega)
     exact_mod_cast this
   have hsc1 := (L202 num hden).1
   have hscN := (L202 ((d + 1) * num) hden).1
   have hargN : ((((d + 1) * num : ℕ) : ℝ) / den) * (π / 2) =
       ((d : ℝ) + 1) * (((num : ℝ) / den) * (π / 2)) := by push_cast; ring
   rw [hargN] at hscN
   have hsin1_ge : (denom : ℝ) / T9 ≤ sin (((num : ℝ) / den) * (π / 2)) := by
     have h1 := (abs_le.mp hsc1).2
     rw [hdenom_r, sub_div]; linarith
   have hsin1_pos : 0 < sin (((num : ℝ) / den) * (π / 2)) :=
     lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hdenom_pos) hT9r) hsin1_ge
   have hsinN_le : |sin (((d : ℝ) + 1) * (((num : ℝ) / den) * (π / 2)))| ≤
       ((sN.natAbs + 35 : ℕ) : ℝ) / T9 := by
     have htri := abs_sub_abs_le_abs_sub
       (sin (((d : ℝ) + 1) * (((num : ℝ) / den) * (π / 2)))) ((sN : ℝ) / T9)
     rw [abs_sub_comm] at htri
     have habs : |(sN : ℝ) / T9| = (sN.natAbs : ℝ) / T9 := by
       rw [abs_div, abs_of_pos hT9r, L204]
     rw [habs] at htri
     simp only [Nat.cast_add, add_div]; linarith
   rw [L45 (ngt hsin1_pos), abs_div, abs_of_pos hsin1_pos]
   have hceil := L139 ((sN.natAbs + 35) * T) denom hdenom_pos
   calc |sin (((d : ℝ) + 1) * (((num : ℝ) / den) * (π / 2)))| /
         sin (((num : ℝ) / den) * (π / 2))
       ≤ (((sN.natAbs + 35 : ℕ) : ℝ) / T9) / ((denom : ℝ) / T9) :=
         div_le_div₀ (by positivity) hsinN_le (div_pos (Nat.cast_pos.mpr hdenom_pos) hT9r) hsin1_ge
     _ = (((sN.natAbs + 35) * T : ℕ) : ℝ) / (denom : ℝ) / T := by
         push_cast; field_simp [ngt hT9r, ngt hTr, ngt (Nat.cast_pos.mpr hdenom_pos)]
     _ ≤ _ := dlR hceil (llt hTr)
def L215 (d num den : ℕ) : ℤ × ℕ :=
 if num = 0 then ((((d + 1) * T : ℕ) : ℤ), 0)
 else
   let s1 := (L201 num den).1
   if s1 ≤ 35 then (0, (d + 1) * T)
   else
     let s1n := s1.toNat
     let sN := (L201 ((d + 1) * num) den).1
     let val : ℤ := (sN * (T : ℤ)) / (s1n : ℤ)
     let err : ℕ := 1 + (35 * (d + 2) * T + s1n - 1) / s1n
     (val, err)
lemma L216 (d num : ℕ) {den : ℕ} (hden : 0 < den) :
   |((L215 d num den).1 : ℝ) / (T : ℝ) -
     Dreal d (((num : ℝ) / den) * (π / 2))| ≤
     ((L215 d num den).2 : ℝ) / (T : ℝ) := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 unfold L215; dsimp only
 split_ifs with h0 h35
 · subst h0
   have hD0 : Dreal d (((0 : ℕ) / (den : ℝ)) * (π / 2)) = (d : ℝ) + 1 := by
     unfold Dreal; simp
   rw [hD0]
   have hrew : ((((d + 1) * T : ℕ) : ℤ) : ℝ) / T - ((d : ℝ) + 1) = 0 := by
     push_cast; field_simp [ngt hTr]; ring
   rw [hrew, abs_zero]; positivity
 · simp only [Int.cast_zero, zero_div, zero_sub, abs_neg]
   calc |Dreal d (((num : ℝ) / den) * (π / 2))| ≤ (d : ℝ) + 1 := L209 d _
     _ = (((d + 1) * T : ℕ) : ℝ) / T := by push_cast; field_simp [ngt hTr]
 · set s1 := (L201 num den).1
   set s1n := s1.toNat
   set sN := (L201 ((d + 1) * num) den).1
   have hs1n_pos : 0 < s1n := by omega
   have hs1n_r : (s1n : ℝ) = (s1 : ℝ) := by
     have : (s1n : ℤ) = s1 := Int.toNat_of_nonneg (by omega)
     exact_mod_cast this
   have hs1_pos : (0 : ℝ) < (s1n : ℝ) := Nat.cast_pos.mpr hs1n_pos
   have hsc1 := (L202 num hden).1
   have hscN := (L202 ((d + 1) * num) hden).1
   have hargN : ((((d + 1) * num : ℕ) : ℝ) / den) * (π / 2) =
       ((d : ℝ) + 1) * (((num : ℝ) / den) * (π / 2)) := by push_cast; ring
   rw [hargN] at hscN
   have hsin1_pos : 0 < sin (((num : ℝ) / den) * (π / 2)) := by
     have h1 := (abs_le.mp hsc1).2
     have h35r : (35 : ℝ) < (s1 : ℝ) := by exact_mod_cast (by omega : (35 : ℤ) < s1)
     have : ((s1 : ℝ) - 35) / T9 ≤ sin (((num : ℝ) / den) * (π / 2)) := by
       rw [sub_div]; linarith
     exact lt_of_lt_of_le (div_pos (by linarith) hT9r) this
   set t := ((num : ℝ) / den) * (π / 2)
   have hD_mul : Dreal d t * sin t = sin (((d : ℝ) + 1) * t) := by
     rw [L45 (ngt hsin1_pos), div_mul_cancel₀ _ (ngt hsin1_pos)]
   have hdiff_id : (sN : ℝ) / s1n - Dreal d t =
       (((sN : ℝ) / T9 - sin (((d : ℝ) + 1) * t)) +
         Dreal d t * (sin t - (s1 : ℝ) / T9)) / ((s1n : ℝ) / T9) := by
     rw [hs1n_r]
     have hne : (s1 : ℝ) ≠ 0 := by rw [← hs1n_r]; exact ngt hs1_pos
     field_simp [hne, ngt hT9r]
     linear_combination -(T9 : ℝ) * hD_mul
   have hquot_err : |(sN : ℝ) / s1n - Dreal d t| ≤ (35 * ((d : ℝ) + 2)) / s1n := by
     rw [hdiff_id, abs_div, abs_of_pos (div_pos hs1_pos hT9r)]
     have hnum_le : |((sN : ℝ) / T9 - sin (((d : ℝ) + 1) * t)) +
           Dreal d t * (sin t - (s1 : ℝ) / T9)| ≤
         (35 * ((d : ℝ) + 2)) / T9 := by
       calc |((sN : ℝ) / T9 - sin (((d : ℝ) + 1) * t)) +
             Dreal d t * (sin t - (s1 : ℝ) / T9)|
           ≤ |(sN : ℝ) / T9 - sin (((d : ℝ) + 1) * t)| +
             |Dreal d t * (sin t - (s1 : ℝ) / T9)| := abA _ _
         _ = |(sN : ℝ) / T9 - sin (((d : ℝ) + 1) * t)| +
             |Dreal d t| * |(s1 : ℝ) / T9 - sin t| := by rw [abs_mul, abs_sub_comm (sin t)]
         _ ≤ 35 / T9 + ((d : ℝ) + 1) * (35 / T9) :=
             add_le_add hscN (mul_le_mul (L209 d t) hsc1 (abn _) (by positivity))
         _ = (35 * ((d : ℝ) + 2)) / T9 := by ring
     calc |((sN : ℝ) / T9 - sin (((d : ℝ) + 1) * t)) +
           Dreal d t * (sin t - (s1 : ℝ) / T9)| / ((s1n : ℝ) / T9)
         ≤ ((35 * ((d : ℝ) + 2)) / T9) / ((s1n : ℝ) / T9) :=
           dlR hnum_le (by positivity)
       _ = (35 * ((d : ℝ) + 2)) / s1n := by field_simp [ngt hT9r, ngt hs1_pos]
   have hed := L141 (sN * (T : ℤ)) s1n hs1n_pos
   have hed' : |(((sN * (T : ℤ)) / (s1n : ℤ) : ℤ) : ℝ) / T - (sN : ℝ) / s1n| ≤ 1 / T := by
     have hrew : (((sN * (T : ℤ)) / (s1n : ℤ) : ℤ) : ℝ) / T - (sN : ℝ) / s1n =
         ((((sN * (T : ℤ)) / (s1n : ℤ) : ℤ) : ℝ) - ((sN * (T : ℤ) : ℤ) : ℝ) / s1n) / T := by
       simp only [Int.cast_mul, Int.cast_natCast]; field_simp [ngt hTr, ngt hs1_pos]
     rw [hrew, abs_div, abs_of_pos hTr]
     exact dlR hed (llt hTr)
   have hceil := L139 (35 * (d + 2) * T) s1n hs1n_pos
   calc |(((sN * (T : ℤ)) / (s1n : ℤ) : ℤ) : ℝ) / T - Dreal d t|
       ≤ |(((sN * (T : ℤ)) / (s1n : ℤ) : ℤ) : ℝ) / T - (sN : ℝ) / s1n| + |(sN : ℝ) / s1n - Dreal d t| :=
         abS _ _ _
     _ ≤ 1 / T + (35 * ((d : ℝ) + 2)) / s1n := add_le_add hed' hquot_err
     _ = (1 + ((35 * (d + 2) * T : ℕ) : ℝ) / s1n) / T := by
         push_cast; field_simp [ngt hTr, ngt hs1_pos]
     _ ≤ (((1 + (35 * (d + 2) * T + s1n - 1) / s1n : ℕ) : ℝ)) / T := by
         apply dlR _ (llt hTr)
         simp only [Nat.cast_add, Nat.cast_one]; linarith
def L217 (d sn sd num den : ℕ) : ℤ × ℕ :=
 if num = 0 then (((sd * T / sn : ℕ) : ℤ), 1)
 else
   let s9 : ℕ := (sn * T9) / sd
   let c9 : ℕ := L211 s9
   let sc1 := L201 num den
   let scN := L201 ((d + 1) * num) den
   let D9 : ℕ := (s9 * s9 + sc1.1.natAbs * sc1.1.natAbs) / T9
   if D9 = 0 ∨ (c9 - 1) * (c9 - 1) > T9 * T9 + (s9 + 1) * (s9 + 1) then
     (0, (sd * T + sn - 1) / sn)
   else
     let t1 : ℤ := (((s9 : ℤ) * sc1.2) / (T9 : ℤ) * scN.2) / (T9 : ℤ)
     let t2 : ℤ := (((c9 : ℤ) * sc1.1) / (T9 : ℤ) * scN.1) / (T9 : ℤ)
     let num9 : ℤ := t1 - t2
     let val : ℤ := (num9 * (T : ℤ)) / (D9 : ℤ)
     let numErr9 : ℕ := 75 * (s9 + c9) / T9 + 85
     let denErr9 : ℕ := 2 * s9 / T9 + 76
     let totErr9 : ℕ := numErr9 + (sd * denErr9 + sn - 1) / sn
     let err : ℕ := 1 + (totErr9 * T + D9 - 1) / D9
     (val, err)
lemma L218 {sn sd : ℕ} (hsn : 0 < sn) (hsd : 0 < sd) :
   let s : ℝ := (sn : ℝ) / sd
   let s9 : ℕ := (sn * T9) / sd
   (s9 : ℝ) / T9 ≤ s ∧ s - (s9 : ℝ) / T9 ≤ 1 / T9 ∧
   L19 s ≤ (L211 s9 : ℝ) / T9 := by
 intro s s9
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hsdr : (0 : ℝ) < (sd : ℝ) := Nat.cast_pos.mpr hsd
 have hs_pos : 0 < s := div_pos (Nat.cast_pos.mpr hsn) hsdr
 have hdiv := L140 (sn * T9) sd hsd
 have hrew : ((sn * T9 : ℕ) : ℝ) / sd / T9 = s := by
   simp only [s]; push_cast; field_simp [ngt hT9r, ngt hsdr]
 have hs_lo : (s9 : ℝ) / T9 ≤ s := by
   have := dlR hdiv.1 (llt hT9r); rwa [hrew] at this
 have hs_hi : s - (s9 : ℝ) / T9 ≤ 1 / T9 := by
   have := dlR (llt hdiv.2) (llt hT9r)
   rw [add_div, hrew] at this; linarith
 refine ⟨hs_lo, hs_hi, ?_⟩
 set c9 := L211 s9
 have hc_pos : 0 < L19 s := lt_trans zero_lt_one (L22 hs_pos)
 have hcsq : L19 s ^ 2 = 1 + s ^ 2 := L21 s
 have hlo_nat : T9 * T9 + (s9 + 1) * (s9 + 1) ≤ c9 * c9 := L212 s9
 have h1 : (T9 : ℝ) ^ 2 + ((s9 : ℝ) + 1) ^ 2 ≤ (c9 : ℝ) ^ 2 := by
   have hnat : ((T9 * T9 + (s9 + 1) * (s9 + 1) : ℕ) : ℝ) ≤ ((c9 * c9 : ℕ) : ℝ) := by
     exact_mod_cast hlo_nat
   push_cast at hnat; nlinarith
 have hs_mul : s * T9 ≤ (s9 : ℝ) + 1 := by
   have : s ≤ ((s9 : ℝ) + 1) / T9 := by rw [add_div]; linarith
   exact (le_div_iff₀ hT9r).mp this
 have hsq : L19 s ^ 2 ≤ ((c9 : ℝ) / T9) ^ 2 := by
   rw [div_pow (c9 : ℝ) (T9 : ℝ), le_div_iff₀ (sq_pos_of_pos hT9r), hcsq]
   have hs2 : s ^ 2 * (T9 : ℝ) ^ 2 ≤ ((s9 : ℝ) + 1) ^ 2 := by
     have : (s * T9) ^ 2 ≤ ((s9 : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hs_mul 2
     linarith
   nlinarith
 nlinarith [sq_nonneg (L19 s - (c9 : ℝ) / T9), show (0 : ℝ) ≤ (c9 : ℝ) / T9 by positivity]
lemma L219 {sn sd : ℕ} (hsn : 0 < sn) (hsd : 0 < sd)
   (hguard : (L211 ((sn * T9) / sd) - 1) * (L211 ((sn * T9) / sd) - 1) ≤
     T9 * T9 + ((sn * T9) / sd + 1) * ((sn * T9) / sd + 1)) :
   (L211 ((sn * T9) / sd) : ℝ) / T9 - L19 ((sn : ℝ) / sd) ≤ 2 / T9 := by
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 set s : ℝ := (sn : ℝ) / sd
 set s9 : ℕ := (sn * T9) / sd
 set c9 : ℕ := L211 s9
 have hs_pos : 0 < s := div_pos (Nat.cast_pos.mpr hsn) (Nat.cast_pos.mpr hsd)
 have hc_pos : 0 < L19 s := lt_trans zero_lt_one (L22 hs_pos)
 have hcsq : L19 s ^ 2 = 1 + s ^ 2 := L21 s
 have hb := L218 hsn hsd
 have hlo_nat : T9 * T9 + (s9 + 1) * (s9 + 1) ≤ c9 * c9 := L212 s9
 have hc9_pos : 1 ≤ c9 := by
   by_contra hc0; push Not at hc0
   have : c9 = 0 := by omega
   rw [this] at hlo_nat; unfold T9 at hlo_nat; omega
 have hc1_cast : ((c9 - 1 : ℕ) : ℝ) = (c9 : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hc9_pos
 have h1 : ((c9 : ℝ) - 1) ^ 2 ≤ (T9 : ℝ) ^ 2 + ((s9 : ℝ) + 1) ^ 2 := by
   have hnat : (((c9 - 1) * (c9 - 1) : ℕ) : ℝ) ≤ ((T9 * T9 + (s9 + 1) * (s9 + 1) : ℕ) : ℝ) := by
     exact_mod_cast hguard
   simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hc1_cast] at hnat
   nlinarith
 have hs_ge : (s9 : ℝ) ≤ s * T9 := (div_le_iff₀ hT9r).mp hb.1
 have hc_ge_s : s ≤ L19 s := by nlinarith [hcsq, hc_pos, hs_pos]
 have h2 : (T9 : ℝ) ^ 2 + ((s9 : ℝ) + 1) ^ 2 ≤ (L19 s * T9 + 1) ^ 2 := by
   have hcsqT : (L19 s * T9) ^ 2 = (T9 : ℝ) ^ 2 + (s * T9) ^ 2 := by
     calc (L19 s * T9) ^ 2 = L19 s ^ 2 * (T9 : ℝ) ^ 2 := by ring
       _ = (1 + s ^ 2) * (T9 : ℝ) ^ 2 := by rw [hcsq]
       _ = (T9 : ℝ) ^ 2 + (s * T9) ^ 2 := by ring
   nlinarith [sq_nonneg (s9 : ℝ), hcsqT, hs_ge, hc_ge_s, hT9r]
 have hle_raw : (c9 : ℝ) - 1 ≤ L19 s * T9 + 1 :=
   le_of_sq_le_sq (le_trans h1 h2) (by positivity)
 have hle_div := dlR hle_raw (llt hT9r)
 have hL : ((c9 : ℝ) - 1) / T9 = (c9 : ℝ) / T9 - 1 / T9 := by ring
 have hR : (L19 s * T9 + 1) / T9 = L19 s + 1 / T9 := by field_simp [ngt hT9r]
 have h2_eq : (2 : ℝ) / T9 = 1 / T9 + 1 / T9 := by ring
 linarith
lemma L220 (a : ℕ) (b c : ℤ) {xa xb xc ea : ℝ}
   (hea : 0 ≤ ea) (ha : |xa - (a : ℝ) / T9| ≤ ea / T9)
   (hxb : |xb| ≤ 1) (hxc : |xc| ≤ 1)
   (hb : |(b : ℝ) / T9 - xb| ≤ 35 / T9) (hc : |(c : ℝ) / T9 - xc| ≤ 35 / T9) :
   |((((((a : ℤ) * b) / (T9 : ℤ) * c) / (T9 : ℤ) : ℤ) : ℝ) / T9) - xa * xb * xc| ≤
     (ea + 72 * ((a : ℝ) / T9) + 3) / T9 := by
 have hT9 : 0 < T9 := by unfold T9; norm_num
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hb_abs : |(b : ℝ) / T9| ≤ 1 + 35 / T9 := by
   have := abs_sub_abs_le_abs_sub ((b : ℝ) / T9) xb; linarith
 have hc_abs : |(c : ℝ) / T9| ≤ 1 + 35 / T9 := by
   have := abs_sub_abs_le_abs_sub ((c : ℝ) / T9) xc; linarith
 set q1 : ℤ := ((a : ℤ) * b) / (T9 : ℤ)
 set q2 : ℤ := (q1 * c) / (T9 : ℤ)
 have he1 := L141 ((a : ℤ) * b) T9 hT9
 have he2 := L141 (q1 * c) T9 hT9
 have hq1_e : |(q1 : ℝ) / T9 - ((a : ℝ) / T9) * ((b : ℝ) / T9)| ≤ 1 / T9 := by
   have hrew : (q1 : ℝ) / T9 - ((a : ℝ) / T9) * ((b : ℝ) / T9) =
       ((q1 : ℝ) - (((a : ℤ) * b : ℤ) : ℝ) / T9) / T9 := by
     simp only [Int.cast_mul, Int.cast_natCast]; ring
   rw [hrew, abs_div, abs_of_pos hT9r]
   exact dlR he1 (llt hT9r)
 have hq2_e : |(q2 : ℝ) / T9 - ((q1 : ℝ) / T9) * ((c : ℝ) / T9)| ≤ 1 / T9 := by
   have hrew : (q2 : ℝ) / T9 - ((q1 : ℝ) / T9) * ((c : ℝ) / T9) =
       ((q2 : ℝ) - ((q1 * c : ℤ) : ℝ) / T9) / T9 := by simp only [Int.cast_mul]; ring
   rw [hrew, abs_div, abs_of_pos hT9r]
   exact dlR he2 (llt hT9r)
 have hstep1 : |((q1 : ℝ) / T9) * ((c : ℝ) / T9) - ((a : ℝ) / T9) * ((b : ℝ) / T9) * ((c : ℝ) / T9)| ≤
     (1 + 35 / T9) / T9 := by
   have hrew : ((q1 : ℝ) / T9) * ((c : ℝ) / T9) - ((a : ℝ) / T9) * ((b : ℝ) / T9) * ((c : ℝ) / T9) =
       ((q1 : ℝ) / T9 - ((a : ℝ) / T9) * ((b : ℝ) / T9)) * ((c : ℝ) / T9) := by ring
   rw [hrew, abs_mul]
   calc |(q1 : ℝ) / T9 - ((a : ℝ) / T9) * ((b : ℝ) / T9)| * |(c : ℝ) / T9|
       ≤ (1 / T9) * (1 + 35 / T9) := mul_le_mul hq1_e hc_abs (abn _) (by positivity)
     _ = (1 + 35 / T9) / T9 := by ring
 have hstep2 : |((a : ℝ) / T9) * ((b : ℝ) / T9) * ((c : ℝ) / T9) - xa * xb * xc| ≤
     (ea + 71 * ((a : ℝ) / T9)) / T9 := by
   have hrew : ((a : ℝ) / T9) * ((b : ℝ) / T9) * ((c : ℝ) / T9) - xa * xb * xc =
       (((a : ℝ) / T9) - xa) * (xb * xc) +
       ((a : ℝ) / T9) * (((b : ℝ) / T9) - xb) * xc +
       ((a : ℝ) / T9) * ((b : ℝ) / T9) * (((c : ℝ) / T9) - xc) := by ring
   rw [hrew]
   have h1 : |(((a : ℝ) / T9) - xa) * (xb * xc)| ≤ ea / T9 := by
     rw [abs_mul, abs_mul, abs_sub_comm]
     have hbc : |xb| * |xc| ≤ 1 := by nlinarith [abn xb, abn xc]
     calc |xa - (a : ℝ) / T9| * (|xb| * |xc|) ≤ (ea / T9) * 1 :=
           mul_le_mul ha hbc (by positivity) (by positivity)
       _ = ea / T9 := mul_one _
   have h2 : |((a : ℝ) / T9) * (((b : ℝ) / T9) - xb) * xc| ≤ 35 * ((a : ℝ) / T9) / T9 := by
     rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) / T9)]
     calc ((a : ℝ) / T9) * |(b : ℝ) / T9 - xb| * |xc|
         ≤ ((a : ℝ) / T9) * (35 / T9) * 1 :=
           mul_le_mul (mlL hb (by positivity)) hxc (abn _) (by positivity)
       _ = 35 * ((a : ℝ) / T9) / T9 := by ring
   have h3 : |((a : ℝ) / T9) * ((b : ℝ) / T9) * (((c : ℝ) / T9) - xc)| ≤ 36 * ((a : ℝ) / T9) / T9 := by
     rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) / T9)]
     have hb1 : |(b : ℝ) / T9| ≤ 36 / 35 := by
       have : (35 : ℝ) / T9 ≤ 1 / 35 := by unfold T9; norm_num
       linarith
     calc ((a : ℝ) / T9) * |(b : ℝ) / T9| * |(c : ℝ) / T9 - xc|
         ≤ ((a : ℝ) / T9) * (36 / 35) * (35 / T9) :=
           mul_le_mul (mlL hb1 (by positivity)) hc (abn _) (by positivity)
       _ = 36 * ((a : ℝ) / T9) / T9 := by ring
   calc _ ≤ (|(((a : ℝ) / T9) - xa) * (xb * xc)| + |((a : ℝ) / T9) * (((b : ℝ) / T9) - xb) * xc|) +
           |((a : ℝ) / T9) * ((b : ℝ) / T9) * (((c : ℝ) / T9) - xc)| :=
         le_trans (abA _ _) (add_le_add (abA _ _) le_rfl)
     _ ≤ ea / T9 + 35 * ((a : ℝ) / T9) / T9 + 36 * ((a : ℝ) / T9) / T9 := by linarith
     _ = (ea + 71 * ((a : ℝ) / T9)) / T9 := by ring
 have h35_le : (35 : ℝ) / T9 ≤ 1 := by unfold T9; norm_num
 calc |(q2 : ℝ) / T9 - xa * xb * xc|
     ≤ |(q2 : ℝ) / T9 - ((q1 : ℝ) / T9) * ((c : ℝ) / T9)| +
       |((q1 : ℝ) / T9) * ((c : ℝ) / T9) - xa * xb * xc| := abS _ _ _
   _ ≤ 1 / T9 + ((1 + 35 / T9) / T9 + (ea + 71 * ((a : ℝ) / T9)) / T9) :=
       add_le_add hq2_e (le_trans (abS _ _ _) (add_le_add hstep1 hstep2))
   _ = (1 + (1 + 35 / T9) + (ea + 71 * ((a : ℝ) / T9))) / T9 := by ring
   _ ≤ (ea + 72 * ((a : ℝ) / T9) + 3) / T9 :=
       dlR (by linarith [show (0 : ℝ) ≤ (a : ℝ) / T9 by positivity]) (llt hT9r)
lemma L221 {x y : ℝ} (hx : |x| ≤ 1) (hxy : |y - x| ≤ 35 / (T9 : ℝ)) :
   |x ^ 2 - |y| ^ 2| ≤ 72 / (T9 : ℝ) := by
 have hy_abs : |y| ≤ 1 + 35 / (T9 : ℝ) := by
   have := abs_sub_abs_le_abs_sub y x; linarith
 have hrew : x ^ 2 - |y| ^ 2 = (|x| + |y|) * (|x| - |y|) := by
   nlinarith [sq_abs x]
 rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
 have hsum : |x| + |y| ≤ 72 / 35 := by
   have : (35 : ℝ) / T9 ≤ 2 / 35 := by unfold T9; norm_num
   linarith
 have hdiff : abs (|x| - |y|) ≤ 35 / (T9 : ℝ) := by
   rw [abs_sub_comm]; exact le_trans (abs_abs_sub_abs_le_abs_sub y x) hxy
 calc (|x| + |y|) * abs (|x| - |y|)
     ≤ (72 / 35) * (35 / (T9 : ℝ)) := mul_le_mul hsum hdiff (abn _) (by norm_num)
   _ = 72 / (T9 : ℝ) := by ring
lemma L222 (d : ℕ) {sn sd : ℕ} (num : ℕ) {den : ℕ}
   (hsn : 0 < sn) (hsd : 0 < sd) (hden : 0 < den) :
   |((L217 d sn sd num den).1 : ℝ) / (T : ℝ) -
     L47 d ((sn : ℝ) / sd) (((num : ℝ) / den) * (π / 2))| ≤
     ((L217 d sn sd num den).2 : ℝ) / (T : ℝ) := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hT9 : 0 < T9 := by unfold T9; norm_num
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hsnr : (0 : ℝ) < (sn : ℝ) := Nat.cast_pos.mpr hsn
 have hsdr : (0 : ℝ) < (sd : ℝ) := Nat.cast_pos.mpr hsd
 set s : ℝ := (sn : ℝ) / sd
 have hs_pos : 0 < s := div_pos hsnr hsdr
 set t : ℝ := ((num : ℝ) / den) * (π / 2)
 unfold L217; dsimp only
 split_ifs with h0 hguard
 · subst h0
   have ht0 : L47 d s (((0 : ℕ) / (den : ℝ)) * (π / 2)) = (sd : ℝ) / sn := by
     unfold L47; simp only [Nat.cast_zero, zero_div, zero_mul, cos_zero, sin_zero,
       mul_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
     simp only [s]; field_simp [ngt hsnr, ngt hsdr]
   rw [ht0]
   have hdiv := L140 (sd * T) sn hsn
   have hrew : ((sd * T : ℕ) : ℝ) / sn / T = (sd : ℝ) / sn := by
     push_cast; field_simp [ngt hTr, ngt hsnr]
   rw [abs_le]; constructor
   · have h1 := dlR (llt hdiv.2) (llt hTr)
     rw [add_div, hrew] at h1; simp only [Nat.cast_one, Int.cast_natCast]; linarith
   · have h1 := dlR hdiv.1 (llt hTr)
     rw [hrew] at h1; simp only [Nat.cast_one, Int.cast_natCast]; linarith [div_pos one_pos hTr]
 · simp only [Int.cast_zero, zero_div, zero_sub, abs_neg]
   have hceil := L139 (sd * T) sn hsn
   calc |L47 d s t| ≤ 1 / s := L210 d hs_pos t
     _ = ((sd * T : ℕ) : ℝ) / sn / T := by simp only [s]; push_cast; field_simp [ngt hTr, ngt hsnr, ngt hsdr]
     _ ≤ _ := dlR hceil (llt hTr)
 · push Not at hguard
   set s9 : ℕ := (sn * T9) / sd
   set c9 : ℕ := L211 s9
   set sc1 := L201 num den
   set scN := L201 ((d + 1) * num) den
   set D9 : ℕ := (s9 * s9 + sc1.1.natAbs * sc1.1.natAbs) / T9
   have hD9_pos : 0 < D9 := Nat.pos_of_ne_zero hguard.1
   have hD9r : (0 : ℝ) < (D9 : ℝ) := Nat.cast_pos.mpr hD9_pos
   have ⟨hs_lo, hs_hi, hc_lo⟩ := L218 hsn hsd
   have hc_hi := L219 hsn hsd hguard.2
   change (s9 : ℝ) / T9 ≤ s at hs_lo
   change s - (s9 : ℝ) / T9 ≤ 1 / T9 at hs_hi
   change L19 s ≤ (c9 : ℝ) / T9 at hc_lo
   change (c9 : ℝ) / T9 - L19 s ≤ 2 / T9 at hc_hi
   have hsc1 := L202 num hden
   have hscN := L202 ((d + 1) * num) hden
   have hargN : ((((d + 1) * num : ℕ) : ℝ) / den) * (π / 2) = ((d : ℝ) + 1) * t := by
     simp only [t]; push_cast; ring
   rw [hargN] at hscN
   have hs1_abs : |(sc1.1 : ℝ) / T9| ≤ 1 + 35 / T9 := by
     have := abs_sub_abs_le_abs_sub ((sc1.1 : ℝ) / T9) (sin t)
     linarith [hsc1.1, abs_sin_le_one t]
   set t1 : ℤ := (((s9 : ℤ) * sc1.2) / (T9 : ℤ) * scN.2) / (T9 : ℤ)
   set t2 : ℤ := (((c9 : ℤ) * sc1.1) / (T9 : ℤ) * scN.1) / (T9 : ℤ)
   set num9 : ℤ := t1 - t2
   have ht1 := L220 s9 sc1.2 scN.2 (xa := s) (ea := 1) (by norm_num)
     (by rw [abs_of_nonneg (by linarith)]; exact hs_hi)
     (abs_cos_le_one t) (abs_cos_le_one _) hsc1.2 hscN.2
   have ht2 := L220 c9 sc1.1 scN.1 (xa := L19 s) (ea := 2) (by norm_num)
     (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hc_hi)
     (abs_sin_le_one t) (abs_sin_le_one _) hsc1.1 hscN.1
   set num_r : ℝ := s * cos t * cos (((d : ℝ) + 1) * t) -
       L19 s * sin t * sin (((d : ℝ) + 1) * t)
   set D_r : ℝ := s ^ 2 + sin t ^ 2
   have hnum_err : |(num9 : ℝ) / T9 - num_r| ≤ ((75 * (s9 + c9) / T9 + 85 : ℕ) : ℝ) / T9 := by
     have hdiv_e := L140 (75 * (s9 + c9)) T9 hT9
     have hrew : (num9 : ℝ) / T9 - num_r =
         ((t1 : ℝ) / T9 - s * cos t * cos (((d : ℝ) + 1) * t)) -
         ((t2 : ℝ) / T9 - L19 s * sin t * sin (((d : ℝ) + 1) * t)) := by
       simp only [num9, num_r, Int.cast_sub, sub_div]; ring
     rw [hrew]
     calc |((t1 : ℝ) / T9 - s * cos t * cos (((d : ℝ) + 1) * t)) -
           ((t2 : ℝ) / T9 - L19 s * sin t * sin (((d : ℝ) + 1) * t))|
         ≤ |(t1 : ℝ) / T9 - s * cos t * cos (((d : ℝ) + 1) * t)| +
           |(t2 : ℝ) / T9 - L19 s * sin t * sin (((d : ℝ) + 1) * t)| := abs_sub _ _
       _ ≤ (1 + 72 * ((s9 : ℝ) / T9) + 3) / T9 + (2 + 72 * ((c9 : ℝ) / T9) + 3) / T9 := add_le_add ht1 ht2
       _ = (72 * (((s9 : ℝ) + c9) / T9) + 9) / T9 := by ring
       _ ≤ ((75 * (s9 + c9) / T9 + 85 : ℕ) : ℝ) / T9 := by
           apply dlR _ (llt hT9r)
           have hlt : 75 * (((s9 : ℝ) + c9) / T9) < ((75 * (s9 + c9) / T9 : ℕ) : ℝ) + 1 := by
             have h := hdiv_e.2; push_cast at h; rw [← mul_div_assoc]; exact h
           simp only [Nat.cast_add, Nat.cast_ofNat]
           linarith [show (0 : ℝ) ≤ ((s9 : ℝ) + c9) / T9 by positivity]
   have hD_err : |D_r - (D9 : ℝ) / T9| ≤ ((2 * s9 / T9 + 76 : ℕ) : ℝ) / T9 := by
     have hdiv_D := L140 (s9 * s9 + sc1.1.natAbs * sc1.1.natAbs) T9 hT9
     have hdiv_2s := L140 (2 * s9) T9 hT9
     have hs2_e : |s ^ 2 - ((s9 : ℝ) / T9) ^ 2| ≤ (2 * ((s9 : ℝ) / T9) + 1) / T9 := by
       have hrew : s ^ 2 - ((s9 : ℝ) / T9) ^ 2 = (s + (s9 : ℝ) / T9) * (s - (s9 : ℝ) / T9) := by ring
       rw [hrew, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
       have h1 : s + (s9 : ℝ) / T9 ≤ 2 * ((s9 : ℝ) / T9) + 1 := by
         have : (1 : ℝ) / T9 ≤ 1 := by unfold T9; norm_num
         linarith
       calc (s + (s9 : ℝ) / T9) * (s - (s9 : ℝ) / T9)
           ≤ (2 * ((s9 : ℝ) / T9) + 1) * (1 / T9) :=
             mul_le_mul h1 hs_hi (by linarith) (by positivity)
         _ = (2 * ((s9 : ℝ) / T9) + 1) / T9 := by ring
     have hsin2_e : |sin t ^ 2 - ((sc1.1.natAbs : ℝ) / T9) ^ 2| ≤ 72 / T9 := by
       have habs_sc1 : (sc1.1.natAbs : ℝ) / T9 = |(sc1.1 : ℝ) / T9| := by
         rw [abs_div, abs_of_pos hT9r, L204]
       rw [habs_sc1]
       exact L221 (abs_sin_le_one t) hsc1.1
     have htrunc : |(((s9 : ℝ) / T9) ^ 2 + ((sc1.1.natAbs : ℝ) / T9) ^ 2) - (D9 : ℝ) / T9| ≤ 1 / T9 := by
       have hrew : ((s9 * s9 + sc1.1.natAbs * sc1.1.natAbs : ℕ) : ℝ) / T9 / T9 =
           ((s9 : ℝ) / T9) ^ 2 + ((sc1.1.natAbs : ℝ) / T9) ^ 2 := by push_cast; ring
       have h1 := dlR hdiv_D.1 (llt hT9r)
       have h2 := dlR (llt hdiv_D.2) (llt hT9r)
       rw [hrew] at h1; rw [add_div, hrew] at h2
       rw [abs_of_nonneg (by linarith)]; linarith
     calc |D_r - (D9 : ℝ) / T9|
         ≤ |D_r - (((s9 : ℝ) / T9) ^ 2 + ((sc1.1.natAbs : ℝ) / T9) ^ 2)| +
           |(((s9 : ℝ) / T9) ^ 2 + ((sc1.1.natAbs : ℝ) / T9) ^ 2) - (D9 : ℝ) / T9| := abS _ _ _
       _ ≤ (|s ^ 2 - ((s9 : ℝ) / T9) ^ 2| + |sin t ^ 2 - ((sc1.1.natAbs : ℝ) / T9) ^ 2|) + 1 / T9 := by
           refine add_le_add ?_ htrunc
           have : D_r - (((s9 : ℝ) / T9) ^ 2 + ((sc1.1.natAbs : ℝ) / T9) ^ 2) =
               (s ^ 2 - ((s9 : ℝ) / T9) ^ 2) + (sin t ^ 2 - ((sc1.1.natAbs : ℝ) / T9) ^ 2) := by
             simp only [D_r]; ring
           rw [this]; exact abA _ _
       _ ≤ ((2 * ((s9 : ℝ) / T9) + 1) / T9 + 72 / T9) + 1 / T9 := add_le_add (add_le_add hs2_e hsin2_e) le_rfl
       _ = (2 * (s9 : ℝ) / T9 + 74) / T9 := by ring
       _ ≤ ((2 * s9 / T9 + 76 : ℕ) : ℝ) / T9 := by
           apply dlR _ (llt hT9r)
           simp only [Nat.cast_add]; have h := hdiv_2s.2; push_cast at h; linarith
   have htail_mul : L47 d s t * D_r = num_r := by
     unfold L47; rw [div_mul_cancel₀ _ (by positivity : D_r ≠ 0)]
   have hdiff_id : (num9 : ℝ) / D9 - L47 d s t =
       (((num9 : ℝ) / T9 - num_r) + L47 d s t * (D_r - (D9 : ℝ) / T9)) / ((D9 : ℝ) / T9) := by
     field_simp [ngt hD9r, ngt hT9r]
     linear_combination -(T9 : ℝ) * htail_mul
   set numErr9 : ℕ := 75 * (s9 + c9) / T9 + 85
   set denErr9 : ℕ := 2 * s9 / T9 + 76
   set totErr9 : ℕ := numErr9 + (sd * denErr9 + sn - 1) / sn
   have hquot_err : |(num9 : ℝ) / D9 - L47 d s t| ≤ (totErr9 : ℝ) / D9 := by
     rw [hdiff_id, abs_div, abs_of_pos (div_pos hD9r hT9r)]
     have hceil_d := L139 (sd * denErr9) sn hsn
     have hnum_b : |((num9 : ℝ) / T9 - num_r) + L47 d s t * (D_r - (D9 : ℝ) / T9)| ≤
         (totErr9 : ℝ) / T9 := by
       calc |((num9 : ℝ) / T9 - num_r) + L47 d s t * (D_r - (D9 : ℝ) / T9)|
           ≤ |(num9 : ℝ) / T9 - num_r| + |L47 d s t| * |D_r - (D9 : ℝ) / T9| := by
             rw [← abs_mul]; exact abA _ _
         _ ≤ (numErr9 : ℝ) / T9 + (1 / s) * ((denErr9 : ℝ) / T9) :=
             add_le_add hnum_err (mul_le_mul (L210 d hs_pos t) hD_err (abn _) (by positivity))
         _ = ((numErr9 : ℝ) + ((sd * denErr9 : ℕ) : ℝ) / sn) / T9 := by
             simp only [s]; push_cast; field_simp [ngt hsnr, ngt hsdr, ngt hT9r]
         _ ≤ (totErr9 : ℝ) / T9 := by
             apply dlR _ (llt hT9r)
             simp only [totErr9, Nat.cast_add]; linarith
     calc |((num9 : ℝ) / T9 - num_r) + L47 d s t * (D_r - (D9 : ℝ) / T9)| / ((D9 : ℝ) / T9)
         ≤ ((totErr9 : ℝ) / T9) / ((D9 : ℝ) / T9) := dlR hnum_b (by positivity)
       _ = (totErr9 : ℝ) / D9 := by field_simp [ngt hT9r, ngt hD9r]
   have hed := L141 (num9 * (T : ℤ)) D9 hD9_pos
   have hed' : |(((num9 * (T : ℤ)) / (D9 : ℤ) : ℤ) : ℝ) / T - (num9 : ℝ) / D9| ≤ 1 / T := by
     have hrew : (((num9 * (T : ℤ)) / (D9 : ℤ) : ℤ) : ℝ) / T - (num9 : ℝ) / D9 =
         ((((num9 * (T : ℤ)) / (D9 : ℤ) : ℤ) : ℝ) - ((num9 * (T : ℤ) : ℤ) : ℝ) / D9) / T := by
       simp only [Int.cast_mul, Int.cast_natCast]; field_simp [ngt hTr, ngt hD9r]
     rw [hrew, abs_div, abs_of_pos hTr]
     exact dlR hed (llt hTr)
   have hceil_tot := L139 (totErr9 * T) D9 hD9_pos
   calc |(((num9 * (T : ℤ)) / (D9 : ℤ) : ℤ) : ℝ) / T - L47 d s t|
       ≤ |(((num9 * (T : ℤ)) / (D9 : ℤ) : ℤ) : ℝ) / T - (num9 : ℝ) / D9| + |(num9 : ℝ) / D9 - L47 d s t| :=
         abS _ _ _
     _ ≤ 1 / T + (totErr9 : ℝ) / D9 := add_le_add hed' hquot_err
     _ = (1 + ((totErr9 * T : ℕ) : ℝ) / D9) / T := by push_cast; field_simp [ngt hTr, ngt hD9r]
     _ ≤ (((1 + (totErr9 * T + D9 - 1) / D9 : ℕ) : ℝ)) / T := by
         apply dlR _ (llt hTr)
         simp only [Nat.cast_add, Nat.cast_one]; linarith
def L223 (d sn sd ln ld num den : ℕ) : ℕ :=
 let dpe := L215 d num den
 let tpe := L217 d sn sd num den
 let kv : ℤ := dpe.1 + ((ln : ℤ) * tpe.1) / (ld : ℤ)
 let ke : ℕ := dpe.2 + 1 + (ln * tpe.2 + ld - 1) / ld
 kv.natAbs + ke
lemma L224 (d : ℕ) {sn sd ln ld : ℕ} (num : ℕ) {den : ℕ}
   (hsn : 0 < sn) (hsd : 0 < sd) (hld : 0 < ld) (hden : 0 < den) :
   |L51 d ((sn : ℝ) / sd) ((ln : ℝ) / ld) (((num : ℝ) / den) * (π / 2))| ≤
     (L223 d sn sd ln ld num den : ℝ) / (T : ℝ) := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hldr : (0 : ℝ) < (ld : ℝ) := Nat.cast_pos.mpr hld
 have hd := L216 d num hden
 have ht := L222 d num hsn hsd hden
 unfold L223 L51; dsimp only
 set dpe := L215 d num den
 set tpe := L217 d sn sd num den
 change |(dpe.1 : ℝ) / T - Dreal d (((num : ℝ) / den) * (π / 2))| ≤ (dpe.2 : ℝ) / T at hd
 change |(tpe.1 : ℝ) / T - L47 d ((sn : ℝ) / sd) (((num : ℝ) / den) * (π / 2))| ≤ (tpe.2 : ℝ) / T at ht
 set kv : ℤ := dpe.1 + ((ln : ℤ) * tpe.1) / (ld : ℤ)
 have hed := L141 ((ln : ℤ) * tpe.1) ld hld
 have hceil := L139 (ln * tpe.2) ld hld
 have hdiff : |(kv : ℝ) / T - (Dreal d (((num : ℝ) / den) * (π / 2)) +
       ((ln : ℝ) / ld) * L47 d ((sn : ℝ) / sd) (((num : ℝ) / den) * (π / 2)))| ≤
     ((dpe.2 + 1 + (ln * tpe.2 + ld - 1) / ld : ℕ) : ℝ) / T := by
   have hrew : (kv : ℝ) / T - (Dreal d (((num : ℝ) / den) * (π / 2)) +
         ((ln : ℝ) / ld) * L47 d ((sn : ℝ) / sd) (((num : ℝ) / den) * (π / 2))) =
       ((dpe.1 : ℝ) / T - Dreal d (((num : ℝ) / den) * (π / 2))) +
       (((((ln : ℤ) * tpe.1) / (ld : ℤ) : ℤ) : ℝ) - ((ln : ℤ) * tpe.1 : ℤ) / (ld : ℝ)) / T +
       ((ln : ℝ) / ld) * ((tpe.1 : ℝ) / T - L47 d ((sn : ℝ) / sd) (((num : ℝ) / den) * (π / 2))) := by
     simp only [kv, Int.cast_add, Int.cast_mul, Int.cast_natCast]; field_simp [ngt hTr, ngt hldr]; ring
   rw [hrew]
   calc _ ≤ (|(dpe.1 : ℝ) / T - Dreal d (((num : ℝ) / den) * (π / 2))| +
           |((((ln : ℤ) * tpe.1) / (ld : ℤ) : ℤ) : ℝ) - ((ln : ℤ) * tpe.1 : ℤ) / (ld : ℝ)| / T) +
         ((ln : ℝ) / ld) * |(tpe.1 : ℝ) / T - L47 d ((sn : ℝ) / sd) (((num : ℝ) / den) * (π / 2))| := by
         refine le_trans (abA _ _) (add_le_add ?_ (by rw [abs_mul, abs_of_nonneg (by positivity)]))
         have := abA ((dpe.1 : ℝ) / T - Dreal d (((num : ℝ) / den) * (π / 2)))
           ((((((ln : ℤ) * tpe.1) / (ld : ℤ) : ℤ) : ℝ) - ((ln : ℤ) * tpe.1 : ℤ) / (ld : ℝ)) / T)
         rwa [abs_div, abs_of_pos hTr] at this
     _ ≤ (dpe.2 : ℝ) / T + 1 / T + ((ln : ℝ) / ld) * ((tpe.2 : ℝ) / T) := by
         have := add_le_add (add_le_add hd (dlR hed (llt hTr)))
           (mlL ht (by positivity : (0 : ℝ) ≤ (ln : ℝ) / ld))
         linarith
     _ = ((dpe.2 : ℝ) + 1 + ((ln * tpe.2 : ℕ) : ℝ) / ld) / T := by push_cast; ring
     _ ≤ _ := by
         apply dlR _ (llt hTr)
         simp only [Nat.cast_add, Nat.cast_one]; linarith
 have htri := abs_sub_abs_le_abs_sub
   (Dreal d (((num : ℝ) / den) * (π / 2)) +
     ((ln : ℝ) / ld) * L47 d ((sn : ℝ) / sd) (((num : ℝ) / den) * (π / 2)))
   ((kv : ℝ) / T)
 rw [abs_sub_comm] at htri
 have habs_kv : |(kv : ℝ) / T| = (kv.natAbs : ℝ) / T := by
   rw [abs_div, abs_of_pos hTr, L204]
 rw [habs_kv] at htri
 simp only [Nat.cast_add, Nat.cast_one, add_div] at hdiff ⊢; linarith
def L225 (d sn sd num den : ℕ) : ℕ :=
 let s9 : ℕ := (sn * T9) / sd
 let c9 : ℕ := L211 s9
 if (c9 - 1) * (c9 - 1) > T9 * T9 + (s9 + 1) * (s9 + 1) ∨ c9 < s9 then
   (d + 1) * T + (sd * T + sn - 1) / sn
 else
   let r9 : ℕ := c9 - s9
   let dpe := L215 d num den
   let tpe := L217 d sn sd num den
   let kv : ℤ := dpe.1 + ((r9 : ℤ) * tpe.1) / (T9 : ℤ)
   let ke : ℕ := dpe.2 + 1 + (r9 * tpe.2 + T9 - 1) / T9 + (3 * sd + 1000 * sn - 1) / (1000 * sn)
   kv.natAbs + ke
lemma L226 (d : ℕ) {sn sd : ℕ} (num : ℕ) {den : ℕ}
   (hsn : 0 < sn) (hsd : 0 < sd) (hden : 0 < den) :
   |L52 d ((sn : ℝ) / sd) (((num : ℝ) / den) * (π / 2))| ≤
     (L225 d sn sd num den : ℝ) / (T : ℝ) := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hT9 : 0 < T9 := by unfold T9; norm_num
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hsnr : (0 : ℝ) < (sn : ℝ) := Nat.cast_pos.mpr hsn
 have hsdr : (0 : ℝ) < (sd : ℝ) := Nat.cast_pos.mpr hsd
 set s : ℝ := (sn : ℝ) / sd
 have hs_pos : 0 < s := div_pos hsnr hsdr
 set t : ℝ := ((num : ℝ) / den) * (π / 2)
 unfold L225 L52; dsimp only
 set s9 : ℕ := (sn * T9) / sd
 set c9 : ℕ := L211 s9
 split_ifs with hguard
 · have hr_le : L20 s ≤ 1 := llt (L26 hs_pos)
   have hr_nn : 0 ≤ L20 s := llt (L24 hs_pos)
   have hceil := L139 (sd * T) sn hsn
   calc |Dreal d t + L20 s * L47 d s t|
       ≤ |Dreal d t| + L20 s * |L47 d s t| := by
         have := abA (Dreal d t) (L20 s * L47 d s t)
         rwa [abs_mul, abs_of_nonneg hr_nn] at this
     _ ≤ ((d : ℝ) + 1) + 1 * (1 / s) :=
         add_le_add (L209 d t) (mul_le_mul hr_le (L210 d hs_pos t) (abn _) zero_le_one)
     _ = (((d + 1) * T : ℕ) : ℝ) / T + ((sd * T : ℕ) : ℝ) / sn / T := by
         simp only [s]; push_cast; field_simp [ngt hTr, ngt hsnr, ngt hsdr]
     _ ≤ _ := by simp only [Nat.cast_add, add_div]; linarith [dlR hceil (llt hTr)]
 · push Not at hguard
   have hcb_lo := L218 hsn hsd
   have hcb_hi := L219 hsn hsd hguard.1
   set r9 : ℕ := c9 - s9
   have hr9_err : |(r9 : ℝ) / T9 - L20 s| ≤ 3 / T9 := by
     have hr9_cast : (r9 : ℝ) = (c9 : ℝ) - (s9 : ℝ) := Nat.cast_sub hguard.2
     have h3 : (3 : ℝ) / T9 = 2 / T9 + 1 / T9 := by ring
     have hpos : (0 : ℝ) < 1 / T9 := div_pos one_pos hT9r
     unfold L20
     rw [hr9_cast, sub_div, abs_le]; constructor <;> linarith [hcb_lo.1, hcb_lo.2.1, hcb_lo.2.2, hcb_hi]
   set dpe := L215 d num den
   set tpe := L217 d sn sd num den
   set kv : ℤ := dpe.1 + ((r9 : ℤ) * tpe.1) / (T9 : ℤ)
   have hd := L216 d num hden
   have ht := L222 d num hsn hsd hden
   have hed := L141 ((r9 : ℤ) * tpe.1) T9 hT9
   have hceil1 := L139 (r9 * tpe.2) T9 hT9
   have hceil2 := L139 (3 * sd) (1000 * sn) (by omega)
   have hdiff : |(kv : ℝ) / T - (Dreal d t + L20 s * L47 d s t)| ≤
       ((dpe.2 + 1 + (r9 * tpe.2 + T9 - 1) / T9 + (3 * sd + 1000 * sn - 1) / (1000 * sn) : ℕ) : ℝ) / T := by
     have hrew : (kv : ℝ) / T - (Dreal d t + L20 s * L47 d s t) =
         ((dpe.1 : ℝ) / T - Dreal d t) +
         (((((r9 : ℤ) * tpe.1) / (T9 : ℤ) : ℤ) : ℝ) - ((r9 : ℤ) * tpe.1 : ℤ) / T9) / T +
         ((r9 : ℝ) / T9) * ((tpe.1 : ℝ) / T - L47 d s t) +
         ((r9 : ℝ) / T9 - L20 s) * L47 d s t := by
       simp only [kv, Int.cast_add, Int.cast_mul, Int.cast_natCast]; field_simp [ngt hTr, ngt hT9r]; ring
     rw [hrew]
     have hb1 : |((dpe.1 : ℝ) / T - Dreal d t) +
           (((((r9 : ℤ) * tpe.1) / (T9 : ℤ) : ℤ) : ℝ) - ((r9 : ℤ) * tpe.1 : ℤ) / T9) / T| ≤
         (dpe.2 : ℝ) / T + 1 / T := by
       calc _ ≤ |(dpe.1 : ℝ) / T - Dreal d t| +
               |((((r9 : ℤ) * tpe.1) / (T9 : ℤ) : ℤ) : ℝ) - ((r9 : ℤ) * tpe.1 : ℤ) / T9| / T := by
             have := abA ((dpe.1 : ℝ) / T - Dreal d t)
               ((((((r9 : ℤ) * tpe.1) / (T9 : ℤ) : ℤ) : ℝ) - ((r9 : ℤ) * tpe.1 : ℤ) / T9) / T)
             rwa [abs_div, abs_of_pos hTr] at this
         _ ≤ (dpe.2 : ℝ) / T + 1 / T := add_le_add hd (dlR hed (llt hTr))
     have hb2 : |((r9 : ℝ) / T9) * ((tpe.1 : ℝ) / T - L47 d s t)| ≤
         ((r9 * tpe.2 : ℕ) : ℝ) / T9 / T := by
       rw [abs_mul, abs_of_nonneg (by positivity)]
       calc ((r9 : ℝ) / T9) * |(tpe.1 : ℝ) / T - L47 d s t|
           ≤ ((r9 : ℝ) / T9) * ((tpe.2 : ℝ) / T) := mlL ht (by positivity)
         _ = ((r9 * tpe.2 : ℕ) : ℝ) / T9 / T := by push_cast; ring
     have hb3 : |((r9 : ℝ) / T9 - L20 s) * L47 d s t| ≤
         (((3 * sd : ℕ) : ℝ) / ((1000 * sn : ℕ) : ℝ)) / T := by
       rw [abs_mul]
       have hT9_eq : (T9 : ℝ) = 1000 * (T : ℝ) := by unfold T9 T; norm_num
       calc |(r9 : ℝ) / T9 - L20 s| * |L47 d s t|
           ≤ (3 / T9) * (1 / s) := mul_le_mul hr9_err (L210 d hs_pos t) (abn _) (by positivity)
         _ = (((3 * sd : ℕ) : ℝ) / ((1000 * sn : ℕ) : ℝ)) / T := by
             simp only [s]; rw [hT9_eq]; push_cast; field_simp [ngt hTr, ngt hsnr, ngt hsdr]
     calc _ ≤ (|((dpe.1 : ℝ) / T - Dreal d t) +
               (((((r9 : ℤ) * tpe.1) / (T9 : ℤ) : ℤ) : ℝ) - ((r9 : ℤ) * tpe.1 : ℤ) / T9) / T| +
             |((r9 : ℝ) / T9) * ((tpe.1 : ℝ) / T - L47 d s t)|) +
             |((r9 : ℝ) / T9 - L20 s) * L47 d s t| :=
           le_trans (abA _ _) (add_le_add (abA _ _) le_rfl)
       _ ≤ ((dpe.2 : ℝ) / T + 1 / T + ((r9 * tpe.2 : ℕ) : ℝ) / T9 / T) +
             (((3 * sd : ℕ) : ℝ) / ((1000 * sn : ℕ) : ℝ)) / T := by linarith
       _ = ((dpe.2 : ℝ) + 1 + ((r9 * tpe.2 : ℕ) : ℝ) / T9 + ((3 * sd : ℕ) : ℝ) / ((1000 * sn : ℕ) : ℝ)) / T := by ring
       _ ≤ _ := by
           apply dlR _ (llt hTr)
           simp only [Nat.cast_add, Nat.cast_one]; linarith
   have htri := abs_sub_abs_le_abs_sub (Dreal d t + L20 s * L47 d s t) ((kv : ℝ) / T)
   rw [abs_sub_comm] at htri
   have habs_kv : |(kv : ℝ) / T| = (kv.natAbs : ℝ) / T := by
     rw [abs_div, abs_of_pos hTr, L204]
   rw [habs_kv] at htri
   simp only [Nat.cast_add, Nat.cast_one, add_div] at hdiff ⊢; linarith
def L227 (d a_num den : ℕ) : ℕ :=
 let m0_100 := (100 * d * (d + 1) * (d + 2) + 2) / 3
 if a_num = 0 then m0_100
 else
   let sv := (L201 a_num den).1
   if sv ≤ 35 then m0_100
   else
     let st0 := (sv - 35).toNat
     let N := d + 1
     let t1 := (100 * N * N * T9 + st0 - 1) / st0
     let t2 := (200 * N * T9 * T9 + st0 * st0 - 1) / (st0 * st0)
     let t3 := (200 * T9 * T9 * T9 + st0 * st0 * st0 - 1) / (st0 * st0 * st0)
     min m0_100 (t1 + t2 + t3)
lemma L228 (d a_num : ℕ) {den : ℕ} (hden : 0 < den) :
   L131 d (((a_num : ℝ) / den) * (π / 2)) ≤ (L227 d a_num den : ℝ) / 100 := by
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hm0 : (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) / 3 ≤
     (((100 * d * (d + 1) * (d + 2) + 2) / 3 : ℕ) : ℝ) / 100 := by
   have hceil := L139 (100 * d * (d + 1) * (d + 2)) 3 (by norm_num)
   have hrew : ((100 * d * (d + 1) * (d + 2) : ℕ) : ℝ) / 3 / 100 =
       (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) / 3 := by push_cast; ring
   rw [← hrew]; exact dlR hceil (by norm_num)
 unfold L227 L131; dsimp only
 by_cases ha0 : a_num = 0
 · subst ha0; simp only [Nat.cast_zero, zero_div, zero_mul, le_refl, ↓reduceIte]; exact hm0
 · have ht0_pos : (0 : ℝ) < ((a_num : ℝ) / den) * (π / 2) :=
     mul_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)) (Nat.cast_pos.mpr hden)) (by linarith [pi_pos])
   rw [if_neg ha0, if_neg (not_le_of_gt ht0_pos)]
   by_cases hsv : (L201 a_num den).1 ≤ 35
   · rw [if_pos hsv]; exact le_trans (min_le_left _ _) hm0
   · rw [if_neg hsv, Nat.cast_min, L203 (by norm_num)]
     refine min_le_min hm0 ?_
     set sv := (L201 a_num den).1
     set st0 := (sv - 35).toNat
     have hst0_pos : 0 < st0 := by omega
     have hst0_r : (0 : ℝ) < (st0 : ℝ) := Nat.cast_pos.mpr hst0_pos
     have hst0_eq : (st0 : ℝ) = (sv : ℝ) - 35 := by
       have : (st0 : ℤ) = sv - 35 := Int.toNat_of_nonneg (by omega)
       exact_mod_cast this
     have hsc := (L202 a_num hden).1
     have hsin_ge : (st0 : ℝ) / T9 ≤ sin (((a_num : ℝ) / den) * (π / 2)) := by
       rw [hst0_eq, sub_div]; linarith [(abs_le.mp hsc).2]
     set N := d + 1
     have h1 : (N : ℝ) ^ 2 / sin (((a_num : ℝ) / den) * (π / 2)) ≤
         (((100 * N * N * T9 + st0 - 1) / st0 : ℕ) : ℝ) / 100 := by
       have hceil := L139 (100 * N * N * T9) st0 hst0_pos
       calc (N : ℝ) ^ 2 / sin (((a_num : ℝ) / den) * (π / 2))
           ≤ (N : ℝ) ^ 2 / ((st0 : ℝ) / T9) :=
             dlL (sq_nonneg _) (div_pos hst0_r hT9r) hsin_ge
         _ = ((100 * N * N * T9 : ℕ) : ℝ) / st0 / 100 := by push_cast; field_simp [ngt hst0_r, ngt hT9r]
         _ ≤ _ := dlR hceil (by norm_num)
     have h2 : 2 * (N : ℝ) / sin (((a_num : ℝ) / den) * (π / 2)) ^ 2 ≤
         (((200 * N * T9 * T9 + st0 * st0 - 1) / (st0 * st0) : ℕ) : ℝ) / 100 := by
       have hceil := L139 (200 * N * T9 * T9) (st0 * st0) (Nat.mul_pos hst0_pos hst0_pos)
       calc 2 * (N : ℝ) / sin (((a_num : ℝ) / den) * (π / 2)) ^ 2
           ≤ 2 * (N : ℝ) / ((st0 : ℝ) / T9) ^ 2 :=
             dlL (by positivity) (sq_pos_of_pos (div_pos hst0_r hT9r))
               (pow_le_pow_left₀ (by positivity) hsin_ge 2)
         _ = ((200 * N * T9 * T9 : ℕ) : ℝ) / ((st0 * st0 : ℕ) : ℝ) / 100 := by
             push_cast; field_simp [ngt hst0_r, ngt hT9r]; ring
         _ ≤ _ := dlR hceil (by norm_num)
     have h3 : 2 / sin (((a_num : ℝ) / den) * (π / 2)) ^ 3 ≤
         (((200 * T9 * T9 * T9 + st0 * st0 * st0 - 1) / (st0 * st0 * st0) : ℕ) : ℝ) / 100 := by
       have hceil := L139 (200 * T9 * T9 * T9) (st0 * st0 * st0) (by positivity)
       calc 2 / sin (((a_num : ℝ) / den) * (π / 2)) ^ 3
           ≤ 2 / ((st0 : ℝ) / T9) ^ 3 :=
             dlL (by norm_num) (pow_pos (div_pos hst0_r hT9r) 3)
               (pow_le_pow_left₀ (by positivity) hsin_ge 3)
         _ = ((200 * T9 * T9 * T9 : ℕ) : ℝ) / ((st0 * st0 * st0 : ℕ) : ℝ) / 100 := by
             push_cast; field_simp [ngt hst0_r, ngt hT9r]; ring
         _ ≤ _ := dlR hceil (by norm_num)
     have hNr : ((d : ℝ) + 1) = (N : ℝ) := by simp only [N]; push_cast; rfl
     rw [hNr]; simp only [Nat.cast_add, add_div]; linarith
def L229 (d sn sd a_num b_num den : ℕ) : ℕ :=
 let s_lo9 := (sn * T9) / sd
 let s_hi9 := s_lo9 + 1
 let c_hi9 := L211 s_lo9
 let st0_lo9 :=
   if a_num = 0 then 0
   else
     let sv := (L201 a_num den).1
     if sv ≤ 35 then 0 else (sv - 35).toNat
 let st1_hi9 := min T9 ((b_num * L146 + den - 1) / den)
 let D_lo9 := (s_lo9 * s_lo9 + st0_lo9 * st0_lo9) / T9
 if s_lo9 = 0 ∨ D_lo9 = 0 then 0
 else
   let N := d + 1
   let n0_9 := s_hi9 + (c_hi9 * st1_hi9 + T9 - 1) / T9
   let n1_9 := ((s_hi9 + c_hi9 * N) * st1_hi9 + T9 - 1) / T9 + (s_hi9 * N + c_hi9)
   let n2_9 := (s_hi9 * (N * N + 1) + 2 * c_hi9 * N) +
               ((c_hi9 * (N * N + 1) + 2 * s_hi9 * N) * st1_hi9 + T9 - 1) / T9
   let term0 := (100 * n2_9 + D_lo9 - 1) / D_lo9
   let h1_a := (200 * n1_9 * T9 + s_lo9 * D_lo9 - 1) / (s_lo9 * D_lo9)
   let h1_b := (400 * n1_9 * st1_hi9 + D_lo9 * D_lo9 - 1) / (D_lo9 * D_lo9)
   let h1_c := if st0_lo9 = 0 then h1_a else (400 * n1_9 * T9 + st0_lo9 * D_lo9 - 1) / (st0_lo9 * D_lo9)
   let term1 := min (min h1_a h1_b) h1_c
   let term2 := (1000 * n0_9 * T9 + D_lo9 * D_lo9 - 1) / (D_lo9 * D_lo9)
   term0 + term1 + term2
lemma L230 (d : ℕ) {sn sd a_num b_num den : ℕ}
   (hsn : 0 < sn) (hsd : 0 < sd) (hden : 0 < den) (ha_le : a_num ≤ den)
   (hs_lo : 0 < (sn * T9) / sd)
   (hD_lo : 0 < (((sn * T9) / sd) * ((sn * T9) / sd)) / T9) :
   L132 d ((sn : ℝ) / sd) (((a_num : ℝ) / den) * (π / 2))
     (((b_num : ℝ) / den) * (π / 2)) ≤
     (L229 d sn sd a_num b_num den : ℝ) / 100 := by
 have hT9 : 0 < T9 := by unfold T9; norm_num
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 set s : ℝ := (sn : ℝ) / sd
 have hs_pos : 0 < s := div_pos (Nat.cast_pos.mpr hsn) (Nat.cast_pos.mpr hsd)
 set t0 : ℝ := ((a_num : ℝ) / den) * (π / 2)
 set t1 : ℝ := ((b_num : ℝ) / den) * (π / 2)
 set s_lo9 := (sn * T9) / sd
 set s_hi9 := s_lo9 + 1
 set c_hi9 := L211 s_lo9
 set st0_lo9 :=
   if a_num = 0 then 0
   else
     let sv := (L201 a_num den).1
     if sv ≤ 35 then 0 else (sv - 35).toNat
 set st1_hi9 := min T9 ((b_num * L146 + den - 1) / den)
 set D_lo9 := (s_lo9 * s_lo9 + st0_lo9 * st0_lo9) / T9
 have hD_lo_pos : 0 < D_lo9 :=
   lt_of_lt_of_le hD_lo (Nat.div_le_div_right (Nat.le_add_right _ _))
 have hs_lo_r : (0 : ℝ) < (s_lo9 : ℝ) := Nat.cast_pos.mpr hs_lo
 have hD_lo_r : (0 : ℝ) < (D_lo9 : ℝ) := Nat.cast_pos.mpr hD_lo_pos
 have hcb := L218 hsn hsd
 have hs_b : (s_lo9 : ℝ) / T9 ≤ s ∧ s ≤ (s_hi9 : ℝ) / T9 := by
   refine ⟨hcb.1, ?_⟩
   simp only [s_hi9, Nat.cast_add, Nat.cast_one, add_div]; linarith [hcb.2.1]
 have hc_le : L19 s ≤ (c_hi9 : ℝ) / T9 := hcb.2.2
 set st0_r := if t0 ≤ 0 then (0 : ℝ) else sin t0
 set st1_r := min (1 : ℝ) t1
 have ht0_pi : t0 ≤ π / 2 := by
   simp only [t0]
   have hle1 : (a_num : ℝ) / den ≤ 1 := (div_le_one hdenr).mpr (by exact_mod_cast ha_le)
   nlinarith [pi_pos]
 have hst0_ge : (st0_lo9 : ℝ) / T9 ≤ st0_r := by
   simp only [st0_lo9, st0_r]
   by_cases ha0 : a_num = 0
   · simp only [ha0, ↓reduceIte, Nat.cast_zero, zero_div, zero_mul, le_refl, t0]
   · have ht0_pos : 0 < t0 :=
       mul_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)) hdenr) (by linarith [pi_pos])
     rw [if_neg ha0, if_neg (not_le_of_gt ht0_pos)]
     by_cases hsv : (L201 a_num den).1 ≤ 35
     · rw [if_pos hsv]; simp only [Nat.cast_zero, zero_div]
       exact sin_nonneg_of_nonneg_of_le_pi (llt ht0_pos) (by linarith [pi_pos])
     · rw [if_neg hsv]
       have hsc := (L202 a_num hden).1
       have heq : (((L201 a_num den).1 - 35).toNat : ℝ) = ((L201 a_num den).1 : ℝ) - 35 := by
         have : (((L201 a_num den).1 - 35).toNat : ℤ) = (L201 a_num den).1 - 35 :=
           Int.toNat_of_nonneg (by omega)
         exact_mod_cast this
       rw [heq, sub_div]; linarith [(abs_le.mp hsc).2]
 have hst1_le : st1_r ≤ (st1_hi9 : ℝ) / T9 := by
   simp only [st1_r, st1_hi9, Nat.cast_min, L203 (llt hT9r), div_self (ngt hT9r)]
   apply min_le_min le_rfl
   have hceil := L139 (b_num * L146) den hden
   calc t1 ≤ ((b_num : ℝ) / den) * ((L146 : ℝ) / T9) :=
         mlL (llt L150) (by positivity)
     _ = ((b_num * L146 : ℕ) : ℝ) / den / T9 := by push_cast; ring
     _ ≤ _ := dlR hceil (llt hT9r)
 set D_r := s ^ 2 + st0_r ^ 2
 have hD_ge : (D_lo9 : ℝ) / T9 ≤ D_r := by
   have hdiv := L140 (s_lo9 * s_lo9 + st0_lo9 * st0_lo9) T9 hT9
   have hrew : ((s_lo9 * s_lo9 + st0_lo9 * st0_lo9 : ℕ) : ℝ) / T9 / T9 =
       ((s_lo9 : ℝ) / T9) ^ 2 + ((st0_lo9 : ℝ) / T9) ^ 2 := by push_cast; ring
   have h1 : (D_lo9 : ℝ) / T9 ≤ ((s_lo9 : ℝ) / T9) ^ 2 + ((st0_lo9 : ℝ) / T9) ^ 2 := by
     have := dlR hdiv.1 (llt hT9r); rwa [hrew] at this
   have hs_nn : 0 ≤ (s_lo9 : ℝ) / T9 := by positivity
   have hst0_nn : 0 ≤ (st0_lo9 : ℝ) / T9 := by positivity
   nlinarith [hs_b.1, hst0_ge]
 have hst1_nn : 0 ≤ st1_r := le_min zero_le_one (by positivity)
 have hc_nn : 0 ≤ L19 s := by linarith [L22 hs_pos]
 set N := d + 1
 have hNr : (N : ℝ) = (d : ℝ) + 1 := by simp only [N]; push_cast; rfl
 set n0_9 := s_hi9 + (c_hi9 * st1_hi9 + T9 - 1) / T9
 set n1_9 := ((s_hi9 + c_hi9 * N) * st1_hi9 + T9 - 1) / T9 + (s_hi9 * N + c_hi9)
 set n2_9 := (s_hi9 * (N * N + 1) + 2 * c_hi9 * N) +
             ((c_hi9 * (N * N + 1) + 2 * s_hi9 * N) * st1_hi9 + T9 - 1) / T9
 have hn0 : s + L19 s * st1_r ≤ (n0_9 : ℝ) / T9 := by
   have hceil := L139 (c_hi9 * st1_hi9) T9 hT9
   have hp : L19 s * st1_r ≤ ((c_hi9 : ℝ) / T9) * ((st1_hi9 : ℝ) / T9) :=
     mul_le_mul hc_le hst1_le hst1_nn (by positivity)
   have hrew : ((c_hi9 : ℝ) / T9) * ((st1_hi9 : ℝ) / T9) = ((c_hi9 * st1_hi9 : ℕ) : ℝ) / T9 / T9 := by push_cast; ring
   rw [hrew] at hp
   have hp2 := le_trans hp (dlR hceil (llt hT9r))
   simp only [n0_9, Nat.cast_add, add_div]; linarith [hs_b.2]
 have hn1 : (s + L19 s * (N : ℝ)) * st1_r + (s * (N : ℝ) + L19 s) ≤ (n1_9 : ℝ) / T9 := by
   have hceil := L139 ((s_hi9 + c_hi9 * N) * st1_hi9) T9 hT9
   have ha : s + L19 s * (N : ℝ) ≤ ((s_hi9 + c_hi9 * N : ℕ) : ℝ) / T9 := by
     have hmul := mlR hc_le (Nat.cast_nonneg N)
     have hrew : ((s_hi9 + c_hi9 * N : ℕ) : ℝ) / T9 = (s_hi9 : ℝ) / T9 + ((c_hi9 : ℝ) / T9) * (N : ℝ) := by
       push_cast; ring
     rw [hrew]; linarith [hs_b.2]
   have hp : (s + L19 s * (N : ℝ)) * st1_r ≤
       (((s_hi9 + c_hi9 * N) * st1_hi9 : ℕ) : ℝ) / T9 / T9 := by
     calc (s + L19 s * (N : ℝ)) * st1_r
         ≤ (((s_hi9 + c_hi9 * N : ℕ) : ℝ) / T9) * ((st1_hi9 : ℝ) / T9) :=
           mul_le_mul ha hst1_le hst1_nn (by positivity)
       _ = _ := by push_cast; ring
   have hp2 := le_trans hp (dlR hceil (llt hT9r))
   have hb : s * (N : ℝ) + L19 s ≤ ((s_hi9 * N + c_hi9 : ℕ) : ℝ) / T9 := by
     have hmul := mlR hs_b.2 (Nat.cast_nonneg N)
     have hrew : ((s_hi9 * N + c_hi9 : ℕ) : ℝ) / T9 = ((s_hi9 : ℝ) / T9) * (N : ℝ) + (c_hi9 : ℝ) / T9 := by
       push_cast; ring
     rw [hrew]; linarith
   have hrew_n1 : (n1_9 : ℝ) / T9 =
       ((((s_hi9 + c_hi9 * N) * st1_hi9 + T9 - 1) / T9 : ℕ) : ℝ) / T9 +
       ((s_hi9 * N + c_hi9 : ℕ) : ℝ) / T9 := by
     simp only [n1_9, Nat.cast_add, add_div]
   rw [hrew_n1]; linarith
 have hn2 : (s * ((N : ℝ) ^ 2 + 1) + 2 * L19 s * (N : ℝ)) +
     (L19 s * ((N : ℝ) ^ 2 + 1) + 2 * s * (N : ℝ)) * st1_r ≤ (n2_9 : ℝ) / T9 := by
   have hceil := L139 ((c_hi9 * (N * N + 1) + 2 * s_hi9 * N) * st1_hi9) T9 hT9
   have ha : s * ((N : ℝ) ^ 2 + 1) + 2 * L19 s * (N : ℝ) ≤
       ((s_hi9 * (N * N + 1) + 2 * c_hi9 * N : ℕ) : ℝ) / T9 := by
     have h1 := mlR hs_b.2 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 + 1)
     have h2 := mlR hc_le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
     have hrew : ((s_hi9 * (N * N + 1) + 2 * c_hi9 * N : ℕ) : ℝ) / T9 =
         ((s_hi9 : ℝ) / T9) * ((N : ℝ) ^ 2 + 1) + ((c_hi9 : ℝ) / T9) * (2 * (N : ℝ)) := by push_cast; ring
     rw [hrew]; linarith
   have hb : L19 s * ((N : ℝ) ^ 2 + 1) + 2 * s * (N : ℝ) ≤
       ((c_hi9 * (N * N + 1) + 2 * s_hi9 * N : ℕ) : ℝ) / T9 := by
     have h1 := mlR hc_le (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 + 1)
     have h2 := mlR hs_b.2 (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
     have hrew : ((c_hi9 * (N * N + 1) + 2 * s_hi9 * N : ℕ) : ℝ) / T9 =
         ((c_hi9 : ℝ) / T9) * ((N : ℝ) ^ 2 + 1) + ((s_hi9 : ℝ) / T9) * (2 * (N : ℝ)) := by push_cast; ring
     rw [hrew]; linarith
   have hp : (L19 s * ((N : ℝ) ^ 2 + 1) + 2 * s * (N : ℝ)) * st1_r ≤
       (((c_hi9 * (N * N + 1) + 2 * s_hi9 * N) * st1_hi9 : ℕ) : ℝ) / T9 / T9 := by
     calc _ ≤ (((c_hi9 * (N * N + 1) + 2 * s_hi9 * N : ℕ) : ℝ) / T9) * ((st1_hi9 : ℝ) / T9) :=
           mul_le_mul hb hst1_le hst1_nn (by positivity)
       _ = _ := by push_cast; ring
   have hp2 := le_trans hp (dlR hceil (llt hT9r))
   have hrew_n2 : (n2_9 : ℝ) / T9 =
       ((s_hi9 * (N * N + 1) + 2 * c_hi9 * N : ℕ) : ℝ) / T9 +
       ((((c_hi9 * (N * N + 1) + 2 * s_hi9 * N) * st1_hi9 + T9 - 1) / T9 : ℕ) : ℝ) / T9 := by
     simp only [n2_9, Nat.cast_add, add_div]
   rw [hrew_n2]; linarith
 have hD_pos : 0 < D_r := lt_of_lt_of_le (div_pos hD_lo_r hT9r) hD_ge
 have ht0_b : ((s * ((N : ℝ) ^ 2 + 1) + 2 * L19 s * (N : ℝ)) +
     (L19 s * ((N : ℝ) ^ 2 + 1) + 2 * s * (N : ℝ)) * st1_r) * (1 / D_r) ≤
     (((100 * n2_9 + D_lo9 - 1) / D_lo9 : ℕ) : ℝ) / 100 := by
   have hceil := L139 (100 * n2_9) D_lo9 hD_lo_pos
   calc _ ≤ ((n2_9 : ℝ) / T9) * (1 / ((D_lo9 : ℝ) / T9)) :=
         mul_le_mul hn2 (odl (div_pos hD_lo_r hT9r) hD_ge) (by positivity) (by positivity)
     _ = ((100 * n2_9 : ℕ) : ℝ) / D_lo9 / 100 := by push_cast; field_simp [ngt hT9r, ngt hD_lo_r]
     _ ≤ _ := dlR hceil (by norm_num)
 have ht2_b : (s + L19 s * st1_r) * (10 / D_r ^ 2) ≤
     (((1000 * n0_9 * T9 + D_lo9 * D_lo9 - 1) / (D_lo9 * D_lo9) : ℕ) : ℝ) / 100 := by
   have hceil := L139 (1000 * n0_9 * T9) (D_lo9 * D_lo9) (Nat.mul_pos hD_lo_pos hD_lo_pos)
   calc _ ≤ ((n0_9 : ℝ) / T9) * (10 / ((D_lo9 : ℝ) / T9) ^ 2) :=
         mul_le_mul hn0 (dlL (by norm_num) (sq_pos_of_pos (div_pos hD_lo_r hT9r))
           (pow_le_pow_left₀ (by positivity) hD_ge 2)) (by positivity) (by positivity)
     _ = ((1000 * n0_9 * T9 : ℕ) : ℝ) / ((D_lo9 * D_lo9 : ℕ) : ℝ) / 100 := by
         push_cast; field_simp [ngt hT9r, ngt hD_lo_r]; ring
     _ ≤ _ := dlR hceil (by norm_num)
 set n1_r := (s + L19 s * (N : ℝ)) * st1_r + (s * (N : ℝ) + L19 s)
 have hn1_nn : 0 ≤ n1_r := by positivity
 have h1a : 2 * n1_r * (1 / (s * D_r)) ≤
     (((200 * n1_9 * T9 + s_lo9 * D_lo9 - 1) / (s_lo9 * D_lo9) : ℕ) : ℝ) / 100 := by
   have hceil := L139 (200 * n1_9 * T9) (s_lo9 * D_lo9) (Nat.mul_pos hs_lo hD_lo_pos)
   have hden_le : ((s_lo9 : ℝ) / T9) * ((D_lo9 : ℝ) / T9) ≤ s * D_r :=
     mul_le_mul hs_b.1 hD_ge (by positivity) (llt hs_pos)
   calc 2 * n1_r * (1 / (s * D_r))
       ≤ 2 * ((n1_9 : ℝ) / T9) * (1 / (((s_lo9 : ℝ) / T9) * ((D_lo9 : ℝ) / T9))) :=
         mul_le_mul (by linarith) (odl (by positivity) hden_le) (by positivity) (by positivity)
     _ = ((200 * n1_9 * T9 : ℕ) : ℝ) / ((s_lo9 * D_lo9 : ℕ) : ℝ) / 100 := by
         push_cast; field_simp [ngt hT9r, ngt hs_lo_r, ngt hD_lo_r]; ring
     _ ≤ _ := dlR hceil (by norm_num)
 have h1b : 2 * n1_r * (2 * st1_r / D_r ^ 2) ≤
     (((400 * n1_9 * st1_hi9 + D_lo9 * D_lo9 - 1) / (D_lo9 * D_lo9) : ℕ) : ℝ) / 100 := by
   have hceil := L139 (400 * n1_9 * st1_hi9) (D_lo9 * D_lo9) (Nat.mul_pos hD_lo_pos hD_lo_pos)
   calc 2 * n1_r * (2 * st1_r / D_r ^ 2)
       ≤ 2 * ((n1_9 : ℝ) / T9) * (2 * ((st1_hi9 : ℝ) / T9) / ((D_lo9 : ℝ) / T9) ^ 2) :=
         mul_le_mul (by linarith) (div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos (div_pos hD_lo_r hT9r))
           (pow_le_pow_left₀ (by positivity) hD_ge 2)) (by positivity) (by positivity)
     _ = ((400 * n1_9 * st1_hi9 : ℕ) : ℝ) / ((D_lo9 * D_lo9 : ℕ) : ℝ) / 100 := by
         push_cast; field_simp [ngt hT9r, ngt hD_lo_r]; ring
     _ ≤ _ := dlR hceil (by norm_num)
 set h1_r := if t0 ≤ 0 then min (1 / (s * D_r)) (2 * st1_r / D_r ^ 2)
             else min (min (1 / (s * D_r)) (2 * st1_r / D_r ^ 2)) (2 / (st0_r * D_r))
 have ht1_b : 2 * n1_r * h1_r ≤
     ((min (min ((200 * n1_9 * T9 + s_lo9 * D_lo9 - 1) / (s_lo9 * D_lo9))
                ((400 * n1_9 * st1_hi9 + D_lo9 * D_lo9 - 1) / (D_lo9 * D_lo9)))
           (if st0_lo9 = 0 then (200 * n1_9 * T9 + s_lo9 * D_lo9 - 1) / (s_lo9 * D_lo9)
            else (400 * n1_9 * T9 + st0_lo9 * D_lo9 - 1) / (st0_lo9 * D_lo9)) : ℕ) : ℝ) / 100 := by
   simp only [Nat.cast_min, L203 (by norm_num : (0 : ℝ) ≤ 100)]
   have hle_a : 2 * n1_r * h1_r ≤ 2 * n1_r * (1 / (s * D_r)) := by
     apply mlL _ (by positivity)
     simp only [h1_r]; split_ifs
     · exact min_le_left _ _
     · exact le_trans (min_le_left _ _) (min_le_left _ _)
   have hle_b : 2 * n1_r * h1_r ≤ 2 * n1_r * (2 * st1_r / D_r ^ 2) := by
     apply mlL _ (by positivity)
     simp only [h1_r]; split_ifs
     · exact min_le_right _ _
     · exact le_trans (min_le_left _ _) (min_le_right _ _)
   refine le_min (le_min (le_trans hle_a h1a) (le_trans hle_b h1b)) ?_
   split_ifs with hst0
   · exact le_trans hle_a h1a
   · have hst0_pos : 0 < st0_lo9 := Nat.pos_of_ne_zero hst0
     have hst0_r_pos : (0 : ℝ) < (st0_lo9 : ℝ) := Nat.cast_pos.mpr hst0_pos
     have ht0_not_le : ¬ t0 ≤ 0 := by
       intro hle
       have : a_num = 0 := by
         by_contra ha0
         have : 0 < t0 := mul_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)) hdenr) (by linarith [pi_pos])
         linarith
       subst this; simp [st0_lo9] at hst0
     have hle_c : 2 * n1_r * h1_r ≤ 2 * n1_r * (2 / (st0_r * D_r)) := by
       apply mlL _ (by positivity)
       simp only [h1_r, if_neg ht0_not_le]; exact min_le_right _ _
     have hst0_gt : 0 < st0_r := lt_of_lt_of_le (div_pos hst0_r_pos hT9r) hst0_ge
     have hden_le : ((st0_lo9 : ℝ) / T9) * ((D_lo9 : ℝ) / T9) ≤ st0_r * D_r :=
       mul_le_mul hst0_ge hD_ge (by positivity) (llt hst0_gt)
     have hceil := L139 (400 * n1_9 * T9) (st0_lo9 * D_lo9) (Nat.mul_pos hst0_pos hD_lo_pos)
     calc 2 * n1_r * h1_r ≤ 2 * n1_r * (2 / (st0_r * D_r)) := hle_c
       _ ≤ 2 * ((n1_9 : ℝ) / T9) * (2 / (((st0_lo9 : ℝ) / T9) * ((D_lo9 : ℝ) / T9))) :=
           mul_le_mul (by linarith) (dlL (by norm_num) (by positivity) hden_le)
             (by positivity) (by positivity)
       _ = ((400 * n1_9 * T9 : ℕ) : ℝ) / ((st0_lo9 * D_lo9 : ℕ) : ℝ) / 100 := by
           push_cast; field_simp [ngt hT9r, ngt hst0_r_pos, ngt hD_lo_r]; ring
       _ ≤ _ := dlR hceil (by norm_num)
 unfold L229 L132; dsimp only
 rw [if_neg (by omega : ¬ (s_lo9 = 0 ∨ D_lo9 = 0))]
 rw [← hNr]
 simp only [Nat.cast_add, add_div]
 linarith
def L231 (m2_100 a_num b_num den n : ℕ) : ℕ :=
 let diff := b_num - a_num
 let num := m2_100 * diff * diff * L146 * L146
 let denom := 800 * n * n * den * den * 10 ^ 12
 (num + denom - 1) / denom
lemma L232 {M2 : ℝ} {m2_100 a_num b_num den n : ℕ}
   (hM2 : M2 ≤ (m2_100 : ℝ) / 100) (hab : a_num ≤ b_num) (hden : 0 < den) (hn : 1 ≤ n) :
   M2 * (((((b_num : ℝ) / den) * (π / 2) - ((a_num : ℝ) / den) * (π / 2)) / (n : ℝ)) ^ 2) / 8 ≤
     (L231 m2_100 a_num b_num den n : ℝ) / (T : ℝ) := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
 set diff := b_num - a_num
 have hdiff : (diff : ℝ) = (b_num : ℝ) - (a_num : ℝ) := Nat.cast_sub hab
 have hh_le : (((b_num : ℝ) / den) * (π / 2) - ((a_num : ℝ) / den) * (π / 2)) / (n : ℝ) ≤
     ((diff : ℝ) * (L146 : ℝ)) / ((n : ℝ) * den * T9) := by
   have hrew : (((b_num : ℝ) / den) * (π / 2) - ((a_num : ℝ) / den) * (π / 2)) / (n : ℝ) =
       ((diff : ℝ) / ((n : ℝ) * den)) * (π / 2) := by rw [hdiff]; ring
   rw [hrew]
   calc ((diff : ℝ) / ((n : ℝ) * den)) * (π / 2)
       ≤ ((diff : ℝ) / ((n : ℝ) * den)) * ((L146 : ℝ) / T9) :=
         mlL (llt L150) (by positivity)
     _ = _ := by ring
 have hh_nn : 0 ≤ (((b_num : ℝ) / den) * (π / 2) - ((a_num : ℝ) / den) * (π / 2)) / (n : ℝ) := by
   have : ((a_num : ℝ) / den) * (π / 2) ≤ ((b_num : ℝ) / den) * (π / 2) :=
     mlR (dlR (by exact_mod_cast hab) (llt hdenr)) (by positivity)
   exact div_nonneg (by linarith) (llt hnr)
 have hden_pos : 0 < 800 * n * n * den * den * 10 ^ 12 := by positivity
 have hceil := L139 (m2_100 * diff * diff * L146 * L146)
   (800 * n * n * den * den * 10 ^ 12) hden_pos
 unfold L231; dsimp only
 calc M2 * (((((b_num : ℝ) / den) * (π / 2) - ((a_num : ℝ) / den) * (π / 2)) / (n : ℝ)) ^ 2) / 8
     ≤ ((m2_100 : ℝ) / 100) * (((diff : ℝ) * (L146 : ℝ)) / ((n : ℝ) * den * T9)) ^ 2 / 8 := by
       apply dlR _ (by norm_num)
       exact mul_le_mul hM2 (pow_le_pow_left₀ hh_nn hh_le 2) (sq_nonneg _) (by positivity)
   _ = ((m2_100 * diff * diff * L146 * L146 : ℕ) : ℝ) /
         ((800 * n * n * den * den * 10 ^ 12 : ℕ) : ℝ) / T := by
       unfold T T9; push_cast; field_simp [ngt hnr, ngt hdenr]; ring
   _ ≤ _ := dlR hceil (llt hTr)
def L233 (f : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
 | 0, lo, len => if len = 0 then (0, 0) else f lo
 | _ + 1, _, 0 => (0, 0)
 | _ + 1, lo, 1 => f lo
 | fuel + 1, lo, len =>
     let half := len / 2
     let p1 := L233 f fuel lo half
     let p2 := L233 f fuel (lo + half) (len - half)
     (p1.1 + p2.1, p1.2 + p2.2)
lemma L234 (f : ℕ → ℕ × ℕ) :
   ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
     (L233 f fuel lo len).1 = L142 (fun i => (f i).1) fuel lo len ∧
     (L233 f fuel lo len).2 = L142 (fun i => (f i).2) fuel lo len
 | 0, lo, len, _ => by unfold L233 L142; split_ifs <;> simp
 | _ + 1, _, 0, _ => by simp [L233, L142]
 | _ + 1, _, 1, _ => by simp [L233, L142]
 | fuel + 1, lo, len + 2, hlen => by
     simp only [L233, L142]
     have h1 : (len + 2) / 2 ≤ 2 ^ fuel := by
       have : len + 2 ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
       omega
     have h2 : len + 2 - (len + 2) / 2 ≤ 2 ^ fuel := by
       have : len + 2 ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hlen
       omega
     have ih1 := L234 f fuel lo ((len + 2) / 2) h1
     have ih2 := L234 f fuel (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2) h2
     exact ⟨by rw [ih1.1, ih2.1], by rw [ih1.2, ih2.2]⟩
lemma L235 (qt : QTag) {f f' : ℝ → ℝ} {M2 : ℝ}
   {a_num b_num den n epsT : ℕ} (hab : a_num < b_num) (hden : 0 < den)
   (hn1 : 1 ≤ n) (hn_fuel : n + 1 ≤ 2 ^ 11) (hM2_nn : 0 ≤ M2)
   (hf : ∀ t ∈ Icc (((a_num : ℝ) / den) * (π / 2)) (((b_num : ℝ) / den) * (π / 2)),
     HasDerivAt f (f' t) t)
   (hf' : ∀ t ∈ Icc (((a_num : ℝ) / den) * (π / 2)) (((b_num : ℝ) / den) * (π / 2)),
     ∃ d2, HasDerivAt f' d2 t ∧ |d2| ≤ M2)
   (heps : M2 * (((((b_num : ℝ) / den) * (π / 2) - ((a_num : ℝ) / den) * (π / 2)) / (n : ℝ)) ^ 2) / 8 ≤
     (epsT : ℝ) / (T : ℝ))
   (evalT : ℕ → ℕ → ℕ)
   (heval : ∀ num d0 : ℕ, 0 < d0 → |f (((num : ℝ) / d0) * (π / 2))| ≤ (evalT num d0 : ℝ) / (T : ℝ)) :
   let S := L142 (fun i =>
     (if i = 0 ∨ i = n then 1 else 2) *
       L176 qt (evalT (a_num * n + i * (b_num - a_num)) (den * n) + epsT)) 11 0 (n + 1)
   (2 / π) * ∫ t in (((a_num : ℝ) / den) * (π / 2))..(((b_num : ℝ) / den) * (π / 2)),
       |f t| ^ qVal qt ≤
     ((((b_num - a_num) * S + 2 * den * n - 1) / (2 * den * n) : ℕ) : ℝ) / (T : ℝ) := by
 intro S
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
 set t0 : ℝ := ((a_num : ℝ) / den) * (π / 2)
 set t1 : ℝ := ((b_num : ℝ) / den) * (π / 2)
 have ht01 : t0 < t1 := mul_lt_mul_of_pos_right
   (div_lt_div_of_pos_right (by exact_mod_cast hab) hdenr) (by linarith [pi_pos])
 let U : ℕ → ℝ := fun i =>
   (L176 qt (evalT (a_num * n + i * (b_num - a_num)) (den * n) + epsT) : ℝ) / (T : ℝ)
 have hU : ∀ i ≤ n, (|f (t0 + (i : ℝ) * ((t1 - t0) / (n : ℝ)))| +
     M2 * ((t1 - t0) / (n : ℝ)) ^ 2 / 8) ^ qVal qt ≤ U i := by
   intro i _
   have hpt_eq : t0 + (i : ℝ) * ((t1 - t0) / (n : ℝ)) =
       (((a_num * n + i * (b_num - a_num) : ℕ) : ℝ) / ((den * n : ℕ) : ℝ)) * (π / 2) := by
     have hba : ((b_num - a_num : ℕ) : ℝ) = (b_num : ℝ) - (a_num : ℝ) := Nat.cast_sub (llt hab)
     simp only [t0, t1]; push_cast; rw [hba]; field_simp [ngt hdenr, ngt hnr]
   rw [hpt_eq]
   have hfv := heval (a_num * n + i * (b_num - a_num)) (den * n) (Nat.mul_pos hden (by omega))
   have hsum : |f ((((a_num * n + i * (b_num - a_num) : ℕ) : ℝ) / ((den * n : ℕ) : ℝ)) * (π / 2))| +
       M2 * ((t1 - t0) / (n : ℝ)) ^ 2 / 8 ≤
       ((evalT (a_num * n + i * (b_num - a_num)) (den * n) + epsT : ℕ) : ℝ) / (T : ℝ) := by
     have h := add_le_add hfv heps
     rwa [← add_div, ← Nat.cast_add] at h
   exact le_trans (rpl (by positivity) hsum (by linarith [L177 qt])) (L178 qt _)
 have hgrid := L111 ht01 hM2_nn (L177 qt) n hn1 hf hf' U hU
 have hsum_eq : ∑ i ∈ Finset.range (n + 1), (if i = 0 ∨ i = n then (1 : ℝ) else 2) * U i =
     (S : ℝ) / (T : ℝ) := by
   simp only [S]
   rw [L143 _ 11 0 (n + 1) hn_fuel]
   simp only [Nat.zero_add, Nat.cast_sum, sum_div]
   refine sum_congr rfl fun i _ => ?_
   simp only [U, Nat.cast_mul]; split_ifs <;> push_cast <;> ring
 rw [hsum_eq] at hgrid
 have hba : ((b_num - a_num : ℕ) : ℝ) = (b_num : ℝ) - (a_num : ℝ) := Nat.cast_sub (llt hab)
 have h2dn : 0 < 2 * den * n := by positivity
 have hceil := L139 ((b_num - a_num) * S) (2 * den * n) h2dn
 calc (2 / π) * ∫ t in t0..t1, |f t| ^ qVal qt
     ≤ (2 / π) * (((t1 - t0) / (2 * (n : ℝ))) * ((S : ℝ) / (T : ℝ))) :=
       mlL hgrid (by positivity)
   _ = (((b_num - a_num) * S : ℕ) : ℝ) / ((2 * den * n : ℕ) : ℝ) / T := by
       simp only [t0, t1]; push_cast; rw [hba]
       field_simp [ngt pi_pos, ngt hdenr, ngt hnr, ngt hTr]
   _ ≤ _ := dlR hceil (llt hTr)
lemma L236 {p : ℕ → Bool} {fuel lo len d : ℕ}
   (hlen : len ≤ 2 ^ fuel) (h : L144 p fuel lo len = true)
   (hlo : lo ≤ d) (hhi : d < lo + len) : p d = true := by
 have h1 := (L145 p fuel lo len hlen).mp h (d - lo) (by omega)
 rwa [Nat.add_sub_of_le hlo] at h1
def L237 (I_T pn pd d : ℕ) : Bool :=
 if I_T ^ (pn - pd) * (2 * pd) ^ pd ≤ (pn * d + 2 * pd) ^ pd * T ^ (pn - pd) then true else false
lemma L238 {K : ℝ → ℂ} {I_T pn pd d : ℕ}
   (hpd : 0 < pd) (hlt : pd < pn)
   (hK : L1 K (((pn : ℝ) / pd) / (((pn : ℝ) / pd) - 1)) ≤ (I_T : ℝ) / (T : ℝ))
   (hchk : L237 I_T pn pd d = true) :
   L2 K ((pn : ℝ) / pd) ≤ (d : ℝ) * ((pn : ℝ) / pd) / 2 + 1 := by
 have hTr : (0 : ℝ) < (T : ℝ) := T_pos
 have hpdr : (0 : ℝ) < (pd : ℝ) := Nat.cast_pos.mpr hpd
 have hineq : I_T ^ (pn - pd) * (2 * pd) ^ pd ≤ (pn * d + 2 * pd) ^ pd * T ^ (pn - pd) := by
   unfold L237 at hchk; split_ifs at hchk with h
   · exact h
 set p : ℝ := (pn : ℝ) / pd
 have hp1_eq : p - 1 = ((pn - pd : ℕ) : ℝ) / (pd : ℝ) := by
   have hsub : ((pn - pd : ℕ) : ℝ) = (pn : ℝ) - (pd : ℝ) := Nat.cast_sub (llt hlt)
   simp only [p, hsub]; field_simp [ngt hpdr]
 have hp1_pos : 0 < p - 1 := by
   rw [hp1_eq]; exact div_pos (Nat.cast_pos.mpr (by omega)) hpdr
 have hK_nn : 0 ≤ L1 K (p / (p - 1)) := by
   unfold L1
   exact L3 (fun _ _ => rpn (norm_nonneg _) _)
 have hrhs_eq : (((pn * d + 2 * pd : ℕ) : ℝ) / (2 * (pd : ℝ))) = (d : ℝ) * p / 2 + 1 := by
   simp only [p]; push_cast; field_simp [ngt hpdr]
 have hpow : ((I_T : ℝ) / T) ^ (pn - pd) ≤ (((pn * d + 2 * pd : ℕ) : ℝ) / (2 * (pd : ℝ))) ^ pd := by
   rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hTr _) (by positivity)]
   have hcast : ((I_T ^ (pn - pd) * (2 * pd) ^ pd : ℕ) : ℝ) ≤
       (((pn * d + 2 * pd) ^ pd * T ^ (pn - pd) : ℕ) : ℝ) := by exact_mod_cast hineq
   push_cast at hcast ⊢; linarith
 have hrpow := L136 (by positivity : (0 : ℝ) ≤ (I_T : ℝ) / T)
   (by positivity : (0 : ℝ) ≤ ((pn * d + 2 * pd : ℕ) : ℝ) / (2 * (pd : ℝ))) hpd hpow
 rw [← hp1_eq, hrhs_eq] at hrpow
 unfold L2
 exact le_trans (rpl hK_nn hK (llt hp1_pos)) hrpow
def L239 (x sc_n sc_d : ℕ) : ℕ := max 16 ((x * sc_n + sc_d - 1) / sc_d)
lemma L240 {x sc_n sc_d : ℕ} (hx : x ≤ 200) (hsd : 0 < sc_d) (hsn : sc_n ≤ 2 * sc_d) :
   1 ≤ L239 x sc_n sc_d ∧ L239 x sc_n sc_d + 1 ≤ 2 ^ 11 := by
 unfold L239
 refine ⟨le_trans (by norm_num) (le_max_left _ _), ?_⟩
 have hle : (x * sc_n + sc_d - 1) / sc_d ≤ 401 := by
   apply Nat.div_le_of_le_mul
   have h1 : x * sc_n ≤ 200 * (2 * sc_d) := Nat.mul_le_mul hx hsn
   omega
 omega
def L241 (P : ℕ → ℕ → ℕ → ℕ → ℕ) (d sc_n sc_d : ℕ) : ℕ :=
 let N := d + 1
 if d ≤ 3 then
   P 0 1 2 (L239 48 sc_n sc_d) + P 1 2 2 (L239 36 sc_n sc_d)
 else if d ≤ 8 then
   P 0 1 4 (L239 (4 * N) sc_n sc_d) + P 1 2 4 (L239 (3 * N + 10) sc_n sc_d) +
   P 1 2 2 (L239 (4 * N + 12) sc_n sc_d)
 else if d ≤ 23 then
   P 0 1 8 (L239 (2 * N + 8) sc_n sc_d) + P 1 2 8 (L239 (3 * N / 2 + 8) sc_n sc_d) +
   P 1 2 4 (L239 (2 * N + 12) sc_n sc_d) + P 1 2 2 (L239 (5 * N / 2 + 12) sc_n sc_d)
 else
   P 0 1 16 (L239 (3 * N / 2) sc_n sc_d) + P 1 2 16 (L239 (6 * N / 5) sc_n sc_d) +
   P 1 2 8 (L239 (6 * N / 5) sc_n sc_d) + P 1 2 4 (L239 (7 * N / 5) sc_n sc_d) +
   P 1 2 2 (L239 (9 * N / 5) sc_n sc_d)
def L242 (P2 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (d sc_n sc_d : ℕ) : ℕ × ℕ :=
 let N := d + 1
 let add2 := fun (x y : ℕ × ℕ) => (x.1 + y.1, x.2 + y.2)
 if d ≤ 3 then
   add2 (P2 0 1 2 (L239 48 sc_n sc_d)) (P2 1 2 2 (L239 36 sc_n sc_d))
 else if d ≤ 8 then
   add2 (add2 (P2 0 1 4 (L239 (4 * N) sc_n sc_d)) (P2 1 2 4 (L239 (3 * N + 10) sc_n sc_d)))
        (P2 1 2 2 (L239 (4 * N + 12) sc_n sc_d))
 else if d ≤ 23 then
   add2 (add2 (add2 (P2 0 1 8 (L239 (2 * N + 8) sc_n sc_d)) (P2 1 2 8 (L239 (3 * N / 2 + 8) sc_n sc_d)))
              (P2 1 2 4 (L239 (2 * N + 12) sc_n sc_d)))
        (P2 1 2 2 (L239 (5 * N / 2 + 12) sc_n sc_d))
 else
   add2 (add2 (add2 (add2 (P2 0 1 16 (L239 (3 * N / 2) sc_n sc_d)) (P2 1 2 16 (L239 (6 * N / 5) sc_n sc_d)))
                    (P2 1 2 8 (L239 (6 * N / 5) sc_n sc_d)))
              (P2 1 2 4 (L239 (7 * N / 5) sc_n sc_d)))
        (P2 1 2 2 (L239 (9 * N / 5) sc_n sc_d))
lemma L243 (P2 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (d sc_n sc_d : ℕ) :
   (L242 P2 d sc_n sc_d).1 = L241 (fun a b de n => (P2 a b de n).1) d sc_n sc_d ∧
   (L242 P2 d sc_n sc_d).2 = L241 (fun a b de n => (P2 a b de n).2) d sc_n sc_d := by
 unfold L242 L241; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
lemma L244 {g : ℝ → ℝ} (hg : Continuous g)
   {P : ℕ → ℕ → ℕ → ℕ → ℕ} {d sc_n sc_d : ℕ}
   (hd : d ≤ 50) (hsd : 0 < sc_d) (hsn : sc_n ≤ 2 * sc_d)
   (hP : ∀ a b den n : ℕ, a < b → b ≤ den → 0 < den → 1 ≤ n → n + 1 ≤ 2 ^ 11 →
     (2 / π) * ∫ t in (((a : ℝ) / den) * (π / 2))..(((b : ℝ) / den) * (π / 2)), g t ≤
       (P a b den n : ℝ) / (T : ℝ)) :
   (2 / π) * ∫ t in (0 : ℝ)..(π / 2), g t ≤ (L241 P d sc_n sc_d : ℝ) / (T : ℝ) := by
 have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
 have hsp : ∀ (a b c : ℝ),
     (2 / π) * (∫ t in a..c, g t) =
       (2 / π) * (∫ t in a..b, g t) + (2 / π) * (∫ t in b..c, g t) := by
   intro a b c; rw [← mul_add, integral_add_adjacent_intervals (hint a b) (hint b c)]
 have hp0 : ∀ den : ℕ, (((0 : ℕ) : ℝ) / (den : ℝ)) * (π / 2) = 0 := by intro den; simp
 have hp2 : (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2) = π / 2 := by norm_num
 have hp24 : (((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * (π / 2) = (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2) := by norm_num
 have hp28 : (((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) * (π / 2) = (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * (π / 2) := by norm_num
 have hp216 : (((2 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (π / 2) = (((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) * (π / 2) := by norm_num
 unfold L241; dsimp only
 split_ifs with h1 h2 h3
 · rw [hsp 0 ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2)) (π / 2)]
   have b1 := L240 (x := 48) (by omega) hsd hsn
   have b2 := L240 (x := 36) (by omega) hsd hsn
   have p1 := hP 0 1 2 _ (by omega) (by omega) (by omega) b1.1 b1.2
   have p2 := hP 1 2 2 _ (by omega) (by omega) (by omega) b2.1 b2.2
   rw [hp0] at p1; rw [hp2] at p2
   simp only [Nat.cast_add, add_div]; linarith
 · rw [hsp 0 ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2)) (π / 2),
       hsp 0 ((((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * (π / 2)) ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2))]
   have b1 := L240 (x := 4 * (d + 1)) (by omega) hsd hsn
   have b2 := L240 (x := 3 * (d + 1) + 10) (by omega) hsd hsn
   have b3 := L240 (x := 4 * (d + 1) + 12) (by omega) hsd hsn
   have p1 := hP 0 1 4 _ (by omega) (by omega) (by omega) b1.1 b1.2
   have p2 := hP 1 2 4 _ (by omega) (by omega) (by omega) b2.1 b2.2
   have p3 := hP 1 2 2 _ (by omega) (by omega) (by omega) b3.1 b3.2
   rw [hp0] at p1; rw [hp24] at p2; rw [hp2] at p3
   simp only [Nat.cast_add, add_div]; linarith
 · rw [hsp 0 ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2)) (π / 2),
       hsp 0 ((((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * (π / 2)) ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2)),
       hsp 0 ((((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) * (π / 2)) ((((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * (π / 2))]
   have b1 := L240 (x := 2 * (d + 1) + 8) (by omega) hsd hsn
   have b2 := L240 (x := 3 * (d + 1) / 2 + 8) (by omega) hsd hsn
   have b3 := L240 (x := 2 * (d + 1) + 12) (by omega) hsd hsn
   have b4 := L240 (x := 5 * (d + 1) / 2 + 12) (by omega) hsd hsn
   have p1 := hP 0 1 8 _ (by omega) (by omega) (by omega) b1.1 b1.2
   have p2 := hP 1 2 8 _ (by omega) (by omega) (by omega) b2.1 b2.2
   have p3 := hP 1 2 4 _ (by omega) (by omega) (by omega) b3.1 b3.2
   have p4 := hP 1 2 2 _ (by omega) (by omega) (by omega) b4.1 b4.2
   rw [hp0] at p1; rw [hp28] at p2; rw [hp24] at p3; rw [hp2] at p4
   simp only [Nat.cast_add, add_div]; linarith
 · rw [hsp 0 ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2)) (π / 2),
       hsp 0 ((((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * (π / 2)) ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (π / 2)),
       hsp 0 ((((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) * (π / 2)) ((((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * (π / 2)),
       hsp 0 ((((1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) * (π / 2)) ((((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) * (π / 2))]
   have b1 := L240 (x := 3 * (d + 1) / 2) (by omega) hsd hsn
   have b2 := L240 (x := 6 * (d + 1) / 5) (by omega) hsd hsn
   have b3 := L240 (x := 6 * (d + 1) / 5) (by omega) hsd hsn
   have b4 := L240 (x := 7 * (d + 1) / 5) (by omega) hsd hsn
   have b5 := L240 (x := 9 * (d + 1) / 5) (by omega) hsd hsn
   have p1 := hP 0 1 16 _ (by omega) (by omega) (by omega) b1.1 b1.2
   have p2 := hP 1 2 16 _ (by omega) (by omega) (by omega) b2.1 b2.2
   have p3 := hP 1 2 8 _ (by omega) (by omega) (by omega) b3.1 b3.2
   have p4 := hP 1 2 4 _ (by omega) (by omega) (by omega) b4.1 b4.2
   have p5 := hP 1 2 2 _ (by omega) (by omega) (by omega) b5.1 b5.2
   rw [hp0] at p1; rw [hp216] at p2; rw [hp28] at p3; rw [hp24] at p4; rw [hp2] at p5
   simp only [Nat.cast_add, add_div]; linarith
lemma L245 {sn sd : ℕ} (hsd : 0 < sd) (h : 1000000 * sd ≤ sn * T9) :
   0 < (sn * T9) / sd ∧ 0 < (((sn * T9) / sd) * ((sn * T9) / sd)) / T9 := by
 have h1 : 1000000 ≤ (sn * T9) / sd := (Nat.le_div_iff_mul_le hsd).mpr h
 refine ⟨by omega, ?_⟩
 have h2 : T9 ≤ ((sn * T9) / sd) * ((sn * T9) / sd) := by
   calc T9 = 1000 * 1000000 := by unfold T9; norm_num
     _ ≤ 1000000 * 1000000 := by norm_num
     _ ≤ _ := Nat.mul_le_mul h1 h1
 exact Nat.div_pos h2 (by unfold T9; norm_num)
def L246 (qt : QTag) (d a b den n : ℕ) : ℕ :=
 let epsT := L231 (L227 d a den) a b den n
 let S := L142 (fun i =>
   (if i = 0 ∨ i = n then 1 else 2) *
     L176 qt (L213 d (a * n + i * (b - a)) (den * n) + epsT)) 11 0 (n + 1)
 ((b - a) * S + 2 * den * n - 1) / (2 * den * n)
lemma L247 (qt : QTag) (d : ℕ) {a b den n : ℕ}
   (hab : a < b) (hb : b ≤ den) (hden : 0 < den) (hn1 : 1 ≤ n) (hnf : n + 1 ≤ 2 ^ 11) :
   (2 / π) * ∫ t in (((a : ℝ) / den) * (π / 2))..(((b : ℝ) / den) * (π / 2)),
       |Dreal d t| ^ qVal qt ≤ (L246 qt d a b den n : ℝ) / (T : ℝ) := by
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 have ha_pi : ((a : ℝ) / den) * (π / 2) ≤ π / 2 := by
   have : (a : ℝ) / den ≤ 1 := (div_le_one hdenr).mpr (by exact_mod_cast le_trans (llt hab) hb)
   nlinarith [pi_pos]
 have hb_pi : ((b : ℝ) / den) * (π / 2) ≤ π / 2 := by
   have : (b : ℝ) / den ≤ 1 := (div_le_one hdenr).mpr (by exact_mod_cast hb)
   nlinarith [pi_pos]
 obtain ⟨dr', hdr1, hdr2⟩ := L134 d (by positivity) ha_pi
 have hM2_nn : 0 ≤ L131 d (((a : ℝ) / den) * (π / 2)) := by
   obtain ⟨d2, _, hd2⟩ := hdr2 _ ⟨le_rfl, ha_pi⟩
   exact le_trans (abn d2) hd2
 exact L235 qt hab hden hn1 hnf hM2_nn
   (fun t _ => hdr1 t) (fun t ht => hdr2 t ⟨ht.1, le_trans ht.2 hb_pi⟩)
   (L232 (L228 d a hden) (llt hab) hden hn1)
   (L213 d) (fun num d0 hd0 => L214 d num hd0)
def L248 (qt1 qt2 : QTag) (d sn sd ln ld a b den n : ℕ) : ℕ × ℕ :=
 let m2 := L227 d a den + (ln * L229 d sn sd a b den + ld - 1) / ld
 let epsT := L231 m2 a b den n
 let S := L233 (fun i =>
   let u := L223 d sn sd ln ld (a * n + i * (b - a)) (den * n) + epsT
   let w := if i = 0 ∨ i = n then 1 else 2
   (w * L176 qt1 u, w * L176 qt2 u)) 11 0 (n + 1)
 (((b - a) * S.1 + 2 * den * n - 1) / (2 * den * n),
  ((b - a) * S.2 + 2 * den * n - 1) / (2 * den * n))
lemma L249 (qt1 qt2 : QTag) (d : ℕ) {sn sd ln ld a b den n : ℕ}
   (hsn : 0 < sn) (hsd : 0 < sd) (hld : 0 < ld) (hs_milli : 1000000 * sd ≤ sn * T9)
   (hab : a < b) (hb : b ≤ den) (hden : 0 < den) (hn1 : 1 ≤ n) (hnf : n + 1 ≤ 2 ^ 11) :
   (2 / π) * ∫ t in (((a : ℝ) / den) * (π / 2))..(((b : ℝ) / den) * (π / 2)),
       |L51 d ((sn : ℝ) / sd) ((ln : ℝ) / ld) t| ^ qVal qt1 ≤
     ((L248 qt1 qt2 d sn sd ln ld a b den n).1 : ℝ) / (T : ℝ) ∧
   (2 / π) * ∫ t in (((a : ℝ) / den) * (π / 2))..(((b : ℝ) / den) * (π / 2)),
       |L51 d ((sn : ℝ) / sd) ((ln : ℝ) / ld) t| ^ qVal qt2 ≤
     ((L248 qt1 qt2 d sn sd ln ld a b den n).2 : ℝ) / (T : ℝ) := by
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 set s : ℝ := (sn : ℝ) / sd
 set lam : ℝ := (ln : ℝ) / ld
 have hs_pos : 0 < s := div_pos (Nat.cast_pos.mpr hsn) (Nat.cast_pos.mpr hsd)
 have hlam_nn : 0 ≤ lam := by positivity
 set t0 : ℝ := ((a : ℝ) / den) * (π / 2)
 set t1 : ℝ := ((b : ℝ) / den) * (π / 2)
 have ht01 : t0 ≤ t1 := mlR
   (dlR (by exact_mod_cast llt hab) (llt hdenr)) (by positivity)
 have ht1_pi : t1 ≤ π / 2 := by
   have : (b : ℝ) / den ≤ 1 := (div_le_one hdenr).mpr (by exact_mod_cast hb)
   simp only [t1]; nlinarith [pi_pos]
 have ht0_pi : t0 ≤ π / 2 := le_trans ht01 ht1_pi
 obtain ⟨dr', hdr1, hdr2⟩ := L134 d (by positivity) ht0_pi
 obtain ⟨tr', htr1, htr2⟩ := L135 d hs_pos (by positivity) ht01 ht1_pi
 have hpos := L245 hsd hs_milli
 have hm2_d := L228 d a hden
 have hm2_t := L230 d (b_num := b) hsn hsd hden (le_trans (llt hab) hb) hpos.1 hpos.2
 have hM2_le : L131 d t0 + lam * L132 d s t0 t1 ≤
     ((L227 d a den + (ln * L229 d sn sd a b den + ld - 1) / ld : ℕ) : ℝ) / 100 := by
   have hceil := L139 (ln * L229 d sn sd a b den) ld hld
   have ht_le : lam * L132 d s t0 t1 ≤
       (((ln * L229 d sn sd a b den + ld - 1) / ld : ℕ) : ℝ) / 100 := by
     calc lam * L132 d s t0 t1
         ≤ lam * ((L229 d sn sd a b den : ℝ) / 100) := mlL hm2_t hlam_nn
       _ = ((ln * L229 d sn sd a b den : ℕ) : ℝ) / (ld : ℝ) / 100 := by simp only [lam]; push_cast; ring
       _ ≤ _ := dlR hceil (by norm_num)
   simp only [Nat.cast_add, add_div]; linarith
 have hM2_nn : 0 ≤ L131 d t0 + lam * L132 d s t0 t1 := by
   obtain ⟨d2, _, hd2⟩ := hdr2 t0 ⟨le_rfl, ht0_pi⟩
   obtain ⟨t2, _, ht2⟩ := htr2 t0 ⟨le_rfl, ht01⟩
   have := le_trans (abn d2) hd2
   have := le_trans (abn t2) ht2
   positivity
 have hkf : ∀ t ∈ Icc t0 t1, HasDerivAt (L51 d s lam) (dr' t + lam * tr' t) t := fun t _ => by
   unfold L51; exact (hdr1 t).add ((htr1 t).const_mul lam)
 have hkf' : ∀ t ∈ Icc t0 t1, ∃ d2, HasDerivAt (fun x => dr' x + lam * tr' x) d2 t ∧
     |d2| ≤ L131 d t0 + lam * L132 d s t0 t1 := fun t ht => by
   obtain ⟨d2, hd2, hbd⟩ := hdr2 t ⟨ht.1, le_trans ht.2 ht1_pi⟩
   obtain ⟨t2, ht2, hbt⟩ := htr2 t ht
   refine ⟨d2 + lam * t2, hd2.add (ht2.const_mul lam), ?_⟩
   calc |d2 + lam * t2| ≤ |d2| + |lam * t2| := abA _ _
     _ = |d2| + lam * |t2| := by rw [abs_mul, abs_of_nonneg hlam_nn]
     _ ≤ L131 d t0 + lam * L132 d s t0 t1 := add_le_add hbd (mlL hbt hlam_nn)
 have heps := L232 hM2_le (llt hab) hden hn1
 have hsr := L234 (fun i =>
   let u := L223 d sn sd ln ld (a * n + i * (b - a)) (den * n) +
     L231 (L227 d a den + (ln * L229 d sn sd a b den + ld - 1) / ld) a b den n
   let w := if i = 0 ∨ i = n then 1 else 2
   (w * L176 qt1 u, w * L176 qt2 u)) 11 0 (n + 1) hnf
 unfold L248; dsimp only
 rw [hsr.1, hsr.2]
 exact ⟨L235 qt1 hab hden hn1 hnf hM2_nn hkf hkf' heps
          (L223 d sn sd ln ld) (fun num d0 hd0 => L224 d num hsn hsd hld hd0),
        L235 qt2 hab hden hn1 hnf hM2_nn hkf hkf' heps
          (L223 d sn sd ln ld) (fun num d0 hd0 => L224 d num hsn hsd hld hd0)⟩
def L250 (qt1 qt2 : QTag) (d sn sd a b den n : ℕ) : ℕ × ℕ :=
 let m2 := L227 d a den + L229 d sn sd a b den
 let epsT := L231 m2 a b den n
 let S := L233 (fun i =>
   let u := L225 d sn sd (a * n + i * (b - a)) (den * n) + epsT
   let w := if i = 0 ∨ i = n then 1 else 2
   (w * L176 qt1 u, w * L176 qt2 u)) 11 0 (n + 1)
 (((b - a) * S.1 + 2 * den * n - 1) / (2 * den * n),
  ((b - a) * S.2 + 2 * den * n - 1) / (2 * den * n))
lemma L251 (qt1 qt2 : QTag) (d : ℕ) {sn sd a b den n : ℕ}
   (hsn : 0 < sn) (hsd : 0 < sd) (hs_milli : 1000000 * sd ≤ sn * T9)
   (hab : a < b) (hb : b ≤ den) (hden : 0 < den) (hn1 : 1 ≤ n) (hnf : n + 1 ≤ 2 ^ 11) :
   (2 / π) * ∫ t in (((a : ℝ) / den) * (π / 2))..(((b : ℝ) / den) * (π / 2)),
       |L52 d ((sn : ℝ) / sd) t| ^ qVal qt1 ≤
     ((L250 qt1 qt2 d sn sd a b den n).1 : ℝ) / (T : ℝ) ∧
   (2 / π) * ∫ t in (((a : ℝ) / den) * (π / 2))..(((b : ℝ) / den) * (π / 2)),
       |L52 d ((sn : ℝ) / sd) t| ^ qVal qt2 ≤
     ((L250 qt1 qt2 d sn sd a b den n).2 : ℝ) / (T : ℝ) := by
 have hdenr : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
 set s : ℝ := (sn : ℝ) / sd
 have hs_pos : 0 < s := div_pos (Nat.cast_pos.mpr hsn) (Nat.cast_pos.mpr hsd)
 have hr_nn : 0 ≤ L20 s := llt (L24 hs_pos)
 have hr_le : L20 s ≤ 1 := llt (L26 hs_pos)
 set t0 : ℝ := ((a : ℝ) / den) * (π / 2)
 set t1 : ℝ := ((b : ℝ) / den) * (π / 2)
 have ht01 : t0 ≤ t1 := mlR
   (dlR (by exact_mod_cast llt hab) (llt hdenr)) (by positivity)
 have ht1_pi : t1 ≤ π / 2 := by
   have : (b : ℝ) / den ≤ 1 := (div_le_one hdenr).mpr (by exact_mod_cast hb)
   simp only [t1]; nlinarith [pi_pos]
 have ht0_pi : t0 ≤ π / 2 := le_trans ht01 ht1_pi
 obtain ⟨dr', hdr1, hdr2⟩ := L134 d (by positivity) ht0_pi
 obtain ⟨tr', htr1, htr2⟩ := L135 d hs_pos (by positivity) ht01 ht1_pi
 have hpos := L245 hsd hs_milli
 have hm2_d := L228 d a hden
 have hm2_t := L230 d (b_num := b) hsn hsd hden (le_trans (llt hab) hb) hpos.1 hpos.2
 have hM2_le : L131 d t0 + L132 d s t0 t1 ≤
     ((L227 d a den + L229 d sn sd a b den : ℕ) : ℝ) / 100 := by
   simp only [Nat.cast_add, add_div]; linarith
 have hM2_nn : 0 ≤ L131 d t0 + L132 d s t0 t1 := by
   obtain ⟨d2, _, hd2⟩ := hdr2 t0 ⟨le_rfl, ht0_pi⟩
   obtain ⟨t2, _, ht2⟩ := htr2 t0 ⟨le_rfl, ht01⟩
   linarith [abn d2, abn t2]
 have hkf : ∀ t ∈ Icc t0 t1, HasDerivAt (L52 d s) (dr' t + L20 s * tr' t) t := fun t _ => by
   unfold L52; exact (hdr1 t).add ((htr1 t).const_mul (L20 s))
 have hkf' : ∀ t ∈ Icc t0 t1, ∃ d2, HasDerivAt (fun x => dr' x + L20 s * tr' x) d2 t ∧
     |d2| ≤ L131 d t0 + L132 d s t0 t1 := fun t ht => by
   obtain ⟨d2, hd2, hbd⟩ := hdr2 t ⟨ht.1, le_trans ht.2 ht1_pi⟩
   obtain ⟨t2, ht2, hbt⟩ := htr2 t ht
   refine ⟨d2 + L20 s * t2, hd2.add (ht2.const_mul (L20 s)), ?_⟩
   calc |d2 + L20 s * t2| ≤ |d2| + |L20 s * t2| := abA _ _
     _ = |d2| + L20 s * |t2| := by rw [abs_mul, abs_of_nonneg hr_nn]
     _ ≤ L131 d t0 + 1 * L132 d s t0 t1 :=
         add_le_add hbd (mul_le_mul hr_le hbt (abn _) zero_le_one)
     _ = L131 d t0 + L132 d s t0 t1 := by ring
 have heps := L232 hM2_le (llt hab) hden hn1
 have hsr := L234 (fun i =>
   let u := L225 d sn sd (a * n + i * (b - a)) (den * n) +
     L231 (L227 d a den + L229 d sn sd a b den) a b den n
   let w := if i = 0 ∨ i = n then 1 else 2
   (w * L176 qt1 u, w * L176 qt2 u)) 11 0 (n + 1) hnf
 unfold L250; dsimp only
 rw [hsr.1, hsr.2]
 exact ⟨L235 qt1 hab hden hn1 hnf hM2_nn hkf hkf' heps
          (L225 d sn sd) (fun num d0 hd0 => L226 d num hsn hsd hd0),
        L235 qt2 hab hden hn1 hnf hM2_nn hkf hkf' heps
          (L225 d sn sd) (fun num d0 hd0 => L226 d num hsn hsd hd0)⟩
def L252 (qt : QTag) (pn pd sc_n sc_d d : ℕ) : Bool :=
 L237 (L241 (L246 qt d) d sc_n sc_d) pn pd d
lemma L253 (qt : QTag) {pn pd sc_n sc_d d : ℕ}
   (hpd : 0 < pd) (hlt : pd < pn) (hd : d ≤ 50) (hsd : 0 < sc_d) (hsn : sc_n ≤ 2 * sc_d)
   (hq : qVal qt = ((pn : ℝ) / pd) / (((pn : ℝ) / pd) - 1))
   (hchk : L252 qt pn pd sc_n sc_d d = true) :
   L2 (L14 d) ((pn : ℝ) / pd) ≤ (d : ℝ) * ((pn : ℝ) / pd) / 2 + 1 := by
 have hq_pos : 0 < qVal qt := by linarith [L177 qt]
 have hK : L1 (L14 d) (((pn : ℝ) / pd) / (((pn : ℝ) / pd) - 1)) ≤
     (L241 (L246 qt d) d sc_n sc_d : ℝ) / (T : ℝ) := by
   rw [← hq, L62 d hq_pos]
   exact L244 ((L42 d).abs.rpow_const (fun _ => Or.inr (llt hq_pos)))
     hd hsd hsn (fun a b den n hab hb hden hn1 hnf => L247 qt d hab hb hden hn1 hnf)
 exact L238 hpd hlt hK hchk
def L254 (qt1 qt2 : QTag) (an ad ln ld p1n p1d p2n p2d sc_n sc_d d : ℕ) : Bool :=
 let res := L242 (L248 qt1 qt2 d an (2 * (d + 1) * ad) ln ld) d sc_n sc_d
 L237 res.1 p1n p1d d && L237 res.2 p2n p2d d
lemma L255 (qt1 qt2 : QTag) {an ad ln ld p1n p1d p2n p2d sc_n sc_d d : ℕ}
   (han : 0 < an) (had : 0 < ad) (hld : 0 < ld)
   (hp1d : 0 < p1d) (hp1lt : p1d < p1n) (hp2d : 0 < p2d) (hp2lt : p2d < p2n)
   (hd : d ≤ 50) (hsd : 0 < sc_d) (hsn : sc_n ≤ 2 * sc_d)
   (hs_milli : 1000000 * (2 * (d + 1) * ad) ≤ an * T9)
   (hq1 : qVal qt1 = ((p1n : ℝ) / p1d) / (((p1n : ℝ) / p1d) - 1))
   (hq2 : qVal qt2 = ((p2n : ℝ) / p2d) / (((p2n : ℝ) / p2d) - 1))
   (hchk : L254 qt1 qt2 an ad ln ld p1n p1d p2n p2d sc_n sc_d d = true) :
   let s : ℝ := (an : ℝ) / (2 * ((d : ℝ) + 1) * ad)
   L2 (L36 d s ((ln : ℝ) / ld)) ((p1n : ℝ) / p1d) ≤ (d : ℝ) * ((p1n : ℝ) / p1d) / 2 + 1 ∧
   L2 (L36 d s ((ln : ℝ) / ld)) ((p2n : ℝ) / p2d) ≤ (d : ℝ) * ((p2n : ℝ) / p2d) / 2 + 1 := by
 intro s
 have hsd_pos : 0 < 2 * (d + 1) * ad := by positivity
 have hs_eq : s = (an : ℝ) / ((2 * (d + 1) * ad : ℕ) : ℝ) := by simp only [s]; push_cast; ring
 have hs_pos : 0 < s := by rw [hs_eq]; exact div_pos (Nat.cast_pos.mpr han) (Nat.cast_pos.mpr hsd_pos)
 unfold L254 at hchk; dsimp only at hchk
 rw [Bool.and_eq_true] at hchk
 have hde := L243 (L248 qt1 qt2 d an (2 * (d + 1) * ad) ln ld) d sc_n sc_d
 have hq1_pos : 0 < qVal qt1 := by linarith [L177 qt1]
 have hq2_pos : 0 < qVal qt2 := by linarith [L177 qt2]
 have hK1 : L1 (L36 d s ((ln : ℝ) / ld)) (((p1n : ℝ) / p1d) / (((p1n : ℝ) / p1d) - 1)) ≤
     ((L242 (L248 qt1 qt2 d an (2 * (d + 1) * ad) ln ld) d sc_n sc_d).1 : ℝ) / (T : ℝ) := by
   rw [← hq1, L63 d hs_pos _ hq1_pos, hs_eq, hde.1]
   exact L244 ((L53 d (by rwa [← hs_eq]) _).abs.rpow_const
       (fun _ => Or.inr (llt hq1_pos))) hd hsd hsn
     (fun a b den n hab hb hden hn1 hnf =>
       (L249 qt1 qt2 d han hsd_pos hld hs_milli hab hb hden hn1 hnf).1)
 have hK2 : L1 (L36 d s ((ln : ℝ) / ld)) (((p2n : ℝ) / p2d) / (((p2n : ℝ) / p2d) - 1)) ≤
     ((L242 (L248 qt1 qt2 d an (2 * (d + 1) * ad) ln ld) d sc_n sc_d).2 : ℝ) / (T : ℝ) := by
   rw [← hq2, L63 d hs_pos _ hq2_pos, hs_eq, hde.2]
   exact L244 ((L53 d (by rwa [← hs_eq]) _).abs.rpow_const
       (fun _ => Or.inr (llt hq2_pos))) hd hsd hsn
     (fun a b den n hab hb hden hn1 hnf =>
       (L249 qt1 qt2 d han hsd_pos hld hs_milli hab hb hden hn1 hnf).2)
 exact ⟨L238 hp1d hp1lt hK1 hchk.1, L238 hp2d hp2lt hK2 hchk.2⟩
def L256 (qt1 qt2 : QTag) (an ad p1n p1d p2n p2d sc_n sc_d d : ℕ) : Bool :=
 let res := L242 (L250 qt1 qt2 d an (2 * d * ad)) d sc_n sc_d
 L237 res.1 p1n p1d d && L237 res.2 p2n p2d d
lemma L257 (qt1 qt2 : QTag) {an ad p1n p1d p2n p2d sc_n sc_d d : ℕ}
   (han : 0 < an) (had : 0 < ad) (hd1 : 1 ≤ d)
   (hp1d : 0 < p1d) (hp1lt : p1d < p1n) (hp2d : 0 < p2d) (hp2lt : p2d < p2n)
   (hd : d ≤ 50) (hsd : 0 < sc_d) (hsn : sc_n ≤ 2 * sc_d)
   (hs_milli : 1000000 * (2 * d * ad) ≤ an * T9)
   (hq1 : qVal qt1 = ((p1n : ℝ) / p1d) / (((p1n : ℝ) / p1d) - 1))
   (hq2 : qVal qt2 = ((p2n : ℝ) / p2d) / (((p2n : ℝ) / p2d) - 1))
   (hchk : L256 qt1 qt2 an ad p1n p1d p2n p2d sc_n sc_d d = true) :
   let s : ℝ := (an : ℝ) / (2 * (d : ℝ) * ad)
   L2 (Kone d s) ((p1n : ℝ) / p1d) ≤ (d : ℝ) * ((p1n : ℝ) / p1d) / 2 + 1 ∧
   L2 (Kone d s) ((p2n : ℝ) / p2d) ≤ (d : ℝ) * ((p2n : ℝ) / p2d) / 2 + 1 := by
 intro s
 have hsd_pos : 0 < 2 * d * ad := by positivity
 have hs_eq : s = (an : ℝ) / ((2 * d * ad : ℕ) : ℝ) := by simp only [s]; push_cast; ring
 have hs_pos : 0 < s := by rw [hs_eq]; exact div_pos (Nat.cast_pos.mpr han) (Nat.cast_pos.mpr hsd_pos)
 unfold L256 at hchk; dsimp only at hchk
 rw [Bool.and_eq_true] at hchk
 have hde := L243 (L250 qt1 qt2 d an (2 * d * ad)) d sc_n sc_d
 have hq1_pos : 0 < qVal qt1 := by linarith [L177 qt1]
 have hq2_pos : 0 < qVal qt2 := by linarith [L177 qt2]
 have hK1 : L1 (Kone d s) (((p1n : ℝ) / p1d) / (((p1n : ℝ) / p1d) - 1)) ≤
     ((L242 (L250 qt1 qt2 d an (2 * d * ad)) d sc_n sc_d).1 : ℝ) / (T : ℝ) := by
   rw [← hq1, L64 d hs_pos hq1_pos, hs_eq, hde.1]
   exact L244 ((L54 d (by rwa [← hs_eq])).abs.rpow_const
       (fun _ => Or.inr (llt hq1_pos))) hd hsd hsn
     (fun a b den n hab hb hden hn1 hnf =>
       (L251 qt1 qt2 d han hsd_pos hs_milli hab hb hden hn1 hnf).1)
 have hK2 : L1 (Kone d s) (((p2n : ℝ) / p2d) / (((p2n : ℝ) / p2d) - 1)) ≤
     ((L242 (L250 qt1 qt2 d an (2 * d * ad)) d sc_n sc_d).2 : ℝ) / (T : ℝ) := by
   rw [← hq2, L64 d hs_pos hq2_pos, hs_eq, hde.2]
   exact L244 ((L54 d (by rwa [← hs_eq])).abs.rpow_const
       (fun _ => Or.inr (llt hq2_pos))) hd hsd hsn
     (fun a b den n hab hb hden hn1 hnf =>
       (L251 qt1 qt2 d han hsd_pos hs_milli hab hb hden hn1 hnf).2)
 exact ⟨L238 hp1d hp1lt hK1 hchk.1, L238 hp2d hp2lt hK2 hchk.2⟩
lemma L258 : 2 / π ≤ 2 * (T9 : ℝ) / (L147 : ℝ) := by
 have hT9r : (0 : ℝ) < (T9 : ℝ) := L148
 have hlo_pos : (0 : ℝ) < (L147 : ℝ) / (T9 : ℝ) := by unfold L147 T9; norm_num
 have h1 := odl hlo_pos (llt L149)
 have h2 : (1 : ℝ) / ((L147 : ℝ) / (T9 : ℝ)) = (T9 : ℝ) / (L147 : ℝ) := by
   field_simp [ngt hT9r]
 rw [h2] at h1
 have h3 := mlL h1 (by norm_num : (0 : ℝ) ≤ 2)
 have hL : 2 / π = 2 * (1 / π) := by ring
 have hR : 2 * (T9 : ℝ) / (L147 : ℝ) = 2 * ((T9 : ℝ) / (L147 : ℝ)) := by ring
 linarith
lemma L259 {d : ℕ} {a lam t : ℝ} (ha : 0 < a)
   (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
   let N : ℝ := (d : ℝ) + 1
   let s : ℝ := a / (2 * N)
   |L51 d s lam t - N * gMix a lam (N * t)| ≤
     (1 - lam) * (t / 5) + lam * ((17 / 25 : ℝ) * s) := by
 intro N s
 rcases eq_or_lt_of_le ht0 with rfl | ht_pos
 · have hNpos : 0 < N := by positivity
   have hspos : 0 < s := by positivity
   have hK0 : L51 d s lam 0 = N + lam / s := by
     unfold L51 L47
     rw [L43]
     simp only [cos_zero, sin_zero, mul_zero, mul_one, sub_zero, ne_eq,
       OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
     have hne : s ≠ 0 := ngt hspos
     field_simp [hne]; ring
   have hg0 : N * gMix a lam (N * 0) = N + lam / s := by
     unfold gMix gOne L80
     simp only [mul_zero, ↓reduceIte, cos_zero, ne_eq, OfNat.ofNat_ne_zero,
       not_false_eq_true, zero_pow, add_zero, mul_one]
     simp only [s]; field_simp [ngt ha, ngt hNpos]; ring
   rw [hK0, hg0, sub_self, abs_zero]
   positivity
 · exact L86 ha hlam0 hlam1 ht_pos ht1
lemma L260 {d : ℕ} (hd : 1 ≤ d) {a t : ℝ} (ha : 0 < a)
   (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
   let s : ℝ := a / (2 * (d : ℝ))
   |L52 d s t - (d : ℝ) * gOne a ((d : ℝ) * t)| ≤ (37 / 50 : ℝ) * s := by
 intro s
 rcases eq_or_lt_of_le ht0 with rfl | ht_pos
 · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
   have hspos : 0 < s := by positivity
   have hc1 : 1 < L19 s := L22 hspos
   have hcsq : L19 s ^ 2 = 1 + s ^ 2 := L21 s
   have hK0 : L52 d s 0 = (d : ℝ) + L19 s / s := by
     unfold L52 L47 L20
     rw [L43]
     simp only [cos_zero, sin_zero, mul_zero, mul_one, sub_zero, ne_eq,
       OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
     field_simp [ngt hspos]; ring
   have hg0 : (d : ℝ) * gOne a ((d : ℝ) * 0) = (d : ℝ) + 1 / s := by
     unfold gOne L80
     simp only [mul_zero, ↓reduceIte, cos_zero, ne_eq, OfNat.ofNat_ne_zero,
       not_false_eq_true, zero_pow, add_zero, mul_one]
     simp only [s]; field_simp [ngt ha, ngt hdpos]
   rw [hK0, hg0]
   have hsub : ((d : ℝ) + L19 s / s) - ((d : ℝ) + 1 / s) = (L19 s - 1) / s := by ring
   rw [hsub, abs_of_nonneg (div_nonneg (by linarith) (llt hspos)), div_le_iff₀ hspos]
   nlinarith
 · exact L87 hd ha ht_pos ht1
lemma L261 {M q m_lo u1 u2 : ℝ}
   (hM : 0 < M) (hq1 : 1 < q) (_hq2 : q < 2) (hmlo : 0 < m_lo)
   (hm : m_lo ≤ M ^ (q - 1))
   (h1 : (1 / (2 * (q - 1)) + 1 / (2 * M)) ^ (q / 2) ≤ u1)
   (h2 : (1 / (q - 1)) ^ (1 - q / 2) ≤ u2) :
   L90 M q ≤ (2 * (T9 : ℝ) / (L147 : ℝ)) * (1 / m_lo) * (u1 * u2) := by
 have hfac1 : M ^ (1 - q) / (2 * (q - 1)) + 1 / (2 * M ^ q) =
     M ^ (1 - q) * (1 / (2 * (q - 1)) + 1 / (2 * M)) := by
   have hMp : M ^ (1 - q) * (1 / M) = 1 / M ^ q := by
     rw [one_div, ← rpow_neg_one M, ← rpow_add hM, one_div, ← rpow_neg (llt hM)]
     congr 1; ring
   calc M ^ (1 - q) / (2 * (q - 1)) + 1 / (2 * M ^ q)
       = M ^ (1 - q) * (1 / (2 * (q - 1))) + (1 / 2) * (1 / M ^ q) := by ring
     _ = M ^ (1 - q) * (1 / (2 * (q - 1))) + (1 / 2) * (M ^ (1 - q) * (1 / M)) := by rw [hMp]
     _ = _ := by ring
 have hfac2 : M ^ (1 - q) / (q - 1) = M ^ (1 - q) * (1 / (q - 1)) := by ring
 have hM1q_nn : 0 ≤ M ^ (1 - q) := rpn (llt hM) _
 have hA_nn : 0 ≤ 1 / (2 * (q - 1)) + 1 / (2 * M) := by
   have : 0 < q - 1 := by linarith
   positivity
 have hB_nn : 0 ≤ 1 / (q - 1) := by
   have : 0 < q - 1 := by linarith
   positivity
 have hprod_eq : (M ^ (1 - q) / (2 * (q - 1)) + 1 / (2 * M ^ q)) ^ (q / 2) *
     (M ^ (1 - q) / (q - 1)) ^ (1 - q / 2) =
     (1 / M ^ (q - 1)) * ((1 / (2 * (q - 1)) + 1 / (2 * M)) ^ (q / 2) * (1 / (q - 1)) ^ (1 - q / 2)) := by
   rw [hfac1, hfac2, mul_rpow hM1q_nn hA_nn, mul_rpow hM1q_nn hB_nn]
   have hMp : (M ^ (1 - q)) ^ (q / 2) * (M ^ (1 - q)) ^ (1 - q / 2) = 1 / M ^ (q - 1) := by
     rw [← rpow_add (rpow_pos_of_pos hM _), show q / 2 + (1 - q / 2) = 1 by ring,
       rpow_one, show (1 : ℝ) - q = -(q - 1) by ring, rpow_neg (llt hM), one_div]
   calc (M ^ (1 - q)) ^ (q / 2) * (1 / (2 * (q - 1)) + 1 / (2 * M)) ^ (q / 2) *
         ((M ^ (1 - q)) ^ (1 - q / 2) * (1 / (q - 1)) ^ (1 - q / 2))
       = ((M ^ (1 - q)) ^ (q / 2) * (M ^ (1 - q)) ^ (1 - q / 2)) *
         ((1 / (2 * (q - 1)) + 1 / (2 * M)) ^ (q / 2) * (1 / (q - 1)) ^ (1 - q / 2)) := by ring
     _ = _ := by rw [hMp]
 unfold L90
 rw [hprod_eq, ← mul_assoc]
 have hinv_m : 1 / M ^ (q - 1) ≤ 1 / m_lo := odl hmlo hm
 have hu_prod : (1 / (2 * (q - 1)) + 1 / (2 * M)) ^ (q / 2) * (1 / (q - 1)) ^ (1 - q / 2) ≤ u1 * u2 :=
   mul_le_mul h1 h2 (rpn hB_nn _) (le_trans (rpn hA_nn _) h1)
 have hleft : (2 / π) * (1 / M ^ (q - 1)) ≤ (2 * (T9 : ℝ) / (L147 : ℝ)) * (1 / m_lo) :=
   mul_le_mul L258 hinv_m (by positivity) (by unfold T9 L147; positivity)
 exact mul_le_mul hleft hu_prod (mul_nonneg (rpn hA_nn _) (rpn hB_nn _))
   (by unfold T9 L147; positivity)
lemma L262 {M a q N0 N u_fac m_lo n_lo : ℝ}
   (hM : 0 < M) (ha : 0 < a) (hN0 : 0 < N0) (hN0N : N0 ≤ N) (hq1 : 1 < q)
   (hmlo : 0 < m_lo) (hnlo : 0 < n_lo)
   (huf : ((18 / 25 : ℝ) * a) ^ q ≤ u_fac)
   (hm : m_lo ≤ M ^ (2 * q - 1)) (hn : n_lo ≤ N0 ^ (2 * q - 1)) :
   L105 M a q N ≤ (2 * (T9 : ℝ) / (L147 : ℝ)) * u_fac *
     (1 / ((2 * q - 1) * m_lo) + ((L146 : ℝ) / (T9 : ℝ) - 1) / n_lo) := by
 have hN : 0 < N := lt_of_lt_of_le hN0 hN0N
 have h2q1 : 0 < 2 * q - 1 := by linarith
 have hfac_eq : (a / 2) ^ q * (6 / 5 : ℝ) ^ (2 * q) = ((18 / 25 : ℝ) * a) ^ q := by
   have h65 : (6 / 5 : ℝ) ^ (2 * q) = ((36 / 25 : ℝ)) ^ q := by
     rw [show (36 / 25 : ℝ) = (6 / 5 : ℝ) ^ (2 : ℕ) by norm_num, ← rpow_natCast,
       ← rpow_mul (by norm_num)]
     congr 1
   rw [h65, ← mul_rpow (by positivity) (by norm_num)]; congr 1; ring
 have hM_le : M ^ (1 - 2 * q) / (2 * q - 1) ≤ 1 / ((2 * q - 1) * m_lo) := by
   rw [show (1 : ℝ) - 2 * q = -(2 * q - 1) by ring, rpow_neg (llt hM),
     inv_eq_one_div, div_div, mul_comm]
   exact odl (mul_pos h2q1 hmlo) (mlL hm (llt h2q1))
 have hN_pow : n_lo ≤ N ^ (2 * q - 1) :=
   le_trans hn (rpl (llt hN0) hN0N (llt h2q1))
 have hN_le : (π / 2 - 1) * N ^ (1 - 2 * q) ≤ ((L146 : ℝ) / (T9 : ℝ) - 1) / n_lo := by
   rw [show (1 : ℝ) - 2 * q = -(2 * q - 1) by ring, rpow_neg (llt hN),
     inv_eq_one_div, show ((L146 : ℝ) / (T9 : ℝ) - 1) / n_lo =
       ((L146 : ℝ) / (T9 : ℝ) - 1) * (1 / n_lo) by ring]
   have hpi_ge : (0 : ℝ) ≤ π / 2 - 1 := by linarith [pi_gt_three]
   have hpi_le : π / 2 - 1 ≤ (L146 : ℝ) / (T9 : ℝ) - 1 := by linarith [L150]
   exact mul_le_mul hpi_le (odl hnlo hN_pow) (by positivity) (le_trans hpi_ge hpi_le)
 unfold L105
 rw [mul_assoc (2 / π), hfac_eq]
 have hleft : (2 / π) * ((18 / 25 : ℝ) * a) ^ q ≤ (2 * (T9 : ℝ) / (L147 : ℝ)) * u_fac :=
   mul_le_mul L258 huf (rpn (by positivity) _) (by unfold T9 L147; positivity)
 have hsum_nn : 0 ≤ M ^ (1 - 2 * q) / (2 * q - 1) + (π / 2 - 1) * N ^ (1 - 2 * q) := by
   have : (0 : ℝ) ≤ π / 2 - 1 := by linarith [pi_gt_three]
   positivity
 exact mul_le_mul hleft (add_le_add hM_le hN_le) hsum_nn
   (mul_nonneg (by unfold T9 L147; positivity) (le_trans (rpn (by positivity) _) huf))
lemma L263 {d : ℕ} {M a lam q us uk U_tail : ℝ}
   (hM : 0 < M) (ha : 0 < a) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
   (hMN : M / ((d : ℝ) + 1) ≤ 1) (hq1 : 1 < q) (hq2 : q < 2)
   (hus : L90 M q ^ (1 / q) ≤ us)
   (huk : L105 M a q ((d : ℝ) + 1) ^ (1 / q) ≤ uk)
   (hU : ((1 - lam) * us + lam * uk) ^ q ≤ U_tail) :
   let N : ℝ := (d : ℝ) + 1
   let s : ℝ := a / (2 * N)
   (2 / π) * ∫ t in (M / N)..(π / 2), |L51 d s lam t| ^ q ≤
     N ^ (q - 1) * U_tail := by
 intro N s
 have hN : 0 < N := by positivity
 have hs : 0 < s := by positivity
 have hq0 : 0 < q := by linarith
 have h1q : 0 < 1 / q := div_pos one_pos hq0
 have hMNpi : M / N ≤ π / 2 := le_trans hMN (by linarith [pi_gt_three])
 have hK1N_cont : Continuous (L50 d s) := by
   unfold L50; exact (L42 d).add (L48 d hs)
 have hmink := L88 (llt hq1) hMNpi
   (f := fun t => (1 - lam) * Dreal d t) (g := fun t => lam * L50 d s t)
   (continuous_const.mul (L42 d)) (continuous_const.mul hK1N_cont)
 have hmix_eq : (fun t => |L51 d s lam t| ^ q) =
     (fun t => |(1 - lam) * Dreal d t + lam * L50 d s t| ^ q) := by
   ext t; rw [L58]
 have hD_int : ∫ t in (M / N)..(π / 2), |(1 - lam) * Dreal d t| ^ q =
     (1 - lam) ^ q * ∫ t in (M / N)..(π / 2), |Dreal d t| ^ q := by
   have : ∀ t, |(1 - lam) * Dreal d t| ^ q = (1 - lam) ^ q * |Dreal d t| ^ q := fun t => by
     rw [abs_mul, abs_of_nonneg (by linarith), mul_rpow (by linarith) (abn _)]
   simp_rw [this, integral_const_mul]
 have hK_int : ∫ t in (M / N)..(π / 2), |lam * L50 d s t| ^ q =
     lam ^ q * ∫ t in (M / N)..(π / 2), |L50 d s t| ^ q := by
   have : ∀ t, |lam * L50 d s t| ^ q = lam ^ q * |L50 d s t| ^ q := fun t => by
     rw [abs_mul, abs_of_nonneg hlam0, mul_rpow hlam0 (abn _)]
   simp_rw [this, integral_const_mul]
 rw [← hmix_eq, hD_int, hK_int] at hmink
 have h2pi_pos : 0 < (2 / π : ℝ) := by positivity
 have hI_nn : 0 ≤ ∫ t in (M / N)..(π / 2), |L51 d s lam t| ^ q :=
   integral_nonneg hMNpi (fun _ _ => rpn (abn _) _)
 have hD_nn : 0 ≤ ∫ t in (M / N)..(π / 2), |Dreal d t| ^ q :=
   integral_nonneg hMNpi (fun _ _ => rpn (abn _) _)
 have hK_nn : 0 ≤ ∫ t in (M / N)..(π / 2), |L50 d s t| ^ q :=
   integral_nonneg hMNpi (fun _ _ => rpn (abn _) _)
 have hD_b := L101 (d := d) hM hMNpi hq1 hq2
 have hK_b := L106 hM ha hN hMN hq1 hK1N_cont fun t ht => by
   have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hM hN) ht.1
   have hst_ne : sin t ≠ 0 := ngt (sin_pos_of_pos_of_lt_pi ht_pos (by linarith [ht.2, pi_pos]))
   exact L78 hs hst_ne
 have h1_le : ((2 / π) * ((1 - lam) ^ q * ∫ t in (M / N)..(π / 2), |Dreal d t| ^ q)) ^ (1 / q) ≤
     N ^ ((q - 1) / q) * ((1 - lam) * us) := by
   have hrew : (2 / π) * ((1 - lam) ^ q * ∫ t in (M / N)..(π / 2), |Dreal d t| ^ q) =
       (1 - lam) ^ q * ((2 / π) * ∫ t in (M / N)..(π / 2), |Dreal d t| ^ q) := by ring
   rw [hrew, mul_rpow (rpn (by linarith) _) (mul_nonneg (llt h2pi_pos) hD_nn),
     ← rpow_mul (by linarith), mul_one_div_cancel (ngt hq0), rpow_one]
   have hsc_nn : 0 ≤ L90 M q := by
     have := le_trans (mul_nonneg (llt h2pi_pos) hD_nn) hD_b
     exact nonneg_of_mul_nonneg_right this (rpow_pos_of_pos hN _)
   have hr := rpl (mul_nonneg (llt h2pi_pos) hD_nn) hD_b (llt h1q)
   rw [mul_rpow (rpn (llt hN) _) hsc_nn, ← rpow_mul (llt hN),
     mul_one_div] at hr
   calc (1 - lam) * ((2 / π) * ∫ t in (M / N)..(π / 2), |Dreal d t| ^ q) ^ (1 / q)
       ≤ (1 - lam) * (N ^ ((q - 1) / q) * L90 M q ^ (1 / q)) :=
         mlL hr (by linarith)
     _ ≤ (1 - lam) * (N ^ ((q - 1) / q) * us) :=
         mlL (mlL hus (rpn (llt hN) _)) (by linarith)
     _ = _ := by ring
 have h2_le : ((2 / π) * (lam ^ q * ∫ t in (M / N)..(π / 2), |L50 d s t| ^ q)) ^ (1 / q) ≤
     N ^ ((q - 1) / q) * (lam * uk) := by
   have hrew : (2 / π) * (lam ^ q * ∫ t in (M / N)..(π / 2), |L50 d s t| ^ q) =
       lam ^ q * ((2 / π) * ∫ t in (M / N)..(π / 2), |L50 d s t| ^ q) := by ring
   rw [hrew, mul_rpow (rpn hlam0 _) (mul_nonneg (llt h2pi_pos) hK_nn),
     ← rpow_mul hlam0, mul_one_div_cancel (ngt hq0), rpow_one]
   have hk_nn : 0 ≤ L105 M a q N := by
     have := le_trans (mul_nonneg (llt h2pi_pos) hK_nn) hK_b
     exact nonneg_of_mul_nonneg_right this (rpow_pos_of_pos hN _)
   have hr := rpl (mul_nonneg (llt h2pi_pos) hK_nn) hK_b (llt h1q)
   rw [mul_rpow (rpn (llt hN) _) hk_nn, ← rpow_mul (llt hN),
     mul_one_div] at hr
   calc lam * ((2 / π) * ∫ t in (M / N)..(π / 2), |L50 d s t| ^ q) ^ (1 / q)
       ≤ lam * (N ^ ((q - 1) / q) * L105 M a q N ^ (1 / q)) :=
         mlL hr hlam0
     _ ≤ lam * (N ^ ((q - 1) / q) * uk) :=
         mlL (mlL huk (rpn (llt hN) _)) hlam0
     _ = _ := by ring
 have hscaled : ((2 / π) * ∫ t in (M / N)..(π / 2), |L51 d s lam t| ^ q) ^ (1 / q) ≤
     N ^ ((q - 1) / q) * ((1 - lam) * us + lam * uk) := by
   rw [mul_rpow (llt h2pi_pos) hI_nn]
   calc (2 / π) ^ (1 / q) * (∫ t in (M / N)..(π / 2), |L51 d s lam t| ^ q) ^ (1 / q)
       ≤ (2 / π) ^ (1 / q) *
           (((1 - lam) ^ q * ∫ t in (M / N)..(π / 2), |Dreal d t| ^ q) ^ (1 / q) +
            (lam ^ q * ∫ t in (M / N)..(π / 2), |L50 d s t| ^ q) ^ (1 / q)) :=
         mlL hmink (rpn (llt h2pi_pos) _)
     _ = ((2 / π) * ((1 - lam) ^ q * ∫ t in (M / N)..(π / 2), |Dreal d t| ^ q)) ^ (1 / q) +
         ((2 / π) * (lam ^ q * ∫ t in (M / N)..(π / 2), |L50 d s t| ^ q)) ^ (1 / q) := by
         rw [mul_add, ← mul_rpow (llt h2pi_pos) (mul_nonneg (rpn (by linarith) _) hD_nn),
           ← mul_rpow (llt h2pi_pos) (mul_nonneg (rpn hlam0 _) hK_nn)]
     _ ≤ N ^ ((q - 1) / q) * ((1 - lam) * us) + N ^ ((q - 1) / q) * (lam * uk) := add_le_add h1_le h2_le
     _ = _ := by ring
 have hqpow := rpl (rpn (mul_nonneg (llt h2pi_pos) hI_nn) _) hscaled (llt hq0)
 rw [← rpow_mul (mul_nonneg (llt h2pi_pos) hI_nn), one_div_mul_cancel (ngt hq0), rpow_one] at hqpow
 have hcomb_nn : 0 ≤ (1 - lam) * us + lam * uk := by
   have hus_nn : 0 ≤ us := le_trans (rpn (by
     have := le_trans (mul_nonneg (llt h2pi_pos) hD_nn) hD_b
     exact nonneg_of_mul_nonneg_right this (rpow_pos_of_pos hN _)) _) hus
   have huk_nn : 0 ≤ uk := le_trans (rpn (by
     have := le_trans (mul_nonneg (llt h2pi_pos) hK_nn) hK_b
     exact nonneg_of_mul_nonneg_right this (rpow_pos_of_pos hN _)) _) huk
   nlinarith
 rw [mul_rpow (rpn (llt hN) _) hcomb_nn, ← rpow_mul (llt hN),
   div_mul_cancel₀ _ (ngt hq0)] at hqpow
 exact le_trans hqpow (mlL hU (rpn (llt hN) _))
lemma L264 {N M0 M1 q E E0 Ig ug ul U : ℝ}
   (hN : 0 < N) (hM0 : 0 ≤ M0) (hM01 : M0 ≤ M1) (hq : 1 ≤ q)
   (hE : 0 ≤ E) (hEN : E / N ≤ E0)
   {K g : ℝ → ℝ} (hK : Continuous K) (hg : Continuous g)
   (hdiff : ∀ t ∈ Icc (M0 / N) (M1 / N), |K t - N * g (N * t)| ≤ E)
   (hIg : (2 / π) * ∫ x in M0..M1, |g x| ^ q ≤ Ig)
   (hug : Ig ^ (1 / q) ≤ ug)
   (hul : ((2 * (T9 : ℝ) / (L147 : ℝ)) * (M1 - M0)) ^ (1 / q) ≤ ul)
   (hU : (ug + E0 * ul) ^ q ≤ U) :
   (2 / π) * ∫ t in (M0 / N)..(M1 / N), |K t| ^ q ≤ N ^ (q - 1) * U := by
 have hq0 : 0 < q := by linarith
 have hbase := L107 hN hM0 hM01 hq hE hK hg hdiff hIg
 have hIg_nn : 0 ≤ Ig := le_trans (mul_nonneg (by positivity)
   (integral_nonneg hM01 (fun _ _ => rpn (abn _) _))) hIg
 have hlen_le : ((2 / π) * (M1 - M0)) ^ (1 / q) ≤ ul :=
   le_trans (rpl (by positivity)
     (mlR L258 (by linarith)) (by positivity)) hul
 have hinner_nn : 0 ≤ Ig ^ (1 / q) + (E / N) * ((2 / π) * (M1 - M0)) ^ (1 / q) := by positivity
 have hinner_le : Ig ^ (1 / q) + (E / N) * ((2 / π) * (M1 - M0)) ^ (1 / q) ≤ ug + E0 * ul :=
   add_le_add hug (mul_le_mul hEN hlen_le (by positivity) (le_trans (by positivity) hEN))
 exact le_trans hbase (mlL
   (le_trans (rpl hinner_nn hinner_le (llt hq0)) hU) (rpn (llt hN) _))
lemma L265 {f : ℝ → ℝ} (hf : Continuous f)
   {N M1 M2 M3 M4 C1 C2 C3 C4 Ct : ℝ}
   (h1 : (2 / π) * ∫ t in (0 : ℝ)..(M1 / N), f t ≤ C1)
   (h2 : (2 / π) * ∫ t in (M1 / N)..(M2 / N), f t ≤ C2)
   (h3 : (2 / π) * ∫ t in (M2 / N)..(M3 / N), f t ≤ C3)
   (h4 : (2 / π) * ∫ t in (M3 / N)..(M4 / N), f t ≤ C4)
   (ht : (2 / π) * ∫ t in (M4 / N)..(π / 2), f t ≤ Ct) :
   (2 / π) * ∫ t in (0 : ℝ)..(π / 2), f t ≤ C1 + C2 + C3 + C4 + Ct := by
 have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
 have hsp : ∀ a b c : ℝ, (2 / π) * (∫ t in a..c, f t) =
     (2 / π) * (∫ t in a..b, f t) + (2 / π) * (∫ t in b..c, f t) := fun a b c => by
   rw [← mul_add, integral_add_adjacent_intervals (hint a b) (hint b c)]
 rw [hsp 0 (M4 / N) (π / 2), hsp 0 (M3 / N) (M4 / N),
     hsp 0 (M2 / N) (M3 / N), hsp 0 (M1 / N) (M2 / N)]
 linarith
lemma L266 {K : ℝ → ℂ} {p N C : ℝ} (hp : 1 < p) (hN : 0 < N) (hC : 0 ≤ C)
   (hK : L1 K (p / (p - 1)) ≤ N ^ (p / (p - 1) - 1) * C) :
   L2 K p ≤ N * C ^ (p - 1) := by
 have hp1 : 0 < p - 1 := by linarith
 have hK_nn : 0 ≤ L1 K (p / (p - 1)) := by
   unfold L1; exact L3 (fun _ _ => rpn (norm_nonneg _) _)
 have hexp : (p / (p - 1) - 1) * (p - 1) = 1 := by field_simp [ngt hp1]; ring
 unfold L2
 calc L1 K (p / (p - 1)) ^ (p - 1)
     ≤ (N ^ (p / (p - 1) - 1) * C) ^ (p - 1) := rpl hK_nn hK (llt hp1)
   _ = (N ^ (p / (p - 1) - 1)) ^ (p - 1) * C ^ (p - 1) :=
       mul_rpow (rpn (llt hN) _) hC
   _ = N * C ^ (p - 1) := by rw [← rpow_mul (llt hN), hexp, rpow_one]
lemma L267 {p C : ℝ} {D0 d : ℕ} (hp2 : 2 < p) (hd : D0 ≤ d)
   (hC : C ^ (p - 1) ≤ ((D0 : ℝ) * p / 2 + 1) / ((D0 : ℝ) + 1)) :
   ((d : ℝ) + 1) * C ^ (p - 1) ≤ (d : ℝ) * p / 2 + 1 := by
 have hD0p : (0 : ℝ) < (D0 : ℝ) + 1 := by positivity
 have hdr : (D0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
 have h1 : ((D0 : ℝ) + 1) * C ^ (p - 1) ≤ (D0 : ℝ) * p / 2 + 1 := (le_div_iff₀' hD0p).mp hC
 have h2 : ((d : ℝ) + 1) * ((D0 : ℝ) * p / 2 + 1) ≤ ((D0 : ℝ) + 1) * ((d : ℝ) * p / 2 + 1) := by nlinarith
 nlinarith
lemma L268 (qt : QTag) {an ad ln ld A B n epsT Sval : ℕ}
   {N0 ug ul U : ℝ} (han : 0 < an) (had : 0 < ad) (hln : ln ≤ ld) (hld : 0 < ld)
   (hAB : A < B) (hB100 : B ≤ 100) (hn1 : 1 ≤ n) (hnf : n + 1 ≤ 2 ^ 12)
   (hN0_pos : 0 < N0) (hBN0 : (B : ℝ) / N0 ≤ 1)
   (hS : L207 qt an ad ln ld A B n epsT = Sval)
   (heps : L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) (A : ℝ) *
     (((B : ℝ) - (A : ℝ)) / (n : ℝ)) ^ 2 / 8 ≤ (epsT : ℝ) / (T : ℝ))
   (hug : (((T9 : ℝ) * (((B - A : ℕ) : ℝ)) * (Sval : ℝ)) / ((L147 : ℝ) * (n : ℝ) * (T : ℝ))) ^ (1 / qVal qt) ≤ ug)
   (hul : ((2 * (T9 : ℝ) / (L147 : ℝ)) * ((B : ℝ) - (A : ℝ))) ^ (1 / qVal qt) ≤ ul)
   (hU : (ug + (((1 - (ln : ℝ) / ld) * ((B : ℝ) / 5) + ((ln : ℝ) / ld) * ((17 / 50 : ℝ) * ((an : ℝ) / ad))) / N0 ^ 2) * ul) ^ qVal qt ≤ U) :
   ∀ d : ℕ, N0 ≤ (d : ℝ) + 1 →
     (2 / π) * ∫ t in ((A : ℝ) / ((d : ℝ) + 1))..((B : ℝ) / ((d : ℝ) + 1)),
         |L51 d (((an : ℝ) / ad) / (2 * ((d : ℝ) + 1))) ((ln : ℝ) / ld) t| ^ qVal qt ≤
       ((d : ℝ) + 1) ^ (qVal qt - 1) * U := by
 intro d hNd
 set N : ℝ := (d : ℝ) + 1
 set a : ℝ := (an : ℝ) / ad
 set lam : ℝ := (ln : ℝ) / ld
 have hN : 0 < N := lt_of_lt_of_le hN0_pos hNd
 have ha : 0 < a := div_pos (Nat.cast_pos.mpr han) (Nat.cast_pos.mpr had)
 have hlam0 : 0 ≤ lam := by positivity
 have hlam1 : lam ≤ 1 := by rw [div_le_one (Nat.cast_pos.mpr hld)]; exact_mod_cast hln
 have hBN : (B : ℝ) / N ≤ 1 := le_trans (dlL (Nat.cast_nonneg B) hN0_pos hNd) hBN0
 have hIg := L208 qt han had hln hld hAB hB100 hn1 hnf heps
 rw [hS] at hIg
 set E : ℝ := (1 - lam) * (((B : ℝ) / N) / 5) + lam * ((17 / 25 : ℝ) * (a / (2 * N)))
 have hE_nn : 0 ≤ E := by
   have : 0 ≤ 1 - lam := by linarith
   positivity
 have hEN : E / N ≤ ((1 - lam) * ((B : ℝ) / 5) + lam * ((17 / 50 : ℝ) * a)) / N0 ^ 2 := by
   have hrew : E / N = ((1 - lam) * ((B : ℝ) / 5) + lam * ((17 / 50 : ℝ) * a)) / N ^ 2 := by
     simp only [E]; field_simp [ngt hN]; ring
   rw [hrew]
   have hnum_nn : 0 ≤ (1 - lam) * ((B : ℝ) / 5) + lam * ((17 / 50 : ℝ) * a) := by
     have : 0 ≤ 1 - lam := by linarith
     positivity
   exact dlL hnum_nn (sq_pos_of_pos hN0_pos) (pow_le_pow_left₀ (llt hN0_pos) hNd 2)
 exact L264 hN (Nat.cast_nonneg A) (by exact_mod_cast llt hAB)
   (L177 qt) hE_nn hEN (L53 d (by positivity) lam) (L83 ha lam)
   (fun t ht => by
     have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
     have ht1 : t ≤ 1 := le_trans ht.2 hBN
     have hb := L259 (d := d) ha hlam0 hlam1 ht0 ht1
     refine le_trans hb ?_
     have : (1 - lam) * (t / 5) ≤ (1 - lam) * (((B : ℝ) / N) / 5) :=
       mlL (dlR ht.2 (by norm_num)) (by linarith)
     simp only [E]; linarith)
   hIg hug hul hU
lemma L269 (qt : QTag) {an ad A B n epsT Sval : ℕ}
   (han : 0 < an) (had : 0 < ad) (hAB : A < B) (hB100 : B ≤ 100)
   (hn1 : 1 ≤ n) (hnf : n + 1 ≤ 2 ^ 12)
   (hS : L207 qt an ad 1 1 A B n epsT = Sval)
   (heps : L127 ((an : ℝ) / ad) 1 (A : ℝ) * (((B : ℝ) - (A : ℝ)) / (n : ℝ)) ^ 2 / 8 ≤ (epsT : ℝ) / (T : ℝ)) :
   (2 / π) * ∫ x in (A : ℝ)..(B : ℝ), |gOne ((an : ℝ) / ad) x| ^ qVal qt ≤
     ((T9 : ℝ) * (((B - A : ℕ) : ℝ)) * (Sval : ℝ)) / ((L147 : ℝ) * (n : ℝ) * (T : ℝ)) := by
 have heps' : L127 ((an : ℝ) / ad) ((1 : ℕ) / (1 : ℕ)) (A : ℝ) *
     (((B : ℝ) - (A : ℝ)) / (n : ℝ)) ^ 2 / 8 ≤ (epsT : ℝ) / (T : ℝ) := by simpa using heps
 have h := L208 qt han had le_rfl one_pos hAB hB100 hn1 hnf heps'
 rw [hS] at h
 have hgeq : ∀ x, gMix ((an : ℝ) / ad) ((1 : ℕ) / (1 : ℕ)) x = gOne ((an : ℝ) / ad) x := fun x => by
   unfold gMix; norm_num
 simpa only [hgeq] using h
lemma L270 {a : ℝ} {A B : ℕ} {q Ig d0 ug ul U : ℝ}
   (ha : 0 < a) (hAB : A ≤ B) (hq : 1 ≤ q) (hd0 : 1 ≤ d0) (hBd0 : (B : ℝ) / d0 ≤ 1)
   (hIg : (2 / π) * ∫ x in (A : ℝ)..(B : ℝ), |gOne a x| ^ q ≤ Ig)
   (hug : Ig ^ (1 / q) ≤ ug)
   (hul : ((2 * (T9 : ℝ) / (L147 : ℝ)) * ((B : ℝ) - (A : ℝ))) ^ (1 / q) ≤ ul)
   (hU : (ug + ((37 / 100 : ℝ) * a / d0 ^ 2) * ul) ^ q ≤ U) :
   ∀ d : ℕ, d0 ≤ (d : ℝ) →
     (2 / π) * ∫ t in ((A : ℝ) / (d : ℝ))..((B : ℝ) / (d : ℝ)),
         |L52 d (a / (2 * (d : ℝ))) t| ^ q ≤ (d : ℝ) ^ (q - 1) * U := by
 intro d hdd
 have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
 have hd1 : 1 ≤ d := by
   have : (1 : ℝ) ≤ (d : ℝ) := by linarith
   exact_mod_cast this
 have hBd : (B : ℝ) / (d : ℝ) ≤ 1 := le_trans (dlL (Nat.cast_nonneg B) (by linarith) hdd) hBd0
 set E : ℝ := (37 / 50 : ℝ) * (a / (2 * (d : ℝ)))
 have hEN : E / (d : ℝ) ≤ (37 / 100 : ℝ) * a / d0 ^ 2 := by
   have hrew : E / (d : ℝ) = (37 / 100 : ℝ) * a / (d : ℝ) ^ 2 := by simp only [E]; field_simp [ngt hd_pos]; ring
   rw [hrew]
   exact dlL (by positivity) (by positivity) (pow_le_pow_left₀ (by linarith) hdd 2)
 exact L264 hd_pos (Nat.cast_nonneg A) (by exact_mod_cast hAB) hq (by positivity) hEN
   (L54 d (by positivity)) (L82 ha)
   (fun t ht => L260 hd1 ha (le_trans (by positivity) ht.1) (le_trans ht.2 hBd))
   hIg hug hul hU
lemma L271 (x : ℝ) : gMix ((1 : ℕ) / (1 : ℕ)) ((0 : ℕ) / (1 : ℕ)) x = L80 x := by
 unfold gMix; norm_num
lemma L272 (qt : QTag) {an ad ln ld pn pd qn qd D0 M1 M2 M3 M4 : ℕ}
   {n1 n2 n3 n4 e1 e2 e3 e4 S1 S2 S3 S4 : ℕ}
   {ug1 ul1 U1 ug2 ul2 U2 ug3 ul3 U3 ug4 ul4 U4 m_lo u1 u2 uf m1 n1_lo us uk Ut : ℝ}
   (han : 0 < an) (had : 0 < ad) (hln : ln ≤ ld) (hld : 0 < ld)
   (hpd : 0 < pd) (hp2 : 2 * pd < pn) (hqd : 0 < qd) (hqn : qd < qn) (hq2 : qn < 2 * qd)
   (hqt : qVal qt = (qn : ℝ) / qd)
   (hpq : ((pn : ℝ) / pd) / (((pn : ℝ) / pd) - 1) = (qn : ℝ) / qd)
   (hM01 : 0 < M1) (hM12 : M1 < M2) (hM23 : M2 < M3) (hM34 : M3 < M4) (hM4_100 : M4 ≤ 100)
   (hM4N0 : (M4 : ℝ) / ((D0 : ℝ) + 1) ≤ 1)
   (hn1 : 1 ≤ n1) (hn1f : n1 + 1 ≤ 2 ^ 12) (hn2 : 1 ≤ n2) (hn2f : n2 + 1 ≤ 2 ^ 12)
   (hn3 : 1 ≤ n3) (hn3f : n3 + 1 ≤ 2 ^ 12) (hn4 : 1 ≤ n4) (hn4f : n4 + 1 ≤ 2 ^ 12)
   (hS1 : L207 qt an ad ln ld 0 M1 n1 e1 = S1)
   (hS2 : L207 qt an ad ln ld M1 M2 n2 e2 = S2)
   (hS3 : L207 qt an ad ln ld M2 M3 n3 e3 = S3)
   (hS4 : L207 qt an ad ln ld M3 M4 n4 e4 = S4)
   (he1 : L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) ((0 : ℕ) : ℝ) * (((M1 : ℝ) - ((0 : ℕ) : ℝ)) / n1) ^ 2 / 8 ≤ (e1 : ℝ) / T)
   (he2 : L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) (M1 : ℝ) * (((M2 : ℝ) - (M1 : ℝ)) / n2) ^ 2 / 8 ≤ (e2 : ℝ) / T)
   (he3 : L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) (M2 : ℝ) * (((M3 : ℝ) - (M2 : ℝ)) / n3) ^ 2 / 8 ≤ (e3 : ℝ) / T)
   (he4 : L127 ((an : ℝ) / ad) ((ln : ℝ) / ld) (M3 : ℝ) * (((M4 : ℝ) - (M3 : ℝ)) / n4) ^ 2 / 8 ≤ (e4 : ℝ) / T)
   (hug1 : (((T9 : ℝ) * (((M1 - 0 : ℕ) : ℝ)) * S1) / ((L147 : ℝ) * n1 * T)) ^ qd ≤ ug1 ^ qn)
   (hul1 : ((2 * (T9 : ℝ) / L147) * ((M1 : ℝ) - ((0 : ℕ) : ℝ))) ^ qd ≤ ul1 ^ qn)
   (hU1 : (ug1 + (((1 - (ln : ℝ) / ld) * ((M1 : ℝ) / 5) + ((ln : ℝ) / ld) * ((17 / 50 : ℝ) * ((an : ℝ) / ad))) / ((D0 : ℝ) + 1) ^ 2) * ul1) ^ qn ≤ U1 ^ qd)
   (hug2 : (((T9 : ℝ) * (((M2 - M1 : ℕ) : ℝ)) * S2) / ((L147 : ℝ) * n2 * T)) ^ qd ≤ ug2 ^ qn)
   (hul2 : ((2 * (T9 : ℝ) / L147) * ((M2 : ℝ) - (M1 : ℝ))) ^ qd ≤ ul2 ^ qn)
   (hU2 : (ug2 + (((1 - (ln : ℝ) / ld) * ((M2 : ℝ) / 5) + ((ln : ℝ) / ld) * ((17 / 50 : ℝ) * ((an : ℝ) / ad))) / ((D0 : ℝ) + 1) ^ 2) * ul2) ^ qn ≤ U2 ^ qd)
   (hug3 : (((T9 : ℝ) * (((M3 - M2 : ℕ) : ℝ)) * S3) / ((L147 : ℝ) * n3 * T)) ^ qd ≤ ug3 ^ qn)
   (hul3 : ((2 * (T9 : ℝ) / L147) * ((M3 : ℝ) - (M2 : ℝ))) ^ qd ≤ ul3 ^ qn)
   (hU3 : (ug3 + (((1 - (ln : ℝ) / ld) * ((M3 : ℝ) / 5) + ((ln : ℝ) / ld) * ((17 / 50 : ℝ) * ((an : ℝ) / ad))) / ((D0 : ℝ) + 1) ^ 2) * ul3) ^ qn ≤ U3 ^ qd)
   (hug4 : (((T9 : ℝ) * (((M4 - M3 : ℕ) : ℝ)) * S4) / ((L147 : ℝ) * n4 * T)) ^ qd ≤ ug4 ^ qn)
   (hul4 : ((2 * (T9 : ℝ) / L147) * ((M4 : ℝ) - (M3 : ℝ))) ^ qd ≤ ul4 ^ qn)
   (hU4 : (ug4 + (((1 - (ln : ℝ) / ld) * ((M4 : ℝ) / 5) + ((ln : ℝ) / ld) * ((17 / 50 : ℝ) * ((an : ℝ) / ad))) / ((D0 : ℝ) + 1) ^ 2) * ul4) ^ qn ≤ U4 ^ qd)
   (hnn : 0 ≤ ug1 ∧ 0 ≤ ul1 ∧ 0 ≤ U1 ∧ 0 ≤ ug2 ∧ 0 ≤ ul2 ∧ 0 ≤ U2 ∧
          0 ≤ ug3 ∧ 0 ≤ ul3 ∧ 0 ≤ U3 ∧ 0 ≤ ug4 ∧ 0 ≤ ul4 ∧ 0 ≤ U4 ∧
          0 < m_lo ∧ 0 ≤ u1 ∧ 0 ≤ u2 ∧ 0 ≤ uf ∧ 0 < m1 ∧ 0 < n1_lo ∧ 0 ≤ us ∧ 0 ≤ uk ∧ 0 ≤ Ut)
   (hm_sc : m_lo ^ qd ≤ (M4 : ℝ) ^ (qn - qd))
   (hu1 : (1 / (2 * ((qn : ℝ) / qd - 1)) + 1 / (2 * (M4 : ℝ))) ^ qn ≤ u1 ^ (2 * qd))
   (hu2 : (1 / ((qn : ℝ) / qd - 1)) ^ (2 * qd - qn) ≤ u2 ^ (2 * qd))
   (huf : ((18 / 25 : ℝ) * ((an : ℝ) / ad)) ^ qn ≤ uf ^ qd)
   (hm_k1 : m1 ^ qd ≤ (M4 : ℝ) ^ (2 * qn - qd))
   (hn_k1 : n1_lo ^ qd ≤ ((D0 : ℝ) + 1) ^ (2 * qn - qd))
   (hus : ((2 * (T9 : ℝ) / L147) * (1 / m_lo) * (u1 * u2)) ^ qd ≤ us ^ qn)
   (huk : ((2 * (T9 : ℝ) / L147) * uf * (1 / ((2 * ((qn : ℝ) / qd) - 1) * m1) +
       ((L146 : ℝ) / T9 - 1) / n1_lo)) ^ qd ≤ uk ^ qn)
   (hUt : ((1 - (ln : ℝ) / ld) * us + ((ln : ℝ) / ld) * uk) ^ qn ≤ Ut ^ qd)
   (hfin : (U1 + U2 + U3 + U4 + Ut) ^ (pn - pd) ≤
       (((D0 : ℝ) * ((pn : ℝ) / pd) / 2 + 1) / ((D0 : ℝ) + 1)) ^ pd) :
   ∀ d : ℕ, D0 ≤ d →
     L2 (L36 d (((an : ℝ) / ad) / (2 * ((d : ℝ) + 1))) ((ln : ℝ) / ld)) ((pn : ℝ) / pd) ≤
       (d : ℝ) * ((pn : ℝ) / pd) / 2 + 1 := by
 intro d hd
 set N0 : ℝ := (D0 : ℝ) + 1
 set N : ℝ := (d : ℝ) + 1
 set a : ℝ := (an : ℝ) / ad
 set lam : ℝ := (ln : ℝ) / ld
 set p : ℝ := (pn : ℝ) / pd
 set q : ℝ := (qn : ℝ) / qd
 have hN0_pos : 0 < N0 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg D0) one_pos
 have hN0N : N0 ≤ N := by simp only [N0, N]; exact_mod_cast Nat.add_le_add_right hd 1
 have hN_pos : 0 < N := lt_of_lt_of_le hN0_pos hN0N
 have ha : 0 < a := div_pos (Nat.cast_pos.mpr han) (Nat.cast_pos.mpr had)
 have hlam0 : 0 ≤ lam := div_nonneg (Nat.cast_nonneg ln) (Nat.cast_nonneg ld)
 have hlam1 : lam ≤ 1 := by rw [div_le_one (Nat.cast_pos.mpr hld)]; exact_mod_cast hln
 have hp_gt2 : 2 < p := by
   simp only [p]; rw [lt_div_iff₀ (Nat.cast_pos.mpr hpd)]; exact_mod_cast hp2
 have hq1 : 1 < q := by simp only [q]; rw [one_lt_div (Nat.cast_pos.mpr hqd)]; exact_mod_cast hqn
 have hq2' : q < 2 := by simp only [q]; rw [div_lt_iff₀ (Nat.cast_pos.mpr hqd)]; exact_mod_cast hq2
 have hq_pos : 0 < q := lt_trans zero_lt_one hq1
 rcases hnn with ⟨hug1_nn, hul1_nn, hU1_nn, hug2_nn, hul2_nn, hU2_nn,
   hug3_nn, hul3_nn, hU3_nn, hug4_nn, hul4_nn, hU4_nn,
   hmlo_pos, hu1_nn, hu2_nn, huf_nn, hm1_pos, hn1_pos, hus_nn, huk_nn, hUt_nn⟩
 have hqdr : (0 : ℝ) < (qd : ℝ) := Nat.cast_pos.mpr hqd
 have hqn_pos : 0 < qn := by omega
 have hqnr : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr hqn_pos
 have h1q : (1 : ℝ) / qVal qt = (qd : ℝ) / qn := by
   rw [hqt]; simp only [q]; field_simp [ngt hqdr, ngt hqnr]
 have h1_sub_lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
 have hPI : (0 : ℝ) < (L147 : ℝ) := by unfold L147; norm_num
 have hT9 : (0 : ℝ) < (T9 : ℝ) := L148
 have hT : (0 : ℝ) < (T : ℝ) := T_pos
 have hM1N0 : (M1 : ℝ) / N0 ≤ 1 := le_trans (dlR (by exact_mod_cast llt (lt_trans hM12 (lt_trans hM23 hM34))) (llt hN0_pos)) hM4N0
 have hM2N0 : (M2 : ℝ) / N0 ≤ 1 := le_trans (dlR (by exact_mod_cast llt (lt_trans hM23 hM34)) (llt hN0_pos)) hM4N0
 have hM3N0 : (M3 : ℝ) / N0 ≤ 1 := le_trans (dlR (by exact_mod_cast llt hM34) (llt hN0_pos)) hM4N0
 have h2pi_nn : (0 : ℝ) ≤ 2 * (T9 : ℝ) / (L147 : ℝ) :=
   div_nonneg (mul_nonneg zero_le_two (llt hT9)) (llt hPI)
 have hterm_nn : ∀ (m s_v n_v : ℕ), 0 ≤ ((T9 : ℝ) * (m : ℝ) * (s_v : ℝ)) / ((L147 : ℝ) * (n_v : ℝ) * (T : ℝ)) :=
   fun m s_v n_v => div_nonneg (mul_nonneg (mul_nonneg (llt hT9) (Nat.cast_nonneg m)) (Nat.cast_nonneg s_v))
     (mul_nonneg (mul_nonneg (llt hPI) (Nat.cast_nonneg n_v)) (llt hT))
 have hcomb_nn : ∀ (ug ul : ℝ) (M : ℕ), 0 ≤ ug → 0 ≤ ul →
     0 ≤ ug + (((1 - lam) * ((M : ℝ) / 5) + lam * ((17 / 50 : ℝ) * a)) / N0 ^ 2) * ul :=
   fun ug ul M hug hul => add_nonneg hug (mul_nonneg (div_nonneg (add_nonneg
     (mul_nonneg h1_sub_lam (div_nonneg (Nat.cast_nonneg M) (by norm_num)))
     (mul_nonneg hlam0 (mul_nonneg (by norm_num) (llt ha)))) (sq_nonneg N0)) hul)
 have hp1 := L268 qt (ug := ug1) (ul := ul1) (U := U1) han had hln hld hM01 (by omega) hn1 hn1f hN0_pos hM1N0 hS1 he1
   (by rw [h1q]; exact L136 (hterm_nn _ _ _) hug1_nn hqn_pos hug1)
   (by rw [h1q]; exact L136 (mul_nonneg h2pi_nn (by simp)) hul1_nn hqn_pos hul1)
   (by rw [hqt]; exact L136 (hcomb_nn ug1 ul1 M1 hug1_nn hul1_nn) hU1_nn hqd hU1) d hN0N
 have hp2' := L268 qt (ug := ug2) (ul := ul2) (U := U2) han had hln hld hM12 (by omega) hn2 hn2f hN0_pos hM2N0 hS2 he2
   (by rw [h1q]; exact L136 (hterm_nn _ _ _) hug2_nn hqn_pos hug2)
   (by rw [h1q]; exact L136 (mul_nonneg h2pi_nn (sub_nonneg.mpr (by exact_mod_cast llt hM12))) hul2_nn hqn_pos hul2)
   (by rw [hqt]; exact L136 (hcomb_nn ug2 ul2 M2 hug2_nn hul2_nn) hU2_nn hqd hU2) d hN0N
 have hp3 := L268 qt (ug := ug3) (ul := ul3) (U := U3) han had hln hld hM23 (by omega) hn3 hn3f hN0_pos hM3N0 hS3 he3
   (by rw [h1q]; exact L136 (hterm_nn _ _ _) hug3_nn hqn_pos hug3)
   (by rw [h1q]; exact L136 (mul_nonneg h2pi_nn (sub_nonneg.mpr (by exact_mod_cast llt hM23))) hul3_nn hqn_pos hul3)
   (by rw [hqt]; exact L136 (hcomb_nn ug3 ul3 M3 hug3_nn hul3_nn) hU3_nn hqd hU3) d hN0N
 have hp4 := L268 qt (ug := ug4) (ul := ul4) (U := U4) han had hln hld hM34 hM4_100 hn4 hn4f hN0_pos hM4N0 hS4 he4
   (by rw [h1q]; exact L136 (hterm_nn _ _ _) hug4_nn hqn_pos hug4)
   (by rw [h1q]; exact L136 (mul_nonneg h2pi_nn (sub_nonneg.mpr (by exact_mod_cast llt hM34))) hul4_nn hqn_pos hul4)
   (by rw [hqt]; exact L136 (hcomb_nn ug4 ul4 M4 hug4_nn hul4_nn) hU4_nn hqd hU4) d hN0N
 rw [hqt] at hp1 hp2' hp3 hp4
 simp only [Nat.cast_zero, zero_div] at hp1
 have hM4_pos : (0 : ℝ) < (M4 : ℝ) := Nat.cast_pos.mpr (by omega)
 have hM4N : (M4 : ℝ) / N ≤ 1 := le_trans (dlL (Nat.cast_nonneg M4) hN0_pos hN0N) hM4N0
 have hqsub : q - 1 = ((qn - qd : ℕ) : ℝ) / qd := by
   have hs : ((qn - qd : ℕ) : ℝ) = (qn : ℝ) - (qd : ℝ) := Nat.cast_sub (llt hqn)
   simp only [q, hs]; field_simp [ngt hqdr]
 have hqhalf : q / 2 = (qn : ℝ) / ((2 * qd : ℕ) : ℝ) := by simp only [q]; push_cast; ring
 have h1qhalf : 1 - q / 2 = ((2 * qd - qn : ℕ) : ℝ) / ((2 * qd : ℕ) : ℝ) := by
   have hs : ((2 * qd - qn : ℕ) : ℝ) = (2 * qd : ℝ) - (qn : ℝ) := by
     have := Nat.cast_sub (R := ℝ) (llt hq2); push_cast at this; linarith only [this]
   simp only [q]; rw [hs]; push_cast; field_simp [ngt hqdr]
 have h2qsub : 2 * q - 1 = ((2 * qn - qd : ℕ) : ℝ) / qd := by
   have hs : ((2 * qn - qd : ℕ) : ℝ) = 2 * (qn : ℝ) - (qd : ℝ) := by
     have := Nat.cast_sub (R := ℝ) (show qd ≤ 2 * qn by omega); push_cast at this; linarith only [this]
   simp only [q]; rw [hs]; field_simp [ngt hqdr]
 have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
 have h2q1_pos : 0 < 2 * q - 1 := by linarith only [hq1]
 have hsc_u1_nn : 0 ≤ 1 / (2 * (q - 1)) + 1 / (2 * (M4 : ℝ)) :=
   add_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two (llt hq1_pos)))
     (div_nonneg zero_le_one (mul_nonneg zero_le_two (llt hM4_pos)))
 have hsc_u2_nn : 0 ≤ 1 / (q - 1) := div_nonneg zero_le_one (llt hq1_pos)
 have hsc_le := L261 (u1 := u1) (u2 := u2) hM4_pos hq1 hq2' hmlo_pos
   (by rw [hqsub]; exact L137 (llt hM4_pos) (llt hmlo_pos) hqd hm_sc)
   (by rw [hqhalf]; exact L136 hsc_u1_nn hu1_nn (by omega) hu1)
   (by rw [h1qhalf]; exact L136 hsc_u2_nn hu2_nn (by omega) hu2)
 have hk1_le := L262 (u_fac := uf) hM4_pos ha hN0_pos hN0N hq1 hm1_pos hn1_pos
   (L136 (mul_nonneg (by norm_num) (llt ha)) huf_nn hqd huf)
   (by rw [h2qsub]; exact L137 (llt hM4_pos) (llt hm1_pos) hqd hm_k1)
   (by rw [h2qsub]; exact L137 (llt hN0_pos) (llt hn1_pos) hqd hn_k1)
 have h1q' : (1 : ℝ) / q = (qd : ℝ) / qn := by simp only [q]; field_simp [ngt hqdr, ngt hqnr]
 have h2dpi_nn : (0 : ℝ) ≤ 2 / π := div_nonneg zero_le_two (llt pi_pos)
 have hsc_nn : 0 ≤ L90 (M4 : ℝ) q := by
   unfold L90
   exact mul_nonneg h2dpi_nn (mul_nonneg
     (rpn (add_nonneg
       (div_nonneg (rpn (llt hM4_pos) _) (mul_nonneg zero_le_two (llt hq1_pos)))
       (div_nonneg zero_le_one (mul_nonneg zero_le_two (rpn (llt hM4_pos) _)))) _)
     (rpn (div_nonneg (rpn (llt hM4_pos) _) (llt hq1_pos)) _))
 have hk1_nn : 0 ≤ L105 (M4 : ℝ) a q N := by
   unfold L105
   have h2 : 0 ≤ π / 2 - 1 := by linarith only [pi_gt_three]
   exact mul_nonneg (mul_nonneg (mul_nonneg h2dpi_nn
     (rpn (div_nonneg (llt ha) zero_le_two) _))
     (rpn (by norm_num) _))
     (add_nonneg (div_nonneg (rpn (llt hM4_pos) _) (llt h2q1_pos))
       (mul_nonneg h2 (rpn (llt hN_pos) _)))
 have hhalf_nn : (0 : ℝ) ≤ (L146 : ℝ) / T9 - 1 := by unfold L146 T9; norm_num
 have hsc_rat_nn : 0 ≤ (2 * (T9 : ℝ) / L147) * (1 / m_lo) * (u1 * u2) :=
   mul_nonneg (mul_nonneg h2pi_nn (div_nonneg zero_le_one (llt hmlo_pos))) (mul_nonneg hu1_nn hu2_nn)
 have hk1_rat_nn : 0 ≤ (2 * (T9 : ℝ) / L147) * uf * (1 / ((2 * q - 1) * m1) + ((L146 : ℝ) / T9 - 1) / n1_lo) :=
   mul_nonneg (mul_nonneg h2pi_nn huf_nn)
     (add_nonneg (div_nonneg zero_le_one (mul_nonneg (llt h2q1_pos) (llt hm1_pos)))
       (div_nonneg hhalf_nn (llt hn1_pos)))
 have htail := L263 (d := d) (us := us) (uk := uk) (U_tail := Ut)
   hM4_pos ha hlam0 hlam1 hM4N hq1 hq2'
   (le_trans (rpl hsc_nn hsc_le (div_nonneg zero_le_one (llt hq_pos)))
     (by rw [h1q']; exact L136 hsc_rat_nn hus_nn hqn_pos hus))
   (le_trans (rpl hk1_nn hk1_le (div_nonneg zero_le_one (llt hq_pos)))
     (by rw [h1q']; exact L136 hk1_rat_nn huk_nn hqn_pos huk))
   (L136 (add_nonneg (mul_nonneg h1_sub_lam hus_nn) (mul_nonneg hlam0 huk_nn)) hUt_nn hqd hUt)
 have haN_pos : 0 < a / (2 * N) := div_pos ha (mul_pos two_pos hN_pos)
 have htot : L1 (L36 d (a / (2 * N)) lam) (p / (p - 1)) ≤
     N ^ (p / (p - 1) - 1) * (U1 + U2 + U3 + U4 + Ut) := by
   rw [hpq, L63 d haN_pos lam hq_pos]
   have hcont : Continuous (fun t => |L51 d (a / (2 * N)) lam t| ^ q) :=
     (L53 d haN_pos lam).abs.rpow_const (fun _ => Or.inr (llt hq_pos))
   have hsum := L265 hcont hp1 hp2' hp3 hp4 htail
   exact le_trans hsum (le_of_eq (by ring))
 have hC_nn : 0 ≤ U1 + U2 + U3 + U4 + Ut :=
   add_nonneg (add_nonneg (add_nonneg (add_nonneg hU1_nn hU2_nn) hU3_nn) hU4_nn) hUt_nn
 have hp_gt1 : 1 < p := by linarith only [hp_gt2]
 have hkb := L266 hp_gt1 hN_pos hC_nn htot
 have hpdr : (0 : ℝ) < (pd : ℝ) := Nat.cast_pos.mpr hpd
 have hp1_eq : p - 1 = ((pn - pd : ℕ) : ℝ) / pd := by
   have hs : ((pn - pd : ℕ) : ℝ) = (pn : ℝ) - (pd : ℝ) := Nat.cast_sub (by omega)
   simp only [p, hs]; field_simp [ngt hpdr]
 have hrhs_nn : 0 ≤ ((D0 : ℝ) * p / 2 + 1) / N0 :=
   div_nonneg (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg D0) (by linarith only [hp_gt2])) zero_le_two) zero_le_one) (llt hN0_pos)
 have hC_pow : (U1 + U2 + U3 + U4 + Ut) ^ (p - 1) ≤ ((D0 : ℝ) * p / 2 + 1) / N0 := by
   rw [hp1_eq]; exact L136 hC_nn hrhs_nn hpd hfin
 exact le_trans hkb (L267 hp_gt2 hd hC_pow)
lemma L273 {a : ℝ} {M1 M2 M3 M4 pn pd qn qd d_lo : ℕ}
   {Ig1 Ig2 Ig3 Ig4 ug1 ul1 U1 ug2 ul2 U2 ug3 ul3 U3 ug4 ul4 U4 uf m1 n1_lo Ut rhs : ℝ}
   (ha : 0 < a) (hpd : 0 < pd) (hp1 : pd < pn) (hqd : 0 < qd) (hqn : qd < qn)
   (hpq : ((pn : ℝ) / pd) / (((pn : ℝ) / pd) - 1) = (qn : ℝ) / qd)
   (hdlo : 1 ≤ d_lo) (hM01 : 0 ≤ M1) (hM12 : M1 ≤ M2) (hM23 : M2 ≤ M3) (hM34 : M3 ≤ M4)
   (hM4_pos : 0 < M4) (hM4d0 : (M4 : ℝ) / (d_lo : ℝ) ≤ 1)
   (hIg1 : (2 / π) * ∫ x in ((0 : ℕ) : ℝ)..(M1 : ℝ), |gOne a x| ^ ((qn : ℝ) / qd) ≤ Ig1)
   (hIg2 : (2 / π) * ∫ x in (M1 : ℝ)..(M2 : ℝ), |gOne a x| ^ ((qn : ℝ) / qd) ≤ Ig2)
   (hIg3 : (2 / π) * ∫ x in (M2 : ℝ)..(M3 : ℝ), |gOne a x| ^ ((qn : ℝ) / qd) ≤ Ig3)
   (hIg4 : (2 / π) * ∫ x in (M3 : ℝ)..(M4 : ℝ), |gOne a x| ^ ((qn : ℝ) / qd) ≤ Ig4)
   (hnn : 0 ≤ Ig1 ∧ 0 ≤ Ig2 ∧ 0 ≤ Ig3 ∧ 0 ≤ Ig4 ∧
          0 ≤ ug1 ∧ 0 ≤ ul1 ∧ 0 ≤ U1 ∧ 0 ≤ ug2 ∧ 0 ≤ ul2 ∧ 0 ≤ U2 ∧
          0 ≤ ug3 ∧ 0 ≤ ul3 ∧ 0 ≤ U3 ∧ 0 ≤ ug4 ∧ 0 ≤ ul4 ∧ 0 ≤ U4 ∧
          0 ≤ uf ∧ 0 < m1 ∧ 0 < n1_lo ∧ 0 ≤ Ut ∧ 0 ≤ rhs)
   (hug1 : Ig1 ^ qd ≤ ug1 ^ qn) (hul1 : ((2 * (T9 : ℝ) / L147) * ((M1 : ℝ) - ((0 : ℕ) : ℝ))) ^ qd ≤ ul1 ^ qn)
   (hU1 : (ug1 + ((37 / 100 : ℝ) * a / (d_lo : ℝ) ^ 2) * ul1) ^ qn ≤ U1 ^ qd)
   (hug2 : Ig2 ^ qd ≤ ug2 ^ qn) (hul2 : ((2 * (T9 : ℝ) / L147) * ((M2 : ℝ) - (M1 : ℝ))) ^ qd ≤ ul2 ^ qn)
   (hU2 : (ug2 + ((37 / 100 : ℝ) * a / (d_lo : ℝ) ^ 2) * ul2) ^ qn ≤ U2 ^ qd)
   (hug3 : Ig3 ^ qd ≤ ug3 ^ qn) (hul3 : ((2 * (T9 : ℝ) / L147) * ((M3 : ℝ) - (M2 : ℝ))) ^ qd ≤ ul3 ^ qn)
   (hU3 : (ug3 + ((37 / 100 : ℝ) * a / (d_lo : ℝ) ^ 2) * ul3) ^ qn ≤ U3 ^ qd)
   (hug4 : Ig4 ^ qd ≤ ug4 ^ qn) (hul4 : ((2 * (T9 : ℝ) / L147) * ((M4 : ℝ) - (M3 : ℝ))) ^ qd ≤ ul4 ^ qn)
   (hU4 : (ug4 + ((37 / 100 : ℝ) * a / (d_lo : ℝ) ^ 2) * ul4) ^ qn ≤ U4 ^ qd)
   (huf : ((18 / 25 : ℝ) * a) ^ qn ≤ uf ^ qd)
   (hm1 : m1 ^ qd ≤ (M4 : ℝ) ^ (2 * qn - qd))
   (hn1 : n1_lo ^ qd ≤ (d_lo : ℝ) ^ (2 * qn - qd))
   (hUt : (2 * (T9 : ℝ) / L147) * uf * (1 / ((2 * ((qn : ℝ) / qd) - 1) * m1) +
       ((L146 : ℝ) / T9 - 1) / n1_lo) ≤ Ut)
   (hfin : (U1 + U2 + U3 + U4 + Ut) ^ (pn - pd) ≤ rhs ^ pd) :
   ∀ d : ℕ, d_lo ≤ d →
     L2 (Kone d (a / (2 * (d : ℝ)))) ((pn : ℝ) / pd) ≤ (d : ℝ) * rhs := by
 intro d hd
 set p : ℝ := (pn : ℝ) / pd
 set q : ℝ := (qn : ℝ) / qd
 have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
 have hd0_ge1 : (1 : ℝ) ≤ (d_lo : ℝ) := by exact_mod_cast hdlo
 have hdd0 : (d_lo : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
 have hq1 : 1 < q := by simp only [q]; rw [one_lt_div (Nat.cast_pos.mpr hqd)]; exact_mod_cast hqn
 rcases hnn with ⟨hIg1_nn, hIg2_nn, hIg3_nn, hIg4_nn,
   hug1_nn, hul1_nn, hU1_nn, hug2_nn, hul2_nn, hU2_nn,
   hug3_nn, hul3_nn, hU3_nn, hug4_nn, hul4_nn, hU4_nn,
   huf_nn, hm1_pos, hn1_pos, hUt_nn, hrhs_nn⟩
 have hqdr : (0 : ℝ) < (qd : ℝ) := Nat.cast_pos.mpr hqd
 have hqn_pos : 0 < qn := by omega
 have hqnr : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr hqn_pos
 have h1q : (1 : ℝ) / q = (qd : ℝ) / qn := by simp only [q]; field_simp [ngt hqdr, ngt hqnr]
 have hPI : (0 : ℝ) < (L147 : ℝ) := by unfold L147; norm_num
 have hT9 : (0 : ℝ) < (T9 : ℝ) := L148
 have hd0_pos : (0 : ℝ) < (d_lo : ℝ) := lt_of_lt_of_le zero_lt_one hd0_ge1
 have hM1d0 : (M1 : ℝ) / d_lo ≤ 1 := le_trans (dlR (by exact_mod_cast le_trans hM12 (le_trans hM23 hM34)) (llt hd0_pos)) hM4d0
 have hM2d0 : (M2 : ℝ) / d_lo ≤ 1 := le_trans (dlR (by exact_mod_cast le_trans hM23 hM34) (llt hd0_pos)) hM4d0
 have hM3d0 : (M3 : ℝ) / d_lo ≤ 1 := le_trans (dlR (by exact_mod_cast hM34) (llt hd0_pos)) hM4d0
 have h2pi_nn : (0 : ℝ) ≤ 2 * (T9 : ℝ) / (L147 : ℝ) :=
   div_nonneg (mul_nonneg zero_le_two (llt hT9)) (llt hPI)
 have hcomb1_nn : ∀ (ug ul : ℝ), 0 ≤ ug → 0 ≤ ul →
     0 ≤ ug + ((37 / 100 : ℝ) * a / (d_lo : ℝ) ^ 2) * ul :=
   fun ug ul hug hul => add_nonneg hug (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (llt ha)) (sq_nonneg _)) hul)
 have hpc1 := L270 (ug := ug1) (ul := ul1) (U := U1) ha hM01 (llt hq1) hd0_ge1 hM1d0 hIg1
   (by rw [h1q]; exact L136 hIg1_nn hug1_nn hqn_pos hug1)
   (by rw [h1q]; exact L136 (mul_nonneg h2pi_nn (by simp)) hul1_nn hqn_pos hul1)
   (L136 (hcomb1_nn ug1 ul1 hug1_nn hul1_nn) hU1_nn hqd hU1) d hdd0
 have hp2 := L270 (ug := ug2) (ul := ul2) (U := U2) ha hM12 (llt hq1) hd0_ge1 hM2d0 hIg2
   (by rw [h1q]; exact L136 hIg2_nn hug2_nn hqn_pos hug2)
   (by rw [h1q]; exact L136 (mul_nonneg h2pi_nn (sub_nonneg.mpr (by exact_mod_cast hM12))) hul2_nn hqn_pos hul2)
   (L136 (hcomb1_nn ug2 ul2 hug2_nn hul2_nn) hU2_nn hqd hU2) d hdd0
 have hp3 := L270 (ug := ug3) (ul := ul3) (U := U3) ha hM23 (llt hq1) hd0_ge1 hM3d0 hIg3
   (by rw [h1q]; exact L136 hIg3_nn hug3_nn hqn_pos hug3)
   (by rw [h1q]; exact L136 (mul_nonneg h2pi_nn (sub_nonneg.mpr (by exact_mod_cast hM23))) hul3_nn hqn_pos hul3)
   (L136 (hcomb1_nn ug3 ul3 hug3_nn hul3_nn) hU3_nn hqd hU3) d hdd0
 have hp4 := L270 (ug := ug4) (ul := ul4) (U := U4) ha hM34 (llt hq1) hd0_ge1 hM4d0 hIg4
   (by rw [h1q]; exact L136 hIg4_nn hug4_nn hqn_pos hug4)
   (by rw [h1q]; exact L136 (mul_nonneg h2pi_nn (sub_nonneg.mpr (by exact_mod_cast hM34))) hul4_nn hqn_pos hul4)
   (L136 (hcomb1_nn ug4 ul4 hug4_nn hul4_nn) hU4_nn hqd hU4) d hdd0
 simp only [Nat.cast_zero, zero_div] at hpc1
 have hM4r : (0 : ℝ) < (M4 : ℝ) := Nat.cast_pos.mpr hM4_pos
 have hM4d : (M4 : ℝ) / (d : ℝ) ≤ 1 := le_trans (dlL (Nat.cast_nonneg M4) hd0_pos hdd0) hM4d0
 have h2qsub : 2 * q - 1 = ((2 * qn - qd : ℕ) : ℝ) / qd := by
   have hs : ((2 * qn - qd : ℕ) : ℝ) = 2 * (qn : ℝ) - (qd : ℝ) := by
     have := Nat.cast_sub (R := ℝ) (show qd ≤ 2 * qn by omega); push_cast at this; linarith only [this]
   simp only [q]; rw [hs]; field_simp [ngt hqdr]
 have had_pos : 0 < a / (2 * (d : ℝ)) := div_pos ha (mul_pos two_pos hd_pos)
 have hq_pos : 0 < q := lt_trans zero_lt_one hq1
 have htail0 := L106 hM4r ha hd_pos hM4d hq1 (L54 d had_pos) fun t ht => by
   have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hM4r hd_pos) ht.1
   exact L79 (s := a / (2 * (d : ℝ))) had_pos
     (ngt (sin_pos_of_pos_of_lt_pi ht_pos (by linarith only [ht.2, pi_pos])))
 have hk1_rat := L262 (u_fac := uf) hM4r ha hd0_pos hdd0 hq1 hm1_pos hn1_pos
   (L136 (mul_nonneg (by norm_num) (llt ha)) huf_nn hqd huf)
   (by rw [h2qsub]; exact L137 (llt hM4r) (llt hm1_pos) hqd hm1)
   (by rw [h2qsub]; exact L137 (llt hd0_pos) (llt hn1_pos) hqd hn1)
 have htail : (2 / π) * ∫ t in ((M4 : ℝ) / (d : ℝ))..(π / 2),
     |L52 d (a / (2 * (d : ℝ))) t| ^ q ≤ (d : ℝ) ^ (q - 1) * Ut :=
   le_trans htail0 (mlL (le_trans hk1_rat hUt) (rpn (llt hd_pos) _))
 have htot : L1 (Kone d (a / (2 * (d : ℝ)))) (p / (p - 1)) ≤
     (d : ℝ) ^ (p / (p - 1) - 1) * (U1 + U2 + U3 + U4 + Ut) := by
   rw [hpq, L64 d had_pos hq_pos]
   have hcont : Continuous (fun t => |L52 d (a / (2 * (d : ℝ))) t| ^ q) :=
     (L54 d had_pos).abs.rpow_const (fun _ => Or.inr (llt hq_pos))
   have hsum := L265 hcont hpc1 hp2 hp3 hp4 htail
   exact le_trans hsum (le_of_eq (by ring))
 have hC_nn : 0 ≤ U1 + U2 + U3 + U4 + Ut :=
   add_nonneg (add_nonneg (add_nonneg (add_nonneg hU1_nn hU2_nn) hU3_nn) hU4_nn) hUt_nn
 have hp_gt1 : 1 < p := by simp only [p]; rw [one_lt_div (Nat.cast_pos.mpr hpd)]; exact_mod_cast hp1
 have hkb := L266 hp_gt1 hd_pos hC_nn htot
 have hpdr : (0 : ℝ) < (pd : ℝ) := Nat.cast_pos.mpr hpd
 have hp1_eq : p - 1 = ((pn - pd : ℕ) : ℝ) / pd := by
   have hs : ((pn - pd : ℕ) : ℝ) = (pn : ℝ) - (pd : ℝ) := Nat.cast_sub (llt hp1)
   simp only [p, hs]; field_simp [ngt hpdr]
 have hC_pow : (U1 + U2 + U3 + U4 + Ut) ^ (p - 1) ≤ rhs := by
   rw [hp1_eq]; exact L136 hC_nn hrhs_nn hpd hfin
 exact le_trans hkb (mlL hC_pow (llt hd_pos))
lemma L274 {d : ℕ} (hd : 30 ≤ d) :
   L2 (L14 d) (15 / 7 : ℝ) ≤ (d : ℝ) * (15 / 7 : ℝ) / 2 + 1 := by
 have hS1 : L207 .q15_8 1 1 0 1 0 4 128 41 = 94290547 := by decide
 have hS2 : L207 .q15_8 1 1 0 1 4 15 192 137 = 4841503 := by decide
 have hS3 : L207 .q15_8 1 1 0 1 15 35 192 104 = 519924 := by decide
 have hS4 : L207 .q15_8 1 1 0 1 35 65 160 133 = 121938 := by decide
 have hp1 := L208 .q15_8 (an := 1) (ad := 1) (ln := 0) (ld := 1) (A := 0) (B := 4) (n := 128) (epsT := 41)
   one_pos one_pos (by omega) one_pos (by omega) (by omega) (by omega) (by omega)
   (by unfold L127 L125 L126 T; norm_num)
 have hp2 := L208 .q15_8 (an := 1) (ad := 1) (ln := 0) (ld := 1) (A := 4) (B := 15) (n := 192) (epsT := 137)
   one_pos one_pos (by omega) one_pos (by omega) (by omega) (by omega) (by omega)
   (by unfold L127 L125 L126 T; norm_num)
 have hp3 := L208 .q15_8 (an := 1) (ad := 1) (ln := 0) (ld := 1) (A := 15) (B := 35) (n := 192) (epsT := 104)
   one_pos one_pos (by omega) one_pos (by omega) (by omega) (by omega) (by omega)
   (by unfold L127 L125 L126 T; norm_num)
 have hp4 := L208 .q15_8 (an := 1) (ad := 1) (ln := 0) (ld := 1) (A := 35) (B := 65) (n := 160) (epsT := 133)
   one_pos one_pos (by omega) one_pos (by omega) (by omega) (by omega) (by omega)
   (by unfold L127 L125 L126 T; norm_num)
 rw [hS1] at hp1; rw [hS2] at hp2; rw [hS3] at hp3; rw [hS4] at hp4
 simp only [L271, qVal] at hp1 hp2 hp3 hp4
 have hsc_c : Continuous (fun u : ℝ => |L80 u| ^ ((15 : ℝ) / 8)) :=
   L81.abs.rpow_const (fun _ => Or.inr (by norm_num))
 have hsp : ∀ a b c : ℝ, (2 / π) * (∫ u in a..c, |L80 u| ^ ((15 : ℝ) / 8)) =
     (2 / π) * (∫ u in a..b, |L80 u| ^ ((15 : ℝ) / 8)) +
     (2 / π) * (∫ u in b..c, |L80 u| ^ ((15 : ℝ) / 8)) := fun a b c => by
   rw [← mul_add, integral_add_adjacent_intervals (hsc_c.intervalIntegrable a b) (hsc_c.intervalIntegrable b c)]
 have htail := L261 (M := 65) (q := 15 / 8) (m_lo := 24109 / 625) (u1 := 5993 / 10000) (u2 := 2521 / 2500)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by rw [show (15 / 8 : ℝ) - 1 = ((7 : ℕ) : ℝ) / (8 : ℕ) by norm_num]
       exact L137 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
   (by rw [show (15 / 8 : ℝ) / 2 = ((15 : ℕ) : ℝ) / (16 : ℕ) by norm_num]
       exact L136 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
   (by rw [show (1 : ℝ) - (15 / 8 : ℝ) / 2 = ((1 : ℕ) : ℝ) / (16 : ℕ) by norm_num]
       exact L136 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
 have hC0 : (2 / π) * (∫ u in (0 : ℝ)..(65 : ℝ), |L80 u| ^ ((15 : ℝ) / 8)) +
     L90 65 (15 / 8) ≤ 106071 / 100000 := by
   rw [hsp 0 35 65, hsp 0 15 35, hsp 0 4 15]
   push_cast at hp1 hp2 hp3 hp4
   have hnum : ((T9 : ℝ) * 4 * 94290547) / ((L147 : ℝ) * 128 * T) +
       ((T9 : ℝ) * 11 * 4841503) / ((L147 : ℝ) * 192 * T) +
       ((T9 : ℝ) * 20 * 519924) / ((L147 : ℝ) * 192 * T) +
       ((T9 : ℝ) * 30 * 121938) / ((L147 : ℝ) * 160 * T) +
       (2 * (T9 : ℝ) / L147) * (1 / (24109 / 625 : ℝ)) * ((5993 / 10000 : ℝ) * (2521 / 2500)) ≤
       106071 / 100000 := by unfold T T9 L147; norm_num
   linarith
 have heuler := L104 d (M := 65) (q := 15 / 8) (by norm_num) (by norm_num) (by norm_num)
 set N : ℝ := (d : ℝ) + 1
 have hN_pos : 0 < N := by positivity
 have hkp : L1 (L14 d) ((15 / 7 : ℝ) / ((15 / 7 : ℝ) - 1)) ≤
     N ^ ((15 / 8 : ℝ) - 1) * (106071 / 100000 : ℝ) -
       (2 - (2 : ℝ) ^ ((15 / 8 : ℝ) / 2)) / (2 * (3 : ℝ) ^ ((15 / 8 : ℝ) / 2)) := by
   rw [show (15 / 7 : ℝ) / ((15 / 7 : ℝ) - 1) = 15 / 8 by norm_num,
     L62 d (by norm_num)]
   have hmul := mlL hC0 (rpn (llt hN_pos) ((15 / 8 : ℝ) - 1))
   linarith
 have hu2 : (2 : ℝ) ^ ((15 / 8 : ℝ) / 2) ≤ 191521 / 100000 := by
   rw [show (15 / 8 : ℝ) / 2 = ((15 : ℕ) : ℝ) / (16 : ℕ) by norm_num]
   exact L136 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 have hu3 : (3 : ℝ) ^ ((15 / 8 : ℝ) / 2) ≤ 280093 / 100000 := by
   rw [show (15 / 8 : ℝ) / 2 = ((15 : ℕ) : ℝ) / (16 : ℕ) by norm_num]
   exact L136 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 have hgap_lo : (2 - 191521 / 100000 : ℝ) / (2 * (280093 / 100000 : ℝ)) ≤
     (2 - (2 : ℝ) ^ ((15 / 8 : ℝ) / 2)) / (2 * (3 : ℝ) ^ ((15 / 8 : ℝ) / 2)) :=
   div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
 by_cases h42 : 42 ≤ d
 · have hkp' : L1 (L14 d) ((15 / 7 : ℝ) / ((15 / 7 : ℝ) - 1)) ≤
       N ^ ((15 / 7 : ℝ) / ((15 / 7 : ℝ) - 1) - 1) * (106071 / 100000 : ℝ) := by
     rw [show (15 / 7 : ℝ) / ((15 / 7 : ℝ) - 1) - 1 = (15 / 8 : ℝ) - 1 by norm_num]
     linarith
   have hkb := L266 (p := 15 / 7) (by norm_num) hN_pos (by norm_num) hkp'
   have hpow : (106071 / 100000 : ℝ) ^ ((15 / 7 : ℝ) - 1) ≤ ((42 : ℕ) * (15 / 7 : ℝ) / 2 + 1) / ((42 : ℕ) + 1) := by
     rw [show (15 / 7 : ℝ) - 1 = ((8 : ℕ) : ℝ) / (7 : ℕ) by norm_num]
     exact L136 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   exact le_trans hkb (L267 (by norm_num) h42 hpow)
 · have hN42 : N ≤ 42 := by simp only [N]; exact_mod_cast (show d + 1 ≤ 42 by omega)
   have hu42 : N ^ ((15 / 8 : ℝ) - 1) ≤ 52647 / 2000 := by
     have h1 : N ^ ((15 / 8 : ℝ) - 1) ≤ (42 : ℝ) ^ ((15 / 8 : ℝ) - 1) :=
       rpl (llt hN_pos) hN42 (by norm_num)
     refine le_trans h1 ?_
     rw [show (15 / 8 : ℝ) - 1 = ((7 : ℕ) : ℝ) / (8 : ℕ) by norm_num]
     exact L136 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   set g_lo : ℝ := (2 - 191521 / 100000 : ℝ) / (2 * (280093 / 100000 : ℝ))
   set Cg : ℝ := (106071 / 100000 : ℝ) - g_lo / (52647 / 2000 : ℝ)
   have hkp' : L1 (L14 d) ((15 / 7 : ℝ) / ((15 / 7 : ℝ) - 1)) ≤
       N ^ ((15 / 7 : ℝ) / ((15 / 7 : ℝ) - 1) - 1) * Cg := by
     rw [show (15 / 7 : ℝ) / ((15 / 7 : ℝ) - 1) - 1 = (15 / 8 : ℝ) - 1 by norm_num]
     have hgm : N ^ ((15 / 8 : ℝ) - 1) * (g_lo / (52647 / 2000 : ℝ)) ≤ g_lo := by
       calc N ^ ((15 / 8 : ℝ) - 1) * (g_lo / (52647 / 2000 : ℝ))
           ≤ (52647 / 2000 : ℝ) * (g_lo / (52647 / 2000 : ℝ)) :=
             mlR hu42 (by simp only [g_lo]; positivity)
         _ = g_lo := by ring
     simp only [Cg]; nlinarith
   have hkb := L266 (p := 15 / 7) (by norm_num) hN_pos (by simp only [Cg, g_lo]; norm_num) hkp'
   have hpow : Cg ^ ((15 / 7 : ℝ) - 1) ≤ ((30 : ℕ) * (15 / 7 : ℝ) / 2 + 1) / ((30 : ℕ) + 1) := by
     rw [show (15 / 7 : ℝ) - 1 = ((8 : ℕ) : ℝ) / (7 : ℕ) by norm_num]
     exact L136 (by simp only [Cg, g_lo]; norm_num) (by norm_num) (by norm_num)
       (by simp only [Cg, g_lo]; norm_num)
   exact le_trans hkb (L267 (by norm_num) hd hpow)
lemma L275 {d : ℕ} (hd : 42 ≤ d) :
   let s : ℝ := (6 : ℝ) / (2 * ((d : ℝ) + 1))
   L2 (L36 d s (27 / 100 : ℝ)) (15 / 7 : ℝ) ≤ (d : ℝ) * (15 / 7 : ℝ) / 2 + 1 ∧
   L2 (L36 d s (27 / 100 : ℝ)) (7 / 3 : ℝ) ≤ (d : ℝ) * (7 / 3 : ℝ) / 2 + 1 := by
 have h1 := L272 .q15_8 (an := 6) (ad := 1) (ln := 27) (ld := 100)
   (pn := 15) (pd := 7) (qn := 15) (qd := 8) (D0 := 42) (M1 := 3) (M2 := 9) (M3 := 17) (M4 := 25)
   (n1 := 96) (n2 := 80) (n3 := 64) (n4 := 48) (e1 := 100) (e2 := 333) (e3 := 235) (e4 := 182)
   (S1 := 97104630) (S2 := 2434379) (S3 := 312112) (S4 := 101165)
   (ug1 := 12271 / 12500) (ul1 := 7061 / 5000) (U1 := 24183 / 25000)
   (ug2 := 21927 / 100000) (ul2 := 20437 / 10000) (U2 := 1479 / 25000)
   (ug3 := 2407 / 25000) (ul3 := 11913 / 5000) (U3 := 1339 / 100000)
   (ug4 := 1231 / 20000) (ul4 := 11913 / 5000) (U4 := 629 / 100000)
   (m_lo := 33437 / 2000) (u1 := 382 / 625) (u2 := 2521 / 2500)
   (uf := 155429 / 10000) (m1 := 873464 / 125) (n1_lo := 3104833 / 100)
   (us := 13519 / 100000) (uk := 259 / 12500) (Ut := 1443 / 100000)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by unfold qVal; norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by decide) (by decide) (by decide) (by decide)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by unfold T9 L147; norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num) (by norm_num) d hd
 have h2 := L272 .q7_4 (an := 6) (ad := 1) (ln := 27) (ld := 100)
   (pn := 7) (pd := 3) (qn := 7) (qd := 4) (D0 := 42) (M1 := 3) (M2 := 9) (M3 := 17) (M4 := 25)
   (n1 := 96) (n2 := 80) (n3 := 64) (n4 := 48) (e1 := 100) (e2 := 333) (e3 := 235) (e4 := 182)
   (S1 := 99010062) (S2 := 3140219) (S3 := 455270) (S4 := 156677)
   (ug1 := 99133 / 100000) (ul1 := 7237 / 5000) (U1 := 98623 / 100000)
   (ug2 := 4551 / 20000) (ul2 := 5377 / 2500) (U2 := 7623 / 100000)
   (ug3 := 10107 / 100000) (ul3 := 25351 / 10000) (U3 := 389 / 20000)
   (ug4 := 1619 / 25000) (ul4 := 25351 / 10000) (U4 := 483 / 50000)
   (m_lo := 111803 / 10000) (u1 := 3599 / 5000) (u2 := 10367 / 10000)
   (uf := 129449 / 10000) (m1 := 3125) (n1_lo := 12124703 / 1000)
   (us := 16451 / 100000) (uk := 2381 / 100000) (Ut := 537 / 20000)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by unfold qVal; norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by decide) (by decide) (by decide) (by decide)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by unfold T9 L147; norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num) (by norm_num) d hd
 simpa using And.intro h1 h2
lemma L276 {d : ℕ} (hd : 32 ≤ d) :
   let s : ℝ := (24 / 5 : ℝ) / (2 * ((d : ℝ) + 1))
   L2 (L36 d s (1 / 2 : ℝ)) (7 / 3 : ℝ) ≤ (d : ℝ) * (7 / 3 : ℝ) / 2 + 1 ∧
   L2 (L36 d s (1 / 2 : ℝ)) (13 / 5 : ℝ) ≤ (d : ℝ) * (13 / 5 : ℝ) / 2 + 1 := by
 have h1 := L272 .q7_4 (an := 24) (ad := 5) (ln := 1) (ld := 2)
   (pn := 7) (pd := 3) (qn := 7) (qd := 4) (D0 := 32) (M1 := 3) (M2 := 8) (M3 := 14) (M4 := 20)
   (n1 := 96) (n2 := 64) (n3 := 48) (n4 := 32) (e1 := 203) (e2 := 436) (e3 := 230) (e4 := 223)
   (S1 := 103424436) (S2 := 2011064) (S3 := 253958) (S4 := 75043)
   (ug1 := 20327 / 20000) (ul1 := 7237 / 5000) (U1 := 51571 / 50000)
   (ug2 := 2257 / 12500) (ul2 := 969 / 500) (U2 := 2571 / 50000)
   (ug3 := 181 / 2500) (ul3 := 5377 / 2500) (U3 := 7 / 625)
   (ug4 := 1137 / 25000) (ul4 := 5377 / 2500) (U4 := 549 / 100000)
   (m_lo := 47287 / 5000) (u1 := 7243 / 10000) (u2 := 10367 / 10000)
   (uf := 219 / 25) (m1 := 894427 / 500) (n1_lo := 1563957 / 250)
   (us := 9083 / 50000) (uk := 333 / 12500) (Ut := 191 / 10000)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by unfold qVal; norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by decide) (by decide) (by decide) (by decide)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by unfold T9 L147; norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num) (by norm_num) d hd
 have h2 := L272 .q13_8 (an := 24) (ad := 5) (ln := 1) (ld := 2)
   (pn := 13) (pd := 5) (qn := 13) (qd := 8) (D0 := 32) (M1 := 3) (M2 := 8) (M3 := 14) (M4 := 20)
   (n1 := 96) (n2 := 64) (n3 := 48) (n4 := 32) (e1 := 203) (e2 := 436) (e3 := 230) (e4 := 223)
   (S1 := 104514866) (S2 := 2645039) (S3 := 380009) (S4 := 118976)
   (ug1 := 102421 / 100000) (ul1 := 3723 / 2500) (U1 := 13027 / 12500)
   (ug2 := 1171 / 6250) (ul2 := 2549 / 1250) (U2 := 211 / 3125)
   (ug3 := 7581 / 100000) (ul3 := 22813 / 10000) (U3 := 833 / 50000)
   (ug4 := 2381 / 50000) (ul4 := 22813 / 10000) (U4 := 859 / 100000)
   (m_lo := 32517 / 5000) (u1 := 4277 / 5000) (u2 := 5461 / 5000)
   (uf := 75021 / 10000) (m1 := 845897 / 1000) (n1_lo := 522019 / 200)
   (us := 22949 / 100000) (uk := 311 / 10000) (Ut := 1823 / 50000)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by unfold qVal; norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by decide) (by decide) (by decide) (by decide)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by unfold T9 L147; norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num) (by norm_num) d hd
 simpa using And.intro h1 h2
lemma L277 {d : ℕ} (hd : 30 ≤ d) :
   let s : ℝ := (4 : ℝ) / (2 * ((d : ℝ) + 1))
   L2 (L36 d s (7 / 10 : ℝ)) (13 / 5 : ℝ) ≤ (d : ℝ) * (13 / 5 : ℝ) / 2 + 1 ∧
   L2 (L36 d s (7 / 10 : ℝ)) (3 : ℝ) ≤ (d : ℝ) * (3 : ℝ) / 2 + 1 := by
 have h1 := L272 .q13_8 (an := 4) (ad := 1) (ln := 7) (ld := 10)
   (pn := 13) (pd := 5) (qn := 13) (qd := 8) (D0 := 30) (M1 := 3) (M2 := 7) (M3 := 13) (M4 := 18)
   (n1 := 96) (n2 := 64) (n3 := 48) (n4 := 32) (e1 := 362) (e2 := 308) (e3 := 229) (e4 := 122)
   (S1 := 109344186) (S2 := 2098578) (S3 := 274993) (S4 := 79308)
   (ug1 := 26327 / 25000) (ul1 := 3723 / 2500) (U1 := 109063 / 100000)
   (ug2 := 3541 / 25000) (ul2 := 711 / 400) (U2 := 2149 / 50000)
   (ug3 := 6213 / 100000) (ul3 := 22813 / 10000) (U3 := 243 / 20000)
   (ug4 := 829 / 25000) (ul4 := 2549 / 1250) (U4 := 241 / 50000)
   (m_lo := 60889 / 10000) (u1 := 8577 / 10000) (u2 := 5461 / 5000)
   (uf := 11157 / 2000) (m1 := 166841 / 250) (n1_lo := 1133793 / 500)
   (us := 23937 / 100000) (uk := 2949 / 100000) (Ut := 261 / 12500)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by unfold qVal; norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by decide) (by decide) (by decide) (by decide)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by unfold T9 L147; norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num) (by norm_num) d hd
 have h2 := L272 .q3_2 (an := 4) (ad := 1) (ln := 7) (ld := 10)
   (pn := 3) (pd := 1) (qn := 3) (qd := 2) (D0 := 30) (M1 := 3) (M2 := 7) (M3 := 13) (M4 := 18)
   (n1 := 96) (n2 := 64) (n3 := 48) (n4 := 32) (e1 := 362) (e2 := 308) (e3 := 229) (e4 := 122)
   (S1 := 109459144) (S2 := 2800547) (S3 := 419072) (S4 := 130888)
   (ug1 := 105837 / 100000) (ul1 := 7697 / 5000) (U1 := 54581 / 50000)
   (ug2 := 3647 / 25000) (ul2 := 2331 / 1250) (U2 := 229 / 4000)
   (ug3 := 6527 / 100000) (ul3 := 6109 / 2500) (U3 := 23 / 1250)
   (ug4 := 3487 / 100000) (ul4 := 21639 / 10000) (U4 := 49 / 6250)
   (m_lo := 21213 / 5000) (u1 := 638 / 625) (u2 := 11893 / 10000)
   (uf := 12219 / 2500) (m1 := 324) (n1_lo := 961)
   (us := 4017 / 12500) (uk := 3537 / 100000) (Ut := 2109 / 50000)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by unfold qVal; norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by decide) (by decide) (by decide) (by decide)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold L127 L125 L126 T; norm_num) (by unfold L127 L125 L126 T; norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by unfold T9 L147; norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num) (by norm_num) d hd
 simpa using And.intro h1 h2
lemma L278 {d : ℕ} (hd : 30 ≤ d) :
   let s : ℝ := (4 : ℝ) / (2 * (d : ℝ))
   L2 (Kone d s) (3 : ℝ) ≤ (d : ℝ) * (3 : ℝ) / 2 + 1 ∧
   L2 (Kone d s) (4 : ℝ) ≤ (d : ℝ) * (4 : ℝ) / 2 + 1 := by
 have he1 : L127 ((4 : ℕ) / (1 : ℕ)) 1 ((0 : ℕ) : ℝ) * (((3 : ℕ) - ((0 : ℕ) : ℝ)) / 128) ^ 2 / 8 ≤ (281 : ℕ) / T := by
   unfold L127 L125 L126 T; norm_num
 have he2 : L127 ((4 : ℕ) / (1 : ℕ)) 1 ((3 : ℕ) : ℝ) * (((7 : ℕ) - ((3 : ℕ) : ℝ)) / 80) ^ 2 / 8 ≤ (237 : ℕ) / T := by
   unfold L127 L125 L126 T; norm_num
 have he3 : L127 ((4 : ℕ) / (1 : ℕ)) 1 ((7 : ℕ) : ℝ) * (((12 : ℕ) - ((7 : ℕ) : ℝ)) / 48) ^ 2 / 8 ≤ (117 : ℕ) / T := by
   unfold L127 L125 L126 T; norm_num
 have he4 : L127 ((4 : ℕ) / (1 : ℕ)) 1 ((12 : ℕ) : ℝ) * (((18 : ℕ) - ((12 : ℕ) : ℝ)) / 32) ^ 2 / 8 ≤ (98 : ℕ) / T := by
   unfold L127 L125 L126 T; norm_num
 constructor
 ·
   have hIg1 := L269 .q3_2 (an := 4) (ad := 1) (A := 0) (B := 3) (n := 128) (epsT := 281) (Sval := 155670236)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) he1
   have hIg2 := L269 .q3_2 (an := 4) (ad := 1) (A := 3) (B := 7) (n := 80) (epsT := 237) (Sval := 3055155)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) he2
   have hIg3 := L269 .q3_2 (an := 4) (ad := 1) (A := 7) (B := 12) (n := 48) (epsT := 117) (Sval := 170596)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) he3
   have hIg4 := L269 .q3_2 (an := 4) (ad := 1) (A := 12) (B := 18) (n := 32) (epsT := 98) (Sval := 35409)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) he4
   simp only [qVal, Nat.cast_ofNat, Nat.cast_one, div_one] at hIg1 hIg2 hIg3 hIg4
   by_cases h34 : d ≤ 34
   · have hb := L273 (a := 4) (M1 := 3) (M2 := 7) (M3 := 12) (M4 := 18)
       (pn := 3) (pd := 1) (qn := 3) (qd := 2) (d_lo := 25)
       (ug1 := 13811 / 12500) (ul1 := 7697 / 5000) (U1 := 116713 / 100000)
       (ug2 := 6661 / 50000) (ul2 := 2331 / 1250) (U2 := 5107 / 100000)
       (ug3 := 127 / 4000) (ul3 := 21639 / 10000) (U3 := 709 / 100000)
       (ug4 := 1647 / 100000) (ul4 := 6109 / 2500) (U4 := 333 / 100000)
       (uf := 12219 / 2500) (m1 := 324) (n1_lo := 625) (Ut := 765 / 100000) (rhs := 3 / 2 + 1 / 34)
       (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
       (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
       (by simpa using hIg1) (by simpa using hIg2) (by simpa using hIg3) (by simpa using hIg4)
       (by unfold T T9 L147; norm_num)
       (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
       (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
       (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
       (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
       (by norm_num) (by norm_num) (by norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num)
       d (by omega)
     have hdr : (d : ℝ) ≤ 34 := by exact_mod_cast h34
     have : (d : ℝ) * (3 / 2 + 1 / 34 : ℝ) ≤ (d : ℝ) * 3 / 2 + 1 := by nlinarith
     simpa using le_trans hb this
   · by_cases h64 : d ≤ 64
     · have hb := L273 (a := 4) (M1 := 3) (M2 := 7) (M3 := 12) (M4 := 18)
         (pn := 3) (pd := 1) (qn := 3) (qd := 2) (d_lo := 35)
         (ug1 := 13811 / 12500) (ul1 := 7697 / 5000) (U1 := 116431 / 100000)
         (ug2 := 6661 / 50000) (ul2 := 2331 / 1250) (U2 := 4987 / 100000)
         (ug3 := 127 / 4000) (ul3 := 21639 / 10000) (U3 := 319 / 50000)
         (ug4 := 1647 / 100000) (ul4 := 6109 / 2500) (U4 := 271 / 100000)
         (uf := 12219 / 2500) (m1 := 324) (n1_lo := 1225) (Ut := 626 / 100000) (rhs := 3 / 2 + 1 / 64)
         (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
         (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
         (by simpa using hIg1) (by simpa using hIg2) (by simpa using hIg3) (by simpa using hIg4)
         (by unfold T T9 L147; norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by norm_num) (by norm_num) (by norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num)
         d (by omega)
       have hdr : (d : ℝ) ≤ 64 := by exact_mod_cast h64
       have : (d : ℝ) * (3 / 2 + 1 / 64 : ℝ) ≤ (d : ℝ) * 3 / 2 + 1 := by nlinarith
       simpa using le_trans hb this
     · have hb := L273 (a := 4) (M1 := 3) (M2 := 7) (M3 := 12) (M4 := 18)
         (pn := 3) (pd := 1) (qn := 3) (qd := 2) (d_lo := 65)
         (ug1 := 13811 / 12500) (ul1 := 7697 / 5000) (U1 := 116223 / 100000)
         (ug2 := 6661 / 50000) (ul2 := 2331 / 1250) (U2 := 4899 / 100000)
         (ug3 := 127 / 4000) (ul3 := 21639 / 10000) (U3 := 587 / 100000)
         (ug4 := 1647 / 100000) (ul4 := 6109 / 2500) (U4 := 229 / 100000)
         (uf := 12219 / 2500) (m1 := 324) (n1_lo := 4225) (Ut := 523 / 100000) (rhs := 3 / 2)
         (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
         (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
         (by simpa using hIg1) (by simpa using hIg2) (by simpa using hIg3) (by simpa using hIg4)
         (by unfold T T9 L147; norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by norm_num) (by norm_num) (by norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num)
         d (by omega)
       have : (d : ℝ) * (3 / 2 : ℝ) ≤ (d : ℝ) * 3 / 2 + 1 := by linarith
       simpa using le_trans hb this
 ·
   have hIg1 := L269 .q4_3 (an := 4) (ad := 1) (A := 0) (B := 3) (n := 128) (epsT := 281) (Sval := 154249926)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) he1
   have hIg2 := L269 .q4_3 (an := 4) (ad := 1) (A := 3) (B := 7) (n := 80) (epsT := 237) (Sval := 4529940)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) he2
   have hIg3 := L269 .q4_3 (an := 4) (ad := 1) (A := 7) (B := 12) (n := 48) (epsT := 117) (Sval := 332443)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) he3
   have hIg4 := L269 .q4_3 (an := 4) (ad := 1) (A := 12) (B := 18) (n := 32) (epsT := 98) (Sval := 78686)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) he4
   simp only [qVal, Nat.cast_ofNat, Nat.cast_one, div_one] at hIg1 hIg2 hIg3 hIg4
   by_cases h35 : d ≤ 35
   · have hb := L273 (a := 4) (M1 := 3) (M2 := 7) (M3 := 12) (M4 := 18)
       (pn := 4) (pd := 1) (qn := 4) (qd := 3) (d_lo := 30)
       (ug1 := 111107 / 100000) (ul1 := 16247 / 10000) (U1 := 115447 / 100000)
       (ug2 := 6957 / 50000) (ul2 := 20159 / 10000) (U2 := 93 / 1250)
       (ug3 := 1701 / 50000) (ul3 := 23831 / 10000) (U3 := 51 / 4000)
       (ug4 := 897 / 50000) (ul4 := 27323 / 10000) (U4 := 633 / 100000)
       (uf := 2561 / 625) (m1 := 123629 / 1000) (n1_lo := 144823 / 500) (Ut := 1781 / 100000) (rhs := 2 + 1 / 35)
       (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
       (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
       (by simpa using hIg1) (by simpa using hIg2) (by simpa using hIg3) (by simpa using hIg4)
       (by unfold T T9 L147; norm_num)
       (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
       (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
       (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
       (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
       (by norm_num) (by norm_num) (by norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num)
       d hd
     have hdr : (d : ℝ) ≤ 35 := by exact_mod_cast h35
     have : (d : ℝ) * (2 + 1 / 35 : ℝ) ≤ (d : ℝ) * 4 / 2 + 1 := by nlinarith
     simpa using le_trans hb this
   · by_cases h39 : d ≤ 39
     · have hb := L273 (a := 4) (M1 := 3) (M2 := 7) (M3 := 12) (M4 := 18)
         (pn := 4) (pd := 1) (qn := 4) (qd := 3) (d_lo := 36)
         (ug1 := 111107 / 100000) (ul1 := 16247 / 10000) (U1 := 57667 / 50000)
         (ug2 := 6957 / 50000) (ul2 := 20159 / 10000) (U2 := 737 / 10000)
         (ug3 := 1701 / 50000) (ul3 := 23831 / 10000) (U3 := 611 / 50000)
         (ug4 := 897 / 50000) (ul4 := 27323 / 10000) (U4 := 291 / 50000)
         (uf := 2561 / 625) (m1 := 123629 / 1000) (n1_lo := 196249 / 500) (Ut := 1646 / 100000) (rhs := 2 + 1 / 39)
         (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
         (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
         (by simpa using hIg1) (by simpa using hIg2) (by simpa using hIg3) (by simpa using hIg4)
         (by unfold T T9 L147; norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by norm_num) (by norm_num) (by norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num)
         d (by omega)
       have hdr : (d : ℝ) ≤ 39 := by exact_mod_cast h39
       have : (d : ℝ) * (2 + 1 / 39 : ℝ) ≤ (d : ℝ) * 4 / 2 + 1 := by nlinarith
       simpa using le_trans hb this
     · have hb := L273 (a := 4) (M1 := 3) (M2 := 7) (M3 := 12) (M4 := 18)
         (pn := 4) (pd := 1) (qn := 4) (qd := 3) (d_lo := 40)
         (ug1 := 111107 / 100000) (ul1 := 16247 / 10000) (U1 := 23057 / 20000)
         (ug2 := 6957 / 50000) (ul2 := 20159 / 10000) (U2 := 367 / 5000)
         (ug3 := 1701 / 50000) (ul3 := 23831 / 10000) (U3 := 1199 / 100000)
         (ug4 := 897 / 50000) (ul4 := 27323 / 10000) (U4 := 7 / 1250)
         (uf := 2561 / 625) (m1 := 123629 / 1000) (n1_lo := 233921 / 500) (Ut := 1585 / 100000) (rhs := 2)
         (by norm_num) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)
         (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
         (by simpa using hIg1) (by simpa using hIg2) (by simpa using hIg3) (by simpa using hIg4)
         (by unfold T T9 L147; norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by unfold T T9 L147; norm_num) (by unfold T9 L147; norm_num) (by norm_num)
         (by norm_num) (by norm_num) (by norm_num) (by unfold T9 L147 L146; norm_num) (by norm_num)
         d (by omega)
       have : (d : ℝ) * (2 : ℝ) ≤ (d : ℝ) * 4 / 2 + 1 := by linarith
       simpa using le_trans hb this
lemma L279 : L144 (L252 .q7_4 7 3 13 10) 6 1 6 = true := by decide
lemma L280 : L144 (L252 .q15_8 15 7 10 10) 6 7 13 = true := by decide
lemma L281 : L144 (L252 .q15_8 15 7 10 10) 6 20 10 = true := by decide
lemma L282 : L144 (L254 .q15_8 .q7_4 6 1 27 100 15 7 7 3 10 10) 6 7 10 = true := by decide
lemma L283 : L144 (L254 .q15_8 .q7_4 6 1 27 100 15 7 7 3 10 10) 6 17 9 = true := by decide
lemma L284 : L144 (L254 .q15_8 .q7_4 6 1 27 100 15 7 7 3 10 10) 6 26 8 = true := by decide
lemma L285 : L144 (L254 .q15_8 .q7_4 6 1 27 100 15 7 7 3 10 10) 6 34 4 = true := by decide
lemma L286 : L144 (L254 .q15_8 .q7_4 6 1 27 100 15 7 7 3 10 10) 6 38 4 = true := by decide
lemma L287 : L144 (L254 .q7_4 .q13_8 24 5 1 2 7 3 13 5 10 10) 6 1 13 = true := by decide
lemma L288 : L144 (L254 .q7_4 .q13_8 24 5 1 2 7 3 13 5 10 10) 6 14 5 = true := by decide
lemma L289 : L144 (L254 .q7_4 .q13_8 24 5 1 2 7 3 13 5 10 10) 6 19 5 = true := by decide
lemma L290 : L144 (L254 .q7_4 .q13_8 24 5 1 2 7 3 13 5 10 10) 6 24 8 = true := by decide
lemma L291 : L144 (L254 .q13_8 .q3_2 4 1 7 10 13 5 3 1 10 10) 6 1 13 = true := by decide
lemma L292 : L144 (L254 .q13_8 .q3_2 4 1 7 10 13 5 3 1 10 10) 6 14 9 = true := by decide
lemma L293 : L144 (L254 .q13_8 .q3_2 4 1 7 10 13 5 3 1 10 10) 6 23 7 = true := by decide
lemma L294 : L144 (L256 .q3_2 .q4_3 7 2 3 1 4 1 13 10) 6 1 10 = true := by decide
lemma L295 : L144 (L256 .q3_2 .q4_3 7 2 3 1 4 1 13 10) 6 11 5 = true := by decide
lemma L296 : L144 (L256 .q3_2 .q4_3 4 1 3 1 4 1 13 10) 6 16 8 = true := by decide
lemma L297 : L144 (L256 .q3_2 .q4_3 4 1 3 1 4 1 13 10) 6 24 6 = true := by decide
lemma L298 {d : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) :
   L2 (L14 d) (7 / 3 : ℝ) ≤ (d : ℝ) * (7 / 3 : ℝ) / 2 + 1 :=
 L253 .q7_4 (pn := 7) (pd := 3) (sc_n := 13) (sc_d := 10) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by unfold qVal; norm_num)
   (L236 (by norm_num) L279 hd1 (by omega))
lemma L299 {d : ℕ} (hd7 : 7 ≤ d) (hd29 : d ≤ 29) :
   L2 (L14 d) (15 / 7 : ℝ) ≤ (d : ℝ) * (15 / 7 : ℝ) / 2 + 1 := by
 have hchk : L252 .q15_8 15 7 10 10 d = true := by
   by_cases h19 : d ≤ 19
   · exact L236 (by norm_num) L280 hd7 (by omega)
   · exact L236 (by norm_num) L281 (by omega) (by omega)
 exact L253 .q15_8 (pn := 15) (pd := 7) (sc_n := 10) (sc_d := 10) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by unfold qVal; norm_num) hchk
lemma L300 {d : ℕ} (hd7 : 7 ≤ d) (hd41 : d ≤ 41) :
   let s : ℝ := (6 : ℝ) / (2 * ((d : ℝ) + 1) * 1)
   L2 (L36 d s (27 / 100 : ℝ)) (15 / 7 : ℝ) ≤ (d : ℝ) * (15 / 7 : ℝ) / 2 + 1 ∧
   L2 (L36 d s (27 / 100 : ℝ)) (7 / 3 : ℝ) ≤ (d : ℝ) * (7 / 3 : ℝ) / 2 + 1 := by
 have hchk : L254 .q15_8 .q7_4 6 1 27 100 15 7 7 3 10 10 d = true := by
   by_cases h16 : d ≤ 16
   · exact L236 (by norm_num) L282 hd7 (by omega)
   · by_cases h25 : d ≤ 25
     · exact L236 (by norm_num) L283 (by omega) (by omega)
     · by_cases h33 : d ≤ 33
       · exact L236 (by norm_num) L284 (by omega) (by omega)
       · by_cases h37 : d ≤ 37
         · exact L236 (by norm_num) L285 (by omega) (by omega)
         · exact L236 (by norm_num) L286 (by omega) (by omega)
 have h := L255 .q15_8 .q7_4 (an := 6) (ad := 1) (ln := 27) (ld := 100)
   (p1n := 15) (p1d := 7) (p2n := 7) (p2d := 3) (sc_n := 10) (sc_d := 10)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by unfold T9; omega) (by unfold qVal; norm_num) (by unfold qVal; norm_num) hchk
 simpa using h
lemma L301 {d : ℕ} (hd1 : 1 ≤ d) (hd31 : d ≤ 31) :
   let s : ℝ := (24 : ℝ) / (2 * ((d : ℝ) + 1) * 5)
   L2 (L36 d s (1 / 2 : ℝ)) (7 / 3 : ℝ) ≤ (d : ℝ) * (7 / 3 : ℝ) / 2 + 1 ∧
   L2 (L36 d s (1 / 2 : ℝ)) (13 / 5 : ℝ) ≤ (d : ℝ) * (13 / 5 : ℝ) / 2 + 1 := by
 have hchk : L254 .q7_4 .q13_8 24 5 1 2 7 3 13 5 10 10 d = true := by
   by_cases h13 : d ≤ 13
   · exact L236 (by norm_num) L287 hd1 (by omega)
   · by_cases h18 : d ≤ 18
     · exact L236 (by norm_num) L288 (by omega) (by omega)
     · by_cases h23 : d ≤ 23
       · exact L236 (by norm_num) L289 (by omega) (by omega)
       · exact L236 (by norm_num) L290 (by omega) (by omega)
 have h := L255 .q7_4 .q13_8 (an := 24) (ad := 5) (ln := 1) (ld := 2)
   (p1n := 7) (p1d := 3) (p2n := 13) (p2d := 5) (sc_n := 10) (sc_d := 10)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by unfold T9; omega) (by unfold qVal; norm_num) (by unfold qVal; norm_num) hchk
 simpa using h
lemma L302 {d : ℕ} (hd1 : 1 ≤ d) (hd29 : d ≤ 29) :
   let s : ℝ := (4 : ℝ) / (2 * ((d : ℝ) + 1) * 1)
   L2 (L36 d s (7 / 10 : ℝ)) (13 / 5 : ℝ) ≤ (d : ℝ) * (13 / 5 : ℝ) / 2 + 1 ∧
   L2 (L36 d s (7 / 10 : ℝ)) (3 : ℝ) ≤ (d : ℝ) * (3 : ℝ) / 2 + 1 := by
 have hchk : L254 .q13_8 .q3_2 4 1 7 10 13 5 3 1 10 10 d = true := by
   by_cases h13 : d ≤ 13
   · exact L236 (by norm_num) L291 hd1 (by omega)
   · by_cases h22 : d ≤ 22
     · exact L236 (by norm_num) L292 (by omega) (by omega)
     · exact L236 (by norm_num) L293 (by omega) (by omega)
 have h := L255 .q13_8 .q3_2 (an := 4) (ad := 1) (ln := 7) (ld := 10)
   (p1n := 13) (p1d := 5) (p2n := 3) (p2d := 1) (sc_n := 10) (sc_d := 10)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by unfold T9; omega) (by unfold qVal; norm_num) (by unfold qVal; norm_num) hchk
 simpa using h
lemma L303 {d : ℕ} (hd1 : 1 ≤ d) (hd29 : d ≤ 29) :
   ∃ s : ℝ, 0 < s ∧
     L2 (Kone d s) (3 : ℝ) ≤ (d : ℝ) * (3 : ℝ) / 2 + 1 ∧
     L2 (Kone d s) (4 : ℝ) ≤ (d : ℝ) * (4 : ℝ) / 2 + 1 := by
 by_cases h15 : d ≤ 15
 · refine ⟨(7 : ℝ) / (2 * (d : ℝ) * 2), by positivity, ?_⟩
   have hchk : L256 .q3_2 .q4_3 7 2 3 1 4 1 13 10 d = true := by
     by_cases h10 : d ≤ 10
     · exact L236 (by norm_num) L294 hd1 (by omega)
     · exact L236 (by norm_num) L295 (by omega) (by omega)
   have h := L257 .q3_2 .q4_3 (an := 7) (ad := 2) (p1n := 3) (p1d := 1)
     (p2n := 4) (p2d := 1) (sc_n := 13) (sc_d := 10)
     (by omega) (by omega) hd1 (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (by unfold T9; omega) (by unfold qVal; norm_num) (by unfold qVal; norm_num) hchk
   simpa using h
 · refine ⟨(4 : ℝ) / (2 * (d : ℝ) * 1), by positivity, ?_⟩
   have hchk : L256 .q3_2 .q4_3 4 1 3 1 4 1 13 10 d = true := by
     by_cases h23 : d ≤ 23
     · exact L236 (by norm_num) L296 (by omega) (by omega)
     · exact L236 (by norm_num) L297 (by omega) (by omega)
   have h := L257 .q3_2 .q4_3 (an := 4) (ad := 1) (p1n := 3) (p1d := 1)
     (p2n := 4) (p2d := 1) (sc_n := 13) (sc_d := 10)
     (by omega) (by omega) hd1 (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (by unfold T9; omega) (by unfold qVal; norm_num) (by unfold qVal; norm_num) hchk
   simpa using h
lemma bound_on_2_4 (d : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4)
   (P : Polynomial ℂ) (hP : P.natDegree ≤ d) :
   ‖P.eval 1‖ ^ p ≤ ((d : ℝ) * p / 2 + 1) * OMA.S_arxiv_2509_22035.lpPow P p := by
 have hp1 : 1 < p := by linarith
 have hlp_nn : 0 ≤ OMA.S_arxiv_2509_22035.lpPow P p := by
   unfold OMA.S_arxiv_2509_22035.lpPow
   exact mul_nonneg (by positivity) (integral_nonneg (by positivity)
     (fun _ _ => rpn (norm_nonneg _) _))
 have finish : ∀ {K : ℝ → ℂ}, Continuous K →
     (∀ k ≤ d, (1 / (2 * π) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
       exp ((k : ℂ) * (θ : ℂ) * I) * starRingEnd ℂ (K θ) = 1) →
     L2 K p ≤ (d : ℝ) * p / 2 + 1 →
     ‖P.eval 1‖ ^ p ≤ ((d : ℝ) * p / 2 + 1) * OMA.S_arxiv_2509_22035.lpPow P p := fun hKc hKr hKb =>
   le_trans (L12 hKc hKr hp1 P hP) (mlR hKb hlp_nn)
 have hD2 : L2 (L14 d) 2 ≤ (d : ℝ) * 2 / 2 + 1 := by
   rw [L17 d]
 by_cases h73 : p ≤ 7 / 3
 · by_cases hd6 : d ≤ 6
   · exact finish (L15 d) (L16 d)
       (L11 (L15 d) (by norm_num) hp2 h73 hD2 (L298 hd hd6))
   · by_cases h157 : p ≤ 15 / 7
     · have h157b : L2 (L14 d) (15 / 7 : ℝ) ≤ (d : ℝ) * (15 / 7 : ℝ) / 2 + 1 := by
         by_cases hd29 : d ≤ 29
         · exact L299 (by omega) hd29
         · exact L274 (by omega)
       exact finish (L15 d) (L16 d)
         (L11 (L15 d) (by norm_num) hp2 h157 hD2 h157b)
     · by_cases hd41 : d ≤ 41
       · obtain ⟨hb1, hb2⟩ := L300 (d := d) (by omega) hd41
         have hs : (0 : ℝ) < (6 : ℝ) / (2 * ((d : ℝ) + 1) * 1) := by positivity
         exact finish (L37 d hs _) (L40 d hs _)
           (L11 (L37 d hs _) (by norm_num) (by linarith) h73 hb1 hb2)
       · obtain ⟨hb1, hb2⟩ := L275 (d := d) (by omega)
         have hs : (0 : ℝ) < (6 : ℝ) / (2 * ((d : ℝ) + 1)) := by positivity
         exact finish (L37 d hs _) (L40 d hs _)
           (L11 (L37 d hs _) (by norm_num) (by linarith) h73 hb1 hb2)
 · by_cases h135 : p ≤ 13 / 5
   · by_cases hd31 : d ≤ 31
     · obtain ⟨hb1, hb2⟩ := L301 (d := d) hd hd31
       have hs : (0 : ℝ) < (24 : ℝ) / (2 * ((d : ℝ) + 1) * 5) := by positivity
       exact finish (L37 d hs _) (L40 d hs _)
         (L11 (L37 d hs _) (by norm_num) (by linarith) h135 hb1 hb2)
     · obtain ⟨hb1, hb2⟩ := L276 (d := d) (by omega)
       have hs : (0 : ℝ) < (24 / 5 : ℝ) / (2 * ((d : ℝ) + 1)) := by positivity
       exact finish (L37 d hs _) (L40 d hs _)
         (L11 (L37 d hs _) (by norm_num) (by linarith) h135 hb1 hb2)
   · by_cases h3 : p ≤ 3
     · by_cases hd29 : d ≤ 29
       · obtain ⟨hb1, hb2⟩ := L302 (d := d) hd hd29
         have hs : (0 : ℝ) < (4 : ℝ) / (2 * ((d : ℝ) + 1) * 1) := by positivity
         exact finish (L37 d hs _) (L40 d hs _)
           (L11 (L37 d hs _) (by norm_num) (by linarith) h3 hb1 hb2)
       · obtain ⟨hb1, hb2⟩ := L277 (d := d) (by omega)
         have hs : (0 : ℝ) < (4 : ℝ) / (2 * ((d : ℝ) + 1)) := by positivity
         exact finish (L37 d hs _) (L40 d hs _)
           (L11 (L37 d hs _) (by norm_num) (by linarith) h3 hb1 hb2)
     · by_cases hd29 : d ≤ 29
       · obtain ⟨s, hs, hb1, hb2⟩ := L303 (d := d) hd hd29
         exact finish (L38 d hs) (L41 d hs)
           (L11 (L38 d hs) (by norm_num) (by linarith) hp4 hb1 hb2)
       · obtain ⟨hb1, hb2⟩ := L278 (d := d) (by omega)
         have hs : (0 : ℝ) < (4 : ℝ) / (2 * (d : ℝ)) := by
           have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
           positivity
         exact finish (L38 d hs) (L41 d hs)
           (L11 (L38 d hs) (by norm_num) (by linarith) hp4 hb1 hb2)
end ProofArxiv250922035
theorem oma_root_main_arxiv_2509_22035 : type_of% @OMA.S_arxiv_2509_22035.main := by
 intro d p hp P hdeg θ
 refine ProofArxiv250922035.reduce_theta_zero ?_ P hdeg θ
 intro Q hQ
 exact ProofArxiv250922035.reduce_p_to_2_4 (fun d' r hr2 hr4 R hR => by
   rcases Nat.eq_zero_or_pos d' with rfl | hd'
   · exact ProofArxiv250922035.case_d_zero R hR
   · exact ProofArxiv250922035.bound_on_2_4 d' hd' hr2 hr4 R hR) d p hp Q hQ

/-- `H1` is the accepted root theorem at `θ = 0` (where `exp (0 * I) = 1`), with `P.natDegree = d` weakened to `≤`;
the parity, self-reciprocity and unimodular-roots hypotheses of the even case are unused. -/
theorem OMA.solution : OMA.R_arxiv_2509_22035_R1.H1 := by
  intro d p _ hp P hd _ _
  have h := oma_root_main_arxiv_2509_22035 d p hp P hd.le 0
  have h0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  first
    | (rw [h0] at h; exact h)
    | (simpa using h)
