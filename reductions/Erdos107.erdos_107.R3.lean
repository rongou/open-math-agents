import FormalConjectures.ErdosProblems.«107»

/-!
Reduction of Erdos Problem 107 via the 2D Caratheodory barycentric empty-triangle criterion
and Esther Klein's Happy Ending theorem f(4) = 5.

We first prove in R^2 that a finite general-position set is convex-independent if and only if
no point of the set lies strictly in the interior of a triangle formed by three other points,
using an explicit 2x2 determinant Radon reduction on positive convex-combination supports.
Using this equivalence we establish f(4) = 5 outright (with the 4-point centered triangle lower
bound and the 5-point separating-line upper bound), and reduce n >= 5 to the two planar
barycentric hypotheses H1 (lower bound) and H2 (upper bound).
-/

open Finset
open scoped BigOperators Classical EuclideanGeometry

namespace OMA.R_Erdos107_erdos_107_R3

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ S : Finset (ℝ × ℝ),
    S.card = 2 ^ (n - 2) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) ∧
    ∀ Y ⊆ S, Y.card = n →
      ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ∃ d ∈ Y,
        d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
        ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
          d.1 = w₁ * a.1 + w₂ * b.1 + w₃ * c.1 ∧
          d.2 = w₁ * a.2 + w₂ * b.2 + w₃ * c.2

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ S : Finset (ℝ × ℝ),
    S.card = 2 ^ (n - 2) + 1 →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) →
    ∃ Y ⊆ S, Y.card = n ∧
      ¬ (∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ∃ d ∈ Y,
          d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
          ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
            d.1 = w₁ * a.1 + w₂ * b.1 + w₃ * c.1 ∧
            d.2 = w₁ * a.2 + w₂ * b.2 + w₃ * c.2)

section

private lemma det_eq_zero_iff_collinear (a b c : ℝ × ℝ) :
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0 ↔
      Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  constructor
  · intro hdet
    by_cases hba : b = a
    · subst hba
      have hset : ({b, b, c} : Set (ℝ × ℝ)) = {b, c} := by ext x; simp
      rw [hset]
      exact collinear_pair ℝ b c
    · rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set (ℝ × ℝ)) by simp)]
      refine ⟨b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp
      · rw [hp]; exact ⟨0, by simp⟩
      · rw [hp]; exact ⟨1, by simp⟩
      · rw [hp]
        by_cases hx : b.1 - a.1 ≠ 0
        · refine ⟨(c.1 - a.1) / (b.1 - a.1), ?_⟩
          apply Prod.ext
          · change c.1 = ((c.1 - a.1) / (b.1 - a.1)) * (b.1 - a.1) + a.1
            rw [div_mul_cancel₀ _ hx]; ring
          · change c.2 = ((c.1 - a.1) / (b.1 - a.1)) * (b.2 - a.2) + a.2
            have hmul : (c.2 - a.2) * (b.1 - a.1) = (c.1 - a.1) * (b.2 - a.2) := by linarith
            rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_right₀ _ hx]; ring
        · push Not at hx
          have hy : b.2 - a.2 ≠ 0 := fun hy0 => hba (Prod.ext (by linarith) (by linarith))
          refine ⟨(c.2 - a.2) / (b.2 - a.2), ?_⟩
          apply Prod.ext
          · change c.1 = ((c.2 - a.2) / (b.2 - a.2)) * (b.1 - a.1) + a.1
            have hc1 : c.1 - a.1 = 0 := by
              have : (b.2 - a.2) * (c.1 - a.1) = 0 := by
                rw [hx, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
              exact (mul_eq_zero.mp this).resolve_left hy
            rw [hx, mul_zero, zero_add]; linarith
          · change c.2 = ((c.2 - a.2) / (b.2 - a.2)) * (b.2 - a.2) + a.2
            rw [div_mul_cancel₀ _ hy]; ring
  · intro hcol
    rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set (ℝ × ℝ)) by simp)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rb, hrb⟩ := hv b (by simp)
    obtain ⟨rc, hrc⟩ := hv c (by simp)
    have hb1 : b.1 = rb * v.1 + a.1 := congrArg Prod.fst hrb
    have hb2 : b.2 = rb * v.2 + a.2 := congrArg Prod.snd hrb
    have hc1 : c.1 = rc * v.1 + a.1 := congrArg Prod.fst hrc
    have hc2 : c.2 = rc * v.2 + a.2 := congrArg Prod.snd hrc
    rw [hb1, hb2, hc1, hc2]; ring

private lemma nonTrilinear_iff_det (P : Finset ℝ²) :
    EuclideanGeometry.NonTrilinear (P : Set ℝ²) ↔
      ∀ a ∈ P.image (fun p : ℝ² => (p 0, p 1)),
        ∀ b ∈ P.image (fun p : ℝ² => (p 0, p 1)),
        ∀ c ∈ P.image (fun p : ℝ² => (p 0, p 1)),
        a ≠ b → b ≠ c → a ≠ c →
        (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := by
  let e : ℝ² ≃ₗ[ℝ] (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.piFinTwo ℝ (fun _ => ℝ))
  have himg : P.image (fun p : ℝ² => (p 0, p 1)) = P.image e := rfl
  rw [himg]
  have hcol_iff : ∀ p q r : ℝ²,
      Collinear ℝ ({p, q, r} : Set ℝ²) ↔ Collinear ℝ ({e p, e q, e r} : Set (ℝ × ℝ)) := by
    intro p q r
    rw [collinear_iff_of_mem (show p ∈ ({p, q, r} : Set ℝ²) by simp),
      collinear_iff_of_mem (show e p ∈ ({e p, e q, e r} : Set (ℝ × ℝ)) by simp)]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨e v, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; obtain ⟨t, ht⟩ := hv p (by simp); exact ⟨t, by simpa [map_add, map_smul] using congrArg e ht⟩
      · rw [hx]; obtain ⟨t, ht⟩ := hv q (by simp); exact ⟨t, by simpa [map_add, map_smul] using congrArg e ht⟩
      · rw [hx]; obtain ⟨t, ht⟩ := hv r (by simp); exact ⟨t, by simpa [map_add, map_smul] using congrArg e ht⟩
    · rintro ⟨v, hv⟩
      refine ⟨e.symm v, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; obtain ⟨t, ht⟩ := hv (e p) (by simp)
        exact ⟨t, by simpa [map_add, map_smul] using congrArg e.symm ht⟩
      · rw [hx]; obtain ⟨t, ht⟩ := hv (e q) (by simp)
        exact ⟨t, by simpa [map_add, map_smul] using congrArg e.symm ht⟩
      · rw [hx]; obtain ⟨t, ht⟩ := hv (e r) (by simp)
        exact ⟨t, by simpa [map_add, map_smul] using congrArg e.symm ht⟩
  constructor
  · intro hnt a ha b hb c hc hab hbc hac hdet
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    exact hnt hp hq hr (fun h => hab (congrArg e h)) (fun h => hbc (congrArg e h))
      (fun h => hac (congrArg e h))
      ((hcol_iff p q r).mpr ((det_eq_zero_iff_collinear (e p) (e q) (e r)).mp hdet))
  · intro hdet p hp q hq r hr hpq hqr hpr hcol
    exact hdet (e p) (Finset.mem_image_of_mem e hp)
      (e q) (Finset.mem_image_of_mem e hq)
      (e r) (Finset.mem_image_of_mem e hr)
      (fun h => hpq (e.injective h)) (fun h => hqr (e.injective h))
      (fun h => hpr (e.injective h))
      ((det_eq_zero_iff_collinear (e p) (e q) (e r)).mpr ((hcol_iff p q r).mp hcol))

private lemma convexIndep_image_iff (P : Finset ℝ²) :
    EuclideanGeometry.ConvexIndep (P : Set ℝ²) ↔
      ∀ d ∈ P.image (fun p : ℝ² => (p 0, p 1)),
        d ∉ convexHull ℝ (((P.image (fun p : ℝ² => (p 0, p 1)) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {d}) := by
  let e : ℝ² ≃ₗ[ℝ] (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.piFinTwo ℝ (fun _ => ℝ))
  have himg : P.image (fun p : ℝ² => (p 0, p 1)) = P.image e := rfl
  rw [himg]
  constructor
  · intro hc d hd hmem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    apply hc p hp
    have hsub : e.symm '' ((↑(P.image e) : Set (ℝ × ℝ)) \ {e p}) ⊆ (P : Set ℝ²) \ {p} := by
      rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy1)
      refine ⟨by simpa using hq, ?_⟩
      simpa using show e q ≠ e p from hy2
    apply convexHull_mono hsub
    change p ∈ convexHull ℝ (e.symm.toLinearMap '' ((↑(P.image e) : Set (ℝ × ℝ)) \ {e p}))
    rw [← e.symm.toLinearMap.image_convexHull]
    exact ⟨e p, hmem, e.symm_apply_apply p⟩
  · intro hc p hp hmem
    apply hc (e p) (Finset.mem_image_of_mem e hp)
    have hsub : e '' ((P : Set ℝ²) \ {p}) ⊆ (↑(P.image e) : Set (ℝ × ℝ)) \ {e p} := by
      rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem e hq1), fun h => hq2 (e.injective h)⟩
    apply convexHull_mono hsub
    change e p ∈ convexHull ℝ (e.toLinearMap '' ((P : Set ℝ²) \ {p}))
    rw [← e.toLinearMap.image_convexHull]
    exact ⟨p, hmem, rfl⟩

private lemma radon_reduce_2d {S : Finset (ℝ × ℝ)} {d : ℝ × ℝ} {w : (ℝ × ℝ) → ℝ}
    (hgp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0)
    (hcard : 4 ≤ S.card) (hwpos : ∀ p ∈ S, 0 < w p)
    (hw1 : ∑ p ∈ S, w p = 1) (hsum : ∑ p ∈ S, w p • p = d) :
    ∃ S' ⊆ S, S'.card < S.card ∧ ∃ w' : (ℝ × ℝ) → ℝ,
      (∀ p ∈ S', 0 < w' p) ∧ ∑ p ∈ S', w' p = 1 ∧ ∑ p ∈ S', w' p • p = d := by
  classical
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨x₁, hx₁'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hx₀]; omega : 0 < (S.erase x₀).card)
  have hx₁ : x₁ ∈ S := Finset.mem_of_mem_erase hx₁'
  have h10 : x₁ ≠ x₀ := Finset.ne_of_mem_erase hx₁'
  obtain ⟨x₂, hx₂'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hx₁', Finset.card_erase_of_mem hx₀]; omega :
      0 < ((S.erase x₀).erase x₁).card)
  have hx₂ : x₂ ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₂')
  have h21 : x₂ ≠ x₁ := Finset.ne_of_mem_erase hx₂'
  have h20 : x₂ ≠ x₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₂')
  obtain ⟨x₃, hx₃'⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hx₂', Finset.card_erase_of_mem hx₁', Finset.card_erase_of_mem hx₀]
    omega : 0 < (((S.erase x₀).erase x₁).erase x₂).card)
  have hx₃ : x₃ ∈ S :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₃'))
  have h32 : x₃ ≠ x₂ := Finset.ne_of_mem_erase hx₃'
  have h31 : x₃ ≠ x₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₃')
  have h30 : x₃ ≠ x₀ :=
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₃'))
  let c₁ : ℝ := (x₂.1 - x₀.1) * (x₃.2 - x₀.2) - (x₂.2 - x₀.2) * (x₃.1 - x₀.1)
  let c₂ : ℝ := (x₃.1 - x₀.1) * (x₁.2 - x₀.2) - (x₃.2 - x₀.2) * (x₁.1 - x₀.1)
  let c₃ : ℝ := (x₁.1 - x₀.1) * (x₂.2 - x₀.2) - (x₁.2 - x₀.2) * (x₂.1 - x₀.1)
  let c₀ : ℝ := -(c₁ + c₂ + c₃)
  have hc₃ : c₃ ≠ 0 := hgp x₀ hx₀ x₁ hx₁ x₂ hx₂ h10.symm h21.symm h20.symm
  let μ : (ℝ × ℝ) → ℝ := fun p =>
    if p = x₀ then c₀ else if p = x₁ then c₁ else if p = x₂ then c₂ else if p = x₃ then c₃ else 0
  have hμ0 : μ x₀ = c₀ := by simp [μ]
  have hμ1 : μ x₁ = c₁ := by simp [μ, h10]
  have hμ2 : μ x₂ = c₂ := by simp [μ, h20, h21]
  have hμ3 : μ x₃ = c₃ := by simp [μ, h30, h31, h32]
  let Q : Finset (ℝ × ℝ) := {x₀, x₁, x₂, x₃}
  have hQS : Q ⊆ S := by
    intro p hp; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hμ_out : ∀ p ∈ S, p ∉ Q → μ p = 0 := by
    intro p _ hp; simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [μ, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  have hμ_sum : ∑ p ∈ S, μ p = 0 := by
    rw [← Finset.sum_subset hQS hμ_out]
    simp only [Q]
    rw [Finset.sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
      Finset.sum_insert (by simp [h21.symm, h31.symm]),
      Finset.sum_insert (by simp [h32.symm]), Finset.sum_singleton, hμ0, hμ1, hμ2, hμ3]
    dsimp [c₀]; ring
  have hμ_vec : ∑ p ∈ S, μ p • p = 0 := by
    rw [← Finset.sum_subset hQS (fun p hp hq => by rw [hμ_out p hp hq, zero_smul])]
    simp only [Q]
    rw [Finset.sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
      Finset.sum_insert (by simp [h21.symm, h31.symm]),
      Finset.sum_insert (by simp [h32.symm]), Finset.sum_singleton, hμ0, hμ1, hμ2, hμ3]
    apply Prod.ext
    · change c₀ * x₀.1 + (c₁ * x₁.1 + (c₂ * x₂.1 + c₃ * x₃.1)) = 0
      dsimp [c₀, c₁, c₂, c₃]; ring
    · change c₀ * x₀.2 + (c₁ * x₁.2 + (c₂ * x₂.2 + c₃ * x₃.2)) = 0
      dsimp [c₀, c₁, c₂, c₃]; ring
  let Pos := S.filter fun p => 0 < μ p
  have hPos_ne : Pos.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hle : ∀ p ∈ S, μ p ≤ 0 := fun p hp => by
      by_contra hgt; push Not at hgt
      exact Finset.notMem_empty p (h ▸ Finset.mem_filter.mpr ⟨hp, hgt⟩)
    have hneg : ∑ p ∈ S, (-μ p) = 0 := by rw [Finset.sum_neg_distrib, hμ_sum, neg_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun q hq => neg_nonneg.mpr (hle q hq)).mp hneg x₃ hx₃
    rw [hμ3] at h0; exact hc₃ (by linarith)
  obtain ⟨pstar, hpstar, hmin⟩ := Finset.exists_min_image Pos (fun p => w p / μ p) hPos_ne
  obtain ⟨hpstarS, hμstar⟩ := Finset.mem_filter.mp hpstar
  let t : ℝ := w pstar / μ pstar
  have htpos : 0 < t := div_pos (hwpos pstar hpstarS) hμstar
  let w' : (ℝ × ℝ) → ℝ := fun p => w p - t * μ p
  have hw'nn : ∀ p ∈ S, 0 ≤ w' p := fun p hp => by
    dsimp [w']
    by_cases hμp : 0 < μ p
    · have hmul := (le_div_iff₀ hμp).mp (hmin p (Finset.mem_filter.mpr ⟨hp, hμp⟩))
      linarith
    · push Not at hμp
      linarith [hwpos p hp, mul_nonpos_of_nonneg_of_nonpos htpos.le hμp]
  have hw'star : w' pstar = 0 := by dsimp [w', t]; rw [div_mul_cancel₀ _ hμstar.ne']; ring
  let S' := S.filter fun p => 0 < w' p
  have hS'sub : S' ⊆ S := Finset.filter_subset _ _
  have hS'card : S'.card < S.card :=
    Finset.card_lt_card ⟨hS'sub, fun h => by have := (Finset.mem_filter.mp (h hpstarS)).2; linarith⟩
  have hzero_out : ∀ p ∈ S, p ∉ S' → w' p = 0 := fun p hp hp' =>
    le_antisymm (le_of_not_gt fun hpos => hp' (Finset.mem_filter.mpr ⟨hp, hpos⟩)) (hw'nn p hp)
  refine ⟨S', hS'sub, hS'card, w', fun p hp => (Finset.mem_filter.mp hp).2, ?_, ?_⟩
  · rw [Finset.sum_subset hS'sub hzero_out]
    dsimp [w']
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hμ_sum, mul_zero, sub_zero]
  · rw [Finset.sum_subset hS'sub (fun p hp hp' => by rw [hzero_out p hp hp', zero_smul])]
    have hrew : ∑ p ∈ S, w' p • p = (∑ p ∈ S, w p • p) - t • (∑ p ∈ S, μ p • p) := by
      have h1 : ∀ p ∈ S, w' p • p = w p • p - t • (μ p • p) := fun p _ => by
        dsimp [w']; rw [sub_smul, mul_smul]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hrew, hsum, hμ_vec, smul_zero, sub_zero]

private lemma mem_convexHull_iff_barycentric {P : Finset (ℝ × ℝ)}
    (hgp : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0)
    {d : ℝ × ℝ} (hd : d ∈ P) :
    d ∈ convexHull ℝ ((P : Set (ℝ × ℝ)) \ {d}) ↔
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
        ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
          d.1 = w₁ * a.1 + w₂ * b.1 + w₃ * c.1 ∧
          d.2 = w₁ * a.2 + w₂ * b.2 + w₃ * c.2 := by
  classical
  constructor
  · intro hmem
    let F := P.erase d
    have hF_coe : (F : Set (ℝ × ℝ)) = (P : Set (ℝ × ℝ)) \ {d} := by simp [F]
    rw [← hF_coe, Finset.convexHull_eq] at hmem
    obtain ⟨w, hw0, hw1, hcm⟩ := hmem
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    let S₀ := F.filter fun p => 0 < w p
    have hS₀F : S₀ ⊆ F := Finset.filter_subset _ _
    have hzero : ∀ p ∈ F, p ∉ S₀ → w p = 0 := fun p hp hnp =>
      le_antisymm (le_of_not_gt fun hpos => hnp (Finset.mem_filter.mpr ⟨hp, hpos⟩)) (hw0 p hp)
    have hS₀1 : ∑ p ∈ S₀, w p = 1 := by rw [Finset.sum_subset hS₀F hzero]; exact hw1
    have hS₀sum : ∑ p ∈ S₀, w p • p = d := by
      rw [Finset.sum_subset hS₀F (fun p hp hnp => by rw [hzero p hp hnp, zero_smul])]
      simpa using hcm
    have hred : ∀ (k : ℕ) (T : Finset (ℝ × ℝ)), T ⊆ F → T.card = k →
        (∃ w : (ℝ × ℝ) → ℝ, (∀ p ∈ T, 0 < w p) ∧ ∑ p ∈ T, w p = 1 ∧ ∑ p ∈ T, w p • p = d) →
        ∃ U ⊆ T, U.card ≤ 3 ∧ ∃ w : (ℝ × ℝ) → ℝ,
          (∀ p ∈ U, 0 < w p) ∧ ∑ p ∈ U, w p = 1 ∧ ∑ p ∈ U, w p • p = d := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro T hTF hTcard ⟨wT, hwTpos, hwT1, hwTsum⟩
        by_cases hle : T.card ≤ 3
        · exact ⟨T, subset_rfl, hle, wT, hwTpos, hwT1, hwTsum⟩
        · have hTP : T ⊆ P := hTF.trans (Finset.erase_subset _ _)
          obtain ⟨T', hT'sub, hT'lt, w', hw'pos, hw'1, hw'sum⟩ :=
            radon_reduce_2d (fun a ha b hb c hc => hgp a (hTP ha) b (hTP hb) c (hTP hc))
              (by omega) hwTpos hwT1 hwTsum
          obtain ⟨U, hUsub, hUcard, wU, hwUpos, hwU1, hwUsum⟩ :=
            ih T'.card (hTcard ▸ hT'lt) T' (hT'sub.trans hTF) rfl ⟨w', hw'pos, hw'1, hw'sum⟩
          exact ⟨U, hUsub.trans hT'sub, hUcard, wU, hwUpos, hwU1, hwUsum⟩
    obtain ⟨U, hUS₀, hUcard, wU, hwUpos, hwU1, hwUsum⟩ :=
      hred S₀.card S₀ hS₀F rfl ⟨w, fun p hp => (Finset.mem_filter.mp hp).2, hS₀1, hS₀sum⟩
    have hUF : U ⊆ F := hUS₀.trans hS₀F
    have hU3 : U.card = 3 := by
      by_contra hne3
      have hle2 : U.card ≤ 2 := by omega
      interval_cases hcard : U.card
      · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty] at hwU1; norm_num at hwU1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
        simp only [Finset.sum_singleton] at hwU1 hwUsum
        rw [hwU1, one_smul] at hwUsum
        exact (Finset.ne_of_mem_erase (hUF (Finset.mem_singleton_self a))) hwUsum
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        simp only [Finset.sum_pair hab] at hwU1 hwUsum
        have haF : a ∈ F := hUF (by simp)
        have hbF : b ∈ F := hUF (by simp)
        have hd1 : d.1 = wU a * a.1 + wU b * b.1 := (congrArg Prod.fst hwUsum).symm
        have hd2 : d.2 = wU a * a.2 + wU b * b.2 := (congrArg Prod.snd hwUsum).symm
        have hdet0 : (b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1) = 0 := by
          have h1 : d.1 - a.1 = wU b * (b.1 - a.1) := by
            have : wU a = 1 - wU b := by linarith
            rw [hd1, this]; ring
          have h2 : d.2 - a.2 = wU b * (b.2 - a.2) := by
            have : wU a = 1 - wU b := by linarith
            rw [hd2, this]; ring
          rw [h1, h2]; ring
        exact hgp a (Finset.mem_of_mem_erase haF) b (Finset.mem_of_mem_erase hbF) d hd
          hab (Finset.ne_of_mem_erase hbF) (Finset.ne_of_mem_erase haF) hdet0
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hU3
    have haF : a ∈ F := hUF (by simp)
    have hbF : b ∈ F := hUF (by simp)
    have hcF : c ∈ F := hUF (by simp)
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at hwU1 hwUsum
    refine ⟨a, Finset.mem_of_mem_erase haF, b, Finset.mem_of_mem_erase hbF,
      c, Finset.mem_of_mem_erase hcF,
      (Finset.ne_of_mem_erase haF).symm, (Finset.ne_of_mem_erase hbF).symm,
      (Finset.ne_of_mem_erase hcF).symm,
      wU a, wU b, wU c, hwUpos a (by simp), hwUpos b (by simp), hwUpos c (by simp),
      by linarith,
      by have := congrArg Prod.fst hwUsum; dsimp at this; linarith,
      by have := congrArg Prod.snd hwUsum; dsimp at this; linarith⟩
  · rintro ⟨a, ha, b, hb, c, hc, hda, hdb, hdc, w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, hd1, hd2⟩
    have ha' : a ∈ convexHull ℝ ((P : Set (ℝ × ℝ)) \ {d}) := subset_convexHull ℝ _ ⟨ha, hda.symm⟩
    have hb' : b ∈ convexHull ℝ ((P : Set (ℝ × ℝ)) \ {d}) := subset_convexHull ℝ _ ⟨hb, hdb.symm⟩
    have hc' : c ∈ convexHull ℝ ((P : Set (ℝ × ℝ)) \ {d}) := subset_convexHull ℝ _ ⟨hc, hdc.symm⟩
    let s : ℝ := w₁ + w₂
    have hs : 0 < s := add_pos hw₁ hw₂
    have hq : (w₁ / s) • a + (w₂ / s) • b ∈ convexHull ℝ ((P : Set (ℝ × ℝ)) \ {d}) :=
      convex_convexHull ℝ _ ha' hb' (div_nonneg hw₁.le hs.le) (div_nonneg hw₂.le hs.le)
        (by dsimp [s]; rw [← add_div, div_self hs.ne'])
    have hd_eq : s • ((w₁ / s) • a + (w₂ / s) • b) + w₃ • c = d := by
      apply Prod.ext
      · change s * (w₁ / s * a.1 + w₂ / s * b.1) + w₃ * c.1 = d.1
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
        linarith
      · change s * (w₁ / s * a.2 + w₂ / s * b.2) + w₃ * c.2 = d.2
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
        linarith
    exact hd_eq ▸ convex_convexHull ℝ _ hq hc' hs.le hw₃.le (by dsimp [s]; linarith)

private lemma vertex_notMem_hull_of_interior {a b c d e : ℝ × ℝ}
    (hdet : (c.1 - b.1) * (a.2 - b.2) - (c.2 - b.2) * (a.1 - b.1) ≠ 0)
    {w₁ w₂ w₃ u₁ u₂ u₃ : ℝ}
    (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hwsum : w₁ + w₂ + w₃ = 1)
    (hd1 : d.1 = w₁ * a.1 + w₂ * b.1 + w₃ * c.1)
    (hd2 : d.2 = w₁ * a.2 + w₂ * b.2 + w₃ * c.2)
    (hu₂ : 0 < u₂) (hu₃ : 0 < u₃) (husum : u₁ + u₂ + u₃ = 1)
    (he1 : e.1 = u₁ * a.1 + u₂ * b.1 + u₃ * c.1)
    (he2 : e.2 = u₁ * a.2 + u₂ * b.2 + u₃ * c.2) :
    a ∉ convexHull ℝ ({b, d, e} : Set (ℝ × ℝ)) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    (c.1 - b.1) • LinearMap.snd ℝ ℝ ℝ - (c.2 - b.2) • LinearMap.fst ℝ ℝ ℝ
  have hLb : L a - L b = (c.1 - b.1) * (a.2 - b.2) - (c.2 - b.2) * (a.1 - b.1) := by
    dsimp [L]; ring
  have hLc : L c = L b := by
    have : L c - L b = 0 := by dsimp [L]; ring
    linarith
  have hLd : L d - L b = w₁ * (L a - L b) := by
    have : L d = w₁ * L a + w₂ * L b + w₃ * L c := by dsimp [L]; rw [hd1, hd2]; ring
    rw [this, hLc]
    have : w₂ + w₃ = 1 - w₁ := by linarith
    linear_combination L b * this
  have hLe : L e - L b = u₁ * (L a - L b) := by
    have : L e = u₁ * L a + u₂ * L b + u₃ * L c := by dsimp [L]; rw [he1, he2]; ring
    rw [this, hLc]
    have : u₂ + u₃ = 1 - u₁ := by linarith
    linear_combination L b * this
  have hw1_lt : w₁ < 1 := by linarith
  have hu1_lt : u₁ < 1 := by linarith
  intro hmem
  rcases lt_or_gt_of_ne (hLb ▸ hdet) with hneg | hpos
  · have hsub : ({b, d, e} : Set (ℝ × ℝ)) ⊆ {x | L a < L x} := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; change L a < L b; linarith
      · rw [hx]; change L a < L d; nlinarith only [hLd, hneg, hw1_lt]
      · rw [hx]; change L a < L e; nlinarith only [hLe, hneg, hu1_lt]
    exact lt_irrefl (L a) (convexHull_min hsub (convex_halfSpace_gt L.isLinear (L a)) hmem)
  · have hsub : ({b, d, e} : Set (ℝ × ℝ)) ⊆ {x | L x < L a} := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; change L b < L a; linarith
      · rw [hx]; change L d < L a; nlinarith only [hLd, hpos, hw1_lt]
      · rw [hx]; change L e < L a; nlinarith only [hLe, hpos, hu1_lt]
    exact lt_irrefl (L a) (convexHull_min hsub (convex_halfSpace_lt L.isLinear (L a)) hmem)

private lemma interior_notMem_hull_of_same_side {a b d e : ℝ × ℝ} (hde : d ≠ e)
    (hsame : ((e.1 - d.1) * (a.2 - d.2) - (e.2 - d.2) * (a.1 - d.1)) *
      ((e.1 - d.1) * (b.2 - d.2) - (e.2 - d.2) * (b.1 - d.1)) > 0) :
    d ∉ convexHull ℝ ({a, b, e} : Set (ℝ × ℝ)) := by
  classical
  intro hmem
  have hcoe : (({a, b, e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = {a, b, e} := by simp
  rw [← hcoe, Finset.convexHull_eq] at hmem
  obtain ⟨w, hw0, hw1, hcm⟩ := hmem
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  let ℓ : (ℝ × ℝ) → ℝ := fun x => (e.1 - d.1) * (x.2 - d.2) - (e.2 - d.2) * (x.1 - d.1)
  have hℓe : ℓ e = 0 := by dsimp [ℓ]; ring
  have hℓa_ne : ℓ a ≠ 0 := fun h => by rw [show (e.1 - d.1) * (a.2 - d.2) - (e.2 - d.2) * (a.1 - d.1) = 0 from h, zero_mul] at hsame; linarith
  have hℓ_sum : ∑ x ∈ ({a, b, e} : Finset (ℝ × ℝ)), w x * ℓ x = 0 := by
    have hx1 : ∑ x ∈ ({a, b, e} : Finset (ℝ × ℝ)), w x * x.1 = d.1 := by
      have h := congrArg (LinearMap.fst ℝ ℝ ℝ) hcm
      simpa only [map_sum, map_smul, id_eq, LinearMap.fst_apply, smul_eq_mul] using h
    have hx2 : ∑ x ∈ ({a, b, e} : Finset (ℝ × ℝ)), w x * x.2 = d.2 := by
      have h := congrArg (LinearMap.snd ℝ ℝ ℝ) hcm
      simpa only [map_sum, map_smul, id_eq, LinearMap.snd_apply, smul_eq_mul] using h
    have hlin : ∀ x ∈ ({a, b, e} : Finset (ℝ × ℝ)),
        w x * ℓ x = (e.1 - d.1) * (w x * x.2) - (e.2 - d.2) * (w x * x.1) -
          ((e.1 - d.1) * d.2 - (e.2 - d.2) * d.1) * w x := fun x _ => by dsimp [ℓ]; ring
    rw [Finset.sum_congr rfl hlin, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hx1, hx2, hw1]
    ring
  have hne_e : ∃ x ∈ ({a, b, e} : Finset (ℝ × ℝ)), x ≠ e ∧ 0 < w x := by
    by_contra hall
    push Not at hall
    have hwe0 : ∀ x ∈ ({a, b, e} : Finset (ℝ × ℝ)), x ≠ e → w x = 0 := fun x hx hxe =>
      le_antisymm (hall x hx hxe) (hw0 x hx)
    have hwe1 : w e = 1 := by
      rw [← hw1, Finset.sum_eq_single e (fun x hx hxe => hwe0 x hx hxe) (by simp)]
    have hde_eq : e = d := by
      have h := hcm
      rw [Finset.sum_eq_single e (fun x hx hxe => by rw [hwe0 x hx hxe, zero_smul]) (by simp),
        hwe1, one_smul] at h
      exact h
    exact hde hde_eq.symm
  obtain ⟨x₀, hx₀, hx₀e, hwx₀⟩ := hne_e
  rcases lt_or_gt_of_ne hℓa_ne with ha_neg | ha_pos
  · have hb_neg : ℓ b < 0 := by nlinarith only [hsame, ha_neg]
    have hnn : ∀ x ∈ ({a, b, e} : Finset (ℝ × ℝ)), 0 ≤ -(w x * ℓ x) := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; nlinarith only [hw0 a (by simp), ha_neg]
      · rw [hx]; nlinarith only [hw0 b (by simp), hb_neg]
      · rw [hx, hℓe]; linarith
    have hzero : ∑ x ∈ ({a, b, e} : Finset (ℝ × ℝ)), -(w x * ℓ x) = 0 := by
      rw [Finset.sum_neg_distrib, hℓ_sum, neg_zero]
    have hx₀_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero x₀ hx₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀
    rcases hx₀ with hx₀ | hx₀ | hx₀
    · rw [hx₀] at hwx₀ hx₀_zero; nlinarith only [hwx₀, ha_neg, hx₀_zero]
    · rw [hx₀] at hwx₀ hx₀_zero; nlinarith only [hwx₀, hb_neg, hx₀_zero]
    · exact hx₀e hx₀
  · have hb_pos : 0 < ℓ b := by nlinarith only [hsame, ha_pos]
    have hnn : ∀ x ∈ ({a, b, e} : Finset (ℝ × ℝ)), 0 ≤ w x * ℓ x := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact mul_nonneg (hw0 a (by simp)) ha_pos.le
      · rw [hx]; exact mul_nonneg (hw0 b (by simp)) hb_pos.le
      · rw [hx, hℓe]; linarith
    have hx₀_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hℓ_sum x₀ hx₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀
    rcases hx₀ with hx₀ | hx₀ | hx₀
    · rw [hx₀] at hwx₀ hx₀_zero; nlinarith only [hwx₀, ha_pos, hx₀_zero]
    · rw [hx₀] at hwx₀ hx₀_zero; nlinarith only [hwx₀, hb_pos, hx₀_zero]
    · exact hx₀e hx₀

private lemma five_mem_cardSet_four : 5 ∈ Erdos107.cardSet 4 := by
  classical
  intro pts hpts hnontri
  let e : ℝ² ≃ₗ[ℝ] (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.piFinTwo ℝ (fun _ => ℝ))
  let S : Finset (ℝ × ℝ) := pts.image (fun p : ℝ² => (p 0, p 1))
  have hS_eq : S = pts.image e := rfl
  have hScard : S.card = 5 := by
    rw [hS_eq, Finset.card_image_of_injective _ e.injective, hpts]
  have hSgp := (nonTrilinear_iff_det pts).mp hnontri
  have hfinish : ∀ Z : Finset (ℝ × ℝ), Z ⊆ S → Z.card = 4 →
      (∀ d ∈ Z, d ∉ convexHull ℝ ((Z : Set (ℝ × ℝ)) \ {d})) →
      EuclideanGeometry.HasConvexNGon 4 (pts : Set ℝ²) := by
    intro Z hZS hZcard hZind
    let Y : Finset ℝ² := Z.image e.symm
    have hYcard : Y.card = 4 := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hZcard]
    have hYsub : (Y : Set ℝ²) ⊆ (pts : Set ℝ²) := by
      intro p hp
      obtain ⟨q, hqZ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      obtain ⟨r, hr, hre⟩ := Finset.mem_image.mp (hS_eq ▸ hZS hqZ)
      rw [← hre, e.symm_apply_apply]; exact hr
    have hYimg : Y.image (fun p : ℝ² => (p 0, p 1)) = Z := by
      change (Z.image e.symm).image e = Z
      ext q
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; simpa using hr
      · intro hq; exact ⟨e.symm q, ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩
    refine ⟨Y, hYcard, hYsub, ?_⟩
    rw [convexIndep_image_iff Y, hYimg]
    exact hZind
  let Span : Finset (Finset (ℝ × ℝ)) :=
    S.powerset.filter fun T : Finset (ℝ × ℝ) => ∀ x ∈ S, x ∈ convexHull ℝ (T : Set (ℝ × ℝ))
  have hS_in_Span : S ∈ Span :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, fun x hx => subset_convexHull ℝ _ hx⟩
  obtain ⟨T, hTSpan, hTmin⟩ := Finset.exists_min_image Span Finset.card ⟨S, hS_in_Span⟩
  obtain ⟨hTS_pow, hTcov⟩ := Finset.mem_filter.mp hTSpan
  have hTS : T ⊆ S := Finset.mem_powerset.mp hTS_pow
  have hTind : ∀ x ∈ T, x ∉ convexHull ℝ ((T : Set (ℝ × ℝ)) \ {x}) := by
    intro x hx hmem
    let T' := T.erase x
    have hT'cov : ∀ y ∈ S, y ∈ convexHull ℝ (T' : Set (ℝ × ℝ)) := by
      have hsub : (T : Set (ℝ × ℝ)) ⊆ convexHull ℝ (T' : Set (ℝ × ℝ)) := fun z hz => by
        by_cases hzx : z = x
        · subst hzx
          have hcoe : (T' : Set (ℝ × ℝ)) = (T : Set (ℝ × ℝ)) \ {z} := by simp [T']
          rwa [hcoe]
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzx, hz⟩))
      exact fun y hy => convexHull_min hsub (convex_convexHull ℝ _) (hTcov y hy)
    have hle := hTmin T' (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x T).trans hTS), hT'cov⟩)
    have hlt : T'.card < T.card := Finset.card_erase_lt_of_mem hx
    omega
  have hTcard_ge3 : 3 ≤ T.card := by
    by_contra hlt
    have hle2 : T.card ≤ 2 := by omega
    interval_cases htc : T.card
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have := hTcov x hx
      rw [Finset.card_eq_zero.mp htc, Finset.coe_empty, convexHull_empty] at this
      exact this
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp htc
      have hsub : S ⊆ {a} := fun x hx => Finset.mem_singleton.mpr
        (by simpa [convexHull_singleton] using hTcov x hx)
      have := Finset.card_le_card hsub; simp [hScard] at this
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp htc
      have hne : (S \ {a, b}).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
        not_lt.mpr (Finset.card_le_card hsub) (by simp [hab, hScard])
      obtain ⟨c, hc⟩ := hne
      obtain ⟨hcS, hcab⟩ := Finset.mem_sdiff.mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
      have hc_aff : c ∈ affineSpan ℝ ({a, b} : Set (ℝ × ℝ)) := by
        simpa using convexHull_subset_affineSpan _ (hTcov c hcS)
      have hcol : Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
        have hset : ({a, b, c} : Set (ℝ × ℝ)) = insert c ({a, b} : Set (ℝ × ℝ)) := by
          ext x; simp [or_comm, or_left_comm]
        rw [hset, collinear_insert_iff_of_mem_affineSpan hc_aff]
        exact collinear_pair ℝ a b
      exact hSgp a (hTS (by simp)) b (hTS (by simp)) c hcS hab (Ne.symm hcab.2) (Ne.symm hcab.1)
        ((det_eq_zero_iff_collinear a b c).mpr hcol)
  by_cases h4 : 4 ≤ T.card
  · obtain ⟨Z, hZT, hZcard⟩ := Finset.exists_subset_card_eq h4
    refine hfinish Z (hZT.trans hTS) hZcard fun d hd hmem =>
      hTind d (hZT hd) (convexHull_mono (Set.sdiff_subset_sdiff_left (by exact_mod_cast hZT)) hmem)
  · have hT3 : T.card = 3 := by omega
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    have hrest_card : (S \ {a, b, c}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hTS, hScard, hT3]
    obtain ⟨d, e, hde, hrest⟩ := Finset.card_eq_two.mp hrest_card
    obtain ⟨hdS, hdnot⟩ := Finset.mem_sdiff.mp (hrest ▸ by simp : d ∈ S \ {a, b, c})
    obtain ⟨heS, henot⟩ := Finset.mem_sdiff.mp (hrest ▸ by simp : e ∈ S \ {a, b, c})
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdnot henot
    have haS : a ∈ S := hTS (by simp)
    have hbS : b ∈ S := hTS (by simp)
    have hcS : c ∈ S := hTS (by simp)
    have hdecomp : ∀ x ∈ ({d, e} : Finset (ℝ × ℝ)),
        ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
          x.1 = w₁ * a.1 + w₂ * b.1 + w₃ * c.1 ∧
          x.2 = w₁ * a.2 + w₂ * b.2 + w₃ * c.2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hxS : x ∈ S := by rcases hx with rfl | rfl <;> assumption
      have hxnot : x ≠ a ∧ x ≠ b ∧ x ≠ c := by rcases hx with rfl | rfl <;> assumption
      have h4sub : ({a, b, c, x} : Finset (ℝ × ℝ)) ⊆ S := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      have h4gp : ∀ p ∈ ({a, b, c, x} : Finset (ℝ × ℝ)),
          ∀ q ∈ ({a, b, c, x} : Finset (ℝ × ℝ)),
          ∀ r ∈ ({a, b, c, x} : Finset (ℝ × ℝ)), p ≠ q → q ≠ r → p ≠ r →
          (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ≠ 0 :=
        fun p hp q hq r hr => hSgp p (h4sub hp) q (h4sub hq) r (h4sub hr)
      have hmem : x ∈ convexHull ℝ ((({a, b, c, x} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {x}) := by
        have hsub : (({a, b, c} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
            (({a, b, c, x} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {x} := fun y hy => by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl
          · exact ⟨by simp, hxnot.1.symm⟩
          · exact ⟨by simp, hxnot.2.1.symm⟩
          · exact ⟨by simp, hxnot.2.2.symm⟩
        exact convexHull_mono hsub (hTcov x hxS)
      obtain ⟨p, hp, q, hq, r, hr, hxp, hxq, hxr, w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hx1, hx2⟩ :=
        (mem_convexHull_iff_barycentric h4gp (by simp)).mp hmem
      have hpair_ne : ∀ {u v : ℝ × ℝ}, u ∈ ({a, b, c, x} : Finset (ℝ × ℝ)) →
          v ∈ ({a, b, c, x} : Finset (ℝ × ℝ)) → x ≠ u → x ≠ v →
          ∀ {t : ℝ}, x.1 - u.1 = t * (v.1 - u.1) → x.2 - u.2 = t * (v.2 - u.2) → False := by
        intro u v hu hv hxu hxv t h1 h2
        by_cases huv : u = v
        · subst huv; exact hxu (Prod.ext (by linarith) (by linarith))
        · exact h4gp u hu v hv x (by simp) huv hxv.symm hxu.symm (by rw [h1, h2]; ring)
      have hpq : p ≠ q := fun heq => by
        subst heq
        exact hpair_ne hp hr hxp hxr (t := w₃)
          (by linear_combination hx1 + p.1 * hwsum)
          (by linear_combination hx2 + p.2 * hwsum)
      have hpr : p ≠ r := fun heq => by
        subst heq
        exact hpair_ne hp hq hxp hxq (t := w₂)
          (by linear_combination hx1 + p.1 * hwsum)
          (by linear_combination hx2 + p.2 * hwsum)
      have hqr : q ≠ r := fun heq => by
        subst heq
        exact hpair_ne hp hq hxp hxq (t := w₂ + w₃)
          (by linear_combination hx1 + p.1 * hwsum)
          (by linear_combination hx2 + p.2 * hwsum)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl | rfl
      all_goals first
        | exact (hxp rfl).elim | exact (hxq rfl).elim | exact (hxr rfl).elim
        | exact (hpq rfl).elim | exact (hpr rfl).elim | exact (hqr rfl).elim
        | exact ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hx1, hx2⟩
        | exact ⟨w₁, w₃, w₂, hw₁, hw₃, hw₂, by linarith, by linarith, by linarith⟩
        | exact ⟨w₂, w₁, w₃, hw₂, hw₁, hw₃, by linarith, by linarith, by linarith⟩
        | exact ⟨w₃, w₁, w₂, hw₃, hw₁, hw₂, by linarith, by linarith, by linarith⟩
        | exact ⟨w₂, w₃, w₁, hw₂, hw₃, hw₁, by linarith, by linarith, by linarith⟩
        | exact ⟨w₃, w₂, w₁, hw₃, hw₂, hw₁, by linarith, by linarith, by linarith⟩
    obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hd1, hd2⟩ := hdecomp d (by simp)
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, husum, he1, he2⟩ := hdecomp e (by simp)
    have hquad : ∀ {x y z : ℝ × ℝ} {wx wy wz ux uy uz : ℝ},
        x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
        d ≠ x → d ≠ y → e ≠ x → e ≠ y →
        0 < wx → 0 < wy → 0 < wz → wx + wy + wz = 1 →
        d.1 = wx * x.1 + wy * y.1 + wz * z.1 → d.2 = wx * x.2 + wy * y.2 + wz * z.2 →
        0 < ux → 0 < uy → 0 < uz → ux + uy + uz = 1 →
        e.1 = ux * x.1 + uy * y.1 + uz * z.1 → e.2 = ux * x.2 + uy * y.2 + uz * z.2 →
        ((e.1 - d.1) * (x.2 - d.2) - (e.2 - d.2) * (x.1 - d.1)) *
          ((e.1 - d.1) * (y.2 - d.2) - (e.2 - d.2) * (y.1 - d.1)) > 0 →
        EuclideanGeometry.HasConvexNGon 4 (pts : Set ℝ²) := by
      intro x y z wx wy wz ux uy uz hxS hyS hzS hxy hxz hyz hdx hdy hex hey
        hwx hwy hwz hws hxd1 hxd2 hux huy huz hus hxe1 hxe2 hsame
      have hZsub : ({x, y, d, e} : Finset (ℝ × ℝ)) ⊆ S := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      have hZcard : ({x, y, d, e} : Finset (ℝ × ℝ)).card = 4 := by
        simp [hxy, hdx.symm, hex.symm, hdy.symm, hey.symm, hde]
      refine hfinish {x, y, d, e} hZsub hZcard fun p hp => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp | hp | hp | hp
      · rw [hp]
        have hdiff : (({x, y, d, e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {x} ⊆ {y, d, e} := by
          intro q ⟨hq, hqx⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [Set.mem_singleton_iff] at hqx
          rcases hq with rfl | rfl | rfl | rfl
          · exact (hqx rfl).elim
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        exact fun h => vertex_notMem_hull_of_interior (w₁ := wx) (u₁ := ux)
          (hSgp y hyS z hzS x hxS hyz hxz.symm hxy.symm)
          hwy hwz hws hxd1 hxd2 huy huz hus hxe1 hxe2 (convexHull_mono hdiff h)
      · rw [hp]
        have hdiff : (({x, y, d, e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {y} ⊆ {x, d, e} := by
          intro q ⟨hq, hqy⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [Set.mem_singleton_iff] at hqy
          rcases hq with rfl | rfl | rfl | rfl
          · exact Set.mem_insert _ _
          · exact (hqy rfl).elim
          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        exact fun h => vertex_notMem_hull_of_interior (w₁ := wy) (u₁ := uy)
          (hSgp x hxS z hzS y hyS hxz hyz.symm hxy)
          hwx hwz (by linarith) (by linarith) (by linarith) hux huz (by linarith)
          (by linarith) (by linarith) (convexHull_mono hdiff h)
      · rw [hp]
        have hdiff : (({x, y, d, e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {d} ⊆ {x, y, e} := by
          intro q ⟨hq, hqd⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [Set.mem_singleton_iff] at hqd
          rcases hq with rfl | rfl | rfl | rfl
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · exact (hqd rfl).elim
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        exact fun h => interior_notMem_hull_of_same_side hde hsame (convexHull_mono hdiff h)
      · rw [hp]
        have hdiff : (({x, y, d, e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {e} ⊆ {x, y, d} := by
          intro q ⟨hq, hqe⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [Set.mem_singleton_iff] at hqe
          rcases hq with rfl | rfl | rfl | rfl
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          · exact (hqe rfl).elim
        have hsame_e : ((d.1 - e.1) * (x.2 - e.2) - (d.2 - e.2) * (x.1 - e.1)) *
            ((d.1 - e.1) * (y.2 - e.2) - (d.2 - e.2) * (y.1 - e.1)) > 0 := by
          have h1 : (d.1 - e.1) * (x.2 - e.2) - (d.2 - e.2) * (x.1 - e.1) =
              -((e.1 - d.1) * (x.2 - d.2) - (e.2 - d.2) * (x.1 - d.1)) := by ring
          have h2 : (d.1 - e.1) * (y.2 - e.2) - (d.2 - e.2) * (y.1 - e.1) =
              -((e.1 - d.1) * (y.2 - d.2) - (e.2 - d.2) * (y.1 - d.1)) := by ring
          rw [h1, h2, neg_mul_neg]; exact hsame
        exact fun h => interior_notMem_hull_of_same_side hde.symm hsame_e (convexHull_mono hdiff h)
    let ℓ : (ℝ × ℝ) → ℝ := fun x => (e.1 - d.1) * (x.2 - d.2) - (e.2 - d.2) * (x.1 - d.1)
    have hℓa : ℓ a ≠ 0 := hSgp d hdS e heS a haS hde henot.1 hdnot.1
    have hℓb : ℓ b ≠ 0 := hSgp d hdS e heS b hbS hde henot.2.1 hdnot.2.1
    have hℓc : ℓ c ≠ 0 := hSgp d hdS e heS c hcS hde henot.2.2 hdnot.2.2
    rcases lt_or_gt_of_ne hℓa with ha' | ha' <;>
      rcases lt_or_gt_of_ne hℓb with hb' | hb' <;>
      rcases lt_or_gt_of_ne hℓc with hc' | hc'
    · exact hquad haS hbS hcS hab hac hbc hdnot.1 hdnot.2.1 henot.1 henot.2.1
        hw₁ hw₂ hw₃ hwsum hd1 hd2 hu₁ hu₂ hu₃ husum he1 he2 (mul_pos_of_neg_of_neg ha' hb')
    · exact hquad haS hbS hcS hab hac hbc hdnot.1 hdnot.2.1 henot.1 henot.2.1
        hw₁ hw₂ hw₃ hwsum hd1 hd2 hu₁ hu₂ hu₃ husum he1 he2 (mul_pos_of_neg_of_neg ha' hb')
    · exact hquad haS hcS hbS hac hab hbc.symm hdnot.1 hdnot.2.2 henot.1 henot.2.2
        hw₁ hw₃ hw₂ (by linarith) (by linarith) (by linarith)
        hu₁ hu₃ hu₂ (by linarith) (by linarith) (by linarith) (mul_pos_of_neg_of_neg ha' hc')
    · exact hquad hbS hcS haS hbc hab.symm hac.symm hdnot.2.1 hdnot.2.2 henot.2.1 henot.2.2
        hw₂ hw₃ hw₁ (by linarith) (by linarith) (by linarith)
        hu₂ hu₃ hu₁ (by linarith) (by linarith) (by linarith) (mul_pos hb' hc')
    · exact hquad hbS hcS haS hbc hab.symm hac.symm hdnot.2.1 hdnot.2.2 henot.2.1 henot.2.2
        hw₂ hw₃ hw₁ (by linarith) (by linarith) (by linarith)
        hu₂ hu₃ hu₁ (by linarith) (by linarith) (by linarith) (mul_pos_of_neg_of_neg hb' hc')
    · exact hquad haS hcS hbS hac hab hbc.symm hdnot.1 hdnot.2.2 henot.1 henot.2.2
        hw₁ hw₃ hw₂ (by linarith) (by linarith) (by linarith)
        hu₁ hu₃ hu₂ (by linarith) (by linarith) (by linarith) (mul_pos ha' hc')
    · exact hquad haS hbS hcS hab hac hbc hdnot.1 hdnot.2.1 henot.1 henot.2.1
        hw₁ hw₂ hw₃ hwsum hd1 hd2 hu₁ hu₂ hu₃ husum he1 he2 (mul_pos ha' hb')
    · exact hquad haS hbS hcS hab hac hbc hdnot.1 hdnot.2.1 henot.1 henot.2.1
        hw₁ hw₂ hw₃ hwsum hd1 hd2 hu₁ hu₂ hu₃ husum he1 he2 (mul_pos ha' hb')

private lemma f_four_eq : Erdos107.f 4 = 5 := by
  classical
  have hub : Erdos107.f 4 ≤ 5 := Nat.sInf_le five_mem_cardSet_four
  have hlb : 5 ≤ Erdos107.f 4 := by
    have hf : Erdos107.f 4 ∈ Erdos107.cardSet 4 := Nat.sInf_mem ⟨5, five_mem_cardSet_four⟩
    by_contra! hlt
    let e : ℝ² ≃ₗ[ℝ] (ℝ × ℝ) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.piFinTwo ℝ (fun _ => ℝ))
    let Q : Finset (ℝ × ℝ) := {(0, 0), (3, 0), (0, 3), (1, 1)}
    have hQcard : Q.card = 4 := by
      have h1 : (0, (0 : ℝ)) ∉ ({(3, 0), (0, 3), (1, 1)} : Finset (ℝ × ℝ)) := by simp [Prod.ext_iff]
      have h2 : (3, (0 : ℝ)) ∉ ({(0, 3), (1, 1)} : Finset (ℝ × ℝ)) := by simp [Prod.ext_iff]
      have h3 : (0, (3 : ℝ)) ∉ ({(1, 1)} : Finset (ℝ × ℝ)) := by simp [Prod.ext_iff]
      simp [Q, h1, h2, h3]
    have hQgp : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → b ≠ c → a ≠ c →
        (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := by
      intro a ha b hb c hc hab hbc hac
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl
      all_goals first | exact (hab rfl).elim | exact (hbc rfl).elim | exact (hac rfl).elim | norm_num
    let X : Finset ℝ² := Q.image e.symm
    have hXcard : X.card = 4 := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hQcard]
    have hXimg : X.image (fun p : ℝ² => (p 0, p 1)) = Q := by
      change (Q.image e.symm).image e = Q
      ext q
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; simpa using hr
      · intro hq; exact ⟨e.symm q, ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩
    have hXnt : EuclideanGeometry.NonTrilinear (X : Set ℝ²) := by
      rw [nonTrilinear_iff_det X, hXimg]; exact hQgp
    obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq (show Erdos107.f 4 ≤ X.card by omega)
    obtain ⟨Y, hYcard, hYsub, hYind⟩ := hf X' hX'card (Set.Triplewise.mono hX'sub hXnt)
    have hYeq : Y = X := Finset.eq_of_subset_of_card_le (fun p hp => hX'sub (hYsub hp)) (by omega)
    subst hYeq
    rw [convexIndep_image_iff X, hXimg] at hYind
    have hmem : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ((Q : Set (ℝ × ℝ)) \ {(1, 1)}) := by
      rw [mem_convexHull_iff_barycentric hQgp (by simp [Q])]
      refine ⟨(0, 0), by simp [Q], (3, 0), by simp [Q], (0, 3), by simp [Q],
        by simp [Prod.ext_iff], by simp [Prod.ext_iff], by simp [Prod.ext_iff],
        1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    exact hYind (1, 1) (by simp [Q]) hmem
  exact le_antisymm hub hlb

end

theorem main : H1 → H2 → type_of% @Erdos107.erdos_107 := by
  intro h1 h2 n hn
  by_cases hn3 : n = 3
  · subst hn3; simpa using Erdos107.f_three_eq
  by_cases hn4 : n = 4
  · subst hn4; simpa using f_four_eq
  have hn5 : 5 ≤ n := by omega
  let e : ℝ² ≃ₗ[ℝ] (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.piFinTwo ℝ (fun _ => ℝ))
  have hmem : 2 ^ (n - 2) + 1 ∈ Erdos107.cardSet n := by
    intro pts hpts hnontri
    let S : Finset (ℝ × ℝ) := pts.image (fun p : ℝ² => (p 0, p 1))
    have hS_eq : S = pts.image e := rfl
    have hScard : S.card = 2 ^ (n - 2) + 1 := by
      rw [hS_eq, Finset.card_image_of_injective _ e.injective, hpts]
    have hSgp := (nonTrilinear_iff_det pts).mp hnontri
    obtain ⟨Z, hZS, hZcard, hZno⟩ := h2 n hn5 S hScard hSgp
    let Y : Finset ℝ² := Z.image e.symm
    have hYcard : Y.card = n := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hZcard]
    have hYsub : (Y : Set ℝ²) ⊆ (pts : Set ℝ²) := by
      intro p hp
      obtain ⟨q, hqZ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      obtain ⟨r, hr, hre⟩ := Finset.mem_image.mp (hS_eq ▸ hZS hqZ)
      rw [← hre, e.symm_apply_apply]; exact hr
    have hYimg : Y.image (fun p : ℝ² => (p 0, p 1)) = Z := by
      change (Z.image e.symm).image e = Z
      ext q
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; simpa using hr
      · intro hq; exact ⟨e.symm q, ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩
    refine ⟨Y, hYcard, hYsub, ?_⟩
    rw [convexIndep_image_iff Y, hYimg]
    have hZgp : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, a ≠ b → b ≠ c → a ≠ c →
        (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 :=
      fun a ha b hb c hc => hSgp a (hZS ha) b (hZS hb) c (hZS hc)
    intro d hd hconv
    obtain ⟨a, ha, b, hb, c, hc, hda, hdb, hdc, w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hd1, hd2⟩ :=
      (mem_convexHull_iff_barycentric hZgp hd).mp hconv
    exact hZno ⟨a, ha, b, hb, c, hc, d, hd, hda, hdb, hdc, w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hd1, hd2⟩
  have hub : Erdos107.f n ≤ 2 ^ (n - 2) + 1 := Nat.sInf_le hmem
  have hlb : 2 ^ (n - 2) + 1 ≤ Erdos107.f n := by
    have hf : Erdos107.f n ∈ Erdos107.cardSet n := Nat.sInf_mem ⟨_, hmem⟩
    by_contra! hlt
    obtain ⟨S, hScard, hSgp, hSbar⟩ := h1 n hn5
    let X : Finset ℝ² := S.image e.symm
    have hXcard : X.card = 2 ^ (n - 2) := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hScard]
    have hXimg : X.image (fun p : ℝ² => (p 0, p 1)) = S := by
      change (S.image e.symm).image e = S
      ext q
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; simpa using hr
      · intro hq; exact ⟨e.symm q, ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩
    have hXnt : EuclideanGeometry.NonTrilinear (X : Set ℝ²) := by
      rw [nonTrilinear_iff_det X, hXimg]; exact hSgp
    obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq (show Erdos107.f n ≤ X.card by omega)
    obtain ⟨Y, hYcard, hYsub, hYind⟩ := hf X' hX'card (Set.Triplewise.mono hX'sub hXnt)
    let Z : Finset (ℝ × ℝ) := Y.image (fun p : ℝ² => (p 0, p 1))
    have hZ_eq : Z = Y.image e := rfl
    have hZsub : Z ⊆ S := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hZ_eq ▸ hq)
      rw [← hXimg]
      exact Finset.mem_image_of_mem (fun p : ℝ² => (p 0, p 1)) (hX'sub (hYsub hp))
    have hZcard : Z.card = n := by
      rw [hZ_eq, Finset.card_image_of_injective _ e.injective, hYcard]
    have hZgp : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, a ≠ b → b ≠ c → a ≠ c →
        (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 :=
      fun a ha b hb c hc => hSgp a (hZsub ha) b (hZsub hb) c (hZsub hc)
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hda, hdb, hdc, w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hd1, hd2⟩ :=
      hSbar Z hZsub hZcard
    rw [convexIndep_image_iff Y] at hYind
    exact hYind d hd ((mem_convexHull_iff_barycentric hZgp hd).mpr
      ⟨a, ha, b, hb, c, hc, hda, hdb, hdc, w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hd1, hd2⟩)
  exact le_antisymm hub hlb

end OMA.R_Erdos107_erdos_107_R3
