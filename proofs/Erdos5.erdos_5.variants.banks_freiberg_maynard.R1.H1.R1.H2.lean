import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1

/-!
# Proof of Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H2

Formalizes Banks–Freiberg–Maynard (2016) Lemma 5.2 (Erdős–Rankin covering on `[1, z]` with
growing sieve bound `W = ⌊min (c / 2) 0.1 * log y⌋₊`, greedy block selection for `h`,
Rankin's trick for smooth/Z-power numbers, Mertens lower bound on `(W, y/8]`, and greedy
distinct-prime matching in `(y/8, y] \ {Z}`).
-/

namespace OMA_Erdos5_BFM_H2

open scoped Classical
open Filter Real Finset

/- ### Section 1: Selberg's sieve and primes in short intervals (`q = 1`) -/

private noncomputable def hFun {ι : Type*} (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

private noncomputable def selbergG {ι : Type*} (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

private noncomputable def selbergWeight {ι : Type*} (g : ι → ℝ) (D : Finset (Finset ι))
    (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

private theorem sum_interval_neg_one_pow {ι : Type*} [DecidableEq ι] {U T : Finset ι}
    (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

private theorem hFun_pos {ι : Type*} {Q : Finset ι} {g : ι → ℝ} (hg0 : ∀ p ∈ Q, 0 < g p)
    (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) : 0 < hFun g p :=
  div_pos (hg0 p hp) (by linarith [hg1 p hp])

private theorem prod_hFun_pos {ι : Type*} {Q : Finset ι} {g : ι → ℝ} (hg0 : ∀ p ∈ Q, 0 < g p)
    (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι} (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

private theorem one_le_selbergG {ι : Type*} {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

private theorem selbergWeight_mul_prod {ι : Type*} {Q : Finset ι} {g : ι → ℝ}
    {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

private theorem selbergY {ι : Type*} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
    {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

private theorem prod_union_eq {ι : Type*} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    exact ⟨fun h => h.2, fun h => ⟨h.1.trans h₁, h⟩⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

private theorem selberg_mainTerm {ι : Type*} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
    {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U _
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

private theorem abs_selbergWeight_le {ι : Type*} {Q : Finset ι} {g : ι → ℝ}
    {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have hsum_nn : 0 ≤ ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p :=
    sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1)
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G), abs_of_nonneg hsum_nn]
    change (∏ p ∈ S, (g p)⁻¹) / G * (∑ T ∈ D with S ⊆ T, hp T) =
      (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

private theorem selbergWeight_empty {ι : Type*} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
    {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

private theorem selberg_sieve_abstract {ι α : Type*} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
    {D : Finset (Finset ι)} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

private theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ}
    (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by simp_rw [hfun]
    rw [this]; ring

private theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1; congr 1; funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]; push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]

private theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p)
    (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, Nat.div_lt_of_lt_mul hr.1⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _; simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      exact Prod.ext (by simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1])
        (by simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add])
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

private theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ}
    (hm : 0 < m) (hpm : Nat.Coprime p m) (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) :=
    filter_congr fun t _ => hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩; rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩; exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

private theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS,
      card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := fun n =>
      forall₂_congr fun q hq => by
        have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
        rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := fun t => by
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;>
          (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

private noncomputable def omegaS (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

private noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

private theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omegaS C p : ℝ) / p)| ≤ ∏ p ∈ S, (omegaS C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := fun n =>
    forall₂_congr fun q hq => by
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omegaS C p : ℝ) := by
    have e : ∏ i ∈ S, omegaS C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

private theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omegaS C p) (hω1 : ∀ p ∈ Q, omegaS C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omegaS C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omegaS C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omegaS C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omegaS C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n; simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]; exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n; simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by exact_mod_cast hc
  rw [hc']; exact k2

private theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} :
    ∀ S ∈ levelFamily Q z, S ⊆ Q := fun S hS => mem_powerset.mp (mem_filter.mp hS).1

private theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

private theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) :
    ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

private theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q)
    (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

private theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

private theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)}
    (hDQ : ∀ S ∈ D, S ⊆ Q) {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) :
    selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

private theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

private theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := fun m hm => by
    simp only [F, mem_filter, mem_Ico] at hm; exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm; obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [Finset.mem_pi]; intro p hp; simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm; obtain ⟨h0, -, hpf⟩ := hF m hm; simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) := (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

private theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := fun m hm => by
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => hQz p (Nat.prime_of_mem_primeFactors hp)
        (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hm.2),
      lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

private theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hlog : Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
    obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
    have h := log_add_one_le_harmonic n
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
    rw [e]; simpa using h
  exact hlog.trans (harmonic_le_selbergG Q hQ z hQz)

private theorem primes_Ioc_le (X Y z : ℕ) (hz : 2 ≤ z) :
    (((Finset.Ioc X (X + Y)).filter Nat.Prime).card : ℝ)
      ≤ (z : ℝ) + ((Y + 2 : ℕ) : ℝ) / Real.log z + (z : ℝ) ^ 2 := by
  set Q := (range z).filter Nat.Prime
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.two_le
  have hQ0 : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hp').2).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ X + j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := fun ℓ n => by
    simp only [C]
    have e : X + n = (X + n % ℓ) + ℓ * (n / ℓ) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omegaS C ℓ = 1 := fun ℓ hℓ => by
    have hℓp := (mem_filter.mp hℓ).2
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have hsh := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos (Nat.coprime_one_left ℓ) hP X
    have hsh' : ((range ℓ).filter (fun t => ℓ ∣ X + t)).card = ((range ℓ).filter (fun t => ℓ ∣ t)).card := by
      simpa using hsh
    unfold omegaS; simp only [C]; rw [hsh']
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t; simp only [mem_filter, mem_range, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Nat.eq_zero_of_dvd_of_lt h2 h1, fun h => h ▸ ⟨hℓp.pos, dvd_zero ℓ⟩⟩
    rw [e, card_singleton]
  have hω0 : ∀ p ∈ Q, 0 < omegaS C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omegaS C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue (Y + 2) Q hQ0 hQc C hper hω0 hω1
    (levelFamily Q z) levelFamily_subset (levelFamily_down hQ0) (empty_mem_levelFamily hz)
  have hG : selbergG (fun p => (omegaS C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  have hrem : ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omegaS C p : ℝ)
      ≤ (z : ℝ) ^ 2 := by
    have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
        ∏ p ∈ S₁ ∪ S₂, (omegaS C p : ℝ) = 1 := fun S₁ h₁ S₂ h₂ =>
      prod_eq_one fun p hp => by
        rw [hω p (union_subset (levelFamily_subset S₁ h₁) (levelFamily_subset S₂ h₂) hp)]; simp
    calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omegaS C p : ℝ)
        = ∑ _S₁ ∈ levelFamily Q z, ∑ _S₂ ∈ levelFamily Q z, (1 : ℝ) :=
          sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
      _ = ((levelFamily Q z).card : ℝ) ^ 2 := by simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast card_levelFamily_le hQ2 hQc z) 2
  have hGz : Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    log_le_selbergG Q (fun p hp => (mem_filter.mp hp).2) z (by omega)
      fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩
  have hlog_pos : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hdiv : ((Y + 2 : ℕ) : ℝ) / selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
      ≤ ((Y + 2 : ℕ) : ℝ) / Real.log z :=
    div_le_div_of_nonneg_left (by positivity) hlog_pos hGz
  set A := (Finset.Ioc X (X + Y)).filter Nat.Prime
  set B := (range (Y + 2)).filter (fun j => (X + j).Prime ∧ z ≤ X + j)
  have hsub : A ⊆ (range z).filter Nat.Prime ∪ B.image (fun j => X + j) := by
    intro p hp
    simp only [A, mem_filter, mem_Ioc] at hp
    rw [mem_union]
    by_cases hpz : p < z
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hpz, hp.2⟩)
    · refine Or.inr (mem_image.mpr ⟨p - X, ?_, Nat.add_sub_cancel' hp.1.1.le⟩)
      simp only [B, mem_filter, mem_range, Nat.add_sub_cancel' hp.1.1.le]
      exact ⟨by omega, hp.2, by omega⟩
  have hBsub : B ⊆ (range (Y + 2)).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcardA : (A.card : ℝ) ≤ (z : ℝ) + (B.card : ℝ) := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((range z).filter Nat.Prime).card ≤ z := (card_filter_le _ _).trans (card_range z).le
    have h3 := card_image_le (s := B) (f := fun j => X + j)
    exact_mod_cast h1.trans (Nat.add_le_add h2 h3)
  have hcardB : (B.card : ℝ) ≤ (((range (Y + 2)).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hBsub
  have hle1 : (A.card : ℝ) ≤ (z : ℝ) + (((range (Y + 2)).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) :=
    hcardA.trans (add_le_add le_rfl hcardB)
  have hkey1 : (((range (Y + 2)).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) ≤
      ((Y + 2 : ℕ) : ℝ) / selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) + (z : ℝ) ^ 2 :=
    (by convert key : (((range (Y + 2)).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) ≤
      ((Y + 2 : ℕ) : ℝ) / selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) +
        ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omegaS C p : ℝ)).trans
      (add_le_add le_rfl hrem)
  have hle2 : (((range (Y + 2)).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) ≤
      ((Y + 2 : ℕ) : ℝ) / Real.log z + (z : ℝ) ^ 2 :=
    hkey1.trans (add_le_add hdiv le_rfl)
  exact (hle1.trans (add_le_add le_rfl hle2)).trans_eq (by ring)

private lemma omegaS_linear (ℓ r p : ℕ) (hℓ : ℓ.Prime) (hp : p.Prime) (hne : ℓ ≠ p) :
    ((range ℓ).filter (fun j => ℓ ∣ r + p * j)).card = 1 := by
  have hcop : Nat.Coprime p ℓ := (Nat.coprime_primes hp hℓ).mpr hne.symm
  let f : ℕ → ℕ := fun j => (r + p * j) % ℓ
  have hinj : Set.InjOn f (range ℓ) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_range] at ha hb
    have hmod : ∀ x y : ℕ, x < ℓ → y < ℓ → y ≤ x → (r + p * x) % ℓ = (r + p * y) % ℓ → x = y := by
      intro x y hx hy hyx hxy
      have hmle : p * y ≤ p * x := Nat.mul_le_mul_left p hyx
      have hdvd : ℓ ∣ (r + p * x) - (r + p * y) :=
        (Nat.modEq_iff_dvd' (by omega)).mp hxy.symm
      have heq : (r + p * x) - (r + p * y) = p * (x - y) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [heq] at hdvd
      have hdvd' : ℓ ∣ x - y := hcop.symm.dvd_of_dvd_mul_left hdvd
      rcases Nat.eq_zero_or_pos (x - y) with h0 | hpos
      · omega
      · have hle : ℓ ≤ x - y := Nat.le_of_dvd hpos hdvd'
        omega
    rcases le_total b a with hba | hab'
    · exact hmod a b ha hb hba hab
    · exact (hmod b a hb ha hab' hab.symm).symm
  have hsub : (range ℓ).image f ⊆ range ℓ := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (Nat.mod_lt _ hℓ.pos)
  have heq : (range ℓ).image f = range ℓ :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj])
  have h0mem : 0 ∈ (range ℓ).image f := by rw [heq]; exact mem_range.mpr hℓ.pos
  obtain ⟨j₀, hj₀, hf0⟩ := mem_image.mp h0mem
  have hfilt : (range ℓ).filter (fun j => ℓ ∣ r + p * j) = {j₀} := by
    ext j
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hj, hdvd⟩
      have hfj : f j = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
      exact hinj hj hj₀ (hfj.trans hf0.symm)
    · rintro rfl
      exact ⟨hj₀, Nat.dvd_iff_mod_eq_zero.mpr hf0⟩
  rw [hfilt, card_singleton]

private theorem primes_Ioc_AP_le (X p r z : ℕ) (hp : p.Prime) (hz : 2 ≤ z) :
    (((Finset.Ioc 0 X).filter (fun q => q.Prime ∧ q % p = r)).card : ℝ)
      ≤ (z : ℝ) + 2 * ((X / p + 2 : ℕ) : ℝ) / Real.log z + (z : ℝ) ^ 2 := by
  have hlog_pos : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  by_cases hr : r < p
  swap
  · have hemp : (Finset.Ioc 0 X).filter (fun q => q.Prime ∧ q % p = r) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro q hq
      have hlt : q % p < p := Nat.mod_lt q hp.pos
      have heq := (mem_filter.mp hq).2.2
      omega
    rw [hemp, card_empty, Nat.cast_zero]
    positivity
  set Y : ℕ := X / p
  set Qall := (range z).filter Nat.Prime
  set Q := Qall.erase p
  have hQall2 : ∀ ℓ ∈ Qall, 2 ≤ ℓ := fun ℓ hℓ => (mem_filter.mp hℓ).2.two_le
  have hQ2 : ∀ ℓ ∈ Q, 2 ≤ ℓ := fun ℓ hℓ => hQall2 ℓ (mem_of_mem_erase hℓ)
  have hQ0 : ∀ ℓ ∈ Q, 0 < ℓ := fun ℓ hℓ => by have := hQ2 ℓ hℓ; omega
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun ℓ hℓ ℓ' hℓ' hne =>
    (Nat.coprime_primes (mem_filter.mp (mem_of_mem_erase hℓ)).2
      (mem_filter.mp (mem_of_mem_erase hℓ')).2).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + p * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := fun ℓ n => by
    simp only [C]
    have e : r + p * n = (r + p * (n % ℓ)) + ℓ * (p * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right ℓ _)
  have hω : ∀ ℓ ∈ Q, omegaS C ℓ = 1 := fun ℓ hℓ => by
    have hmem := mem_erase.mp hℓ
    unfold omegaS C
    convert omegaS_linear ℓ r p (mem_filter.mp hmem.2).2 hp hmem.1
  have hω0 : ∀ ℓ ∈ Q, 0 < omegaS C ℓ := fun ℓ hℓ => by rw [hω ℓ hℓ]; omega
  have hω1 : ∀ ℓ ∈ Q, omegaS C ℓ < ℓ := fun ℓ hℓ => by rw [hω ℓ hℓ]; exact hQ2 ℓ hℓ
  have key := selberg_residue (Y + 2) Q hQ0 hQc C hper hω0 hω1 (levelFamily Q z)
    levelFamily_subset (levelFamily_down hQ0) (empty_mem_levelFamily hz)
  have hG : selbergG (fun ℓ : ℕ => (omegaS C ℓ : ℝ) / ℓ) (levelFamily Q z)
      = selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun ℓ hℓ => by rw [hω ℓ hℓ]; simp
  rw [hG] at key
  have hrem : ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ ℓ ∈ S₁ ∪ S₂, (omegaS C ℓ : ℝ)
      ≤ (z : ℝ) ^ 2 := by
    have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
        ∏ ℓ ∈ S₁ ∪ S₂, (omegaS C ℓ : ℝ) = 1 := fun S₁ h₁ S₂ h₂ =>
      prod_eq_one fun ℓ hℓ => by
        rw [hω ℓ (union_subset (levelFamily_subset S₁ h₁) (levelFamily_subset S₂ h₂) hℓ)]; simp
    calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ ℓ ∈ S₁ ∪ S₂, (omegaS C ℓ : ℝ)
        = ∑ _S₁ ∈ levelFamily Q z, ∑ _S₂ ∈ levelFamily Q z, (1 : ℝ) :=
          sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
      _ = ((levelFamily Q z).card : ℝ) ^ 2 := by simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast card_levelFamily_le hQ2 hQc z) 2
  have hGall : selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Qall z)
      ≤ 2 * selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Q z) := by
    set g : ℕ → ℝ := fun ℓ => 1 / (ℓ : ℝ)
    have hgp_nn : ∀ ℓ : ℕ, 2 ≤ ℓ → 0 ≤ hFun g ℓ := fun ℓ hℓ => by
      have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hg0 : 0 < g ℓ := by simp only [g]; positivity
      have hg1 : g ℓ < 1 := by simp only [g]; rw [div_lt_one (by linarith)]; linarith
      unfold hFun; exact div_nonneg hg0.le (by linarith)
    have hgp_le1 : hFun g p ≤ 1 := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h1 : 0 < 1 - g p := by simp only [g]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      unfold hFun; rw [div_le_one h1]
      simp only [g]
      have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    set D0 := (levelFamily Qall z).filter (fun S => p ∉ S)
    set D1 := (levelFamily Qall z).filter (fun S => p ∈ S)
    have hD0_sub : D0 ⊆ levelFamily Q z := fun S hS => by
      simp only [D0, levelFamily, mem_filter, mem_powerset] at hS ⊢
      exact ⟨fun ℓ hℓ => mem_erase.mpr ⟨fun h => hS.2 (h ▸ hℓ), hS.1.1 hℓ⟩, hS.1.2⟩
    have hD1_maps : ∀ S ∈ D1, S.erase p ∈ levelFamily Q z := fun S hS => by
      simp only [D1, levelFamily, mem_filter, mem_powerset] at hS ⊢
      refine ⟨fun ℓ hℓ => mem_erase.mpr ⟨ne_of_mem_erase hℓ, hS.1.1 (mem_of_mem_erase hℓ)⟩,
        lt_of_le_of_lt ?_ hS.1.2⟩
      exact prod_le_prod_of_subset_of_one_le' (erase_subset _ _) fun ℓ hℓ _ =>
        by have := hQall2 ℓ (hS.1.1 hℓ); omega
    have hD1_inj : Set.InjOn (fun S : Finset ℕ => S.erase p) (D1 : Set (Finset ℕ)) :=
      fun S₁ h₁ S₂ h₂ heq => by
        have hp₁ := (mem_filter.mp h₁).2
        have hp₂ := (mem_filter.mp h₂).2
        dsimp only at heq
        rw [← insert_erase hp₁, ← insert_erase hp₂, heq]
    have hpart : selbergG g (levelFamily Qall z) =
        (∑ S ∈ D0, ∏ ℓ ∈ S, hFun g ℓ) + ∑ S ∈ D1, ∏ ℓ ∈ S, hFun g ℓ := by
      unfold selbergG
      rw [← sum_filter_add_sum_filter_not (levelFamily Qall z) (fun S => p ∉ S)]
      congr 2; ext S; simp [D1]
    have hS0 : ∑ S ∈ D0, ∏ ℓ ∈ S, hFun g ℓ ≤ selbergG g (levelFamily Q z) := by
      unfold selbergG
      refine sum_le_sum_of_subset_of_nonneg hD0_sub fun S hS _ =>
        prod_nonneg fun ℓ hℓ => hgp_nn ℓ (hQ2 ℓ (levelFamily_subset S hS hℓ))
    have hS1 : ∑ S ∈ D1, ∏ ℓ ∈ S, hFun g ℓ ≤ selbergG g (levelFamily Q z) := by
      have hprod : ∑ S ∈ D1, ∏ ℓ ∈ S, hFun g ℓ =
          hFun g p * ∑ S ∈ D1, ∏ ℓ ∈ S.erase p, hFun g ℓ := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS => ?_
        have hpS : p ∈ S := (mem_filter.mp hS).2
        rw [← mul_prod_erase S (hFun g) hpS]
      have hsum_erase : ∑ S ∈ D1, ∏ ℓ ∈ S.erase p, hFun g ℓ ≤ selbergG g (levelFamily Q z) := by
        rw [← sum_image (f := fun T => ∏ ℓ ∈ T, hFun g ℓ) hD1_inj]
        unfold selbergG
        refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hD1_maps) fun T hT _ =>
          prod_nonneg fun ℓ hℓ => hgp_nn ℓ (hQ2 ℓ (levelFamily_subset T hT hℓ))
      have hsum_nn : 0 ≤ ∑ S ∈ D1, ∏ ℓ ∈ S.erase p, hFun g ℓ :=
        sum_nonneg fun S hS => prod_nonneg fun ℓ hℓ =>
          hgp_nn ℓ (hQ2 ℓ (levelFamily_subset _ (hD1_maps S hS) hℓ))
      calc ∑ S ∈ D1, ∏ ℓ ∈ S, hFun g ℓ
          = hFun g p * ∑ S ∈ D1, ∏ ℓ ∈ S.erase p, hFun g ℓ := hprod
        _ ≤ 1 * selbergG g (levelFamily Q z) := mul_le_mul hgp_le1 hsum_erase hsum_nn (by norm_num)
        _ = selbergG g (levelFamily Q z) := one_mul _
    linarith
  have hGz_all : Real.log z ≤ selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Qall z) :=
    log_le_selbergG Qall (fun ℓ hℓ => (mem_filter.mp hℓ).2) z (by omega)
      fun ℓ hℓ hℓz => mem_filter.mpr ⟨mem_range.mpr hℓz, hℓ⟩
  have hGz : Real.log z / 2 ≤ selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Q z) := by linarith
  have hdiv : ((Y + 2 : ℕ) : ℝ) / selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Q z)
      ≤ 2 * ((Y + 2 : ℕ) : ℝ) / Real.log z := by
    calc ((Y + 2 : ℕ) : ℝ) / selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Q z)
        ≤ ((Y + 2 : ℕ) : ℝ) / (Real.log z / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hGz
      _ = 2 * ((Y + 2 : ℕ) : ℝ) / Real.log z := by ring
  set A := (Finset.Ioc 0 X).filter (fun q => q.Prime ∧ q % p = r)
  set B := (range (Y + 2)).filter (fun j => (r + p * j).Prime ∧ z ≤ r + p * j)
  have hsub : A ⊆ (range z).filter Nat.Prime ∪ B.image (fun j => r + p * j) := by
    intro q hq
    simp only [A, mem_filter, mem_Ioc] at hq
    rw [mem_union]
    by_cases hqz : q < z
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hqz, hq.2.1⟩)
    · refine Or.inr (mem_image.mpr ⟨q / p, ?_, ?_⟩)
      · have hmod : r + p * (q / p) = q := by
          rw [← hq.2.2, Nat.mod_add_div q p]
        simp only [B, mem_filter, mem_range, hmod]
        exact ⟨by have : q / p ≤ X / p := Nat.div_le_div_right hq.1.2; omega, hq.2.1, by omega⟩
      · rw [← hq.2.2, Nat.mod_add_div q p]
  have hBsub : B ⊆ (range (Y + 2)).filter (fun j => ∀ ℓ ∈ Q, ¬ C ℓ j) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓ_mem := mem_erase.mp hℓ
    have hℓp := (mem_filter.mp hℓ_mem.2).2
    have hℓz := mem_range.mp (mem_filter.mp hℓ_mem.2).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcardA : (A.card : ℝ) ≤ (z : ℝ) + (B.card : ℝ) := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((range z).filter Nat.Prime).card ≤ z := (card_filter_le _ _).trans (card_range z).le
    have h3 := card_image_le (s := B) (f := fun j => r + p * j)
    exact_mod_cast h1.trans (Nat.add_le_add h2 h3)
  have hcardB : (B.card : ℝ) ≤ (((range (Y + 2)).filter (fun j => ∀ ℓ ∈ Q, ¬ C ℓ j)).card : ℝ) := by
    exact_mod_cast card_le_card hBsub
  have hle1 : (A.card : ℝ) ≤ (z : ℝ) + (((range (Y + 2)).filter (fun j => ∀ ℓ ∈ Q, ¬ C ℓ j)).card : ℝ) :=
    hcardA.trans (add_le_add le_rfl hcardB)
  have hkey1 : (((range (Y + 2)).filter (fun j => ∀ ℓ ∈ Q, ¬ C ℓ j)).card : ℝ) ≤
      ((Y + 2 : ℕ) : ℝ) / selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Q z) + (z : ℝ) ^ 2 := by
    have key' : (((range (Y + 2)).filter (fun j => ∀ ℓ ∈ Q, ¬ C ℓ j)).card : ℝ) ≤
        ((Y + 2 : ℕ) : ℝ) / selbergG (fun ℓ : ℕ => 1 / (ℓ : ℝ)) (levelFamily Q z) +
          ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ ℓ ∈ S₁ ∪ S₂, (omegaS C ℓ : ℝ) := by
      convert key
    exact key'.trans (add_le_add le_rfl hrem)
  have hle2 : (((range (Y + 2)).filter (fun j => ∀ ℓ ∈ Q, ¬ C ℓ j)).card : ℝ) ≤
      2 * ((Y + 2 : ℕ) : ℝ) / Real.log z + (z : ℝ) ^ 2 :=
    hkey1.trans (add_le_add hdiv le_rfl)
  exact (hle1.trans (add_le_add le_rfl hle2)).trans_eq (by ring)

/- ### Section 2: Mertens-type reciprocal prime bounds via `Chebyshev.theta` and Abel summation -/

private noncomputable def invPrimeSum (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 N).filter Nat.Prime, (1 : ℝ) / p

private noncomputable def thetaN (n : ℕ) : ℝ := Chebyshev.theta (n : ℝ)

private noncomputable def wLog (n : ℕ) : ℝ := 1 / ((n : ℝ) * Real.log n)

private lemma wLog_pos {n : ℕ} (hn : 2 ≤ n) : 0 < wLog n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  unfold wLog
  positivity

private lemma wLog_anti {n : ℕ} (hn : 2 ≤ n) : wLog (n + 1) ≤ wLog n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hle : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : n ≤ n + 1)
  have hlog_le : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hn0 hle
  unfold wLog
  exact one_div_le_one_div_of_le (mul_pos hn0 hlog) (mul_le_mul hle hlog_le hlog.le (by positivity))

private lemma wLog_succ_le_log_log_diff {n : ℕ} (hn : 2 ≤ n) :
    wLog (n + 1) ≤ Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun t => Real.log (Real.log t)
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt f (1 / (t * Real.log t)) t := fun t ht => by
    have ht1 : 1 < t := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log (by linarith)
    simpa [f, div_eq_mul_inv, mul_comm, mul_assoc] using HasDerivAt.log h1 hlogt
  have hcont : ContinuousOn f (Set.Icc (n : ℝ) (n + 1 : ℝ)) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hlt : (n : ℝ) < n + 1 := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hξ_eq : f (n + 1 : ℝ) - f n = 1 / (ξ * Real.log ξ) := by
    rw [eq_div_iff (by linarith : (n + 1 : ℝ) - n ≠ 0)] at hslope
    linarith
  have hξ1 : 1 < ξ := by linarith [hξ.1]
  have hξlog : 0 < Real.log ξ := Real.log_pos hξ1
  have hξ_le : ξ ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; exact hξ.2.le
  have hlog_le : Real.log ξ ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hξ_le
  have hlow : wLog (n + 1) ≤ 1 / (ξ * Real.log ξ) := by
    unfold wLog
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hξlog)
      (mul_le_mul hξ_le hlog_le hξlog.le (by positivity))
  change wLog (n + 1) ≤ f ((n + 1 : ℕ) : ℝ) - f n
  push_cast
  linarith

private lemma log_log_diff_le_wLog {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤ wLog n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun t => Real.log (Real.log t)
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt f (1 / (t * Real.log t)) t := fun t ht => by
    have ht1 : 1 < t := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log (by linarith)
    simpa [f, div_eq_mul_inv, mul_comm, mul_assoc] using HasDerivAt.log h1 hlogt
  have hcont : ContinuousOn f (Set.Icc (n : ℝ) (n + 1 : ℝ)) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hlt : (n : ℝ) < n + 1 := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hξ_eq : f (n + 1 : ℝ) - f n = 1 / (ξ * Real.log ξ) := by
    rw [eq_div_iff (by linarith : (n + 1 : ℝ) - n ≠ 0)] at hslope
    linarith
  have hn1 : (1 : ℝ) < n := by linarith
  have hnlog : 0 < Real.log n := Real.log_pos hn1
  have hn_le : (n : ℝ) ≤ ξ := hξ.1.le
  have hlog_le : Real.log n ≤ Real.log ξ := Real.log_le_log (by linarith) hn_le
  have hup : 1 / (ξ * Real.log ξ) ≤ wLog n := by
    unfold wLog
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hnlog)
      (mul_le_mul hn_le hlog_le hnlog.le (by linarith))
  change f ((n + 1 : ℕ) : ℝ) - f n ≤ wLog n
  push_cast
  linarith

private lemma thetaN_succ (n : ℕ) :
    thetaN (n + 1) - thetaN n = if (n + 1).Prime then Real.log (n + 1) else 0 := by
  unfold thetaN
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  have hf1 : ⌊((n + 1 : ℕ) : ℝ)⌋₊ = n + 1 := Nat.floor_natCast (n + 1)
  have hf0 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [hf1, hf0]
  have hsub : (Finset.Icc 0 (n + 1)).filter Nat.Prime =
      if (n + 1).Prime then insert (n + 1) ((Finset.Icc 0 n).filter Nat.Prime)
      else (Finset.Icc 0 n).filter Nat.Prime := by
    split_ifs with hp
    · ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hm⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, by omega⟩, hm⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hm⟩)
        · exact ⟨⟨Nat.zero_le _, le_rfl⟩, hp⟩
        · exact ⟨⟨h1, by omega⟩, hm⟩
    · ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hm⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact absurd hm hp
        · exact ⟨⟨h1, by omega⟩, hm⟩
      · rintro ⟨⟨h1, h2⟩, hm⟩; exact ⟨⟨h1, by omega⟩, hm⟩
  rw [hsub]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]; push_cast; ring
  · ring

private lemma abel_theta_invPrimeSum (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    invPrimeSum N - invPrimeSum (M - 1) =
      thetaN N * wLog N - thetaN (M - 1) * wLog M +
        ∑ n ∈ Finset.Ico M N, thetaN n * (wLog n - wLog (n + 1)) := by
  have hdiff_sum : invPrimeSum N - invPrimeSum (M - 1) =
      ∑ n ∈ Finset.Icc M N, (thetaN n - thetaN (n - 1)) * wLog n := by
    have heq_Icc : ∀ K : ℕ, invPrimeSum K =
        ∑ n ∈ Finset.Icc 1 K, (thetaN n - thetaN (n - 1)) * wLog n := fun K => by
      induction K with
      | zero =>
        unfold invPrimeSum
        have h0 : (Finset.Icc 0 0).filter Nat.Prime = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          have : p = 0 := by omega
          subst this; exact Nat.not_prime_zero hp.2
        rw [h0, Finset.sum_empty]
        simp
      | succ K ih =>
        have hIcc1 : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hinv_succ : invPrimeSum (K + 1) - invPrimeSum K =
            if (K + 1).Prime then (1 : ℝ) / (K + 1) else 0 := by
          unfold invPrimeSum
          have hf1 : (Finset.Icc 0 (K + 1)).filter Nat.Prime =
              if (K + 1).Prime then insert (K + 1) ((Finset.Icc 0 K).filter Nat.Prime)
              else (Finset.Icc 0 K).filter Nat.Prime := by
            split_ifs with hp
            · ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
              constructor
              · rintro ⟨⟨h1, h2⟩, hm⟩
                rcases eq_or_lt_of_le h2 with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨⟨h1, by omega⟩, hm⟩
              · rintro (rfl | ⟨⟨h1, h2⟩, hm⟩)
                · exact ⟨⟨Nat.zero_le _, le_rfl⟩, hp⟩
                · exact ⟨⟨h1, by omega⟩, hm⟩
            · ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨h1, h2⟩, hm⟩
                rcases eq_or_lt_of_le h2 with rfl | hlt
                · exact absurd hm hp
                · exact ⟨⟨h1, by omega⟩, hm⟩
              · rintro ⟨⟨h1, h2⟩, hm⟩; exact ⟨⟨h1, by omega⟩, hm⟩
          rw [hf1]
          split_ifs with hp
          · rw [Finset.sum_insert (by simp)]; push_cast; ring
          · ring
        rw [hIcc1, Finset.sum_insert (by simp), ← ih, Nat.add_sub_cancel, thetaN_succ]
        by_cases hK : K = 0
        · subst hK
          have h10 : invPrimeSum (0 + 1) = 0 := by
            unfold invPrimeSum
            have hf : (Finset.Icc 0 1).filter Nat.Prime = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp
              have : p = 0 ∨ p = 1 := by omega
              rcases this with rfl | rfl
              · exact Nat.not_prime_zero hp.2
              · exact Nat.not_prime_one hp.2
            rw [hf, Finset.sum_empty]
          have h00 : invPrimeSum 0 = 0 := by
            unfold invPrimeSum
            have hf : (Finset.Icc 0 0).filter Nat.Prime = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp
              have : p = 0 := by omega
              subst this; exact Nat.not_prime_zero hp.2
            rw [hf, Finset.sum_empty]
          simp [h10, h00, Nat.not_prime_one]
        · have hlog_ne : Real.log ((K + 1 : ℕ) : ℝ) ≠ 0 :=
            (Real.log_pos (by exact_mod_cast (by omega : 1 < K + 1))).ne'
          have hK_ne : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          split_ifs with hp
          · simp only [hp, ↓reduceIte] at hinv_succ
            unfold wLog; push_cast at hlog_ne hK_ne hinv_succ ⊢
            have hinv : Real.log ((K : ℝ) + 1) * (1 / (((K : ℝ) + 1) * Real.log ((K : ℝ) + 1))) =
                1 / ((K : ℝ) + 1) := by field_simp
            linarith
          · simp only [hp, ↓reduceIte] at hinv_succ
            linarith
    rw [heq_Icc N, heq_Icc (M - 1)]
    have hsub : Finset.Icc 1 N = Finset.Icc 1 (M - 1) ∪ Finset.Icc M N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M N) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsub, Finset.sum_union hdisj]
    ring
  rw [hdiff_sum]
  clear hdiff_sum
  induction N, hMN using Nat.le_induction with
  | base =>
    simp [Finset.Ico_self]
    ring
  | succ N hMN ih =>
    have hIcc : Finset.Icc M (N + 1) = insert (N + 1) (Finset.Icc M N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico M (N + 1) = insert N (Finset.Ico M N) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp),
      Nat.add_sub_cancel]
    ring

private lemma sum_nat_mul_wLog_diff (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ico M N, (n : ℝ) * (wLog n - wLog (n + 1)) =
      (M : ℝ) * wLog M - (N : ℝ) * wLog N + ∑ n ∈ Finset.Ico M N, wLog (n + 1) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    have hIco : Finset.Ico M (N + 1) = insert N (Finset.Ico M N) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    push_cast
    ring

private lemma invPrimeSum_le :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ N : ℕ, 2 ≤ N →
      invPrimeSum N ≤ Real.log 4 * Real.log (Real.log (N : ℝ)) + C₁ := by
  have hC1 : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ Real.log 4 * (2 * wLog 2 - Real.log (Real.log (2 : ℝ))) +
      2 ≤ C₁ := ⟨max 0 (Real.log 4 * (2 * wLog 2 - Real.log (Real.log (2 : ℝ))) + 2),
    le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hC1
  refine ⟨C₁, hC₁0, fun N hN => ?_⟩
  have habel := abel_theta_invPrimeSum 2 N le_rfl hN
  have h2_1 : invPrimeSum 1 = 0 := by
    unfold invPrimeSum
    have hf : (Finset.Icc 0 1).filter Nat.Prime = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp.1 with ⟨_, h1⟩
      interval_cases p
      · exact Nat.not_prime_zero hp.2
      · exact Nat.not_prime_one hp.2
    rw [hf, Finset.sum_empty]
  have hth1 : thetaN 1 = 0 := by
    unfold thetaN
    simpa using Chebyshev.theta_one
  rw [show (2 - 1 : ℕ) = 1 from rfl, h2_1, hth1, sub_zero, zero_mul, sub_zero] at habel
  have hsum_le : ∑ n ∈ Finset.Ico 2 N, thetaN n * (wLog n - wLog (n + 1)) ≤
      Real.log 4 * ∑ n ∈ Finset.Ico 2 N, (n : ℝ) * (wLog n - wLog (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hdiff_nn : 0 ≤ wLog n - wLog (n + 1) := sub_nonneg.mpr (wLog_anti hn2)
    have hth : thetaN n ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    calc thetaN n * (wLog n - wLog (n + 1))
        ≤ (Real.log 4 * n) * (wLog n - wLog (n + 1)) := mul_le_mul_of_nonneg_right hth hdiff_nn
      _ = Real.log 4 * ((n : ℝ) * (wLog n - wLog (n + 1))) := by ring
  have hsum_w : ∑ n ∈ Finset.Ico 2 N, wLog (n + 1) ≤
      Real.log (Real.log (N : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
    have h1 : ∑ n ∈ Finset.Ico 2 N, wLog (n + 1) ≤
        ∑ n ∈ Finset.Ico 2 N, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) :=
      Finset.sum_le_sum fun n hn => wLog_succ_le_log_log_diff (Finset.mem_Ico.mp hn).1
    have htele : ∀ K : ℕ, 2 ≤ K → ∑ n ∈ Finset.Ico 2 K,
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log (K : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        have hIco : Finset.Ico 2 (K + 1) = insert K (Finset.Ico 2 K) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]
        ring
    exact h1.trans_eq (htele N hN)
  have hnat_sum := sum_nat_mul_wLog_diff 2 N hN
  have hnw_nn : 0 ≤ (N : ℝ) * wLog N := mul_nonneg (Nat.cast_nonneg N) (wLog_pos hN).le
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hth_end : thetaN N * wLog N ≤ 2 := by
    have hth : thetaN N ≤ Real.log 4 * N := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    have hlog2_N : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    calc thetaN N * wLog N ≤ (Real.log 4 * N) * (1 / ((N : ℝ) * Real.log N)) :=
          mul_le_mul_of_nonneg_right hth (wLog_pos hN).le
      _ = Real.log 4 / Real.log N := by field_simp
      _ ≤ (2 * Real.log 2) / Real.log 2 := by
          rw [hlog4_eq]; exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2_N
      _ = 2 := by have := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'; field_simp
  have hstep : ∑ n ∈ Finset.Ico 2 N, (n : ℝ) * (wLog n - wLog (n + 1)) ≤
      2 * wLog 2 + (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (2 : ℝ))) := by
    norm_num at hnat_sum ⊢
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep hlog4_pos
  linarith

private lemma thetaN_ge_half_eventually :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ n : ℕ, M₀ ≤ n → (1 / 2 : ℝ) * n ≤ thetaN n := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have h1 : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h_iso := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    have ht1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using h_iso.tendsto_div_nhds_zero
    have ht2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht3 : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      ht1.comp ht2
    have hratio : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    simpa [mul_zero] using (ht3.mul hratio).congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp)
  have h2 : Filter.Tendsto (fun n : ℕ => 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h_iso := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have ht : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) Filter.atTop (nhds 0) := by
      simpa using h_iso.tendsto_div_nhds_zero
    have htn : Filter.Tendsto (fun n : ℕ => 2 * (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (ht.comp tendsto_natCast_atTop_atTop)
    refine htn.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Real.sqrt_eq_rpow]
    have hsplit : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hpos : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    symm
    calc 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) / (n : ℝ)
        = 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) /
            ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by rw [← hsplit]
      _ = 2 * (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) := by field_simp
  have hsum := h1.add h2
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((n : ℝ) + 1) / (n : ℝ) + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤
        Real.log 2 - 1 / 2 :=
    (hsum.eventually (Iic_mem_nhds (by linarith)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨max M 2, le_max_right _ _, fun n hn => ?_⟩
  have hnM : M ≤ n := (le_max_left M 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right M 2).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbound := hM n hnM
  have hmul := mul_le_mul_of_nonneg_right hbound hn0.le
  have hmul' : Real.log ((n : ℝ) + 1) + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (Real.log 2 - 1 / 2) * n := by
    have hn_ne : (n : ℝ) ≠ 0 := hn0.ne'
    have hcalc : (Real.log ((n : ℝ) + 1) / (n : ℝ) + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) * n =
        Real.log ((n : ℝ) + 1) + 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by field_simp
    linarith
  have hcheb : (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) - 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      thetaN n := Chebyshev.theta_ge n
  linarith

private lemma invPrimeSum_sub_ge :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ M N : ℕ, M₀ ≤ M → M ≤ N →
      (1 / 2 : ℝ) * (Real.log (Real.log (N : ℝ)) - Real.log (Real.log ((M + 2 : ℕ) : ℝ))) - C₂ ≤
        invPrimeSum N - invPrimeSum M := by
  obtain ⟨M₀, hM₀2, hM₀⟩ := thetaN_ge_half_eventually
  refine ⟨M₀, hM₀2, 3, by norm_num, fun M N hM hMN => ?_⟩
  have hM2 : 2 ≤ M := hM₀2.trans hM
  have hN2 : 2 ≤ N := hM2.trans hMN
  have hinv_mono : 0 ≤ invPrimeSum N - invPrimeSum M := by
    unfold invPrimeSum
    have hsub : (Finset.Icc 0 M).filter Nat.Prime ⊆ (Finset.Icc 0 N).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hMN⟩, hp.2⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (p : ℕ) _ _ => (by positivity : (0 : ℝ) ≤ 1 / p))
    linarith
  rcases eq_or_lt_of_le hMN with hEq | hMN_lt
  · subst hEq
    have hlt : (M : ℝ) < ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M < M + 2)
    have hlog1 : Real.log (M : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hlt.le
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlog2 : Real.log (Real.log (M : ℝ)) ≤ Real.log (Real.log ((M + 2 : ℕ) : ℝ)) :=
      Real.log_le_log hlogM hlog1
    linarith
  have hM1N : M + 1 ≤ N := hMN_lt
  rcases eq_or_lt_of_le hM1N with hMeq | hM2N
  · have hlt : (N : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ M + 2)
    have hlog1 : Real.log (N : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hlt
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog2 : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log ((M + 2 : ℕ) : ℝ)) :=
      Real.log_le_log hlogN hlog1
    linarith
  have habel := abel_theta_invPrimeSum (M + 1) N (by omega) hM1N
  rw [show M + 1 - 1 = M from by omega] at habel
  have hsum_ge : (1 / 2 : ℝ) * ∑ n ∈ Finset.Ico (M + 1) N, (n : ℝ) * (wLog n - wLog (n + 1)) ≤
      ∑ n ∈ Finset.Ico (M + 1) N, thetaN n * (wLog n - wLog (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : M + 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hdiff_nn : 0 ≤ wLog n - wLog (n + 1) := sub_nonneg.mpr (wLog_anti (by omega))
    have hth : (1 / 2 : ℝ) * n ≤ thetaN n := hM₀ n (by omega)
    calc (1 / 2 : ℝ) * ((n : ℝ) * (wLog n - wLog (n + 1)))
        = ((1 / 2 : ℝ) * n) * (wLog n - wLog (n + 1)) := by ring
      _ ≤ thetaN n * (wLog n - wLog (n + 1)) := mul_le_mul_of_nonneg_right hth hdiff_nn
  have hnat_sum := sum_nat_mul_wLog_diff (M + 1) N hM1N
  have hsum_w : Real.log (Real.log (N : ℝ)) - Real.log (Real.log ((M + 2 : ℕ) : ℝ)) ≤
      ∑ n ∈ Finset.Ico (M + 1) N, wLog (n + 1) := by
    have hshift : ∑ n ∈ Finset.Ico (M + 1) N, wLog (n + 1) =
        ∑ m ∈ Finset.Ico (M + 2) (N + 1), wLog m := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a _ b _ hab; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm
        exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; rfl
    have hsub_ico : Finset.Ico (M + 2) N ⊆ Finset.Ico (M + 2) (N + 1) := by
      intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
    have hdrop : ∑ m ∈ Finset.Ico (M + 2) N, wLog m ≤
        ∑ m ∈ Finset.Ico (M + 2) (N + 1), wLog m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun m hm _ =>
        (wLog_pos (by have := (Finset.mem_Ico.mp hm).1; omega)).le
    have hlow : ∑ m ∈ Finset.Ico (M + 2) N,
        (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) ≤
        ∑ m ∈ Finset.Ico (M + 2) N, wLog m :=
      Finset.sum_le_sum fun m hm => log_log_diff_le_wLog (by have := (Finset.mem_Ico.mp hm).1; omega)
    have htele : ∀ K : ℕ, M + 2 ≤ K → ∑ m ∈ Finset.Ico (M + 2) K,
        (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) =
        Real.log (Real.log (K : ℝ)) - Real.log (Real.log ((M + 2 : ℕ) : ℝ)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ K hle ih =>
        have hIco : Finset.Ico (M + 2) (K + 1) = insert K (Finset.Ico (M + 2) K) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]
        ring
    have hteleN := htele N hM2N
    linarith
  have hNw_le : (N : ℝ) * wLog N ≤ 2 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlog2_N : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    unfold wLog
    calc (N : ℝ) * (1 / ((N : ℝ) * Real.log N)) = 1 / Real.log N := by field_simp
      _ ≤ 1 / Real.log 2 := one_div_le_one_div_of_le (Real.log_pos (by norm_num)) hlog2_N
      _ ≤ 2 := by
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
          have hexp : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hlog4 : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
          have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        linarith
  have hMw_le : thetaN M * wLog (M + 1) ≤ 2 := by
    have hth : thetaN M ≤ Real.log 4 * M := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)
    have hw_le : wLog (M + 1) ≤ wLog M := wLog_anti hM2
    have hth_nn : 0 ≤ thetaN M := by
      unfold thetaN; exact Chebyshev.theta_nonneg (M : ℝ)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hlog2_M : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hM2)
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    calc thetaN M * wLog (M + 1) ≤ thetaN M * wLog M := mul_le_mul_of_nonneg_left hw_le hth_nn
      _ ≤ (Real.log 4 * M) * (1 / ((M : ℝ) * Real.log M)) :=
          mul_le_mul_of_nonneg_right hth (wLog_pos hM2).le
      _ = Real.log 4 / Real.log M := by field_simp
      _ ≤ (2 * Real.log 2) / Real.log 2 := by
          rw [hlog4_eq]; exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2_M
      _ = 2 := by have := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'; field_simp
  have hNw_nn : 0 ≤ thetaN N * wLog N := by
    unfold thetaN; exact mul_nonneg (Chebyshev.theta_nonneg (N : ℝ)) (wLog_pos hN2).le
  have hMw1_nn : 0 ≤ ((M + 1 : ℕ) : ℝ) * wLog (M + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (wLog_pos (by omega)).le
  push_cast at hnat_sum hMw1_nn
  linarith

private lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hexp : 1 / (1 - x) ≤ Real.exp (2 * x) := by
    have hadd : 1 + x / (1 - x) ≤ Real.exp (x / (1 - x)) := by
      linarith [Real.add_one_le_exp (x / (1 - x))]
    have hrew : 1 + x / (1 - x) = 1 / (1 - x) := by
      have : 1 - x ≠ 0 := h1x.ne'
      field_simp; ring
    have hle : x / (1 - x) ≤ 2 * x := by
      rw [div_le_iff₀ h1x]
      nlinarith
    exact hrew ▸ hadd.trans (Real.exp_le_exp.mpr hle)
  have hrec := one_div_le_one_div_of_le (div_pos one_pos h1x) hexp
  rw [one_div_one_div] at hrec
  rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
  simpa [one_div] using hrec

private lemma prod_one_sub_inv_ge (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    Real.exp (-2 * ∑ p ∈ S, (1 : ℝ) / p) ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
  have hsum : Real.exp (-2 * ∑ p ∈ S, (1 : ℝ) / p) = ∏ p ∈ S, Real.exp (-2 * ((1 : ℝ) / p)) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hsum]
  refine Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
  exact one_sub_ge_exp_neg_two (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)

private lemma prod_one_sub_inv_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ Real.exp (- ∑ p ∈ S, (1 : ℝ) / p) := by
  have hsum : Real.exp (- ∑ p ∈ S, (1 : ℝ) / p) = ∏ p ∈ S, Real.exp (-((1 : ℝ) / p)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hsum]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · linarith [Real.add_one_le_exp (-((1 : ℝ) / p))]

private lemma sum_inv_primes_Ioc_avoid_ge (M N Z : ℕ) (hMN : M ≤ N) :
    invPrimeSum N - invPrimeSum M - 1 / 2 ≤
      ∑ p ∈ ((Finset.Ioc M N).filter Nat.Prime).filter (· ≠ Z), (1 : ℝ) / p := by
  have hsplit : invPrimeSum N - invPrimeSum M =
      ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / p := by
    unfold invPrimeSum
    have hU : (Finset.Icc 0 N).filter Nat.Prime =
        (Finset.Icc 0 M).filter Nat.Prime ∪ (Finset.Ioc M N).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, hpN⟩, hp⟩
        by_cases hpM : p ≤ M
        · exact Or.inl ⟨⟨h0, hpM⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hpN⟩, hp⟩
      · rintro (⟨⟨h0, hpM⟩, hp⟩ | ⟨⟨hMp, hpN⟩, hp⟩)
        · exact ⟨⟨h0, hpM.trans hMN⟩, hp⟩
        · exact ⟨⟨Nat.zero_le _, hpN⟩, hp⟩
    have hD : Disjoint ((Finset.Icc 0 M).filter Nat.Prime) ((Finset.Ioc M N).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
    rw [hU, Finset.sum_union hD]
    ring
  rw [hsplit]
  by_cases hZ : Z ∈ (Finset.Ioc M N).filter Nat.Prime
  · have hZp : Z.Prime := (Finset.mem_filter.mp hZ).2
    have hZ2 : (2 : ℝ) ≤ Z := by exact_mod_cast hZp.two_le
    have hZ12 : (1 : ℝ) / Z ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hZ2
    have hsplitZ : (Finset.Ioc M N).filter Nat.Prime =
        insert Z (((Finset.Ioc M N).filter Nat.Prime).filter (· ≠ Z)) := by
      ext p; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hp
        by_cases hpe : p = Z
        · exact Or.inl hpe
        · exact Or.inr ⟨hp, hpe⟩
      · rintro (rfl | hp)
        · exact Finset.mem_filter.mp hZ
        · exact hp.1
    conv_lhs => rw [hsplitZ, Finset.sum_insert (by simp)]
    linarith
  · have hcongr : ((Finset.Ioc M N).filter Nat.Prime).filter (· ≠ Z) =
        (Finset.Ioc M N).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hp => hZ (hp ▸ Finset.mem_filter.mpr h)⟩⟩
    rw [hcongr]
    linarith

private lemma sum_inv_primes_Ioc_zero (W : ℕ) :
    ∑ p ∈ (Finset.Ioc 0 W).filter Nat.Prime, (1 : ℝ) / p = invPrimeSum W := by
  unfold invPrimeSum
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hW⟩, hp⟩ => ⟨⟨Nat.zero_le _, hW⟩, hp⟩,
    fun ⟨⟨_, hW⟩, hp⟩ => ⟨⟨hp.pos, hW⟩, hp⟩⟩

/- ### Section 3: Chebyshev `π` windows, Rankin's trick, primorial coprime counting, and greedy sieve -/

private lemma card_filter_prime_Ioc (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hpc : ∀ n : ℕ, Nat.primeCounting n = ((Finset.Icc 0 n).filter Nat.Prime).card := fun n => by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨Nat.zero_le _, by omega⟩, h2⟩,
      fun ⟨⟨_, h1⟩, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hpc b, hpc a]
  have hU : (Finset.Icc 0 b).filter Nat.Prime =
      (Finset.Icc 0 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hpb⟩, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h0, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
    · rintro (⟨⟨h0, hpa⟩, hp⟩ | ⟨⟨hap, hpb⟩, hp⟩)
      · exact ⟨⟨h0, hpa.trans hab⟩, hp⟩
      · exact ⟨⟨Nat.zero_le _, hpb⟩, hp⟩
  have hD : Disjoint ((Finset.Icc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
  rw [hU, Finset.card_union_of_disjoint hD]
  omega

private lemma tendsto_log_div_rpow (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun y : ℝ => Real.log y / y ^ a) Filter.atTop (nhds 0) := by
  have h_iso := isLittleO_log_rpow_atTop ha
  simpa using h_iso.tendsto_div_nhds_zero

private lemma pi_le_four_log2_mul_div_add_sqrt {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (4 * Real.log 2) * (x / Real.log x) + Real.sqrt x := by
  have hpi := Chebyshev.pi_le_log4_mul_div hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hsqrt_log : Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith)]
  have heq : Real.log 4 * x / Real.log (Real.sqrt x) = (4 * Real.log 2) * (x / Real.log x) := by
    rw [hsqrt_log, hlog4_eq]
    have : Real.log x ≠ 0 := hlogx_pos.ne'
    field_simp; ring
  linarith

private lemma eventually_sqrt_le_mul_div_log (c : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in Filter.atTop, Real.sqrt y ≤ c * (y / Real.log y) := by
  have ht : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ ((1 : ℝ) / 2)) Filter.atTop (nhds 0) :=
    tendsto_log_div_rpow (1 / 2) (by norm_num)
  have hle : ∀ᶠ y : ℝ in Filter.atTop, Real.log y / y ^ ((1 : ℝ) / 2) ≤ c :=
    ht.eventually (eventually_le_nhds hc)
  have h1 : ∀ᶠ y : ℝ in Filter.atTop, 1 < y := Filter.eventually_gt_atTop 1
  have hlog : ∀ᶠ y : ℝ in Filter.atTop, 0 < Real.log y :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop 0)
  filter_upwards [h1, hlog, hle] with y hy1 hylog hb
  have hy0 : 0 < y := by linarith
  have hysq : 0 < y ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hy0 _
  have hmul : Real.log y ≤ c * y ^ ((1 : ℝ) / 2) := (div_le_iff₀ hysq).mp hb
  rw [Real.sqrt_eq_rpow, ← mul_div_assoc, le_div_iff₀ hylog]
  have hsplit : y = y ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hy0]; norm_num
  calc y ^ ((1 : ℝ) / 2) * Real.log y ≤ y ^ ((1 : ℝ) / 2) * (c * y ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = c * (y ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 2)) := by ring
    _ = c * y := by rw [← hsplit]

private lemma eventually_primes_in_window :
    ∀ᶠ y : ℝ in Filter.atTop,
      (Real.log 2 / 4 : ℝ) * (y / Real.log y) ≤
        (((Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ y : ℝ in Filter.atTop, 16 ≤ y := Filter.eventually_ge_atTop 16
  have hlog : ∀ᶠ y : ℝ in Filter.atTop, 0 < Real.log y :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop 0)
  have hlog_div : ∀ᶠ y : ℝ in Filter.atTop, (4 / 5 : ℝ) * Real.log y ≤ Real.log (y / 8) := by
    have hbig : ∀ᶠ y : ℝ in Filter.atTop, 5 * Real.log 8 ≤ Real.log y :=
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (5 * Real.log 8))
    filter_upwards [h1, hbig] with y hy16 hyb
    rw [Real.log_div (by linarith) (by norm_num)]
    linarith
  have hsqrt8 : ∀ᶠ y : ℝ in Filter.atTop,
      Real.sqrt (y / 8) ≤ (Real.log 2 / 16) * (y / Real.log y) := by
    filter_upwards [h1, eventually_sqrt_le_mul_div_log (Real.log 2 / 16) (by positivity)] with y _ hy
    exact (Real.sqrt_le_sqrt (by linarith)).trans hy
  have hlow_num : ∀ᶠ y : ℝ in Filter.atTop,
      (15 / 16 : ℝ) * Real.log 2 * y ≤ (y - 1) * Real.log 2 - Real.log (y + 2) := by
    have ht : Filter.Tendsto (fun y : ℝ => Real.log (y + 2) / (y + 2)) Filter.atTop (nhds 0) := by
      have ht0 : Filter.Tendsto (fun y : ℝ => Real.log (y + 2) / (y + 2) ^ (1 : ℝ))
          Filter.atTop (nhds 0) :=
        (tendsto_log_div_rpow 1 (by norm_num)).comp
          (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa using ht0
    have hev : ∀ᶠ y : ℝ in Filter.atTop,
        Real.log (y + 2) / (y + 2) ≤ (1 / 64 : ℝ) * Real.log 2 :=
      ht.eventually (eventually_le_nhds (by positivity))
    have hy32 : ∀ᶠ y : ℝ in Filter.atTop, 32 ≤ y := Filter.eventually_ge_atTop 32
    filter_upwards [hy32, hev] with y hy32 hb
    have hlog_le : Real.log (y + 2) ≤ (1 / 64 : ℝ) * Real.log 2 * (y + 2) :=
      (div_le_iff₀ (by linarith)).mp hb
    have h2 : y + 2 ≤ 2 * y := by linarith
    have h3 : Real.log (y + 2) ≤ (1 / 32 : ℝ) * Real.log 2 * y := by
      calc Real.log (y + 2) ≤ (1 / 64 : ℝ) * Real.log 2 * (y + 2) := hlog_le
        _ ≤ (1 / 64 : ℝ) * Real.log 2 * (2 * y) := by gcongr
        _ = (1 / 32 : ℝ) * Real.log 2 * y := by ring
    have h1_le : Real.log 2 ≤ (1 / 32 : ℝ) * Real.log 2 * y := by nlinarith
    linarith
  filter_upwards [h1, hlog, hlog_div, hsqrt8, hlow_num] with y hy16 hylog hy8log hysq hylow
  have hfl_le : ⌊y / 8⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono (by linarith)
  rw [card_filter_prime_Ioc ⌊y / 8⌋₊ ⌊y⌋₊ hfl_le]
  have hpc_le : Nat.primeCounting ⌊y / 8⌋₊ ≤ Nat.primeCounting ⌊y⌋₊ :=
    Nat.monotone_primeCounting hfl_le
  rw [Nat.cast_sub hpc_le]
  have hy1 : 1 < y := by linarith
  have hy8_gt1 : 1 < y / 8 := by linarith
  have hpi_y : (15 / 16 : ℝ) * Real.log 2 * (y / Real.log y) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
    have hge := Chebyshev.pi_ge' hy1
    have hdiv : (15 / 16 : ℝ) * Real.log 2 * y / Real.log y ≤
        ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y :=
      div_le_div_of_nonneg_right hylow hylog.le
    calc (15 / 16 : ℝ) * Real.log 2 * (y / Real.log y)
        = (15 / 16 : ℝ) * Real.log 2 * y / Real.log y := by ring
      _ ≤ ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y := hdiv
      _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := hge
  have hpi_y8 : (Nat.primeCounting ⌊y / 8⌋₊ : ℝ) ≤ (11 / 16 : ℝ) * Real.log 2 * (y / Real.log y) := by
    have hle := pi_le_four_log2_mul_div_add_sqrt hy8_gt1
    have hmain : (4 * Real.log 2) * ((y / 8) / Real.log (y / 8)) ≤
        (5 / 8 : ℝ) * Real.log 2 * (y / Real.log y) := by
      have hdiv : (y / 8) / Real.log (y / 8) ≤ (y / 8) / ((4 / 5 : ℝ) * Real.log y) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hy8log
      calc (4 * Real.log 2) * ((y / 8) / Real.log (y / 8))
          ≤ (4 * Real.log 2) * ((y / 8) / ((4 / 5 : ℝ) * Real.log y)) := by gcongr
        _ = (5 / 8 : ℝ) * Real.log 2 * (y / Real.log y) := by
            have : Real.log y ≠ 0 := hylog.ne'
            field_simp
    linarith
  linarith

private lemma primorial_prod_bound (W : ℕ) :
    let P := (Finset.Ioc 0 W).filter Nat.Prime
    1 ≤ ∏ p ∈ P, p ∧ ((∏ p ∈ P, p : ℕ) : ℝ) ≤ Real.exp (Real.log 4 * W) := by
  intro P
  refine ⟨Nat.succ_le_of_lt (Finset.prod_pos fun p hp => by
    dsimp only [P] at hp; exact (Finset.mem_filter.mp hp).2.pos), ?_⟩
  have hpos : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => by
      dsimp only [P] at hp; exact (Finset.mem_filter.mp hp).2.pos
  rw [← Real.exp_log hpos]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
    push_cast
    exact Real.log_prod fun p hp => by
      dsimp only [P] at hp; exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog]
  have hth : ∑ p ∈ P, Real.log (p : ℝ) = thetaN W := by
    unfold thetaN
    rw [Chebyshev.theta_eq_sum_Icc]
    rw [Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, hW⟩, hp⟩ => ⟨⟨Nat.zero_le _, hW⟩, hp⟩,
      fun ⟨⟨_, hW⟩, hp⟩ => ⟨⟨hp.pos, hW⟩, hp⟩⟩
  rw [hth]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg W)

private lemma smooth_rankin_card_le (W : ℕ) (hW : 2 ≤ W) (z σ : ℝ) (hz : 1 ≤ z)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hpow : ∀ p ∈ (Finset.Ioc 0 W).filter Nat.Prime, (p : ℝ) ^ (1 - σ) ≤ 4 / 3)
    (S : Finset ℕ) (hS : ∀ u ∈ S, 1 ≤ u ∧ (u : ℝ) ≤ z ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ≤ W) :
    (S.card : ℝ) ≤ z ^ σ * Real.exp (4 * invPrimeSum W) := by
  let P : Finset ℕ := (Finset.Ioc 0 W).filter Nat.Prime
  let K : ℕ := Nat.floor z + 1
  let φ : ℕ → ((a : ℕ) → a ∈ P → ℕ) := fun u p _ => u.factorization p
  have hfac_sub : ∀ u ∈ S, u.primeFactors ⊆ P := fun u hu p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpu := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpp.pos, (hS u hu).2.2 p hpp hpu⟩, hpp⟩
  have hinj : Set.InjOn φ (S : Set ℕ) := by
    intro u hu v hv heq
    have hu0 : u ≠ 0 := by have := (hS u hu).1; omega
    have hv0 : v ≠ 0 := by have := (hS v hv).1; omega
    refine Nat.eq_of_factorization_eq hu0 hv0 fun p => ?_
    by_cases hp : p ∈ P
    · exact congrFun (congrFun heq p) hp
    · have hu_not : p ∉ u.factorization.support := by
        rw [Nat.support_factorization]
        exact fun h => hp (hfac_sub u hu h)
      have hv_not : p ∉ v.factorization.support := by
        rw [Nat.support_factorization]
        exact fun h => hp (hfac_sub v hv h)
      rw [Finsupp.notMem_support_iff.mp hu_not, Finsupp.notMem_support_iff.mp hv_not]
  have himg : S.image φ ⊆ P.pi (fun _ => Finset.range K) := by
    intro f hf
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.mem_pi]
    intro p hp
    simp only [φ, Finset.mem_range]
    have hu0 : u ≠ 0 := by have := (hS u hu).1; omega
    have hu_fl : u ≤ Nat.floor z := Nat.le_floor (hS u hu).2.1
    exact (Nat.factorization_lt p hu0).trans_le (hu_fl.trans (Nat.le_succ _))
  have hterm : ∀ u ∈ S,
      ∏ x ∈ P.attach, ((x.1 : ℝ) ^ (-σ)) ^ (φ u x.1 x.2) = (u : ℝ) ^ (-σ) := by
    intro u hu
    have hu0 : u ≠ 0 := by have := (hS u hu).1; omega
    simp only [φ]
    rw [Finset.prod_attach P (fun p => ((p : ℝ) ^ (-σ)) ^ (u.factorization p))]
    have hu_prod : (u : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (u.factorization p) := by
      have h1 : ∏ p ∈ P, p ^ u.factorization p = u := by
        calc ∏ p ∈ P, p ^ u.factorization p
            = ∏ p ∈ u.primeFactors, p ^ u.factorization p := by
              symm
              refine Finset.prod_subset (hfac_sub u hu) fun p _ hpnot => ?_
              have h0 : u.factorization p = 0 := by
                rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
                exact hpnot
              simp [h0]
          _ = u := (Nat.prod_primeFactors_pow_factorization hu0).symm
      conv_lhs => rw [← h1]
      push_cast
      rfl
    have hpow_eq : ∀ p ∈ P, ((p : ℝ) ^ (-σ)) ^ (u.factorization p) =
        ((p : ℝ) ^ (u.factorization p)) ^ (-σ) := fun p hp => by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-σ)) (u.factorization p),
        ← Real.rpow_natCast (p : ℝ) (u.factorization p),
        ← Real.rpow_mul hp0, ← Real.rpow_mul hp0, mul_comm]
    have hpr : (∏ p ∈ P, (p : ℝ) ^ (u.factorization p)) ^ (-σ) =
        ∏ p ∈ P, ((p : ℝ) ^ (u.factorization p)) ^ (-σ) :=
      (Real.finsetProd_rpow P (fun p => (p : ℝ) ^ (u.factorization p)) (fun p _ => by positivity) (-σ)).symm
    rw [Finset.prod_congr rfl hpow_eq, ← hpr, ← hu_prod]
  have hnn_pi : ∀ f ∈ P.pi (fun _ => Finset.range K),
      0 ≤ ∏ x ∈ P.attach, ((x.1 : ℝ) ^ (-σ)) ^ (f x.1 x.2) := fun f _ =>
    Finset.prod_nonneg fun x _ => by positivity
  have hgeom : ∀ p ∈ P,
      ∑ k ∈ Finset.range K, ((p : ℝ) ^ (-σ)) ^ k ≤ Real.exp (4 / (p : ℝ)) := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    set r : ℝ := (p : ℝ) ^ (-σ)
    have hr0 : 0 ≤ r := by positivity
    have hr_eq : r = (p : ℝ) ^ (1 - σ) / (p : ℝ) := by
      simp only [r]
      rw [show (-σ : ℝ) = (1 - σ) - 1 by ring, Real.rpow_sub hp_pos, Real.rpow_one]
    have hr_le : r ≤ 2 / 3 := by
      rw [hr_eq]
      have hpow_p : (p : ℝ) ^ (1 - σ) ≤ 4 / 3 := hpow p hp
      calc (p : ℝ) ^ (1 - σ) / p ≤ (4 / 3) / p := by gcongr
        _ ≤ (4 / 3) / 2 := by gcongr
        _ = 2 / 3 := by norm_num
    have h1r : 1 / 3 ≤ 1 - r := by linarith
    have hsum_le : ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
      have hne : r ≠ 1 := by linarith
      rw [geom_sum_eq hne]
      have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
      rw [show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
        have h1ne : r - 1 ≠ 0 := sub_ne_zero.mpr hne
        have h2ne : 1 - r ≠ 0 := by linarith
        field_simp; ring]
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hinv_le : (1 - r)⁻¹ ≤ Real.exp (3 * r) := by
      have hadd : 1 + r / (1 - r) ≤ Real.exp (r / (1 - r)) := by
        linarith [Real.add_one_le_exp (r / (1 - r))]
      have hrew : 1 + r / (1 - r) = (1 - r)⁻¹ := by
        have : 1 - r ≠ 0 := by linarith
        field_simp; ring
      have h3 : r / (1 - r) ≤ 3 * r := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact (hrew ▸ hadd).trans (Real.exp_le_exp.mpr h3)
    have h3r_le : 3 * r ≤ 4 / (p : ℝ) := by
      rw [hr_eq]
      have hpow_p : (p : ℝ) ^ (1 - σ) ≤ 4 / 3 := hpow p hp
      calc 3 * ((p : ℝ) ^ (1 - σ) / p) ≤ 3 * ((4 / 3) / p) := by gcongr
        _ = 4 / p := by ring
    exact hsum_le.trans (hinv_le.trans (Real.exp_le_exp.mpr h3r_le))
  have hsum_bound : ∑ u ∈ S, (u : ℝ) ^ (-σ) ≤ Real.exp (4 * invPrimeSum W) := by
    calc ∑ u ∈ S, (u : ℝ) ^ (-σ)
        = ∑ u ∈ S, ∏ x ∈ P.attach, ((x.1 : ℝ) ^ (-σ)) ^ (φ u x.1 x.2) :=
          (Finset.sum_congr rfl hterm).symm
      _ = ∑ f ∈ S.image φ, ∏ x ∈ P.attach, ((x.1 : ℝ) ^ (-σ)) ^ (f x.1 x.2) :=
          (Finset.sum_image (f := fun f => ∏ x ∈ P.attach, ((x.1 : ℝ) ^ (-σ)) ^ (f x.1 x.2)) hinj).symm
      _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range K),
            ∏ x ∈ P.attach, ((x.1 : ℝ) ^ (-σ)) ^ (f x.1 x.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn_pi f hf
      _ = ∏ p ∈ P, ∑ k ∈ Finset.range K, ((p : ℝ) ^ (-σ)) ^ k :=
          (Finset.prod_sum P (fun _ => Finset.range K) (fun p k => ((p : ℝ) ^ (-σ)) ^ k)).symm
      _ ≤ ∏ p ∈ P, Real.exp (4 / (p : ℝ)) :=
          Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => by positivity) hgeom
      _ = Real.exp (∑ p ∈ P, 4 / (p : ℝ)) := (Real.exp_sum P _).symm
      _ = Real.exp (4 * invPrimeSum W) := by
          congr 1
          rw [← sum_inv_primes_Ioc_zero W, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
  have hlhs : (S.card : ℝ) * z ^ (-σ) ≤ ∑ u ∈ S, (u : ℝ) ^ (-σ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu_pos : (0 : ℝ) < u := by exact_mod_cast (hS u hu).1
    exact Real.rpow_le_rpow_of_nonpos hu_pos (hS u hu).2.1 (by linarith)
  have hz_pos : 0 < z := by linarith
  have hmul := mul_le_mul_of_nonneg_right (hlhs.trans hsum_bound) (Real.rpow_pos_of_pos hz_pos σ).le
  have hcancel : z ^ (-σ) * z ^ σ = 1 := by
    rw [← Real.rpow_add hz_pos, neg_add_cancel, Real.rpow_zero]
  calc (S.card : ℝ) = (S.card : ℝ) * (z ^ (-σ) * z ^ σ) := by rw [hcancel, mul_one]
    _ = ((S.card : ℝ) * z ^ (-σ)) * z ^ σ := by ring
    _ ≤ Real.exp (4 * invPrimeSum W) * z ^ σ := hmul
    _ = z ^ σ * Real.exp (4 * invPrimeSum W) := by ring

private lemma coprime_primorial_Ioc_ge (W a b : ℕ) (hab : a ≤ b) :
    let P := (Finset.Ioc 0 W).filter Nat.Prime
    let M := ∏ p ∈ P, p
    ((b - a : ℝ) - M) * ∏ p ∈ P, (1 - (1 : ℝ) / p) ≤
      (((Finset.Ioc a b).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := by
  intro P M
  have hP0 : ∀ p ∈ P, 0 < p := fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hM_pos : 0 < M := Finset.prod_pos hP0
  have hPc : (P : Set ℕ).Pairwise Nat.Coprime := fun p hp q hq hne =>
    (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hne
  let C : ℕ → ℕ → Prop := fun p n => ¬ p ∣ n
  have hper : ∀ p n, C p n ↔ C p (n % p) := fun p n => by
    simp only [C, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  have hrangeM : ((Finset.range M).filter (fun r => ∀ p ∈ P, ¬ p ∣ r)).card =
      ∏ p ∈ P, (p - 1) := by
    have h1 := card_filter_range_prod C hper P hP0 hPc
    have h2 : ((Finset.range M).filter (fun r => ∀ p ∈ P, ¬ p ∣ r)).card =
        ∏ p ∈ P, ((Finset.range p).filter (C p)).card := by
      dsimp only [M]
      convert h1
    rw [h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have heq : (Finset.range p).filter (C p) = Finset.Ico 1 p := by
      ext r
      simp only [C, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hrp, hnd⟩
        refine ⟨Nat.pos_of_ne_zero fun h0 => hnd (h0 ▸ dvd_zero p), hrp⟩
      · rintro ⟨hr1, hrp⟩
        exact ⟨hrp, fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd
          omega⟩
    rw [heq, Nat.card_Ico]
  have hshift : ∀ X : ℕ,
      ((Finset.range M).filter (fun r => ∀ p ∈ P, ¬ p ∣ (X + r))).card =
        ((Finset.range M).filter (fun r => ∀ p ∈ P, ¬ p ∣ r)).card := by
    intro X
    let f : ℕ → ℕ := fun r => (X + r) % M
    refine Finset.card_bij (fun r _ => f r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Nat.mod_lt _ hM_pos, fun p hp hd => hr.2 p hp ?_⟩
      have hpM : p ∣ M := Finset.dvd_prod_of_mem _ hp
      exact (Nat.dvd_mod_iff hpM).mp hd
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).1
      have h2 := (Finset.mem_filter.mp hr₂).1
      rw [Finset.mem_range] at h1 h2
      have hmod : ∀ x y : ℕ, x < M → y < M → y ≤ x → (X + x) % M = (X + y) % M → x = y := by
        intro x y hx hy hyx hxy
        have hdvd : M ∣ (X + x) - (X + y) := (Nat.modEq_iff_dvd' (by omega)).mp hxy.symm
        have heq2 : (X + x) - (X + y) = x - y := by omega
        rw [heq2] at hdvd
        rcases Nat.eq_zero_or_pos (x - y) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hdvd; omega
      rcases le_total r₂ r₁ with hba | hab'
      · exact hmod r₁ r₂ h1 h2 hba heq
      · exact (hmod r₂ r₁ h2 h1 hab' heq.symm).symm
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      have hmodu : (X + (u + M - X % M) % M) % M = u := by
        have hlt : X % M < M := Nat.mod_lt X hM_pos
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsplit : X + (u + M - X % M) = (X / M + 1) * M + u := by
          have hdm := Nat.div_add_mod X M
          rw [mul_comm] at hdm
          rw [add_mul, one_mul]
          omega
        rw [hsplit, mul_comm (X / M + 1) M, Nat.mul_add_mod, Nat.mod_eq_of_lt hu.1]
      refine ⟨(u + M - X % M) % M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM_pos),
        fun p hp hd => hu.2 p hp ?_⟩, hmodu⟩
      have hpM : p ∣ M := Finset.dvd_prod_of_mem _ hp
      rw [← hmodu]
      exact (Nat.dvd_mod_iff hpM).mpr hd
  let q : ℕ := (b - a) / M
  let S_pair := (Finset.range q).sigma fun j =>
    (Finset.range M).filter (fun r => ∀ p ∈ P, ¬ p ∣ (a + 1 + j * M + r))
  have hinj_pair : ∀ x ∈ S_pair, ∀ y ∈ S_pair,
      a + 1 + x.1 * M + x.2 = a + 1 + y.1 * M + y.2 → x = y := by
    rintro ⟨j₁, r₁⟩ hx ⟨j₂, r₂⟩ hy heq
    simp only [S_pair, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx hy
    have hr1 : r₁ < M := hx.2.1
    have hr2 : r₂ < M := hy.2.1
    have hsum : j₁ * M + r₁ = j₂ * M + r₂ := by
      have : a + 1 + (j₁ * M + r₁) = a + 1 + (j₂ * M + r₂) := by linarith [heq]
      omega
    have hj : j₁ = j₂ := by
      have h1 : (j₁ * M + r₁) / M = j₁ := by
        rw [add_comm, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hr1, zero_add]
      have h2 : (j₂ * M + r₂) / M = j₂ := by
        rw [add_comm, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hr2, zero_add]
      rw [← h1, ← h2, hsum]
    subst hj
    have hr : r₁ = r₂ := by omega
    subst hr; rfl
  have hmaps_pair : ∀ x ∈ S_pair,
      a + 1 + x.1 * M + x.2 ∈ (Finset.Ioc a b).filter (fun n => ∀ p ∈ P, ¬ p ∣ n) := by
    rintro ⟨j, r⟩ hx
    simp only [S_pair, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    have hqm : q * M ≤ b - a := Nat.div_mul_le_self (b - a) M
    have hj_lt : (j + 1) * M ≤ q * M := Nat.mul_le_mul_right M hx.1
    have hjr : j * M + r < (j + 1) * M := by rw [add_mul, one_mul]; omega
    have hlt_sub : j * M + r < b - a := lt_of_lt_of_le hjr (hj_lt.trans hqm)
    have h_eq : a + 1 + j * M + r = a + 1 + (j * M + r) := by ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by rw [h_eq]; omega⟩, hx.2.2⟩
  have hcard_pair : S_pair.card = q * ∏ p ∈ P, (p - 1) := by
    rw [Finset.card_sigma]
    have hconst : ∀ j ∈ Finset.range q,
        ((Finset.range M).filter (fun r => ∀ p ∈ P, ¬ p ∣ (a + 1 + j * M + r))).card =
          ∏ p ∈ P, (p - 1) := fun j _ => by
      change ((Finset.range M).filter (fun r => ∀ p ∈ P, ¬ p ∣ ((a + 1 + j * M) + r))).card = _
      rw [hshift (a + 1 + j * M), hrangeM]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcard_le : q * ∏ p ∈ P, (p - 1) ≤
      ((Finset.Ioc a b).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card := by
    rw [← hcard_pair]
    exact Finset.card_le_card_of_injOn (fun x => a + 1 + x.1 * M + x.2) hmaps_pair hinj_pair
  have hprod_real : ((∏ p ∈ P, (p - 1) : ℕ) : ℝ) = (M : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / p) := by
    rw [Nat.cast_prod]
    dsimp only [M]
    rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := hP0 p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
    rw [Nat.cast_sub hp1, Nat.cast_one]
    field_simp
  have hq_real : (b - a : ℝ) / M - 1 ≤ (q : ℝ) := by
    have hlt : b - a < (q + 1) * M := by
      have h0 := Nat.lt_div_mul_add hM_pos (a := b - a)
      change b - a < q * M + M at h0
      linarith [show q * M + M = (q + 1) * M by ring]
    have hlt' : ((b - a : ℕ) : ℝ) < (((q + 1) * M : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_sub hab] at hlt'
    push_cast at hlt'
    have hM_rpos : (0 : ℝ) < M := by exact_mod_cast hM_pos
    rw [sub_le_iff_le_add, div_le_iff₀ hM_rpos]
    linarith
  have hprod_nn : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p) :=
    Finset.prod_nonneg fun p hp => by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hP0 p hp
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
  have hcard_real : (q : ℝ) * ((M : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / p)) ≤
      (((Finset.Ioc a b).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := by
    rw [← hprod_real]
    exact_mod_cast hcard_le
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  calc ((b - a : ℝ) - M) * ∏ p ∈ P, (1 - (1 : ℝ) / p)
      = ((b - a : ℝ) / M - 1) * ((M : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / p)) := by
          field_simp
    _ ≤ (q : ℝ) * ((M : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / p)) :=
          mul_le_mul_of_nonneg_right hq_real (mul_nonneg (Nat.cast_nonneg M) hprod_nn)
    _ ≤ (((Finset.Ioc a b).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := hcard_real

private lemma exists_not_modEq {k : ℕ} (p : ℕ) (hp : k < p) (h : Fin k → ℕ) :
    ∃ r : ℕ, r < p ∧ ∀ i : Fin k, ¬ p ∣ h i + r := by
  let S : Finset ℕ := Finset.univ.image (fun i : Fin k => (p - h i % p) % p)
  have hcard : S.card < (Finset.range p).card := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
      _ < p := hp
      _ = (Finset.range p).card := (Finset.card_range p).symm
  have hnot : ¬ Finset.range p ⊆ S := fun hsub => absurd (Finset.card_le_card hsub) (not_le.mpr hcard)
  obtain ⟨r, hr_range, hr_not⟩ := Finset.not_subset.mp hnot
  refine ⟨r, Finset.mem_range.mp hr_range, fun i hd => hr_not ?_⟩
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
  have hlt : r < p := Finset.mem_range.mp hr_range
  have hmod0 : (h i + r) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
  have hmod1 : (h i % p + r) % p = 0 := by rwa [Nat.mod_add_mod]
  have him : h i % p < p := Nat.mod_lt _ (by omega)
  by_cases hi0 : h i % p = 0
  · rw [hi0, zero_add, Nat.mod_eq_of_lt hlt] at hmod1
    rw [hi0, Nat.sub_zero, Nat.mod_self, hmod1]
  · have hsum : h i % p + r = p := by
      have : 0 < h i % p + r := by omega
      have : h i % p + r < 2 * p := by omega
      rcases Nat.lt_or_ge (h i % p + r) p with hltp | hgep
      · rw [Nat.mod_eq_of_lt hltp] at hmod1; omega
      · have h2 : (h i % p + r - p) % p = 0 := by rwa [Nat.mod_eq_sub_mod hgep] at hmod1
        rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    have hr_eq : r = p - h i % p := by omega
    rw [← hr_eq, Nat.mod_eq_of_lt hlt]

private lemma greedy_residue_single {p : ℕ} (hp : 2 ≤ p) (T : Finset ℕ) (forbidden : Finset ℕ)
    (hforb : forbidden.card < p) :
    ∃ r : ℕ, r < p ∧ r ∉ forbidden ∧
      ((T.filter (fun g => ¬ p ∣ g + r)).card : ℝ) ≤
        (1 - 1 / (p : ℝ)) * (T.card : ℝ) +
          ((T.filter (fun g => (p - g % p) % p ∈ forbidden)).card : ℝ) / (p : ℝ) := by
  let A : Finset ℕ := (Finset.range p) \ forbidden
  let B : Finset ℕ := T.filter (fun g => (p - g % p) % p ∈ A)
  have hA_pos : 0 < A.card := by
    have h1 : (Finset.range p).card ≤ A.card + forbidden.card := by
      have hsub : Finset.range p ⊆ A ∪ forbidden := fun x hx => by
        by_cases h : x ∈ forbidden
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    omega
  have hA_le : A.card ≤ p := (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range p)
  have hsum : ∑ r ∈ A, (B.filter (fun g => p ∣ g + r)).card = B.card := by
    have hmap : ∀ g ∈ B, (p - g % p) % p ∈ A ∧
        ∀ r ∈ A, (p ∣ g + r ↔ r = (p - g % p) % p) := by
      intro g hg
      have hgA : (p - g % p) % p ∈ A := (Finset.mem_filter.mp hg).2
      refine ⟨hgA, fun r hrA => ?_⟩
      have hrp : r < p := Finset.mem_range.mp (Finset.mem_sdiff.mp hrA).1
      constructor
      · intro hd
        have h0 : (g % p + r) % p = 0 := by rw [Nat.mod_add_mod]; exact Nat.dvd_iff_mod_eq_zero.mp hd
        have hgm : g % p < p := Nat.mod_lt _ (by omega)
        by_cases hg0 : g % p = 0
        · rw [hg0, zero_add, Nat.mod_eq_of_lt hrp] at h0
          rw [hg0, Nat.sub_zero, Nat.mod_self, h0]
        · have : g % p + r = p := by
            rcases Nat.lt_or_ge (g % p + r) p with h1 | h2
            · rw [Nat.mod_eq_of_lt h1] at h0; omega
            · have h3 := h0
              rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h3; omega
          have hr_eq : r = p - g % p := by omega
          rw [← hr_eq, Nat.mod_eq_of_lt hrp]
      · rintro rfl
        have hgm : g % p < p := Nat.mod_lt _ (by omega)
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
        by_cases hg0 : g % p = 0
        · simp [hg0]
        · rw [Nat.mod_eq_of_lt (by omega : p - g % p < p),
            show g % p + (p - g % p) = p by omega, Nat.mod_self]
    have hbij : ∑ r ∈ A, (B.filter (fun g => p ∣ g + r)).card =
        ∑ g ∈ B, ∑ r ∈ A, (if p ∣ g + r then 1 else 0) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hbij]
    calc ∑ g ∈ B, ∑ r ∈ A, (if p ∣ g + r then 1 else 0)
        = ∑ _g ∈ B, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun g hg => ?_
          obtain ⟨hmem, hiff⟩ := hmap g hg
          have : ∑ r ∈ A, (if p ∣ g + r then 1 else 0) =
              ∑ r ∈ A, (if r = (p - g % p) % p then 1 else 0) :=
            Finset.sum_congr rfl fun r hr => by rw [if_congr (hiff r hr) rfl rfl]
          rw [this, Finset.sum_ite_eq', if_pos hmem]
      _ = B.card := by simp
  obtain ⟨r, hrA, hr_ge⟩ : ∃ r ∈ A, B.card ≤ A.card * (B.filter (fun g => p ∣ g + r)).card := by
    by_contra hnone
    push_neg at hnone
    have hlt : ∑ r ∈ A, A.card * (B.filter (fun g => p ∣ g + r)).card < ∑ _r ∈ A, B.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hA_pos) hnone
    rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  have hrp : r < p := Finset.mem_range.mp (Finset.mem_sdiff.mp hrA).1
  have hr_not : r ∉ forbidden := (Finset.mem_sdiff.mp hrA).2
  refine ⟨r, hrp, hr_not, ?_⟩
  let F : Finset ℕ := T.filter (fun g => (p - g % p) % p ∈ forbidden)
  have hT_split : T.card ≤ B.card + F.card := by
    have hsub : T ⊆ B ∪ F := fun g hg => by
      by_cases hmem : (p - g % p) % p ∈ forbidden
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, hmem⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, Finset.mem_sdiff.mpr ?_⟩)
        exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hmem⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hhit_sub : B.filter (fun g => p ∣ g + r) ⊆ T.filter (fun g => p ∣ g + r) := by
    intro g hg
    have hg1 := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg1.1).1, hg1.2⟩
  have hT_sum : (T.filter (fun g => ¬ p ∣ g + r)).card + (T.filter (fun g => p ∣ g + r)).card = T.card := by
    rw [add_comm, Finset.card_filter_add_card_filter_not]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hA_rpos : (0 : ℝ) < A.card := by exact_mod_cast hA_pos
  have hB_hit_real : (B.card : ℝ) / (p : ℝ) ≤ ((T.filter (fun g => p ∣ g + r)).card : ℝ) := by
    have h1 : (B.card : ℝ) ≤ (A.card : ℝ) * ((B.filter (fun g => p ∣ g + r)).card : ℝ) := by
      exact_mod_cast hr_ge
    have h2 : (A.card : ℝ) * ((B.filter (fun g => p ∣ g + r)).card : ℝ) ≤
        (p : ℝ) * ((B.filter (fun g => p ∣ g + r)).card : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA_le) (Nat.cast_nonneg _)
    have h3 : ((B.filter (fun g => p ∣ g + r)).card : ℝ) ≤
        ((T.filter (fun g => p ∣ g + r)).card : ℝ) := by exact_mod_cast Finset.card_le_card hhit_sub
    rw [div_le_iff₀ hp_pos]
    linarith [mul_le_mul_of_nonneg_left h3 hp_pos.le]
  have hT_split_r : (T.card : ℝ) - (F.card : ℝ) ≤ (B.card : ℝ) := by
    have : (T.card : ℝ) ≤ (B.card : ℝ) + (F.card : ℝ) := by exact_mod_cast hT_split
    linarith
  have hdiv_r : ((T.card : ℝ) - (F.card : ℝ)) / (p : ℝ) ≤ (B.card : ℝ) / (p : ℝ) :=
    div_le_div_of_nonneg_right hT_split_r hp_pos.le
  have hT_sum_r : ((T.filter (fun g => ¬ p ∣ g + r)).card : ℝ) +
      ((T.filter (fun g => p ∣ g + r)).card : ℝ) = (T.card : ℝ) := by exact_mod_cast hT_sum
  calc ((T.filter (fun g => ¬ p ∣ g + r)).card : ℝ)
      = (T.card : ℝ) - ((T.filter (fun g => p ∣ g + r)).card : ℝ) := by linarith
    _ ≤ (T.card : ℝ) - ((T.card : ℝ) - (F.card : ℝ)) / (p : ℝ) := by linarith
    _ = (1 - 1 / (p : ℝ)) * (T.card : ℝ) + (F.card : ℝ) / (p : ℝ) := by ring

private lemma greedy_residue_finset (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (T : Finset ℕ) (forb : ℕ → Finset ℕ) (hforb : ∀ p ∈ Q, (forb p).card < p) :
    ∃ a : ℕ → ℕ, (∀ p ∈ Q, a p < p ∧ a p ∉ forb p) ∧
      ((T.filter (fun g => ∀ p ∈ Q, ¬ p ∣ g + a p)).card : ℝ) ≤
        (T.card : ℝ) * (∏ p ∈ Q, (1 - (1 : ℝ) / p)) +
          ∑ p ∈ Q, ((T.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ) := by
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
    simp
  | @insert p Q hpQ ih =>
    have hQ2' : ∀ q ∈ Q, 2 ≤ q := fun q hq => hQ2 q (Finset.mem_insert_of_mem hq)
    have hforb' : ∀ q ∈ Q, (forb q).card < q := fun q hq => hforb q (Finset.mem_insert_of_mem hq)
    obtain ⟨a₀, ha₀_ok, ha₀_card⟩ := ih hQ2' hforb'
    let T_Q : Finset ℕ := T.filter (fun g => ∀ q ∈ Q, ¬ q ∣ g + a₀ q)
    obtain ⟨r, hrp, hr_not, hr_card⟩ := greedy_residue_single
      (hQ2 p (Finset.mem_insert_self p Q)) T_Q (forb p) (hforb p (Finset.mem_insert_self p Q))
    let a : ℕ → ℕ := fun q => if q = p then r else a₀ q
    refine ⟨a, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqQ
      · simp [a, hrp, hr_not]
      · have hne : q ≠ p := fun h => hpQ (h ▸ hqQ)
        simpa [a, hne] using ha₀_ok q hqQ
    · have hfilt_eq : T.filter (fun g => ∀ q ∈ insert p Q, ¬ q ∣ g + a q) =
          T_Q.filter (fun g => ¬ p ∣ g + r) := by
        ext g
        simp only [T_Q, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hg, h⟩
          refine ⟨⟨hg, fun q hqQ => ?_⟩, ?_⟩
          · have hne : q ≠ p := fun heq => hpQ (heq ▸ hqQ)
            simpa [a, hne] using h q (Or.inr hqQ)
          · simpa [a] using h p (Or.inl rfl)
        · rintro ⟨⟨hg, hQ⟩, hp_g⟩
          refine ⟨hg, fun q hq => ?_⟩
          rcases hq with rfl | hqQ
          · simpa [a] using hp_g
          · have hne : q ≠ p := fun heq => hpQ (heq ▸ hqQ)
            simpa [a, hne] using hQ q hqQ
      rw [hfilt_eq]
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by have := hQ2 p (Finset.mem_insert_self p Q); omega : 0 < p)
      have h1p_nn : 0 ≤ 1 - 1 / (p : ℝ) := by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p (Finset.mem_insert_self p Q)
        have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
        linarith
      have h1p_le1 : 1 - 1 / (p : ℝ) ≤ 1 := by
        have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
      have herr_sub : ((T_Q.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ) ≤
          ((T.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hp_pos.le
        exact_mod_cast Finset.card_le_card (fun g hg => by
          simp only [T_Q, Finset.mem_filter] at hg ⊢
          exact ⟨hg.1.1, hg.2⟩)
      have hsum_nn : 0 ≤ ∑ q ∈ Q, ((T.filter (fun g => (q - g % q) % q ∈ forb q)).card : ℝ) / (q : ℝ) :=
        Finset.sum_nonneg fun q _ => by positivity
      have hmul_sum : (1 - 1 / (p : ℝ)) *
          ∑ q ∈ Q, ((T.filter (fun g => (q - g % q) % q ∈ forb q)).card : ℝ) / (q : ℝ) ≤
          ∑ q ∈ Q, ((T.filter (fun g => (q - g % q) % q ∈ forb q)).card : ℝ) / (q : ℝ) :=
        mul_le_of_le_one_left hsum_nn h1p_le1
      rw [Finset.prod_insert hpQ, Finset.sum_insert hpQ]
      calc ((T_Q.filter (fun g => ¬ p ∣ g + r)).card : ℝ)
          ≤ (1 - 1 / (p : ℝ)) * (T_Q.card : ℝ) +
              ((T_Q.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ) := hr_card
        _ ≤ (1 - 1 / (p : ℝ)) * ((T.card : ℝ) * ∏ q ∈ Q, (1 - 1 / (q : ℝ)) +
              ∑ q ∈ Q, ((T.filter (fun g => (q - g % q) % q ∈ forb q)).card : ℝ) / (q : ℝ)) +
              ((T.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ) := by
            gcongr
        _ = (T.card : ℝ) * ((1 - 1 / (p : ℝ)) * ∏ q ∈ Q, (1 - 1 / (q : ℝ))) +
              (1 - 1 / (p : ℝ)) * ∑ q ∈ Q, ((T.filter (fun g => (q - g % q) % q ∈ forb q)).card : ℝ) / (q : ℝ) +
              ((T.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ) := by ring
        _ ≤ _ := by linarith

private lemma greedy_matching (k : ℕ) (S Q : Finset ℕ) (hSQ : S.card + k ≤ Q.card)
    (forb : ℕ → Finset ℕ) (hforb : ∀ p ∈ Q, (forb p).card < p)
    (havoid : ∀ g ∈ S, (Q.filter (fun p => (p - g % p) % p ∈ forb p)).card ≤ k) :
    ∃ a : ℕ → ℕ, (∀ p ∈ Q, a p < p ∧ a p ∉ forb p) ∧
      (∀ g ∈ S, ∃ p ∈ Q, p ∣ g + a p) := by
  induction S using Finset.induction_on generalizing Q with
  | empty =>
    have hpick : ∀ p : ℕ, p ∈ Q → ∃ r : ℕ, r < p ∧ r ∉ forb p := fun p hp => by
      have hcard : (forb p).card < (Finset.range p).card := by
        rw [Finset.card_range]; exact hforb p hp
      have hnot : ¬ Finset.range p ⊆ forb p := fun h => absurd (Finset.card_le_card h) (not_le.mpr hcard)
      obtain ⟨r, hr1, hr2⟩ := Finset.not_subset.mp hnot
      exact ⟨r, Finset.mem_range.mp hr1, hr2⟩
    let a : ℕ → ℕ := fun p => if hp : p ∈ Q then Classical.choose (hpick p hp) else 0
    refine ⟨a, fun p hp => ?_, fun g hg => absurd hg (Finset.notMem_empty _)⟩
    simpa [a, hp] using Classical.choose_spec (hpick p hp)
  | @insert g S hgS ih =>
    have hbad : (Q.filter (fun p => (p - g % p) % p ∈ forb p)).card ≤ k :=
      havoid g (Finset.mem_insert_self g S)
    have hQ_gt : k < Q.card := by
      rw [Finset.card_insert_of_notMem hgS] at hSQ
      omega
    have hgood_nonempty : (Q.filter (fun p => (p - g % p) % p ∉ forb p)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : Q ⊆ Q.filter (fun p => (p - g % p) % p ∈ forb p) := fun p hp => by
        by_cases h : (p - g % p) % p ∈ forb p
        · exact Finset.mem_filter.mpr ⟨hp, h⟩
        · exfalso; have : p ∈ Q.filter (fun p => (p - g % p) % p ∉ forb p) := Finset.mem_filter.mpr ⟨hp, h⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
      have := Finset.card_le_card hsub
      omega
    obtain ⟨p, hp_good⟩ := hgood_nonempty
    have hpQ : p ∈ Q := (Finset.mem_filter.mp hp_good).1
    have hp_not : (p - g % p) % p ∉ forb p := (Finset.mem_filter.mp hp_good).2
    have hp_pos : 0 < p := by have := hforb p hpQ; omega
    have hSQ' : S.card + k ≤ (Q.erase p).card := by
      rw [Finset.card_erase_of_mem hpQ]
      rw [Finset.card_insert_of_notMem hgS] at hSQ
      omega
    have hforb' : ∀ q ∈ Q.erase p, (forb q).card < q := fun q hq => hforb q (Finset.mem_of_mem_erase hq)
    have havoid' : ∀ x ∈ S, ((Q.erase p).filter (fun q => (q - x % q) % q ∈ forb q)).card ≤ k :=
      fun x hx => (Finset.card_le_card (fun q hq => by
        simp only [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_of_mem_erase hq.1, hq.2⟩)).trans (havoid x (Finset.mem_insert_of_mem hx))
    obtain ⟨a₀, ha₀_ok, ha₀_match⟩ := ih (Q.erase p) hSQ' hforb' havoid'
    let r := (p - g % p) % p
    let a : ℕ → ℕ := fun q => if q = p then r else a₀ q
    refine ⟨a, ?_, ?_⟩
    · intro q hq
      by_cases hqp : q = p
      · subst hqp; simp [a, r, hp_not, Nat.mod_lt _ hp_pos]
      · simpa [a, hqp] using ha₀_ok q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · refine ⟨p, hpQ, ?_⟩
        simp only [a, ↓reduceIte, r]
        have hgm : x % p < p := Nat.mod_lt _ hp_pos
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
        by_cases hx0 : x % p = 0
        · simp [hx0]
        · rw [Nat.mod_eq_of_lt (by omega : p - x % p < p),
            show x % p + (p - x % p) = p by omega, Nat.mod_self]
      · obtain ⟨q, hq_er, hq_dvd⟩ := ha₀_match x hxS
        have hqp : q ≠ p := Finset.ne_of_mem_erase hq_er
        exact ⟨q, Finset.mem_of_mem_erase hq_er, by simpa [a, hqp] using hq_dvd⟩

/- ### Section 4: Subinterval block selection, greedy residue sieve, and main theorem -/

private noncomputable def L_bfm (y : ℝ) : ℝ :=
  y * Real.exp (-(Real.log y) ^ ((1 : ℝ) / 4))

private noncomputable def W0_bfm (y : ℝ) : ℕ :=
  ⌊(Real.log (Real.log y)) ^ 3⌋₊

private noncomputable def W1_bfm (y : ℝ) : ℕ :=
  ⌊Real.exp (Real.log y / (40 * Real.log (Real.log y)))⌋₊

private noncomputable def zSieve (y : ℝ) : ℕ :=
  ⌊y ^ ((1 : ℝ) / 4)⌋₊

private lemma harmonic_Icc_le_log_add_one (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ Real.log (max M 1 : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hsub : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum2 : ∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / (m : ℝ) ≤
        ∑ m ∈ Finset.Icc 2 M, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm1 : 1 ≤ m - 1 := by omega
      have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hdiff : Real.log ((m - 1 : ℕ) : ℝ) + (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) := by
        -- Use log(x) - log(x-1) ≥ 1/x via exp(1/x) ≤ x/(x-1), i.e., 1 - 1/x ≤ exp(-1/x)
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have h1m : 1 - (1 : ℝ) / m = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          field_simp
        have hexp : (1 - (1 : ℝ) / m) ≤ Real.exp (-(1 : ℝ) / m) := by
          have h1 : 1 - (1 : ℝ) / m = 1 + (-(1 / (m : ℝ))) := by ring
          have h2 : -(1 : ℝ) / m = -(1 / (m : ℝ)) := by ring
          rw [h1, h2]
          linarith [Real.add_one_le_exp (-(1 / (m : ℝ)))]
        have hexp' : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp (-(1 : ℝ) / m) := h1m ▸ hexp
        have hlog' := Real.log_le_log (by positivity) hexp'
        rw [Real.log_div hpos.ne' hm0.ne', Real.log_exp] at hlog'
        have h1' : -(1 : ℝ) / m = -(1 / (m : ℝ)) := by ring
        linarith
      linarith
    have htele : ∀ K : ℕ, 1 ≤ K → ∑ m ∈ Finset.Icc 2 K, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
        Real.log (K : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        have hIcc : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have hmax : (max M 1 : ℕ) = M := Nat.max_eq_left hM
    have hteleM := htele M hM
    rw [hsub, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    have hsum1 : ∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / (m : ℝ) ≤ Real.log (M : ℝ) := hsum2.trans_eq hteleM
    have hmax_r : (max (M : ℝ) 1) = (M : ℝ) := max_eq_left (by exact_mod_cast hM)
    rw [hmax_r]
    linarith

private lemma sum_inv_sq_Ioc_le (W₀ W₁ : ℕ) (hW₀ : 1 ≤ W₀) :
    ∑ p ∈ (Finset.Ioc W₀ W₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (W₀ : ℝ) := by
  have hsub : (Finset.Ioc W₀ W₁).filter Nat.Prime ⊆ Finset.Ioc W₀ W₁ := Finset.filter_subset _ _
  have h1 : ∑ p ∈ (Finset.Ioc W₀ W₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Ioc W₀ W₁, (1 : ℝ) / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : ∑ n ∈ Finset.Ioc W₀ W₁, (1 : ℝ) / (n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Ioc W₀ W₁, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_gt : W₀ < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hle : ((n - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    have hdiv : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos) hle
    have hpart : 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) = 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      have : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; ring
    linarith
  have h3 : ∑ n ∈ Finset.Ioc W₀ W₁, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) ≤ 1 / (W₀ : ℝ) := by
    by_cases hle : W₀ ≤ W₁
    · have htele : ∀ K : ℕ, W₀ ≤ K →
          ∑ n ∈ Finset.Ioc W₀ K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
            1 / (W₀ : ℝ) - 1 / (K : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp
        | succ K hK ih =>
          have hIoc : Finset.Ioc W₀ (K + 1) = insert (K + 1) (Finset.Ioc W₀ K) := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
          ring
      rw [htele W₁ hle]
      have : 0 ≤ 1 / (W₁ : ℝ) := by positivity
      linarith
    · have hemp : Finset.Ioc W₀ W₁ = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      positivity
  linarith

private lemma tendsto_log_pow_div_rpow (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun y : ℝ => (Real.log y) ^ n / y ^ a) Filter.atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop ha)
  have ht1 : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ (a / ((n : ℝ) + 1))) Filter.atTop (nhds 0) :=
    tendsto_log_div_rpow (a / ((n : ℝ) + 1)) (by positivity)
  have htpow : Filter.Tendsto (fun y : ℝ => (Real.log y / y ^ (a / ((n : ℝ) + 1))) ^ n)
      Filter.atTop (nhds ((0 : ℝ) ^ n)) := ht1.pow n
  have hlim : (0 : ℝ) ^ n = 0 := zero_pow hn.ne'
  rw [hlim] at htpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htpow ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
    rw [div_pow, ← Real.rpow_natCast (y ^ (a / ((n : ℝ) + 1))) n, ← Real.rpow_mul hy0.le]
    refine div_le_div_of_nonneg_left (pow_nonneg hlog_nn n) (Real.rpow_pos_of_pos hy0 _) ?_
    refine Real.rpow_le_rpow_of_exponent_le hy ?_
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hn1]
    nlinarith

private lemma construct_h_bfm (k : ℕ) (hk : 1 ≤ k) (β : Fin k → ℝ) (hβmono : Monotone β)
    (hβ0 : ∀ i, 0 ≤ β i) (x y z : ℝ) (hx : 1 ≤ x) (hy1 : 1 ≤ y) (hL_le_y : L_bfm y ≤ y)
    (hBz : ∀ i, β i * x * y + y + L_bfm y ≤ z)
    (W₀ : ℕ) (hW₀ : 2 ≤ W₀) (hzs : 2 ≤ zSieve y) (hy_pos : 0 < y)
    (hstep_bad : ∀ i : Fin k,
      let a_i := ⌊β i * x * y + y + ((i : ℝ) / (k : ℝ)) * L_bfm y⌋₊
      let b_i := ⌊β i * x * y + y + (((i : ℝ) + 1 / 2) / (k : ℝ)) * L_bfm y⌋₊
      let P₀ := (Finset.Ioc 0 W₀).filter Nat.Prime
      let M₀ := ∏ p ∈ P₀, p
      (k : ℝ) * ((⌊z / y⌋₊ : ℝ) *
        ((zSieve y : ℝ) + (((b_i - a_i : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) + (zSieve y : ℝ) ^ 2))
        < ((b_i - a_i : ℝ) - M₀) * ∏ p ∈ P₀, (1 - (1 : ℝ) / p)) :
    ∃ h : Fin k → ℕ,
      (∀ i j : Fin k, i < j → h i < h j) ∧
      (∀ i : Fin k, 0 < h i ∧ (h i : ℝ) ≤ z) ∧
      (∀ i : Fin k, ∀ p ∈ (Finset.Ioc 0 W₀).filter Nat.Prime, ¬ p ∣ h i) ∧
      (∀ i j : Fin k, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p : ℝ) ≤ y) ∧
      (∀ i : Fin k, |(h i : ℝ) - (β i * x * y + y)| ≤ L_bfm y) := by
  let a_fn : Fin k → ℕ := fun i => ⌊β i * x * y + y + ((i : ℝ) / (k : ℝ)) * L_bfm y⌋₊
  let b_fn : Fin k → ℕ := fun i => ⌊β i * x * y + y + (((i : ℝ) + 1 / 2) / (k : ℝ)) * L_bfm y⌋₊
  let P₀ : Finset ℕ := (Finset.Ioc 0 W₀).filter Nat.Prime
  let M₀ : ℕ := ∏ p ∈ P₀, p
  have hL_pos : 0 < L_bfm y := by
    unfold L_bfm; positivity
  have hB_nn : ∀ i : Fin k, 0 ≤ β i * x * y + y := fun i => by
    have := hβ0 i; positivity
  have ha_le_b : ∀ i : Fin k, a_fn i ≤ b_fn i := fun i => by
    refine Nat.floor_mono ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hfrac : ((i : ℝ) / (k : ℝ)) ≤ (((i : ℝ) + 1 / 2) / (k : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) hk_pos.le
    linarith [mul_le_mul_of_nonneg_right hfrac hL_pos.le]
  have hb_le_a_succ : ∀ i j : Fin k, i < j → b_fn i ≤ a_fn j := fun i j hij => by
    refine Nat.floor_mono ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hij_nat : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have hij_real : (i : ℝ) + 1 / 2 ≤ (j : ℝ) := by
      have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij_nat
      linarith
    have hfrac : (((i : ℝ) + 1 / 2) / (k : ℝ)) ≤ ((j : ℝ) / (k : ℝ)) :=
      div_le_div_of_nonneg_right hij_real hk_pos.le
    have hBmono : β i * x * y + y ≤ β j * x * y + y := by
      have hbm := hβmono hij.le
      have hxy : 0 ≤ x * y := by positivity
      linarith [mul_le_mul_of_nonneg_right hbm hxy]
    linarith [mul_le_mul_of_nonneg_right hfrac hL_pos.le]
  have hmem_props : ∀ (i : Fin k) (n : ℕ), n ∈ Finset.Ioc (a_fn i) (b_fn i) →
      0 < n ∧ (n : ℝ) ≤ z ∧ |(n : ℝ) - (β i * x * y + y)| ≤ L_bfm y := by
    intro i n hn
    have hna : a_fn i < n := (Finset.mem_Ioc.mp hn).1
    have hnb : n ≤ b_fn i := (Finset.mem_Ioc.mp hn).2
    have hB_ge1 : 1 ≤ β i * x * y + y := by
      have := hβ0 i
      have h0 : 0 ≤ β i * x * y := by positivity
      linarith
    have hlow_real : β i * x * y + y ≤ (n : ℝ) := by
      have hfloor_ge : (1 : ℝ) ≤ (a_fn i : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ a_fn i + 1)
      have hn_ge : (a_fn i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hna
      have hlt : β i * x * y + y ≤ β i * x * y + y + ((i : ℝ) / (k : ℝ)) * L_bfm y := by
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
        have : 0 ≤ ((i : ℝ) / (k : ℝ)) * L_bfm y := by positivity
        linarith
      have hlt2 : β i * x * y + y + ((i : ℝ) / (k : ℝ)) * L_bfm y < (a_fn i : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith
    have hhigh_real : (n : ℝ) ≤ β i * x * y + y + L_bfm y := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hi1 : (i : ℝ) + 1 / 2 ≤ (k : ℝ) := by
        have : (i : ℕ) + 1 ≤ k := i.isLt
        have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hfrac1 : (((i : ℝ) + 1 / 2) / (k : ℝ)) ≤ 1 := (div_le_one hk_pos).mpr hi1
      have hfloor_le : (b_fn i : ℝ) ≤ β i * x * y + y + (((i : ℝ) + 1 / 2) / (k : ℝ)) * L_bfm y :=
        Nat.floor_le (by have := hB_nn i; positivity)
      have hn_le : (n : ℝ) ≤ (b_fn i : ℝ) := by exact_mod_cast hnb
      linarith [mul_le_mul_of_nonneg_right hfrac1 hL_pos.le]
    have hz_le : (n : ℝ) ≤ z := hhigh_real.trans (hBz i)
    have hn_pos : 0 < n := by
      have : (1 : ℝ) ≤ (n : ℝ) := hB_ge1.trans hlow_real
      exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
    have habs : |(n : ℝ) - (β i * x * y + y)| ≤ L_bfm y := by
      rw [abs_le]
      constructor <;> linarith
    exact ⟨hn_pos, hz_le, habs⟩
  have hexists_next : ∀ (s : ℕ) (hs : s < k) (h_prev : ∀ j : ℕ, j < s → ℕ),
      (∀ j (hj : j < s), h_prev j hj ∈ Finset.Ioc (a_fn ⟨j, hj.trans hs⟩) (b_fn ⟨j, hj.trans hs⟩)) →
      ∃ n ∈ (Finset.Ioc (a_fn ⟨s, hs⟩) (b_fn ⟨s, hs⟩)).filter (fun n => ∀ p ∈ P₀, ¬ p ∣ n),
        ∀ j (hj : j < s), ∀ p : ℕ, p.Prime →
          (p : ℤ) ∣ (n : ℤ) - (h_prev j hj : ℤ) → (p : ℝ) ≤ y := by
    intro s hs h_prev hprev_mem
    let is : Fin k := ⟨s, hs⟩
    let good := (Finset.Ioc (a_fn is) (b_fn is)).filter (fun n => ∀ p ∈ P₀, ¬ p ∣ n)
    have hgood_ge : ((b_fn is - a_fn is : ℝ) - M₀) * ∏ p ∈ P₀, (1 - (1 : ℝ) / p) ≤
        (good.card : ℝ) :=
      coprime_primorial_Ioc_ge W₀ (a_fn is) (b_fn is) (ha_le_b is)
    let bad_for : ℕ → Finset ℕ := fun j =>
      if hj : j < s then
        (Finset.Ioc (a_fn is) (b_fn is)).filter (fun n =>
          ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℤ) ∣ (n : ℤ) - (h_prev j hj : ℤ))
      else ∅
    have hbad_card : ∀ j (hj : j < s),
        ((bad_for j).card : ℝ) ≤ (⌊z / y⌋₊ : ℝ) *
          ((zSieve y : ℝ) + (((b_fn is - a_fn is : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) +
            (zSieve y : ℝ) ^ 2) := by
      intro j hj
      dsimp only [bad_for]
      rw [dif_pos hj]
      let hj_k : Fin k := ⟨j, hj.trans hs⟩
      let h_j := h_prev j hj
      have hh_mem := hprev_mem j hj
      have hh_props := hmem_props hj_k h_j hh_mem
      have hh_le_a : h_j ≤ a_fn is :=
        (Finset.mem_Ioc.mp hh_mem).2.trans (hb_le_a_succ hj_k is hj)
      let M_hi : ℕ := ⌊z / y⌋₊
      let S_m : ℕ → Finset ℕ := fun m =>
        ((Finset.Ioc ((a_fn is - h_j) / m)
            ((a_fn is - h_j) / m + ((b_fn is - a_fn is) / m + 1))).filter Nat.Prime).image
          (fun p => h_j + m * p)
      have hsub_u : (Finset.Ioc (a_fn is) (b_fn is)).filter (fun n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℤ) ∣ (n : ℤ) - (h_j : ℤ)) ⊆
          (Finset.Icc 1 M_hi).biUnion S_m := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioc] at hn
        rcases hn with ⟨⟨hna, hnb⟩, ⟨p, hp, hpy, hdvd⟩⟩
        have hdiff_pos : 0 < n - h_j := by omega
        have hdvd_nat : p ∣ n - h_j := by
          have : ((n - h_j : ℕ) : ℤ) = (n : ℤ) - (h_j : ℤ) := by omega
          exact_mod_cast (this ▸ hdvd : ((p : ℕ) : ℤ) ∣ ((n - h_j : ℕ) : ℤ))
        obtain ⟨m, hm_eq⟩ := hdvd_nat
        rw [mul_comm] at hm_eq
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at hm_eq; omega
          · exact hm
        have hn_eq_mp : n = h_j + m * p := by omega
        have hn_le_z : (n : ℝ) ≤ z := (hmem_props is n (Finset.mem_Ioc.mpr ⟨hna, hnb⟩)).2.1
        have hmp_le_z : (m : ℝ) * (p : ℝ) ≤ z := by
          have : m * p ≤ n := by omega
          have h1 : ((m * p : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          push_cast at h1; exact h1.trans hn_le_z
        have hm_le_M : m ≤ M_hi := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ hy_pos]
          have hmy_le : (m : ℝ) * y ≤ (m : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hpy.le (Nat.cast_nonneg m)
          exact hmy_le.trans hmp_le_z
        refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le_M⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩, ?_⟩
        · have h1 : a_fn is - h_j < m * p := by omega
          exact Nat.div_lt_of_lt_mul h1
        · have h1 : m * p ≤ (a_fn is - h_j) + (b_fn is - a_fn is) := by omega
          have h2 := Nat.div_le_div_right (c := m) h1
          rw [Nat.mul_div_right p hm_pos] at h2
          have hdiv_add : ((a_fn is - h_j) + (b_fn is - a_fn is)) / m ≤
              (a_fn is - h_j) / m + (b_fn is - a_fn is) / m + 1 := by
            have hd1 := Nat.div_add_mod (a_fn is - h_j) m
            have hd2 := Nat.div_add_mod (b_fn is - a_fn is) m
            have hm1 : (a_fn is - h_j) % m < m := Nat.mod_lt _ hm_pos
            have hm2 : (b_fn is - a_fn is) % m < m := Nat.mod_lt _ hm_pos
            have hlt : (a_fn is - h_j) + (b_fn is - a_fn is) <
                m * ((a_fn is - h_j) / m + (b_fn is - a_fn is) / m + 2) := by
              rw [mul_add, mul_add]; omega
            have := Nat.div_lt_of_lt_mul hlt
            omega
          exact h2.trans hdiv_add
        · omega
      have hcard_m : ∀ m ∈ Finset.Icc 1 M_hi,
          ((S_m m).card : ℝ) ≤ (zSieve y : ℝ) +
            (((b_fn is - a_fn is : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) + (zSieve y : ℝ) ^ 2 := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have himg_le : ((S_m m).card : ℝ) ≤
            (((Finset.Ioc ((a_fn is - h_j) / m)
              ((a_fn is - h_j) / m + ((b_fn is - a_fn is) / m + 1))).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        have hsel := primes_Ioc_le ((a_fn is - h_j) / m) ((b_fn is - a_fn is) / m + 1) (zSieve y) hzs
        have hY_le : (((((b_fn is - a_fn is) / m + 1) + 2 : ℕ) : ℝ)) ≤
            ((b_fn is - a_fn is : ℕ) : ℝ) + 3 := by
          have hd : (b_fn is - a_fn is) / m ≤ b_fn is - a_fn is := Nat.div_le_self _ m
          have h1 : (((((b_fn is - a_fn is) / m + 1) + 2 : ℕ) : ℝ)) ≤
              ((b_fn is - a_fn is : ℕ) : ℝ) + 3 := by
            exact_mod_cast (by omega : (b_fn is - a_fn is) / m + 1 + 2 ≤ b_fn is - a_fn is + 3)
          exact h1
        have hlog_pos : 0 < Real.log (zSieve y : ℝ) := Real.log_pos (by exact_mod_cast hzs)
        have hdiv_le : (((((b_fn is - a_fn is) / m + 1) + 2 : ℕ) : ℝ)) / Real.log (zSieve y : ℝ) ≤
            (((b_fn is - a_fn is : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) :=
          div_le_div_of_nonneg_right hY_le hlog_pos.le
        exact himg_le.trans (hsel.trans (by linarith))
      have hsum_bi : ((Finset.Icc 1 M_hi).biUnion S_m).card ≤ ∑ m ∈ Finset.Icc 1 M_hi, (S_m m).card :=
        Finset.card_biUnion_le
      have hcard_le1 : ((Finset.Ioc (a_fn is) (b_fn is)).filter (fun n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℤ) ∣ (n : ℤ) - (h_j : ℤ))).card ≤
          ∑ m ∈ Finset.Icc 1 M_hi, (S_m m).card := (Finset.card_le_card hsub_u).trans hsum_bi
      have hcard_r : (((Finset.Ioc (a_fn is) (b_fn is)).filter (fun n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℤ) ∣ (n : ℤ) - (h_j : ℤ))).card : ℝ) ≤
          ∑ m ∈ Finset.Icc 1 M_hi, ((S_m m).card : ℝ) := by
        exact_mod_cast hcard_le1
      have hsum_const : ∑ _m ∈ Finset.Icc 1 M_hi,
          ((zSieve y : ℝ) + (((b_fn is - a_fn is : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) +
            (zSieve y : ℝ) ^ 2) =
          (M_hi : ℝ) * ((zSieve y : ℝ) + (((b_fn is - a_fn is : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) +
            (zSieve y : ℝ) ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact (hcard_r.trans ((Finset.sum_le_sum hcard_m).trans_eq hsum_const))
    have htotal_bad : (((Finset.range s).biUnion bad_for).card : ℝ) < (good.card : ℝ) := by
      have h1 : (((Finset.range s).biUnion bad_for).card : ℝ) ≤
          ∑ j ∈ Finset.range s, ((bad_for j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ j ∈ Finset.range s, ((bad_for j).card : ℝ) ≤
          (s : ℝ) * ((⌊z / y⌋₊ : ℝ) *
            ((zSieve y : ℝ) + (((b_fn is - a_fn is : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) +
              (zSieve y : ℝ) ^ 2)) := by
        have hterm : ∀ j ∈ Finset.range s,
            ((bad_for j).card : ℝ) ≤ (⌊z / y⌋₊ : ℝ) *
              ((zSieve y : ℝ) + (((b_fn is - a_fn is : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) +
                (zSieve y : ℝ) ^ 2) := fun j hj => hbad_card j (Finset.mem_range.mp hj)
        exact (Finset.sum_le_sum hterm).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hs_le_k : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs.le
      have hterm_nn : 0 ≤ (⌊z / y⌋₊ : ℝ) *
          ((zSieve y : ℝ) + (((b_fn is - a_fn is : ℕ) : ℝ) + 3) / Real.log (zSieve y : ℝ) +
            (zSieve y : ℝ) ^ 2) := by
        have : 0 < Real.log (zSieve y : ℝ) := Real.log_pos (by exact_mod_cast hzs)
        positivity
      have h3 : (s : ℝ) * _ ≤ (k : ℝ) * _ := mul_le_mul_of_nonneg_right hs_le_k hterm_nn
      have h4 := hstep_bad is
      dsimp only at h4
      have hgood_ge' : ((b_fn is - a_fn is : ℕ) : ℝ) - M₀ = (b_fn is - a_fn is : ℝ) - M₀ := by
        rw [Nat.cast_sub (ha_le_b is)]
      linarith
    have hnot : ¬ good ⊆ (Finset.range s).biUnion bad_for := fun hsub => by
      have : (good.card : ℝ) ≤ (((Finset.range s).biUnion bad_for).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    obtain ⟨n, hn_good, hn_not_bad⟩ := Finset.not_subset.mp hnot
    refine ⟨n, hn_good, fun j hj p hp hd => ?_⟩
    by_contra hgt
    push Not at hgt
    apply hn_not_bad
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
    dsimp only [bad_for]
    rw [dif_pos hj]
    dsimp only [good] at hn_good
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn_good).1, ⟨p, hp, hgt, hd⟩⟩
  have hbuild : ∀ s : ℕ, ∀ (hs : s ≤ k), ∃ (f : ∀ j, j < s → ℕ),
      (∀ j (hj : j < s), f j hj ∈ (Finset.Ioc (a_fn (⟨j, hj.trans_le hs⟩ : Fin k))
        (b_fn (⟨j, hj.trans_le hs⟩ : Fin k))).filter (fun n => ∀ p ∈ P₀, ¬ p ∣ n)) ∧
      (∀ j₁ j₂ (hj₁ : j₁ < s) (hj₂ : j₂ < s), j₁ < j₂ → ∀ p : ℕ, p.Prime →
        (p : ℤ) ∣ (f j₂ hj₂ : ℤ) - (f j₁ hj₁ : ℤ) → (p : ℝ) ≤ y) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j),
        fun j hj => absurd hj (Nat.not_lt_zero j),
        fun j₁ _ hj₁ => absurd hj₁ (Nat.not_lt_zero j₁)⟩
    | succ s ih =>
      intro hs
      obtain ⟨f₀, hf₀_mem, hf₀_diff⟩ := ih (Nat.le_of_succ_le hs)
      have hex := hexists_next s hs f₀ (fun j hj => (Finset.mem_filter.mp (hf₀_mem j hj)).1)
      let n_s := Classical.choose hex
      have hn_s := Classical.choose_spec hex
      refine ⟨fun j hj => if hjs : j < s then f₀ j hjs else n_s, ?_, ?_⟩
      · intro j hj
        by_cases hjs : j < s
        · simpa [hjs] using hf₀_mem j hjs
        · have hjs_eq : j = s := by omega
          simp only [hjs, ↓reduceDIte]
          convert hn_s.1 using 2 <;> simp [hjs_eq]
      · intro j₁ j₂ hj₁ hj₂ h12 p hp hdvd
        by_cases h2s : j₂ < s
        · have h1s : j₁ < s := h12.trans h2s
          simpa [h1s, h2s] using hf₀_diff j₁ j₂ h1s h2s h12 p hp (by simpa [h1s, h2s] using hdvd)
        · have h2eq : j₂ = s := by omega
          have h1s : j₁ < s := by omega
          simp only [h1s, h2s, ↓reduceDIte] at hdvd
          exact hn_s.2 j₁ h1s p hp hdvd
  obtain ⟨f, hf_mem, hf_diff⟩ := hbuild k le_rfl
  let h : Fin k → ℕ := fun i => f i.1 i.2
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hi_mem := (Finset.mem_filter.mp (hf_mem i.1 i.2)).1
    have hj_mem := (Finset.mem_filter.mp (hf_mem j.1 j.2)).1
    rw [Fin.eta] at hi_mem hj_mem
    have h1 := (Finset.mem_Ioc.mp hi_mem).2
    have h2 := (Finset.mem_Ioc.mp hj_mem).1
    have h3 := hb_le_a_succ i j hij
    exact h1.trans_lt (h3.trans_lt h2)
  · intro i
    have hm := hmem_props i (h i) (by
      have := (Finset.mem_filter.mp (hf_mem i.1 i.2)).1
      rwa [Fin.eta] at this)
    exact ⟨hm.1, hm.2.1⟩
  · intro i p hp
    exact (Finset.mem_filter.mp (hf_mem i.1 i.2)).2 p hp
  · intro i j hij p hp hdvd
    exact hf_diff i.1 j.1 i.2 j.2 hij p hp hdvd
  · intro i
    have hm := hmem_props i (h i) (by
      have := (Finset.mem_filter.mp (hf_mem i.1 i.2)).1
      rwa [Fin.eta] at this)
    exact hm.2.2

private lemma mod_eq_of_neg_mod_eq {p a b : ℕ} (hp : 0 < p)
    (heq : (p - a % p) % p = (p - b % p) % p) : a % p = b % p := by
  have ha : a % p < p := Nat.mod_lt a hp
  have hb : b % p < p := Nat.mod_lt b hp
  by_cases ha0 : a % p = 0 <;> by_cases hb0 : b % p = 0
  · omega
  · have hlt : p - b % p < p := by omega
    rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hlt] at heq
    omega
  · have hlt : p - a % p < p := by omega
    rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hlt] at heq
    omega
  · have hlt1 : p - a % p < p := by omega
    have hlt2 : p - b % p < p := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
    omega

private lemma unique_residue_mul_mod {p m t : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hmp : m < p) :
    ∃ r : ℕ, r < p ∧ ∀ q : ℕ, (m * q) % p = t % p ↔ q % p = r := by
  have hcop : Nat.Coprime m p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd hm1 hd
      omega
  let f : ℕ → ℕ := fun q => (m * q) % p
  have hinj : Set.InjOn f (Finset.range p) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hmod : ∀ x y : ℕ, x < p → y < p → y ≤ x → (m * x) % p = (m * y) % p → x = y := by
      intro x y hx hy hyx hxy
      have hmle : m * y ≤ m * x := Nat.mul_le_mul_left m hyx
      have hdvd : p ∣ (m * x) - (m * y) := (Nat.modEq_iff_dvd' hmle).mp hxy.symm
      have heq : (m * x) - (m * y) = m * (x - y) := by rw [Nat.mul_sub_left_distrib]
      rw [heq] at hdvd
      have hdvd' : p ∣ x - y := hcop.symm.dvd_of_dvd_mul_left hdvd
      rcases Nat.eq_zero_or_pos (x - y) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd'; omega
    rcases le_total b a with hba | hab'
    · exact hmod a b ha hb hba hab
    · exact (hmod b a hb ha hab' hab.symm).symm
  have hsub : (Finset.range p).image f ⊆ Finset.range p := by
    intro u hu
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  have heq : (Finset.range p).image f = Finset.range p :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  have hmem : t % p ∈ (Finset.range p).image f := by
    rw [heq]; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  obtain ⟨r, hr_range, hfr⟩ := Finset.mem_image.mp hmem
  have hrp : r < p := Finset.mem_range.mp hr_range
  refine ⟨r, hrp, fun q => ?_⟩
  constructor
  · intro hmq
    have h1 : f (q % p) = f r := by
      simp only [f] at hfr ⊢
      calc (m * (q % p)) % p = ((m % p) * ((q % p) % p)) % p := Nat.mul_mod m (q % p) p
        _ = ((m % p) * (q % p)) % p := by rw [Nat.mod_mod]
        _ = (m * q) % p := (Nat.mul_mod m q p).symm
        _ = t % p := hmq
        _ = (m * r) % p := hfr.symm
    exact hinj (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)) hr_range h1
  · intro hqp
    calc (m * q) % p = ((m % p) * (q % p)) % p := Nat.mul_mod m q p
      _ = ((m % p) * (r % p)) % p := by rw [hqp, Nat.mod_eq_of_lt hrp]
      _ = (m * r) % p := (Nat.mul_mod m r p).symm
      _ = t % p := hfr

private lemma greedy_error_AP_bound (k : ℕ) (W₀ W₁ M_mq M_mid zN Z z_sieve : ℕ)
    (hW₀ : 2 ≤ W₀) (hM_lt : M_mq < W₀) (hzs : 2 ≤ z_sieve)
    (h : Fin k → ℕ) (z y : ℝ) (hz0 : 0 ≤ z) (hlog_y : 0 < Real.log y)
    (hap_bound : ∀ p ∈ ((Finset.Ioc W₀ W₁).filter Nat.Prime).filter (· ≠ Z),
      (z_sieve : ℝ) + 2 * ((zN / p + 2 : ℕ) : ℝ) / Real.log (z_sieve : ℝ) + (z_sieve : ℝ) ^ 2 ≤
        20 * z / ((p : ℝ) * Real.log y)) :
    let Q₁ := ((Finset.Ioc W₀ W₁).filter Nat.Prime).filter (· ≠ Z)
    let T_mq := (Finset.Ioc 0 zN).filter (fun g =>
      ∃ m q : ℕ, 1 ≤ m ∧ m ≤ M_mq ∧ q.Prime ∧ M_mid < q ∧ g = m * q)
    let forb : ℕ → Finset ℕ := fun p => Finset.univ.image (fun i : Fin k => (p - h i % p) % p)
    ∑ p ∈ Q₁, ((T_mq.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ) ≤
      (k : ℝ) * (M_mq : ℝ) * (20 * z / Real.log y) / (W₀ : ℝ) := by
  intro Q₁ T_mq forb
  have hper_p : ∀ p ∈ Q₁,
      ((T_mq.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) ≤
        (k : ℝ) * (M_mq : ℝ) * (20 * z / ((p : ℝ) * Real.log y)) := by
    intro p hp
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp_gt : W₀ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).1
    let r_fn : Fin k → ℕ → ℕ := fun i m =>
      if hm : 1 ≤ m ∧ m < p then
        Classical.choose (unique_residue_mul_mod hp_prime hm.1 hm.2 (t := h i))
      else 0
    have hsub : T_mq.filter (fun g => (p - g % p) % p ∈ forb p) ⊆
        (Finset.univ : Finset (Fin k)).biUnion (fun i =>
          (Finset.Icc 1 M_mq).biUnion (fun m =>
            ((Finset.Ioc 0 zN).filter (fun q => q.Prime ∧ q % p = r_fn i m)).image (fun q => m * q))) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      have hg_ioc := (Finset.mem_filter.mp hg.1).1
      rcases (Finset.mem_filter.mp hg.1).2 with ⟨m, q, hm1, hm_le, hqp, hqM, hgm⟩
      obtain ⟨i, _, him⟩ := Finset.mem_image.mp hg.2
      have hmod_eq : (m * q) % p = h i % p := by
        rw [← hgm]
        exact mod_eq_of_neg_mod_eq hp_prime.pos him.symm
      have hm_lt_p : m < p := hm_le.trans_lt (hM_lt.trans hp_gt)
      have hspec := Classical.choose_spec
        (unique_residue_mul_mod hp_prime hm1 hm_lt_p (t := h i))
      have hqr : q % p = r_fn i m := by
        dsimp only [r_fn]
        rw [dif_pos ⟨hm1, hm_lt_p⟩]
        exact (hspec.2 q).mp hmod_eq
      have hq_pos : 0 < q := hqp.pos
      have hq_le : q ≤ zN := by
        have hgz : g ≤ zN := (Finset.mem_Ioc.mp hg_ioc).2
        have hqm : q ≤ m * q := Nat.le_mul_of_pos_left q hm1
        omega
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨m,
        Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hq_pos, hq_le⟩, hqp, hqr⟩, hgm.symm⟩⟩⟩
    have hcard_im : ∀ (i : Fin k) (m : ℕ),
        ((((Finset.Ioc 0 zN).filter (fun q => q.Prime ∧ q % p = r_fn i m)).image
          (fun q => m * q)).card : ℝ) ≤ 20 * z / ((p : ℝ) * Real.log y) := fun i m => by
      have himg : ((((Finset.Ioc 0 zN).filter (fun q => q.Prime ∧ q % p = r_fn i m)).image
          (fun q => m * q)).card : ℝ) ≤
          (((Finset.Ioc 0 zN).filter (fun q => q.Prime ∧ q % p = r_fn i m)).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact himg.trans ((primes_Ioc_AP_le zN p (r_fn i m) z_sieve hp_prime hzs).trans (hap_bound p hp))
    have hcard1 : ((T_mq.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) ≤
        ∑ i : Fin k, ∑ m ∈ Finset.Icc 1 M_mq,
          ((((Finset.Ioc 0 zN).filter (fun q => q.Prime ∧ q % p = r_fn i m)).image
            (fun q => m * q)).card : ℝ) := by
      have hc1 : (T_mq.filter (fun g => (p - g % p) % p ∈ forb p)).card ≤
          ∑ i : Fin k, ∑ m ∈ Finset.Icc 1 M_mq,
            (((Finset.Ioc 0 zN).filter (fun q => q.Prime ∧ q % p = r_fn i m)).image
              (fun q => m * q)).card := by
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
      exact_mod_cast hc1
    have hcard2 : ∑ i : Fin k, ∑ m ∈ Finset.Icc 1 M_mq,
        ((((Finset.Ioc 0 zN).filter (fun q => q.Prime ∧ q % p = r_fn i m)).image
          (fun q => m * q)).card : ℝ) ≤
        (k : ℝ) * (M_mq : ℝ) * (20 * z / ((p : ℝ) * Real.log y)) := by
      have h1 : ∀ i : Fin k, ∑ m ∈ Finset.Icc 1 M_mq,
          ((((Finset.Ioc 0 zN).filter (fun q => q.Prime ∧ q % p = r_fn i m)).image
            (fun q => m * q)).card : ℝ) ≤ (M_mq : ℝ) * (20 * z / ((p : ℝ) * Real.log y)) := fun i =>
        (Finset.sum_le_sum fun m _ => hcard_im i m).trans_eq (by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
      exact (Finset.sum_le_sum fun i _ => h1 i).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
    exact hcard1.trans hcard2
  have hsum1 : ∑ p ∈ Q₁, ((T_mq.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Q₁, ((k : ℝ) * (M_mq : ℝ) * (20 * z / Real.log y)) * (1 / (p : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℝ) < p := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
      exact_mod_cast this
    have hdiv := div_le_div_of_nonneg_right (hper_p p hp) hp_pos.le
    calc ((T_mq.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ)
        ≤ (k : ℝ) * (M_mq : ℝ) * (20 * z / ((p : ℝ) * Real.log y)) / (p : ℝ) := hdiv
      _ = ((k : ℝ) * (M_mq : ℝ) * (20 * z / Real.log y)) * (1 / (p : ℝ) ^ 2) := by
          have : (p : ℝ) ≠ 0 := hp_pos.ne'
          field_simp
  have hsq : ∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (W₀ : ℝ) := by
    have hsub : Q₁ ⊆ (Finset.Ioc W₀ W₁).filter Nat.Prime := Finset.filter_subset _ _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_sq_Ioc_le W₀ W₁ (by omega))
  have hz_nn : 0 ≤ (k : ℝ) * (M_mq : ℝ) * (20 * z / Real.log y) := by positivity
  calc ∑ p ∈ Q₁, ((T_mq.filter (fun g => (p - g % p) % p ∈ forb p)).card : ℝ) / (p : ℝ)
      ≤ ((k : ℝ) * (M_mq : ℝ) * (20 * z / Real.log y)) * ∑ p ∈ Q₁, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact hsum1
    _ ≤ ((k : ℝ) * (M_mq : ℝ) * (20 * z / Real.log y)) * (1 / (W₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq hz_nn
    _ = (k : ℝ) * (M_mq : ℝ) * (20 * z / Real.log y) / (W₀ : ℝ) := by ring

private lemma solve_for_N_Z_bfm (k : ℕ) (hk : 1 ≤ k) (y z : ℝ) (Z : ℕ)
    (hZ : Z = 1 ∨ Z.Prime) (hy_pos : 0 < y) (hy_log : 0 < Real.log y) (hz_ge1 : 1 ≤ z)
    (W₀ W₁ z_sieve : ℕ) (hW₀ : 2 ≤ W₀) (hkW₀ : k < W₀) (hW₀W₁ : W₀ ≤ W₁)
    (hW₁_mid : W₁ ≤ ⌊y / 8⌋₊) (hzs : 2 ≤ z_sieve)
    (hM_lt : ⌊8 * z / y⌋₊ < W₀) (hz_sq : (⌊z⌋₊ : ℝ) < ((⌊y / 8⌋₊ + 1 : ℕ) : ℝ) ^ 2)
    (h : Fin k → ℕ) (hh_pos_le : ∀ i, 0 < h i ∧ (h i : ℝ) ≤ z)
    (hh_cop0 : ∀ i : Fin k, ∀ p ∈ (Finset.Ioc 0 W₀).filter Nat.Prime, ¬ p ∣ h i)
    (hS_mq_surv :
      let Q₁ := ((Finset.Ioc W₀ W₁).filter Nat.Prime).filter (· ≠ Z)
      let T_mq := (Finset.Ioc 0 ⌊z⌋₊).filter (fun g =>
        ∃ m q : ℕ, 1 ≤ m ∧ m ≤ ⌊8 * z / y⌋₊ ∧ q.Prime ∧ ⌊y / 8⌋₊ < q ∧ g = m * q)
      (T_mq.card : ℝ) * (∏ p ∈ Q₁, (1 - (1 : ℝ) / p)) +
        (k : ℝ) * (⌊8 * z / y⌋₊ : ℝ) * (20 * z / Real.log y) / (W₀ : ℝ) ≤
          (Real.log 2 / 16) * (y / Real.log y))
    (hap_bound : ∀ p ∈ ((Finset.Ioc W₀ W₁).filter Nat.Prime).filter (· ≠ Z),
      (z_sieve : ℝ) + 2 * ((⌊z⌋₊ / p + 2 : ℕ) : ℝ) / Real.log (z_sieve : ℝ) + (z_sieve : ℝ) ^ 2 ≤
        20 * z / ((p : ℝ) * Real.log y))
    (hB_bound : (k : ℝ) * (Real.log z / Real.log (W₁ + 1 : ℝ) + 1) * ((⌊z⌋₊ : ℝ) / (W₁ + 1 : ℝ)) ≤
      (Real.log 2 / 32) * (y / Real.log y))
    (hsmooth_bound : ∀ σ : ℝ, σ = 1 - 10 * Real.log (Real.log y) / Real.log y →
      ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) * ((⌊z⌋₊ : ℝ) ^ σ * Real.exp (4 * invPrimeSum W₁)) ≤
        (Real.log 2 / 32) * (y / Real.log y))
    (hσ_ok : let σ := 1 - 10 * Real.log (Real.log y) / Real.log y
      0 < σ ∧ σ ≤ 1 ∧ ∀ p ∈ (Finset.Ioc 0 W₁).filter Nat.Prime, (p : ℝ) ^ (1 - σ) ≤ 4 / 3)
    (hwin : (Real.log 2 / 4) * (y / Real.log y) ≤
      (((Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ))
    (h9k : (Real.log 2 / 8) * (y / Real.log y) + (k : ℝ) + 1 ≤
      (Real.log 2 / 4) * (y / Real.log y)) :
    ∃ a : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin k, ¬ p ∣ h i + r) ∧
      (∀ g : ℕ, 0 < g → (g : ℝ) ≤ z →
        ((∃ i : Fin k, h i = g) ↔ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y → p ≠ Z → ¬ p ∣ g + a p)) := by
  let M_mid : ℕ := ⌊y / 8⌋₊
  let zN : ℕ := ⌊z⌋₊
  let Q₀ : Finset ℕ := ((Finset.Ioc 0 W₀).filter Nat.Prime).filter (· ≠ Z)
  let Q₁ : Finset ℕ := ((Finset.Ioc W₀ W₁).filter Nat.Prime).filter (· ≠ Z)
  let Q_mid : Finset ℕ := ((Finset.Ioc W₁ M_mid).filter Nat.Prime).filter (· ≠ Z)
  let B_exc : Finset ℕ := Q_mid.filter (fun p => ∃ i : Fin k, p ∣ h i)
  let Q₂ : Finset ℕ := ((Finset.Ioc M_mid ⌊y⌋₊).filter Nat.Prime).filter (· ≠ Z)
  let forb : ℕ → Finset ℕ := fun p => Finset.univ.image (fun i : Fin k => (p - h i % p) % p)
  have hforb_card : ∀ p : ℕ, (forb p).card ≤ k := fun p =>
    Finset.card_image_le.trans_eq (by simp)
  have hQ1_2 : ∀ p ∈ Q₁, 2 ≤ p := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
  have hforb1 : ∀ p ∈ Q₁, (forb p).card < p := fun p hp => by
    have hp_gt : W₀ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    exact (hforb_card p).trans_lt (hkW₀.trans hp_gt)
  let T_mq : Finset ℕ := (Finset.Ioc 0 zN).filter (fun g =>
    ∃ m q : ℕ, 1 ≤ m ∧ m ≤ ⌊8 * z / y⌋₊ ∧ q.Prime ∧ M_mid < q ∧ g = m * q)
  obtain ⟨a₁, ha₁_ok, ha₁_card⟩ := greedy_residue_finset Q₁ hQ1_2 T_mq forb hforb1
  have herr_ap := greedy_error_AP_bound k W₀ W₁ ⌊8 * z / y⌋₊ M_mid zN Z z_sieve
    hW₀ hM_lt hzs h z y (by linarith) hy_log hap_bound
  have hT_mq_rem : ((T_mq.filter (fun g => ∀ p ∈ Q₁, ¬ p ∣ g + a₁ p)).card : ℝ) ≤
      (Real.log 2 / 16) * (y / Real.log y) := by
    have hcomb := ha₁_card.trans (add_le_add le_rfl herr_ap)
    exact hcomb.trans hS_mq_surv
  let T_rem : Finset ℕ := ((Finset.Ioc 0 zN) \ (Finset.univ.image h)).filter (fun g =>
    (∀ p ∈ Q₀, ¬ p ∣ g) ∧ (∀ p ∈ Q₁, ¬ p ∣ g + a₁ p) ∧ (∀ p ∈ Q_mid \ B_exc, ¬ p ∣ g))
  let S_mq_rem : Finset ℕ := T_mq.filter (fun g => ∀ p ∈ Q₁, ¬ p ∣ g + a₁ p)
  let S_B : Finset ℕ := B_exc.biUnion (fun p => (Finset.Ioc 0 zN).filter (fun u => p ∣ u))
  let S_W1 : Finset ℕ := (Finset.Ioc 0 zN).filter (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ W₁)
  let S_smZ : Finset ℕ := (Finset.range (Nat.log 2 zN + 1)).biUnion (fun j => S_W1.image (fun u => Z ^ j * u))
  have hT_rem_sub : T_rem ⊆ S_mq_rem ∪ (S_B ∪ S_smZ) := by
    intro g hg
    rw [Finset.mem_filter, Finset.mem_sdiff] at hg
    rcases hg with ⟨⟨hg_ioc, hg_nh⟩, ⟨hgQ0, hgQ1, hgQmid⟩⟩
    by_cases hmq : ∃ q : ℕ, q.Prime ∧ M_mid < q ∧ q ∣ g
    · obtain ⟨q, hqp, hqM, ⟨m, hgm⟩⟩ := hmq
      rw [mul_comm] at hgm
      have hg_pos : 0 < g := (Finset.mem_Ioc.mp hg_ioc).1
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hgm; omega
        · exact hm
      have hgz : (g : ℝ) ≤ z := ((Finset.mem_Ioc.mp hg_ioc).2 |> fun h =>
        (by exact_mod_cast h : (g : ℝ) ≤ (zN : ℝ)).trans (Nat.floor_le (by linarith)))
      have hm_le : m ≤ ⌊8 * z / y⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hy_pos]
        have hqy : y / 8 < (q : ℝ) := by
          have : M_mid < q := hqM
          have hlt : y / 8 < (M_mid : ℝ) + 1 := Nat.lt_floor_add_one _
          have hle : (M_mid : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
          linarith
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hmul : (m : ℝ) * (y / 8) ≤ (m : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hqy.le hm_nn
        have hmq_r : (m : ℝ) * (q : ℝ) = (g : ℝ) := by exact_mod_cast hgm.symm
        linarith
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hg_ioc, ⟨m, q, hm_pos, hm_le, hqp, hqM, hgm⟩⟩, hgQ1⟩)
    · push Not at hmq
      by_cases hB : ∃ p ∈ B_exc, p ∣ g
      · obtain ⟨p, hpB, hpg⟩ := hB
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨p, hpB, Finset.mem_filter.mpr ⟨hg_ioc, hpg⟩⟩))
      · push Not at hB
        refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        have hg_fac : ∀ p : ℕ, p.Prime → p ∣ g → p ≤ W₁ ∨ p = Z := by
          intro p hp hpg
          by_cases hpZ : p = Z
          · exact Or.inr hpZ
          · by_cases hpW : p ≤ W₁
            · exact Or.inl hpW
            · exfalso
              have hpM : p ≤ M_mid := by
                by_contra hgt
                exact hmq p hp (not_le.mp hgt) hpg
              have hp_mid : p ∈ Q_mid := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_Ioc.mpr ⟨by omega, hpM⟩, hp⟩, hpZ⟩
              by_cases hpB : p ∈ B_exc
              · exact hB p hpB hpg
              · exact hgQmid p (Finset.mem_sdiff.mpr ⟨hp_mid, hpB⟩) hpg
        have hg_pos : 0 < g := (Finset.mem_Ioc.mp hg_ioc).1
        have hg_le : g ≤ zN := (Finset.mem_Ioc.mp hg_ioc).2
        rcases hZ with hZ1 | hZp
        · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _),
            Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_ioc, fun p hp hpg => ?_⟩,
              by simp [hZ1]⟩⟩
          rcases hg_fac p hp hpg with hpW | hp1
          · exact hpW
          · rw [hZ1] at hp1; exact absurd hp1 hp.ne_one
        · let j := g.factorization Z
          let u := g / Z ^ j
          have hdvd : Z ^ j ∣ g := Nat.ordProj_dvd g Z
          have hmul : Z ^ j * u = g := Nat.mul_div_cancel' hdvd
          have hj_pow : 2 ^ j ≤ zN := by
            have h2Z : 2 ^ j ≤ Z ^ j := Nat.pow_le_pow_left hZp.two_le j
            have hZg : Z ^ j ≤ g := Nat.le_of_dvd hg_pos hdvd
            exact h2Z.trans (hZg.trans hg_le)
          have hj_lt : j < Nat.log 2 zN + 1 :=
            Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hj_pow)
          have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
          have hu_le : u ≤ zN := (Nat.div_le_self g (Z ^ j)).trans hg_le
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hu_pos, hu_le⟩,
              fun p hp hpu => ?_⟩, hmul⟩⟩
          have hpg : p ∣ g := hpu.trans (Nat.div_dvd_of_dvd hdvd)
          rcases hg_fac p hp hpg with hpW | hpZ
          · exact hpW
          · exfalso
            have hpow1 : Z ^ (j + 1) ∣ g := by
              rw [pow_succ, ← hmul]
              exact mul_dvd_mul_left (Z ^ j) (hpZ ▸ hpu)
            have hle1 : j + 1 ≤ g.factorization Z :=
              (hZp.pow_dvd_iff_le_factorization hg_pos.ne').mp hpow1
            omega
  have hS_B_card : (S_B.card : ℝ) ≤ (Real.log 2 / 32) * (y / Real.log y) := by
    have hB_card_bound : (B_exc.card : ℝ) ≤ (k : ℝ) * (Real.log z / Real.log (W₁ + 1 : ℝ) + 1) := by
      let B_i : Fin k → Finset ℕ := fun i => B_exc.filter (· ∣ h i)
      have hB_sub : B_exc ⊆ Finset.univ.biUnion B_i := fun p hp => by
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
      have hBi_card : ∀ i : Fin k, ((B_i i).card : ℝ) ≤ Real.log z / Real.log (W₁ + 1 : ℝ) + 1 := fun i => by
        have hprod_dvd : ∏ p ∈ B_i i, p ∣ h i := by
          refine Finset.prod_primes_dvd (h i) (fun p hp => ?_) (fun p hp => (Finset.mem_filter.mp hp).2)
          have hp_mid := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp_mid).1).2.prime
        have hhi_pos : 0 < h i := (hh_pos_le i).1
        have hprod_le : ∏ p ∈ B_i i, p ≤ h i := Nat.le_of_dvd hhi_pos hprod_dvd
        have hlow : (W₁ + 1) ^ (B_i i).card ≤ ∏ p ∈ B_i i, p := by
          have : ∏ _p ∈ B_i i, (W₁ + 1) ≤ ∏ p ∈ B_i i, p := by
            refine Finset.prod_le_prod' fun p hp => ?_
            have hp_mid := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            have hp_gt : W₁ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp_mid).1).1).1
            omega
          simpa using this
        have hpow_z : ((W₁ + 1 : ℝ)) ^ ((B_i i).card) ≤ z := by
          have h1 : ((W₁ + 1 : ℕ) ^ (B_i i).card : ℝ) ≤ (h i : ℝ) := by
            exact_mod_cast hlow.trans hprod_le
          push_cast at h1
          exact h1.trans (hh_pos_le i).2
        have hW1_gt1 : (1 : ℝ) < (W₁ : ℝ) + 1 := by exact_mod_cast (by omega : 1 < W₁ + 1)
        have hlogW : 0 < Real.log (W₁ + 1 : ℝ) := Real.log_pos hW1_gt1
        have hlog_pow := Real.log_le_log (by positivity) hpow_z
        rw [Real.log_pow] at hlog_pow
        have hle : ((B_i i).card : ℝ) ≤ Real.log z / Real.log (W₁ + 1 : ℝ) :=
          (le_div_iff₀ hlogW).mpr hlog_pow
        linarith
      have hcard_sum : (B_exc.card : ℝ) ≤ ∑ i : Fin k, ((B_i i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
      have hsum_le : ∑ i : Fin k, ((B_i i).card : ℝ) ≤
          (k : ℝ) * (Real.log z / Real.log (W₁ + 1 : ℝ) + 1) :=
        (Finset.sum_le_sum fun i _ => hBi_card i).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      exact hcard_sum.trans hsum_le
    have hSB_per : ∀ p ∈ B_exc, (((Finset.Ioc 0 zN).filter (fun u => p ∣ u)).card : ℝ) ≤
        (zN : ℝ) / (W₁ + 1 : ℝ) := fun p hp => by
      have hp_mid := (Finset.mem_filter.mp hp).1
      have hp_gt : W₁ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp_mid).1).1).1
      have hmult_sub : (Finset.Ioc 0 zN).filter (fun u => p ∣ u) ⊆
          (Finset.Icc 1 (zN / p)).image (fun m => p * m) := fun u hu => by
        rw [Finset.mem_filter, Finset.mem_Ioc] at hu
        obtain ⟨m, rfl⟩ := hu.2
        have hm1 : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with rfl | hm; simp at hu; exact hm
        have hmp : m ≤ zN / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hu.1.2)
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmp⟩, rfl⟩
      have hc1 : ((Finset.Ioc 0 zN).filter (fun u => p ∣ u)).card ≤ zN / p := by
        calc ((Finset.Ioc 0 zN).filter (fun u => p ∣ u)).card
            ≤ ((Finset.Icc 1 (zN / p)).image (fun m => p * m)).card := Finset.card_le_card hmult_sub
          _ ≤ (Finset.Icc 1 (zN / p)).card := Finset.card_image_le
          _ = zN / p := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hc2 : ((zN / p : ℕ) : ℝ) ≤ (zN : ℝ) / (p : ℝ) := by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        rw [le_div_iff₀ hp_pos]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le zN p : (zN / p) * p ≤ zN)
      have hc3 : (zN : ℝ) / (p : ℝ) ≤ (zN : ℝ) / (W₁ + 1 : ℝ) := by
        have hW1_pos : (0 : ℝ) < (W₁ : ℝ) + 1 := by positivity
        have hp_ge : (W₁ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg zN) hW1_pos hp_ge
      exact (by exact_mod_cast hc1 : (((Finset.Ioc 0 zN).filter _).card : ℝ) ≤ ((zN / p : ℕ) : ℝ)).trans
        (hc2.trans hc3)
    have hSB_sum : (S_B.card : ℝ) ≤ (B_exc.card : ℝ) * ((zN : ℝ) / (W₁ + 1 : ℝ)) := by
      have hc1 : (S_B.card : ℝ) ≤ ∑ p ∈ B_exc, (((Finset.Ioc 0 zN).filter (fun u => p ∣ u)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      exact hc1.trans ((Finset.sum_le_sum hSB_per).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hW1_nn : 0 ≤ (zN : ℝ) / (W₁ + 1 : ℝ) := by positivity
    exact hSB_sum.trans ((mul_le_mul_of_nonneg_right hB_card_bound hW1_nn).trans hB_bound)
  have hS_smZ_card : (S_smZ.card : ℝ) ≤ (Real.log 2 / 32) * (y / Real.log y) := by
    let σ : ℝ := 1 - 10 * Real.log (Real.log y) / Real.log y
    have hzN_ge1 : (1 : ℝ) ≤ (zN : ℝ) := by
      have : 1 ≤ zN := Nat.le_floor (by exact_mod_cast hz_ge1)
      exact_mod_cast this
    have hSW1 : (S_W1.card : ℝ) ≤ (zN : ℝ) ^ σ * Real.exp (4 * invPrimeSum W₁) :=
      smooth_rankin_card_le W₁ (by omega) (zN : ℝ) σ hzN_ge1 hσ_ok.1 hσ_ok.2.1 hσ_ok.2.2 S_W1
        fun u hu => by
          rw [Finset.mem_filter, Finset.mem_Ioc] at hu
          exact ⟨hu.1.1, by exact_mod_cast hu.1.2, hu.2⟩
    have hbi : (S_smZ.card : ℝ) ≤ ((Nat.log 2 zN + 1 : ℕ) : ℝ) * (S_W1.card : ℝ) := by
      have h1 : S_smZ.card ≤ ∑ _j ∈ Finset.range (Nat.log 2 zN + 1), (S_W1.image _).card :=
        Finset.card_biUnion_le
      have h2 : ∑ j ∈ Finset.range (Nat.log 2 zN + 1), (S_W1.image (fun u => Z ^ j * u)).card ≤
          (Nat.log 2 zN + 1) * S_W1.card := by
        calc ∑ j ∈ Finset.range (Nat.log 2 zN + 1), (S_W1.image (fun u => Z ^ j * u)).card
            ≤ ∑ _j ∈ Finset.range (Nat.log 2 zN + 1), S_W1.card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = (Nat.log 2 zN + 1) * S_W1.card := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact_mod_cast h1.trans h2
    exact hbi.trans ((mul_le_mul_of_nonneg_left hSW1 (Nat.cast_nonneg _)).trans (hsmooth_bound σ rfl))
  have hT_rem_card : (T_rem.card : ℝ) ≤ (Real.log 2 / 8) * (y / Real.log y) := by
    have hc1 : (T_rem.card : ℝ) ≤ (S_mq_rem.card : ℝ) + (S_B.card : ℝ) + (S_smZ.card : ℝ) := by
      have h0 := (Finset.card_le_card hT_rem_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have h0' : (T_rem.card : ℝ) ≤ (S_mq_rem.card : ℝ) + ((S_B.card : ℝ) + (S_smZ.card : ℝ)) := by
        exact_mod_cast h0
      linarith
    linarith
  have hQ2_card : T_rem.card + k ≤ Q₂.card := by
    have hsub : (Finset.Ioc M_mid ⌊y⌋₊).filter Nat.Prime ⊆ insert Z Q₂ := fun p hp => by
      by_cases hpZ : p = Z
      · exact Finset.mem_insert.mpr (Or.inl hpZ)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hpZ⟩)
    have hc1 : (((Finset.Ioc M_mid ⌊y⌋₊).filter Nat.Prime).card : ℝ) ≤ (Q₂.card : ℝ) + 1 := by
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le Z Q₂)
      exact_mod_cast this
    have hc_real : ((T_rem.card + k : ℕ) : ℝ) ≤ (Q₂.card : ℝ) := by
      push_cast; linarith
    exact_mod_cast hc_real
  have hforb2 : ∀ p ∈ Q₂, (forb p).card < p := fun p hp => by
    have hp_gt : M_mid < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    have hk_lt_M : k < M_mid := hkW₀.trans_le (hW₀W₁.trans hW₁_mid)
    exact (hforb_card p).trans_lt (hk_lt_M.trans hp_gt)
  have havoid2 : ∀ g ∈ T_rem, (Q₂.filter (fun p => (p - g % p) % p ∈ forb p)).card ≤ k := by
    intro g hg
    have hg_diff := (Finset.mem_filter.mp hg).1
    have hg_ioc := (Finset.mem_sdiff.mp hg_diff).1
    have hg_nh := (Finset.mem_sdiff.mp hg_diff).2
    have hsub : Q₂.filter (fun p => (p - g % p) % p ∈ forb p) ⊆
        (Finset.univ : Finset (Fin k)).biUnion (fun i => Q₂.filter (fun p => p ∣ Nat.dist g (h i))) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2
      obtain ⟨i, _, him⟩ := Finset.mem_image.mp hp.2
      have hmod : g % p = h i % p := mod_eq_of_neg_mod_eq hp_prime.pos him.symm
      have hdvd : p ∣ Nat.dist g (h i) := by
        rcases le_total g (h i) with hle | hle
        · rw [Nat.dist_eq_sub_of_le hle]
          exact (Nat.modEq_iff_dvd' hle).mp hmod
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]
          exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp.1, hdvd⟩⟩
    have hper_i : ∀ i : Fin k, (Q₂.filter (fun p => p ∣ Nat.dist g (h i))).card ≤ 1 := fun i => by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
      by_contra hne
      have hp1_mem := Finset.mem_filter.mp hp₁
      have hp2_mem := Finset.mem_filter.mp hp₂
      have hp1_p : p₁.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1_mem.1).1).2
      have hp2_p : p₂.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2_mem.1).1).2
      have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp1_p hp2_p).mpr hne
      have hmul_dvd : p₁ * p₂ ∣ Nat.dist g (h i) := hcop.mul_dvd_of_dvd_of_dvd hp1_mem.2 hp2_mem.2
      have hne_i : g ≠ h i := fun heq => hg_nh (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
      have hdist_pos : 0 < Nat.dist g (h i) := Nat.dist_pos_of_ne hne_i
      have hdist_le : Nat.dist g (h i) ≤ zN := by
        have hg_le : g ≤ zN := (Finset.mem_Ioc.mp hg_ioc).2
        have hh_le : h i ≤ zN := Nat.le_floor (hh_pos_le i).2
        rcases le_total g (h i) with hle | hle
        · rw [Nat.dist_eq_sub_of_le hle]; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]; omega
      have hp1_gt : M_mid + 1 ≤ p₁ :=
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1_mem.1).1).1).1
      have hp2_gt : M_mid + 1 ≤ p₂ :=
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2_mem.1).1).1).1
      have hsq_le : ((M_mid + 1 : ℕ) : ℝ) ^ 2 ≤ (zN : ℝ) := by
        have h1 : (M_mid + 1) * (M_mid + 1) ≤ p₁ * p₂ := Nat.mul_le_mul hp1_gt hp2_gt
        have h2 : p₁ * p₂ ≤ Nat.dist g (h i) := Nat.le_of_dvd hdist_pos hmul_dvd
        have h3 : (((M_mid + 1) * (M_mid + 1) : ℕ) : ℝ) ≤ (zN : ℝ) := by
          exact_mod_cast (h1.trans (h2.trans hdist_le))
        push_cast at h3
        push_cast
        nlinarith
      linarith
    calc (Q₂.filter (fun p => (p - g % p) % p ∈ forb p)).card
        ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun i => Q₂.filter (fun p => p ∣ Nat.dist g (h i)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin k, (Q₂.filter (fun p => p ∣ Nat.dist g (h i))).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hper_i i
      _ = k := by simp
  obtain ⟨a₂, ha₂_ok, ha₂_match⟩ := greedy_matching k T_rem Q₂ hQ2_card forb hforb2 havoid2
  let a : ℕ → ℕ := fun p =>
    if p ∈ Q₁ then a₁ p
    else if p ∈ Q₂ then a₂ p
    else if hp : p ∈ B_exc then
      have hp_gt : k < p := hkW₀.trans_le (hW₀W₁.trans
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1.le)
      Classical.choose (exists_not_modEq p hp_gt h)
    else 0
  refine ⟨a, ?_, ?_⟩
  · intro p hp
    by_cases hpW₀ : p ≤ W₀
    · refine ⟨0, fun i => ?_⟩
      simpa using hh_cop0 i p (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, hpW₀⟩, hp⟩)
    · have hp_gt : k < p := hkW₀.trans (by omega)
      exact exists_not_modEq p hp_gt h |>.imp fun r hr => hr.2
  · intro g hg_pos hg_le_z
    have hg_ioc : g ∈ Finset.Ioc 0 zN := Finset.mem_Ioc.mpr ⟨hg_pos, Nat.le_floor hg_le_z⟩
    constructor
    · rintro ⟨i, rfl⟩ p hp hpy hpZ hdvd
      have hp_le : p ≤ ⌊y⌋₊ := Nat.le_floor hpy
      have hi_avoid_forb : ∀ r, r < p → r ∉ forb p → ¬ p ∣ h i + r := fun r hrp hr hd => by
        apply hr
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        have h0 : (h i % p + r) % p = 0 := by rw [Nat.mod_add_mod]; exact Nat.dvd_iff_mod_eq_zero.mp hd
        have him : h i % p < p := Nat.mod_lt _ hp.pos
        by_cases hi0 : h i % p = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt hrp] at h0
          rw [hi0, Nat.sub_zero, Nat.mod_self, h0]
        · have : h i % p + r = p := by
            rcases Nat.lt_or_ge (h i % p + r) p with h1 | h2
            · rw [Nat.mod_eq_of_lt h1] at h0; omega
            · have h3 := h0
              rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h3; omega
          have hr_eq : r = p - h i % p := by omega
          rw [← hr_eq, Nat.mod_eq_of_lt hrp]
      by_cases hpW0 : p ≤ W₀
      · have hp1 : p ∉ Q₁ := fun h => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1; omega
        have hp2 : p ∉ Q₂ := fun h => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
          have : W₀ ≤ M_mid := hW₀W₁.trans hW₁_mid
          omega
        have hpB : p ∉ B_exc := fun h => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1).1
          omega
        have ha0 : a p = 0 := by simp [a, hp1, hp2, hpB]
        rw [ha0, add_zero] at hdvd
        exact hh_cop0 i p (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, hpW0⟩, hp⟩) hdvd
      · by_cases hpW1 : p ≤ W₁
        · have hp1 : p ∈ Q₁ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨by omega, hpW1⟩, hp⟩, hpZ⟩
          have hok := ha₁_ok p hp1
          have ha_eq : a p = a₁ p := by simp [a, hp1]
          rw [ha_eq] at hdvd
          exact hi_avoid_forb (a₁ p) hok.1 hok.2 hdvd
        · by_cases hpM : p ≤ M_mid
          · have hpQm : p ∈ Q_mid := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨by omega, hpM⟩, hp⟩, hpZ⟩
            have hp1 : p ∉ Q₁ := fun h => by
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2; omega
            have hp2 : p ∉ Q₂ := fun h => by
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1; omega
            by_cases hpB : p ∈ B_exc
            · have hp_gt : k < p := hkW₀.trans_le (hW₀W₁.trans
                (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
                  (Finset.mem_filter.mp hpB).1).1).1).1.le)
              have ha_spec := Classical.choose_spec (exists_not_modEq p hp_gt h)
              have ha_eq : a p = Classical.choose (exists_not_modEq p hp_gt h) := by
                simp [a, hp1, hp2, hpB]
              rw [ha_eq] at hdvd
              exact ha_spec.2 i hdvd
            · have ha0 : a p = 0 := by simp [a, hp1, hp2, hpB]
              rw [ha0, add_zero] at hdvd
              exact hpB (Finset.mem_filter.mpr ⟨hpQm, ⟨i, hdvd⟩⟩)
          · have hp2 : p ∈ Q₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨by omega, hp_le⟩, hp⟩, hpZ⟩
            have hp1 : p ∉ Q₁ := fun h => by
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2; omega
            have hok := ha₂_ok p hp2
            have ha_eq : a p = a₂ p := by simp [a, hp1, hp2]
            rw [ha_eq] at hdvd
            exact hi_avoid_forb (a₂ p) hok.1 hok.2 hdvd
    · intro hall
      by_contra hnh
      have hg_sdiff : g ∈ Finset.Ioc 0 zN \ Finset.univ.image h :=
        Finset.mem_sdiff.mpr ⟨hg_ioc, fun him => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp him
          exact hnh ⟨i, hi⟩⟩
      have hg_Trem : g ∈ T_rem := by
        refine Finset.mem_filter.mpr ⟨hg_sdiff, ⟨?_, ?_, ?_⟩⟩
        · intro p hpQ0
          have hp_mem := (Finset.mem_filter.mp hpQ0).1
          have hp_prime := (Finset.mem_filter.mp hp_mem).2
          have hp_leW : p ≤ W₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
          have hp_ley : (p : ℝ) ≤ y := by
            have : p ≤ ⌊y⌋₊ := hp_leW.trans (hW₀W₁.trans hW₁_mid |>.trans (Nat.floor_mono (by linarith)))
            exact (by exact_mod_cast this : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy_pos.le)
          have hpZ : p ≠ Z := (Finset.mem_filter.mp hpQ0).2
          have hp_not1 : p ∉ Q₁ := fun h => by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1; omega
          have hp_not2 : p ∉ Q₂ := fun h => by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
            have : W₀ ≤ M_mid := hW₀W₁.trans hW₁_mid
            omega
          have hp_notB : p ∉ B_exc := fun h => by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1).1
            have : W₀ ≤ W₁ := hW₀W₁
            omega
          have ha0 : a p = 0 := by simp [a, hp_not1, hp_not2, hp_notB]
          simpa [ha0] using hall p hp_prime hp_ley hpZ
        · intro p hpQ1
          have hp_mem := (Finset.mem_filter.mp hpQ1).1
          have hp_prime := (Finset.mem_filter.mp hp_mem).2
          have hp_leW : p ≤ W₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
          have hp_ley : (p : ℝ) ≤ y := by
            have : p ≤ ⌊y⌋₊ := hp_leW.trans (hW₁_mid.trans (Nat.floor_mono (by linarith)))
            exact (by exact_mod_cast this : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy_pos.le)
          have hpZ : p ≠ Z := (Finset.mem_filter.mp hpQ1).2
          have ha_eq : a p = a₁ p := by simp [a, hpQ1]
          rw [← ha_eq]
          exact hall p hp_prime hp_ley hpZ
        · intro p hp_sdiff
          have hpQm := (Finset.mem_sdiff.mp hp_sdiff).1
          have hp_notB := (Finset.mem_sdiff.mp hp_sdiff).2
          have hp_mem := (Finset.mem_filter.mp hpQm).1
          have hp_prime := (Finset.mem_filter.mp hp_mem).2
          have hp_ioc := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1)
          have hp_ley : (p : ℝ) ≤ y := by
            have : p ≤ ⌊y⌋₊ := hp_ioc.2.trans (Nat.floor_mono (by linarith))
            exact (by exact_mod_cast this : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy_pos.le)
          have hpZ : p ≠ Z := (Finset.mem_filter.mp hpQm).2
          have hp_not1 : p ∉ Q₁ := fun h => by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2; omega
          have hp_not2 : p ∉ Q₂ := fun h => by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1; omega
          have ha0 : a p = 0 := by simp [a, hp_not1, hp_not2, hp_notB]
          simpa [ha0] using hall p hp_prime hp_ley hpZ
      obtain ⟨p, hpQ2, hp_dvd⟩ := ha₂_match g hg_Trem
      have hp_mem := (Finset.mem_filter.mp hpQ2).1
      have hp_prime := (Finset.mem_filter.mp hp_mem).2
      have hp_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1
      have hp_ley : (p : ℝ) ≤ y := (by exact_mod_cast hp_ioc.2 : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy_pos.le)
      have hpZ : p ≠ Z := (Finset.mem_filter.mp hpQ2).2
      have hp_not1 : p ∉ Q₁ := fun h => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2; omega
      have ha_eq : a p = a₂ p := by simp [a, hp_not1, hpQ2]
      rw [← ha_eq] at hp_dvd
      exact hall p hp_prime hp_ley hpZ hp_dvd

private lemma bfm_hy_base : ∀ᶠ y : ℝ in Filter.atTop,
    100 ≤ y ∧ 4 ≤ Real.log y ∧ 4 ≤ Real.log (Real.log y) ∧ 1 ≤ Real.log (Real.log (Real.log y)) := by
  have hlog_atTop : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hll_atTop : Filter.Tendsto (fun y : ℝ => Real.log (Real.log y)) Filter.atTop Filter.atTop :=
    hlog_atTop.comp hlog_atTop
  have hlll_atTop : Filter.Tendsto (fun y : ℝ => Real.log (Real.log (Real.log y)))
      Filter.atTop Filter.atTop := hlog_atTop.comp hll_atTop
  filter_upwards [Filter.eventually_ge_atTop (100 : ℝ),
    hlog_atTop.eventually (Filter.eventually_ge_atTop 4),
    hll_atTop.eventually (Filter.eventually_ge_atTop 4),
    hlll_atTop.eventually (Filter.eventually_ge_atTop 1)] with y h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private lemma bfm_L_pow : ∀ᶠ y : ℝ in Filter.atTop, y ^ ((7 : ℝ) / 8) ≤ L_bfm y := by
  have ht : Filter.Tendsto (fun u : ℝ => u ^ ((1 : ℝ) / 4) / u) Filter.atTop (nhds 0) := by
    have ht0 : Filter.Tendsto (fun u : ℝ => u ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    refine ht0.congr' (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun u hu => ?_)
    rw [show -(3 / 4 : ℝ) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub hu, Real.rpow_one]
  have hev : ∀ᶠ u : ℝ in Filter.atTop, u ^ ((1 : ℝ) / 4) / u ≤ 1 / 8 :=
    ht.eventually (eventually_le_nhds (by norm_num))
  filter_upwards [bfm_hy_base, Real.tendsto_log_atTop.eventually hev] with y hy hdiv
  have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
  have hle : (Real.log y) ^ ((1 : ℝ) / 4) ≤ (1 / 8 : ℝ) * Real.log y :=
    (div_le_iff₀ hlog_pos).mp hdiv
  have hexp : Real.exp (-(1 / 8 : ℝ) * Real.log y) ≤ Real.exp (-(Real.log y) ^ ((1 : ℝ) / 4)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hy0 : 0 < y := by linarith [hy.1]
  have hrhs : y ^ (-(1 : ℝ) / 8) = Real.exp (-(1 / 8 : ℝ) * Real.log y) := by
    rw [Real.rpow_def_of_pos hy0]; congr 1; ring
  have hy78 : y ^ ((7 : ℝ) / 8) = y * y ^ (-(1 : ℝ) / 8) := by
    conv_rhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy0]
    congr 1; norm_num
  unfold L_bfm
  rw [hy78, hrhs]
  exact mul_le_mul_of_nonneg_left hexp hy0.le

private lemma bfm_W0_bounds (k M₀_th : ℕ) : ∀ᶠ y : ℝ in Filter.atTop,
    2 ≤ W0_bfm y ∧ k < W0_bfm y ∧ M₀_th ≤ W0_bfm y ∧
    8 * Real.log (Real.log y) < (W0_bfm y : ℝ) ∧
    (1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 3 ≤ (W0_bfm y : ℝ) ∧
    (W0_bfm y : ℝ) ≤ (Real.log (Real.log y)) ^ 3 ∧
    (W0_bfm y : ℝ) + 2 ≤ (Real.log y) ^ ((1 : ℝ) / 6) := by
  have hll_atTop : Filter.Tendsto (fun y : ℝ => Real.log (Real.log y)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hll_big : ∀ᶠ y : ℝ in Filter.atTop,
      max (2 * (k : ℝ) + 4) (max (2 * (M₀_th : ℝ) + 4) 100) ≤ Real.log (Real.log y) :=
    hll_atTop.eventually (Filter.eventually_ge_atTop _)
  have hll_rpow : ∀ᶠ y : ℝ in Filter.atTop,
      (Real.log (Real.log y)) ^ 3 / (Real.log y) ^ ((1 : ℝ) / 6) ≤ 1 / 2 :=
    (Real.tendsto_log_atTop.eventually ((tendsto_log_pow_div_rpow 3 (1 / 6) (by norm_num)).eventually
      (eventually_le_nhds (by norm_num)))).mono fun y hy => hy
  filter_upwards [bfm_hy_base, hll_big, hll_rpow] with y hy hbig hrpow
  have hll4 : 4 ≤ Real.log (Real.log y) := hy.2.2.1
  have hll2_ge : 16 ≤ (Real.log (Real.log y)) ^ 2 := by nlinarith
  have hll3_ge : 64 ≤ (Real.log (Real.log y)) ^ 3 := by nlinarith
  have hW0_lt := Nat.lt_floor_add_one ((Real.log (Real.log y)) ^ 3)
  have hW0_ge : (Real.log (Real.log y)) ^ 3 - 1 < (W0_bfm y : ℝ) := by unfold W0_bfm; linarith
  have hW0_half : (1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 3 ≤ (W0_bfm y : ℝ) := by linarith
  have hW0_le : (W0_bfm y : ℝ) ≤ (Real.log (Real.log y)) ^ 3 := Nat.floor_le (by positivity)
  have hk_r : (k : ℝ) < (W0_bfm y : ℝ) := by
    have : 2 * (k : ℝ) + 4 ≤ Real.log (Real.log y) := hbig.trans' (le_max_left _ _)
    have : (Real.log (Real.log y)) ≤ (Real.log (Real.log y)) ^ 3 := by nlinarith
    linarith
  have hM_r : (M₀_th : ℝ) ≤ (W0_bfm y : ℝ) := by
    have : 2 * (M₀_th : ℝ) + 4 ≤ Real.log (Real.log y) :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hbig
    have : (Real.log (Real.log y)) ≤ (Real.log (Real.log y)) ^ 3 := by nlinarith
    linarith
  have h8ll : 8 * Real.log (Real.log y) < (W0_bfm y : ℝ) := by
    have h100 : 100 ≤ Real.log (Real.log y) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hbig
    nlinarith
  have h2W0 : 2 ≤ W0_bfm y := by
    have h100 : 100 ≤ Real.log (Real.log y) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hbig
    have : (2 : ℝ) ≤ (W0_bfm y : ℝ) := by nlinarith
    exact_mod_cast this
  have hlog16 : 0 < (Real.log y) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos (by linarith [hy.2.1]) _
  have hll_div : (Real.log (Real.log y)) ^ 3 ≤ (1 / 2 : ℝ) * (Real.log y) ^ ((1 : ℝ) / 6) :=
    (div_le_iff₀ hlog16).mp hrpow
  have h16_big : 4 ≤ (Real.log y) ^ ((1 : ℝ) / 6) := by nlinarith
  refine ⟨h2W0, by exact_mod_cast hk_r, by exact_mod_cast hM_r, h8ll, hW0_half, hW0_le, by linarith⟩

private lemma bfm_W1_bounds (k M₀_th : ℕ) : ∀ᶠ y : ℝ in Filter.atTop,
    (Real.log y) ^ ((3 : ℝ) / 4) ≤ Real.log y / (40 * Real.log (Real.log y)) ∧
    (Real.log y) ^ ((2 : ℝ) / 3) + Real.log 2 ≤ (Real.log y) ^ ((3 : ℝ) / 4) ∧
    5 * Real.log (Real.log y) ≤ (Real.log y) ^ ((2 : ℝ) / 3) ∧
    Real.log y / (40 * Real.log (Real.log y)) ≤ (1 / 8 : ℝ) * Real.log y ∧
    W0_bfm y ≤ W1_bfm y ∧ W1_bfm y ≤ ⌊y / 8⌋₊ ∧ 2 ≤ W1_bfm y ∧
    (Real.log y) ^ ((2 : ℝ) / 3) ≤ Real.log ((W1_bfm y : ℝ) + 1) ∧
    (Real.log y) ^ 5 ≤ (W1_bfm y : ℝ) + 1 ∧
    (W1_bfm y : ℝ) ≤ y ^ ((1 : ℝ) / 8) := by
  have hlog_atTop : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have h40 : ∀ᶠ u : ℝ in Filter.atTop, 40 * Real.log u ≤ u ^ ((1 : ℝ) / 4) := by
    have ht := (tendsto_log_div_rpow (1 / 4) (by norm_num)).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / 40 by norm_num))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), ht] with u hu hdiv
    have := (div_le_iff₀ (Real.rpow_pos_of_pos hu _)).mp hdiv
    linarith
  have hdiff : ∀ᶠ u : ℝ in Filter.atTop, u ^ ((2 : ℝ) / 3) + Real.log 2 ≤ u ^ ((3 : ℝ) / 4) := by
    have ht : Filter.Tendsto (fun u : ℝ => Real.log 2 / u ^ ((3 : ℝ) / 4) + u ^ (-(1 / 12 : ℝ)))
        Filter.atTop (nhds (0 + 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))).add
        (tendsto_rpow_neg_atTop (by norm_num))
    rw [add_zero] at ht
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with u hu hb
    have hu34 : 0 < u ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hu _
    have hmul := mul_le_mul_of_nonneg_right hb hu34.le
    have hadd_eq : u ^ (-(1 / 12 : ℝ)) * u ^ ((3 : ℝ) / 4) = u ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hu]; congr 1; norm_num
    have hlog_eq : Real.log 2 / u ^ ((3 : ℝ) / 4) * u ^ ((3 : ℝ) / 4) = Real.log 2 := by
      field_simp
    rw [add_mul, hadd_eq, hlog_eq, one_mul] at hmul
    linarith
  have h5log : ∀ᶠ u : ℝ in Filter.atTop, 5 * Real.log u ≤ u ^ ((2 : ℝ) / 3) := by
    have ht := (tendsto_log_div_rpow (2 / 3) (by norm_num)).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / 5 by norm_num))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), ht] with u hu hb
    have := (div_le_iff₀ (Real.rpow_pos_of_pos hu _)).mp hb
    linarith
  have h8_big : ∀ᶠ y : ℝ in Filter.atTop, 8 ≤ y ^ ((1 : ℝ) / 8) ∧ 8 ≤ 40 * Real.log (Real.log y) := by
    filter_upwards [bfm_hy_base, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually
      (Filter.eventually_ge_atTop 8)] with y hy hr
    exact ⟨hr, by linarith [hy.2.2.1]⟩
  have hy8_ge_rpow : ∀ᶠ y : ℝ in Filter.atTop, y ^ ((1 : ℝ) / 8) ≤ y / 8 := by
    filter_upwards [bfm_hy_base, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).eventually
      (Filter.eventually_ge_atTop (8 : ℝ))] with y hy hr
    have hy0 : 0 < y := by linarith [hy.1]
    have hsplit : y = y ^ ((1 : ℝ) / 8) * y ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add hy0]; norm_num
    have hmul : 8 * y ^ ((1 : ℝ) / 8) ≤ y ^ ((1 : ℝ) / 8) * y ^ ((7 : ℝ) / 8) := by
      rw [mul_comm (8 : ℝ)]; exact mul_le_mul_of_nonneg_left hr (by positivity)
    linarith
  filter_upwards [bfm_hy_base, bfm_W0_bounds k M₀_th, hlog_atTop.eventually h40, hlog_atTop.eventually hdiff,
    hlog_atTop.eventually h5log, h8_big, hy8_ge_rpow] with
    y hy hW0 h40y hdiffy h5logy h8b hy8r
  have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
  have hll_pos : 0 < Real.log (Real.log y) := by linarith [hy.2.2.1]
  have hratio_ge : (Real.log y) ^ ((3 : ℝ) / 4) ≤ Real.log y / (40 * Real.log (Real.log y)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h40y (Real.rpow_pos_of_pos hlog_pos ((3 : ℝ) / 4)).le
    have hadd : (Real.log y) ^ ((3 : ℝ) / 4) * (Real.log y) ^ ((1 : ℝ) / 4) = Real.log y := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    linarith
  have hratio_le : Real.log y / (40 * Real.log (Real.log y)) ≤ (1 / 8 : ℝ) * Real.log y := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 ≤ 40 * Real.log (Real.log y) := h8b.2
    nlinarith
  have hexp_le : Real.exp (Real.log y / (40 * Real.log (Real.log y))) ≤ y ^ ((1 : ℝ) / 8) := by
    have h1 := Real.exp_le_exp.mpr hratio_le
    have h2 : Real.exp ((1 / 8 : ℝ) * Real.log y) = y ^ ((1 : ℝ) / 8) := by
      rw [Real.rpow_def_of_pos (by linarith [hy.1])]; congr 1; ring
    linarith
  have hW1_le_rpow : (W1_bfm y : ℝ) ≤ y ^ ((1 : ℝ) / 8) :=
    (Nat.floor_le (Real.exp_pos _).le).trans hexp_le
  have hW1_le_mid : W1_bfm y ≤ ⌊y / 8⌋₊ := Nat.le_floor (hW1_le_rpow.trans hy8r)
  have hW1_add1_ge : Real.exp ((Real.log y) ^ ((2 : ℝ) / 3)) ≤ (W1_bfm y : ℝ) + 1 := by
    have hlt : Real.exp (Real.log y / (40 * Real.log (Real.log y))) < (W1_bfm y : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hexp23 : Real.exp ((Real.log y) ^ ((2 : ℝ) / 3)) ≤
        Real.exp (Real.log y / (40 * Real.log (Real.log y))) :=
      Real.exp_le_exp.mpr (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    linarith
  have hW1_log : (Real.log y) ^ ((2 : ℝ) / 3) ≤ Real.log ((W1_bfm y : ℝ) + 1) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hW1_add1_ge
    rwa [Real.log_exp] at h1
  have hW1_pow5 : (Real.log y) ^ 5 ≤ (W1_bfm y : ℝ) + 1 := by
    have hexp5 : Real.exp (5 * Real.log (Real.log y)) = (Real.log y) ^ 5 := by
      rw [← Real.rpow_natCast (Real.log y) 5, Real.rpow_def_of_pos hlog_pos]; congr 1; ring
    have hle : Real.exp (5 * Real.log (Real.log y)) ≤ Real.exp ((Real.log y) ^ ((2 : ℝ) / 3)) :=
      Real.exp_le_exp.mpr h5logy
    linarith
  have hW1_ge2 : 2 ≤ W1_bfm y := by
    have : (2 : ℝ) ≤ (W1_bfm y : ℝ) := by
      have h4 : (4 : ℝ) ^ 5 ≤ (W1_bfm y : ℝ) + 1 := by
        have := pow_le_pow_left₀ (by norm_num) hy.2.1 5
        linarith
      linarith
    exact_mod_cast this
  have hW0_le_W1 : W0_bfm y ≤ W1_bfm y := by
    have : (W0_bfm y : ℝ) ≤ (W1_bfm y : ℝ) := by
      have h1 : (W0_bfm y : ℝ) ≤ (Real.log y) ^ ((1 : ℝ) / 6) := by linarith [hW0.2.2.2.2.2.2]
      have h2 : (Real.log y) ^ ((1 : ℝ) / 6) ≤ (Real.log y) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hy.2.1]) (by norm_num)
      rw [Real.rpow_one] at h2
      have h4 : 4 ≤ Real.log y := hy.2.1
      have hp2 : 4 * Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
      have hp3 : 4 * (Real.log y) ^ 2 ≤ (Real.log y) ^ 3 := by nlinarith
      have h5eq : (Real.log y) ^ 5 = (Real.log y) ^ 2 * (Real.log y) ^ 3 := by ring
      have h3 : Real.log y + 1 ≤ (Real.log y) ^ 5 := by nlinarith
      linarith
    exact_mod_cast this
  exact ⟨hratio_ge, hdiffy, h5logy, hratio_le, hW0_le_W1, hW1_le_mid, hW1_ge2, hW1_log, hW1_pow5, hW1_le_rpow⟩

private lemma bfm_zs_bounds : ∀ᶠ y : ℝ in Filter.atTop,
    2 ≤ zSieve y ∧ (1 / 2 : ℝ) * y ^ ((1 : ℝ) / 4) ≤ (zSieve y : ℝ) ∧
    (zSieve y : ℝ) ≤ y ^ ((1 : ℝ) / 4) ∧ (1 / 5 : ℝ) * Real.log y ≤ Real.log (zSieve y : ℝ) := by
  have hr16 : ∀ᶠ y : ℝ in Filter.atTop, 16 ≤ y ^ ((1 : ℝ) / 4) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (Filter.eventually_ge_atTop 16)
  have hlog2_le : ∀ᶠ y : ℝ in Filter.atTop, 20 * Real.log 2 ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (20 * Real.log 2))
  filter_upwards [bfm_hy_base, hr16, hlog2_le] with y hy hr h20
  have hy0 : 0 < y := by linarith [hy.1]
  have hzs_le : (zSieve y : ℝ) ≤ y ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hzs_lt := Nat.lt_floor_add_one (y ^ ((1 : ℝ) / 4))
  have hzs_gt : y ^ ((1 : ℝ) / 4) - 1 < (zSieve y : ℝ) := by unfold zSieve; linarith
  have hzs_half : (1 / 2 : ℝ) * y ^ ((1 : ℝ) / 4) ≤ (zSieve y : ℝ) := by linarith
  have hzs_2 : 2 ≤ zSieve y := by
    have : (2 : ℝ) ≤ (zSieve y : ℝ) := by linarith
    exact_mod_cast this
  have hlog_zs : (1 / 5 : ℝ) * Real.log y ≤ Real.log (zSieve y : ℝ) := by
    have h1 : Real.log ((1 / 2 : ℝ) * y ^ ((1 : ℝ) / 4)) ≤ Real.log (zSieve y : ℝ) :=
      Real.log_le_log (by positivity) hzs_half
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hy0 _).ne',
      Real.log_rpow hy0, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
    linarith
  exact ⟨hzs_2, hzs_half, hzs_le, hlog_zs⟩

private lemma bfm_M0_bad (k : ℕ) (hk : 1 ≤ k) (M₀_th : ℕ) (C₁ : ℝ)
    (hC₁ : ∀ N : ℕ, 2 ≤ N → invPrimeSum N ≤ Real.log 4 * Real.log (Real.log (N : ℝ)) + C₁) :
    ∀ᶠ y : ℝ in Filter.atTop,
      (∏ p ∈ (Finset.Ioc 0 (W0_bfm y)).filter Nat.Prime, (p : ℝ)) ≤ L_bfm y / (8 * (k : ℝ)) ∧
      (Real.log y) ^ (-(1 : ℝ) / 4) ≤
        ∏ p ∈ (Finset.Ioc 0 (W0_bfm y)).filter Nat.Prime, (1 - (1 : ℝ) / p) ∧
      y * Real.log (Real.log y) < ((⌊y / 8⌋₊ + 1 : ℕ) : ℝ) ^ 2 ∧
      16 * (k : ℝ) ≤ L_bfm y ∧
      (k : ℝ) * (Real.log (Real.log y)) *
        (3 * y ^ ((1 : ℝ) / 2) + 3 * L_bfm y / ((k : ℝ) * Real.log y)) <
        (L_bfm y / (4 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_atTop : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hll_atTop : Filter.Tendsto (fun y : ℝ => Real.log (Real.log y)) Filter.atTop Filter.atTop :=
    hlog_atTop.comp hlog_atTop
  have h1 : ∀ᶠ y : ℝ in Filter.atTop,
      Real.log 4 * (Real.log (Real.log y)) ^ 3 ≤ (1 / 4 : ℝ) * Real.log y := by
    have ht := (tendsto_log_pow_div_rpow 3 1 (by norm_num)).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 / (4 * Real.log 4) by positivity))
    filter_upwards [bfm_hy_base, hlog_atTop.eventually ht] with y hy hdiv
    have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
    rw [Real.rpow_one] at hdiv
    have hmul := (div_le_iff₀ hlog_pos).mp hdiv
    have hmul2 := mul_le_mul_of_nonneg_left hmul hlog4_pos.le
    calc Real.log 4 * (Real.log (Real.log y)) ^ 3
        ≤ Real.log 4 * (1 / (4 * Real.log 4) * Real.log y) := hmul2
      _ = (1 / 4 : ℝ) * Real.log y := by field_simp
  have h2 : ∀ᶠ y : ℝ in Filter.atTop, 8 * (k : ℝ) ≤ y ^ ((5 : ℝ) / 8) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 8)).eventually
      (Filter.eventually_ge_atTop (8 * (k : ℝ)))
  have h3 : ∀ᶠ y : ℝ in Filter.atTop,
      2 * (Real.log 4 * Real.log (3 * Real.log (Real.log (Real.log y))) + C₁) ≤
        (1 / 4 : ℝ) * Real.log (Real.log y) := by
    have ht : Filter.Tendsto (fun u : ℝ => Real.log (3 * Real.log u) / Real.log u)
        Filter.atTop (nhds 0) := by
      have ht0 : Filter.Tendsto (fun u : ℝ => Real.log (3 * Real.log u) / (3 * Real.log u))
          Filter.atTop (nhds 0) :=
        ((tendsto_log_div_rpow 1 (by norm_num)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hlog_atTop)).congr
          (fun u => by simp [Function.comp_def, Real.rpow_one])
      have heq : Filter.Tendsto (fun u : ℝ => 3 * (Real.log (3 * Real.log u) / (3 * Real.log u)))
          Filter.atTop (nhds (3 * 0)) := tendsto_const_nhds.mul ht0
      rw [mul_zero] at heq
      refine heq.congr' ?_
      filter_upwards [hlog_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with u hu
      field_simp
    have hev1 := ht.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / (16 * Real.log 4) by positivity))
    have hev2 := hll_atTop.eventually (Filter.eventually_ge_atTop (16 * C₁))
    filter_upwards [bfm_hy_base, hlog_atTop.eventually hev1, hev2] with y hy hdiv hll16
    have hll_pos : 0 < Real.log (Real.log y) := by linarith [hy.2.2.1]
    have hlll_pos : 0 < Real.log (Real.log (Real.log y)) := by linarith [hy.2.2.2]
    have hmul := (div_le_iff₀ hll_pos).mp hdiv
    have hmul2 := mul_le_mul_of_nonneg_left hmul hlog4_pos.le
    have hlll_le : Real.log (Real.log (Real.log y)) ≤ Real.log (Real.log y) := by
      linarith [Real.log_le_sub_one_of_pos hll_pos]
    have hlog3_le : Real.log (3 * Real.log (Real.log (Real.log y))) ≤
        Real.log (3 * Real.log (Real.log y)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hc1 : Real.log 4 * Real.log (3 * Real.log (Real.log (Real.log y))) ≤
        (1 / 16 : ℝ) * Real.log (Real.log y) := by
      calc Real.log 4 * Real.log (3 * Real.log (Real.log (Real.log y)))
          ≤ Real.log 4 * Real.log (3 * Real.log (Real.log y)) :=
            mul_le_mul_of_nonneg_left hlog3_le hlog4_pos.le
        _ ≤ Real.log 4 * (1 / (16 * Real.log 4) * Real.log (Real.log y)) := hmul2
        _ = (1 / 16 : ℝ) * Real.log (Real.log y) := by field_simp
    linarith
  have h4 : ∀ᶠ y : ℝ in Filter.atTop, 64 * Real.log (Real.log y) < y := by
    have ht2 := (tendsto_log_div_rpow 1 (by norm_num)).eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 64 by norm_num))
    filter_upwards [bfm_hy_base, ht2] with y hy hdiv
    have hy0 : 0 < y := by linarith [hy.1]
    rw [Real.rpow_one] at hdiv
    have hlt : Real.log y < (1 / 64 : ℝ) * y := (div_lt_iff₀ hy0).mp hdiv
    have hll_le : Real.log (Real.log y) ≤ Real.log y := by
      have := Real.log_le_sub_one_of_pos (by linarith [hy.2.1] : 0 < Real.log y)
      linarith
    linarith
  have h5 : ∀ᶠ y : ℝ in Filter.atTop,
      16 * (k : ℝ) ≤ y ^ ((7 : ℝ) / 8) ∧
      24 * (k : ℝ) ^ 2 * Real.log (Real.log y) * (Real.log y) ^ ((1 : ℝ) / 4) ≤ y ^ ((3 : ℝ) / 8) ∧
      24 * (k : ℝ) * Real.log (Real.log y) < (Real.log y) ^ ((3 : ℝ) / 4) := by
    have ha := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).eventually
      (Filter.eventually_ge_atTop (16 * (k : ℝ)))
    have hb : Filter.Tendsto (fun y : ℝ => 24 * (k : ℝ) ^ 2 * (Real.log y) ^ 2 / y ^ ((3 : ℝ) / 8))
        Filter.atTop (nhds 0) := by
      simpa [mul_div_assoc] using tendsto_const_nhds.mul (tendsto_log_pow_div_rpow 2 (3 / 8) (by norm_num))
    have hc : Filter.Tendsto (fun u : ℝ => 24 * (k : ℝ) * Real.log u / u ^ ((3 : ℝ) / 4))
        Filter.atTop (nhds 0) := by
      simpa [mul_div_assoc] using tendsto_const_nhds.mul (tendsto_log_div_rpow (3 / 4) (by norm_num))
    filter_upwards [bfm_hy_base, ha, hb.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
      hlog_atTop.eventually (hc.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))] with
      y hy ha' hb' hc'
    have hy0 : 0 < y := by linarith [hy.1]
    have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
    have hmulb := (div_le_iff₀ (Real.rpow_pos_of_pos hy0 _)).mp hb'
    have hll_le : Real.log (Real.log y) ≤ Real.log y := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have hlr_le : (Real.log y) ^ ((1 : ℝ) / 4) ≤ Real.log y := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith [hy.2.1] : 1 ≤ Real.log y) (by norm_num : (1 : ℝ) / 4 ≤ 1)
      simpa using this
    have hb_final : 24 * (k : ℝ) ^ 2 * Real.log (Real.log y) * (Real.log y) ^ ((1 : ℝ) / 4) ≤
        y ^ ((3 : ℝ) / 8) := by
      have hsq : Real.log (Real.log y) * (Real.log y) ^ ((1 : ℝ) / 4) ≤ (Real.log y) ^ 2 := by
        nlinarith [hy.2.2.1]
      have hk0 : 0 ≤ 24 * (k : ℝ) ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hsq hk0]
    have hc_final : 24 * (k : ℝ) * Real.log (Real.log y) < (Real.log y) ^ ((3 : ℝ) / 4) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hlog_pos _)).mp hc' |>.trans_eq (one_mul _)
    exact ⟨ha', hb_final, hc_final⟩
  filter_upwards [bfm_hy_base, bfm_L_pow, bfm_W0_bounds k M₀_th, h1, h2, h3, h4, h5] with
    y hy hLp hW0 h1' h2' h3' h4' h5'
  have hy0 : 0 < y := by linarith [hy.1]
  have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hM0_prod : (∏ p ∈ (Finset.Ioc 0 (W0_bfm y)).filter Nat.Prime, (p : ℝ)) ≤
      L_bfm y / (8 * (k : ℝ)) := by
    have hpb := (primorial_prod_bound (W0_bfm y)).2
    push_cast at hpb
    have hexp1 : Real.exp (Real.log 4 * (W0_bfm y : ℝ)) ≤ y ^ ((1 : ℝ) / 4) := by
      have hle1 : Real.log 4 * (W0_bfm y : ℝ) ≤ (1 / 4 : ℝ) * Real.log y := by
        have : (W0_bfm y : ℝ) ≤ (Real.log (Real.log y)) ^ 3 := hW0.2.2.2.2.2.1
        nlinarith
      have hexp2 : Real.exp ((1 / 4 : ℝ) * Real.log y) = y ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hy0]; congr 1; ring
      exact (Real.exp_le_exp.mpr hle1).trans_eq hexp2
    have hpow_div : y ^ ((1 : ℝ) / 4) ≤ y ^ ((7 : ℝ) / 8) / (8 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h2' (Real.rpow_pos_of_pos hy0 ((1 : ℝ) / 4)).le
      have hadd : y ^ ((1 : ℝ) / 4) * y ^ ((5 : ℝ) / 8) = y ^ ((7 : ℝ) / 8) := by
        rw [← Real.rpow_add hy0]; congr 1; norm_num
      linarith
    exact hpb.trans (hexp1.trans (hpow_div.trans (div_le_div_of_nonneg_right hLp (by positivity))))
  have hP0_prod : (Real.log y) ^ (-(1 : ℝ) / 4) ≤
      ∏ p ∈ (Finset.Ioc 0 (W0_bfm y)).filter Nat.Prime, (1 - (1 : ℝ) / p) := by
    have hge := prod_one_sub_inv_ge ((Finset.Ioc 0 (W0_bfm y)).filter Nat.Prime)
      (fun p hp => (Finset.mem_filter.mp hp).2.two_le)
    rw [sum_inv_primes_Ioc_zero] at hge
    have hinv := hC₁ (W0_bfm y) hW0.1
    have hlogW0 : Real.log ((W0_bfm y : ℕ) : ℝ) ≤ 3 * Real.log (Real.log (Real.log y)) := by
      have h1 : Real.log ((W0_bfm y : ℕ) : ℝ) ≤ Real.log ((Real.log (Real.log y)) ^ 3) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < W0_bfm y)) hW0.2.2.2.2.2.1
      rwa [Real.log_pow] at h1
    have hll_W0 : Real.log (Real.log ((W0_bfm y : ℕ) : ℝ)) ≤
        Real.log (3 * Real.log (Real.log (Real.log y))) := by
      have hW0_2 : (2 : ℝ) ≤ (W0_bfm y : ℝ) := by exact_mod_cast hW0.1
      exact Real.log_le_log (Real.log_pos (by linarith)) hlogW0
    have h2inv : 2 * invPrimeSum (W0_bfm y) ≤ (1 / 4 : ℝ) * Real.log (Real.log y) := by
      have := mul_le_mul_of_nonneg_left hll_W0 hlog4_pos.le
      linarith
    have hrpow_eq : (Real.log y) ^ (-(1 : ℝ) / 4) = Real.exp (-(1 / 4 : ℝ) * Real.log (Real.log y)) := by
      rw [Real.rpow_def_of_pos hlog_pos]; congr 1; ring
    rw [hrpow_eq]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hge
  have hsq_lt : y * Real.log (Real.log y) < ((⌊y / 8⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : y / 8 < ((⌊y / 8⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have hsq : (y / 8) ^ 2 < ((⌊y / 8⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1 : y * Real.log (Real.log y) < y * (y / 64) :=
      mul_lt_mul_of_pos_left (by linarith) hy0
    linarith [show y * (y / 64) = (y / 8) ^ 2 by ring]
  have hbad_lt : (k : ℝ) * Real.log (Real.log y) *
      (3 * y ^ ((1 : ℝ) / 2) + 3 * L_bfm y / ((k : ℝ) * Real.log y)) <
      (L_bfm y / (4 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4) := by
    have hrpow_pos : 0 < (Real.log y) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hlog_pos _
    have hrpow_inv : (Real.log y) ^ (-(1 : ℝ) / 4) * (Real.log y) ^ ((1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hlog_pos, show (-(1 : ℝ) / 4 + (1 : ℝ) / 4) = 0 by norm_num, Real.rpow_zero]
    have hterm1 : 3 * (k : ℝ) * Real.log (Real.log y) * y ^ ((1 : ℝ) / 2) ≤
        (L_bfm y / (8 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h5'.2.1 (Real.rpow_pos_of_pos hy0 ((1 : ℝ) / 2)).le
      have hadd : y ^ ((3 : ℝ) / 8) * y ^ ((1 : ℝ) / 2) = y ^ ((7 : ℝ) / 8) := by
        rw [← Real.rpow_add hy0]; congr 1; norm_num
      have h1' : ((24 * (k : ℝ) ^ 2 * Real.log (Real.log y)) * y ^ ((1 : ℝ) / 2)) *
          (Real.log y) ^ ((1 : ℝ) / 4) ≤ L_bfm y := by linarith [hadd, hmul, hLp]
      have hmul2 := mul_le_mul_of_nonneg_right h1' hrpow_pos.le
      have h2' : ((24 * (k : ℝ) ^ 2 * Real.log (Real.log y)) * y ^ ((1 : ℝ) / 2)) *
          ((Real.log y) ^ ((1 : ℝ) / 4) * (Real.log y) ^ (-(1 : ℝ) / 4)) =
          (24 * (k : ℝ) ^ 2 * Real.log (Real.log y)) * y ^ ((1 : ℝ) / 2) := by
        rw [mul_comm ((Real.log y) ^ ((1 : ℝ) / 4)), hrpow_inv, mul_one]
      have hlhs : (3 * (k : ℝ) * Real.log (Real.log y) * y ^ ((1 : ℝ) / 2) *
          (8 * (k : ℝ))) =
          (24 * (k : ℝ) ^ 2 * Real.log (Real.log y) * y ^ ((1 : ℝ) / 2)) := by ring
      linarith
    have hterm2 : (k : ℝ) * Real.log (Real.log y) * (3 * L_bfm y / ((k : ℝ) * Real.log y)) <
        (L_bfm y / (8 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4) := by
      have hL_pos : 0 < L_bfm y := by unfold L_bfm; positivity
      have heq1 : (k : ℝ) * Real.log (Real.log y) * (3 * L_bfm y / ((k : ℝ) * Real.log y)) =
          (3 * Real.log (Real.log y) / Real.log y) * L_bfm y := by field_simp
      have heq2 : (L_bfm y / (8 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4) =
          (1 / (8 * (k : ℝ)) * (Real.log y) ^ (-(1 : ℝ) / 4)) * L_bfm y := by ring
      rw [heq1, heq2]
      refine mul_lt_mul_of_pos_right ?_ hL_pos
      have hsplit : (Real.log y) ^ ((3 : ℝ) / 4) = Real.log y * (Real.log y) ^ (-(1 : ℝ) / 4) := by
        conv_rhs => lhs; rw [← Real.rpow_one (Real.log y)]
        rw [← Real.rpow_add hlog_pos]
        congr 1; norm_num
      have hlt_mul : 24 * (k : ℝ) * Real.log (Real.log y) < Real.log y * (Real.log y) ^ (-(1 : ℝ) / 4) := by
        linarith [h5'.2.2, hsplit]
      rw [div_lt_iff₀ hlog_pos]
      have heq3 : (1 / (8 * (k : ℝ)) * (Real.log y) ^ (-(1 : ℝ) / 4)) * Real.log y =
          (Real.log y * (Real.log y) ^ (-(1 : ℝ) / 4)) / (8 * (k : ℝ)) := by ring
      rw [heq3, lt_div_iff₀ (by positivity)]
      linarith
    have hsum_eq : (k : ℝ) * Real.log (Real.log y) *
        (3 * y ^ ((1 : ℝ) / 2) + 3 * L_bfm y / ((k : ℝ) * Real.log y)) =
        3 * (k : ℝ) * Real.log (Real.log y) * y ^ ((1 : ℝ) / 2) +
          (k : ℝ) * Real.log (Real.log y) * (3 * L_bfm y / ((k : ℝ) * Real.log y)) := by ring
    have h2_eq : 2 * ((L_bfm y / (8 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4)) =
        (L_bfm y / (4 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4) := by ring
    linarith
  exact ⟨hM0_prod, hP0_prod, hsq_lt, hLp.trans' h5'.1, hbad_lt⟩

private lemma bfm_win9k (k : ℕ) : ∀ᶠ y : ℝ in Filter.atTop,
    (Real.log 2 / 8 : ℝ) * (y / Real.log y) + (k : ℝ) + 1 ≤
      (Real.log 2 / 4 : ℝ) * (y / Real.log y) := by
  have hsq := eventually_sqrt_le_mul_div_log (Real.log 2 / (8 * ((k : ℝ) + 1))) (by positivity)
  have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (Filter.eventually_ge_atTop ((k : ℝ) + 1))
  filter_upwards [h1, hsq] with y hy1 hy2
  rw [← Real.sqrt_eq_rpow] at hy1
  have hmul := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  have hcancel : ((k : ℝ) + 1) * (Real.log 2 / (8 * ((k : ℝ) + 1)) * (y / Real.log y)) =
      (Real.log 2 / 8) * (y / Real.log y) := by
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hsq_ge : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * Real.sqrt y := by nlinarith
  linarith

private lemma bfm_z_mq (k M₀_th : ℕ) (C₂ : ℝ)
    (hC₂ : ∀ M N : ℕ, M₀_th ≤ M → M ≤ N →
      (1 / 2 : ℝ) * (Real.log (Real.log (N : ℝ)) - Real.log (Real.log ((M + 2 : ℕ) : ℝ))) - C₂ ≤
        invPrimeSum N - invPrimeSum M) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (z : ℝ) (Z : ℕ), y ≤ z → z ≤ y * Real.log (Real.log y) →
      (let Q₁ := ((Finset.Ioc (W0_bfm y) (W1_bfm y)).filter Nat.Prime).filter (· ≠ Z)
       let T_mq := (Finset.Ioc 0 ⌊z⌋₊).filter (fun g =>
         ∃ m q : ℕ, 1 ≤ m ∧ m ≤ ⌊8 * z / y⌋₊ ∧ q.Prime ∧ ⌊y / 8⌋₊ < q ∧ g = m * q)
       (T_mq.card : ℝ) * (∏ p ∈ Q₁, (1 - (1 : ℝ) / p)) +
         (k : ℝ) * (⌊8 * z / y⌋₊ : ℝ) * (20 * z / Real.log y) / (W0_bfm y : ℝ) ≤
           (Real.log 2 / 16) * (y / Real.log y)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_atTop : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hll_atTop : Filter.Tendsto (fun y : ℝ => Real.log (Real.log y)) Filter.atTop Filter.atTop :=
    hlog_atTop.comp hlog_atTop
  have hW1_pure : ∀ᶠ y : ℝ in Filter.atTop, (Real.log y) ^ ((2 : ℝ) / 3) ≤ Real.log (W1_bfm y : ℝ) := by
    have hexp_ge1 : ∀ᶠ y : ℝ in Filter.atTop,
        2 * Real.exp ((Real.log y) ^ ((2 : ℝ) / 3)) ≤ Real.exp (Real.log y / (40 * Real.log (Real.log y))) ∧
        1 ≤ Real.exp ((Real.log y) ^ ((2 : ℝ) / 3)) := by
      filter_upwards [bfm_hy_base, bfm_W1_bounds k M₀_th] with y hy hW1
      have h1 : Real.log 2 + (Real.log y) ^ ((2 : ℝ) / 3) ≤ Real.log y / (40 * Real.log (Real.log y)) := by
        linarith [hW1.1, hW1.2.1]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_add, Real.exp_log (by norm_num)] at h2
      have h3 : (1 : ℝ) ≤ Real.exp ((Real.log y) ^ ((2 : ℝ) / 3)) :=
        Real.one_le_exp (Real.rpow_nonneg (by linarith [hy.2.1]) _)
      exact ⟨h2, h3⟩
    filter_upwards [bfm_hy_base, hexp_ge1] with y hy hexp
    have hlt := Nat.lt_floor_add_one (Real.exp (Real.log y / (40 * Real.log (Real.log y))))
    change Real.exp (Real.log y / (40 * Real.log (Real.log y))) < (W1_bfm y : ℝ) + 1 at hlt
    have hge : Real.exp ((Real.log y) ^ ((2 : ℝ) / 3)) ≤ (W1_bfm y : ℝ) := by linarith [hexp.1, hexp.2]
    have hlog := Real.log_le_log (Real.exp_pos _) hge
    rwa [Real.log_exp] at hlog
  have hlog_inv_big : ∀ᶠ y : ℝ in Filter.atTop,
      (1 / 4 : ℝ) * Real.log (Real.log y) - (C₂ + 1 / 2) ≥ (1 / 5 : ℝ) * Real.log (Real.log y) ∧
      (Real.log (Real.log y)) ^ 2 / (Real.log y) ^ ((1 : ℝ) / 5) ≤ Real.log 2 / (1280 * Real.log 2 + 1) ∧
      (320 * (k : ℝ) / Real.log (Real.log y)) ≤ Real.log 2 / 32 := by
    have ha := hll_atTop.eventually (Filter.eventually_ge_atTop (20 * (C₂ + 1 / 2)))
    have hb := hlog_atTop.eventually ((tendsto_log_pow_div_rpow 2 (1 / 5) (by norm_num)).eventually
      (eventually_le_nhds (show (0 : ℝ) < Real.log 2 / (1280 * Real.log 2 + 1) by positivity)))
    have hc := hll_atTop.eventually (Filter.eventually_ge_atTop (10240 * (k : ℝ) / Real.log 2))
    filter_upwards [bfm_hy_base, ha, hb, hc] with y hy ha' hb' hc'
    have hll_pos : 0 < Real.log (Real.log y) := by linarith [hy.2.2.1]
    refine ⟨by linarith, hb', ?_⟩
    rw [div_le_iff₀ hll_pos]
    have := (div_le_iff₀ hlog2_pos).mp hc'
    linarith
  have hpi_zhi : ∀ᶠ y : ℝ in Filter.atTop,
      (Nat.primeCounting ⌊y * Real.log (Real.log y)⌋₊ : ℝ) ≤
        (5 * Real.log 2) * (y * Real.log (Real.log y) / Real.log y) := by
    have hsq := eventually_sqrt_le_mul_div_log (Real.log 2) hlog2_pos
    filter_upwards [bfm_hy_base, hsq] with y hy hsqy
    have hy0 : 0 < y := by linarith [hy.1]
    have hll_pos : 0 < Real.log (Real.log y) := by linarith [hy.2.2.1]
    have hz_gt1 : 1 < y * Real.log (Real.log y) := by nlinarith [hy.1, hy.2.2.1]
    have hpi := pi_le_four_log2_mul_div_add_sqrt hz_gt1
    have hlog_ge : Real.log y ≤ Real.log (y * Real.log (Real.log y)) := by
      rw [Real.log_mul hy0.ne' hll_pos.ne']
      have : 0 ≤ Real.log (Real.log (Real.log y)) := by linarith [hy.2.2.2]
      linarith
    have h1 : (y * Real.log (Real.log y)) / Real.log (y * Real.log (Real.log y)) ≤
        y * Real.log (Real.log y) / Real.log y :=
      div_le_div_of_nonneg_left (by positivity) (by linarith [hy.2.1]) hlog_ge
    have hsq_le : Real.sqrt (y * Real.log (Real.log y)) ≤
        Real.log 2 * (y * Real.log (Real.log y) / Real.log y) := by
      have hsqrt_ll : Real.sqrt (Real.log (Real.log y)) ≤ Real.log (Real.log y) := by
        have h1_ll : (1 : ℝ) ≤ Real.log (Real.log y) := by linarith [hy.2.2.1]
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      rw [Real.sqrt_mul hy0.le]
      calc Real.sqrt y * Real.sqrt (Real.log (Real.log y))
          ≤ (Real.log 2 * (y / Real.log y)) * Real.log (Real.log y) :=
            mul_le_mul hsqy hsqrt_ll (Real.sqrt_nonneg _)
              (mul_nonneg hlog2_pos.le (div_nonneg hy0.le (by linarith [hy.2.1])))
        _ = Real.log 2 * (y * Real.log (Real.log y) / Real.log y) := by ring
    calc (Nat.primeCounting ⌊y * Real.log (Real.log y)⌋₊ : ℝ)
        ≤ 4 * Real.log 2 * (y * Real.log (Real.log y) / Real.log (y * Real.log (Real.log y))) +
            Real.sqrt (y * Real.log (Real.log y)) := hpi
      _ ≤ 4 * Real.log 2 * (y * Real.log (Real.log y) / Real.log y) +
            Real.log 2 * (y * Real.log (Real.log y) / Real.log y) := by gcongr
      _ = (5 * Real.log 2) * (y * Real.log (Real.log y) / Real.log y) := by ring
  filter_upwards [bfm_hy_base, bfm_W0_bounds k M₀_th, bfm_W1_bounds k M₀_th, hW1_pure, hlog_inv_big, hpi_zhi] with
    y hy hW0 hW1 hW1p hinvb hpi z Z hyz hzz
  have hy0 : 0 < y := by linarith [hy.1]
  have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
  have hll_pos : 0 < Real.log (Real.log y) := by linarith [hy.2.2.1]
  let Q₁ := ((Finset.Ioc (W0_bfm y) (W1_bfm y)).filter Nat.Prime).filter (· ≠ Z)
  let T_mq := (Finset.Ioc 0 ⌊z⌋₊).filter (fun g =>
    ∃ m q : ℕ, 1 ≤ m ∧ m ≤ ⌊8 * z / y⌋₊ ∧ q.Prime ∧ ⌊y / 8⌋₊ < q ∧ g = m * q)
  have hT_sub : T_mq ⊆ ((Finset.Icc 1 ⌊8 * z / y⌋₊) ×ˢ (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime).image
      (fun p => p.1 * p.2) := fun g hg => by
    rcases (Finset.mem_filter.mp hg).2 with ⟨m, q, hm1, hm_le, hqp, hqM, rfl⟩
    have hgz : m * q ≤ ⌊z⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hg).1).2
    have hqz : q ≤ ⌊z⌋₊ := (Nat.le_mul_of_pos_left q hm1).trans hgz
    exact Finset.mem_image.mpr ⟨(m, q), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqp.pos, hqz⟩, hqp⟩⟩, rfl⟩
  have hT_card : (T_mq.card : ℝ) ≤ (40 * Real.log 2) * (Real.log (Real.log y)) ^ 2 * (y / Real.log y) := by
    have hc1 : T_mq.card ≤ ⌊8 * z / y⌋₊ * Nat.primeCounting ⌊z⌋₊ := by
      calc T_mq.card ≤ (((Finset.Icc 1 ⌊8 * z / y⌋₊) ×ˢ (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime).image
            (fun p => p.1 * p.2)).card := Finset.card_le_card hT_sub
        _ ≤ ((Finset.Icc 1 ⌊8 * z / y⌋₊) ×ˢ (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime).card :=
            Finset.card_image_le
        _ = ⌊8 * z / y⌋₊ * ((Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime).card := by
            rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
        _ = ⌊8 * z / y⌋₊ * Nat.primeCounting ⌊z⌋₊ := by
            rw [card_filter_prime_Ioc 0 ⌊z⌋₊ (Nat.zero_le _), Nat.primeCounting_zero, Nat.sub_zero]
    have hm_le : (⌊8 * z / y⌋₊ : ℝ) ≤ 8 * Real.log (Real.log y) := by
      have hz0 : 0 ≤ z := by linarith
      have hfl : (⌊8 * z / y⌋₊ : ℝ) ≤ 8 * z / y := Nat.floor_le (by positivity)
      have hdiv : 8 * z / y ≤ 8 * (y * Real.log (Real.log y)) / y :=
        div_le_div_of_nonneg_right (by linarith) hy0.le
      have heq : 8 * (y * Real.log (Real.log y)) / y = 8 * Real.log (Real.log y) := by field_simp
      linarith
    have hpc_le : (Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊y * Real.log (Real.log y)⌋₊ : ℝ) :=
      by exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono hzz)
    calc (T_mq.card : ℝ) ≤ (⌊8 * z / y⌋₊ : ℝ) * (Nat.primeCounting ⌊z⌋₊ : ℝ) := by exact_mod_cast hc1
      _ ≤ (8 * Real.log (Real.log y)) * (5 * Real.log 2 * (y * Real.log (Real.log y) / Real.log y)) :=
          mul_le_mul hm_le (hpc_le.trans hpi) (Nat.cast_nonneg _) (by positivity)
      _ = (40 * Real.log 2) * (Real.log (Real.log y)) ^ 2 * (y / Real.log y) := by ring
  have hprod_le : ∏ p ∈ Q₁, (1 - (1 : ℝ) / p) ≤ (Real.log y) ^ (-(1 : ℝ) / 5) := by
    have h1 := prod_one_sub_inv_le Q₁ fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
    have h2 := sum_inv_primes_Ioc_avoid_ge (W0_bfm y) (W1_bfm y) Z hW1.2.2.2.2.1
    have h3 := hC₂ (W0_bfm y) (W1_bfm y) hW0.2.2.1 hW1.2.2.2.2.1
    have hll_W1 : (2 / 3 : ℝ) * Real.log (Real.log y) ≤ Real.log (Real.log (W1_bfm y : ℝ)) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hlog_pos _) hW1p
      rwa [Real.log_rpow hlog_pos] at h
    have hll_W0 : Real.log (Real.log ((W0_bfm y + 2 : ℕ) : ℝ)) ≤ (1 / 6 : ℝ) * Real.log (Real.log y) := by
      have hW0_2 : (2 : ℝ) ≤ ((W0_bfm y + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ W0_bfm y + 2)
      have hlog_le : Real.log ((W0_bfm y + 2 : ℕ) : ℝ) ≤ Real.log ((Real.log y) ^ ((1 : ℝ) / 6)) :=
        Real.log_le_log (by linarith) (by push_cast; exact hW0.2.2.2.2.2.2)
      rw [Real.log_rpow hlog_pos] at hlog_le
      have hlog2 := Real.log_le_log (Real.log_pos (by linarith)) hlog_le
      have hsub1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 : ℝ) / 6 * Real.log (Real.log y))
      linarith
    have hsum_ge : (1 / 5 : ℝ) * Real.log (Real.log y) ≤ ∑ p ∈ Q₁, (1 : ℝ) / p := by
      linarith [hinvb.1]
    have hrpow_eq : (Real.log y) ^ (-(1 : ℝ) / 5) = Real.exp (-(1 / 5 : ℝ) * Real.log (Real.log y)) := by
      rw [Real.rpow_def_of_pos hlog_pos]; congr 1; ring
    rw [hrpow_eq]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hterm1 : (T_mq.card : ℝ) * ∏ p ∈ Q₁, (1 - (1 : ℝ) / p) ≤ (Real.log 2 / 32) * (y / Real.log y) := by
    have hprod_nn : 0 ≤ ∏ p ∈ Q₁, (1 - (1 : ℝ) / p) := Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hmul := mul_le_mul hT_card hprod_le hprod_nn (by positivity)
    have heq : (40 * Real.log 2) * (Real.log (Real.log y)) ^ 2 * (y / Real.log y) *
        (Real.log y) ^ (-(1 : ℝ) / 5) =
        (40 * Real.log 2 * ((Real.log (Real.log y)) ^ 2 / (Real.log y) ^ ((1 : ℝ) / 5))) *
          (y / Real.log y) := by
      have hneg : (Real.log y) ^ (-(1 : ℝ) / 5) = 1 / (Real.log y) ^ ((1 : ℝ) / 5) := by
        rw [show -(1 : ℝ) / 5 = -(1 / 5 : ℝ) by ring, Real.rpow_neg hlog_pos.le, one_div]
        norm_num
      rw [hneg]; ring
    rw [heq] at hmul
    have hcoef : 40 * Real.log 2 * ((Real.log (Real.log y)) ^ 2 / (Real.log y) ^ ((1 : ℝ) / 5)) ≤
        Real.log 2 / 32 := by
      have h1 : 40 * Real.log 2 * ((Real.log (Real.log y)) ^ 2 / (Real.log y) ^ ((1 : ℝ) / 5)) ≤
          40 * Real.log 2 * (Real.log 2 / (1280 * Real.log 2 + 1)) :=
        mul_le_mul_of_nonneg_left hinvb.2.1 (by positivity)
      have h2 : 40 * Real.log 2 * (Real.log 2 / (1280 * Real.log 2 + 1)) ≤ Real.log 2 / 32 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact h1.trans h2
    have hydiv_nn : 0 ≤ y / Real.log y := by positivity
    exact hmul.trans (mul_le_mul_of_nonneg_right hcoef hydiv_nn)
  have hterm2 : (k : ℝ) * (⌊8 * z / y⌋₊ : ℝ) * (20 * z / Real.log y) / (W0_bfm y : ℝ) ≤
      (Real.log 2 / 32) * (y / Real.log y) := by
    have hz0 : 0 ≤ z := by linarith
    have hm_le : (⌊8 * z / y⌋₊ : ℝ) ≤ 8 * Real.log (Real.log y) := by
      have hfl : (⌊8 * z / y⌋₊ : ℝ) ≤ 8 * z / y := Nat.floor_le (by positivity)
      have hdiv : 8 * z / y ≤ 8 * (y * Real.log (Real.log y)) / y :=
        div_le_div_of_nonneg_right (by linarith) hy0.le
      have heq : 8 * (y * Real.log (Real.log y)) / y = 8 * Real.log (Real.log y) := by field_simp
      linarith
    have hW0_ge : (1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 3 ≤ (W0_bfm y : ℝ) := hW0.2.2.2.2.1
    have hnum : (k : ℝ) * (⌊8 * z / y⌋₊ : ℝ) * (20 * z / Real.log y) ≤
        (160 * (k : ℝ) * (Real.log (Real.log y)) ^ 2) * (y / Real.log y) := by
      have h1 : 20 * z / Real.log y ≤ 20 * (y * Real.log (Real.log y)) / Real.log y :=
        div_le_div_of_nonneg_right (by linarith) hlog_pos.le
      calc (k : ℝ) * (⌊8 * z / y⌋₊ : ℝ) * (20 * z / Real.log y)
          ≤ (k : ℝ) * (8 * Real.log (Real.log y)) * (20 * (y * Real.log (Real.log y)) / Real.log y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg k)) h1
              (by positivity) (by positivity)
        _ = (160 * (k : ℝ) * (Real.log (Real.log y)) ^ 2) * (y / Real.log y) := by ring
    have hdiv_le : (k : ℝ) * (⌊8 * z / y⌋₊ : ℝ) * (20 * z / Real.log y) / (W0_bfm y : ℝ) ≤
        ((160 * (k : ℝ) * (Real.log (Real.log y)) ^ 2) * (y / Real.log y)) /
          ((1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 3) :=
      calc (k : ℝ) * (⌊8 * z / y⌋₊ : ℝ) * (20 * z / Real.log y) / (W0_bfm y : ℝ)
          ≤ ((160 * (k : ℝ) * (Real.log (Real.log y)) ^ 2) * (y / Real.log y)) / (W0_bfm y : ℝ) :=
            div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
        _ ≤ ((160 * (k : ℝ) * (Real.log (Real.log y)) ^ 2) * (y / Real.log y)) /
              ((1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hW0_ge
    have heq_simp : ((160 * (k : ℝ) * (Real.log (Real.log y)) ^ 2) * (y / Real.log y)) /
        ((1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 3) =
        (320 * (k : ℝ) / Real.log (Real.log y)) * (y / Real.log y) := by
      have : Real.log (Real.log y) ≠ 0 := hll_pos.ne'
      field_simp; ring
    rw [heq_simp] at hdiv_le
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right hinvb.2.2 (by positivity))
  linarith

private lemma bfm_4log4_le_6 : 4 * Real.log 4 ≤ 6 := by
  have hexp_gt : (27 : ℝ) / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow6 : (4 : ℝ) ^ 4 < (Real.exp 1) ^ 6 := by
    have : (27 / 10 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    linarith [show (4 : ℝ) ^ 4 < (27 / 10 : ℝ) ^ 6 by norm_num]
  rw [← Real.exp_nat_mul, mul_one] at hpow6
  have hlog6 := Real.log_lt_log (by positivity) hpow6
  rw [Real.log_pow, Real.log_exp] at hlog6
  norm_num at hlog6
  linarith

private lemma bfm_z_rest_ap (k M₀_th : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (z : ℝ) (Z : ℕ), y ≤ z → z ≤ y * Real.log (Real.log y) →
      ∀ p ∈ ((Finset.Ioc (W0_bfm y) (W1_bfm y)).filter Nat.Prime).filter (· ≠ Z),
        (zSieve y : ℝ) + 2 * ((⌊z⌋₊ / p + 2 : ℕ) : ℝ) / Real.log (zSieve y : ℝ) +
          (zSieve y : ℝ) ^ 2 ≤ 20 * z / ((p : ℝ) * Real.log y) := by
  have ha : ∀ᶠ y : ℝ in Filter.atTop,
      2 * y ^ ((5 : ℝ) / 8) * Real.log y + 20 * y ^ ((1 : ℝ) / 8) ≤ 10 * y := by
    have h58 : Filter.Tendsto (fun y : ℝ => 2 * (Real.log y / y ^ ((3 : ℝ) / 8)) +
        20 * y ^ (-(7 / 8 : ℝ))) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun y : ℝ => 2 * (Real.log y / y ^ ((3 : ℝ) / 8)) +
          20 * y ^ (-(7 / 8 : ℝ))) Filter.atTop (nhds (2 * 0 + 20 * 0)) :=
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_log_div_rpow (3 / 8) (by norm_num))).add
          ((tendsto_const_nhds (x := (20 : ℝ))).mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 8)))
      simpa only [mul_zero, add_zero] using h
    filter_upwards [bfm_hy_base, h58.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 10))] with y hy hb
    have hy0 : 0 < y := by linarith [hy.1]
    have hmul := mul_le_mul_of_nonneg_right hb hy0.le
    have h1 : Real.log y / y ^ ((3 : ℝ) / 8) * y = y ^ ((5 : ℝ) / 8) * Real.log y := by
      have hadd : y ^ ((5 : ℝ) / 8) * y ^ ((3 : ℝ) / 8) = y := by
        rw [← Real.rpow_add hy0]; norm_num
      have hpos : y ^ ((3 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
      conv_lhs => rhs; rw [← hadd]
      field_simp
    have h2 : y ^ (-(7 / 8 : ℝ)) * y = y ^ ((1 : ℝ) / 8) := by
      conv_lhs => rhs; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy0]; congr 1; norm_num
    linarith
  filter_upwards [bfm_hy_base, bfm_W1_bounds k M₀_th, bfm_zs_bounds, ha] with
    y hy hW1 hzs ha' z Z hyz _hzz p hp
  have hy0 : 0 < y := by linarith [hy.1]
  have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
  have hz_pos : 0 < z := lt_of_lt_of_le hy0 hyz
  have hp_mem := (Finset.mem_filter.mp hp).1
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
  have hp_leW1 : (p : ℝ) ≤ y ^ ((1 : ℝ) / 8) := by
    have : p ≤ W1_bfm y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1).2
    exact (by exact_mod_cast this : (p : ℝ) ≤ (W1_bfm y : ℝ)).trans hW1.2.2.2.2.2.2.2.2.2
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hdiv_le : ((⌊z⌋₊ / p + 2 : ℕ) : ℝ) ≤ z / (p : ℝ) + 2 := by
    have h1 : ((⌊z⌋₊ / p : ℕ) : ℝ) ≤ z / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have : ((⌊z⌋₊ / p) * p : ℕ) ≤ ⌊z⌋₊ := by rw [mul_comm]; exact Nat.mul_div_le _ _
      exact (by exact_mod_cast this : ((⌊z⌋₊ / p : ℕ) : ℝ) * (p : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans
        (Nat.floor_le hz_pos.le)
    push_cast; linarith
  have hlog_zs : (1 / 5 : ℝ) * Real.log y ≤ Real.log (zSieve y : ℝ) := hzs.2.2.2
  have hterm_ap : 2 * ((⌊z⌋₊ / p + 2 : ℕ) : ℝ) / Real.log (zSieve y : ℝ) ≤
      10 * z / ((p : ℝ) * Real.log y) + 20 / Real.log y := by
    have h1 : 2 * ((⌊z⌋₊ / p + 2 : ℕ) : ℝ) / Real.log (zSieve y : ℝ) ≤
        2 * (z / (p : ℝ) + 2) / ((1 / 5 : ℝ) * Real.log y) :=
      calc 2 * ((⌊z⌋₊ / p + 2 : ℕ) : ℝ) / Real.log (zSieve y : ℝ)
          ≤ 2 * (z / (p : ℝ) + 2) / Real.log (zSieve y : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 2 * (z / (p : ℝ) + 2) / ((1 / 5 : ℝ) * Real.log y) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_zs
    have h2 : 2 * (z / (p : ℝ) + 2) / ((1 / 5 : ℝ) * Real.log y) =
        10 * z / ((p : ℝ) * Real.log y) + 20 / Real.log y := by
      have : (p : ℝ) ≠ 0 := hp_pos.ne'
      have : Real.log y ≠ 0 := hlog_pos.ne'
      field_simp; ring
    linarith
  have hzs_sq : (zSieve y : ℝ) ≤ y ^ ((1 : ℝ) / 4) ∧ (zSieve y : ℝ) ^ 2 ≤ y ^ ((1 : ℝ) / 2) := by
    have h1 : (zSieve y : ℝ) ^ 2 ≤ (y ^ ((1 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hzs.2.2.1 2
    have h2 : (y ^ ((1 : ℝ) / 4)) ^ 2 = y ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    exact ⟨hzs.2.2.1, h2 ▸ h1⟩
  have hzs_le_sq : (zSieve y : ℝ) ≤ y ^ ((1 : ℝ) / 2) := by
    have : y ^ ((1 : ℝ) / 4) ≤ y ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1]) (by norm_num)
    exact hzs_sq.1.trans this
  have herr_mul : ((zSieve y : ℝ) + (zSieve y : ℝ) ^ 2 + 20 / Real.log y) * ((p : ℝ) * Real.log y) ≤
      10 * y := by
    have h1 : (zSieve y : ℝ) + (zSieve y : ℝ) ^ 2 ≤ 2 * y ^ ((1 : ℝ) / 2) := by linarith
    calc ((zSieve y : ℝ) + (zSieve y : ℝ) ^ 2 + 20 / Real.log y) * ((p : ℝ) * Real.log y)
        ≤ (2 * y ^ ((1 : ℝ) / 2) + 20 / Real.log y) * (y ^ ((1 : ℝ) / 8) * Real.log y) := by
          gcongr
      _ = 2 * y ^ ((5 : ℝ) / 8) * Real.log y + 20 * y ^ ((1 : ℝ) / 8) := by
          have hadd : y ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 8) = y ^ ((5 : ℝ) / 8) := by
            rw [← Real.rpow_add hy0]; congr 1; norm_num
          have : Real.log y ≠ 0 := hlog_pos.ne'
          field_simp; rw [← hadd]; ring
      _ ≤ 10 * y := ha'
  have herr_div : (zSieve y : ℝ) + (zSieve y : ℝ) ^ 2 + 20 / Real.log y ≤
      10 * z / ((p : ℝ) * Real.log y) := by
    rw [le_div_iff₀ (mul_pos hp_pos hlog_pos)]
    exact herr_mul.trans (by linarith)
  have hsum_10 : 10 * z / ((p : ℝ) * Real.log y) + 10 * z / ((p : ℝ) * Real.log y) =
      20 * z / ((p : ℝ) * Real.log y) := by ring
  linarith

private lemma bfm_z_rest_exc (k M₀_th : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (z : ℝ), y ≤ z → z ≤ y * Real.log (Real.log y) →
      (k : ℝ) * (Real.log z / Real.log ((W1_bfm y : ℝ) + 1) + 1) *
        ((⌊z⌋₊ : ℝ) / ((W1_bfm y : ℝ) + 1)) ≤ (Real.log 2 / 32) * (y / Real.log y) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht1 : Filter.Tendsto (fun u : ℝ => 3 * (k : ℝ) * Real.log u / u ^ 3)
      Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using tendsto_const_nhds.mul (tendsto_log_pow_div_rpow 1 3 (by norm_num))
  have hb := Real.tendsto_log_atTop.eventually
    (ht1.eventually (eventually_le_nhds (by positivity : 0 < Real.log 2 / 32)))
  filter_upwards [bfm_hy_base, bfm_W1_bounds k M₀_th, hb] with y hy hW1 hb' z hyz hzz
  have hy0 : 0 < y := by linarith [hy.1]
  have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
  have hz_pos : 0 < z := lt_of_lt_of_le hy0 hyz
  have hz_le_y2 : z ≤ y ^ 2 := by
    have hll_le : Real.log (Real.log y) ≤ Real.log y := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have hy_log : Real.log y ≤ y := by
      have := Real.log_le_sub_one_of_pos hy0
      linarith
    nlinarith
  have hlogz_le : Real.log z ≤ 2 * Real.log y := by
    have := Real.log_le_log hz_pos hz_le_y2
    rwa [Real.log_pow] at this
  have hlogW1_ge1 : 1 ≤ Real.log ((W1_bfm y : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (Real.log y) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith [hy.2.1]) (by norm_num)
    linarith [hW1.2.2.2.2.2.2.2.1]
  have hratio : Real.log z / Real.log ((W1_bfm y : ℝ) + 1) + 1 ≤ 3 * Real.log y := by
    have h1 : Real.log z / Real.log ((W1_bfm y : ℝ) + 1) ≤ Real.log z :=
      div_le_self (Real.log_nonneg (by linarith [hy.1])) hlogW1_ge1
    linarith [hy.2.1]
  have hfl_div : (⌊z⌋₊ : ℝ) / ((W1_bfm y : ℝ) + 1) ≤
      (y * Real.log (Real.log y)) / (Real.log y) ^ 5 :=
    calc (⌊z⌋₊ : ℝ) / ((W1_bfm y : ℝ) + 1)
        ≤ (y * Real.log (Real.log y)) / ((W1_bfm y : ℝ) + 1) :=
          div_le_div_of_nonneg_right ((Nat.floor_le hz_pos.le).trans hzz) (by positivity)
      _ ≤ (y * Real.log (Real.log y)) / (Real.log y) ^ 5 :=
          div_le_div_of_nonneg_left (mul_nonneg hy0.le (by linarith [hy.2.2.1])) (pow_pos hlog_pos 5)
            hW1.2.2.2.2.2.2.2.2.1
  calc (k : ℝ) * (Real.log z / Real.log ((W1_bfm y : ℝ) + 1) + 1) *
        ((⌊z⌋₊ : ℝ) / ((W1_bfm y : ℝ) + 1))
      ≤ (k : ℝ) * (3 * Real.log y) * ((y * Real.log (Real.log y)) / (Real.log y) ^ 5) := by
        gcongr
    _ = (3 * (k : ℝ) * Real.log (Real.log y) / (Real.log y) ^ 3) * (y / Real.log y) := by
        have : Real.log y ≠ 0 := hlog_pos.ne'
        field_simp
    _ ≤ (Real.log 2 / 32) * (y / Real.log y) :=
        mul_le_mul_of_nonneg_right hb' (by positivity)

private lemma bfm_z_rest_rankin (k M₀_th : ℕ) (C₁ : ℝ)
    (hC₁ : ∀ N : ℕ, 2 ≤ N → invPrimeSum N ≤ Real.log 4 * Real.log (Real.log (N : ℝ)) + C₁) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (z : ℝ), y ≤ z → z ≤ y * Real.log (Real.log y) →
      ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) *
        ((⌊z⌋₊ : ℝ) ^ (1 - 10 * Real.log (Real.log y) / Real.log y) *
          Real.exp (4 * invPrimeSum (W1_bfm y))) ≤
        (Real.log 2 / 32) * (y / Real.log y) ∧
      (let σ := 1 - 10 * Real.log (Real.log y) / Real.log y
       0 < σ ∧ σ ≤ 1 ∧
         ∀ p ∈ (Finset.Ioc 0 (W1_bfm y)).filter Nat.Prime, (p : ℝ) ^ (1 - σ) ≤ 4 / 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht2 : Filter.Tendsto (fun u : ℝ => (2 / Real.log 2 + 1) * Real.exp (4 * C₁) * Real.log u / u ^ 2)
      Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using tendsto_const_nhds.mul (tendsto_log_pow_div_rpow 1 2 (by norm_num))
  have ht3 := (tendsto_log_div_rpow 1 (by norm_num)).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  have hb2 := Real.tendsto_log_atTop.eventually
    (ht2.eventually (eventually_le_nhds (by positivity : 0 < Real.log 2 / 32)))
  have hb3 := Real.tendsto_log_atTop.eventually ht3
  filter_upwards [bfm_hy_base, bfm_W1_bounds k M₀_th, hb2, hb3] with y hy hW1 hb2' hb3' z hyz hzz
  have hy0 : 0 < y := by linarith [hy.1]
  have hlog_pos : 0 < Real.log y := by linarith [hy.2.1]
  have hll_pos : 0 < Real.log (Real.log y) := by linarith [hy.2.2.1]
  have hz_pos : 0 < z := lt_of_lt_of_le hy0 hyz
  have h10ll : 10 * Real.log (Real.log y) < Real.log y := by
    rw [Real.rpow_one] at hb3'
    linarith [(div_lt_iff₀ hlog_pos).mp hb3']
  refine ⟨?_, ?_⟩
  · have hz_le_y2 : z ≤ y ^ 2 := by
      have hll_le : Real.log (Real.log y) ≤ Real.log y := by linarith [Real.log_le_sub_one_of_pos hlog_pos]
      have hy_log : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy0]
      nlinarith
    have hnatlog_le : ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2 + 1) * Real.log y := by
      by_cases hz0 : ⌊z⌋₊ = 0
      · simp only [hz0, Nat.log_zero_right, zero_add, Nat.cast_one]
        have h1 : (1 : ℝ) ≤ Real.log y := by linarith [hy.2.1]
        have h2 : 0 ≤ 2 / Real.log 2 := by positivity
        nlinarith
      · have hpow : (2 : ℝ) ^ Nat.log 2 ⌊z⌋₊ ≤ z :=
          (by exact_mod_cast Nat.pow_log_le_self 2 hz0 : (2 ^ Nat.log 2 ⌊z⌋₊ : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans
            (Nat.floor_le hz_pos.le)
        have hlog_p := Real.log_le_log (by positivity) (hpow.trans hz_le_y2)
        rw [Real.log_pow, Real.log_pow] at hlog_p
        push_cast at hlog_p
        have h1 : (Nat.log 2 ⌊z⌋₊ : ℝ) ≤ 2 * Real.log y / Real.log 2 :=
          (le_div_iff₀ hlog2_pos).mpr (by linarith)
        push_cast
        have hlog1 : 1 ≤ Real.log y := by linarith [hy.2.1]
        have heq1 : 2 * Real.log y / Real.log 2 = (2 / Real.log 2) * Real.log y := by ring
        have heq2 : (2 / Real.log 2 + 1) * Real.log y = (2 / Real.log 2) * Real.log y + Real.log y := by ring
        linarith
    let σ : ℝ := 1 - 10 * Real.log (Real.log y) / Real.log y
    have hσ0 : 0 < σ := by
      simp only [σ, sub_pos, div_lt_one hlog_pos]
      exact h10ll
    have hσ1 : σ ≤ 1 := by
      simp only [σ, sub_le_self_iff]; positivity
    have hz_rpow : (⌊z⌋₊ : ℝ) ^ σ ≤ (y * Real.log (Real.log y)) * (Real.log y) ^ (-10 : ℝ) := by
      have hfl_nn : 0 ≤ (⌊z⌋₊ : ℝ) := Nat.cast_nonneg _
      have h1 : (⌊z⌋₊ : ℝ) ^ σ ≤ z ^ σ :=
        Real.rpow_le_rpow hfl_nn (Nat.floor_le hz_pos.le) hσ0.le
      have hsplit : z ^ σ = z * z ^ (-(10 * Real.log (Real.log y) / Real.log y)) := by
        have : σ = 1 + (-(10 * Real.log (Real.log y) / Real.log y)) := by simp [σ]; ring
        rw [this, Real.rpow_add hz_pos, Real.rpow_one]
      have hneg : z ^ (-(10 * Real.log (Real.log y) / Real.log y)) ≤
          y ^ (-(10 * Real.log (Real.log y) / Real.log y)) :=
        Real.rpow_le_rpow_of_nonpos hy0 hyz (by simp; positivity)
      have hy_eq : y ^ (-(10 * Real.log (Real.log y) / Real.log y)) = (Real.log y) ^ (-10 : ℝ) := by
        rw [Real.rpow_def_of_pos hy0, show Real.log y * -(10 * Real.log (Real.log y) / Real.log y) =
          Real.log (Real.log y) * (-10 : ℝ) by field_simp, ← Real.rpow_def_of_pos hlog_pos]
      calc (⌊z⌋₊ : ℝ) ^ σ ≤ z ^ σ := h1
        _ = z * z ^ (-(10 * Real.log (Real.log y) / Real.log y)) := hsplit
        _ ≤ (y * Real.log (Real.log y)) * (Real.log y) ^ (-10 : ℝ) := by
            rw [← hy_eq]
            exact mul_le_mul hzz hneg (by positivity) (by positivity)
    have hexp_inv : Real.exp (4 * invPrimeSum (W1_bfm y)) ≤ Real.exp (4 * C₁) * (Real.log y) ^ 6 := by
      have hinv := hC₁ (W1_bfm y) hW1.2.2.2.2.2.2.1
      have hW1_le_y : (W1_bfm y : ℝ) ≤ y :=
        hW1.2.2.2.2.2.2.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1]) (by norm_num) |>.trans_eq (Real.rpow_one y))
      have hlogW1 : Real.log (Real.log (W1_bfm y : ℝ)) ≤ Real.log (Real.log y) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < W1_bfm y)))
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < W1_bfm y)) hW1_le_y)
      have hle_exp : 4 * invPrimeSum (W1_bfm y) ≤ 4 * C₁ + 6 * Real.log (Real.log y) := by
        have hnn : 0 ≤ Real.log (Real.log (W1_bfm y : ℝ)) := by
          have h1024 : (1024 : ℝ) ≤ (W1_bfm y : ℝ) + 1 := by
            have := pow_le_pow_left₀ (by norm_num) hy.2.1 5
            linarith [hW1.2.2.2.2.2.2.2.2.1]
          have hexp1 : Real.exp 1 ≤ (W1_bfm y : ℝ) :=
            le_trans Real.exp_one_lt_d9.le (by linarith)
          exact Real.log_nonneg (calc (1 : ℝ) = Real.log (Real.exp 1) := Real.log_exp 1 |>.symm
            _ ≤ Real.log (W1_bfm y : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1)
        have h1 : 4 * Real.log 4 * Real.log (Real.log (W1_bfm y : ℝ)) ≤ 6 * Real.log (Real.log y) :=
          mul_le_mul bfm_4log4_le_6 hlogW1 hnn (by norm_num)
        linarith
      calc Real.exp (4 * invPrimeSum (W1_bfm y))
          ≤ Real.exp (4 * C₁ + 6 * Real.log (Real.log y)) := Real.exp_le_exp.mpr hle_exp
        _ = Real.exp (4 * C₁) * Real.exp ((6 : ℕ) * Real.log (Real.log y)) := by
            rw [Real.exp_add]; push_cast; rfl
        _ = Real.exp (4 * C₁) * (Real.log y) ^ 6 := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hbig : ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) *
          ((⌊z⌋₊ : ℝ) ^ σ * Real.exp (4 * invPrimeSum (W1_bfm y))) ≤
        ((2 / Real.log 2 + 1) * Real.log y) *
          (((y * Real.log (Real.log y)) * (Real.log y) ^ (-10 : ℝ)) *
            (Real.exp (4 * C₁) * (Real.log y) ^ 6)) := by gcongr
    have hrpow_simp : (Real.log y) ^ (-10 : ℝ) * (Real.log y) ^ (6 : ℕ) = 1 / (Real.log y) ^ 4 := by
      have h1 : (Real.log y) ^ (-10 : ℝ) * (Real.log y) ^ (6 : ℕ) = (Real.log y) ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast (Real.log y) 6, ← Real.rpow_add hlog_pos]; norm_num
      rw [h1, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog_pos.le,
        Real.rpow_natCast, one_div]
    have hmul_eq : ((2 / Real.log 2 + 1) * Real.log y) *
          (((y * Real.log (Real.log y)) * (Real.log y) ^ (-10 : ℝ)) * (Real.exp (4 * C₁) * (Real.log y) ^ 6)) =
        ((2 / Real.log 2 + 1) * Real.exp (4 * C₁) * Real.log (Real.log y) / (Real.log y) ^ 2) *
          (y / Real.log y) := by
      have : Real.log y ≠ 0 := hlog_pos.ne'
      calc ((2 / Real.log 2 + 1) * Real.log y) *
            (((y * Real.log (Real.log y)) * (Real.log y) ^ (-10 : ℝ)) * (Real.exp (4 * C₁) * (Real.log y) ^ 6))
          = (2 / Real.log 2 + 1) * Real.exp (4 * C₁) * Real.log (Real.log y) * y * Real.log y *
              ((Real.log y) ^ (-10 : ℝ) * (Real.log y) ^ (6 : ℕ)) := by ring
        _ = (2 / Real.log 2 + 1) * Real.exp (4 * C₁) * Real.log (Real.log y) * y * Real.log y *
              (1 / (Real.log y) ^ 4) := by rw [hrpow_simp]
        _ = _ := by field_simp
    exact hbig.trans (hmul_eq ▸ mul_le_mul_of_nonneg_right hb2' (by positivity))
  · refine ⟨?_, ?_, ?_⟩
    · simp only [sub_pos, div_lt_one hlog_pos]; exact h10ll
    · simp only [sub_le_self_iff]; positivity
    · intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_leW1 : (p : ℝ) ≤ (W1_bfm y : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp_mem.1).2
      have hW1_exp : (W1_bfm y : ℝ) ≤ Real.exp (Real.log y / (40 * Real.log (Real.log y))) :=
        Nat.floor_le (Real.exp_pos _).le
      have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
      have h1 : (p : ℝ) ^ (1 - (1 - 10 * Real.log (Real.log y) / Real.log y)) =
          (p : ℝ) ^ (10 * Real.log (Real.log y) / Real.log y) := by ring_nf
      rw [h1]
      have h2 : (p : ℝ) ^ (10 * Real.log (Real.log y) / Real.log y) ≤
          (Real.exp (Real.log y / (40 * Real.log (Real.log y)))) ^ (10 * Real.log (Real.log y) / Real.log y) :=
        Real.rpow_le_rpow hp_pos.le (hp_leW1.trans hW1_exp) (by positivity)
      have h3 : (Real.exp (Real.log y / (40 * Real.log (Real.log y)))) ^
          (10 * Real.log (Real.log y) / Real.log y) = Real.exp ((1 : ℝ) / 4) := by
        rw [← Real.exp_mul]; congr 1
        have : Real.log y ≠ 0 := hlog_pos.ne'
        have : Real.log (Real.log y) ≠ 0 := hll_pos.ne'
        field_simp; ring
      have h4 : Real.exp ((1 : ℝ) / 4) ≤ 4 / 3 := by
        have hexp1 := Real.exp_one_lt_d9
        have hpow4 : (Real.exp ((1 : ℝ) / 4)) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
          rw [← Real.exp_nat_mul, show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num]
          linarith [show (2.7182818286 : ℝ) < (4 / 3 : ℝ) ^ 4 by norm_num]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4.le
      exact h2.trans (h3 ▸ h4)

private lemma bfm_z_rest (k M₀_th : ℕ) (C₁ : ℝ)
    (hC₁ : ∀ N : ℕ, 2 ≤ N → invPrimeSum N ≤ Real.log 4 * Real.log (Real.log (N : ℝ)) + C₁) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (z : ℝ) (Z : ℕ), y ≤ z → z ≤ y * Real.log (Real.log y) →
      (Z = 1 ∨ Z.Prime) →
      (∀ p ∈ ((Finset.Ioc (W0_bfm y) (W1_bfm y)).filter Nat.Prime).filter (· ≠ Z),
        (zSieve y : ℝ) + 2 * ((⌊z⌋₊ / p + 2 : ℕ) : ℝ) / Real.log (zSieve y : ℝ) +
          (zSieve y : ℝ) ^ 2 ≤ 20 * z / ((p : ℝ) * Real.log y)) ∧
      (k : ℝ) * (Real.log z / Real.log ((W1_bfm y : ℝ) + 1) + 1) *
        ((⌊z⌋₊ : ℝ) / ((W1_bfm y : ℝ) + 1)) ≤ (Real.log 2 / 32) * (y / Real.log y) ∧
      ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) *
        ((⌊z⌋₊ : ℝ) ^ (1 - 10 * Real.log (Real.log y) / Real.log y) *
          Real.exp (4 * invPrimeSum (W1_bfm y))) ≤
        (Real.log 2 / 32) * (y / Real.log y) ∧
      (let σ := 1 - 10 * Real.log (Real.log y) / Real.log y
       0 < σ ∧ σ ≤ 1 ∧
         ∀ p ∈ (Finset.Ioc 0 (W1_bfm y)).filter Nat.Prime, (p : ℝ) ^ (1 - σ) ≤ 4 / 3) := by
  filter_upwards [bfm_z_rest_ap k M₀_th, bfm_z_rest_exc k M₀_th, bfm_z_rest_rankin k M₀_th C₁ hC₁]
    with y h1 h2 h3 z Z hyz hzz _hZ
  exact ⟨h1 z Z hyz hzz, h2 z hyz hzz, (h3 z hyz hzz).1, (h3 z hyz hzz).2⟩

private lemma eventually_bfm_params (k : ℕ) (hk : 1 ≤ k) :
    ∃ y₀ : ℝ, 100 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      100 ≤ y ∧ 4 ≤ Real.log y ∧ 4 ≤ Real.log (Real.log y) ∧ 1 ≤ Real.log (Real.log (Real.log y)) ∧
      L_bfm y ≤ y ∧ y ^ ((7 : ℝ) / 8) ≤ L_bfm y ∧
      2 ≤ W0_bfm y ∧ k < W0_bfm y ∧
      8 * Real.log (Real.log y) < (W0_bfm y : ℝ) ∧
      (1 / 2 : ℝ) * (Real.log (Real.log y)) ^ 3 ≤ (W0_bfm y : ℝ) ∧
      (W0_bfm y : ℝ) ≤ (Real.log (Real.log y)) ^ 3 ∧
      (W0_bfm y : ℝ) + 2 ≤ (Real.log y) ^ ((1 : ℝ) / 6) ∧
      W0_bfm y ≤ W1_bfm y ∧ W1_bfm y ≤ ⌊y / 8⌋₊ ∧ 2 ≤ W1_bfm y ∧
      (Real.log y) ^ ((2 : ℝ) / 3) ≤ Real.log ((W1_bfm y : ℝ) + 1) ∧
      (Real.log y) ^ 5 ≤ (W1_bfm y : ℝ) + 1 ∧
      (W1_bfm y : ℝ) ≤ y ^ ((1 : ℝ) / 8) ∧
      2 ≤ zSieve y ∧ (1 / 2 : ℝ) * y ^ ((1 : ℝ) / 4) ≤ (zSieve y : ℝ) ∧
      (zSieve y : ℝ) ≤ y ^ ((1 : ℝ) / 4) ∧
      (1 / 5 : ℝ) * Real.log y ≤ Real.log (zSieve y : ℝ) ∧
      (∏ p ∈ (Finset.Ioc 0 (W0_bfm y)).filter Nat.Prime, (p : ℝ)) ≤ L_bfm y / (8 * (k : ℝ)) ∧
      (Real.log y) ^ (-(1 : ℝ) / 4) ≤
        ∏ p ∈ (Finset.Ioc 0 (W0_bfm y)).filter Nat.Prime, (1 - (1 : ℝ) / p) ∧
      y * Real.log (Real.log y) < ((⌊y / 8⌋₊ + 1 : ℕ) : ℝ) ^ 2 ∧
      16 * (k : ℝ) ≤ L_bfm y ∧
      (k : ℝ) * (Real.log (Real.log y)) *
        (3 * y ^ ((1 : ℝ) / 2) + 3 * L_bfm y / ((k : ℝ) * Real.log y)) <
        (L_bfm y / (4 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4) ∧
      (Real.log 2 / 4 : ℝ) * (y / Real.log y) ≤
        (((Finset.Ioc ⌊y / 8⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) ∧
      (Real.log 2 / 8 : ℝ) * (y / Real.log y) + (k : ℝ) + 1 ≤
        (Real.log 2 / 4 : ℝ) * (y / Real.log y) ∧
      ∀ (z : ℝ) (Z : ℕ), y ≤ z → z ≤ y * Real.log (Real.log y) → (Z = 1 ∨ Z.Prime) →
        (let Q₁ := ((Finset.Ioc (W0_bfm y) (W1_bfm y)).filter Nat.Prime).filter (· ≠ Z)
        let T_mq := (Finset.Ioc 0 ⌊z⌋₊).filter (fun g =>
          ∃ m q : ℕ, 1 ≤ m ∧ m ≤ ⌊8 * z / y⌋₊ ∧ q.Prime ∧ ⌊y / 8⌋₊ < q ∧ g = m * q)
        (T_mq.card : ℝ) * (∏ p ∈ Q₁, (1 - (1 : ℝ) / p)) +
          (k : ℝ) * (⌊8 * z / y⌋₊ : ℝ) * (20 * z / Real.log y) / (W0_bfm y : ℝ) ≤
            (Real.log 2 / 16) * (y / Real.log y)) ∧
        (∀ p ∈ ((Finset.Ioc (W0_bfm y) (W1_bfm y)).filter Nat.Prime).filter (· ≠ Z),
          (zSieve y : ℝ) + 2 * ((⌊z⌋₊ / p + 2 : ℕ) : ℝ) / Real.log (zSieve y : ℝ) +
            (zSieve y : ℝ) ^ 2 ≤ 20 * z / ((p : ℝ) * Real.log y)) ∧
        (k : ℝ) * (Real.log z / Real.log ((W1_bfm y : ℝ) + 1) + 1) *
          ((⌊z⌋₊ : ℝ) / ((W1_bfm y : ℝ) + 1)) ≤ (Real.log 2 / 32) * (y / Real.log y) ∧
        ((Nat.log 2 ⌊z⌋₊ + 1 : ℕ) : ℝ) *
          ((⌊z⌋₊ : ℝ) ^ (1 - 10 * Real.log (Real.log y) / Real.log y) *
            Real.exp (4 * invPrimeSum (W1_bfm y))) ≤
          (Real.log 2 / 32) * (y / Real.log y) ∧
        (let σ := 1 - 10 * Real.log (Real.log y) / Real.log y
         0 < σ ∧ σ ≤ 1 ∧
           ∀ p ∈ (Finset.Ioc 0 (W1_bfm y)).filter Nat.Prime, (p : ℝ) ^ (1 - σ) ≤ 4 / 3) := by
  obtain ⟨C₁, _hC₁0, hC₁⟩ := invPrimeSum_le
  obtain ⟨M₀_th, _hM₀_2, C₂, _hC₂0, hC₂⟩ := invPrimeSum_sub_ge
  have hcomb := bfm_hy_base.and (bfm_L_pow.and ((bfm_W0_bounds k M₀_th).and
    ((bfm_W1_bounds k M₀_th).and (bfm_zs_bounds.and ((bfm_M0_bad k hk M₀_th C₁ hC₁).and
      (eventually_primes_in_window.and ((bfm_win9k k).and
        ((bfm_z_mq k M₀_th C₂ hC₂).and (bfm_z_rest k M₀_th C₁ hC₁)))))))))
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨y₀, hy₀⟩ := hcomb
  refine ⟨max y₀ 100, le_max_right _ _, fun y hy => ?_⟩
  rcases hy₀ y ((le_max_left _ _).trans hy) with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hL_le : L_bfm y ≤ y := by
    unfold L_bfm
    exact mul_le_of_le_one_right (by linarith [h1.1])
      (Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg (by linarith [h1.2.1] : 0 ≤ Real.log y) ((1 : ℝ) / 4)]))
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hL_le,
    h2, h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2,
    h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2,
    h5.1, h5.2.1, h5.2.2.1, h5.2.2.2,
    h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2,
    h7, h8, fun z Z hyz hzz hZ => ⟨h9 z Z hyz hzz, h10 z Z hyz hzz hZ⟩⟩

end OMA_Erdos5_BFM_H2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R1.H2 := by
  intro c _hc k hk β hβmono hβ0 x hx
  obtain ⟨y₀, hy₀_100, hy_all⟩ := OMA_Erdos5_BFM_H2.eventually_bfm_params k hk
  refine ⟨y₀, 1, fun y z Z hy hBz1 hBz2 hZ => ?_⟩
  obtain ⟨hy100, hlog4, hll4, hlll1, hL_le_y, hL_ge, hW0_2, hkW0, h8ll_W0, hW0_half, hW0_le,
    hW0_16, hW0W1, hW1_mid, hW1_2, hlogW1, hW1_pow5, hW1_18, hzs2, hzs_half, hzs_le, hlog_zs,
    hM0_le, hP0_ge, hsq_lt, h16k_L, hbad_lt, hwin, h9k, hz_all⟩ := hy_all y hy
  have hy_pos : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := by linarith
  have hBz : ∀ i : Fin k, β i * x * y + y + OMA_Erdos5_BFM_H2.L_bfm y ≤ z := fun i => by
    have h1 := hBz1 i
    have h2 : y * (1 + (1 + β i) * x) ≤ z := by linarith
    have h3 : OMA_Erdos5_BFM_H2.L_bfm y ≤ x * y :=
      hL_le_y.trans (le_mul_of_one_le_left hy_pos.le hx)
    linarith
  have hy_le_z : y ≤ z := by
    have := hBz ⟨0, hk⟩
    have hB0 : 0 ≤ β ⟨0, hk⟩ * x * y := by have := hβ0 ⟨0, hk⟩; positivity
    have hL0 : 0 ≤ OMA_Erdos5_BFM_H2.L_bfm y := by unfold OMA_Erdos5_BFM_H2.L_bfm; positivity
    linarith
  have hz_le_yll : z ≤ y * Real.log (Real.log y) := by
    have h1 : 2 * z ≤ y * Real.log (Real.log y) / 1 :=
      hBz2.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hlll1)
    linarith
  have hstep_bad : ∀ i : Fin k,
      let a_i := ⌊β i * x * y + y + ((i : ℝ) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y⌋₊
      let b_i := ⌊β i * x * y + y + (((i : ℝ) + 1 / 2) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y⌋₊
      let P₀ := (Finset.Ioc 0 (OMA_Erdos5_BFM_H2.W0_bfm y)).filter Nat.Prime
      let M₀ := ∏ p ∈ P₀, p
      (k : ℝ) * ((⌊z / y⌋₊ : ℝ) *
        ((OMA_Erdos5_BFM_H2.zSieve y : ℝ) + (((b_i - a_i : ℕ) : ℝ) + 3) /
          Real.log (OMA_Erdos5_BFM_H2.zSieve y : ℝ) + (OMA_Erdos5_BFM_H2.zSieve y : ℝ) ^ 2))
        < ((b_i - a_i : ℝ) - M₀) * ∏ p ∈ P₀, (1 - (1 : ℝ) / p) := by
    intro i a_i b_i P₀ M₀
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hB_nn : 0 ≤ β i * x * y + y := by have := hβ0 i; positivity
    have hL_pos : 0 < OMA_Erdos5_BFM_H2.L_bfm y := by unfold OMA_Erdos5_BFM_H2.L_bfm; positivity
    have hba_diff_ge : OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) - 1 ≤ (b_i - a_i : ℝ) := by
      have ha_le : (a_i : ℝ) ≤ β i * x * y + y + ((i : ℝ) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y :=
        Nat.floor_le (by positivity)
      have hb_lt := Nat.lt_floor_add_one (β i * x * y + y + (((i : ℝ) + 1 / 2) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y)
      change β i * x * y + y + (((i : ℝ) + 1 / 2) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y < (b_i : ℝ) + 1 at hb_lt
      linarith [show (((i : ℝ) + 1 / 2) / (k : ℝ) - (i : ℝ) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y =
        OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) by ring]
    have hba_diff_le : ((b_i - a_i : ℕ) : ℝ) ≤ OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) + 1 := by
      have ha_le_b : a_i ≤ b_i := Nat.floor_mono (by
        have : (i : ℝ) / (k : ℝ) ≤ ((i : ℝ) + 1 / 2) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
        linarith [mul_le_mul_of_nonneg_right this hL_pos.le])
      rw [Nat.cast_sub ha_le_b]
      have ha_lt := Nat.lt_floor_add_one (β i * x * y + y + ((i : ℝ) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y)
      change β i * x * y + y + ((i : ℝ) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y < (a_i : ℝ) + 1 at ha_lt
      have hb_le : (b_i : ℝ) ≤ β i * x * y + y + (((i : ℝ) + 1 / 2) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y :=
        Nat.floor_le (by positivity)
      linarith [show (((i : ℝ) + 1 / 2) / (k : ℝ) - (i : ℝ) / (k : ℝ)) * OMA_Erdos5_BFM_H2.L_bfm y =
        OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) by ring]
    have hM0_r : (M₀ : ℝ) ≤ OMA_Erdos5_BFM_H2.L_bfm y / (8 * (k : ℝ)) := by
      dsimp only [M₀, P₀]; push_cast; exact hM0_le
    have hdiff_M0 : OMA_Erdos5_BFM_H2.L_bfm y / (4 * (k : ℝ)) ≤ (b_i - a_i : ℝ) - M₀ := by
      have h1 : (1 : ℝ) ≤ OMA_Erdos5_BFM_H2.L_bfm y / (8 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hrel1 : OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) - OMA_Erdos5_BFM_H2.L_bfm y / (8 * (k : ℝ)) =
          3 * (OMA_Erdos5_BFM_H2.L_bfm y / (8 * (k : ℝ))) := by ring
      have hrel2 : OMA_Erdos5_BFM_H2.L_bfm y / (4 * (k : ℝ)) =
          2 * (OMA_Erdos5_BFM_H2.L_bfm y / (8 * (k : ℝ))) := by ring
      linarith
    have hP0_nn : 0 ≤ ∏ p ∈ P₀, (1 - (1 : ℝ) / p) := Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hrhs_ge : (OMA_Erdos5_BFM_H2.L_bfm y / (4 * (k : ℝ))) * (Real.log y) ^ (-(1 : ℝ) / 4) ≤
        ((b_i - a_i : ℝ) - M₀) * ∏ p ∈ P₀, (1 - (1 : ℝ) / p) :=
      mul_le_mul hdiff_M0 hP0_ge (Real.rpow_pos_of_pos hlog_pos _).le
        (by linarith [div_nonneg hL_pos.le (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))])
    have hfl_zy : (⌊z / y⌋₊ : ℝ) ≤ Real.log (Real.log y) := by
      have h1 : (⌊z / y⌋₊ : ℝ) ≤ z / y := Nat.floor_le (div_nonneg (by linarith) hy_pos.le)
      have h2 : z / y ≤ y * Real.log (Real.log y) / y := div_le_div_of_nonneg_right hz_le_yll hy_pos.le
      have h3 : y * Real.log (Real.log y) / y = Real.log (Real.log y) := by field_simp
      linarith
    have hzs_sq : (OMA_Erdos5_BFM_H2.zSieve y : ℝ) ^ 2 ≤ y ^ ((1 : ℝ) / 2) := by
      have h1 : (OMA_Erdos5_BFM_H2.zSieve y : ℝ) ^ 2 ≤ (y ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hzs_le 2
      have h2 : (y ^ ((1 : ℝ) / 4)) ^ 2 = y ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
      exact h2 ▸ h1
    have hzs_le_sq : (OMA_Erdos5_BFM_H2.zSieve y : ℝ) ≤ y ^ ((1 : ℝ) / 2) :=
      hzs_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h4_le_sq : (20 : ℝ) / Real.log y ≤ y ^ ((1 : ℝ) / 2) := by
      have h1 : (20 : ℝ) / Real.log y ≤ 20 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog4
      have h2 : (5 : ℝ) ≤ y ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have hinner : (OMA_Erdos5_BFM_H2.zSieve y : ℝ) + (((b_i - a_i : ℕ) : ℝ) + 3) /
        Real.log (OMA_Erdos5_BFM_H2.zSieve y : ℝ) + (OMA_Erdos5_BFM_H2.zSieve y : ℝ) ^ 2 ≤
        3 * y ^ ((1 : ℝ) / 2) + 3 * OMA_Erdos5_BFM_H2.L_bfm y / ((k : ℝ) * Real.log y) := by
      have hdiv : (((b_i - a_i : ℕ) : ℝ) + 3) / Real.log (OMA_Erdos5_BFM_H2.zSieve y : ℝ) ≤
          (OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) + 4) / ((1 / 5 : ℝ) * Real.log y) :=
        calc (((b_i - a_i : ℕ) : ℝ) + 3) / Real.log (OMA_Erdos5_BFM_H2.zSieve y : ℝ)
            ≤ (OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) + 4) / Real.log (OMA_Erdos5_BFM_H2.zSieve y : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
          _ ≤ (OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) + 4) / ((1 / 5 : ℝ) * Real.log y) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_zs
      have heq : (OMA_Erdos5_BFM_H2.L_bfm y / (2 * (k : ℝ)) + 4) / ((1 / 5 : ℝ) * Real.log y) =
          (5 / 2 : ℝ) * OMA_Erdos5_BFM_H2.L_bfm y / ((k : ℝ) * Real.log y) + 20 / Real.log y := by
        have : (k : ℝ) ≠ 0 := hk_pos.ne'
        have : Real.log y ≠ 0 := hlog_pos.ne'
        field_simp; ring
      have h3_le : (5 / 2 : ℝ) * OMA_Erdos5_BFM_H2.L_bfm y / ((k : ℝ) * Real.log y) ≤
          3 * OMA_Erdos5_BFM_H2.L_bfm y / ((k : ℝ) * Real.log y) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hinner_nn : 0 ≤ (OMA_Erdos5_BFM_H2.zSieve y : ℝ) + (((b_i - a_i : ℕ) : ℝ) + 3) /
        Real.log (OMA_Erdos5_BFM_H2.zSieve y : ℝ) + (OMA_Erdos5_BFM_H2.zSieve y : ℝ) ^ 2 := by
      have : 0 < Real.log (OMA_Erdos5_BFM_H2.zSieve y : ℝ) := Real.log_pos (by exact_mod_cast hzs2)
      positivity
    have hlhs_le : (k : ℝ) * ((⌊z / y⌋₊ : ℝ) *
        ((OMA_Erdos5_BFM_H2.zSieve y : ℝ) + (((b_i - a_i : ℕ) : ℝ) + 3) /
          Real.log (OMA_Erdos5_BFM_H2.zSieve y : ℝ) + (OMA_Erdos5_BFM_H2.zSieve y : ℝ) ^ 2)) ≤
        (k : ℝ) * Real.log (Real.log y) *
          (3 * y ^ ((1 : ℝ) / 2) + 3 * OMA_Erdos5_BFM_H2.L_bfm y / ((k : ℝ) * Real.log y)) := by
      calc (k : ℝ) * ((⌊z / y⌋₊ : ℝ) * _)
          = ((k : ℝ) * (⌊z / y⌋₊ : ℝ)) * _ := by ring
        _ ≤ ((k : ℝ) * Real.log (Real.log y)) *
            (3 * y ^ ((1 : ℝ) / 2) + 3 * OMA_Erdos5_BFM_H2.L_bfm y / ((k : ℝ) * Real.log y)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfl_zy hk_pos.le) hinner hinner_nn (by positivity)
    exact hlhs_le.trans_lt (hbad_lt.trans_le hrhs_ge)
  obtain ⟨h, hh_mono, hh_pos_le, hh_cop0, hh_diff, hh_abs⟩ :=
    OMA_Erdos5_BFM_H2.construct_h_bfm k hk β hβmono hβ0 x y z hx (by linarith) hL_le_y hBz
      (OMA_Erdos5_BFM_H2.W0_bfm y) hW0_2 hzs2 hy_pos hstep_bad
  have hM_lt : ⌊8 * z / y⌋₊ < OMA_Erdos5_BFM_H2.W0_bfm y := by
    have hz0 : 0 ≤ z := by linarith
    have hfl : (⌊8 * z / y⌋₊ : ℝ) ≤ 8 * z / y := Nat.floor_le (by positivity)
    have hdiv : 8 * z / y ≤ 8 * (y * Real.log (Real.log y)) / y :=
      div_le_div_of_nonneg_right (by linarith) hy_pos.le
    have heq : 8 * (y * Real.log (Real.log y)) / y = 8 * Real.log (Real.log y) := by field_simp
    exact_mod_cast (by linarith : (⌊8 * z / y⌋₊ : ℝ) < (OMA_Erdos5_BFM_H2.W0_bfm y : ℝ))
  have hz_sq : (⌊z⌋₊ : ℝ) < ((⌊y / 8⌋₊ + 1 : ℕ) : ℝ) ^ 2 :=
    (Nat.floor_le (by linarith)).trans_lt (hz_le_yll.trans_lt hsq_lt)
  have hZ_p : Z = 1 ∨ Z.Prime := hZ.imp id And.left
  have hz_bds := hz_all z Z hy_le_z hz_le_yll hZ_p
  obtain ⟨a, ha_adm, ha_cover⟩ :=
    OMA_Erdos5_BFM_H2.solve_for_N_Z_bfm k hk y z Z hZ_p hy_pos hlog_pos (by linarith)
      (OMA_Erdos5_BFM_H2.W0_bfm y) (OMA_Erdos5_BFM_H2.W1_bfm y) (OMA_Erdos5_BFM_H2.zSieve y)
      hW0_2 hkW0 hW0W1 hW1_mid hzs2 hM_lt hz_sq h hh_pos_le hh_cop0
      hz_bds.1 hz_bds.2.1 hz_bds.2.2.1 (fun _ hσ => hσ ▸ hz_bds.2.2.2.1) hz_bds.2.2.2.2 hwin h9k
  refine ⟨a, h, ?_, ha_adm, ha_cover, hh_pos_le, hh_diff, ?_⟩
  · intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hh_mono i j hlt).ne
    · rfl
    · exact absurd hij.symm (hh_mono j i hgt).ne
  · intro i
    simpa [OMA_Erdos5_BFM_H2.L_bfm] using hh_abs i
