import OMAReductions.R_OeisA167918_conjecture1_R2
import Mathlib

/-!
# An upper sieve bound for the five prime forms

The Selberg sieve for residue conditions and the upper bound for
`∑_{p ≤ y} (log p) / p` come from the merged proof of
`BalancedPrimes.balanced_primes.R1.H2` by @ivillar, which credits
`Erdos16.erdos_16.variant.romanoff.R1.H1` by @senamakel.
-/

open scoped Classical

namespace OMA.OeisA167918Sieve

namespace Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


end Mertens

open Finset

namespace Selberg

variable {ι : Type*} [DecidableEq ι]

/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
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

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

omit [DecidableEq ι] in
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun _ hp => hFun_pos hg0 hg1 (hS hp)

omit [DecidableEq ι] in
/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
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

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (_h₂ : S₂ ⊆ Q) :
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
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w]; ring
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
    intro U hU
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

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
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

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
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
          simp [this, hS0]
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

end Abstract

/- ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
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
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/- ## Selberg's sieve for residue conditions -/

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast (hQ p hp).pos)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun _ hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => (hQ p (hS.1 hp)).one_lt.le

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

theorem card_levelFamily_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      have h1 := Nat.primeFactors_prod (s := S) fun p hp => hQ p (hS.1 hp)
      have h2 := Nat.primeFactors_prod (s := T) fun p hp => hQ p (hT.1 hp)
      simp only at h
      rw [← h1, ← h2, h])
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have key := selberg_residue N Q hQ C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => (hQ p (h₁'.1 (mem_inter.mp hp).1)).pos)
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]


end Selberg

private def sievePrimes (Y : ℕ) : Finset ℕ := (Nat.primesLE Y).filter (17 < ·)

private theorem sievePrimes_mem {Y p : ℕ} (hp : p ∈ sievePrimes Y) :
    p ≤ Y ∧ p.Prime ∧ 17 < p := by
  simpa only [sievePrimes, mem_filter, Nat.mem_primesLE, and_assoc] using hp

private noncomputable def sieveDensity (p : ℕ) : ℝ := 5 / p

private noncomputable def sieveG (Y z : ℕ) : ℝ :=
  Selberg.selbergG sieveDensity (Selberg.levelFamily (sievePrimes Y) z)

private def shifts (c : ℕ) : Finset ℕ := {7, 10, 14, 17, c}

private def removed (c p n : ℕ) : Prop := ∃ a ∈ shifts c, p ∣ n + a

private theorem removed_periodic (c p n : ℕ) : removed c p n ↔ removed c p (n % p) := by
  simp only [removed, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]

private theorem shift_bounds {c a : ℕ} (hc : c = 11 ∨ c = 13) (ha : a ∈ shifts c) :
    0 < a ∧ a ≤ 17 := by
  rcases hc with rfl | rfl <;>
    simp only [shifts, mem_insert, mem_singleton] at ha <;> omega

private theorem removed_residues {c p : ℕ} (hc : c = 11 ∨ c = 13) (hp : 17 < p) :
    (range p).filter (removed c p) = (shifts c).image (fun a => p - a) := by
  ext r
  simp only [mem_filter, mem_range, removed, mem_image]
  constructor
  · rintro ⟨hr, a, ha, k, hk⟩
    have hb := shift_bounds hc ha
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hk
      omega
    have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left (show p * k < p * 2 by omega)
    have hk1 : k = 1 := by omega
    simp only [hk1, mul_one] at hk
    exact ⟨a, ha, by omega⟩
  · rintro ⟨a, ha, rfl⟩
    have hb := shift_bounds hc ha
    exact ⟨by omega, a, ha, by rw [Nat.sub_add_cancel (by omega)]⟩

private theorem omega_removed {c p : ℕ} (hc : c = 11 ∨ c = 13) (hp : 17 < p) :
    Selberg.omega (removed c) p = 5 := by
  unfold Selberg.omega
  rw [removed_residues hc hp, card_image_of_injOn]
  · rcases hc with rfl | rfl <;> decide
  · intro a ha b hb hab
    have ha' := shift_bounds hc (show a ∈ shifts c from ha)
    have hb' := shift_bounds hc (show b ∈ shifts c from hb)
    change p - a = p - b at hab
    omega

private theorem prime_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ¬p ∣ q := by
  intro h
  exact ((Nat.dvd_prime hq).mp h).elim hp.ne_one hlt.ne

private def branch (c m : ℕ) : Finset ℕ :=
  (Ico (2 ^ m) (2 ^ (m + 1))).filter fun t : ℕ =>
    (6 * t + 5).Prime ∧ (6 * t + 7).Prime ∧ (12 * t + 7).Prime ∧ (12 * t + 17).Prime ∧
      (12 * t + c).Prime

private theorem branch_le_sifted (c m Y : ℕ) (hc : c = 11 ∨ c = 13) (hY : Y ≤ 2 ^ m) :
    (branch c m).card ≤
      ((range (12 * 2 ^ (m + 1))).filter fun n => ∀ p ∈ sievePrimes Y, ¬removed c p n).card := by
  have hinj : Function.Injective (fun t : ℕ => 12 * t) := by
    intro a b h
    change 12 * a = 12 * b at h
    omega
  refine card_le_card_of_injOn (fun t => 12 * t) ?_ hinj.injOn
  intro t ht
  obtain ⟨ht, h₁, h₂, h₃, h₄, h₅⟩ := mem_filter.mp (show t ∈ branch c m from ht)
  obtain ⟨ht₁, ht₂⟩ := mem_Ico.mp ht
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left ht₂ (by decide)), ?_⟩
  intro p hp h
  obtain ⟨hpY, hp', hp17⟩ := sievePrimes_mem hp
  obtain ⟨a, ha, hdiv⟩ := h
  have hpt : p ≤ t := hpY.trans (hY.trans ht₁)
  have htwo : ¬p ∣ 2 := fun hd => ((Nat.dvd_prime Nat.prime_two).mp hd).elim hp'.ne_one (by omega)
  have hc0 : 0 < c := by omega
  simp only [shifts, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact prime_not_dvd hp' h₃ (by omega) hdiv
  · rw [show 12 * t + 10 = 2 * (6 * t + 5) by omega] at hdiv
    exact (hp'.dvd_mul.mp hdiv).elim htwo (prime_not_dvd hp' h₁ (by omega))
  · rw [show 12 * t + 14 = 2 * (6 * t + 7) by omega] at hdiv
    exact (hp'.dvd_mul.mp hdiv).elim htwo (prime_not_dvd hp' h₂ (by omega))
  · exact prime_not_dvd hp' h₄ (by omega) hdiv
  · exact prime_not_dvd hp' h₅ (by omega) hdiv

private theorem branch_le_sieve (c m Y z : ℕ) (hc : c = 11 ∨ c = 13)
    (hY : Y ≤ 2 ^ m) (hz : 2 ≤ z) :
    ((branch c m).card : ℝ) ≤ (12 * (2 : ℝ) ^ (m + 1)) / sieveG Y z + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ sievePrimes Y, Nat.Prime p := fun p hp => (sievePrimes_mem hp).2.1
  have hω : ∀ p ∈ sievePrimes Y, Selberg.omega (removed c) p = 5 :=
    fun p hp => omega_removed hc (sievePrimes_mem hp).2.2
  have hs := Selberg.selberg_residue_level (12 * 2 ^ (m + 1)) z hz (sievePrimes Y) hQ
    (removed c) (removed_periodic c)
    (fun p hp => by rw [hω p hp]; decide)
    (fun p hp => by rw [hω p hp]; have := (sievePrimes_mem hp).2.2; omega)
  have hG : Selberg.selbergG (fun p => (Selberg.omega (removed c) p : ℝ) / p)
      (Selberg.levelFamily (sievePrimes Y) z) = sieveG Y z := by
    apply Selberg.selbergG_congr Selberg.levelFamily_subset
    intro p hp
    rw [hω p hp]
    rfl
  rw [hG] at hs
  push_cast at hs
  exact (Nat.cast_le.mpr (branch_le_sifted c m Y hc hY)).trans hs

private theorem sieveDensity_pos {p : ℕ} (hp : 17 < p) : 0 < sieveDensity p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  exact div_pos (by norm_num) hp0

private theorem sieveDensity_lt_one {p : ℕ} (hp : 17 < p) : sieveDensity p < 1 := by
  have hp' : (17 : ℝ) < p := by exact_mod_cast hp
  exact (div_lt_one (by linarith)).mpr (by linarith)

private theorem sieveWeight_nonneg {p : ℕ} (hp : 17 < p) :
    0 ≤ Selberg.hFun sieveDensity p :=
  div_nonneg (sieveDensity_pos hp).le (sub_pos.mpr (sieveDensity_lt_one hp)).le

private theorem one_add_sieveWeight {p : ℕ} (hp : 17 < p) :
    1 + Selberg.hFun sieveDensity p = (1 - sieveDensity p)⁻¹ := by
  unfold Selberg.hFun
  field_simp [ne_of_gt (sub_pos.mpr (sieveDensity_lt_one hp))]
  ring

private theorem sieveWeight_div {p : ℕ} (hp : 17 < p) :
    Selberg.hFun sieveDensity p / (1 + Selberg.hFun sieveDensity p) = sieveDensity p := by
  rw [one_add_sieveWeight hp, Selberg.hFun, div_inv_eq_mul,
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (sieveDensity_lt_one hp)))]

private noncomputable def eulerFactor (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

private theorem eulerFactor_pos {p : ℕ} (hp : p.Prime) : 0 < eulerFactor p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp'))

private theorem eulerFactor_le_two {p : ℕ} (hp : p.Prime) : eulerFactor p ≤ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := inv_anti₀ (by norm_num) hp'
  calc eulerFactor p ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ = 2 := by norm_num

/-- The finite Euler product contains the harmonic sum over the integers up to `Y`. -/
private theorem log_le_euler_product (Y : ℕ) :
    Real.log Y ≤ ∏ p ∈ Nat.primesLE Y, eulerFactor p := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hp'
  obtain ⟨_, hEuler⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (Y + 1)
  let e : Fin Y ↪ (Y + 1).smoothNumbers :=
    ⟨fun i => ⟨i.val + 1, Nat.mem_smoothNumbers_of_lt (by omega) (by omega)⟩,
      fun i j h => Fin.ext (by
        have hv : i.val + 1 = j.val + 1 := congrArg Subtype.val h
        omega)⟩
  have hsum := hEuler.summable.sum_le_tsum (univ.map e)
    (fun n _ => show 0 ≤ f n.val from by change 0 ≤ (n.val : ℝ)⁻¹; positivity)
  rw [hEuler.tsum_eq, sum_map] at hsum
  change (∑ i : Fin Y, ((i.val + 1 : ℕ) : ℝ)⁻¹) ≤ ∏ p ∈ Nat.primesLE Y, eulerFactor p at hsum
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) Y] at hsum
  have hlog := log_le_harmonic_floor (Y : ℝ) (by positivity)
  rw [Nat.floor_natCast] at hlog
  exact hlog.trans (by simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hsum)

private theorem log_le_sieve_euler_product (Y : ℕ) :
    Real.log Y / (2 : ℝ) ^ 18 ≤ ∏ p ∈ sievePrimes Y, eulerFactor p := by
  have hsmall : (∏ p ∈ (Nat.primesLE Y).filter (fun p => ¬17 < p), eulerFactor p) ≤ (2 : ℝ) ^ 18 := by
    have hcard : ((Nat.primesLE Y).filter (fun p => ¬17 < p)).card ≤ 18 := by
      rw [← card_range 18]
      apply card_le_card
      intro p hp
      exact mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
    calc
      (∏ p ∈ (Nat.primesLE Y).filter (fun p => ¬17 < p), eulerFactor p)
          ≤ ∏ _p ∈ (Nat.primesLE Y).filter (fun p => ¬17 < p), (2 : ℝ) :=
        prod_le_prod (fun p hp => (eulerFactor_pos (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).le)
          (fun p hp => eulerFactor_le_two (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2)
      _ ≤ (2 : ℝ) ^ 18 := by
        rw [prod_const]
        exact pow_le_pow_right₀ (by norm_num) hcard
  have hlog := log_le_euler_product Y
  rw [← prod_filter_mul_prod_filter_not (Nat.primesLE Y) (fun p => 17 < p)] at hlog
  rw [div_le_iff₀ (by positivity)]
  exact hlog.trans (mul_le_mul_of_nonneg_left hsmall
    (prod_nonneg fun p hp => (eulerFactor_pos (sievePrimes_mem hp).2.1).le))

private theorem eulerFactor_pow_le {p : ℕ} (hp : 17 < p) :
    eulerFactor p ^ 5 ≤ 1 + Selberg.hFun sieveDensity p := by
  rw [one_add_sieveWeight hp, eulerFactor, inv_pow]
  apply inv_anti₀ (sub_pos.mpr (sieveDensity_lt_one hp))
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hBernoulli := one_add_mul_le_pow (a := -(p : ℝ)⁻¹)
    (by linarith [inv_lt_one_of_one_lt₀ hp']) 5
  simpa [sieveDensity, div_eq_mul_inv, sub_eq_add_neg] using hBernoulli

private theorem sieve_euler_ge (Y : ℕ) (hY : 1 ≤ Y) :
    (Real.log Y / (2 : ℝ) ^ 18) ^ 5 ≤ ∏ p ∈ sievePrimes Y, (1 + Selberg.hFun sieveDensity p) := by
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY)
  calc
    (Real.log Y / (2 : ℝ) ^ 18) ^ 5 ≤ (∏ p ∈ sievePrimes Y, eulerFactor p) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (log_le_sieve_euler_product Y) 5
    _ = ∏ p ∈ sievePrimes Y, eulerFactor p ^ 5 := by rw [prod_pow]
    _ ≤ _ := prod_le_prod (fun p hp => pow_nonneg (eulerFactor_pos (sievePrimes_mem hp).2.1).le _)
      (fun p hp => eulerFactor_pow_le (sievePrimes_mem hp).2.2)

/-- The first moment of an additive function on a powerset with product weights. -/
private theorem powerset_moment (Q : Finset ℕ) (w f : ℕ → ℝ)
    (hw : ∀ p ∈ Q, 0 ≤ w p) :
    ∑ S ∈ Q.powerset, (∏ p ∈ S, w p) * ∑ p ∈ S, f p =
      (∏ p ∈ Q, (1 + w p)) * ∑ p ∈ Q, (w p / (1 + w p)) * f p := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a Q ha ih =>
    have hsplit :
        ∑ S ∈ Q.powerset, (∏ p ∈ insert a S, w p) * ∑ p ∈ insert a S, f p =
          w a * ((∏ p ∈ Q, (1 + w p)) * f a) +
            w a * ∑ S ∈ Q.powerset, (∏ p ∈ S, w p) * ∑ p ∈ S, f p := by
      calc
        _ = ∑ S ∈ Q.powerset,
              (w a * ((∏ p ∈ S, w p) * f a) + w a * ((∏ p ∈ S, w p) * ∑ p ∈ S, f p)) := by
          refine sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
          rw [prod_insert haS, sum_insert haS]
          ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← prod_one_add]
    have hwa : 1 + w a ≠ 0 := by linarith [hw a (mem_insert_self _ _)]
    rw [sum_powerset_insert ha, prod_insert ha, sum_insert ha, hsplit,
      ih (fun p hp => hw p (mem_insert_of_mem hp))]
    field_simp [hwa]
    ring

/-- The Selberg sum retains at least half the Euler product when the cutoff is large enough. -/
private theorem sieve_euler_half (Y z : ℕ) (hz : 1 < z)
    (hcut : 10 * (Real.log Y + Real.log 4) ≤ Real.log z) :
    (∏ p ∈ sievePrimes Y, (1 + Selberg.hFun sieveDensity p)) / 2 ≤ sieveG Y z := by
  let Q := sievePrimes Y
  let w := Selberg.hFun sieveDensity
  let W : Finset ℕ → ℝ := fun S => ∏ p ∈ S, w p
  let T := Q.powerset.filter fun S => ¬(∏ p ∈ S, p) < z
  let E := ∏ p ∈ Q, (1 + w p)
  have hw : ∀ p ∈ Q, 0 ≤ w p := fun p hp => sieveWeight_nonneg (sievePrimes_mem hp).2.2
  have hW : ∀ S ∈ Q.powerset, 0 ≤ W S := fun S hS =>
    prod_nonneg fun p hp => hw p (mem_powerset.mp hS hp)
  have hE : 0 ≤ E := prod_nonneg fun p hp => by linarith [hw p hp]
  have hlog : ∀ p ∈ Q, 0 ≤ Real.log p := fun p hp =>
    Real.log_nonneg (by exact_mod_cast (sievePrimes_mem hp).2.1.one_lt.le)
  have hdecomp : sieveG Y z + ∑ S ∈ T, W S = E := by
    change (∑ S ∈ Q.powerset with (∏ p ∈ S, p) < z, W S) + ∑ S ∈ T, W S = E
    rw [show (∑ S ∈ T, W S) = ∑ S ∈ Q.powerset with ¬(∏ p ∈ S, p) < z, W S from rfl,
      sum_filter_add_sum_filter_not, ← prod_one_add]
  have hmoment := powerset_moment Q w (fun p => Real.log p) hw
  have hbound : ∑ p ∈ Q, (w p / (1 + w p)) * Real.log p ≤ Real.log z / 2 := by
    have hsubset : Q ⊆ Nat.primesLE Y := filter_subset _ _
    have hsum : ∑ p ∈ Q, Real.log p / p ≤ ∑ p ∈ Nat.primesLE Y, Real.log p / p :=
      sum_le_sum_of_subset_of_nonneg hsubset fun p hp _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)) (by positivity)
    calc
      _ = 5 * ∑ p ∈ Q, Real.log p / p := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        rw [show w p / (1 + w p) = sieveDensity p from sieveWeight_div (sievePrimes_mem hp).2.2]
        unfold sieveDensity
        ring
      _ ≤ 5 * (Real.log Y + Real.log 4) := by
        exact mul_le_mul_of_nonneg_left (hsum.trans (Mertens.sum_log_div_le_nat Y)) (by norm_num)
      _ ≤ Real.log z / 2 := by linarith
  have htail : Real.log z * (∑ S ∈ T, W S) ≤ Real.log z * (E / 2) := calc
    _ = ∑ S ∈ T, Real.log z * W S := mul_sum ..
    _ ≤ ∑ S ∈ T, W S * ∑ p ∈ S, Real.log p := by
      refine sum_le_sum fun S hS => ?_
      have hS' := mem_filter.mp hS
      have hzprod : z ≤ ∏ p ∈ S, p := le_of_not_gt hS'.2
      have hle : Real.log z ≤ ∑ p ∈ S, Real.log p := by
        rw [← Real.log_prod (fun p hp => by
          exact_mod_cast (sievePrimes_mem (mem_powerset.mp hS'.1 hp)).2.1.ne_zero), ← Nat.cast_prod]
        exact Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast hzprod)
      rw [mul_comm (Real.log z)]
      exact mul_le_mul_of_nonneg_left hle (hW S hS'.1)
    _ ≤ ∑ S ∈ Q.powerset, W S * ∑ p ∈ S, Real.log p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ =>
        mul_nonneg (hW S hS) (sum_nonneg fun p hp => hlog p (mem_powerset.mp hS hp))
    _ ≤ E * (Real.log z / 2) := by
      rw [show (∑ S ∈ Q.powerset, W S * ∑ p ∈ S, Real.log p) = _ from hmoment]
      exact mul_le_mul_of_nonneg_left hbound hE
    _ = Real.log z * (E / 2) := by ring
  have hsmall := le_of_mul_le_mul_left htail (Real.log_pos (by exact_mod_cast hz))
  change E / 2 ≤ sieveG Y z
  linarith

private noncomputable def lowerConstant : ℝ := (Real.log 2 / (2 : ℝ) ^ 18) ^ 5 / 2

private theorem lowerConstant_pos : 0 < lowerConstant := by
  unfold lowerConstant
  have := Real.log_pos (x := 2) (by norm_num)
  positivity

private theorem log_pow_two (a : ℕ) : Real.log ((2 ^ a : ℕ) : ℝ) = a * Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private theorem sieveG_ge (b : ℕ) (hb : 1 ≤ b) :
    lowerConstant * (b : ℝ) ^ 5 ≤ sieveG (2 ^ b) (2 ^ (32 * b)) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by simpa using log_pow_two 2
  have hcut : 10 * (Real.log ((2 ^ b : ℕ) : ℝ) + Real.log 4) ≤
      Real.log ((2 ^ (32 * b) : ℕ) : ℝ) := by
    rw [log_pow_two, log_pow_two, hlog4]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') hl2.le]
  have hz : 1 < (2 : ℕ) ^ (32 * b) := one_lt_pow₀ (by decide) (by omega)
  calc
    lowerConstant * (b : ℝ) ^ 5 = (Real.log ((2 ^ b : ℕ) : ℝ) / (2 : ℝ) ^ 18) ^ 5 / 2 := by
      rw [log_pow_two, lowerConstant]
      ring
    _ ≤ (∏ p ∈ sievePrimes (2 ^ b), (1 + Selberg.hFun sieveDensity p)) / 2 :=
      div_le_div_of_nonneg_right (sieve_euler_ge (2 ^ b) (one_le_pow₀ (by decide))) (by norm_num)
    _ ≤ _ := sieve_euler_half (2 ^ b) (2 ^ (32 * b)) hz hcut

/-- The factor left for the sieve remainder dominates the fifth power of the dyadic index. -/
private theorem dyadic_error_aux (b : ℕ) (hb : 1 ≤ b) :
    (256 * (b + 1)) ^ 5 ≤ 2 ^ (128 * b) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    calc
      (256 * (b + 1 + 1)) ^ 5 ≤ (2 * (256 * (b + 1))) ^ 5 :=
        Nat.pow_le_pow_left (by omega) 5
      _ = 2 ^ 5 * (256 * (b + 1)) ^ 5 := by rw [mul_pow]
      _ ≤ 2 ^ 5 * 2 ^ (128 * b) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (5 + 128 * b) := by rw [pow_add]
      _ ≤ 2 ^ (128 * (b + 1)) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem dyadic_error (m b : ℕ) (hm : 256 ≤ m) (hb : b = m / 256) :
    m ^ 5 * (2 ^ (32 * b)) ^ 4 ≤ 2 ^ m := by
  have hmb : m ≤ 256 * (b + 1) := by omega
  have hbl : 256 * b ≤ m := by omega
  rw [← pow_mul, show 32 * b * 4 = 128 * b by omega]
  calc
    _ ≤ 2 ^ (128 * b) * 2 ^ (128 * b) :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hmb 5).trans (dyadic_error_aux b (by omega)))
    _ = 2 ^ (256 * b) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hbl

private noncomputable def branchConstant : ℝ := 24 * (512 : ℝ) ^ 5 / lowerConstant + 1

private theorem branch_bound (c m : ℕ) (hc : c = 11 ∨ c = 13) (hm : 256 ≤ m) :
    (m : ℝ) ^ 5 * (branch c m).card ≤ branchConstant * (2 : ℝ) ^ m := by
  set b := m / 256 with hb
  have hb1 : 1 ≤ b := by omega
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hz : 2 ≤ (2 : ℕ) ^ (32 * b) :=
    Nat.succ_le_of_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : 32 * b ≠ 0))
  have hs := branch_le_sieve c m (2 ^ b) (2 ^ (32 * b)) hc
    (Nat.pow_le_pow_right (by decide) (by omega)) hz
  push_cast at hs
  have hGmin : 0 < lowerConstant * (b : ℝ) ^ 5 := by
    have := lowerConstant_pos
    positivity
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 12 * (2 : ℝ) ^ (m + 1) by positivity)
    hGmin (sieveG_ge b hb1)
  have hn : 12 * (2 : ℝ) ^ (m + 1) = 24 * 2 ^ m := by rw [pow_succ]; ring
  have hscale : (m : ℝ) ^ 5 ≤ (512 : ℝ) ^ 5 * (b : ℝ) ^ 5 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show m ≤ 512 * b by omega)) 5
  have hmain : (m : ℝ) ^ 5 * ((24 * 2 ^ m) / (lowerConstant * (b : ℝ) ^ 5))
      ≤ (24 * (512 : ℝ) ^ 5 / lowerConstant) * 2 ^ m := by
    calc
      _ ≤ ((512 : ℝ) ^ 5 * (b : ℝ) ^ 5) * ((24 * 2 ^ m) / (lowerConstant * (b : ℝ) ^ 5)) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by
        have hb0 : (b : ℝ) ≠ 0 := by positivity
        field_simp [lowerConstant_pos.ne', hb0]
  have herror : (m : ℝ) ^ 5 * ((2 : ℝ) ^ (32 * b)) ^ 4 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast dyadic_error m b hm hb
  calc
    _ ≤ (m : ℝ) ^ 5 * ((12 * 2 ^ (m + 1)) / (lowerConstant * (b : ℝ) ^ 5) +
        ((2 : ℝ) ^ (32 * b)) ^ 4) :=
      mul_le_mul_of_nonneg_left (hs.trans (add_le_add hdiv le_rfl)) (by positivity)
    _ = (m : ℝ) ^ 5 * ((24 * 2 ^ m) / (lowerConstant * (b : ℝ) ^ 5)) +
        (m : ℝ) ^ 5 * ((2 : ℝ) ^ (32 * b)) ^ 4 := by rw [hn, mul_add]
    _ ≤ (24 * (512 : ℝ) ^ 5 / lowerConstant) * 2 ^ m + 2 ^ m := add_le_add hmain herror
    _ = _ := by unfold branchConstant; ring

end OMA.OeisA167918Sieve

open Finset OMA.OeisA167918Sieve in
theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R2.H2 := by
  obtain ⟨C, hC⟩ := exists_nat_ge (2 * branchConstant)
  refine ⟨C, 256, ?_⟩
  intro m hm
  let bad := (Ico (2 ^ m) (2 ^ (m + 1))).filter fun t : ℕ =>
    (6 * t + 5).Prime ∧ (6 * t + 7).Prime ∧ (12 * t + 7).Prime ∧ (12 * t + 17).Prime ∧
      ((12 * t + 11).Prime ∨ (12 * t + 13).Prime)
  change m ^ 5 * bad.card ≤ C * 2 ^ m
  have hbad : bad = branch 11 m ∪ branch 13 m := by
    ext t
    simp only [bad, branch, mem_union, mem_filter]
    tauto
  have hcard : (bad.card : ℝ) ≤ ((branch 11 m).card : ℝ) + ((branch 13 m).card : ℝ) := by
    rw [hbad]
    exact_mod_cast card_union_le (branch 11 m) (branch 13 m)
  have hbound : (m : ℝ) ^ 5 * bad.card ≤ (C : ℝ) * (2 : ℝ) ^ m := calc
    _ ≤ (m : ℝ) ^ 5 * (((branch 11 m).card : ℝ) + ((branch 13 m).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (m : ℝ) ^ 5 * (branch 11 m).card + (m : ℝ) ^ 5 * (branch 13 m).card := mul_add ..
    _ ≤ branchConstant * 2 ^ m + branchConstant * 2 ^ m :=
      add_le_add (branch_bound 11 m (Or.inl rfl) hm) (branch_bound 13 m (Or.inr rfl) hm)
    _ = (2 * branchConstant) * 2 ^ m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  exact_mod_cast hbound
