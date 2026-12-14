-- Credit: @MBimrose
-- Builds on reductions/Erdos425.erdos_425.parts.ii.R4.lean (lefttosolve main).
import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2
import Mathlib

namespace OMA.R_Erdos425_erdos_425_parts_ii_R4

-- H1: the r = 3 residual in the top dyadic block, with the semiprimes removed. A set A in [1,n]
-- with distinct triple products, all of whose elements a satisfy: n/2 < a, every prime factor of
-- a is at most n^(2/3), a has no divisor d with d <= 2 n^(1/3) and a/d <= 2 n^(2/3), a has no
-- divisor f with f <= 2 sqrt n and a/f <= 2 sqrt n, and a is not a product of two primes,
-- has O(n^(2/3)) elements. (The semiprime part of the residual is proved below, in Part G.)
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
    Erdos425.RProductsDistinct 3 A →
    (∀ a ∈ A, n / 2 < a ∧
      (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q) →
    (A.card : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3)

-- H2: the same residual for r >= 4, with y = n^((r+1)/(2r)). A set A in [1,n] with distinct r-fold
-- products, all of whose elements a satisfy: n/2 < a, every prime factor of a is at most y,
-- a has no divisor d with d <= 2 n^((r-1)/(2r)) and a/d <= 2 y, and a has no divisor f with
-- f <= 2 sqrt n and a/f <= 2 sqrt n, has O(y) elements.
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, n / 2 < a ∧
      (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) →
    (A.card : ℝ) ≤ C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))

open Erdos425

-- ===================================================================================
-- Part A. The case r = 2 (smooth part via C4-free Kovari-Sos-Turan).
-- ===================================================================================

section Smooth

open Finset

lemma cherries_card_le (S : Finset (ℕ × ℕ)) (X Y : Finset ℕ)
    (hS : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
    (h4 : ∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₁, q₂) ∈ S → (p₂, q₂) ∈ S →
      p₁ = p₂ ∨ q₁ = q₂) :
    (S.offDiag.filter (fun p => p.1.1 = p.2.1)).card ≤ Y.card ^ 2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun p => (p.1.2, p.2.2))
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_offDiag] at hp
    simp only [coe_product, Set.mem_prod, mem_coe]
    exact ⟨(hS _ hp.1.1).2, (hS _ hp.1.2.1).2⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hp' heq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_offDiag] at hp hp'
    simp only [Prod.mk.injEq] at heq hp hp'
    obtain ⟨⟨h1, h2, hne⟩, hac⟩ := hp
    obtain ⟨⟨h1', h2', _⟩, hac'⟩ := hp'
    obtain ⟨rfl, rfl⟩ := heq
    subst hac hac'
    rcases h4 a a' b d h1 h1' h2 h2' with h | h
    · subst h; rfl
    · subst h; simp at hne

lemma cherries_fiber (S : Finset (ℕ × ℕ)) (x : ℕ) :
    (S.offDiag.filter (fun p => p.1.1 = p.2.1)).filter (fun p => p.1.1 = x) =
      (S.filter (fun e => e.1 = x)).offDiag := by
  ext ⟨e, f⟩
  simp only [mem_filter, mem_offDiag]
  constructor
  · rintro ⟨⟨⟨he, hf, hne⟩, hef⟩, hx⟩
    exact ⟨⟨he, hx⟩, ⟨hf, hef ▸ hx⟩, hne⟩
  · rintro ⟨⟨he, hx⟩, ⟨hf, hx'⟩, hne⟩
    exact ⟨⟨⟨he, hf, hne⟩, hx.trans hx'.symm⟩, hx⟩

theorem kst_sq (S : Finset (ℕ × ℕ)) (X Y : Finset ℕ)
    (hS : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
    (h4 : ∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₁, q₂) ∈ S → (p₂, q₂) ∈ S →
      p₁ = p₂ ∨ q₁ = q₂) :
    S.card ^ 2 ≤ X.card * (Y.card ^ 2 + S.card) := by
  set d : ℕ → ℕ := fun x => (S.filter (fun e => e.1 = x)).card with hd
  have hsum : S.card = ∑ x ∈ X, d x :=
    card_eq_sum_card_fiberwise (fun e he => (hS e he).1)
  have hch : (S.offDiag.filter (fun p => p.1.1 = p.2.1)).card = ∑ x ∈ X, (d x * d x - d x) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1.1) (t := X)]
    · refine sum_congr rfl (fun x _ => ?_)
      rw [cherries_fiber, offDiag_card]
    · intro p hp
      simp only [mem_filter, mem_offDiag, mem_coe, coe_filter,
        Set.mem_ofPred_eq] at hp
      exact (hS _ hp.1.1).1
  have hsq : ∑ x ∈ X, d x ^ 2 = (S.offDiag.filter (fun p => p.1.1 = p.2.1)).card + S.card := by
    rw [hch, hsum, ← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    rw [sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hcs := sq_sum_le_card_mul_sum_sq (s := X) (f := d)
  rw [← hsum, hsq] at hcs
  calc S.card ^ 2 ≤ X.card * ((S.offDiag.filter (fun p => p.1.1 = p.2.1)).card + S.card) := hcs
    _ ≤ X.card * (Y.card ^ 2 + S.card) := by
      gcongr
      exact cherries_card_le S X Y hS h4

theorem rpd2_image_noC4' {A B : Finset ℕ} {f : ℕ → ℕ}
    (hA : RProductsDistinct 2 A) (hB : B ⊆ A) (hf : ∀ a ∈ B, f a ∣ a) :
    (∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂, q₁) ∈ (B.image fun a => (a / f a, f a)) →
      (p₁, q₂) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂, q₂) ∈ (B.image fun a => (a / f a, f a)) → p₁ = p₂ ∨ q₁ = q₂) ∧
      (B.image fun a => (a / f a, f a)).card = B.card := by
  have key : ∀ a ∈ B, a = (a / f a) * f a := fun a ha =>
    (Nat.div_mul_cancel (hf a ha)).symm
  refine ⟨?_, ?_⟩
  · intro p₁ p₂ q₁ q₂ h11 h21 h12 h22
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hp, hq⟩ := hne
    simp only [mem_image, Prod.mk.injEq] at h11 h21 h12 h22
    obtain ⟨a, ha, ha1, ha2⟩ := h11
    obtain ⟨b, hb, hb1, hb2⟩ := h21
    obtain ⟨c, hc, hc1, hc2⟩ := h12
    obtain ⟨d, hd, hd1, hd2⟩ := h22
    have ea : a = p₁ * q₁ := by rw [← ha1, ← ha2]; exact key a ha
    have eb : b = p₂ * q₁ := by rw [← hb1, ← hb2]; exact key b hb
    have ec : c = p₁ * q₂ := by rw [← hc1, ← hc2]; exact key c hc
    have ed : d = p₂ * q₂ := by rw [← hd1, ← hd2]; exact key d hd
    have had : a ≠ d := by rintro rfl; exact hp (ha1.symm.trans hd1)
    have hbc : b ≠ c := by rintro rfl; exact hp (hb1.symm.trans hc1).symm
    have hab : a ≠ b := by rintro rfl; exact hp (ha1.symm.trans hb1)
    have hac : a ≠ c := by rintro rfl; exact hq (ha2.symm.trans hc2)
    have hS := @hA {a, d} {b, c}
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hB ha; exact hB hd])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hB hb; exact hB hc])
      (card_pair had) (card_pair hbc)
      (by
        rw [prod_pair had, prod_pair hbc, ea, eb, ec, ed]; simp only [id]; ring)
    have : a ∈ ({b, c} : Finset ℕ) := hS ▸ (by simp)
    simp at this
    rcases this with h | h
    · exact hab h
    · exact hac h
  · apply card_image_of_injOn
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    calc x = (x / f x) * f x := key x hx
      _ = (y / f y) * f y := congrArg₂ (· * ·) hxy.1 hxy.2
      _ = y := (key y hy).symm

theorem kst_arith (E L M : ℕ) (h : E ^ 2 ≤ L * (M ^ 2 + E)) :
    E ≤ L + M * (Nat.sqrt L + 1) := by
  by_contra hlt
  push_neg at hlt
  have hs : L < (Nat.sqrt L + 1) * (Nat.sqrt L + 1) := Nat.lt_succ_sqrt L
  set s := Nat.sqrt L + 1
  obtain ⟨t, rfl⟩ : ∃ t, E = L + M * s + 1 + t := ⟨E - (L + M * s + 1), by omega⟩
  have h1 : M ^ 2 * L ≤ M ^ 2 * (s * s) := Nat.mul_le_mul_left _ hs.le
  set K := M * s + 1 + t with hK
  have hE : L + M * s + 1 + t = L + K := by omega
  rw [hE] at h
  have h2 : K * (L + K) ≤ L * M ^ 2 := by nlinarith
  have h3 : K * K ≤ K * (L + K) := Nat.mul_le_mul_left _ (by omega)
  have h4 : (M * s) * (M * s) < K * K := Nat.mul_self_lt_mul_self (by omega)
  have h5 : (M * s) * (M * s) = M ^ 2 * (s * s) := by ring
  nlinarith

theorem rpd2_small_block {A B : Finset ℕ} {f : ℕ → ℕ} {M L : ℕ}
    (hA : RProductsDistinct 2 A) (hB : B ⊆ A)
    (hf : ∀ a ∈ B, f a ∣ a ∧ 1 ≤ f a ∧ f a < M ∧ 1 ≤ a / f a ∧ a / f a ≤ L) :
    B.card ≤ L + M * (Nat.sqrt L + 1) := by
  obtain ⟨h4, hcard⟩ := rpd2_image_noC4' hA hB (fun a ha => (hf a ha).1)
  have hk := kst_sq (B.image fun a => (a / f a, f a)) (Icc 1 L) (range M)
    (by
      intro e he
      simp only [mem_image] at he
      obtain ⟨a, ha, rfl⟩ := he
      obtain ⟨_, _, h3, h4, h5⟩ := hf a ha
      exact ⟨mem_Icc.mpr ⟨h4, h5⟩, mem_range.mpr h3⟩) h4
  rw [hcard, Nat.card_Icc, card_range, Nat.add_sub_cancel] at hk
  exact kst_arith _ _ _ hk

theorem smooth_low {A : Finset ℕ} {n L M : ℕ} {d : ℕ → ℕ}
    (hAn : A ⊆ Finset.Icc 1 n) (hA : RProductsDistinct 2 A)
    (hd : ∀ a ∈ A, d a ∣ a ∧ 1 ≤ d a ∧ d a * d a ≤ a ∧ a ≤ d a * L) :
    (A.filter (d · < M)).card ≤ L + M * (Nat.sqrt L + 1) := by
  apply rpd2_small_block (f := d) hA (filter_subset _ _)
  intro a ha
  rw [mem_filter] at ha
  obtain ⟨h1, h2, h3, h4⟩ := hd a ha.1
  refine ⟨h1, h2, ha.2, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le h2]; nlinarith
  · rw [Nat.div_le_iff_le_mul_add_pred h2]; nlinarith

lemma greedy_divisor : ∀ a x : ℕ, 1 ≤ x → x < a →
    ∃ d, d ∣ a ∧ d ≤ x ∧ ∃ p, p.Prime ∧ p ∣ a ∧ x < d * p := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro x hx hxa
    have ha1 : a ≠ 1 := by omega
    set p := a.minFac with hp
    have hpp : p.Prime := Nat.minFac_prime ha1
    obtain ⟨b, hb⟩ := Nat.minFac_dvd a
    rw [← hp] at hb
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; omega
      · exact h
    have hblt : b < a := by
      rw [hb]
      have := hpp.two_le
      nlinarith
    by_cases hxb : x < b
    · obtain ⟨d, hd, hdx, q, hq, hqb, hxq⟩ := ih b hblt x hx hxb
      exact ⟨d, hd.trans ⟨p, by rw [hb, mul_comm]⟩, hdx, q, hq,
        hqb.trans ⟨p, by rw [hb, mul_comm]⟩, hxq⟩
    · refine ⟨b, ⟨p, by rw [hb, mul_comm]⟩, by omega, p, hpp, ⟨b, hb⟩, ?_⟩
      rw [mul_comm, ← hb]; exact hxa

lemma key_ineq (u v a : ℕ) (h1 : u * v < a) (h2 : a < v ^ 4) : u ^ 4 < a ^ 3 := by
  have hv : 0 < v ^ 4 := by
    rcases Nat.eq_zero_or_pos (v ^ 4) with h | h
    · omega
    · exact h
  have e1 : (u * v) ^ 4 < a ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
  have e2 : a ^ 4 = a ^ 3 * a := by ring
  have e3 : a ^ 3 * a ≤ a ^ 3 * v ^ 4 := Nat.mul_le_mul_left _ h2.le
  have e4 : (u * v) ^ 4 = u ^ 4 * v ^ 4 := by ring
  have : u ^ 4 * v ^ 4 < a ^ 3 * v ^ 4 := by omega
  exact Nat.lt_of_mul_lt_mul_right this

lemma smooth_split2 (a n L : ℕ) (h1 : 1 ≤ a) (ha : a ≤ n) (hn : n ^ 3 ≤ L ^ 4)
    (hL : ∀ p, p.Prime → p ∣ a → p ≤ L) : ∃ d, d ∣ a ∧ d * d ≤ a ∧ a ≤ d * L := by
  have haL : a ^ 3 ≤ L ^ 4 := le_trans (Nat.pow_le_pow_left ha 3) hn
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · subst h
    refine ⟨1, one_dvd _, le_rfl, ?_⟩
    rcases Nat.eq_zero_or_pos L with hL0 | hL0
    · subst hL0; simp at haL
    · omega
  by_cases hbig : ∃ p, p.Prime ∧ p ∣ a ∧ a < p ^ 4
  · obtain ⟨p, hp, hpa, hp4⟩ := hbig
    obtain ⟨c, hc⟩ := hpa
    have hpL := hL p hp ⟨c, hc⟩
    by_cases hp2 : p * p ≤ a
    · refine ⟨p, ⟨c, hc⟩, hp2, ?_⟩
      by_contra hcon
      have := key_ineq L p a (by rw [mul_comm]; omega) hp4
      omega
    · refine ⟨c, ⟨p, by rw [hc, mul_comm]⟩, ?_, ?_⟩
      · have hlt : a < p * p := by omega
        have : c * c * (p * p) ≤ a * (p * p) := by
          have : c * c * (p * p) = a * a := by rw [hc]; ring
          rw [this]; exact Nat.mul_le_mul_left _ hlt.le
        exact Nat.le_of_mul_le_mul_right this (by have := hp.two_le; positivity)
      · rw [hc, mul_comm]; exact Nat.mul_le_mul_left _ hpL
  · push Not at hbig
    have hs1 : 1 ≤ Nat.sqrt a := Nat.le_sqrt.mpr (by omega)
    have hslt : Nat.sqrt a < a := Nat.sqrt_lt_self h
    obtain ⟨d, hd, hds, p, hp, hpa, hsp⟩ := greedy_divisor a (Nat.sqrt a) hs1 hslt
    refine ⟨d, hd, ?_, ?_⟩
    · have := Nat.sqrt_le' a
      exact le_trans (Nat.mul_le_mul hds hds) (by simpa [sq] using this)
    · by_contra hcon
      have hp4 := hbig p hp hpa
      have hsq : a < (d * p) * (d * p) := by
        have h' : a < (Nat.sqrt a + 1) * (Nat.sqrt a + 1) := Nat.lt_succ_sqrt a
        exact lt_of_lt_of_le h' (Nat.mul_le_mul hsp hsp)
      have hsq2 : a * a < ((d * p) * (d * p)) * ((d * p) * (d * p)) :=
        Nat.mul_lt_mul_of_lt_of_lt hsq hsq
      have hd4 : a < d ^ 4 := by
        have e : ((d * p) * (d * p)) * ((d * p) * (d * p)) = d ^ 4 * p ^ 4 := by ring
        have : a * a < d ^ 4 * a := by
          rw [e] at hsq2
          exact lt_of_lt_of_le hsq2 (Nat.mul_le_mul_left _ hp4)
        exact Nat.lt_of_mul_lt_mul_right this
      have := key_ineq L d a (by rw [mul_comm]; omega) hd4
      omega

lemma sum_div_pow_two_range (K a : ℕ) : ∑ k ∈ range K, a / 2 ^ k ≤ 2 * a := by
  induction K generalizing a with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ']
    have h : ∀ k, a / 2 ^ (k + 1) = (a / 2) / 2 ^ k := by
      intro k; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    simp only [h, pow_zero, Nat.div_one]
    have := ih (a / 2)
    have : 2 * (a / 2) ≤ a := Nat.mul_div_le a 2
    omega

lemma first_part (M n L : ℕ) (hM : 1 ≤ M) (S : Finset ℕ)
    (hS : ∀ j ∈ S, M ≤ 2 ^ j ∧ j ≤ L) :
    ∑ j ∈ S, n / 2 ^ j ≤ 2 * n / M := by
  set j0 := Nat.clog 2 M
  have hj0 : M ≤ 2 ^ j0 := Nat.le_pow_clog (by norm_num) M
  have hsub : S ⊆ Ico j0 (L + 1) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hS j hj
    have : j0 ≤ j := Nat.clog_le_of_le_pow h1
    simp only [mem_Ico]; omega
  calc ∑ j ∈ S, n / 2 ^ j ≤ ∑ j ∈ Ico j0 (L + 1), n / 2 ^ j := sum_le_sum_of_subset hsub
    _ = ∑ k ∈ range (L + 1 - j0), n / 2 ^ (j0 + k) := sum_Ico_eq_sum_range _ _ _
    _ ≤ ∑ k ∈ range (L + 1 - j0), (n / M) / 2 ^ k := by
        apply sum_le_sum
        intro k _
        rw [pow_add, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right (Nat.div_le_div_left hj0 (by omega))
    _ ≤ 2 * (n / M) := sum_div_pow_two_range _ _
    _ ≤ 2 * n / M := Nat.mul_div_le_mul_div_assoc 2 n M

lemma sqrt_div_four_pow (n i : ℕ) : Nat.sqrt (n / 4 ^ i) * 2 ^ i ≤ Nat.sqrt n := by
  apply Nat.le_sqrt.2
  have h := Nat.sqrt_le' (n / 4 ^ i)
  have h4 : (4:ℕ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  calc Nat.sqrt (n / 4 ^ i) * 2 ^ i * (Nat.sqrt (n / 4 ^ i) * 2 ^ i)
      = Nat.sqrt (n / 4 ^ i) ^ 2 * 4 ^ i := by rw [h4]; ring
    _ ≤ n / 4 ^ i * 4 ^ i := Nat.mul_le_mul_right _ h
    _ ≤ n := Nat.div_mul_le_self n _

theorem rpd2_dyadic_block' {A B : Finset ℕ} {f : ℕ → ℕ} {X j : ℕ}
    (hA : RProductsDistinct 2 A) (hB : B ⊆ A)
    (hf : ∀ a ∈ B, f a ∣ a ∧ 2 ^ j ≤ f a ∧ f a < 2 ^ (j + 1) ∧ 1 ≤ a / f a ∧ a / f a ≤ X) :
    B.card ≤ X + 2 ^ j * (Nat.sqrt X + 1) := by
  obtain ⟨h4, hcard⟩ := rpd2_image_noC4' hA hB (fun a ha => (hf a ha).1)
  have hk := kst_sq (B.image fun a => (a / f a, f a)) (Icc 1 X) (Ico (2 ^ j) (2 ^ (j + 1)))
    (by
      intro e he
      simp only [mem_image] at he
      obtain ⟨a, ha, rfl⟩ := he
      obtain ⟨_, h2, h3, h4, h5⟩ := hf a ha
      exact ⟨mem_Icc.mpr ⟨h4, h5⟩, mem_Ico.mpr ⟨h2, h3⟩⟩) h4
  have hY : (Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by
    rw [Nat.card_Ico, pow_succ]; omega
  rw [hcard, Nat.card_Icc, hY, Nat.add_sub_cancel] at hk
  exact kst_arith _ _ _ hk

lemma sum_pow_ceil_even (m : ℕ) : ∑ j ∈ range (2 * m), 2 ^ ((j + 1) / 2) + 3 = 3 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega, pow_succ]
    omega

lemma sum_pow_ceil (J : ℕ) : ∑ j ∈ range (J + 1), 2 ^ ((j + 1) / 2) ≤ 6 * 2 ^ (J / 2) := by
  have h1 : ∑ j ∈ range (J + 1), 2 ^ ((j + 1) / 2) ≤
      ∑ j ∈ range (2 * (J / 2 + 1)), 2 ^ ((j + 1) / 2) :=
    sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have h2 := sum_pow_ceil_even (J / 2 + 1)
  rw [pow_succ] at h2
  omega

lemma sum_pow_two_range (K : ℕ) : ∑ j ∈ range K, 2 ^ j + 1 = 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, pow_succ]; omega

lemma term_bound' (n j : ℕ) :
    2 ^ j * Nat.sqrt (n / 2 ^ j) ≤ 2 ^ ((j + 1) / 2) * Nat.sqrt n := by
  set i := j / 2
  have hs := sqrt_div_four_pow n i
  have h4 : (4:ℕ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
  have hmono : Nat.sqrt (n / 2 ^ j) ≤ Nat.sqrt (n / 4 ^ i) := by
    apply Nat.sqrt_le_sqrt
    apply Nat.div_le_div_left _ (by positivity)
    rw [h4]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hj : (2:ℕ) ^ j = 2 ^ ((j + 1) / 2) * 2 ^ i := by
    rw [← pow_add]; congr 1; omega
  calc 2 ^ j * Nat.sqrt (n / 2 ^ j) ≤ 2 ^ ((j + 1) / 2) * 2 ^ i * Nat.sqrt (n / 4 ^ i) := by
        calc 2 ^ j * Nat.sqrt (n / 2 ^ j) ≤ 2 ^ j * Nat.sqrt (n / 4 ^ i) :=
              Nat.mul_le_mul_left _ hmono
          _ = 2 ^ ((j + 1) / 2) * 2 ^ i * Nat.sqrt (n / 4 ^ i) := by rw [← hj]
    _ = 2 ^ ((j + 1) / 2) * (Nat.sqrt (n / 4 ^ i) * 2 ^ i) := by ring
    _ ≤ 2 ^ ((j + 1) / 2) * Nat.sqrt n := Nat.mul_le_mul_left _ hs

lemma second_part' (n : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, 4 ^ j ≤ n) :
    ∑ j ∈ S, 2 ^ j * (Nat.sqrt (n / 2 ^ j) + 1) ≤
      8 * Nat.sqrt n * Nat.sqrt (Nat.sqrt n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : S = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj; have := hS j hj; have : 0 < 4 ^ j := by positivity
      omega
    simp [this]
  set J := Nat.log 4 n
  set s := Nat.sqrt n
  set r := Nat.sqrt s
  have hJ : 4 ^ J ≤ n := Nat.pow_log_le_self 4 (by omega)
  have hsub : S ⊆ range (J + 1) := by
    intro j hj
    have := Nat.le_log_of_pow_le (by norm_num) (hS j hj)
    simp only [mem_range]; omega
  have h2J : 2 ^ J ≤ s := by
    apply Nat.le_sqrt.2
    rw [← pow_add, ← two_mul, pow_mul]; simpa using hJ
  have h2J2 : 2 ^ (J / 2) ≤ r := by
    apply Nat.le_sqrt.2
    rw [← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2J
  have hr1 : 1 ≤ r := le_trans Nat.one_le_two_pow h2J2
  calc ∑ j ∈ S, 2 ^ j * (Nat.sqrt (n / 2 ^ j) + 1)
      ≤ ∑ j ∈ range (J + 1), 2 ^ j * (Nat.sqrt (n / 2 ^ j) + 1) :=
        sum_le_sum_of_subset hsub
    _ ≤ ∑ j ∈ range (J + 1), (2 ^ ((j + 1) / 2) * s + 2 ^ j) := by
        apply sum_le_sum; intro j _
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (term_bound' n j) _
    _ = s * ∑ j ∈ range (J + 1), 2 ^ ((j + 1) / 2) + ∑ j ∈ range (J + 1), 2 ^ j := by
        rw [sum_add_distrib, mul_sum]; congr 1; apply sum_congr rfl; intro j _; ring
    _ ≤ s * (6 * r) + 2 * s := by
        have h1 := sum_pow_ceil J
        have h2 := sum_pow_two_range (J + 1)
        rw [pow_succ] at h2
        have : s * ∑ j ∈ range (J + 1), 2 ^ ((j + 1) / 2) ≤ s * (6 * r) :=
          Nat.mul_le_mul_left _ (h1.trans (by omega))
        omega
    _ ≤ 8 * s * r := by nlinarith

lemma first_part' (M n : ℕ) (hM : 1 ≤ M) (S : Finset ℕ)
    (hS : ∀ j ∈ S, M ≤ 2 ^ (j + 1) ∧ j ≤ n) :
    ∑ j ∈ S, n / 2 ^ j ≤ 2 * (2 * n) / M := by
  have e : ∑ j ∈ S, n / 2 ^ j = ∑ k ∈ S.image (· + 1), (2 * n) / 2 ^ k := by
    rw [sum_image (fun x _ y _ h => by simpa using h)]
    apply sum_congr rfl; intro j _
    rw [pow_succ, mul_comm (2 ^ j) 2, Nat.mul_div_mul_left _ _ (by norm_num)]
  rw [e]
  apply first_part M (2 * n) (n + 1) hM
  intro k hk
  simp only [mem_image] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  obtain ⟨h1, h2⟩ := hS j hj
  exact ⟨h1, by omega⟩

theorem smooth_high' {A : Finset ℕ} {n M : ℕ} {d : ℕ → ℕ}
    (hAn : A ⊆ Finset.Icc 1 n) (hA : RProductsDistinct 2 A)
    (hd : ∀ a ∈ A, d a ∣ a ∧ d a * d a ≤ a) (hM : 1 ≤ M) :
    (A.filter (M ≤ d ·)).card ≤ 8 * Nat.sqrt n * Nat.sqrt (Nat.sqrt n) + 8 * n / M := by
  set H := A.filter (M ≤ d ·)
  set S := (range (n + 1)).filter (fun j => M ≤ 2 ^ (j + 1) ∧ 4 ^ j ≤ n)
  have hmaps : ∀ a ∈ H, Nat.log 2 (d a) ∈ S := by
    intro a ha
    simp only [H, mem_filter] at ha
    obtain ⟨haA, hMa⟩ := ha
    obtain ⟨h1, h2⟩ := hd a haA
    have ha1 := (mem_Icc.mp (hAn haA))
    have hd0 : d a ≠ 0 := by omega
    have hlo : 2 ^ Nat.log 2 (d a) ≤ d a := Nat.pow_log_le_self 2 hd0
    have hhi : d a < 2 ^ (Nat.log 2 (d a) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h4 : 4 ^ Nat.log 2 (d a) ≤ n := by
      have : (4:ℕ) ^ Nat.log 2 (d a) = 2 ^ Nat.log 2 (d a) * 2 ^ Nat.log 2 (d a) := by
        rw [← mul_pow]; norm_num
      rw [this]; exact le_trans (Nat.mul_le_mul hlo hlo) (h2.trans ha1.2)
    have hjn : Nat.log 2 (d a) < n + 1 := by
      have := Nat.lt_pow_self (n := Nat.log 2 (d a)) (show 1 < 4 by norm_num)
      omega
    simp only [S, mem_filter, mem_range]
    exact ⟨hjn, by omega, h4⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  calc ∑ j ∈ S, (H.filter (fun a => Nat.log 2 (d a) = j)).card
      ≤ ∑ j ∈ S, (n / 2 ^ j + 2 ^ j * (Nat.sqrt (n / 2 ^ j) + 1)) := by
        apply sum_le_sum
        intro j _
        apply rpd2_dyadic_block' (f := d) hA
          ((filter_subset _ _).trans (filter_subset _ _))
        intro a ha
        simp only [H, mem_filter] at ha
        obtain ⟨⟨haA, hMa⟩, rfl⟩ := ha
        obtain ⟨h1, h2⟩ := hd a haA
        have ha1 := (mem_Icc.mp (hAn haA))
        have hd0 : 0 < d a := by omega
        have hlo : 2 ^ Nat.log 2 (d a) ≤ d a := Nat.pow_log_le_self 2 hd0.ne'
        refine ⟨h1, hlo, Nat.lt_pow_succ_log_self (by norm_num) _, ?_, ?_⟩
        · rw [Nat.le_div_iff_mul_le hd0]; nlinarith
        · calc a / d a ≤ n / d a := Nat.div_le_div_right ha1.2
            _ ≤ n / 2 ^ Nat.log 2 (d a) := Nat.div_le_div_left hlo (by positivity)
    _ = ∑ j ∈ S, n / 2 ^ j + ∑ j ∈ S, 2 ^ j * (Nat.sqrt (n / 2 ^ j) + 1) := sum_add_distrib
    _ ≤ 2 * (2 * n) / M + 8 * Nat.sqrt n * Nat.sqrt (Nat.sqrt n) := by
        apply Nat.add_le_add
        · apply first_part' M n hM
          intro j hj
          simp only [S, mem_filter, mem_range] at hj
          exact ⟨hj.2.1, by omega⟩
        · apply second_part'
          intro j hj
          simp only [S, mem_filter] at hj
          exact hj.2.2
    _ ≤ 8 * Nat.sqrt n * Nat.sqrt (Nat.sqrt n) + 8 * n / M := by
        have : 2 * (2 * n) / M ≤ 8 * n / M := Nat.div_le_div_right (by omega)
        omega

theorem rpd2_smooth {A : Finset ℕ} {n L M : ℕ}
    (hAn : A ⊆ Finset.Icc 1 n) (hA : RProductsDistinct 2 A) (hnL : n ^ 3 ≤ L ^ 4)
    (hM : 1 ≤ M) (_hML : M * L ≥ n)
    (hsm : ∀ a ∈ A, ∀ p, p.Prime → p ∣ a → p ≤ L) :
    A.card ≤ L + M * (Nat.sqrt L + 1) + 8 * Nat.sqrt n * Nat.sqrt (Nat.sqrt n) + 8 * n / M := by
  classical
  have hex : ∀ a ∈ A, ∃ e, e ∣ a ∧ e * e ≤ a ∧ a ≤ e * L := fun a ha =>
    smooth_split2 a n L (mem_Icc.mp (hAn ha)).1 (mem_Icc.mp (hAn ha)).2 hnL (hsm a ha)
  let d : ℕ → ℕ := fun a => if h : a ∈ A then Classical.choose (hex a h) else 0
  have hd : ∀ a ∈ A, d a ∣ a ∧ d a * d a ≤ a ∧ a ≤ d a * L := by
    intro a ha
    simp only [d, dif_pos ha]
    exact Classical.choose_spec (hex a ha)
  have hd' : ∀ a ∈ A, d a ∣ a ∧ 1 ≤ d a ∧ d a * d a ≤ a ∧ a ≤ d a * L := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hd a ha
    have ha1 := (mem_Icc.mp (hAn ha)).1
    refine ⟨h1, ?_, h2, h3⟩
    rcases Nat.eq_zero_or_pos (d a) with h0 | h0
    · rw [h0, zero_mul] at h3; omega
    · exact h0
  have hlow := smooth_low (M := M) hAn hA hd'
  have hhigh := smooth_high' (M := M) hAn hA (fun a ha => ⟨(hd a ha).1, (hd a ha).2.1⟩) hM
  have hsplit : (A.filter (d · < M)).card + (A.filter (M ≤ d ·)).card = A.card := by
    have hneg : A.filter (M ≤ d ·) = A.filter (fun a => ¬ d a < M) := by
      apply filter_congr; intro a _; simp
    rw [hneg, ← card_union_of_disjoint (disjoint_filter.2 (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext a; simp only [mem_union, mem_filter]; tauto
  omega

end Smooth

-- ===================================================================================
-- Part B. The big-prime (top) layer, for RPD2.
-- ===================================================================================

lemma card_primes_Ioc_le (L n : ℕ) :
    ((Finset.Ioc L n).filter Nat.Prime).card ≤ Nat.primeCounting n - Nat.primeCounting L := by
  have hπ : ∀ m, Nat.primeCounting m = ((Finset.range (m + 1)).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hπ, hπ]
  have hdisj : Disjoint ((Finset.Ioc L n).filter Nat.Prime)
      ((Finset.range (L + 1)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hx hx'
    omega
  have hsub : (Finset.Ioc L n).filter Nat.Prime ∪ (Finset.range (L + 1)).filter Nat.Prime ⊆
      (Finset.range (n + 1)).filter Nat.Prime ∪ (Finset.range (L + 1)).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hx ⊢
    rcases hx with hx | hx
    · left; exact ⟨by omega, hx.2⟩
    · right; exact hx
  by_cases hLn : L ≤ n
  · have hsub2 : (Finset.range (L + 1)).filter Nat.Prime ⊆ (Finset.range (n + 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
    rw [Finset.union_eq_left.mpr hsub2] at hsub
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at this
    omega
  · have : (Finset.Ioc L n).filter Nat.Prime = ∅ := by
      rw [Finset.Ioc_eq_empty (by omega)]; rfl
    rw [this]; simp

open Classical in
theorem rpd2_top_layer (n L : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (hR : RProductsDistinct 2 A) (_hL : n ≤ L ^ 2) :
    (A.filter fun a => ∃ p, p.Prime ∧ L < p ∧ p ∣ a).card ≤
      (Nat.primeCounting n - Nat.primeCounting L) + (n / (L + 1)) ^ 2 := by
  classical
  set B := A.filter fun a => ∃ p, p.Prime ∧ L < p ∧ p ∣ a with hB
  let g : ℕ → ℕ := fun a => if h : ∃ p, p.Prime ∧ L < p ∧ p ∣ a then h.choose else 0
  have hg : ∀ a ∈ B, (g a).Prime ∧ L < g a ∧ g a ∣ a := by
    intro a ha
    have h : ∃ p, p.Prime ∧ L < p ∧ p ∣ a := (Finset.mem_filter.mp ha).2
    simp only [g, dif_pos h]
    exact h.choose_spec
  have hmem : ∀ a ∈ B, 1 ≤ a ∧ a ≤ n := by
    intro a ha
    have := hA (Finset.mem_filter.mp ha).1
    simpa [Finset.mem_Icc] using this
  set K := n / (L + 1) with hK
  let q : ℕ → ℕ := fun a => a / g a
  have hq : ∀ a ∈ B, g a * q a = a := fun a ha => Nat.mul_div_cancel' (hg a ha).2.2
  have hqK : ∀ a ∈ B, q a ∈ Finset.Icc 1 K := by
    intro a ha
    obtain ⟨hp, hLp, hpa⟩ := hg a ha
    obtain ⟨h1, hn⟩ := hmem a ha
    have hga : g a ≤ a := Nat.le_of_dvd (by omega) hpa
    have e := hq a ha
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.div_pos hga hp.pos
    · rw [hK, Nat.le_div_iff_mul_le (by omega)]
      calc q a * (L + 1) ≤ q a * g a := Nat.mul_le_mul_left _ hLp
        _ = a := by rw [mul_comm]; exact e
        _ ≤ n := hn
  set B' := B.filter fun a => ∃ b ∈ B, g b = g a ∧ b < a with hB'
  have hsplit : B.card = (B.filter fun a => ¬ ∃ b ∈ B, g b = g a ∧ b < a).card + B'.card := by
    rw [hB', add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm
  have h1 : (B.filter fun a => ¬ ∃ b ∈ B, g b = g a ∧ b < a).card ≤
      ((Finset.Ioc L n).filter Nat.Prime).card := by
    apply Finset.card_le_card_of_injOn g
    · intro a ha
      have ha' := (Finset.mem_filter.mp ha).1
      obtain ⟨hp, hLp, hpa⟩ := hg a ha'
      have hga : g a ≤ a := Nat.le_of_dvd (by have := hmem a ha'; omega) hpa
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioc]
      exact ⟨⟨hLp, le_trans hga (hmem a ha').2⟩, hp⟩
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hb.2 ⟨a, ha.1, hab, h⟩
      · exact ha.2 ⟨b, hb.1, hab.symm, h⟩
  let c : ℕ → ℕ := fun a => if h : ∃ b ∈ B, g b = g a ∧ b < a then h.choose else 0
  have hc : ∀ a ∈ B', c a ∈ B ∧ g (c a) = g a ∧ c a < a := by
    intro a ha
    have h : ∃ b ∈ B, g b = g a ∧ b < a := (Finset.mem_filter.mp ha).2
    simp only [c, dif_pos h]
    exact h.choose_spec
  have h2 : B'.card ≤ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).card := by
    apply Finset.card_le_card_of_injOn (fun a => (q (c a), q a))
    · intro a ha
      have ha' : a ∈ B := (Finset.mem_filter.mp ha).1
      obtain ⟨hcB, _, _⟩ := hc a ha
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      exact ⟨hqK _ hcB, hqK _ ha'⟩
    · intro a1 ha1 a2 ha2 heq
      simp only [Finset.mem_coe] at ha1 ha2
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hm0, hm⟩ := heq
      have ha1' : a1 ∈ B := (Finset.mem_filter.mp ha1).1
      have ha2' : a2 ∈ B := (Finset.mem_filter.mp ha2).1
      obtain ⟨hc1B, hgc1, hc1lt⟩ := hc a1 ha1
      obtain ⟨hc2B, hgc2, hc2lt⟩ := hc a2 ha2
      by_cases hp : g a1 = g a2
      · rw [← hq a1 ha1', ← hq a2 ha2', hp, hm]
      · exfalso
        have e1 := hq a1 ha1'
        have e2 := hq a2 ha2'
        have e3 := hq _ hc1B
        have e4 := hq _ hc2B
        rw [hgc1] at e3
        rw [hgc2] at e4
        have hne1 : a1 ≠ c a2 := fun h => hp (by rw [h, hgc2])
        have hne2 : c a1 ≠ a2 := fun h => hp (by rw [← h, hgc1])
        have hAB : B ⊆ A := Finset.filter_subset _ _
        have hS : ({a1, c a2} : Finset ℕ) ⊆ A := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hAB ha1'
          · exact hAB hc2B
        have hT : ({c a1, a2} : Finset ℕ) ⊆ A := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hAB hc1B
          · exact hAB ha2'
        have hprod : ({a1, c a2} : Finset ℕ).prod id = ({c a1, a2} : Finset ℕ).prod id := by
          rw [Finset.prod_pair hne1, Finset.prod_pair hne2]
          simp only [id]
          calc a1 * c a2 = (g a1 * q a1) * (g a2 * q (c a2)) := by rw [e1, e4]
            _ = (g a1 * q (c a1)) * (g a2 * q a2) := by rw [hm, hm0]; ring
            _ = c a1 * a2 := by rw [e3, e2]
        have hST := hR hS hT (Finset.card_pair hne1) (Finset.card_pair hne2) hprod
        have : a1 ∈ ({c a1, a2} : Finset ℕ) := hST ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · omega
        · exact hp (by rw [h])
  have h3 := card_primes_Ioc_le L n
  rw [Finset.card_product, Nat.card_Icc] at h2
  rw [hsplit]
  simp only [Nat.add_sub_cancel] at h2
  rw [sq]
  omega

-- ===================================================================================
-- Part C. The cases r = 1 and r = 2 of the target (Erdos's theorem for r = 2).
-- ===================================================================================

lemma rpd_sub {r : ℕ} {A B : Finset ℕ} (hB : B ⊆ A) (hA : RProductsDistinct r A) :
    RProductsDistinct r B := fun _ _ hS hT h1 h2 hp =>
  hA (hS.trans hB) (hT.trans hB) h1 h2 hp

lemma lt_s_pow4 (n : ℕ) : n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by
  have h1 := Nat.lt_succ_sqrt' n
  have h2 := Nat.lt_succ_sqrt' (Nat.sqrt n)
  have h3 : Nat.sqrt n + 1 ≤ (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 := h2
  calc n < (Nat.sqrt n + 1) ^ 2 := h1
    _ ≤ ((Nat.sqrt (Nat.sqrt n) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = _ := by ring

theorem rpd2_nat {A : Finset ℕ} {n : ℕ}
    (hAn : A ⊆ Finset.Icc 1 n) (hA : RProductsDistinct 2 A) :
    A.card ≤ Nat.primeCounting n + 64 * (Nat.sqrt (Nat.sqrt n) + 1) ^ 3 := by
  classical
  have hn4 : n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := lt_s_pow4 n
  have e4 : Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt (Nat.sqrt n) + 1 := by omega
  have e3 : Nat.sqrt n ≤ (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 :=
    (Nat.lt_succ_sqrt' (Nat.sqrt n)).le
  generalize Nat.sqrt (Nat.sqrt n) + 1 = s at hn4 e4 e3 ⊢
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hn4
    · exact h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := A) (fun a => ∃ p, p.Prime ∧ s ^ 3 < p ∧ p ∣ a)
  have hnL2 : n ≤ (s ^ 3) ^ 2 := by
    have : s ^ 4 ≤ (s ^ 3) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hs1 (by norm_num)
    omega
  have htop := rpd2_top_layer n (s ^ 3) A hAn hA hnL2
  have hq : n / (s ^ 3 + 1) ≤ s := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have : s ^ 4 = s * s ^ 3 := by ring
    nlinarith
  have hq2 : (n / (s ^ 3 + 1)) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hq 2
  have hSn : A.filter (fun a => ¬ ∃ p, p.Prime ∧ s ^ 3 < p ∧ p ∣ a) ⊆ Finset.Icc 1 n :=
    (Finset.filter_subset _ _).trans hAn
  have hSR : RProductsDistinct 2 (A.filter fun a => ¬ ∃ p, p.Prime ∧ s ^ 3 < p ∧ p ∣ a) :=
    rpd_sub (Finset.filter_subset _ _) hA
  have hnL : n ^ 3 ≤ (s ^ 3) ^ 4 := by
    have h1 : n ^ 3 ≤ (s ^ 4) ^ 3 := Nat.pow_le_pow_left hn4.le 3
    have h2 : (s ^ 4) ^ 3 = (s ^ 3) ^ 4 := by ring
    omega
  have hsm : ∀ a ∈ A.filter (fun a => ¬ ∃ p, p.Prime ∧ s ^ 3 < p ∧ p ∣ a),
      ∀ p, p.Prime → p ∣ a → p ≤ s ^ 3 := by
    intro a ha p hp hpa
    have := (Finset.mem_filter.mp ha).2
    by_contra h
    exact this ⟨p, hp, by omega, hpa⟩
  have hML : s * s ^ 3 ≥ n := by
    have : s * s ^ 3 = s ^ 4 := by ring
    omega
  have hsmooth := rpd2_smooth (M := s) hSn hSR hnL hs1 hML hsm
  have f1 : Nat.sqrt (s ^ 3) ≤ s ^ 2 := by
    have : s ^ 3 ≤ (s ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hs1 (by norm_num)
    calc Nat.sqrt (s ^ 3) ≤ Nat.sqrt ((s ^ 2) ^ 2) := Nat.sqrt_le_sqrt this
      _ = s ^ 2 := Nat.sqrt_eq' _
  have h3s : s ≤ s ^ 3 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by norm_num)
  have f2 : s * (Nat.sqrt (s ^ 3) + 1) ≤ 2 * s ^ 3 := by
    have h1 : s * (Nat.sqrt (s ^ 3) + 1) ≤ s * (s ^ 2 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : s * (s ^ 2 + 1) = s ^ 3 + s := by ring
    omega
  have f5 : 8 * Nat.sqrt n * Nat.sqrt (Nat.sqrt n) ≤ 8 * s ^ 3 := by
    have h1 := Nat.mul_le_mul e3 e4
    have h2 : s ^ 2 * s = s ^ 3 := by ring
    have h3 : 8 * Nat.sqrt n * Nat.sqrt (Nat.sqrt n) = 8 * (Nat.sqrt n * Nat.sqrt (Nat.sqrt n)) := by
      ring
    omega
  have f6 : 8 * n / s ≤ 8 * s ^ 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have : s ^ 4 = s * s ^ 3 := by ring
    nlinarith
  have f7 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by norm_num)
  omega

section R2

open Filter

lemma s_cube_le (n : ℕ) (hn : 1 ≤ n) :
    (((Nat.sqrt (Nat.sqrt n) + 1) ^ 3 : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  have hq4 : Nat.sqrt (Nat.sqrt n) ^ 4 ≤ n := by
    have h1 := Nat.sqrt_le' n
    have h2 := Nat.sqrt_le' (Nat.sqrt n)
    calc Nat.sqrt (Nat.sqrt n) ^ 4 = (Nat.sqrt (Nat.sqrt n) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ n := h1
  generalize Nat.sqrt (Nat.sqrt n) = q at hq4 ⊢
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hn0 _
  have ht4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have ht3 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  generalize (n : ℝ) ^ ((1 : ℝ) / 4) = t at ht0 ht4 ht3
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ) ≤ t ^ 4 := by rw [ht4]; exact_mod_cast hn
    by_contra h
    push Not at h
    have : t ^ 4 < 1 := pow_lt_one₀ ht0 h (by norm_num)
    linarith
  have hqt : (q : ℝ) ≤ t := by
    have h1 : (q : ℝ) ^ 4 ≤ t ^ 4 := by rw [ht4]; exact_mod_cast hq4
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg q) ht0 (by norm_num)).mp h1
  have hs : (q : ℝ) + 1 ≤ 2 * t := by linarith
  push_cast
  calc ((q : ℝ) + 1) ^ 3 ≤ (2 * t) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hs 3
    _ = 8 * t ^ 3 := by ring
    _ = _ := by rw [ht3]

theorem rpd_r2 : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → RProductsDistinct 2 A →
      (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) + C * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  refine ⟨512, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn A hAn hA
  have h := rpd2_nat hAn hA
  have h' : (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) +
      64 * (((Nat.sqrt (Nat.sqrt n) + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
  have := s_cube_le n hn
  linarith

theorem rpd_r2_target : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → RProductsDistinct 2 A →
      (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) +
        C * (n : ℝ) ^ ((((2 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ))) := by
  have he : (((2 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ)) = (3 : ℝ) / 4 := by norm_num
  rw [he]
  exact rpd_r2

theorem rpd_r1 : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → RProductsDistinct 1 A →
      (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) +
        C * (n : ℝ) ^ (((1 : ℝ) + 1) / (2 * 1)) := by
  refine ⟨1, one_pos, Filter.Eventually.of_forall fun n A hA _ => ?_⟩
  have h1 : (((1 : ℝ) + 1) / (2 * 1)) = 1 := by norm_num
  rw [h1, Real.rpow_one, one_mul]
  have hc : A.card ≤ n := by
    simpa using Finset.card_le_card hA
  have : (A.card : ℝ) ≤ n := by exact_mod_cast hc
  have : (0 : ℝ) ≤ Nat.primeCounting n := Nat.cast_nonneg _
  linarith

theorem main_r_le2 : ∀ r : ℕ, 1 ≤ r → r ≤ 2 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → RProductsDistinct r A →
      (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) +
        C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  intro r h1 h2
  obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
  · have he : (((1 : ℕ) : ℝ) + 1) / (2 * ((1 : ℕ) : ℝ)) = ((1 : ℝ) + 1) / (2 * 1) := by
      norm_num
    rw [he]
    exact rpd_r1
  · exact rpd_r2_target

end R2

-- ===================================================================================
-- Part D. Unbalanced Moore bound (two thresholds) for bipartite graphs without short cycles.
-- The auxiliary graph, neighbourhoods and balls are local to the proof.
-- ===================================================================================

lemma two_mul_finRotate {m : ℕ} (i : Fin (m + 1)) :
    2 * ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) = if (i : ℕ) = m then (0 : ℕ) else 2 * (i : ℕ) + 2 := by
  rw [coe_finRotate]
  by_cases h : i = Fin.last m
  · subst h; simp
  · have : (i : ℕ) ≠ m := fun h' => h (Fin.ext h')
    simp [h, this]; ring

open SimpleGraph in
set_option maxHeartbeats 1600000 in
theorem unbalanced_moore {r a b : ℕ} {X Y : Finset ℕ} {S : Finset (ℕ × ℕ)} (hr : 1 ≤ r)
    (hXY : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
    (hcyc : ∀ k, 2 ≤ k → k ≤ r → ∀ x y : Fin k → ℕ, x.Injective → y.Injective →
      (∀ i, (x i, y i) ∈ S ∧ (x (finRotate k i), y i) ∈ S) → False)
    (h : a * X.card + b * Y.card < S.card) :
    (a * b) ^ (r / 2) * a ^ (r % 2) ≤ (if Even r then X.card else Y.card) ∧
    (b * a) ^ (r / 2) * b ^ (r % 2) ≤ (if Even r then Y.card else X.card) := by
  classical
  obtain ⟨BG, adj_ll, adj_rr, adj_lr, adj_rl⟩ :
      ∃ BG : Finset (ℕ × ℕ) → SimpleGraph (ℕ ⊕ ℕ),
        (∀ (S : Finset (ℕ × ℕ)) (x x' : ℕ), (BG S).Adj (Sum.inl x) (Sum.inl x') ↔ False) ∧
        (∀ (S : Finset (ℕ × ℕ)) (y y' : ℕ), (BG S).Adj (Sum.inr y) (Sum.inr y') ↔ False) ∧
        (∀ (S : Finset (ℕ × ℕ)) (x y : ℕ), (BG S).Adj (Sum.inl x) (Sum.inr y) ↔ (x, y) ∈ S) ∧
        (∀ (S : Finset (ℕ × ℕ)) (x y : ℕ), (BG S).Adj (Sum.inr y) (Sum.inl x) ↔ (x, y) ∈ S) := by
    refine ⟨fun S =>
      { Adj := fun a b =>
          Sum.elim (fun x => Sum.elim (fun _ => False) (fun y => (x, y) ∈ S) b)
            (fun y => Sum.elim (fun x => (x, y) ∈ S) (fun _ => False) b) a
        symm := ⟨fun a b h => by cases a <;> cases b <;> simp_all⟩
        loopless := ⟨fun a h => by cases a <;> simp_all⟩ },
      fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  let NoCyc : ℕ → Finset (ℕ × ℕ) → Prop := fun r S =>
    ∀ k, 2 ≤ k → k ≤ r → ∀ x y : Fin k → ℕ, x.Injective → y.Injective →
      (∀ i, (x i, y i) ∈ S ∧ (x (finRotate k i), y i) ∈ S) → False
  let U : Finset (ℕ × ℕ) → Finset (ℕ ⊕ ℕ) := fun S =>
    S.image (fun e => Sum.inl e.1) ∪ S.image (fun e => Sum.inr e.2)
  let nbr : Finset (ℕ × ℕ) → ℕ ⊕ ℕ → Finset (ℕ ⊕ ℕ) := fun S w =>
    Sum.elim (fun x => (S.filter (fun e => e.1 = x)).image (fun e => Sum.inr e.2))
      (fun y => (S.filter (fun e => e.2 = y)).image (fun e => Sum.inl e.1)) w
  let inc : Finset (ℕ × ℕ) → ℕ ⊕ ℕ → Finset (ℕ × ℕ) := fun S w =>
    S.filter (fun e => Sum.inl e.1 = w ∨ Sum.inr e.2 = w)
  let Ball : Finset (ℕ × ℕ) → ℕ ⊕ ℕ → ℕ → Finset (ℕ ⊕ ℕ) := fun S v t =>
    (U S).filter (fun w => ∃ p : (BG S).Walk v w, p.IsPath ∧ p.length = t)
  have adj_isLeft {S : Finset (ℕ × ℕ)} {a b : ℕ ⊕ ℕ} (h : (BG S).Adj a b) :
      (b.isLeft = true ↔ ¬ a.isLeft = true) := by
    cases a <;> cases b <;> simp_all [adj_ll, adj_rr, adj_lr, adj_rl]
  have getVert_isLeft {S : Finset (ℕ × ℕ)} {u v : ℕ ⊕ ℕ} (c : (BG S).Walk u v) :
      ∀ i, i ≤ c.length → ((c.getVert i).isLeft = true ↔ (u.isLeft = true ↔ Even i)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := adj_isLeft (c.adj_getVert_succ (i := i) (by omega))
      have h2 := ih (by omega)
      rw [h1, h2, Nat.even_add_one]
      tauto
  have cycle_inl_false {r : ℕ} {S : Finset (ℕ × ℕ)} (hS : NoCyc r S) {a : ℕ}
      (c : (BG S).Walk (Sum.inl a) (Sum.inl a)) (hc : c.IsCycle) (hl : c.length ≤ 2 * r) :
      False := by
    have hpar := getVert_isLeft c
    have h3 := hc.three_le_length
    have hev : Even c.length := by
      have := hpar c.length le_rfl
      rw [c.getVert_length] at this
      simpa using this
    obtain ⟨k, hk⟩ := hev
    have hL : c.length = 2 * k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hleft : ∀ i : ℕ, i ≤ m + 1 → ∃ z, c.getVert (2 * i) = Sum.inl z := by
      intro i hi
      have := (hpar (2 * i) (by omega)).2 (by simp)
      exact Sum.isLeft_iff.mp this
    have hright : ∀ i : ℕ, i ≤ m → ∃ z, c.getVert (2 * i + 1) = Sum.inr z := by
      intro i hi
      have := hpar (2 * i + 1) (by omega)
      have h' : (c.getVert (2 * i + 1)).isLeft = false := by
        by_contra hne
        simp only [Bool.not_eq_false] at hne
        have := this.1 hne
        simp at this
      exact Sum.isRight_iff.mp (by simpa using h')
    let lv : ℕ ⊕ ℕ → ℕ := Sum.elim id (fun _ => 0)
    let rv : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 0) id
    let x : Fin (m + 1) → ℕ := fun i => lv (c.getVert (2 * i))
    let y : Fin (m + 1) → ℕ := fun i => rv (c.getVert (2 * i + 1))
    have hx : ∀ i : Fin (m + 1), c.getVert (2 * i) = Sum.inl (x i) := by
      intro i
      obtain ⟨z, hz⟩ := hleft i (by omega)
      simp [x, lv, hz]
    have hx' : ∀ i : Fin (m + 1), c.getVert (2 * (finRotate (m + 1) i : ℕ)) =
        c.getVert (2 * i + 2) := by
      intro i
      rw [two_mul_finRotate]
      split_ifs with h
      · rw [show 2 * (i : ℕ) + 2 = c.length by omega, c.getVert_length, c.getVert_zero]
      · rfl
    have hy : ∀ i : Fin (m + 1), c.getVert (2 * i + 1) = Sum.inr (y i) := by
      intro i
      obtain ⟨z, hz⟩ := hright i (by omega)
      simp [y, rv, hz]
    refine hS (m + 1) (by omega) (by omega) x y ?_ ?_ ?_
    · intro i j hij
      have h1 : c.getVert (2 * i) = c.getVert (2 * j) := by rw [hx, hx, hij]
      have := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) h1
      exact Fin.ext (by omega)
    · intro i j hij
      have h1 : c.getVert (2 * i + 1) = c.getVert (2 * j + 1) := by rw [hy, hy, hij]
      have := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) h1
      exact Fin.ext (by omega)
    · intro i
      constructor
      · have := c.adj_getVert_succ (i := 2 * i) (by omega)
        rw [hx, hy] at this
        simpa [adj_lr, adj_rl] using this
      · have := c.adj_getVert_succ (i := 2 * i + 1) (by omega)
        rw [hy, show 2 * (i : ℕ) + 1 + 1 = 2 * i + 2 by ring, ← hx', hx] at this
        simpa [adj_lr, adj_rl] using this
  have cycle_false {r : ℕ} {S : Finset (ℕ × ℕ)} (hS : NoCyc r S) {u : ℕ ⊕ ℕ}
      (c : (BG S).Walk u u) (hc : c.IsCycle) (hl : c.length ≤ 2 * r) : False := by
    rcases u with a | b
    · exact cycle_inl_false hS c hc hl
    · have h3 := hc.three_le_length
      have := (getVert_isLeft c 1 (by omega))
      have hl1 : (c.getVert 1).isLeft = true := by simpa using this
      obtain ⟨z, hz⟩ := Sum.isLeft_iff.mp hl1
      have hmem : Sum.inl z ∈ c.support := hz ▸ c.getVert_mem_support 1
      exact cycle_inl_false hS (c.rotate _ hmem) (hc.rotate hmem) (by simpa using hl)
  have path_unique {r : ℕ} {S : Finset (ℕ × ℕ)} (hS : NoCyc r S) {u v : ℕ ⊕ ℕ}
      (p q : (BG S).Walk u v) (hp : p.IsPath) (hq : q.IsPath)
      (hl : p.length + q.length ≤ 2 * r) : p = q := by
    by_contra hne
    obtain ⟨u', v', p', q', hp', hq', hcyc⟩ := hp.exists_isCycle_of_ne hq hne
    refine cycle_false hS _ hcyc ?_
    have := Walk.length_le_of_isSubwalk hp'
    have := Walk.length_le_of_isSubwalk hq'
    simp only [Walk.length_append, Walk.length_reverse]
    omega
  have mem_nbr {S : Finset (ℕ × ℕ)} {w w' : ℕ ⊕ ℕ} : w' ∈ nbr S w ↔ (BG S).Adj w w' := by
    rcases w with x | y <;> rcases w' with x' | y' <;> simp [nbr, adj_ll, adj_rr, adj_lr, adj_rl]
  have mem_U_of_adj {S : Finset (ℕ × ℕ)} {w w' : ℕ ⊕ ℕ} (h : (BG S).Adj w w') : w ∈ U S := by
    rcases w with x | y <;> rcases w' with x' | y' <;>
      simp_all [U, adj_ll, adj_rr, adj_lr, adj_rl]
    · exact ⟨y', h⟩
    · exact ⟨x', h⟩
  have card_inc (S : Finset (ℕ × ℕ)) (w : ℕ ⊕ ℕ) : (inc S w).card = (nbr S w).card := by
    rcases w with x | y
    · have : inc S (Sum.inl x) = S.filter (fun e => e.1 = x) := by
        show S.filter (fun e => Sum.inl e.1 = Sum.inl x ∨ Sum.inr e.2 = Sum.inl x) = _
        apply Finset.filter_congr; intro e _; simp
      rw [this]
      show _ = ((S.filter (fun e => e.1 = x)).image (fun e => (Sum.inr e.2 : ℕ ⊕ ℕ))).card
      rw [Finset.card_image_of_injOn]
      intro e he e' he' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he he'
      simp only [Sum.inr.injEq] at h
      exact Prod.ext (he.2.trans he'.2.symm) h
    · have : inc S (Sum.inr y) = S.filter (fun e => e.2 = y) := by
        show S.filter (fun e => Sum.inl e.1 = Sum.inr y ∨ Sum.inr e.2 = Sum.inr y) = _
        apply Finset.filter_congr; intro e _; simp
      rw [this]
      show _ = ((S.filter (fun e => e.2 = y)).image (fun e => (Sum.inl e.1 : ℕ ⊕ ℕ))).card
      rw [Finset.card_image_of_injOn]
      intro e he e' he' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he he'
      simp only [Sum.inl.injEq] at h
      exact Prod.ext h (he.2.trans he'.2.symm)
  have U_sdiff_inc (S : Finset (ℕ × ℕ)) (w : ℕ ⊕ ℕ) : U (S \ inc S w) ⊆ (U S).erase w := by
    intro z hz
    simp only [U, inc, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter,
      not_and, not_or] at hz
    rw [Finset.mem_erase]
    rcases hz with ⟨e, ⟨he, hne⟩, rfl⟩ | ⟨e, ⟨he, hne⟩, rfl⟩
    · exact ⟨(hne he).1, by simp only [U, Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨e, he, rfl⟩⟩
    · exact ⟨(hne he).2, by simp only [U, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨e, he, rfl⟩⟩
  have inc_nonempty {S : Finset (ℕ × ℕ)} {w : ℕ ⊕ ℕ} (hw : w ∈ U S) : (inc S w).Nonempty := by
    simp only [U, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact ⟨e, by simp [inc, he]⟩
    · exact ⟨e, by simp [inc, he]⟩
  have peel2 (thr : ℕ ⊕ ℕ → ℕ) : ∀ S : Finset (ℕ × ℕ), ∑ w ∈ U S, thr w < S.card →
      ∃ T ⊆ S, T.Nonempty ∧ ∀ w ∈ U T, thr w < (nbr T w).card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hS
      by_cases hall : ∀ w ∈ U S, thr w < (nbr S w).card
      · exact ⟨S, subset_refl _, Finset.card_pos.mp (by omega), hall⟩
      · push Not at hall
        obtain ⟨w, hwU, hwd⟩ := hall
        have hsub : inc S w ⊆ S := Finset.filter_subset _ _
        have hss : S \ inc S w ⊂ S := Finset.sdiff_ssubset hsub (inc_nonempty hwU)
        have hc1 : (S \ inc S w).card = S.card - (inc S w).card := Finset.card_sdiff_of_subset hsub
        have hc2 : ∑ z ∈ U (S \ inc S w), thr z ≤ ∑ z ∈ (U S).erase w, thr z :=
          Finset.sum_le_sum_of_subset (U_sdiff_inc S w)
        have hc3 := Finset.sum_erase_add (U S) thr hwU
        have hinc := card_inc S w
        have hle : (inc S w).card ≤ S.card := Finset.card_le_card hsub
        have hlt : ∑ z ∈ U (S \ inc S w), thr z < (S \ inc S w).card := by omega
        obtain ⟨T, hT, hne, hdeg⟩ := ih _ hss hlt
        exact ⟨T, hT.trans Finset.sdiff_subset, hne, hdeg⟩
  have mem_Ball {S : Finset (ℕ × ℕ)} {v w : ℕ ⊕ ℕ} {t : ℕ} :
      w ∈ Ball S v t ↔ w ∈ U S ∧ ∃ p : (BG S).Walk v w, p.IsPath ∧ p.length = t := by
    simp only [Ball, Finset.mem_filter]
  have nbr_on_path {r : ℕ} {S : Finset (ℕ × ℕ)} (hS : NoCyc r S) (hr : 1 ≤ r) {v w w' : ℕ ⊕ ℕ}
      (p : (BG S).Walk v w) (hp : p.IsPath) (hl : p.length ≤ r) (hadj : (BG S).Adj w w')
      (hw' : w' ∈ p.support) : w' = p.reverse.getVert 1 := by
    have hm : w' ∈ p.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
    set q := p.reverse.takeUntil w' hm with hqdef
    have hq : q.IsPath := hp.reverse.takeUntil hm
    have hql : q.length ≤ r := by
      have := Walk.length_takeUntil_le_length p.reverse hm
      rw [Walk.length_reverse] at this
      show (p.reverse.takeUntil w' hm).length ≤ r
      omega
    have he : (Walk.cons hadj Walk.nil : (BG S).Walk w w').IsPath := Walk.IsPath.of_adj hadj
    have hqe := path_unique hS q _ hq he (by simp; omega)
    have hq1 : q.length = 1 := by rw [hqe]; simp
    have := Walk.getVert_takeUntil hm (n := 1) (by rw [← hqdef]; omega)
    rw [← hqdef, hqe] at this
    simpa using this
  have ball_grow {r d : ℕ} {S : Finset (ℕ × ℕ)} (hS : NoCyc r S) (hr : 1 ≤ r)
      (v : ℕ ⊕ ℕ) (t : ℕ) (hdeg : ∀ w ∈ Ball S v t, d < (nbr S w).card) (ht : t + 1 ≤ r) :
      d * (Ball S v t).card ≤ (Ball S v (t + 1)).card := by
    let E : ℕ ⊕ ℕ → Finset (ℕ ⊕ ℕ) := fun w =>
      if h : ∃ p : (BG S).Walk v w, p.IsPath ∧ p.length = t then
        nbr S w \ (h.choose).support.toFinset else ∅
    have hBall : ∀ w, w ∈ Ball S v t ↔ w ∈ U S ∧ ∃ p : (BG S).Walk v w, p.IsPath ∧ p.length = t :=
      fun w => mem_Ball
    have hBall' : ∀ w, w ∈ Ball S v (t + 1) ↔
        w ∈ U S ∧ ∃ p : (BG S).Walk v w, p.IsPath ∧ p.length = t + 1 := fun w => mem_Ball
    have h1 : ∀ w ∈ Ball S v t, d ≤ (E w).card := by
      intro w hw
      obtain ⟨hwU, h⟩ := (hBall w).1 hw
      have hE : E w = nbr S w \ (h.choose).support.toFinset := by simp only [E, dif_pos h]
      rw [hE]
      obtain ⟨hp, hl⟩ := h.choose_spec
      have hle : (nbr S w ∩ (h.choose).support.toFinset).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [Finset.mem_inter, List.mem_toFinset, mem_nbr] at ha hb
        rw [nbr_on_path hS hr _ hp (by omega) ha.1 ha.2, nbr_on_path hS hr _ hp (by omega) hb.1 hb.2]
      have := Finset.card_sdiff_add_card_inter (nbr S w) (h.choose).support.toFinset
      have := hdeg w hw
      omega
    have h2 : (Ball S v t).biUnion E ⊆ Ball S v (t + 1) := by
      intro w' hw'
      simp only [Finset.mem_biUnion] at hw'
      obtain ⟨w, hw, hw'E⟩ := hw'
      obtain ⟨_, h⟩ := (hBall w).1 hw
      have hE : E w = nbr S w \ (h.choose).support.toFinset := by simp only [E, dif_pos h]
      rw [hE] at hw'E
      simp only [Finset.mem_sdiff, List.mem_toFinset, mem_nbr] at hw'E
      obtain ⟨hp, hl⟩ := h.choose_spec
      refine (hBall' w').2 ⟨mem_U_of_adj hw'E.1.symm, (h.choose).concat hw'E.1,
        hp.concat hw'E.2 hw'E.1, by rw [Walk.length_concat, hl]⟩
    have h3 : ∀ w₁ ∈ Ball S v t, ∀ w₂ ∈ Ball S v t, w₁ ≠ w₂ → Disjoint (E w₁) (E w₂) := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.disjoint_left]
      intro w' ha hb
      obtain ⟨_, h₁⟩ := (hBall w₁).1 hw₁
      obtain ⟨_, h₂⟩ := (hBall w₂).1 hw₂
      have hE₁ : E w₁ = nbr S w₁ \ (h₁.choose).support.toFinset := by simp only [E, dif_pos h₁]
      have hE₂ : E w₂ = nbr S w₂ \ (h₂.choose).support.toFinset := by simp only [E, dif_pos h₂]
      rw [hE₁] at ha; rw [hE₂] at hb
      simp only [Finset.mem_sdiff, List.mem_toFinset, mem_nbr] at ha hb
      obtain ⟨hp₁, hl₁⟩ := h₁.choose_spec
      obtain ⟨hp₂, hl₂⟩ := h₂.choose_spec
      have := path_unique hS ((h₁.choose).concat ha.1) ((h₂.choose).concat hb.1)
        (hp₁.concat ha.2 ha.1) (hp₂.concat hb.2 hb.1) (by simp only [Walk.length_concat]; omega)
      obtain ⟨hv, _⟩ := Walk.concat_inj this
      exact hne hv
    calc d * (Ball S v t).card = ∑ _w ∈ Ball S v t, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ Ball S v t, (E w).card := Finset.sum_le_sum h1
      _ = ((Ball S v t).biUnion E).card := (Finset.card_biUnion h3).symm
      _ ≤ (Ball S v (t + 1)).card := Finset.card_le_card h2
  have ball_sub (S : Finset (ℕ × ℕ)) (v : ℕ ⊕ ℕ) (t : ℕ) : Ball S v t ⊆ U S := by
    intro w hw; exact (mem_Ball.1 hw).1
  have ball_side {S : Finset (ℕ × ℕ)} {v w : ℕ ⊕ ℕ} {t : ℕ} (hw : w ∈ Ball S v t) :
      (w.isLeft = true ↔ (v.isLeft = true ↔ Even t)) := by
    obtain ⟨-, p, -, hl⟩ := mem_Ball.1 hw
    subst hl
    have := getVert_isLeft p p.length le_rfl
    rwa [p.getVert_length] at this
  have ball_lower2 {r p q : ℕ} {S : Finset (ℕ × ℕ)} (hS : NoCyc r S) (hr : 1 ≤ r) (v : ℕ ⊕ ℕ)
      (hv : v ∈ U S)
      (hp : ∀ w ∈ U S, w.isLeft = v.isLeft → p < (nbr S w).card)
      (hq : ∀ w ∈ U S, w.isLeft ≠ v.isLeft → q < (nbr S w).card) :
      ∀ t, t ≤ r → (p * q) ^ (t / 2) * p ^ (t % 2) ≤ (Ball S v t).card := by
    intro t
    induction t with
    | zero =>
      intro _
      have : v ∈ Ball S v 0 := mem_Ball.2 ⟨hv, Walk.nil, Walk.IsPath.nil, rfl⟩
      simpa using Finset.card_pos.mpr ⟨v, this⟩
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hdeg : ∀ w ∈ Ball S v t, p < (nbr S w).card := by
          intro w hw
          apply hp w (ball_sub S v t hw)
          have h1 := ball_side hw
          have he : Even t := ⟨k, hk⟩
          exact Bool.eq_iff_iff.mpr
            ⟨fun hw' => (h1.1 hw').2 he, fun hv' => h1.2 ⟨fun _ => he, fun _ => hv'⟩⟩
        have hg := ball_grow hS hr v t hdeg ht
        have e1 : t / 2 = k := by omega
        have e2 : t % 2 = 0 := by omega
        have e3 : (t + 1) / 2 = k := by omega
        have e4 : (t + 1) % 2 = 1 := by omega
        rw [e1, e2] at ih'
        rw [e3, e4]
        simp only [pow_zero, mul_one, pow_one] at ih' ⊢
        calc (p * q) ^ k * p = p * (p * q) ^ k := by ring
          _ ≤ p * (Ball S v t).card := Nat.mul_le_mul_left p ih'
          _ ≤ _ := hg
      · have hdeg : ∀ w ∈ Ball S v t, q < (nbr S w).card := by
          intro w hw
          apply hq w (ball_sub S v t hw)
          have h1 := ball_side hw
          have he : ¬ Even t := by rw [Nat.not_even_iff_odd]; exact ⟨k, hk⟩
          intro heq
          rw [heq] at h1
          by_cases hv' : v.isLeft = true
          · exact he ((h1.1 hv').1 hv')
          · exact hv' (h1.2 ⟨fun h => absurd h hv', fun h => absurd h he⟩)
        have hg := ball_grow hS hr v t hdeg ht
        have e1 : t / 2 = k := by omega
        have e2 : t % 2 = 1 := by omega
        have e3 : (t + 1) / 2 = k + 1 := by omega
        have e4 : (t + 1) % 2 = 0 := by omega
        rw [e1, e2] at ih'
        rw [e3, e4]
        simp only [pow_zero, mul_one, pow_one] at ih' ⊢
        calc (p * q) ^ (k + 1) = q * ((p * q) ^ k * p) := by ring
          _ ≤ q * (Ball S v t).card := Nat.mul_le_mul_left q ih'
          _ ≤ _ := hg
  have NoCyc_mono {r : ℕ} {S T : Finset (ℕ × ℕ)} (hS : NoCyc r S) (hT : T ⊆ S) : NoCyc r T :=
    fun k hk hkr x y hx hy h => hS k hk hkr x y hx hy (fun i => ⟨hT (h i).1, hT (h i).2⟩)
  have side_mem {X Y : Finset ℕ} {S : Finset (ℕ × ℕ)} (hXY : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
      {w : ℕ ⊕ ℕ} (hw : w ∈ U S) : (∃ x ∈ X, w = Sum.inl x) ∨ (∃ y ∈ Y, w = Sum.inr y) := by
    simp only [U, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact Or.inl ⟨e.1, (hXY e he).1, rfl⟩
    · exact Or.inr ⟨e.2, (hXY e he).2, rfl⟩
  have card_left_le {X Y : Finset ℕ} {S : Finset (ℕ × ℕ)} (hXY : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
      (F : Finset (ℕ ⊕ ℕ)) (hF : F ⊆ U S) (hL : ∀ w ∈ F, w.isLeft = true) :
      F.card ≤ X.card := by
    have : F ⊆ X.image Sum.inl := by
      intro w hw
      rcases side_mem hXY (hF hw) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Finset.mem_image_of_mem _ hx
      · simpa using hL _ hw
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have card_right_le {X Y : Finset ℕ} {S : Finset (ℕ × ℕ)} (hXY : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
      (F : Finset (ℕ ⊕ ℕ)) (hF : F ⊆ U S) (hL : ∀ w ∈ F, w.isLeft = false) :
      F.card ≤ Y.card := by
    have : F ⊆ Y.image Sum.inr := by
      intro w hw
      rcases side_mem hXY (hF hw) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · simpa using hL _ hw
      · exact Finset.mem_image_of_mem _ hy
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have sum_thr_le : ∑ w ∈ U S, Sum.elim (fun _ => a) (fun _ => b) w ≤
      a * X.card + b * Y.card := by
    have hsub : U S ⊆ X.image Sum.inl ∪ Y.image Sum.inr := by
      intro w hw
      rcases side_mem hXY hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    have hdisj : Disjoint (X.image Sum.inl) (Y.image (Sum.inr : ℕ → ℕ ⊕ ℕ)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨x, -, rfl⟩ := h1
      obtain ⟨y, -, h⟩ := h2
      cases h
    calc _ ≤ ∑ w ∈ X.image Sum.inl ∪ Y.image Sum.inr, Sum.elim (fun _ => a) (fun _ => b) w :=
          Finset.sum_le_sum_of_subset hsub
      _ = _ := by
        rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr_injective h)]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, smul_eq_mul]
        ring
  obtain ⟨T, hTS, ⟨e, he⟩, hdeg⟩ :=
    peel2 (Sum.elim (fun _ => a) (fun _ => b)) S (lt_of_le_of_lt sum_thr_le h)
  have hXYT : ∀ e ∈ T, e.1 ∈ X ∧ e.2 ∈ Y := fun e he => hXY e (hTS he)
  have hT : NoCyc r T := NoCyc_mono hcyc hTS
  have hvl : Sum.inl e.1 ∈ U T := by
    simp only [U, Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨e, he, rfl⟩
  have hvr : Sum.inr e.2 ∈ U T := by
    simp only [U, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨e, he, rfl⟩
  have hside : ∀ w ∈ U T, (w.isLeft = true → a < (nbr T w).card) ∧
      (w.isLeft = false → b < (nbr T w).card) := by
    intro w hw
    rcases w with x | y
    · exact ⟨fun _ => by simpa using hdeg _ hw, fun h => by simp at h⟩
    · exact ⟨fun h => by simp at h, fun _ => by simpa using hdeg _ hw⟩
  have hL := ball_lower2 hT hr (Sum.inl e.1) hvl
    (fun w hw hl => (hside w hw).1 (by simpa using hl))
    (fun w hw hl => (hside w hw).2 (by simpa using hl)) r le_rfl
  have hR := ball_lower2 hT hr (Sum.inr e.2) hvr
    (fun w hw hl => (hside w hw).2 (by simpa using hl))
    (fun w hw hl => (hside w hw).1 (by simpa using hl)) r le_rfl
  constructor
  · refine hL.trans ?_
    split_ifs with hev
    · refine card_left_le hXYT _ (ball_sub T _ r) ?_
      intro w hw
      exact (ball_side hw).2 (by simpa using hev)
    · refine card_right_le hXYT _ (ball_sub T _ r) ?_
      intro w hw
      exact Bool.eq_false_iff.mpr (fun h => hev (by simpa using (ball_side hw).1 h))
  · refine hR.trans ?_
    split_ifs with hev
    · refine card_right_le hXYT _ (ball_sub T _ r) ?_
      intro w hw
      exact Bool.eq_false_iff.mpr (fun h => by simpa [hev] using (ball_side hw).1 h)
    · refine card_left_le hXYT _ (ball_sub T _ r) ?_
      intro w hw
      exact (ball_side hw).2 (by simpa using hev)

-- Balanced consequence.
theorem moore_nat_card {r d : ℕ} {X Y : Finset ℕ} {S : Finset (ℕ × ℕ)} (hr : 1 ≤ r)
    (hXY : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
    (hcyc : ∀ k, 2 ≤ k → k ≤ r → ∀ x y : Fin k → ℕ, x.Injective → y.Injective →
      (∀ i, (x i, y i) ∈ S ∧ (x (finRotate k i), y i) ∈ S) → False)
    (hd : X.card + Y.card < d ^ r) : S.card ≤ d * (X.card + Y.card) := by
  by_contra hcon
  push Not at hcon
  have h' : d * X.card + d * Y.card < S.card := by rw [← Nat.mul_add]; exact hcon
  obtain ⟨c1, -⟩ := unbalanced_moore hr hXY hcyc h'
  have e : (d * d) ^ (r / 2) * d ^ (r % 2) = d ^ r := by
    rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e] at c1
  have h2 : (if Even r then X.card else Y.card) ≤ X.card + Y.card := by
    split_ifs <;> omega
  omega

-- One-sided consequence: threshold c on the X side, threshold 1 on the Y side.
theorem layer_bound {r c : ℕ} {X Y : Finset ℕ} {S : Finset (ℕ × ℕ)} (hr : 1 ≤ r)
    (hXY : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
    (hcyc : ∀ k, 2 ≤ k → k ≤ r → ∀ x y : Fin k → ℕ, x.Injective → y.Injective →
      (∀ i, (x i, y i) ∈ S ∧ (x (finRotate k i), y i) ∈ S) → False)
    (hc : X.card < c ^ (r / 2)) : S.card ≤ c * X.card + Y.card := by
  by_contra hcon
  push Not at hcon
  have h' : c * X.card + 1 * Y.card < S.card := by rw [one_mul]; exact hcon
  obtain ⟨c1, c2⟩ := unbalanced_moore hr hXY hcyc h'
  by_cases hev : Even r
  · rw [if_pos hev] at c1
    have e2 : r % 2 = 0 := Nat.even_iff.mp hev
    rw [e2, pow_zero, mul_one, mul_one] at c1
    omega
  · rw [if_neg hev] at c2
    rw [one_mul, one_pow, mul_one] at c2
    omega

theorem moore_girth {r : ℕ} {X Y : Finset ℕ} {S : Finset (ℕ × ℕ)} (hr : 2 ≤ r)
    (hXY : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
    (hcyc : ∀ k, 2 ≤ k → k ≤ r → ∀ x y : Fin k → ℕ, x.Injective → y.Injective →
      (∀ i, (x i, y i) ∈ S ∧ (x (finRotate k i), y i) ∈ S) → False) :
    (S.card : ℝ) ≤ 4 * ((X.card + Y.card : ℕ) : ℝ) ^ (1 + 1 / (r : ℝ)) + 4 * (X.card + Y.card) := by
  set N : ℕ := X.card + Y.card with hN
  set d : ℕ := ⌊(N : ℝ) ^ (1 / (r : ℝ))⌋₊ + 1 with hd
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hroot : (N : ℝ) ^ (1 / (r : ℝ)) < d := by
    rw [hd]; push_cast; exact Nat.lt_floor_add_one _
  have hdr : N < d ^ r := by
    have h1 : ((N : ℝ) ^ (1 / (r : ℝ))) ^ r = N := by
      rw [one_div]; exact Real.rpow_inv_natCast_pow hNnn (by omega)
    have h2 : ((N : ℝ) ^ (1 / (r : ℝ))) ^ r < (d : ℝ) ^ r :=
      pow_lt_pow_left₀ hroot (by positivity) (by omega)
    rw [h1] at h2
    exact_mod_cast h2
  have hSN : S.card ≤ d * N := moore_nat_card (r := r) (d := d) (by omega) hXY hcyc hdr
  have hSNr : (S.card : ℝ) ≤ (d : ℝ) * N := by exact_mod_cast hSN
  have hdle : (d : ℝ) ≤ (N : ℝ) ^ (1 / (r : ℝ)) + 1 := by
    rw [hd]; push_cast
    have := Nat.floor_le (Real.rpow_nonneg hNnn (1 / (r : ℝ)))
    linarith
  have hpow : (N : ℝ) ^ (1 / (r : ℝ)) * N ≤ (N : ℝ) ^ (1 + 1 / (r : ℝ)) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, mul_zero]; exact Real.rpow_nonneg le_rfl _
    · rw [Real.rpow_add (by exact_mod_cast hpos), Real.rpow_one, mul_comm]
  have hrpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ (1 + 1 / (r : ℝ)) := Real.rpow_nonneg hNnn _
  have hcastN : ((X.card : ℝ) + (Y.card : ℝ)) = (N : ℝ) := by rw [hN]; push_cast; ring
  calc (S.card : ℝ) ≤ (d : ℝ) * N := hSNr
    _ ≤ ((N : ℝ) ^ (1 / (r : ℝ)) + 1) * N := mul_le_mul_of_nonneg_right hdle hNnn
    _ = (N : ℝ) ^ (1 / (r : ℝ)) * N + N := by ring
    _ ≤ (N : ℝ) ^ (1 + 1 / (r : ℝ)) + N := by linarith
    _ ≤ 4 * (N : ℝ) ^ (1 + 1 / (r : ℝ)) + 4 * (N : ℝ) := by linarith
    _ = 4 * ((X.card + Y.card : ℕ) : ℝ) ^ (1 + 1 / (r : ℝ)) + 4 * (X.card + Y.card) := by
      rw [← hcastN]

-- ===================================================================================
-- Part E. General r: RPD passes down, the graph step, the balanced layer, the big-prime
-- layer (primes above n^((r+1)/(2r))) and the window layer.
-- ===================================================================================

theorem rpd_down {k r : ℕ} {A : Finset ℕ} (hkr : k ≤ r) (hcard : r + k ≤ A.card)
    (h : RProductsDistinct r A) : RProductsDistinct k A := by
  intro S T hSA hTA hS hT hp
  have hST : S ∪ T ⊆ A := Finset.union_subset hSA hTA
  have hU0 : r - k ≤ (A \ (S ∪ T)).card := by
    rw [Finset.card_sdiff_of_subset hST]
    have := Finset.card_union_le S T
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hU0
  have hdS : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    have := (Finset.mem_sdiff.mp (hUsub hxU)).2
    exact this (Finset.mem_union_left _ hx)
  have hdT : Disjoint T U := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    have := (Finset.mem_sdiff.mp (hUsub hxU)).2
    exact this (Finset.mem_union_right _ hx)
  have hUA : U ⊆ A := fun x hx => (Finset.mem_sdiff.mp (hUsub hx)).1
  have key : S ∪ U = T ∪ U := by
    apply h (Finset.union_subset hSA hUA) (Finset.union_subset hTA hUA)
    · rw [Finset.card_union_of_disjoint hdS]; omega
    · rw [Finset.card_union_of_disjoint hdT]; omega
    · rw [Finset.prod_union hdS, Finset.prod_union hdT, hp]
  rw [← Finset.union_sdiff_cancel_right hdS, key, Finset.union_sdiff_cancel_right hdT]

theorem rpd_image_noC2k_perm {k : ℕ} {A B : Finset ℕ} {f : ℕ → ℕ}
    (hk : 0 < k) (hA : RProductsDistinct k A) (hB : B ⊆ A) (hf : ∀ a ∈ B, f a ∣ a)
    (x y : Fin k → ℕ) (hx : x.Injective) (hy : y.Injective)
    (σ : Equiv.Perm (Fin k)) (hσ : ∀ i, σ i ≠ i)
    (h : ∀ i, (x i, y i) ∈ B.image (fun a => (a / f a, f a)) ∧
      (x (σ i), y i) ∈ B.image (fun a => (a / f a, f a))) : False := by
  classical
  choose a ha hae using fun i => Finset.mem_image.mp (h i).1
  choose b hb hbe using fun i => Finset.mem_image.mp (h i).2
  simp only [Prod.mk.injEq] at hae hbe
  have key : ∀ c ∈ B, c = c / f c * f c := fun c hc => (Nat.div_mul_cancel (hf c hc)).symm
  have haxy : ∀ i, a i = x i * y i := fun i => by
    rw [key _ (ha i), (hae i).1, (hae i).2]
  have hbxy : ∀ i, b i = x (σ i) * y i := fun i => by
    rw [key _ (hb i), (hbe i).1, (hbe i).2]
  have ainj : a.Injective := fun i j hij => hx (by rw [← (hae i).1, ← (hae j).1, hij])
  have binj : b.Injective := fun i j hij => hy (by rw [← (hbe i).2, ← (hbe j).2, hij])
  have hab : ∀ i j, a i ≠ b j := by
    intro i j hij
    have hyij : i = j := hy (by rw [← (hae i).2, ← (hbe j).2, hij])
    subst hyij
    apply hσ i
    apply hx
    rw [← (hae i).1, ← (hbe i).1, hij]
  have hS : (Finset.univ.image a) ⊆ A := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    exact hB (ha i)
  have hT : (Finset.univ.image b) ⊆ A := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    exact hB (hb i)
  have hSc : (Finset.univ.image a).card = k := by
    rw [Finset.card_image_of_injective _ ainj, Finset.card_univ, Fintype.card_fin]
  have hTc : (Finset.univ.image b).card = k := by
    rw [Finset.card_image_of_injective _ binj, Finset.card_univ, Fintype.card_fin]
  have hprod : (Finset.univ.image a).prod id = (Finset.univ.image b).prod id := by
    rw [Finset.prod_image (fun i _ j _ hij => ainj hij),
      Finset.prod_image (fun i _ j _ hij => binj hij)]
    simp only [id, haxy, hbxy, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp σ x]
  have hEq := hA hS hT hSc hTc hprod
  have hmem : a ⟨0, hk⟩ ∈ Finset.univ.image b := by
    rw [← hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
  exact hab _ _ hj.symm

-- The graph of (cofactor, label) pairs of an RPD r set has no cycle of length at most 2r.
theorem rpd_image_noCyc {r : ℕ} {B : Finset ℕ} {f : ℕ → ℕ} (hr : 2 ≤ r)
    (hcard : 2 * r ≤ B.card) (hR : RProductsDistinct r B) (hf : ∀ a ∈ B, f a ∣ a) :
    ∀ k, 2 ≤ k → k ≤ r → ∀ x y : Fin k → ℕ, x.Injective → y.Injective →
      (∀ i, (x i, y i) ∈ B.image (fun a => (a / f a, f a)) ∧
        (x (finRotate k i), y i) ∈ B.image (fun a => (a / f a, f a))) → False := by
  intro k hk hkr x y hx hy h
  have hRk : RProductsDistinct k B := rpd_down hkr (by omega) hR
  refine rpd_image_noC2k_perm (by omega) hRk subset_rfl hf x y hx hy (finRotate k) ?_ h
  intro i hi
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [finRotate_apply] at hi
  simp at hi

theorem rpd_r_balanced {r M : ℕ} {B : Finset ℕ} {f : ℕ → ℕ} (hr : 2 ≤ r)
    (hcard : 2 * r ≤ B.card) (hR : RProductsDistinct r B)
    (hf : ∀ a ∈ B, f a ∣ a ∧ f a ≤ M ∧ a / f a ≤ M) :
    (B.card : ℝ) ≤ 4 * ((2 * M + 2 : ℕ) : ℝ) ^ (1 + 1 / (r : ℝ)) + 4 * (2 * M + 2) := by
  classical
  set S := B.image (fun a => (a / f a, f a)) with hSdef
  have hinj : Set.InjOn (fun a => (a / f a, f a)) (B : Set ℕ) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rw [← Nat.div_mul_cancel (hf a ha).1, ← Nat.div_mul_cancel (hf b hb).1, hab.1, hab.2]
  have hSc : S.card = B.card := Finset.card_image_of_injOn hinj
  have hXY : ∀ e ∈ S, e.1 ∈ Finset.range (M + 1) ∧ e.2 ∈ Finset.range (M + 1) := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_range]
    exact ⟨by have := (hf a ha).2.2; omega, by have := (hf a ha).2.1; omega⟩
  have key := moore_girth hr hXY (rpd_image_noCyc hr hcard hR (fun a ha => (hf a ha).1))
  rw [hSc, Finset.card_range] at key
  have e : M + 1 + (M + 1) = 2 * M + 2 := by ring
  rw [e] at key
  have e2 : ((M : ℝ) + 1 + ((M : ℝ) + 1)) = 2 * (M : ℝ) + 2 := by ring
  simp only [Nat.cast_add, Nat.cast_one, e2] at key
  simpa using key

-- One-sided graph step: cofactors in X, labels in Y, and |X| < c^(r/2).
theorem rpd_layer {r c : ℕ} {B X Y : Finset ℕ} {f : ℕ → ℕ} (hr : 2 ≤ r)
    (hcard : 2 * r ≤ B.card) (hR : RProductsDistinct r B)
    (hf : ∀ a ∈ B, f a ∣ a ∧ a / f a ∈ X ∧ f a ∈ Y) (hc : X.card < c ^ (r / 2)) :
    B.card ≤ c * X.card + Y.card := by
  classical
  have hinj : Set.InjOn (fun a => (a / f a, f a)) (B : Set ℕ) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rw [← Nat.div_mul_cancel (hf a ha).1, ← Nat.div_mul_cancel (hf b hb).1, hab.1, hab.2]
  have hSc : (B.image (fun a => (a / f a, f a))).card = B.card :=
    Finset.card_image_of_injOn hinj
  have hXY : ∀ e ∈ B.image (fun a => (a / f a, f a)), e.1 ∈ X ∧ e.2 ∈ Y := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact ⟨(hf a ha).2.1, (hf a ha).2.2⟩
  have key := layer_bound (c := c) (by omega) hXY
    (rpd_image_noCyc hr hcard hR (fun a ha => (hf a ha).1)) hc
  rwa [hSc] at key

theorem balanced_exponent (r n : ℕ) (hr : 3 ≤ r) (hn : 1 ≤ n) :
    4*((4*Nat.sqrt n+2:ℕ):ℝ)^(1+1/(r:ℝ)) + 4*(4*Nat.sqrt n+2) ≤ 500*(n:ℝ)^(((r:ℝ)+1)/(2*r)) := by
  have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hsq : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have hs1' : (1:ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hs1
  have hm : ((4*Nat.sqrt n+2:ℕ):ℝ) ≤ 6 * Real.sqrt n := by push_cast; linarith
  have hrpos : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  set a : ℝ := 1 + 1/(r:ℝ) with ha
  have hinv : 1/(r:ℝ) ≤ 1 := by rw [div_le_one hrpos]; linarith
  have hinv0 : 0 ≤ 1/(r:ℝ) := by positivity
  have ha0 : 0 ≤ a := by linarith
  have he : ((r:ℝ)+1)/(2*r) = (1/2) * a := by rw [ha]; field_simp
  have hsqrt_rpow : Real.sqrt n ^ a = (n:ℝ)^(((r:ℝ)+1)/(2*r)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), he]
  have h1 : ((4*Nat.sqrt n+2:ℕ):ℝ)^a ≤ (6 * Real.sqrt n)^a :=
    Real.rpow_le_rpow (by positivity) hm ha0
  have h6 : (6:ℝ)^a ≤ 36 := by
    calc (6:ℝ)^a ≤ (6:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 36 := by norm_num
  have hE1 : Real.sqrt n ≤ (n:ℝ)^(((r:ℝ)+1)/(2*r)) := by
    rw [← hsqrt_rpow]
    have : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn'
    calc Real.sqrt n = Real.sqrt n ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.sqrt n ^ a := Real.rpow_le_rpow_of_exponent_le this (by linarith)
  have hE0 : 0 ≤ (n:ℝ)^(((r:ℝ)+1)/(2*r)) := by positivity
  rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), hsqrt_rpow] at h1
  have h2 : (6:ℝ)^a * (n:ℝ)^(((r:ℝ)+1)/(2*r)) ≤ 36 * (n:ℝ)^(((r:ℝ)+1)/(2*r)) :=
    mul_le_mul_of_nonneg_right h6 hE0
  have h3 : ((4*Nat.sqrt n+2 : ℕ) : ℝ) = 4*(Nat.sqrt n:ℝ)+2 := by push_cast; ring
  have h4 : (4*(Nat.sqrt n:ℝ)+2) ≤ 6 * (n:ℝ)^(((r:ℝ)+1)/(2*r)) := by linarith
  have h5 : ((4*Nat.sqrt n+2:ℕ):ℝ)^a ≤ 36 * (n:ℝ)^(((r:ℝ)+1)/(2*r)) := le_trans h1 h2
  push_cast at h5 ⊢
  linarith

lemma rpow_frac (n k r : ℕ) :
    (n : ℝ) ^ ((k : ℝ) / (2 * r)) = ((n : ℝ) ^ ((1 : ℝ) / (2 * r))) ^ k := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  congr 1; ring

-- With P = n^(1/(2r)): n^((r+1)/(2r)) = P^(r+1), n^((r-1)/(2r)) = P^(r-1), n = P^(2r).
lemma exps (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ P : ℝ, 1 ≤ P ∧ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) = P ^ (r + 1) ∧
      (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) = P ^ (r - 1) ∧ (n : ℝ) = P ^ (2 * r) := by
  have hr0 : (2 * (r : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : r ≠ 0))
  refine ⟨(n : ℝ) ^ ((1 : ℝ) / (2 * r)),
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity), ?_, ?_, ?_⟩
  · rw [← rpow_frac]; congr 1; push_cast; ring
  · rw [← rpow_frac, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  · rw [← rpow_frac]; push_cast
    rw [div_self hr0, Real.rpow_one]

lemma layer_arith (r : ℕ) (hr : 2 ≤ r) (P : ℝ) (hP : 1 ≤ P) :
    ∃ c : ℕ, ⌊2 * P ^ (r - 1)⌋₊ < c ^ (r / 2) ∧
      (c : ℝ) * (2 * P ^ (r - 1)) ≤ 8 * P ^ (r + 1) := by
  have hP0 : 0 < P := by linarith
  have h5 : 0 < P ^ (r - 1) := by positivity
  refine ⟨⌈2 * P ^ 2⌉₊ + 1, ?_, ?_⟩
  · have hc2 : 2 * P ^ 2 < ((⌈2 * P ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil (2 * P ^ 2)
      linarith
    have h1 : (2 * P ^ 2) ^ (r / 2) < ((⌈2 * P ^ 2⌉₊ + 1 : ℕ) : ℝ) ^ (r / 2) :=
      pow_lt_pow_left₀ hc2 (by positivity) (by omega)
    have h2 : (2 * P ^ 2) ^ (r / 2) = 2 ^ (r / 2) * P ^ (2 * (r / 2)) := by
      rw [mul_pow, pow_mul]
    have h3 : (2 : ℝ) ≤ 2 ^ (r / 2) := le_self_pow₀ (by norm_num) (by omega)
    have h4 : P ^ (r - 1) ≤ P ^ (2 * (r / 2)) := pow_le_pow_right₀ hP (by omega)
    have h56 : 2 * P ^ (r - 1) ≤ 2 ^ (r / 2) * P ^ (2 * (r / 2)) :=
      mul_le_mul h3 h4 h5.le (by positivity)
    have h6 : 2 * P ^ (r - 1) < ((⌈2 * P ^ 2⌉₊ + 1 : ℕ) : ℝ) ^ (r / 2) := by
      rw [h2] at h1; linarith
    have h7 : ((⌊2 * P ^ (r - 1)⌋₊ : ℕ) : ℝ) ≤ 2 * P ^ (r - 1) := Nat.floor_le (by positivity)
    exact_mod_cast lt_of_le_of_lt h7 h6
  · have hc1 : ((⌈2 * P ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ 4 * P ^ 2 := by
      push_cast
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * P ^ 2 by positivity)
      have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
      linarith
    have hsplit : P ^ (r + 1) = P ^ (r - 1) * P ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [hsplit]
    have := mul_le_mul_of_nonneg_right hc1 h5.le
    nlinarith [this]

-- Big-prime layer: elements with a prime factor above y = n^((r+1)/(2r)).
open Classical in
theorem bigprime_layer (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : 1 ≤ n) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) (hR : RProductsDistinct r A) :
    ((A.filter fun a => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧
        (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) < p).card : ℝ) ≤
      (Nat.primeCounting n : ℝ) + (2 * r + 8) * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  obtain ⟨P, hP1, eY, -, eN⟩ := exps r n hr hn
  have hP0 : 0 < P := by linarith
  have hW0 : 0 < P ^ (r - 1) := by positivity
  obtain ⟨c, hc1, hc2⟩ := layer_arith r hr P hP1
  rw [← eY] at hc2
  have hsplitN : (n : ℝ) = P ^ (r - 1) * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
    rw [eY, ← pow_add]
    have e : r - 1 + (r + 1) = 2 * r := by omega
    rw [e]; exact eN
  have hy1 : 1 ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by rw [eY]; exact one_le_pow₀ hP1
  generalize (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) = y at hc2 hsplitN hy1 ⊢
  have hy0 : 0 < y := by linarith
  have hBA : A.filter (fun a => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ y < p) ⊆ A := Finset.filter_subset _ _
  have hπ0 : (0 : ℝ) ≤ Nat.primeCounting n := Nat.cast_nonneg _
  have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h2ry : 2 * (r : ℝ) * 1 ≤ 2 * r * y := mul_le_mul_of_nonneg_left hy1 (by positivity)
  by_cases hsmall : (A.filter (fun a => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ y < p)).card < 2 * r
  · have : (((A.filter (fun a => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ y < p)).card : ℕ) : ℝ) ≤ 2 * r := by
      exact_mod_cast hsmall.le
    linarith
  push Not at hsmall
  have hex : ∀ a ∈ A.filter (fun a => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ y < p),
      ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ y < (p : ℝ) := fun a ha => (Finset.mem_filter.1 ha).2
  choose! f hf using hex
  have hXc : (Finset.Icc 1 ⌊2 * P ^ (r - 1)⌋₊).card = ⌊2 * P ^ (r - 1)⌋₊ := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have key := rpd_layer (c := c) (X := Finset.Icc 1 ⌊2 * P ^ (r - 1)⌋₊)
    (Y := (Finset.Ioc 0 n).filter Nat.Prime) (f := f) hr hsmall (rpd_sub hBA hR) (by
      intro a ha
      obtain ⟨hp, hd, hpy⟩ := hf a ha
      have haA := Finset.mem_Icc.mp (hA (hBA ha))
      have hqd : a / f a * f a = a := Nat.div_mul_cancel hd
      have hq1 : 1 ≤ a / f a := by
        rcases Nat.eq_zero_or_pos (a / f a) with h0 | h0
        · rw [h0, zero_mul] at hqd; omega
        · exact h0
      refine ⟨hd, Finset.mem_Icc.mpr ⟨hq1, ?_⟩, ?_⟩
      · apply Nat.le_floor
        have h' : ((a / f a : ℕ) : ℝ) * (f a : ℝ) ≤ n := by exact_mod_cast (hqd.le.trans haA.2)
        have hq0 : (0 : ℝ) ≤ ((a / f a : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [hsplitN] at h'
        by_contra hlt
        push Not at hlt
        have : P ^ (r - 1) * y < ((a / f a : ℕ) : ℝ) * (f a : ℝ) :=
          mul_lt_mul (by linarith) hpy.le hy0 hq0
        linarith
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hp.pos, (Nat.le_of_dvd (by omega) hd).trans haA.2⟩, hp⟩)
    (by rw [hXc]; exact hc1)
  rw [hXc] at key
  have hX : ((⌊2 * P ^ (r - 1)⌋₊ : ℕ) : ℝ) ≤ 2 * P ^ (r - 1) := Nat.floor_le (by positivity)
  have hY' : ((((Finset.Ioc 0 n).filter Nat.Prime).card : ℕ) : ℝ) ≤ Nat.primeCounting n := by
    have : ((Finset.Ioc 0 n).filter Nat.Prime).card ≤ Nat.primeCounting n :=
      (card_primes_Ioc_le 0 n).trans (Nat.sub_le _ _)
    exact_mod_cast this
  have key' : (((A.filter (fun a => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ y < p)).card : ℕ) : ℝ) ≤
      (c : ℝ) * ((⌊2 * P ^ (r - 1)⌋₊ : ℕ) : ℝ) +
        ((((Finset.Ioc 0 n).filter Nat.Prime).card : ℕ) : ℝ) := by exact_mod_cast key
  have hcX : (c : ℝ) * ((⌊2 * P ^ (r - 1)⌋₊ : ℕ) : ℝ) ≤ (c : ℝ) * (2 * P ^ (r - 1)) :=
    mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg c)
  linarith

-- Window layer: elements with a divisor d <= 2 n^((r-1)/(2r)) and a/d <= 2 n^((r+1)/(2r)).
theorem win_layer (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : 1 ≤ n) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) (hR : RProductsDistinct r A)
    (hW : ∀ a ∈ A, ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
      ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) :
    (A.card : ℝ) ≤ (2 * r + 10) * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  obtain ⟨P, hP1, eY, eW, -⟩ := exps r n hr hn
  have hP0 : 0 < P := by linarith
  obtain ⟨c, hc1, hc2⟩ := layer_arith r hr P hP1
  rw [← eY] at hc2
  have hy1 : 1 ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by rw [eY]; exact one_le_pow₀ hP1
  rw [eW] at hW
  generalize (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) = y at hc2 hy1 hW ⊢
  have hy0 : 0 < y := by linarith
  have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h2ry : 2 * (r : ℝ) * 1 ≤ 2 * r * y := mul_le_mul_of_nonneg_left hy1 (by positivity)
  by_cases hsmall : A.card < 2 * r
  · have : (A.card : ℝ) ≤ 2 * r := by exact_mod_cast hsmall.le
    linarith
  push Not at hsmall
  choose! d hd using hW
  have hXc : (Finset.Icc 1 ⌊2 * P ^ (r - 1)⌋₊).card = ⌊2 * P ^ (r - 1)⌋₊ := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hYc : (Finset.Icc 1 ⌊2 * y⌋₊).card = ⌊2 * y⌋₊ := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have key := rpd_layer (c := c) (X := Finset.Icc 1 ⌊2 * P ^ (r - 1)⌋₊)
    (Y := Finset.Icc 1 ⌊2 * y⌋₊) (f := fun a => a / d a) hr hsmall hR (by
      intro a ha
      obtain ⟨h1, h2, h3⟩ := hd a ha
      have haA := Finset.mem_Icc.mp (hA ha)
      have hd0 : 0 < d a := Nat.pos_of_dvd_of_pos h1 (by omega)
      have hda : d a ≤ a := Nat.le_of_dvd (by omega) h1
      have hq : 0 < a / d a := Nat.div_pos hda hd0
      have hdd : a / (a / d a) = d a := Nat.div_div_self h1 (by omega)
      refine ⟨Nat.div_dvd_of_dvd h1, ?_, ?_⟩
      · show a / (a / d a) ∈ _
        rw [hdd]
        exact Finset.mem_Icc.mpr ⟨hd0, Nat.le_floor h2⟩
      · exact Finset.mem_Icc.mpr ⟨hq, Nat.le_floor h3⟩)
    (by rw [hXc]; exact hc1)
  rw [hXc, hYc] at key
  have hX : ((⌊2 * P ^ (r - 1)⌋₊ : ℕ) : ℝ) ≤ 2 * P ^ (r - 1) := Nat.floor_le (by positivity)
  have hY : ((⌊2 * y⌋₊ : ℕ) : ℝ) ≤ 2 * y := Nat.floor_le (by positivity)
  have key' : (A.card : ℝ) ≤ (c : ℝ) * ((⌊2 * P ^ (r - 1)⌋₊ : ℕ) : ℝ) + ((⌊2 * y⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast key
  have hcX : (c : ℝ) * ((⌊2 * P ^ (r - 1)⌋₊ : ℕ) : ℝ) ≤ (c : ℝ) * (2 * P ^ (r - 1)) :=
    mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg c)
  linarith

-- ===================================================================================
-- Part F. The residual class: monotonicity in n, the dyadic descent to the top block,
-- and the final reduction.
-- ===================================================================================

lemma half_rpow_le (β : ℝ) (hβ : 1 / 2 ≤ β) (n : ℕ) :
    ((n / 2 : ℕ) : ℝ) ^ β ≤ (3 / 4) * (n : ℝ) ^ β := by
  have hβ0 : 0 ≤ β := by linarith
  have h1 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have h0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : ((n / 2 : ℕ) : ℝ) ^ β ≤ ((n : ℝ) / 2) ^ β := Real.rpow_le_rpow h0 h1 hβ0
  rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num)] at h2
  have hx : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith
  have h3' : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h4 : (n : ℝ) ^ β / (2 : ℝ) ^ β ≤ (3 / 4) * (n : ℝ) ^ β := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans h3') hn]
  linarith

-- Monotonicity of the residual predicate in n (for a <= m <= n).
lemma resP_mono (r : ℕ) (hr : 2 ≤ r) {m n a : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hmn : m ≤ n)
    (h : (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) :
    (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (m : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (m : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt m ∧ a / f ≤ 2 * Nat.sqrt m := by
  obtain ⟨hp, hw, hb⟩ := h
  have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h2r : (0 : ℝ) < 2 * r := mul_pos two_pos hrpos
  have hα : (0 : ℝ) ≤ ((r : ℝ) - 1) / (2 * r) := div_nonneg (by linarith) h2r.le
  have hβ : (0 : ℝ) ≤ ((r : ℝ) + 1) / (2 * r) := div_nonneg (by linarith) h2r.le
  have hαm : (m : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ≤ (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) :=
    Real.rpow_le_rpow hm0 hm hα
  have hβm : (m : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) :=
    Real.rpow_le_rpow hm0 hm hβ
  refine ⟨?_, fun h' => hw ?_, fun h' => hb ?_⟩
  · intro p hpp hpa
    by_contra hlt
    push Not at hlt
    apply hw
    obtain ⟨d, rfl⟩ := hpa
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0; simp at ha
      · exact h0
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h23 : (0 : ℝ) < (m : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := Real.rpow_pos_of_pos hmpos _
    have hsplit : (m : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) * (m : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) = m := by
      rw [← Real.rpow_add hmpos]
      have e : ((r : ℝ) - 1) / (2 * r) + ((r : ℝ) + 1) / (2 * r) = 1 := by
        rw [← add_div, div_eq_one_iff_eq h2r.ne']; ring
      rw [e, Real.rpow_one]
    have hpd : ((p * d : ℕ) : ℝ) ≤ m := by exact_mod_cast ham
    push_cast at hpd
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have key : (d : ℝ) * (m : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) <
        (m : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) * (m : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
      rw [hsplit]
      calc (d : ℝ) * (m : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) < d * p := by
            exact mul_lt_mul_of_pos_left hlt (by linarith)
        _ = p * d := by ring
        _ ≤ m := hpd
    have hdm : (d : ℝ) < (m : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) :=
      lt_of_mul_lt_mul_right key h23.le
    have hn13 : (0 : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hn23 : (0 : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine ⟨d, Dvd.intro_left p rfl, by linarith, ?_⟩
    rw [Nat.mul_div_cancel _ hd0]
    linarith [hp p hpp (Dvd.intro d rfl)]
  · obtain ⟨d, hd, h1, h2⟩ := h'
    exact ⟨d, hd, by linarith, by linarith⟩
  · obtain ⟨f, hf, h1, h2⟩ := h'
    have := Nat.sqrt_le_sqrt hmn
    exact ⟨f, hf, by omega, by omega⟩

-- Dyadic descent (for an arbitrary predicate R that is monotone in the above sense):
-- a bound on the top dyadic block gives a bound on the whole class.
open Classical in
lemma dyadic_descent (r : ℕ) (β : ℝ)
    (hhalf : ∀ n : ℕ, ((n / 2 : ℕ) : ℝ) ^ β ≤ (3 / 4) * (n : ℝ) ^ β)
    (R : ℕ → ℕ → Prop)
    (hmono : ∀ m n a : ℕ, 1 ≤ a → a ≤ m → m ≤ n → R n a → R m a)
    (C : ℝ) (hC : 0 < C) (N0 : ℕ)
    (htop : ∀ n, N0 ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → RProductsDistinct r A →
      (((A.filter (R n)).filter (fun a => n / 2 < a)).card : ℝ) ≤ C * (n : ℝ) ^ β) :
    ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → RProductsDistinct r A →
      ((A.filter (R n)).card : ℝ) ≤ 4 * C * (n : ℝ) ^ β + N0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hR
  have hn23 : (0 : ℝ) ≤ (n : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCE : 0 ≤ 4 * C * (n : ℝ) ^ β := by positivity
  by_cases hN : N0 ≤ n
  · have hn1 : 1 ≤ n ∨ n = 0 := by omega
    rcases hn1 with hn1 | hn0
    · have hsplit : (A.filter (R n)).card ≤ ((A.filter (R n)).filter (fun a => n / 2 < a)).card +
          ((A.filter (R n)).filter (fun a => ¬ n / 2 < a)).card := by
        calc (A.filter (R n)).card = ((A.filter (R n)).filter (fun a => n / 2 < a) ∪
              (A.filter (R n)).filter (fun a => ¬ n / 2 < a)).card := by
                congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          _ ≤ _ := Finset.card_union_le _ _
      have hlowsub : (A.filter (R n)).filter (fun a => ¬ n / 2 < a) ⊆
          (A.filter (fun a => a ≤ n / 2)).filter (R (n / 2)) := by
        intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        obtain ⟨⟨haA, hRa⟩, hle⟩ := ha
        have h1 := (Finset.mem_Icc.mp (hA haA)).1
        push Not at hle
        exact ⟨⟨haA, hle⟩, hmono (n / 2) n a h1 hle (Nat.div_le_self n 2) hRa⟩
      have hlow := Finset.card_le_card hlowsub
      have hsubA : A.filter (fun a => a ≤ n / 2) ⊆ Finset.Icc 1 (n / 2) := by
        intro a ha
        simp only [Finset.mem_filter] at ha
        have := Finset.mem_Icc.mp (hA ha.1)
        exact Finset.mem_Icc.mpr ⟨this.1, ha.2⟩
      have hih := ih (n / 2) (by omega) _ hsubA (rpd_sub (Finset.filter_subset _ _) hR)
      have htopn := htop n hN A hA hR
      have hh := mul_le_mul_of_nonneg_left (hhalf n) (by positivity : (0 : ℝ) ≤ 4 * C)
      have hcast : ((A.filter (R n)).card : ℝ) ≤
          (((A.filter (R n)).filter (fun a => n / 2 < a)).card : ℝ) +
          (((A.filter (R n)).filter (fun a => ¬ n / 2 < a)).card : ℝ) := by
        exact_mod_cast hsplit
      have hlowR : (((A.filter (R n)).filter (fun a => ¬ n / 2 < a)).card : ℝ) ≤
          (((A.filter (fun a => a ≤ n / 2)).filter (R (n / 2))).card : ℝ) := by
        exact_mod_cast hlow
      linarith
    · subst hn0
      have : A.filter (R 0) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        have := hA (Finset.filter_subset _ _ ha)
        simp at this
      rw [this, Finset.card_empty]
      have hN0nn : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
      simp only [Nat.cast_zero] at hCE ⊢
      linarith
  · push Not at hN
    have h1 : (A.filter (R n)).card ≤ n := by
      calc (A.filter (R n)).card ≤ A.card := Finset.card_filter_le _ _
        _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hA
        _ = n := by simp
    have h2 : ((A.filter (R n)).card : ℝ) ≤ N0 := by
      exact_mod_cast (by omega : (A.filter (R n)).card ≤ N0)
    linarith

-- ===================================================================================
-- Part G. The semiprime part of the r = 3 residual (proved by @MBimrose; self-contained, with
-- all auxiliary definitions written out in place): an RPD3 set of products p q with primes 2 n^(1/3) < p < q has O(n^(2/3)) elements.
-- ===================================================================================

namespace NL2N

lemma mem_img {B : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ a ∈ B, f a ∣ a) {p q : ℕ}
    (h : (p, q) ∈ B.image fun a => (a / f a, f a)) : p * q ∈ B := by
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rwa [Nat.div_mul_cancel (hf a ha)]

lemma img_inj {B : Finset ℕ} {f : ℕ → ℕ} {p q p' q' : ℕ}
    (h : (p, q) ∈ B.image fun a => (a / f a, f a))
    (h' : (p', q') ∈ B.image fun a => (a / f a, f a)) (hf : ∀ a ∈ B, f a ∣ a)
    (he : p * q = p' * q') : p = p' ∧ q = q' := by
  obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp h
  obtain ⟨b, hb, heb⟩ := Finset.mem_image.mp h'
  simp only [Prod.mk.injEq] at hea heb
  obtain ⟨rfl, rfl⟩ := hea
  obtain ⟨rfl, rfl⟩ := heb
  rw [Nat.div_mul_cancel (hf a ha), Nat.div_mul_cancel (hf b hb)] at he
  subst he; exact ⟨rfl, rfl⟩

-- Triple version of RPD3.
lemma triple {B : Finset ℕ} (h : RProductsDistinct 3 B) {x y z u v w : ℕ}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hp : x * y * z = u * v * w) (hxn : x ≠ u ∧ x ≠ v ∧ x ≠ w) : False := by
  have := h (S := {x, y, z}) (T := {u, v, w})
    (by simp [Finset.insert_subset_iff, hx, hy, hz])
    (by simp [Finset.insert_subset_iff, hu, hv, hw])
    (by rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_pair hyz])
    (by rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_pair hvw])
    (by
      rw [Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz,
        Finset.prod_insert (by simp [huv, huw]), Finset.prod_pair hvw]
      simpa [mul_assoc] using hp)
  have hx' : x ∈ ({u, v, w} : Finset ℕ) := this ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with h1 | h1 | h1
  · exact hxn.1 h1
  · exact hxn.2.1 h1
  · exact hxn.2.2 h1

theorem noC46_of_rpd3 {B : Finset ℕ} {f : ℕ → ℕ} (h : RProductsDistinct 3 B)
    (hB : 6 ≤ B.card) (hf : ∀ a ∈ B, f a ∣ a) :
    (∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂, q₁) ∈ (B.image fun a => (a / f a, f a)) →
      (p₁, q₂) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂, q₂) ∈ (B.image fun a => (a / f a, f a)) → p₁ = p₂ ∨ q₁ = q₂) ∧
    (∀ p₁ q₁ p₂ q₂ p₂' q₁' : ℕ, (p₁, q₁) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂, q₁) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂, q₂) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂', q₂) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂', q₁') ∈ (B.image fun a => (a / f a, f a)) →
      p₁ ≠ p₂ → q₁ ≠ q₂ → p₂ ≠ p₂' → q₁ ≠ q₁' →
      (p₁, q₁') ∉ (B.image fun a => (a / f a, f a))) := by
  have hc4 : ∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂, q₁) ∈ (B.image fun a => (a / f a, f a)) →
      (p₁, q₂) ∈ (B.image fun a => (a / f a, f a)) →
      (p₂, q₂) ∈ (B.image fun a => (a / f a, f a)) → p₁ = p₂ ∨ q₁ = q₂ := by
    intro p₁ p₂ q₁ q₂ h11 h21 h12 h22
    by_contra hne
    push_neg at hne
    obtain ⟨hp, hq⟩ := hne
    -- pick a spare element
    obtain ⟨c, hc, hcn⟩ : ∃ c ∈ B, c ∉ ({p₁ * q₁, p₂ * q₂, p₂ * q₁, p₁ * q₂} : Finset ℕ) := by
      by_contra hcon
      push_neg at hcon
      have := Finset.card_le_card (s := B) hcon
      have := Finset.card_le_four (a := p₁ * q₁) (b := p₂ * q₂) (c := p₂ * q₁) (d := p₁ * q₂)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcn
    obtain ⟨c1, c2, c3, c4⟩ := hcn
    have n1 : p₁ * q₁ ≠ p₂ * q₂ := fun e => hp (img_inj h11 h22 hf e).1
    have n2 : p₂ * q₁ ≠ p₁ * q₂ := fun e => hp (img_inj h21 h12 hf e).1.symm
    have n3 : p₁ * q₁ ≠ p₂ * q₁ := fun e => hp (img_inj h11 h21 hf e).1
    have n4 : p₁ * q₁ ≠ p₁ * q₂ := fun e => hq (img_inj h11 h12 hf e).2
    exact triple h (mem_img hf h11) (mem_img hf h22) hc (mem_img hf h21) (mem_img hf h12) hc
      n1 (Ne.symm c1) (Ne.symm c2) n2 (Ne.symm c3) (Ne.symm c4) (by ring)
      ⟨n3, n4, Ne.symm c1⟩
  refine ⟨hc4, ?_⟩
  intro p₁ q₁ p₂ q₂ p₂' q₁' e1 e2 e3 e4 e5 hp12 hq12 hp22 hq11 e6
  by_cases hdeg : p₁ = p₂' ∧ q₁' = q₂
  · obtain ⟨rfl, rfl⟩ := hdeg
    rcases hc4 p₁ p₂ q₁ q₁' e1 e2 e6 e3 with h' | h'
    · exact hp12 h'
    · exact hq12 h'
  · have m1 : p₁ * q₁ ≠ p₂ * q₂ := fun e => hp12 (img_inj e1 e3 hf e).1
    have m2 : p₁ * q₁ ≠ p₂' * q₁' := fun e => hq11 (img_inj e1 e5 hf e).2
    have m3 : p₂ * q₂ ≠ p₂' * q₁' := fun e => hp22 (img_inj e3 e5 hf e).1
    have m4 : p₂ * q₁ ≠ p₂' * q₂ := fun e => hp22 (img_inj e2 e4 hf e).1
    have m5 : p₂ * q₁ ≠ p₁ * q₁' := fun e => hp12 (img_inj e2 e6 hf e).1.symm
    have m6 : p₂' * q₂ ≠ p₁ * q₁' := fun e => by
      have := img_inj e4 e6 hf e
      exact hdeg ⟨this.1.symm, this.2.symm⟩
    have k1 : p₁ * q₁ ≠ p₂ * q₁ := fun e => hp12 (img_inj e1 e2 hf e).1
    have k2 : p₁ * q₁ ≠ p₂' * q₂ := fun e => hq12 (img_inj e1 e4 hf e).2
    have k3 : p₁ * q₁ ≠ p₁ * q₁' := fun e => hq11 (img_inj e1 e6 hf e).2
    exact triple h (mem_img hf e1) (mem_img hf e3) (mem_img hf e5) (mem_img hf e2)
      (mem_img hf e4) (mem_img hf e6) m1 m2 m3 m4 m5 m6 (by ring) ⟨k1, k2, k3⟩

end NL2N

namespace NL3G

open Finset

-- Splitting off the edge e₂ from the edges sharing its second coordinate.
theorem filter_snd_split {S : Finset (ℕ × ℕ)} {e₂ : ℕ × ℕ} (he₂ : e₂ ∈ S) :
    S.filter (fun e => e.2 = e₂.2) = insert e₂ (S.filter (fun e => e.2 = e₂.2 ∧ e.1 ≠ e₂.1)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨heS, he2⟩
    by_cases h : e.1 = e₂.1
    · left; exact Prod.ext h he2
    · right; exact ⟨heS, he2, h⟩
  · rintro (rfl | ⟨heS, he2, _⟩)
    · exact ⟨he₂, rfl⟩
    · exact ⟨heS, he2⟩

-- Splitting off the edge e₂ from the edges sharing its first coordinate.
theorem filter_fst_split {S : Finset (ℕ × ℕ)} {e₂ : ℕ × ℕ} (he₂ : e₂ ∈ S) :
    S.filter (fun e => e.1 = e₂.1) = insert e₂ (S.filter (fun e => e.1 = e₂.1 ∧ e.2 ≠ e₂.2)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨heS, he1⟩
    by_cases h : e.2 = e₂.2
    · left; exact Prod.ext he1 h
    · right; exact ⟨heS, he1, h⟩
  · rintro (rfl | ⟨heS, he1, _⟩)
    · exact ⟨he₂, rfl⟩
    · exact ⟨heS, he1⟩

theorem degQ_sub_one {S : Finset (ℕ × ℕ)} {e₂ : ℕ × ℕ} (he₂ : e₂ ∈ S) :
    (S.filter (fun e => e.2 = e₂.2 ∧ e.1 ≠ e₂.1)).card =
      (S.filter (fun ε => ε.2 = e₂.2)).card - 1 := by
  have hnot : e₂ ∉ S.filter (fun e => e.2 = e₂.2 ∧ e.1 ≠ e₂.1) := by
    simp only [Finset.mem_filter]
    rintro ⟨-, -, h⟩
    exact h rfl
  have h := filter_snd_split he₂
  have hc : (S.filter (fun e => e.2 = e₂.2)).card
      = (S.filter (fun e => e.2 = e₂.2 ∧ e.1 ≠ e₂.1)).card + 1 := by
    rw [h, Finset.card_insert_of_notMem hnot]
  omega

theorem degP_sub_one {S : Finset (ℕ × ℕ)} {e₂ : ℕ × ℕ} (he₂ : e₂ ∈ S) :
    (S.filter (fun e => e.1 = e₂.1 ∧ e.2 ≠ e₂.2)).card =
      (S.filter (fun ε => ε.1 = e₂.1)).card - 1 := by
  have hnot : e₂ ∉ S.filter (fun e => e.1 = e₂.1 ∧ e.2 ≠ e₂.2) := by
    simp only [Finset.mem_filter]
    rintro ⟨-, -, h⟩
    exact h rfl
  have h := filter_fst_split he₂
  have hc : (S.filter (fun e => e.1 = e₂.1)).card
      = (S.filter (fun e => e.1 = e₂.1 ∧ e.2 ≠ e₂.2)).card + 1 := by
    rw [h, Finset.card_insert_of_notMem hnot]
  omega

-- Two 3-edge paths with the same endpoints are equal: otherwise they close up into a
-- 4-cycle or a 6-cycle.
theorem path_inj {S : Finset (ℕ × ℕ)}
    (hc4 : ∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₁, q₂) ∈ S → (p₂, q₂) ∈ S →
      p₁ = p₂ ∨ q₁ = q₂)
    (hc6 : ∀ p₁ q₁ p₂ q₂ p₂' q₁' : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₂, q₂) ∈ S →
      (p₂', q₂) ∈ S → (p₂', q₁') ∈ S →
      p₁ ≠ p₂ → q₁ ≠ q₂ → p₂ ≠ p₂' → q₁ ≠ q₁' → (p₁, q₁') ∉ S)
    {a₁ b₁ a₂ b₃ c₂ d₁ : ℕ}
    (h1 : (a₁, b₁) ∈ S) (h2 : (a₂, b₁) ∈ S) (h3 : (a₂, b₃) ∈ S)
    (h4 : (a₁, d₁) ∈ S) (h5 : (c₂, d₁) ∈ S) (h6 : (c₂, b₃) ∈ S)
    (ha1 : a₁ ≠ a₂) (hb13 : b₁ ≠ b₃) (hd13 : d₁ ≠ b₃) :
    a₂ = c₂ ∧ b₁ = d₁ := by
  by_cases hbd : b₁ = d₁
  · subst hbd
    by_cases hac : a₂ = c₂
    · exact ⟨hac, rfl⟩
    · rcases hc4 a₂ c₂ b₁ b₃ h2 h5 h3 h6 with h | h
      · exact absurd h hac
      · exact absurd h hb13
  · by_cases hac : a₂ = c₂
    · rcases hc4 a₁ a₂ b₁ d₁ h1 h2 h4 (hac.symm ▸ h5) with h | h
      · exact absurd h ha1
      · exact absurd h hbd
    · exact absurd h4 (hc6 a₁ b₁ a₂ b₃ c₂ d₁ h1 h2 h3 h6 h5 ha1 hb13 hac hbd)

-- 3-path count: in a graph with no 4-cycle and no 6-cycle the number of 3-edge paths,
-- weighted by the degrees at both ends, is at most the product of the side sizes.
theorem path_count_le (S : Finset (ℕ × ℕ))
    (hc4 : ∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₁, q₂) ∈ S → (p₂, q₂) ∈ S →
      p₁ = p₂ ∨ q₁ = q₂)
    (hc6 : ∀ p₁ q₁ p₂ q₂ p₂' q₁' : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₂, q₂) ∈ S →
      (p₂', q₂) ∈ S → (p₂', q₁') ∈ S →
      p₁ ≠ p₂ → q₁ ≠ q₂ → p₂ ≠ p₂' → q₁ ≠ q₁' → (p₁, q₁') ∉ S) :
    ∑ e ∈ S, ((S.filter (fun ε => ε.1 = e.1)).card - 1) *
        ((S.filter (fun ε => ε.2 = e.2)).card - 1)
      ≤ (S.image (·.1)).card * (S.image (·.2)).card := by
  classical
  -- 3-edge paths (p₁,q₁)-(p₂,q₁)-(p₂,q₂), indexed by the middle edge
  set PATH : Finset (Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    S.sigma (fun e₂ => (S.filter (fun e₁ => e₁.2 = e₂.2 ∧ e₁.1 ≠ e₂.1)).sigma
      (fun _ => S.filter (fun e₃ => e₃.1 = e₂.1 ∧ e₃.2 ≠ e₂.2))) with hPATH
  have hcard : PATH.card = ∑ e ∈ S, ((S.filter (fun ε => ε.2 = e.2)).card - 1) *
      ((S.filter (fun ε => ε.1 = e.1)).card - 1) := by
    rw [hPATH, Finset.card_sigma]
    refine Finset.sum_congr rfl fun e₂ he₂ => ?_
    rw [Finset.card_sigma]
    have hfib : ∀ e₁ ∈ S.filter (fun e₁ => e₁.2 = e₂.2 ∧ e₁.1 ≠ e₂.1),
        (S.filter (fun e₃ => e₃.1 = e₂.1 ∧ e₃.2 ≠ e₂.2)).card =
          (S.filter (fun ε => ε.1 = e₂.1)).card - 1 :=
      fun e₁ _ => degP_sub_one he₂
    calc ∑ e₁ ∈ S.filter (fun e₁ => e₁.2 = e₂.2 ∧ e₁.1 ≠ e₂.1),
          (S.filter (fun e₃ => e₃.1 = e₂.1 ∧ e₃.2 ≠ e₂.2)).card
        = ∑ _e₁ ∈ S.filter (fun e₁ => e₁.2 = e₂.2 ∧ e₁.1 ≠ e₂.1),
            ((S.filter (fun ε => ε.1 = e₂.1)).card - 1) :=
          Finset.sum_congr rfl hfib
      _ = (S.filter (fun e₁ => e₁.2 = e₂.2 ∧ e₁.1 ≠ e₂.1)).card *
            ((S.filter (fun ε => ε.1 = e₂.1)).card - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ((S.filter (fun ε => ε.2 = e₂.2)).card - 1) *
            ((S.filter (fun ε => ε.1 = e₂.1)).card - 1) := by rw [degQ_sub_one he₂]
  -- the endpoint map
  have hmaps : Set.MapsTo (fun z : (Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ) => (z.2.1.1, z.2.2.2))
      ↑PATH ↑((S.image (·.1)) ×ˢ (S.image (·.2))) := by
    rintro ⟨e₂, e₁, e₃⟩ hz
    rw [Finset.mem_coe, hPATH] at hz
    obtain ⟨-, hz⟩ := Finset.mem_sigma.1 hz
    obtain ⟨he₁fil, he₃fil⟩ := Finset.mem_sigma.1 hz
    obtain ⟨he₁S, -⟩ := Finset.mem_filter.1 he₁fil
    obtain ⟨he₃S, -⟩ := Finset.mem_filter.1 he₃fil
    exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨e₁, he₁S, rfl⟩,
      Finset.mem_image.2 ⟨e₃, he₃S, rfl⟩⟩
  have hinjOn : Set.InjOn (fun z : (Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, ℕ × ℕ) => (z.2.1.1, z.2.2.2))
      ↑PATH := by
    rintro ⟨e₂, e₁, e₃⟩ hz ⟨f₂, f₁, f₃⟩ hw hzw
    rw [Finset.mem_coe, hPATH] at hz hw
    obtain ⟨he₂S, hz⟩ := Finset.mem_sigma.1 hz
    obtain ⟨he₁fil, he₃fil⟩ := Finset.mem_sigma.1 hz
    obtain ⟨he₁S, he₁2, he₁1⟩ := Finset.mem_filter.1 he₁fil
    obtain ⟨he₃S, he₃1, he₃2⟩ := Finset.mem_filter.1 he₃fil
    obtain ⟨hf₂S, hw⟩ := Finset.mem_sigma.1 hw
    obtain ⟨hf₁fil, hf₃fil⟩ := Finset.mem_sigma.1 hw
    obtain ⟨hf₁S, hf₁2, hf₁1⟩ := Finset.mem_filter.1 hf₁fil
    obtain ⟨hf₃S, hf₃1, hf₃2⟩ := Finset.mem_filter.1 hf₃fil
    have hzw' : (e₁.1, e₃.2) = (f₁.1, f₃.2) := hzw
    obtain ⟨hpa, hpb⟩ := Prod.ext_iff.1 hzw'
    have hb13 : e₁.2 ≠ e₃.2 := fun h => he₃2 (h.symm.trans he₁2)
    have hd13 : f₁.2 ≠ e₃.2 := fun h => hf₃2 (hpb.symm.trans (h.symm.trans hf₁2))
    have h2' : (e₂.1, e₁.2) ∈ S := he₁2.symm ▸ he₂S
    have h3' : (e₂.1, e₃.2) ∈ S := he₃1 ▸ he₃S
    have h4' : (e₁.1, f₁.2) ∈ S := hpa.symm ▸ hf₁S
    have h5' : (f₂.1, f₁.2) ∈ S := hf₁2.symm ▸ hf₂S
    have h6' : (f₂.1, e₃.2) ∈ S := hpb.symm ▸ (hf₃1 ▸ hf₃S)
    obtain ⟨k1, k2⟩ := path_inj hc4 hc6 he₁S h2' h3' h4' h5' h6' he₁1 hb13 hd13
    have h2eq : e₂ = f₂ := Prod.ext k1 (by rw [← he₁2, k2]; exact hf₁2)
    have h1eq : e₁ = f₁ := Prod.ext hpa k2
    have h3eq : e₃ = f₃ := Prod.ext (by rw [he₃1, k1]; exact hf₃1.symm) hpb
    rw [h2eq, h1eq, h3eq]
  have hle := Finset.card_le_card_of_injOn _ hmaps hinjOn
  rw [Finset.card_product] at hle
  calc ∑ e ∈ S, ((S.filter (fun ε => ε.1 = e.1)).card - 1) *
          ((S.filter (fun ε => ε.2 = e.2)).card - 1)
      = ∑ e ∈ S, ((S.filter (fun ε => ε.2 = e.2)).card - 1) *
          ((S.filter (fun ε => ε.1 = e.1)).card - 1) :=
        Finset.sum_congr rfl fun e _ => Nat.mul_comm _ _
    _ = PATH.card := hcard.symm
    _ ≤ (S.image (·.1)).card * (S.image (·.2)).card := hle

-- Peeling low-degree vertices: what remains has minimum degree at least d+1, and at most d
-- edges are lost per removed vertex.
theorem peel_two (d1 d2 : ℕ) (S : Finset (ℕ × ℕ)) :
    ∃ T ⊆ S, (∀ e ∈ T, d1 + 1 ≤ (T.filter (fun ε => ε.1 = e.1)).card ∧
        d2 + 1 ≤ (T.filter (fun ε => ε.2 = e.2)).card) ∧
      S.card + d1 * (T.image (·.1)).card + d2 * (T.image (·.2)).card
        ≤ T.card + d1 * (S.image (·.1)).card + d2 * (S.image (·.2)).card := by
  classical
  have key : ∀ n, ∀ S : Finset (ℕ × ℕ), (S.image (·.1)).card + (S.image (·.2)).card = n →
      ∃ T ⊆ S, (∀ e ∈ T, d1 + 1 ≤ (T.filter (fun ε => ε.1 = e.1)).card ∧
          d2 + 1 ≤ (T.filter (fun ε => ε.2 = e.2)).card) ∧
        S.card + d1 * (T.image (·.1)).card + d2 * (T.image (·.2)).card
          ≤ T.card + d1 * (S.image (·.1)).card + d2 * (S.image (·.2)).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSn
      by_cases hgood : ∀ e ∈ S, d1 + 1 ≤ (S.filter (fun ε => ε.1 = e.1)).card ∧
          d2 + 1 ≤ (S.filter (fun ε => ε.2 = e.2)).card
      · exact ⟨S, Finset.Subset.refl S, hgood, le_refl _⟩
      · push Not at hgood
        obtain ⟨e₀, he₀S, hbad⟩ := hgood
        by_cases hA : (S.filter (fun ε => ε.1 = e₀.1)).card ≤ d1
        · -- remove the P-vertex p = e₀.1
          set p : ℕ := e₀.1 with hp
          set S' : Finset (ℕ × ℕ) := S.filter (fun e => e.1 ≠ p) with hS'def
          have hS'S : S' ⊆ S := Finset.filter_subset _ _
          have hpLed : (S.filter (fun ε => ε.1 = p)).card ≤ d1 := by rw [hp]; exact hA
          have hcardS' : S'.card + (S.filter (fun ε => ε.1 = p)).card = S.card := by
            have hsp := Finset.card_filter_add_card_filter_not (s := S)
              (p := fun e : ℕ × ℕ => e.1 = p)
            have hsp' : (S.filter (fun e => e.1 ≠ p)).card
                + (S.filter (fun e => e.1 = p)).card = S.card := by
              rw [Nat.add_comm]; exact hsp
            simp only [hS'def]
            omega
          have him1 : S'.image (·.1) = (S.image (·.1)).erase p := by
            ext x
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨e, heS', rfl⟩
              simp only [hS'def, Finset.mem_filter] at heS'
              exact ⟨heS'.2, ⟨e, heS'.1, rfl⟩⟩
            · rintro ⟨hxp, e, heS, rfl⟩
              refine ⟨e, ?_, rfl⟩
              simp only [hS'def, Finset.mem_filter]
              exact ⟨heS, hxp⟩
          have him2 : S'.image (·.2) ⊆ S.image (·.2) := Finset.image_subset_image hS'S
          have hpin : p ∈ S.image (·.1) := Finset.mem_image.2 ⟨e₀, he₀S, rfl⟩
          have hVlt : (S'.image (·.1)).card + (S'.image (·.2)).card <
              (S.image (·.1)).card + (S.image (·.2)).card := by
            have h1 : (S'.image (·.1)).card = (S.image (·.1)).card - 1 := by
              rw [him1, Finset.card_erase_of_mem hpin]
            have h2 : (S'.image (·.2)).card ≤ (S.image (·.2)).card :=
              Finset.card_le_card him2
            have hP : 1 ≤ (S.image (·.1)).card := Finset.card_pos.2 ⟨p, hpin⟩
            omega
          obtain ⟨T, hTS', hTmin, hTineq⟩ :=
            ih ((S'.image (·.1)).card + (S'.image (·.2)).card) (by omega) S' rfl
          refine ⟨T, hTS'.trans hS'S, hTmin, ?_⟩
          have hcardle : S.card ≤ S'.card + d1 := by
            rw [← hcardS']
            exact Nat.add_le_add_left hpLed _
          have hXP' : (S'.image (·.1)).card = (S.image (·.1)).card - 1 := by
            rw [him1, Finset.card_erase_of_mem hpin]
          have hXQ' : (S'.image (·.2)).card ≤ (S.image (·.2)).card :=
            Finset.card_le_card him2
          have hP1 : 1 ≤ (S.image (·.1)).card := Finset.card_pos.2 ⟨p, hpin⟩
          have hm1 : d1 * ((S'.image (·.1)).card + 1) ≤ d1 * (S.image (·.1)).card := by
            have : (S'.image (·.1)).card + 1 ≤ (S.image (·.1)).card := by omega
            exact Nat.mul_le_mul_left d1 this
          have hm2 : d2 * (S'.image (·.2)).card ≤ d2 * (S.image (·.2)).card :=
            Nat.mul_le_mul_left d2 hXQ'
          nlinarith [hTineq, hcardle, hm1, hm2, Nat.zero_le (T.card), Nat.zero_le d1,
            Nat.zero_le d2, Nat.zero_le ((T.image (·.1)).card), Nat.zero_le ((T.image (·.2)).card),
            Nat.zero_le ((S.image (·.1)).card), Nat.zero_le ((S.image (·.2)).card),
            Nat.zero_le ((S'.image (·.1)).card), Nat.zero_le ((S'.image (·.2)).card),
            Nat.zero_le S.card, Nat.zero_le S'.card]
        · -- remove the Q-vertex q = e₀.2
          have hA2 : (S.filter (fun ε => ε.2 = e₀.2)).card ≤ d2 := by
            have := hbad (by omega)
            omega
          set q : ℕ := e₀.2 with hq
          set S' : Finset (ℕ × ℕ) := S.filter (fun e => e.2 ≠ q) with hS'def
          have hS'S : S' ⊆ S := Finset.filter_subset _ _
          have hqLed : (S.filter (fun ε => ε.2 = q)).card ≤ d2 := by rw [hq]; exact hA2
          have hcardS' : S'.card + (S.filter (fun ε => ε.2 = q)).card = S.card := by
            have hsp := Finset.card_filter_add_card_filter_not (s := S)
              (p := fun e : ℕ × ℕ => e.2 = q)
            have hsp' : (S.filter (fun e => e.2 ≠ q)).card
                + (S.filter (fun e => e.2 = q)).card = S.card := by
              rw [Nat.add_comm]; exact hsp
            simp only [hS'def]
            omega
          have him1 : S'.image (·.2) = (S.image (·.2)).erase q := by
            ext x
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨e, heS', rfl⟩
              simp only [hS'def, Finset.mem_filter] at heS'
              exact ⟨heS'.2, ⟨e, heS'.1, rfl⟩⟩
            · rintro ⟨hxq, e, heS, rfl⟩
              refine ⟨e, ?_, rfl⟩
              simp only [hS'def, Finset.mem_filter]
              exact ⟨heS, hxq⟩
          have him2 : S'.image (·.1) ⊆ S.image (·.1) := Finset.image_subset_image hS'S
          have hqin : q ∈ S.image (·.2) := Finset.mem_image.2 ⟨e₀, he₀S, rfl⟩
          have hVlt : (S'.image (·.1)).card + (S'.image (·.2)).card <
              (S.image (·.1)).card + (S.image (·.2)).card := by
            have h1 : (S'.image (·.2)).card = (S.image (·.2)).card - 1 := by
              rw [him1, Finset.card_erase_of_mem hqin]
            have h2 : (S'.image (·.1)).card ≤ (S.image (·.1)).card :=
              Finset.card_le_card him2
            have hQ : 1 ≤ (S.image (·.2)).card := Finset.card_pos.2 ⟨q, hqin⟩
            omega
          obtain ⟨T, hTS', hTmin, hTineq⟩ :=
            ih ((S'.image (·.1)).card + (S'.image (·.2)).card) (by omega) S' rfl
          refine ⟨T, hTS'.trans hS'S, hTmin, ?_⟩
          have hcardle : S.card ≤ S'.card + d2 := by
            rw [← hcardS']
            exact Nat.add_le_add_left hqLed _
          have hXQ' : (S'.image (·.2)).card = (S.image (·.2)).card - 1 := by
            rw [him1, Finset.card_erase_of_mem hqin]
          have hXP' : (S'.image (·.1)).card ≤ (S.image (·.1)).card :=
            Finset.card_le_card him2
          have hQ1 : 1 ≤ (S.image (·.2)).card := Finset.card_pos.2 ⟨q, hqin⟩
          have hm1 : d2 * ((S'.image (·.2)).card + 1) ≤ d2 * (S.image (·.2)).card := by
            have : (S'.image (·.2)).card + 1 ≤ (S.image (·.2)).card := by omega
            exact Nat.mul_le_mul_left d2 this
          have hm2 : d1 * (S'.image (·.1)).card ≤ d1 * (S.image (·.1)).card :=
            Nat.mul_le_mul_left d1 hXP'
          nlinarith [hTineq, hcardle, hm1, hm2, Nat.zero_le (T.card), Nat.zero_le d1,
            Nat.zero_le d2, Nat.zero_le ((T.image (·.1)).card), Nat.zero_le ((T.image (·.2)).card),
            Nat.zero_le ((S.image (·.1)).card), Nat.zero_le ((S.image (·.2)).card),
            Nat.zero_le ((S'.image (·.1)).card), Nat.zero_le ((S'.image (·.2)).card),
            Nat.zero_le S.card, Nat.zero_le S'.card]
  exact key ((S.image (·.1)).card + (S.image (·.2)).card) S rfl

-- The 6-cycle condition already forbids 4-cycles.
theorem noC6_noC4 {S : Finset (ℕ × ℕ)}
    (hc6 : ∀ p₁ q₁ p₂ q₂ p₂' q₁' : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₂, q₂) ∈ S →
      (p₂', q₂) ∈ S → (p₂', q₁') ∈ S →
      p₁ ≠ p₂ → q₁ ≠ q₂ → p₂ ≠ p₂' → q₁ ≠ q₁' → (p₁, q₁') ∉ S) :
    ∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₁, q₂) ∈ S → (p₂, q₂) ∈ S →
      p₁ = p₂ ∨ q₁ = q₂ := by
  intro p₁ p₂ q₁ q₂ h11 h21 h12 h22
  by_contra hne
  push Not at hne
  exact hc6 p₁ q₁ p₂ q₂ p₁ q₂ h11 h21 h22 h12 h12 hne.1 hne.2 (Ne.symm hne.1) hne.2 h12

-- Natural-number core: either #S <= 8(#X+#Y) or #S^3 < 512 (#X #Y)^2.
theorem girth8_nat (X Y : Finset ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
    (hc6 : ∀ p₁ q₁ p₂ q₂ p₂' q₁' : ℕ, (p₁, q₁) ∈ S → (p₂, q₁) ∈ S → (p₂, q₂) ∈ S →
      (p₂', q₂) ∈ S → (p₂', q₁') ∈ S →
      p₁ ≠ p₂ → q₁ ≠ q₂ → p₂ ≠ p₂' → q₁ ≠ q₁' → (p₁, q₁') ∉ S) :
    S.card ≤ 8 * (X.card + Y.card) ∨ S.card ^ 3 < 512 * (X.card * Y.card) ^ 2 := by
  classical
  by_cases hcase : S.card ≤ 8 * (X.card + Y.card)
  · exact Or.inl hcase
  right
  push Not at hcase
  set e := S.card with he
  set m := X.card with hm
  set n := Y.card with hn
  have hc4 := noC6_noC4 hc6
  have hXS : (S.image (·.1)).card ≤ m :=
    Finset.card_le_card (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx; exact (hS z hz).1)
  have hYS : (S.image (·.2)).card ≤ n :=
    Finset.card_le_card (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx; exact (hS z hz).2)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : X = ∅ := Finset.card_eq_zero.mp h
      have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
        have := (hS x hx).1; simp_all
      simp [hSe] at he; omega
    · exact h
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have : Y = ∅ := Finset.card_eq_zero.mp h
      have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
        have := (hS x hx).2; simp_all
      simp [hSe] at he; omega
    · exact h
  set d1 := e / (8 * m) with hd1
  set d2 := e / (8 * n) with hd2
  have h1a : d1 * (8 * m) ≤ e := Nat.div_mul_le_self e (8 * m)
  have h2a : d2 * (8 * n) ≤ e := Nat.div_mul_le_self e (8 * n)
  have h1b : e < (d1 + 1) * (8 * m) := by
    have := Nat.lt_succ_iff.2 (le_refl d1)
    have h := Nat.div_add_mod e (8 * m)
    have h' := Nat.mod_lt e (show 0 < 8 * m by omega)
    rw [hd1]; nlinarith
  have h2b : e < (d2 + 1) * (8 * n) := by
    have h := Nat.div_add_mod e (8 * n)
    have h' := Nat.mod_lt e (show 0 < 8 * n by omega)
    rw [hd2]; nlinarith
  have hd1pos : 1 ≤ d1 := by
    rw [hd1]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hd2pos : 1 ≤ d2 := by
    rw [hd2]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨T, hTS, hTmin, hTineq⟩ := peel_two d1 d2 S
  have hXT : (T.image (·.1)).card ≤ m :=
    (Finset.card_le_card (Finset.image_subset_image hTS)).trans hXS
  have hYT : (T.image (·.2)).card ≤ n :=
    (Finset.card_le_card (Finset.image_subset_image hTS)).trans hYS
  have hloss : e ≤ T.card + d1 * m + d2 * n := by
    have := Nat.mul_le_mul_left d1 hXS
    have := Nat.mul_le_mul_left d2 hYS
    rw [← he] at hTineq
    omega
  -- T is still free of 4-cycles and 6-cycles
  have hT4 : ∀ p₁ p₂ q₁ q₂ : ℕ, (p₁, q₁) ∈ T → (p₂, q₁) ∈ T → (p₁, q₂) ∈ T → (p₂, q₂) ∈ T →
      p₁ = p₂ ∨ q₁ = q₂ :=
    fun p₁ p₂ q₁ q₂ a b c d => hc4 p₁ p₂ q₁ q₂ (hTS a) (hTS b) (hTS c) (hTS d)
  have hT6 : ∀ p₁ q₁ p₂ q₂ p₂' q₁' : ℕ, (p₁, q₁) ∈ T → (p₂, q₁) ∈ T → (p₂, q₂) ∈ T →
      (p₂', q₂) ∈ T → (p₂', q₁') ∈ T →
      p₁ ≠ p₂ → q₁ ≠ q₂ → p₂ ≠ p₂' → q₁ ≠ q₁' → (p₁, q₁') ∉ T :=
    fun p₁ q₁ p₂ q₂ p₂' q₁' a b c d f g h i j k =>
      hc6 p₁ q₁ p₂ q₂ p₂' q₁' (hTS a) (hTS b) (hTS c) (hTS d) (hTS f) g h i j (hTS k)
  have hpath := path_count_le T hT4 hT6
  have hlow : T.card * (d1 * d2) ≤ ∑ e ∈ T, ((T.filter (fun ε => ε.1 = e.1)).card - 1) *
      ((T.filter (fun ε => ε.2 = e.2)).card - 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    have := hTmin x hx
    exact Nat.mul_le_mul (by omega) (by omega)
  have hkey : T.card * (d1 * d2) ≤ m * n :=
    (hlow.trans hpath).trans (Nat.mul_le_mul hXT hYT)
  -- arithmetic
  have hT34 : 3 * e ≤ 4 * T.card := by nlinarith
  have hA : e < 16 * m * d1 := by nlinarith
  have hB : e < 16 * n * d2 := by nlinarith
  have hAB : e * e < (16 * m * d1) * (16 * n * d2) :=
    Nat.mul_lt_mul'' hA hB
  have h3 : 3 * e * (e * e) < 4 * T.card * ((16 * m * d1) * (16 * n * d2)) := by
    calc 3 * e * (e * e) ≤ 4 * T.card * (e * e) := Nat.mul_le_mul_right _ hT34
      _ < 4 * T.card * ((16 * m * d1) * (16 * n * d2)) := by
          apply Nat.mul_lt_mul_of_pos_left hAB
          omega
  have h4 : 4 * T.card * ((16 * m * d1) * (16 * n * d2))
      = 1024 * (m * n) * (T.card * (d1 * d2)) := by
    ring
  have h5 : 1024 * (m * n) * (T.card * (d1 * d2)) ≤ 1024 * (m * n) * (m * n) :=
    Nat.mul_le_mul_left _ hkey
  rw [h4] at h3
  have h6 : 3 * e ^ 3 < 1024 * (m * n) ^ 2 := by
    calc 3 * e ^ 3 = 3 * e * (e * e) := by ring
      _ < 1024 * (m * n) * (m * n) := lt_of_lt_of_le h3 h5
      _ = 1024 * (m * n) ^ 2 := by ring
  omega

end NL3G

namespace NL4Semi

open Finset Filter

-- Generic band: girth-8 bound for an RPD3 set labelled by divisors.
lemma gen_band (B : Finset ℕ) (hR : RProductsDistinct 3 B) (f : ℕ → ℕ) (X Y : Finset ℕ)
    (hf : ∀ a ∈ B, f a ∣ a ∧ a / f a ∈ X ∧ f a ∈ Y) :
    B.card < 6 ∨ B.card ≤ 8 * (X.card + Y.card) ∨
      B.card ^ 3 < 512 * (X.card * Y.card) ^ 2 := by
  by_cases hsmall : B.card < 6
  · exact Or.inl hsmall
  push Not at hsmall
  right
  have hfd : ∀ a ∈ B, f a ∣ a := fun a ha => (hf a ha).1
  have hcardS : (B.image fun a => (a / f a, f a)).card = B.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have hab' := Prod.ext_iff.1 hab
    simp only at hab'
    rw [← Nat.div_mul_cancel (hfd a ha), ← Nat.div_mul_cancel (hfd b hb), hab'.1, hab'.2]
  have hc6 := (NL2N.noC46_of_rpd3 hR hsmall hfd).2
  rw [← hcardS]
  apply NL3G.girth8_nat X Y _ _ hc6
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
  exact ⟨(hf a ha).2.1, (hf a ha).2.2⟩

-- Chebyshev: #{p prime : w < p <= x} * log w <= log 4 * x.
lemma primes_Ioc_card (w x : ℕ) :
    (((Ioc w x).filter Nat.Prime).card : ℝ) * Real.log w ≤ Real.log 4 * x := by
  have hθ := Chebyshev.theta_le_log4_mul_x (x := (x : ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at hθ
  calc (((Ioc w x).filter Nat.Prime).card : ℝ) * Real.log w
      = ∑ _p ∈ (Ioc w x).filter Nat.Prime, Real.log w := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ (Ioc w x).filter Nat.Prime, Real.log p := by
        apply sum_le_sum; intro p hp
        rw [mem_filter, mem_Ioc] at hp
        rcases Nat.eq_zero_or_pos w with h | h
        · rw [h, Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
        · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hp.1.1.le)
    _ ≤ ∑ p ∈ Icc 0 x with p.Prime, Real.log p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter, mem_Ioc, mem_Icc] at hp ⊢
          exact ⟨⟨Nat.zero_le _, hp.1.2⟩, hp.2⟩
        · intro p hp _
          simp only [mem_filter] at hp
          exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    _ ≤ _ := hθ

-- The least prime factor of p * q (primes, p < q) is p.
lemma minFac_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).minFac = p := by
  have h1 : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hne : p * q ≠ 1 := by
    have := hp.two_le; have := hq.two_le; intro h; nlinarith
  have h2 : (p * q).minFac.Prime := Nat.minFac_prime hne
  rcases (Nat.Prime.dvd_mul h2).1 (Nat.minFac_dvd (p * q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq h2 hp).1 h
  · have := (Nat.prime_dvd_prime_iff_eq h2 hq).1 h; omega

-- Geometric sum, increasing direction.
lemma geom_up (S : Finset ℕ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i ∈ S, (2 : ℝ) ^ i ≤ M) :
    ∑ i ∈ S, (2 : ℝ) ^ i ≤ 2 * M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  set m := S.max' hne
  have hsub : S ⊆ range (m + 1) := fun i hi =>
    mem_range.2 (Nat.lt_succ_of_le (S.le_max' i hi))
  have hm := h m (S.max'_mem hne)
  calc ∑ i ∈ S, (2 : ℝ) ^ i ≤ ∑ i ∈ range (m + 1), (2 : ℝ) ^ i :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2 ^ (m + 1) - 1 := by rw [geom_sum_eq (by norm_num)]; norm_num
    _ ≤ 2 * M := by rw [pow_succ]; linarith

-- Geometric sum, decreasing direction.
lemma geom_down (S : Finset ℕ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i ∈ S, M < (2 : ℝ) ^ i) :
    ∑ i ∈ S, M / (2 : ℝ) ^ i ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set m := S.min' hne
  set N := S.max' hne
  have hsub : S ⊆ Ico m (N + 1) := fun i hi =>
    mem_Ico.2 ⟨S.min'_le i hi, Nat.lt_succ_of_le (S.le_max' i hi)⟩
  have e : ∀ i : ℕ, M / (2 : ℝ) ^ i = M * (1 / 2 : ℝ) ^ i := by
    intro i; rw [one_div_pow, div_eq_mul_one_div]
  have hm := h m (S.min'_mem hne)
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  calc ∑ i ∈ S, M / (2 : ℝ) ^ i = ∑ i ∈ S, M * (1 / 2 : ℝ) ^ i := sum_congr rfl (fun i _ => e i)
    _ ≤ ∑ i ∈ Ico m (N + 1), M * (1 / 2 : ℝ) ^ i :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = M * ∑ i ∈ Ico m (N + 1), (1 / 2 : ℝ) ^ i := by rw [mul_sum]
    _ ≤ M * ((1 / 2 : ℝ) ^ m / (1 - 1 / 2)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) hM
    _ = 2 * (M / 2 ^ m) := by rw [one_div_pow]; field_simp; ring
    _ ≤ 2 := by
        have : M / 2 ^ m ≤ 1 := (div_le_one hp).2 hm.le
        linarith

-- One dyadic band 2^i < p <= 2^(i+1) of the smaller prime (t = n^(1/3)).
lemma band_bound (n i : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ^ 3 = n) (hi : 1 ≤ i)
    (B : Finset ℕ) (hR : RProductsDistinct 3 B)
    (hB : ∀ a ∈ B, Nat.minFac a ∣ a ∧ a / Nat.minFac a ∈ (Ioc (2 ^ i) (n / 2 ^ i)).filter Nat.Prime ∧
      Nat.minFac a ∈ (Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime) :
    (B.card : ℝ) ≤ 5 + 32 * (t ^ 2 * (t / 2 ^ i) + 2 ^ i) +
      32 * t ^ 2 * ((i : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
  set X := (Ioc (2 ^ i) (n / 2 ^ i)).filter Nat.Prime with hX
  set Y := (Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime with hY
  have hP0 : (0 : ℝ) < 2 ^ i := by positivity
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogP : Real.log ((2 ^ i : ℕ) : ℝ) = i * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hXc := primes_Ioc_card (2 ^ i) (n / 2 ^ i)
  have hYc := primes_Ioc_card (2 ^ i) (2 ^ (i + 1))
  rw [← hX, hlogP, hlog4] at hXc
  rw [← hY, hlogP, hlog4] at hYc
  set x : ℝ := (X.card : ℝ) with hx
  set y : ℝ := (Y.card : ℝ) with hy
  have hN : (((n / 2 ^ i : ℕ)) : ℝ) ≤ t ^ 2 * (t / 2 ^ i) := by
    have := (Nat.cast_div_le : (((n / 2 ^ i : ℕ)) : ℝ) ≤ (n : ℝ) / ((2 ^ i : ℕ) : ℝ))
    rw [Nat.cast_pow, Nat.cast_ofNat, ← ht3] at this
    calc _ ≤ t ^ 3 / 2 ^ i := this
      _ = _ := by ring
  have hY2 : (((2 ^ (i + 1) : ℕ)) : ℝ) = 2 * 2 ^ i := by push_cast; ring
  rw [hY2] at hYc
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hxi : x * i ≤ 2 * (t ^ 2 * (t / 2 ^ i)) := by
    have h1 : x * i * Real.log 2 ≤ 2 * (t ^ 2 * (t / 2 ^ i)) * Real.log 2 := by nlinarith
    exact le_of_mul_le_mul_right h1 hl2
  have hyi : y * i ≤ 4 * 2 ^ i := by
    have h1 : y * i * Real.log 2 ≤ 4 * 2 ^ i * Real.log 2 := by nlinarith
    exact le_of_mul_le_mul_right h1 hl2
  have hxl : x ≤ 2 * (t ^ 2 * (t / 2 ^ i)) := by nlinarith
  have hyl : y ≤ 4 * 2 ^ i := by nlinarith
  have hg0 : 0 ≤ ((i : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := inv_nonneg.2 (by positivity)
  have hT0 : 0 ≤ t ^ 2 * (t / 2 ^ i) := by positivity
  rcases gen_band B hR Nat.minFac X Y hB with h | h | h
  · have : (B.card : ℝ) ≤ 5 := by exact_mod_cast (by omega : B.card ≤ 5)
    have : 0 ≤ 32 * t ^ 2 * ((i : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by positivity
    nlinarith
  · have h' : (B.card : ℝ) ≤ 8 * ((X.card : ℝ) + (Y.card : ℝ)) := by exact_mod_cast h
    rw [← hx, ← hy] at h'
    have : 0 ≤ 32 * t ^ 2 * ((i : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by positivity
    nlinarith
  · have hc : (B.card : ℝ) ^ 3 < 512 * ((X.card : ℝ) * (Y.card : ℝ)) ^ 2 := by exact_mod_cast h
    rw [← hx, ← hy] at hc
    have hz0 : 0 ≤ x * y := mul_nonneg hx0 hy0
    have e1 : ((x * y) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (x * y) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz0, ← Real.rpow_natCast]; norm_num
    have hB8 : (B.card : ℝ) ≤ 8 * (x * y) ^ ((2 : ℝ) / 3) := by
      by_contra hcon
      push Not at hcon
      have := pow_lt_pow_left₀ hcon (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
      rw [mul_pow, e1] at this
      norm_num at this
      linarith
    have hxy : x * y * (i : ℝ) ^ 2 ≤ 8 * t ^ 3 := by
      have h1 : (x * i) * (y * i) ≤ (2 * (t ^ 2 * (t / 2 ^ i))) * (4 * 2 ^ i) :=
        mul_le_mul hxi hyi (by positivity) (by positivity)
      have h2 : (2 * (t ^ 2 * (t / 2 ^ i))) * (4 * 2 ^ i) = 8 * t ^ 3 := by
        field_simp; ring
      nlinarith
    have hzb : x * y ≤ 8 * t ^ 3 / (i : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hmono := Real.rpow_le_rpow hz0 hzb (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have e2 : (8 * t ^ 3 / (i : ℝ) ^ 2) ^ ((2 : ℝ) / 3) =
        4 * t ^ 2 * ((i : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
      rw [Real.div_rpow (by positivity) (by positivity), show (8 : ℝ) * t ^ 3 = (2 * t) ^ 3 by ring,
        ← Real.rpow_natCast (2 * t), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (i : ℝ), ← Real.rpow_mul (by positivity)]
      norm_num
      rw [div_eq_mul_inv]
      ring
    rw [e2] at hmono
    have h3 : (B.card : ℝ) ≤ 32 * t ^ 2 * ((i : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
      have := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 8)
      linarith
    linarith

-- The bound, summed over the dyadic bands of the smaller prime.
theorem main_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 n → RProductsDistinct 3 A →
    (∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q ∧
      2 * (n : ℝ) ^ ((1 : ℝ) / 3) < p ∧ p < q) →
      (A.card : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  set g : ℕ → ℝ := fun i => ((i : ℝ) ^ ((4 : ℝ) / 3))⁻¹ with hg
  have hsum : Summable g := Real.summable_nat_rpow_inv.2 (by norm_num)
  have hg0 : ∀ i, 0 ≤ g i := fun i => inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set G : ℝ := ∑' i, g i with hG
  have hG0 : 0 ≤ G := tsum_nonneg hg0
  refine ⟨140 + 32 * G, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn A hA hR hsp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by norm_num)
  have ht0 : 0 ≤ t := by linarith
  have ht3 : t ^ 3 = n := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have ht2 : t ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  rw [← ht2]
  set band : ℕ → ℕ := fun a => Nat.log 2 a.minFac with hband
  -- facts about one element
  have hel : ∀ a ∈ A, 1 ≤ band a ∧ t < 2 ^ band a ∧ (2 : ℝ) ^ band a ≤ t ^ 2 ∧
      Nat.minFac a ∣ a ∧
      a / Nat.minFac a ∈ (Ioc (2 ^ band a) (n / 2 ^ band a)).filter Nat.Prime ∧
      Nat.minFac a ∈ (Ioc (2 ^ band a) (2 ^ (band a + 1))).filter Nat.Prime := by
    intro a ha
    obtain ⟨p, q, hp, hq, rfl, hpt, hpq⟩ := hsp a ha
    have han : p * q ≤ n := (mem_Icc.1 (hA ha)).2
    have hmf : (p * q).minFac = p := minFac_pq hp hq hpq
    have hbd : band (p * q) = Nat.log 2 p := by simp only [hband, hmf]
    rw [hbd, hmf, Nat.mul_div_cancel_left q hp.pos]
    set i := Nat.log 2 p with hi
    have hlo : 2 ^ i ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
    have hhi : p < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hp2 : (2 : ℝ) < p := by linarith
    have hhiR : (p : ℝ) < 2 * 2 ^ i := by
      have : ((p : ℕ) : ℝ) < ((2 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at this; linarith
    have htP : t < 2 ^ i := by linarith
    have hi1 : 1 ≤ i := by
      by_contra h0
      have : i = 0 := by omega
      rw [this, pow_zero] at htP; linarith
    have hne : p ≠ 2 ^ i := by
      intro he
      have h2 : 2 ∣ p := he ▸ dvd_pow_self 2 (by omega)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
      rw [← this] at hp2; norm_num at hp2
    have hPP : 2 ^ i * 2 ^ i ≤ n := by
      calc 2 ^ i * 2 ^ i ≤ p * q := Nat.mul_le_mul hlo (hlo.trans hpq.le)
        _ ≤ n := han
    have hPt : (2 : ℝ) ^ i ≤ t ^ 2 := by
      have h1 : ((2 : ℝ) ^ i) * 2 ^ i ≤ t ^ 3 := by
        rw [ht3]; exact_mod_cast hPP
      nlinarith
    refine ⟨hi1, htP, hPt, dvd_mul_right p q, ?_, ?_⟩
    · rw [mem_filter, mem_Ioc]
      refine ⟨⟨lt_of_le_of_lt hlo hpq, ?_⟩, hq⟩
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc q * 2 ^ i ≤ q * p := Nat.mul_le_mul_left q hlo
        _ = p * q := Nat.mul_comm q p
        _ ≤ n := han
    · rw [mem_filter, mem_Ioc]
      exact ⟨⟨lt_of_le_of_ne hlo (Ne.symm hne), hhi.le⟩, hp⟩
  set S := A.image band with hS
  have hSf : ∀ i ∈ S, 1 ≤ i ∧ t < 2 ^ i ∧ (2 : ℝ) ^ i ≤ t ^ 2 := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
    exact ⟨(hel a ha).1, (hel a ha).2.1, (hel a ha).2.2.1⟩
  have hper : ∀ i ∈ S, (((A.filter (fun a => band a = i)).card : ℕ) : ℝ) ≤
      5 * 2 ^ i + 32 * (t ^ 2 * (t / 2 ^ i) + 2 ^ i) + 32 * t ^ 2 * g i := by
    intro i hi
    have hb := band_bound n i t ht0 ht3 (hSf i hi).1 (A.filter (fun a => band a = i))
      (fun S T hS hT => hR (hS.trans (filter_subset _ _)) (hT.trans (filter_subset _ _)))
      (by
        intro a ha
        rw [mem_filter] at ha
        have := hel a ha.1
        rw [ha.2] at this
        exact this.2.2.2)
    have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    simp only [hg]
    linarith
  have hgu := geom_up S (t ^ 2) (by positivity) (fun i hi => (hSf i hi).2.2)
  have hgd := geom_down S t ht0 (fun i hi => (hSf i hi).2.1)
  have hgs : ∑ i ∈ S, g i ≤ G := hsum.sum_le_tsum S (fun i _ => hg0 i)
  rw [card_eq_sum_card_image band A, Nat.cast_sum]
  calc ∑ i ∈ S, (((A.filter (fun a => band a = i)).card : ℕ) : ℝ)
      ≤ ∑ i ∈ S, (5 * 2 ^ i + 32 * (t ^ 2 * (t / 2 ^ i) + 2 ^ i) + 32 * t ^ 2 * g i) :=
        sum_le_sum hper
    _ = 37 * ∑ i ∈ S, (2 : ℝ) ^ i + 32 * t ^ 2 * ∑ i ∈ S, t / (2 : ℝ) ^ i +
          32 * t ^ 2 * ∑ i ∈ S, g i := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro i _; ring
    _ ≤ 37 * (2 * t ^ 2) + 32 * t ^ 2 * 2 + 32 * t ^ 2 * G := by
        have ht20 : 0 ≤ 32 * t ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left hgd ht20
        have := mul_le_mul_of_nonneg_left hgs ht20
        linarith
    _ ≤ (140 + 32 * G) * t ^ 2 := by nlinarith [sq_nonneg t]

end NL4Semi

section Assembly

open Filter

-- In the r = 3 residual class, a product of two primes p < q has 2 n^(1/3) < p.
lemma semi_of_cond (n p q : ℕ) (hp : p.Prime)
    (h2 : ∀ s : ℕ, s.Prime → s ∣ p * q → (s : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3))
    (hq : q.Prime)
    (h3 : ¬ ∃ d : ℕ, d ∣ p * q ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
        ((p * q / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    2 * (n : ℝ) ^ ((1 : ℝ) / 3) < p := by
  by_contra hle
  have hle' := not_lt.mp hle
  apply h3
  refine ⟨p, dvd_mul_right p q, hle', ?_⟩
  rw [Nat.mul_div_cancel_left q hp.pos]
  have hq2 := h2 q hq (dvd_mul_left q p)
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith

-- H1 together with the proved semiprime bound gives the full r = 3 top-block residual bound.
theorem h1_old (h1 : H1) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 n → RProductsDistinct 3 A →
    (∀ a ∈ A, n / 2 < a ∧
      (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) →
    (A.card : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  classical
  obtain ⟨C1, hC1, hev1⟩ := h1
  obtain ⟨C2, hC2, hev2⟩ := NL4Semi.main_bound
  refine ⟨C1 + C2, by positivity, ?_⟩
  filter_upwards [hev1, hev2] with n hn1 hn2 A hA hR hP
  have hsplit := Finset.card_filter_add_card_filter_not (s := A)
    (fun a => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q)
  have hsplitR : ((A.filter (fun a => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q)).card : ℝ) +
      ((A.filter (fun a => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q)).card : ℝ) =
        (A.card : ℝ) := by
    exact_mod_cast hsplit
  have b1 := hn1 (A.filter (fun a => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q))
    ((Finset.filter_subset _ _).trans hA) (rpd_sub (Finset.filter_subset _ _) hR) (by
      intro a ha
      obtain ⟨haA, hq⟩ := Finset.mem_filter.mp ha
      obtain ⟨k1, k2, k3, k4⟩ := hP a haA
      exact ⟨k1, k2, k3, k4, hq⟩)
  have b2 := hn2 (A.filter (fun a => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q))
    ((Finset.filter_subset _ _).trans hA) (rpd_sub (Finset.filter_subset _ _) hR) (by
      intro a ha
      obtain ⟨haA, p, q, hp, hq, hapq⟩ := Finset.mem_filter.mp ha
      subst hapq
      obtain ⟨-, k2, k3, k4⟩ := hP _ haA
      have han : p * q ≤ n := (Finset.mem_Icc.mp (hA haA)).2
      rcases lt_trichotomy p q with hlt | heq | hgt
      · exact ⟨p, q, hp, hq, rfl, semi_of_cond n p q hp k2 hq k3, hlt⟩
      · exfalso
        rw [← heq] at han k4
        have hps : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr han
        apply k4
        refine ⟨p, dvd_mul_right p p, by omega, ?_⟩
        rw [Nat.mul_div_cancel_left p hp.pos]
        omega
      · have e : p * q = q * p := Nat.mul_comm p q
        rw [e] at k2 k3
        exact ⟨q, p, hq, hp, e, semi_of_cond n q p hq k2 hp k3, hgt⟩)
  have hdist : (C1 + C2) * (n : ℝ) ^ ((2 : ℝ) / 3) =
      C1 * (n : ℝ) ^ ((2 : ℝ) / 3) + C2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
  linarith

-- From the top-block residual bound: sets all of whose elements are y-smooth and unbalanced
-- have O(y) elements, y = n^((r+1)/(2r)).
theorem core_bound (r : ℕ) (hr : 3 ≤ r)
    (h1 : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
      RProductsDistinct r A →
      (∀ a ∈ A, n / 2 < a ∧
        (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
        (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
          ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
        ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) →
      (A.card : ℝ) ≤ C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n → RProductsDistinct r A →
      (∀ a ∈ A, (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
        ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) →
      (A.card : ℝ) ≤ C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  classical
  obtain ⟨C, hC, hev⟩ := h1
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℕ → Prop, ∀ n a, R n a ↔
      ((∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hβ : (1 : ℝ) / 2 ≤ ((r : ℝ) + 1) / (2 * r) := by
    rw [le_div_iff₀ (mul_pos two_pos hrpos)]; linarith
  have hdesc := dyadic_descent r _ (half_rpow_le _ hβ) R
    (fun m n a ha ham hmn h =>
      (hRdef m a).2 (resP_mono r (by omega) ha ham hmn ((hRdef n a).1 h)))
    C hC N0 (by
      intro n hn A hA hR
      refine hN0 n hn _ (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hA)
        (rpd_sub ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hR) ?_
      intro a ha
      simp only [Finset.mem_filter] at ha
      exact ⟨ha.2, (hRdef n a).1 ha.1.2⟩)
  refine ⟨4 * C + N0 + (2 * r + 10), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn A hA hR hcore
  have hE1 : (1 : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hcov : A ⊆ (A.filter (fun a => ∃ d : ℕ, d ∣ a ∧
      (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
      ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)))) ∪ A.filter (R n) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hw : ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))
    · exact Or.inl ⟨ha, hw⟩
    · exact Or.inr ⟨ha, (hRdef n a).2 ⟨(hcore a ha).1, hw, (hcore a ha).2⟩⟩
  have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hWb := win_layer r (by omega) n hn _ ((Finset.filter_subset _ _).trans hA)
    (rpd_sub (Finset.filter_subset _ _) hR) (fun a ha => (Finset.mem_filter.mp ha).2)
  have hRb := hdesc n A hA hR
  have hcard' : (A.card : ℝ) ≤
      ((A.filter (fun a => ∃ d : ℕ, d ∣ a ∧
        (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)))).card : ℝ) +
      ((A.filter (R n)).card : ℝ) := by exact_mod_cast hcard
  have hN0nn : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have hN0y : (N0 : ℝ) * 1 ≤ N0 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) :=
    mul_le_mul_of_nonneg_left hE1 hN0nn
  linarith

-- Three layers for r >= 3: big primes, balanced divisors, and the core.
open Classical in
theorem r_ge3 (r : ℕ) (hr : 3 ≤ r) (C : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (A : Finset ℕ) (hAn : A ⊆ Finset.Icc 1 n) (hR : RProductsDistinct r A)
    (hcore : ((A.filter fun a =>
        (¬ ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) < p) ∧
        ¬ ∃ f, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n).card : ℝ) ≤
        C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) :
    (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) +
        (C + 508 + 4 * r) * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
  have htop := bigprime_layer r (by omega) n hn A hAn hR
  have hE1 : (1 : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have h2 := balanced_exponent r n hr hn
  generalize (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) = E at hcore htop hE1 h2 ⊢
  set K := 2 * Nat.sqrt n with hK
  have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set P : ℕ → Prop := fun a => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ E < p with hP
  set Q : ℕ → Prop := fun a => ∃ f, f ∣ a ∧ f ≤ K ∧ a / f ≤ K with hQ
  have hcov : A ⊆ A.filter P ∪ A.filter Q ∪ A.filter (fun a => ¬ P a ∧ ¬ Q a) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : P a <;> by_cases hq : Q a <;> simp [ha, hp, hq]
  have hcard := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hbal : ((A.filter Q).card : ℝ) ≤ 500 * E + 2 * r := by
    by_cases hb : 2 * r ≤ (A.filter Q).card
    · let g : ℕ → ℕ := fun a => if h : Q a then h.choose else 0
      have hg : ∀ a ∈ A.filter Q, g a ∣ a ∧ g a ≤ K ∧ a / g a ≤ K := by
        intro a ha
        have h : Q a := (Finset.mem_filter.mp ha).2
        simp only [g, dif_pos h]
        exact h.choose_spec
      have h1 := rpd_r_balanced (M := K) (f := g) (by omega) hb
        (rpd_sub (Finset.filter_subset _ _) hR) hg
      have e : 2 * K + 2 = 4 * Nat.sqrt n + 2 := by rw [hK]; ring
      rw [e] at h1
      have hKr : (K : ℝ) = 2 * (Nat.sqrt n : ℝ) := by rw [hK]; push_cast; ring
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    · push Not at hb
      have : ((A.filter Q).card : ℝ) ≤ 2 * r := by exact_mod_cast hb.le
      have : (0 : ℝ) ≤ 500 * E := by positivity
      linarith
  have hcard' : (A.card : ℝ) ≤ (A.filter P).card + (A.filter Q).card +
      (A.filter (fun a => ¬ P a ∧ ¬ Q a)).card := by exact_mod_cast hcard
  have h2r : 2 * (r : ℝ) * 1 ≤ 2 * r * E := mul_le_mul_of_nonneg_left hE1 (by positivity)
  linarith

open Classical in
theorem main : H2 → type_of% @Erdos425.erdos_425.parts.ii := by
  intro h2 r hr1
  by_cases hr2 : r ≤ 2
  · exact main_r_le2 r hr1 hr2
  push Not at hr2
  have hres : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
      RProductsDistinct r A →
      (∀ a ∈ A, n / 2 < a ∧
        (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
        (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
          ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
        ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) →
      (A.card : ℝ) ≤ C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
    exact h2 r (by omega)
  obtain ⟨C, hC, hev⟩ := core_bound r (by omega) hres
  refine ⟨C + 508 + 4 * r, by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1 A hA hR
  refine r_ge3 r (by omega) C n hn1 A hA hR ?_
  refine hn _ ((Finset.filter_subset _ _).trans hA)
    (rpd_sub (Finset.filter_subset _ _) hR) ?_
  intro a ha
  obtain ⟨hp, hb⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨fun p hpp hpa => ?_, hb⟩
  by_contra hlt
  push Not at hlt
  exact hp ⟨p, hpp, hpa, hlt⟩

end Assembly

end OMA.R_Erdos425_erdos_425_parts_ii_R4
namespace Erdos425.H2Transfer

open Finset Filter

protected noncomputable def alpha (r : ℕ) : ℝ := ((r : ℝ) + 1) / (2 * (r : ℝ))

protected noncomputable def beta (r : ℕ) : ℝ := ((r : ℝ) - 1) / (2 * (r : ℝ))

protected def grande (m : ℕ) : ℕ := m.primeFactors.sup id

protected def H2Res (r n a : ℕ) : Prop :=
  n / 2 < a ∧
    (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (Erdos425.H2Transfer.alpha r)) ∧
    (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (Erdos425.H2Transfer.beta r) ∧
      ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (Erdos425.H2Transfer.alpha r)) ∧
    ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n

protected def SΩ (r k : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ Squarefree a ∧
      (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = k) →
    (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)

protected def ST (r K : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ Squarefree a ∧
      K ≤ (a / Erdos425.H2Transfer.grande a).primeFactorsList.length) →
    (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)

protected def QΩ (r k : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ ¬ Squarefree a ∧
      (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = k) →
    (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)

protected def QT (r K : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ ¬ Squarefree a ∧
      K ≤ (a / Erdos425.H2Transfer.grande a).primeFactorsList.length) →
    (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)

protected def On (r n a : ℕ) : Prop :=
  ∃ f : ℕ, f ∣ a ∧ (f : ℝ) ≤ (n : ℝ) ^ (Erdos425.H2Transfer.alpha r) ∧
    ((a / f : ℕ) : ℝ) ≤ (n : ℝ) ^ (Erdos425.H2Transfer.alpha r)

protected def SΩPred (r : ℕ) (P : ℕ → ℕ → Prop) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ Squarefree a ∧
      (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = 2 ∧ P N a) →
    (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)

protected def OnΩ (r : ℕ) (C : ℝ) : Prop := Erdos425.H2Transfer.SΩPred r (Erdos425.H2Transfer.On r) C

protected def OffΩ (r : ℕ) (C : ℝ) : Prop := Erdos425.H2Transfer.SΩPred r (fun n a => ¬ Erdos425.H2Transfer.On r n a) C

theorem grande_prime {m : ℕ} (hm : 1 < m) : (Erdos425.H2Transfer.grande m).Prime := by
  have ne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  obtain ⟨p, hp, eq⟩ := exists_mem_eq_sup _ ne (id : ℕ → ℕ)
  exact (by simpa [Erdos425.H2Transfer.grande, eq] using (Nat.mem_primeFactors.mp hp).1)

theorem grande_mem_primeFactors {m : ℕ} (hm : 1 < m) :
    Erdos425.H2Transfer.grande m ∈ m.primeFactors := by
  have ne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  obtain ⟨p, hp, eq⟩ := exists_mem_eq_sup _ ne (id : ℕ → ℕ)
  simpa [Erdos425.H2Transfer.grande, eq] using hp

theorem grande_dvd {m : ℕ} (hm : 1 < m) : Erdos425.H2Transfer.grande m ∣ m :=
  (Nat.mem_primeFactors.mp (grande_mem_primeFactors hm)).2.1

theorem grande_mul_cofactor {m : ℕ} (hm : 1 < m) :
    Erdos425.H2Transfer.grande m * (m / Erdos425.H2Transfer.grande m) = m :=
  Nat.mul_div_cancel' (grande_dvd hm)

theorem total_primeFactors_eq_cofactor_add_one {a : ℕ} (ha : 1 < a) :
    a.primeFactorsList.length = (a / Erdos425.H2Transfer.grande a).primeFactorsList.length + 1 := by
  have hp : (Erdos425.H2Transfer.grande a).Prime := grande_prime ha
  have hdecomp : a / Erdos425.H2Transfer.grande a * Erdos425.H2Transfer.grande a = a := Nat.div_mul_cancel (grande_dvd ha)
  have hc0 : a / Erdos425.H2Transfer.grande a ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hdecomp
    omega
  have hlength := (Nat.perm_primeFactorsList_mul hc0 hp.ne_zero).length_eq
  rw [hdecomp] at hlength
  simpa [Nat.primeFactorsList_prime hp] using hlength

theorem cofactor_gt_two_beta {r n a : ℕ} (ha : 1 < a)
    (hR : Erdos425.H2Transfer.H2Res r n a) :
    2 * (n : ℝ) ^ (Erdos425.H2Transfer.beta r) < ((a / Erdos425.H2Transfer.grande a : ℕ) : ℝ) := by
  have hp : (Erdos425.H2Transfer.grande a).Prime := grande_prime ha
  have hdvd : Erdos425.H2Transfer.grande a ∣ a := grande_dvd ha
  have hdvd' : a / Erdos425.H2Transfer.grande a ∣ a := Nat.div_dvd_of_dvd hdvd
  by_contra! hsmall
  apply hR.2.2.1
  refine ⟨a / Erdos425.H2Transfer.grande a, hdvd', hsmall, ?_⟩
  have hdecomp : a = (a / Erdos425.H2Transfer.grande a) * Erdos425.H2Transfer.grande a :=
    (Nat.div_mul_cancel hdvd).symm
  have hmpos : 0 < a / Erdos425.H2Transfer.grande a := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
  have hquot : a / (a / Erdos425.H2Transfer.grande a) = Erdos425.H2Transfer.grande a := by
    calc
      a / (a / Erdos425.H2Transfer.grande a) = (a / Erdos425.H2Transfer.grande a * Erdos425.H2Transfer.grande a) / (a / Erdos425.H2Transfer.grande a) :=
        congrArg (fun t : ℕ => t / (a / Erdos425.H2Transfer.grande a)) hdecomp
      _ = Erdos425.H2Transfer.grande a := by
        simpa [Nat.mul_comm] using Nat.mul_div_left (Erdos425.H2Transfer.grande a) hmpos
  rw [hquot]
  have hple := hR.2.1 (Erdos425.H2Transfer.grande a) hp hdvd
  have hnonneg : 0 ≤ (n : ℝ) ^ (Erdos425.H2Transfer.alpha r) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith

lemma one_le_cofactor_of_residual {r N a : ℕ} (hr : 0 < r) (hN : 3 ≤ N)
    (hR : Erdos425.H2Transfer.H2Res r N a) :
    1 ≤ (a / Erdos425.H2Transfer.grande a).primeFactorsList.length := by
  have ha1 : 1 < a := by
    have h := hR.1
    omega
  have hgt := cofactor_gt_two_beta ha1 hR
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hbeta0 : 0 ≤ Erdos425.H2Transfer.beta r := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    unfold Erdos425.H2Transfer.beta
    positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hrpow : (1 : ℝ) ≤ (N : ℝ) ^ (Erdos425.H2Transfer.beta r) := Real.one_le_rpow hN1 hbeta0
  have hcofR : (2 : ℝ) < ((a / Erdos425.H2Transfer.grande a : ℕ) : ℝ) := by linarith
  have hcofNat : 2 ≤ a / Erdos425.H2Transfer.grande a := by exact_mod_cast hcofR.le
  have hcof0 : a / Erdos425.H2Transfer.grande a ≠ 0 := by omega
  by_contra! hlen
  have hnil : (a / Erdos425.H2Transfer.grande a).primeFactorsList = [] := by
    apply List.length_eq_zero_iff.mp
    omega
  have hc := Nat.primeFactorsList_eq_nil _ |>.mp hnil
  omega

theorem exists_prime_sq_dvd {a : ℕ} (_ha : 0 < a) (hsq : ¬ Squarefree a) :
    ∃ p : ℕ, p.Prime ∧ p * p ∣ a := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  exact hsq

/-- The residual lower interval makes any non-squarefree member larger than one. -/
theorem one_lt_of_residual_not_squarefree {r N a : ℕ}
    (hR : Erdos425.H2Transfer.H2Res r N a) (hsq : ¬ Squarefree a) : 1 < a := by
  have ha : 0 < a := by
    dsimp [Erdos425.H2Transfer.H2Res] at hR
    omega
  obtain ⟨p, hp, hpp⟩ := exists_prime_sq_dvd ha hsq
  have hle : p * p ≤ a := Nat.le_of_dvd ha hpp
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- The cofactor by the largest prime is positive. -/
theorem cofactor_pos {a : ℕ} (ha : 1 < a) : 0 < a / Erdos425.H2Transfer.grande a := by
  have hp : (Erdos425.H2Transfer.grande a).Prime := grande_prime ha
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (grande_dvd ha)) hp.pos

/-- A non-squarefree residual cofactor contains at least one prime factor. -/
theorem one_le_cofactor_primeFactors {r N a : ℕ}
    (hR : Erdos425.H2Transfer.H2Res r N a) (hsq : ¬ Squarefree a) :
    1 ≤ (a / Erdos425.H2Transfer.grande a).primeFactorsList.length := by
  have ha := one_lt_of_residual_not_squarefree hR hsq
  by_contra! hlen
  have hz : (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = 0 := by omega
  have hnil : (a / Erdos425.H2Transfer.grande a).primeFactorsList = [] := List.length_eq_zero_iff.mp hz
  have hc : a / Erdos425.H2Transfer.grande a = 0 ∨ a / Erdos425.H2Transfer.grande a = 1 :=
    Nat.primeFactorsList_eq_nil _ |>.mp hnil
  have hc0 := cofactor_pos ha
  have hc1 : a / Erdos425.H2Transfer.grande a = 1 := by omega
  have hag : a = Erdos425.H2Transfer.grande a := by
    have hdecomp := grande_mul_cofactor ha
    rw [hc1, mul_one] at hdecomp
    exact hdecomp.symm
  apply hsq
  rw [hag]
  exact (grande_prime ha).squarefree

/-- The residual square-root window rules out cofactor multiplicity one. -/
theorem two_le_cofactor_primeFactors {r N a : ℕ}
    (hR : Erdos425.H2Transfer.H2Res r N a) (haN : a ≤ N) (hsq : ¬ Squarefree a) :
    2 ≤ (a / Erdos425.H2Transfer.grande a).primeFactorsList.length := by
  have ha := one_lt_of_residual_not_squarefree hR hsq
  have hone := one_le_cofactor_primeFactors hR hsq
  by_contra! htwo
  have hlen : (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = 1 := by omega
  have htotal : a.primeFactorsList.length = 2 := by
    rw [total_primeFactors_eq_cofactor_add_one ha, hlen]
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp htotal
  have hprime : ∀ x ∈ ([p, q] : List ℕ), x.Prime := by
    intro x hx
    apply Nat.prime_of_mem_primeFactorsList
    rw [hpq]
    exact hx
  have hp : p.Prime := hprime p (by simp)
  have hq : q.Prime := hprime q (by simp)
  have hprod := Nat.prod_primeFactorsList ha.ne_zero
  rw [hpq] at hprod
  have hapq : a = p * q := by simpa using hprod.symm
  have hpqeq : p = q := by
    by_contra hne
    apply hsq
    rw [hapq, Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hne)]
    exact ⟨hp.squarefree, hq.squarefree⟩
  subst q
  have hdiv : p ∣ a := ⟨p, hapq⟩
  have hppself : p * p ≤ N := by rw [← hapq]; exact haN
  have hpsqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hppself
  have hp2sqrt : p ≤ 2 * Nat.sqrt N := by omega
  have hquot : a / p = p := by
    rw [hapq]
    exact Nat.mul_div_left p hp.pos
  apply hR.2.2.2
  exact ⟨p, hdiv, hp2sqrt, by omega⟩

/-- The fixed cofactor-multiplicity-one non-squarefree estimate holds trivially:
the stratum is empty. -/

theorem sΩ_of_on_off {r : ℕ} {C₁ C₂ : ℝ}
    (hOn : Erdos425.H2Transfer.OnΩ r C₁) (hOff : Erdos425.H2Transfer.OffΩ r C₂) : Erdos425.H2Transfer.SΩ r 2 (C₁ + C₂) := by
  classical
  intro N A hA hR hspec
  let B := A.filter fun a => Erdos425.H2Transfer.On r N a
  let D := A.filter fun a => ¬ Erdos425.H2Transfer.On r N a
  have hB : B ⊆ A := Finset.filter_subset _ _
  have hD : D ⊆ A := Finset.filter_subset _ _
  have hmono {E F : Finset ℕ} (hEF : E ⊆ F)
      (hF : Erdos425.RProductsDistinct r F) : Erdos425.RProductsDistinct r E :=
    fun S T hS hT => hF (hS.trans hEF) (hT.trans hEF)
  have hcard : A.card = B.card + D.card := by
    symm
    exact Finset.card_filter_add_card_filter_not (fun a => Erdos425.H2Transfer.On r N a)
  have h₁ := hOn N B (hB.trans hA) (hmono hB hR) (by
    intro a ha
    obtain ⟨haA, haOn⟩ := Finset.mem_filter.mp ha
    exact ⟨(hspec a haA).1, (hspec a haA).2.1, (hspec a haA).2.2, haOn⟩)
  have h₂ := hOff N D (hD.trans hA) (hmono hD hR) (by
    intro a ha
    obtain ⟨haA, haOff⟩ := Finset.mem_filter.mp ha
    exact ⟨(hspec a haA).1, (hspec a haA).2.1, (hspec a haA).2.2, haOff⟩)
  have hcardR : (A.card : ℝ) = (B.card : ℝ) + (D.card : ℝ) := by
    exact_mod_cast hcard
  rw [add_mul]
  linarith

/-- Finite squarefree/non-squarefree assembly of the residual bound.  The
named component hypotheses cover the mathematical strata: squarefree cofactor
multiplicities `1`, `2` (split into ON/OFF), `3,…,7`, and tail `≥ 8`;
non-squarefree multiplicities `2,…,7`, and tail `≥ 8`. -/
theorem H2_of_SΩ_QΩ
    (hS1 : ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.SΩ r 1 C)
    (hOn : ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.OnΩ r C)
    (hOff : ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.OffΩ r C)
    (hSmid : ∀ r : ℕ, 3 ≤ r → ∀ i : Fin 5, ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.SΩ r (i.val + 3) C)
    (hST : ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.ST r 8 C)
    (hQmid : ∀ r : ℕ, 3 ≤ r → ∀ i : Fin 6, ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.QΩ r (i.val + 2) C)
    (hQT : ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.QT r 8 C) :
    OMA.R_Erdos425_erdos_425_parts_ii_R4.H2 := by
  classical
  intro r hr
  obtain ⟨CS1, hCS1pos, hCS1⟩ := hS1 r hr
  obtain ⟨COn, hCOnpos, hCOn⟩ := hOn r hr
  obtain ⟨COff, hCOffpos, hCOff⟩ := hOff r hr
  have hS2 : ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.SΩ r 2 C :=
    ⟨COn + COff, add_pos hCOnpos hCOffpos, sΩ_of_on_off hCOn hCOff⟩
  obtain ⟨CS2, hCS2pos, hCS2⟩ := hS2
  choose CS hCSpos hCS using hSmid r hr
  obtain ⟨CT, hCTpos, hCT⟩ := hST r hr
  choose CQ hCQpos hCQ using hQmid r hr
  obtain ⟨CU, hCUpos, hCU⟩ := hQT r hr
  let cS : ℕ → ℝ := fun k =>
    if k = 0 then 0
    else if k = 1 then CS1
    else if k = 2 then CS2
    else if h : 3 ≤ k ∧ k < 8 then CS ⟨k - 3, by omega⟩
    else CT
  let cQ : ℕ → ℝ := fun k =>
    if h : 2 ≤ k ∧ k < 8 then CQ ⟨k - 2, by omega⟩
    else if k < 2 then 0
    else CU
  have hcS : ∀ k ∈ Finset.range 9, 0 ≤ cS k := by
    intro k hk
    have hk9 : k < 9 := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · simp [cS, hk0]
    by_cases hk1 : k = 1
    · simp [cS, hk1, hCS1pos.le]
    by_cases hk2 : k = 2
    · simp [cS, hk2, hCS2pos.le]
    by_cases hk38 : 3 ≤ k ∧ k < 8
    · simp [cS, hk0, hk1, hk2, hk38, (hCSpos ⟨k - 3, by omega⟩).le]
    · have hk8 : k = 8 := by omega
      subst k
      simp [cS, hCTpos.le]
  have hcQ : ∀ k ∈ Finset.range 9, 0 ≤ cQ k := by
    intro k hk
    have hk9 : k < 9 := Finset.mem_range.mp hk
    by_cases hk28 : 2 ≤ k ∧ k < 8
    · simp [cQ, hk28, (hCQpos ⟨k - 2, by omega⟩).le]
    by_cases hk2 : k < 2
    · simp [cQ, hk28, show k ≤ 1 by omega]
    · have hk8 : k = 8 := by omega
      subst k
      simp [cQ, hCUpos.le]
  refine ⟨1 + (∑ k ∈ Finset.range 9, cS k) + ∑ k ∈ Finset.range 9, cQ k, ?_, ?_⟩
  · have h1 := Finset.sum_nonneg hcS
    have h2 := Finset.sum_nonneg hcQ
    linarith
  · filter_upwards [eventually_ge_atTop 3] with N hN A hA hRraw
    intro hresraw
    have hres : ∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a := by
      intro a ha
      simpa only [Erdos425.H2Transfer.H2Res, Erdos425.H2Transfer.alpha, Erdos425.H2Transfer.beta] using hresraw a ha
    have hRmono : ∀ {B : Finset ℕ}, B ⊆ A → Erdos425.RProductsDistinct r B := by
      intro B hB S T hS hT hSc hTc hprod
      exact hRraw (hS.trans hB) (hT.trans hB) hSc hTc hprod
    let f : ℕ → ℕ := fun a => min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8
    let As : Finset ℕ := A.filter Squarefree
    let An : Finset ℕ := A.filter (fun a => ¬ Squarefree a)
    let Bs : ℕ → Finset ℕ := fun k => As.filter (fun a => f a = k)
    let Bn : ℕ → Finset ℕ := fun k => An.filter (fun a => f a = k)
    have hmapsS : Set.MapsTo f (↑As : Set ℕ) (↑(Finset.range 9) : Set ℕ) := by
      intro a _ha
      change f a ∈ Finset.range 9
      exact Finset.mem_range.mpr (by dsimp [f]; omega)
    have hmapsN : Set.MapsTo f (↑An : Set ℕ) (↑(Finset.range 9) : Set ℕ) := by
      intro a _ha
      change f a ∈ Finset.range 9
      exact Finset.mem_range.mpr (by dsimp [f]; omega)
    have hcardS : As.card = ∑ k ∈ Finset.range 9, (Bs k).card := by
      simpa only [Bs] using (Finset.card_eq_sum_card_fiberwise hmapsS)
    have hcardN : An.card = ∑ k ∈ Finset.range 9, (Bn k).card := by
      simpa only [Bn] using (Finset.card_eq_sum_card_fiberwise hmapsN)
    have hcardA : A.card = As.card + An.card := by
      symm
      exact Finset.card_filter_add_card_filter_not (s := A) (p := Squarefree)
    have hfiberS : ∀ k ∈ Finset.range 9,
        ((Bs k).card : ℝ) ≤ cS k * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) := by
      intro k hk
      have hk9 : k < 9 := Finset.mem_range.mp hk
      have hsub : Bs k ⊆ A := by
        intro a ha
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hsubIcc : Bs k ⊆ Finset.Icc 1 N := hsub.trans hA
      have hRsub : Erdos425.RProductsDistinct r (Bs k) := hRmono hsub
      have hspec : ∀ a ∈ Bs k, Erdos425.H2Transfer.H2Res r N a ∧ Squarefree a ∧ f a = k := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        have haAs := Finset.mem_filter.mp ha'.1
        exact ⟨hres a haAs.1, haAs.2, ha'.2⟩
      by_cases hk0 : k = 0
      · subst k
        have hempty : Bs 0 = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          have hb := hspec a ha
          have hlen := one_le_cofactor_of_residual (r := r) (N := N) (a := a)
            (by omega) hN hb.1
          have hmin : min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8 = 0 := by
            simpa only [f] using hb.2.2
          omega
        simp [hempty, cS]
      by_cases hk1 : k = 1
      · subst k
        have hc : cS 1 = CS1 := by simp [cS]
        rw [hc]
        apply hCS1 N (Bs 1) hsubIcc hRsub
        intro a ha
        have hb := hspec a ha
        refine ⟨hb.1, hb.2.1, ?_⟩
        have hmin : min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8 = 1 := by
          simpa only [f] using hb.2.2
        omega
      by_cases hk2 : k = 2
      · subst k
        have hc : cS 2 = CS2 := by simp [cS]
        rw [hc]
        apply hCS2 N (Bs 2) hsubIcc hRsub
        intro a ha
        have hb := hspec a ha
        refine ⟨hb.1, hb.2.1, ?_⟩
        have hmin : min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8 = 2 := by
          simpa only [f] using hb.2.2
        omega
      by_cases hk38 : 3 ≤ k ∧ k < 8
      · let i : Fin 5 := ⟨k - 3, by omega⟩
        have hc : cS k = CS i := by
          simp [cS, hk0, hk1, hk2, hk38, i]
        rw [hc]
        apply hCS i N (Bs k) hsubIcc hRsub
        intro a ha
        have hb := hspec a ha
        refine ⟨hb.1, hb.2.1, ?_⟩
        have hmin : min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8 = k := by
          simpa only [f] using hb.2.2
        dsimp [i]
        omega
      · have hk8 : k = 8 := by omega
        subst k
        have hc : cS 8 = CT := by simp [cS]
        rw [hc]
        apply hCT N (Bs 8) hsubIcc hRsub
        intro a ha
        have hb := hspec a ha
        refine ⟨hb.1, hb.2.1, ?_⟩
        have hmin : min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8 = 8 := by
          simpa only [f] using hb.2.2
        omega
    have hfiberN : ∀ k ∈ Finset.range 9,
        ((Bn k).card : ℝ) ≤ cQ k * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) := by
      intro k hk
      have hk9 : k < 9 := Finset.mem_range.mp hk
      have hsub : Bn k ⊆ A := by
        intro a ha
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hsubIcc : Bn k ⊆ Finset.Icc 1 N := hsub.trans hA
      have hRsub : Erdos425.RProductsDistinct r (Bn k) := hRmono hsub
      have hspec : ∀ a ∈ Bn k, Erdos425.H2Transfer.H2Res r N a ∧ ¬ Squarefree a ∧ f a = k := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        have haAn := Finset.mem_filter.mp ha'.1
        exact ⟨hres a haAn.1, haAn.2, ha'.2⟩
      by_cases hk2 : k < 2
      · have hempty : Bn k = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          have hb := hspec a ha
          have haN : a ≤ N := (Finset.mem_Icc.mp (hsubIcc ha)).2
          have hge := two_le_cofactor_primeFactors hb.1 haN hb.2.1
          have hmin : min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8 = k := by
            simpa only [f] using hb.2.2
          omega
        have hc : cQ k = 0 := by simp [cQ, show k ≤ 1 by omega]
        simp [hempty, hc]
      by_cases hk28 : 2 ≤ k ∧ k < 8
      · let i : Fin 6 := ⟨k - 2, by omega⟩
        have hc : cQ k = CQ i := by
          simp [cQ, hk28, i]
        rw [hc]
        apply hCQ i N (Bn k) hsubIcc hRsub
        intro a ha
        have hb := hspec a ha
        refine ⟨hb.1, hb.2.1, ?_⟩
        have hmin : min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8 = k := by
          simpa only [f] using hb.2.2
        dsimp [i]
        omega
      · have hk8 : k = 8 := by omega
        subst k
        have hc : cQ 8 = CU := by simp [cQ]
        rw [hc]
        apply hCU N (Bn 8) hsubIcc hRsub
        intro a ha
        have hb := hspec a ha
        refine ⟨hb.1, hb.2.1, ?_⟩
        have hmin : min (a / Erdos425.H2Transfer.grande a).primeFactorsList.length 8 = 8 := by
          simpa only [f] using hb.2.2
        omega
    have hsumS := Finset.sum_le_sum hfiberS
    have hsumN := Finset.sum_le_sum hfiberN
    have hX : 0 ≤ (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    change (A.card : ℝ) ≤
      (1 + (∑ k ∈ Finset.range 9, cS k) + ∑ k ∈ Finset.range 9, cQ k) *
        (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)
    calc
      (A.card : ℝ) = (As.card : ℝ) + (An.card : ℝ) := by exact_mod_cast hcardA
      _ = (∑ k ∈ Finset.range 9, ((Bs k).card : ℝ)) +
          ∑ k ∈ Finset.range 9, ((Bn k).card : ℝ) := by
        rw [hcardS, hcardN]
        simp only [Nat.cast_sum]
      _ ≤ (∑ k ∈ Finset.range 9, cS k * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)) +
          ∑ k ∈ Finset.range 9, cQ k * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) := add_le_add hsumS hsumN
      _ = ((∑ k ∈ Finset.range 9, cS k) + ∑ k ∈ Finset.range 9, cQ k) *
          (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
      _ ≤ (1 + (∑ k ∈ Finset.range 9, cS k) + ∑ k ∈ Finset.range 9, cQ k) *
          (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) := by
        have heq : (1 + (∑ k ∈ Finset.range 9, cS k) + ∑ k ∈ Finset.range 9, cQ k) *
            (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) =
            ((∑ k ∈ Finset.range 9, cS k) + ∑ k ∈ Finset.range 9, cQ k) *
              (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) + (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) := by ring
        rw [heq]
        exact le_add_of_nonneg_right hX

/-- The fixed-multiplicity squarefree stratum on the ON graph. -/
protected def SΩOn (r k : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ Squarefree a ∧
      (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = k ∧ Erdos425.H2Transfer.On r N a) →
    (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)

/-- The fixed-multiplicity squarefree stratum off the ON graph. -/
protected def SΩOff (r k : ℕ) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ Squarefree a ∧
      (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = k ∧ ¬ Erdos425.H2Transfer.On r N a) →
    (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)

/-- The fixed-multiplicity squarefree estimate is the sum of its ON and OFF
parts.  This is the general-`k` form; `sΩ_of_on_off` is the `k = 2` instance
stated in the above `Erdos425.H2Transfer.SΩPred` vocabulary. -/
theorem sΩ_of_on_off_general {r k : ℕ} {C₁ C₂ : ℝ}
    (hOn : Erdos425.H2Transfer.SΩOn r k C₁) (hOff : Erdos425.H2Transfer.SΩOff r k C₂) : Erdos425.H2Transfer.SΩ r k (C₁ + C₂) := by
  classical
  intro N A hA hR hspec
  let B := A.filter fun a => Erdos425.H2Transfer.On r N a
  let D := A.filter fun a => ¬ Erdos425.H2Transfer.On r N a
  have hB : B ⊆ A := Finset.filter_subset _ _
  have hD : D ⊆ A := Finset.filter_subset _ _
  have hmono {E F : Finset ℕ} (hEF : E ⊆ F)
      (hF : Erdos425.RProductsDistinct r F) : Erdos425.RProductsDistinct r E :=
    fun S T hS hT => hF (hS.trans hEF) (hT.trans hEF)
  have hcard : A.card = B.card + D.card := by
    symm
    exact Finset.card_filter_add_card_filter_not (fun a => Erdos425.H2Transfer.On r N a)
  have h₁ := hOn N B (hB.trans hA) (hmono hB hR) (by
    intro a ha
    obtain ⟨haA, haOn⟩ := Finset.mem_filter.mp ha
    exact ⟨(hspec a haA).1, (hspec a haA).2.1, (hspec a haA).2.2, haOn⟩)
  have h₂ := hOff N D (hD.trans hA) (hmono hD hR) (by
    intro a ha
    obtain ⟨haA, haOff⟩ := Finset.mem_filter.mp ha
    exact ⟨(hspec a haA).1, (hspec a haA).2.1, (hspec a haA).2.2, haOff⟩)
  have hcardR : (A.card : ℝ) = (B.card : ℝ) + (D.card : ℝ) := by
    exact_mod_cast hcard
  rw [add_mul]
  linarith

end Erdos425.H2Transfer

namespace Erdos425.H2Transfer

open Finset Filter

lemma alpha_three_anchor : Erdos425.H2Transfer.alpha 3 = 2 / 3 := by norm_num [Erdos425.H2Transfer.alpha]
lemma beta_three_anchor : Erdos425.H2Transfer.beta 3 = 1 / 3 := by norm_num [Erdos425.H2Transfer.beta]

/-- A residual cardinality bound for an arbitrary additional predicate. -/
protected def ResidualPred (r : ℕ) (P : ℕ → ℕ → Prop) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ P N a) →
    (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)

theorem ResidualPred.mono {r : ℕ} {P Q : ℕ → ℕ → Prop} {C : ℝ}
    (hPQ : ∀ N a, Erdos425.H2Transfer.H2Res r N a → P N a → Q N a)
    (hQ : Erdos425.H2Transfer.ResidualPred r Q C) : Erdos425.H2Transfer.ResidualPred r P C := by
  intro N A hA hR hspec
  exact hQ N A hA hR (fun a ha =>
    ⟨(hspec a ha).1, hPQ N a (hspec a ha).1 (hspec a ha).2⟩)

/-- Finite-initial-segment absorption for an arbitrary residual predicate. -/
theorem ResidualPred.of_eventual {r : ℕ} {P : ℕ → ℕ → Prop} {C : ℝ}
    (hC : 0 < C)
    (h : ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → Erdos425.RProductsDistinct r A →
      (∀ a ∈ A, Erdos425.H2Transfer.H2Res r N a ∧ P N a) →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r)) :
    ∃ C' : ℝ, 0 < C' ∧ Erdos425.H2Transfer.ResidualPred r P C' := by
  rw [Filter.eventually_atTop] at h
  obtain ⟨N₀, hN₀⟩ := h
  have hN₀nonneg : (0 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast Nat.zero_le N₀
  refine ⟨C + (N₀ : ℝ) + 1, by linarith, ?_⟩
  intro N A hA hR hspec
  by_cases hNzero : N = 0
  · subst N
    have hempty : A = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨a, ha⟩
      have ha' := Finset.mem_Icc.mp (hA ha)
      omega
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hNzero
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have halpha : 0 ≤ Erdos425.H2Transfer.alpha r := by
      unfold Erdos425.H2Transfer.alpha
      positivity
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) :=
      Real.one_le_rpow hN1R halpha
    by_cases hN : N₀ ≤ N
    · have hb := hN₀ N hN A hA hR hspec
      have hpow : 0 ≤ (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hcoef : C ≤ C + (N₀ : ℝ) + 1 := by linarith
      exact (mul_le_mul_of_nonneg_right hcoef hpow).trans' hb
    · have hcardNat : A.card ≤ N := by
        calc
          A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
          _ = N := by simp
      have hcard : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardNat
      have hNlt : N < N₀ := Nat.lt_of_not_ge hN
      have hNle : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast Nat.le_of_lt hNlt
      have hcoef0 : (0 : ℝ) ≤ C + (N₀ : ℝ) + 1 := by linarith
      have hcoef1 : (N₀ : ℝ) ≤ C + (N₀ : ℝ) + 1 := by linarith
      calc
        (A.card : ℝ) ≤ (N : ℝ) := hcard
        _ ≤ (N₀ : ℝ) := hNle
        _ ≤ C + (N₀ : ℝ) + 1 := hcoef1
        _ = (C + (N₀ : ℝ) + 1) * 1 := by ring
        _ ≤ (C + (N₀ : ℝ) + 1) * (N : ℝ) ^ (Erdos425.H2Transfer.alpha r) :=
          mul_le_mul_of_nonneg_left hpow1 hcoef0

/-- Cofactor multiplicity at least two excludes a semiprime member. -/
theorem not_semiprime_of_two_le_cofactor {r N a : ℕ}
    (hR : Erdos425.H2Transfer.H2Res r N a)
    (hk : 2 ≤ (a / Erdos425.H2Transfer.grande a).primeFactorsList.length) :
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q := by
  rintro ⟨p, q, hp, hq, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have ha1 : 1 < p * q := by nlinarith
  have htot : (p * q).primeFactorsList.length =
      (p * q / Erdos425.H2Transfer.grande (p * q)).primeFactorsList.length + 1 :=
    total_primeFactors_eq_cofactor_add_one ha1
  have hlen2 : (p * q).primeFactorsList.length = 2 := by
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
  omega

/-- The accepted top-block H1 estimate supplies the all-`N` residual bound for
non-semiprime residual sets. -/
theorem residualPred_nonsemi_three_of_H1
    (hH1 : OMA.R_Erdos425_erdos_425_parts_ii_R4.H1) :
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.ResidualPred 3
      (fun _ a => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q) C := by
  rcases hH1 with ⟨C, hC, h⟩
  refine Erdos425.H2Transfer.ResidualPred.of_eventual hC ?_
  filter_upwards [h] with N hN
  intro A hA hR hspec
  have hb := hN A hA hR (fun a ha => by
    have hr := (hspec a ha).1
    have hn := (hspec a ha).2
    rcases hr with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by simpa only [alpha_three_anchor] using h2,
      by simpa only [beta_three_anchor, alpha_three_anchor] using h3, h4, hn⟩)
  simpa only [alpha_three_anchor] using hb

theorem onΩ_three_of_H1
    (hH1 : OMA.R_Erdos425_erdos_425_parts_ii_R4.H1) :
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.OnΩ 3 C := by
  obtain ⟨C, hC, h⟩ := residualPred_nonsemi_three_of_H1 hH1
  refine ⟨C, hC, ?_⟩
  intro N A hA hR hspec
  apply h N A hA hR
  intro a ha
  have hs := hspec a ha
  have hlen : (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = 2 := hs.2.2.1
  exact ⟨hs.1, not_semiprime_of_two_le_cofactor hs.1 (by omega)⟩

theorem offΩ_three_of_H1
    (hH1 : OMA.R_Erdos425_erdos_425_parts_ii_R4.H1) :
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.OffΩ 3 C := by
  obtain ⟨C, hC, h⟩ := residualPred_nonsemi_three_of_H1 hH1
  refine ⟨C, hC, ?_⟩
  intro N A hA hR hspec
  apply h N A hA hR
  intro a ha
  have hs := hspec a ha
  have hlen : (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = 2 := hs.2.2.1
  exact ⟨hs.1, not_semiprime_of_two_le_cofactor hs.1 (by omega)⟩

theorem sΩ_three_of_H1
    (hH1 : OMA.R_Erdos425_erdos_425_parts_ii_R4.H1)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.SΩ 3 k C := by
  obtain ⟨C, hC, h⟩ := residualPred_nonsemi_three_of_H1 hH1
  refine ⟨C, hC, ?_⟩
  intro N A hA hR hspec
  apply h N A hA hR
  intro a ha
  have hs := hspec a ha
  have hlen : (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = k := hs.2.2
  exact ⟨hs.1, not_semiprime_of_two_le_cofactor hs.1 (by omega)⟩

theorem qΩ_three_of_H1
    (hH1 : OMA.R_Erdos425_erdos_425_parts_ii_R4.H1)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.QΩ 3 k C := by
  obtain ⟨C, hC, h⟩ := residualPred_nonsemi_three_of_H1 hH1
  refine ⟨C, hC, ?_⟩
  intro N A hA hR hspec
  apply h N A hA hR
  intro a ha
  have hs := hspec a ha
  have hlen : (a / Erdos425.H2Transfer.grande a).primeFactorsList.length = k := hs.2.2
  exact ⟨hs.1, not_semiprime_of_two_le_cofactor hs.1 (by omega)⟩

theorem sT_three_of_H1
    (hH1 : OMA.R_Erdos425_erdos_425_parts_ii_R4.H1) :
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.ST 3 8 C := by
  obtain ⟨C, hC, h⟩ := residualPred_nonsemi_three_of_H1 hH1
  refine ⟨C, hC, ?_⟩
  intro N A hA hR hspec
  apply h N A hA hR
  intro a ha
  have hs := hspec a ha
  have hlen : 8 ≤ (a / Erdos425.H2Transfer.grande a).primeFactorsList.length := hs.2.2
  exact ⟨hs.1, not_semiprime_of_two_le_cofactor hs.1 (by omega)⟩

theorem qT_three_of_H1
    (hH1 : OMA.R_Erdos425_erdos_425_parts_ii_R4.H1) :
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.QT 3 8 C := by
  obtain ⟨C, hC, h⟩ := residualPred_nonsemi_three_of_H1 hH1
  refine ⟨C, hC, ?_⟩
  intro N A hA hR hspec
  apply h N A hA hR
  intro a ha
  have hs := hspec a ha
  have hlen : 8 ≤ (a / Erdos425.H2Transfer.grande a).primeFactorsList.length := hs.2.2
  exact ⟨hs.1, not_semiprime_of_two_le_cofactor hs.1 (by omega)⟩

end Erdos425.H2Transfer
open Filter

theorem integer_core_of_real_of_real
    (h : ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
        Erdos425.RProductsDistinct r A →
        (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) +
          C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) :
    OMA.R_Erdos425_erdos_425_parts_ii_R2.H2 := by
  intro r hr
  obtain ⟨C, hC, hev⟩ := h r hr
  let K : ℕ := Nat.ceil C
  have hKpos : 0 < K := Nat.ceil_pos.mpr hC
  have hCK : C ≤ (K : ℝ) := Nat.le_ceil C
  refine ⟨K ^ (2 * r), ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1 A hA hR
  have hright : 0 ≤ C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
    positivity
  have hdiff : ((A.card - Nat.primeCounting n : ℕ) : ℝ) ≤
      C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
    by_cases hcard : A.card ≤ Nat.primeCounting n
    · rw [Nat.sub_eq_zero_of_le hcard]
      simp only [Nat.cast_zero]
      exact hright
    · have hpi : Nat.primeCounting n ≤ A.card := by omega
      have hn' := hn A hA hR
      rw [Nat.cast_sub hpi]
      linarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ ((A.card - Nat.primeCounting n : ℕ) : ℝ) by positivity)
    hdiff (2 * r)
  have hKCpow : C ^ (2 * r) ≤ (K : ℝ) ^ (2 * r) :=
    pow_le_pow_left₀ hC.le hCK _
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hmul : C ^ (2 * r) * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ^ (2 * r) ≤
      (K : ℝ) ^ (2 * r) * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ^ (2 * r) :=
    mul_le_mul_of_nonneg_right hKCpow (by positivity)
  have hid : ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ^ (2 * r) = (n : ℝ) ^ (r + 1) := by
    have hr0 : (r : ℝ) ≠ 0 := by
      exact_mod_cast (show r ≠ 0 by omega)
    have hexp : ((r : ℝ) + 1) / (2 * r) * (2 * r : ℕ) = ((r + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hr0]
      <;> ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, hexp, Real.rpow_natCast]
  have hfinal : ((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ (2 * r) ≤
      (K : ℝ) ^ (2 * r) * (n : ℝ) ^ (r + 1) := by
    calc
      ((A.card - Nat.primeCounting n : ℕ) : ℝ) ^ (2 * r)
          ≤ (C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ^ (2 * r) := hpow
      _ = C ^ (2 * r) * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ^ (2 * r) := by ring
      _ ≤ (K : ℝ) ^ (2 * r) * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ^ (2 * r) := hmul
      _ = (K : ℝ) ^ (2 * r) * (n : ℝ) ^ (r + 1) := by rw [hid]
  exact_mod_cast hfinal

namespace OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1

/-- The accepted top-block estimate is the common r=3 anchor. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct 3 A →
    (∀ a ∈ A, n / 2 < a ∧
      (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q) →
    (A.card : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3)

/-- Squarefree residuals.  Cofactor one is needed for every r ≥ 3; the
remaining squarefree rows are needed for r ≥ 4 (the r=3 values come from
H1 in `main`). -/
def H2 : Prop :=
  (∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.SΩ r 1 C) ∧
  (∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.OnΩ r C) ∧
  (∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.OffΩ r C) ∧
  (∀ r : ℕ, 4 ≤ r → ∀ i : Fin 5,
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.SΩ r (i.val + 3) C) ∧
  (∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.ST r 8 C)

/-- Squarefull fixed rows 2..7 for r ≥ 4. -/
def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ i : Fin 6,
    ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.QΩ r (i.val + 2) C

/-- Squarefull tail from cofactor multiplicity eight for r ≥ 4. -/
def H4 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.QT r 8 C

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos425_erdos_425_parts_ii_R2.H2 := by
  intro h1 h2 h3 h4
  have hs1 : ∀ r : ℕ, 3 ≤ r →
      ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.SΩ r 1 C := h2.1
  have hson : ∀ r : ℕ, 3 ≤ r →
      ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.OnΩ r C := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr4
    · exact Erdos425.H2Transfer.onΩ_three_of_H1 h1
    · exact h2.2.1 r (by omega)
  have hsoff : ∀ r : ℕ, 3 ≤ r →
      ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.OffΩ r C := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr4
    · exact Erdos425.H2Transfer.offΩ_three_of_H1 h1
    · exact h2.2.2.1 r (by omega)
  have hsmid : ∀ r : ℕ, 3 ≤ r → ∀ i : Fin 5,
      ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.SΩ r (i.val + 3) C := by
    intro r hr i
    rcases eq_or_lt_of_le hr with rfl | hr4
    · exact Erdos425.H2Transfer.sΩ_three_of_H1 h1 (by omega)
    · exact h2.2.2.2.1 r (by omega) i
  have hst : ∀ r : ℕ, 3 ≤ r →
      ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.ST r 8 C := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr4
    · exact Erdos425.H2Transfer.sT_three_of_H1 h1
    · exact h2.2.2.2.2 r (by omega)
  have hqmid : ∀ r : ℕ, 3 ≤ r → ∀ i : Fin 6,
      ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.QΩ r (i.val + 2) C := by
    intro r hr i
    rcases eq_or_lt_of_le hr with rfl | hr4
    · exact Erdos425.H2Transfer.qΩ_three_of_H1 h1 (by omega)
    · exact h3 r (by omega) i
  have hqt : ∀ r : ℕ, 3 ≤ r →
      ∃ C : ℝ, 0 < C ∧ Erdos425.H2Transfer.QT r 8 C := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr4
    · exact Erdos425.H2Transfer.qT_three_of_H1 h1
    · exact h4 r (by omega)
  apply integer_core_of_real_of_real
  apply OMA.R_Erdos425_erdos_425_parts_ii_R4.main
  exact Erdos425.H2Transfer.H2_of_SΩ_QΩ hs1 hson hsoff hsmid hst hqmid hqt

end OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1
