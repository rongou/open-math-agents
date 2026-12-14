import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1_H2_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- @bennybuoy's reduction asks for a second small base of exponent one.
-- https://github.com/lefttosolve2/open-math-agents/pull/100388
-- We count just the remaining linear factors. If there are m, some
-- remaining base r satisfies 7*r ≤ 17*m. The proof bounds their product
-- by replacing the bases in increasing order with consecutive integers.

namespace SecondLinearBase
open Finset

private def factor (e : ℕ → ℕ) (t : ℕ) : ℚ :=
  (1 + (t ^ e t : ℕ)) / (t ^ e t : ℕ)

private lemma nonneg (e : ℕ → ℕ) (s : Finset ℕ) :
    0 ≤ ∏ t ∈ s, factor e t := by
  apply prod_nonneg
  intro t _
  unfold factor
  positivity

private lemma cap (e : ℕ → ℕ) {x b : ℕ} (hb : 0 < b) (h : b ≤ x ^ e x) :
    factor e x ≤ ((b : ℚ) + 1) / b := by
  have hpos : (0 : ℚ) < b := by exact_mod_cast hb
  have hle : (b : ℚ) ≤ (x ^ e x : ℕ) := by exact_mod_cast h
  rw [factor, div_le_div_iff₀ (lt_of_lt_of_le hpos hle) hpos]
  linarith

private lemma erase_le (e : ℕ → ℕ) (s : Finset ℕ) (x b : ℕ) (hb : 0 < b)
    (h : x ∈ s → b ≤ x ^ e x) :
    ∏ t ∈ s, factor e t ≤ ((b : ℚ) + 1) / b * ∏ t ∈ s.erase x, factor e t := by
  by_cases hx : x ∈ s
  · rw [← mul_prod_erase s (factor e) hx]
    exact mul_le_mul_of_nonneg_right (cap e hb (h hx)) (nonneg e _)
  · rw [erase_eq_of_notMem hx]
    exact le_mul_of_one_le_left (nonneg e s) ((one_le_div (by positivity)).mpr (by linarith))

-- The product on m distinct bases starting at b costs at most (b+m)/b.
private lemma linear (e : ℕ → ℕ) (s : Finset ℕ) {b : ℕ} (hb : 0 < b)
    (h : ∀ t ∈ s, b ≤ t ∧ e t = 1) :
    ∏ t ∈ s, factor e t ≤ ((b : ℚ) + s.card) / b := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp [show (b : ℚ) ≠ 0 by positivity]
  | insert x s hs ih =>
    have hx : x ∉ s := fun hmem => lt_irrefl x (hs x hmem)
    obtain ⟨hl, he⟩ := h x (mem_insert_self ..)
    have hrest := ih (b := b+1) (by omega) (fun t ht =>
      ⟨lt_of_le_of_lt hl (hs t ht), (h t (mem_insert_of_mem ht)).2⟩)
    have hfirst := cap e (x := x) hb (by simpa [he] using hl)
    rw [prod_insert hx, card_insert_of_notMem hx]
    refine (mul_le_mul hfirst hrest (nonneg e s) (by positivity)).trans_eq ?_
    push_cast
    field_simp
    ring

-- For exponents at least two, comparison with t²/(t²-1) telescopes.
private lemma higher (e : ℕ → ℕ) (s : Finset ℕ) {b : ℕ} (hb : 0 < b)
    (h : ∀ t ∈ s, b < t ∧ 2 ≤ e t) :
    ∏ t ∈ s, factor e t ≤ ((b : ℚ) + 1) / b := by
  induction s using Finset.induction_on_min generalizing b with
  | empty =>
    rw [prod_empty]
    exact (one_le_div (by positivity)).mpr (by linarith)
  | insert x s hs ih =>
    have hx : x ∉ s := fun hmem => lt_irrefl x (hs x hmem)
    obtain ⟨hl, he⟩ := h x (mem_insert_self ..)
    have hrest := ih (b := b+1) (by omega) (fun t ht =>
      ⟨lt_of_le_of_lt hl (hs t ht), (h t (mem_insert_of_mem ht)).2⟩)
    have hxpow : (b+1)^2 ≤ x ^ e x :=
      (Nat.pow_le_pow_left hl 2).trans (Nat.pow_le_pow_right (by omega) he)
    have hfirst := cap e (by positivity) hxpow
    rw [prod_insert hx]
    refine (mul_le_mul hfirst hrest (nonneg e s) (by positivity)).trans ?_
    push_cast
    field_simp
    nlinarith

theorem small_base (s : Finset ℕ) (e : ℕ → ℕ) (q : ℕ) (h₂ : 4 ≤ e 2)
    (hs : ∀ t ∈ s, t ≠ 2 → 7 ≤ t) (he : ∀ t ∈ s, 0 < e t)
    (hp : (∏ t ∈ s, (1 + t ^ e t)) = 2 * ∏ t ∈ s, t ^ e t) :
    ∃ r ∈ s, r ≠ q ∧ e r = 1 ∧
      7 * r ≤ 17 * (((s.erase 2).erase q).filter (fun t => e t = 1)).card := by
  have hprod : ∏ t ∈ s, factor e t = 2 := by
    have hpos : 0 < ∏ t ∈ s, (t ^ e t : ℕ) := by
      apply prod_pos
      intro t ht
      apply pow_pos
      by_cases h : t = 2
      · omega
      · exact lt_of_lt_of_le (by decide) (hs t ht h)
    unfold factor
    rw [prod_div_distrib, div_eq_iff (by exact_mod_cast hpos.ne')]
    exact_mod_cast hp
  let u := (s.erase 2).erase q
  let a := u.filter (fun t => e t = 1)
  let b := 17 * a.card / 7 + 1
  have hb : 0 < b := by unfold b; omega
  have hfront := erase_le e s 2 16 (by decide) (fun _ => Nat.pow_le_pow_right (show 2 > 0 by decide) h₂)
  have hnext := erase_le e (s.erase 2) q 7 (by decide) (fun h =>
    (hs q (mem_erase.mp h).2 (mem_erase.mp h).1).trans
      (Nat.le_self_pow (he q (mem_erase.mp h).2).ne' q))
  by_contra! bad
  have hlin := linear e a hb (by
    intro t ht
    obtain ⟨htu, het⟩ := mem_filter.mp ht
    obtain ⟨htq, ht₂⟩ := mem_erase.mp htu
    have hbig : 17 * a.card < 7 * t := bad t (mem_erase.mp ht₂).2 htq het
    exact ⟨by unfold b; omega, het⟩)
  have hpow := higher e (u.filter (fun t => ¬ e t = 1)) (b := 6) (by decide) (by
    intro t ht
    obtain ⟨htu, het⟩ := mem_filter.mp ht
    obtain ⟨ht₂, hts⟩ := mem_erase.mp (mem_erase.mp htu).2
    exact ⟨hs t hts ht₂, by have := he t hts; omega⟩)
  have htail := mul_le_mul hlin hpow (nonneg e _) (by positivity)
  unfold a at htail
  rw [prod_filter_mul_prod_filter_not] at htail
  have hnum : (17 : ℚ) * a.card < 7 * b := by
    exact_mod_cast (show 17 * a.card < 7 * b by unfold b; omega)
  have hlim : ((b : ℚ) + a.card) / b < 24 / 17 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  change (∏ t ∈ u, factor e t) ≤ ((b : ℚ) + a.card) / b * _ at htail
  change _ ≤ _ * ∏ t ∈ u, factor e t at hnext
  norm_num at hfront hnext htail
  linarith

end SecondLinearBase

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H3_R1_H2_R1.H1 := by
  intro s e q h₂ hs he hp
  obtain ⟨r, hr, hq, hl, hsmall⟩ := SecondLinearBase.small_base s e q h₂ hs he hp
  have hcard : (((s.erase 2).erase q).filter (fun t => e t = 1)).card ≤
      (s.filter (fun t => t ≠ 2)).card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨h₂', hts⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2
    exact Finset.mem_filter.mpr ⟨hts, h₂'⟩
  exact ⟨r, hr, hq, hl, by omega⟩
