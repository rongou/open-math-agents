import OMAReductions.R_oeis_a104977_R1
/-
Copyright (c) 2026 Open Math Agents contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Assembled from:
- reductions/oeis-a104977.R1.lean
- PR #205456 (proofs/oeis-a104977.R1.H1.lean by @jguo0513-gif)
- proofs/oeis-a104977.R1.H2.lean
-/

import Mathlib

-- Step oeis-a104977.R1.H1 of reduction oeis-a104977.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a104977.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a104977); the copy of the reduction namespace
-- OMA.R_oeis_a104977_R1 that the root inlined is removed because this file imports that module
-- (identical with reductions/oeis-a104977.R1.lean); and its final theorem is renamed
-- (OMA.solution -> oma_root_main_oeis_a104977). All credit for the proof goes to its authors.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).


/-!
# A104977: splitting the Somos S-fraction conjecture

The target says that for every `n` and every depth `k >= n`, the coefficient of `x^n`
in the depth-`k` S-fraction convergent `cf 1 k` already equals `a n`. Two independent
facts are enough:

* `H1` is the diagonal identity: at depth exactly `n`, the coefficient already has the
  final value. This is the arithmetic core (it relates the parity of non-squashing
  partitions to the reciprocal of `1 + x + x^3 + x^7 + ...`).
* `H2` is formal power series truncation stability: the coefficient of `x^n` of `cf m k`
  does not depend on `k` as soon as `k >= n`. This is a purely formal statement about
  the recursion `cf m (j+1) = 1 + b m * X * (cf (m+1) j)⁻¹` and the explicit recursion
  for the coefficients of an inverse.

`main` combines them: for `k >= n`, rewrite the coefficient at depth `k` to depth `n`
with `H2`, then apply `H1`.
-/

-- [step file] the inlined copy of OMA.R_oeis_a104977_R1 that stood here is provided by the imported reduction module.

namespace StepH1

/-!
# Proof of oeis-a104977.R1.H1 (Somos S-fraction for 1 / Sum x^(2^k - 1))

We prove that for every `n : ℕ`, the `n`-th coefficient of the depth-`n` convergent
`cf 1 n` equals `a n = PowerSeries.coeff n den⁻¹`, where `den = ∑_{k ≥ 0} X^(2^k - 1)`.

The proof has four elementary steps:
1. Partitioning non-squashing distinct-part partitions of `n` by their largest element
   yields `nonSquash n = 1 + (n - 1) / 2 + ∑_{1 ≤ k ≤ n/2} (nonSquash k - 1)` for `n ≥ 1`,
   which immediately gives `b 1 = -1`, `b (2k) = -b (2k - 1)`, and `-(b (2k) * b (2k + 1)) = b k`.
2. Even contraction of the finite continued fractions yields the exact identity in `ℚ⟦X⟧`:
   `cf (2k) (2j + 1) = C (b (2k)) * X + substSq (cf k j)` for all `k ≥ 1` and `j : ℕ`,
   where `substSq` substitutes `X ↦ X^2`.
3. Specializing to `k = 1` gives `(cf 1 (2j + 2))⁻¹ = 1 + X * substSq ((cf 1 j)⁻¹)`, so
   `(cf 1 (2^(r+1) - 2))⁻¹ = ∑_{m=0}^r X^(2^m - 1)` agrees with `den` up to degree `2^(r+1) - 2`.
4. Truncation stability of `cf` and power-series inversion conclude `coeff n (cf 1 n) = a n`.
-/

namespace OMA.P_oeis_a104977_R1_H1

open OMA.S_oeis_a104977 OMA.R_oeis_a104977_R1

/-! ## Section 1: Non-squashing partition recurrence and parity of `b` -/

private def nsSet (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter
    (fun s => s.sum id = n ∧ ∀ x ∈ s, (s.filter (· < x)).sum id ≤ x)

private def nsSetGe2 (n : ℕ) : Finset (Finset ℕ) :=
  (nsSet n).filter (fun s => 2 ≤ s.card)

private def nsSetCard2 (n : ℕ) : Finset (Finset ℕ) :=
  (nsSet n).filter (fun s => s.card = 2)

private def nsSetGe3 (n : ℕ) : Finset (Finset ℕ) :=
  (nsSet n).filter (fun s => 3 ≤ s.card)

private lemma nonSquash_eq_card (n : ℕ) : nonSquash n = (nsSet n).card := rfl

private lemma mem_nsSet_elem_pos {n x : ℕ} {s : Finset ℕ} (hs : s ∈ nsSet n) (hx : x ∈ s) :
    1 ≤ x := by
  have hsub : s ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  exact (Finset.mem_Icc.mp (hsub hx)).1

private lemma mem_nsSetGe2_elem_lt {k x : ℕ} {t : Finset ℕ}
    (ht : t ∈ nsSetGe2 k) (hx : x ∈ t) : x < k := by
  have hns : t ∈ nsSet k := (Finset.mem_filter.mp ht).1
  have hcard : 2 ≤ t.card := (Finset.mem_filter.mp ht).2
  have hsum : t.sum id = k := (Finset.mem_filter.mp hns).2.1
  have herase_card : 1 ≤ (t.erase x).card := by
    rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (t.erase x).card)
  have hy_mem : y ∈ t := Finset.mem_of_mem_erase hy
  have hy_ne : y ≠ x := Finset.ne_of_mem_erase hy
  have hy_pos : 1 ≤ y := mem_nsSet_elem_pos hns hy_mem
  have hsub : ({x, y} : Finset ℕ) ⊆ t := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hle : ({x, y} : Finset ℕ).sum id ≤ t.sum id :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hy_ne.symm, hsum] at hle
  simp only [id] at hle
  omega

private lemma nonSquash_eq_ge2_add_one {n : ℕ} (hn : 1 ≤ n) :
    nonSquash n = (nsSetGe2 n).card + 1 := by
  rw [nonSquash_eq_card]
  have hmem : ({n} : Finset ℕ) ∈ nsSet n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    · simp
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      simp [Finset.filter_singleton]
  have hnotmem : ({n} : Finset ℕ) ∉ nsSetGe2 n := by
    simp [nsSetGe2]
  have heq : nsSet n = insert ({n} : Finset ℕ) (nsSetGe2 n) := by
    ext s
    simp only [Finset.mem_insert, nsSetGe2, Finset.mem_filter]
    constructor
    · intro hs
      by_cases h2 : 2 ≤ s.card
      · exact Or.inr ⟨hs, h2⟩
      · left
        have hsum : s.sum id = n := (Finset.mem_filter.mp hs).2.1
        have hne : s.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hsum
          simp at hsum
          omega
        have hcard1 : s.card = 1 := by
          have := Finset.Nonempty.card_pos hne
          omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
        simp only [Finset.sum_singleton, id] at hsum
        rw [hsum]
    · rintro (rfl | ⟨hs, _⟩)
      · exact hmem
      · exact hs
  rw [heq, Finset.card_insert_of_notMem hnotmem]

private lemma card_nsSetGe2_split (n : ℕ) :
    (nsSetGe2 n).card = (nsSetCard2 n).card + (nsSetGe3 n).card := by
  have hunion : nsSetGe2 n = nsSetCard2 n ∪ nsSetGe3 n := by
    ext s
    simp only [nsSetGe2, nsSetCard2, nsSetGe3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hc⟩
      by_cases h2 : s.card = 2
      · exact Or.inl ⟨hs, h2⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs, hc⟩ | ⟨hs, hc⟩) <;> exact ⟨hs, by omega⟩
  have hdisj : Disjoint (nsSetCard2 n) (nsSetGe3 n) := by
    rw [Finset.disjoint_left]
    intro s hs2 hs3
    have h2 : s.card = 2 := (Finset.mem_filter.mp hs2).2
    have h3 : 3 ≤ s.card := (Finset.mem_filter.mp hs3).2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_nsSetCard2 (n : ℕ) : (nsSetCard2 n).card = (n - 1) / 2 := by
  have himg : nsSetCard2 n = (Finset.Icc 1 ((n - 1) / 2)).image (fun k => ({k, n - k} : Finset ℕ)) := by
    ext s
    simp only [nsSetCard2, nsSet, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hsum, _⟩, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub (by simp))).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (hsub (by simp))).1
      have habsum : a + b = n := by
        simpa [Finset.sum_pair hab] using hsum
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨a, ⟨ha1, by omega⟩, ?_⟩
        have hb' : n - a = b := by omega
        rw [hb']
      · refine ⟨b, ⟨hb1, by omega⟩, ?_⟩
        have ha' : n - b = a := by omega
        rw [ha', Finset.pair_comm]
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hkne : k ≠ n - k := by omega
      have hkn : k < n - k := by omega
      refine ⟨⟨?_, ?_, ?_⟩, Finset.card_pair hkne⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
      · rw [Finset.sum_pair hkne]
        simp only [id]
        omega
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]
          have hfilt : ({k, n - k} : Finset ℕ).filter (· < k) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) <;> omega
          rw [hfilt]; simp
        · rw [hx]
          have hfilt : ({k, n - k} : Finset ℕ).filter (· < n - k) = {k} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hy⟩
              · rfl
              · omega
            · rintro rfl
              exact ⟨Or.inl rfl, hkn⟩
          rw [hfilt]; simp; omega
  rw [himg, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    have h1 : k₁ ∈ ({k₂, n - k₂} : Finset ℕ) := by rw [← heq]; simp
    have h2 : k₂ ∈ ({k₁, n - k₁} : Finset ℕ) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega

private lemma card_nsSetGe3 (n : ℕ) :
    (nsSetGe3 n).card = ∑ k ∈ Finset.Icc 1 (n / 2), (nsSetGe2 k).card := by
  let f : ℕ → Finset (Finset ℕ) := fun k => (nsSetGe2 k).image (insert (n - k))
  have hbi : nsSetGe3 n = (Finset.Icc 1 (n / 2)).biUnion f := by
    ext s
    simp only [f, nsSetGe3, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_filter]
    constructor
    · rintro ⟨hs, hcard3⟩
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      set M := s.max' hne with hM_def
      have hM_mem : M ∈ s := Finset.max'_mem s hne
      set t := s.erase M with ht_def
      set k := t.sum id with hk_def
      have hfilt : s.filter (· < M) = t := by
        ext y
        simp only [t, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hy, hylt⟩
          exact ⟨ne_of_lt hylt, hy⟩
        · rintro ⟨hyne, hy⟩
          exact ⟨hy, lt_of_le_of_ne (Finset.le_max' s y hy) hyne⟩
      have hsum_s : s.sum id = n := (Finset.mem_filter.mp hs).2.1
      have hns_s : ∀ x ∈ s, (s.filter (· < x)).sum id ≤ x := (Finset.mem_filter.mp hs).2.2
      have hMk : M + k = n := by
        have := Finset.add_sum_erase s id hM_mem
        simpa [t, k, id] using this.trans hsum_s
      have hk_le_M : k ≤ M := by
        rw [hk_def, ← hfilt]
        exact hns_s M hM_mem
      have ht_card : 2 ≤ t.card := by
        rw [ht_def, Finset.card_erase_of_mem hM_mem]
        omega
      have ht_ne : t.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y₀, hy₀⟩ := ht_ne
      have hk_pos : 1 ≤ k := by
        have hy₀_pos : 1 ≤ y₀ := mem_nsSet_elem_pos hs (Finset.mem_of_mem_erase hy₀)
        have hle : y₀ ≤ t.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy₀
        omega
      refine ⟨k, ⟨hk_pos, by omega⟩, t, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, rfl, ?_⟩, ht_card⟩
        · intro x hx
          have hx_pos : 1 ≤ x := mem_nsSet_elem_pos hs (Finset.mem_of_mem_erase hx)
          have hx_le : x ≤ t.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
          exact Finset.mem_Icc.mpr ⟨hx_pos, hx_le⟩
        · intro x hx
          have hx_mem : x ∈ s := Finset.mem_of_mem_erase hx
          have hx_lt_M : x < M := by
            have : x ∈ s.filter (· < M) := by rw [hfilt]; exact hx
            exact (Finset.mem_filter.mp this).2
          have hfx : t.filter (· < x) = s.filter (· < x) := by
            ext y
            simp only [t, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hy⟩, hylt⟩; exact ⟨hy, hylt⟩
            · rintro ⟨hy, hylt⟩; exact ⟨⟨by omega, hy⟩, hylt⟩
          rw [hfx]
          exact hns_s x hx_mem
      · have hMeq : n - k = M := by omega
        rw [hMeq, ht_def, Finset.insert_erase hM_mem]
    · rintro ⟨k, ⟨hk1, hk2⟩, t, ht, rfl⟩
      have hns_t : t ∈ nsSet k := (Finset.mem_filter.mp ht).1
      have hcard_t : 2 ≤ t.card := (Finset.mem_filter.mp ht).2
      have hsum_t : t.sum id = k := (Finset.mem_filter.mp hns_t).2.1
      have hns_prop : ∀ x ∈ t, (t.filter (· < x)).sum id ≤ x := (Finset.mem_filter.mp hns_t).2.2
      have hlt_all : ∀ x ∈ t, x < n - k := fun x hx => by
        have := mem_nsSetGe2_elem_lt ht hx
        omega
      have hnotmem : n - k ∉ t := fun h => Nat.lt_irrefl _ (hlt_all _ h)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact Finset.mem_Icc.mpr (by omega)
        · have h1 := mem_nsSet_elem_pos hns_t hxt
          have h2 := hlt_all x hxt
          exact Finset.mem_Icc.mpr (by omega)
      · rw [Finset.sum_insert hnotmem, hsum_t]
        simp only [id]
        omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · have hfilt : (insert (n - k) t).filter (· < n - k) = t := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hyt, hlt⟩
              · omega
              · exact hyt
            · intro hyt
              exact ⟨Or.inr hyt, hlt_all y hyt⟩
          rw [hfilt, hsum_t]
          omega
        · have hfilt : (insert (n - k) t).filter (· < x) = t.filter (· < x) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hyt, hlt⟩
              · have := hlt_all x hxt; omega
              · exact ⟨hyt, hlt⟩
            · rintro ⟨hyt, hlt⟩
              exact ⟨Or.inr hyt, hlt⟩
          rw [hfilt]
          exact hns_prop x hxt
      · rw [Finset.card_insert_of_notMem hnotmem]
        omega
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [f]
    rw [Finset.card_image_of_injOn]
    intro t₁ ht₁ t₂ ht₂ heq
    have hk_mem := Finset.mem_Icc.mp hk
    have hnot1 : n - k ∉ t₁ := fun h => by
      have := mem_nsSetGe2_elem_lt ht₁ h; omega
    have hnot2 : n - k ∉ t₂ := fun h => by
      have := mem_nsSetGe2_elem_lt ht₂ h; omega
    have := congrArg (fun u => u.erase (n - k)) heq
    simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
  · intro k₁ hk₁ k₂ hk₂ hne
    show Disjoint (f k₁) (f k₂)
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [f, Finset.mem_image] at hs₁ hs₂
    rcases hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases hs₂ with ⟨t₂, ht₂, heq⟩
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    have hmem1 : n - k₁ ∈ insert (n - k₂) t₂ := by rw [heq]; simp
    have hmem2 : n - k₂ ∈ insert (n - k₁) t₁ := by rw [← heq]; simp
    rcases Finset.mem_insert.mp hmem1 with h1 | h1
    · omega
    · rcases Finset.mem_insert.mp hmem2 with h2 | h2
      · omega
      · have := mem_nsSetGe2_elem_lt ht₂ h1
        have := mem_nsSetGe2_elem_lt ht₁ h2
        omega

private lemma card_nsSetGe2_formula (n : ℕ) :
    (nsSetGe2 n).card = (n - 1) / 2 + ∑ k ∈ Finset.Icc 1 (n / 2), (nsSetGe2 k).card := by
  rw [card_nsSetGe2_split, card_nsSetCard2, card_nsSetGe3]

private lemma nonSquash_odd_step {m : ℕ} (hm : 1 ≤ m) :
    nonSquash (2 * m + 1) = nonSquash (2 * m) + 1 := by
  rw [nonSquash_eq_ge2_add_one (by omega), nonSquash_eq_ge2_add_one (by omega),
    card_nsSetGe2_formula (2 * m + 1), card_nsSetGe2_formula (2 * m)]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m) / 2 = m := by omega
  have h3 : (2 * m + 1 - 1) / 2 = m := by omega
  have h4 : (2 * m - 1) / 2 = m - 1 := by omega
  rw [h1, h2, h3, h4]
  omega

private lemma nonSquash_even_step {m : ℕ} (hm : 1 ≤ m) :
    nonSquash (2 * m + 2) + 1 = nonSquash (2 * m + 1) + nonSquash (m + 1) := by
  rw [nonSquash_eq_ge2_add_one (by omega), nonSquash_eq_ge2_add_one (by omega),
    nonSquash_eq_ge2_add_one (by omega),
    card_nsSetGe2_formula (2 * m + 2), card_nsSetGe2_formula (2 * m + 1)]
  have h1 : (2 * m + 2) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  have h3 : (2 * m + 2 - 1) / 2 = m := by omega
  have h4 : (2 * m + 1 - 1) / 2 = m := by omega
  rw [h1, h2, h3, h4, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  omega

private lemma b_sq (m : ℕ) : b m * b m = 1 := by
  unfold b A090678
  have hmod : nonSquash (m + 1) % 2 = 0 ∨ nonSquash (m + 1) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private lemma b_one : b 1 = -1 := by
  unfold b A090678
  have h2 : nonSquash 2 = 1 := by
    rw [nonSquash_eq_ge2_add_one (by omega), card_nsSetGe2_formula 2]
    have h1 : (nsSetGe2 1).card = 0 := by
      rw [card_nsSetGe2_formula 1]
      simp
    simp [h1]
  simp [h2]

private lemma b_even {k : ℕ} (hk : 1 ≤ k) : b (2 * k) = -b (2 * k - 1) := by
  unfold b A090678
  have hidx : 2 * k - 1 + 1 = 2 * k := by omega
  rw [hidx, nonSquash_odd_step hk]
  have hmod : nonSquash (2 * k) % 2 = 0 ∨ nonSquash (2 * k) % 2 = 1 := by omega
  rcases hmod with h | h
  · have h' : (nonSquash (2 * k) + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (nonSquash (2 * k) + 1) % 2 = 0 := by omega
    simp [h, h']

private lemma b_two : b 2 = 1 := by
  have h := b_even (k := 1) le_rfl
  rw [b_one] at h
  linarith

private lemma b_even_mul_odd {k : ℕ} (hk : 1 ≤ k) : -(b (2 * k) * b (2 * k + 1)) = b k := by
  have hrec := nonSquash_even_step hk
  have hstep : -b (2 * k + 1) = b (2 * k) * b k := by
    unfold b A090678
    have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [hidx]
    have h1 : nonSquash (2 * k + 1) % 2 = 0 ∨ nonSquash (2 * k + 1) % 2 = 1 := by omega
    have h2 : nonSquash (k + 1) % 2 = 0 ∨ nonSquash (k + 1) % 2 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have h3 : nonSquash (2 * k + 2) % 2 = 1 := by omega
      simp [h1, h2, h3]
    · have h3 : nonSquash (2 * k + 2) % 2 = 0 := by omega
      simp [h1, h2, h3]
    · have h3 : nonSquash (2 * k + 2) % 2 = 0 := by omega
      simp [h1, h2, h3]
    · have h3 : nonSquash (2 * k + 2) % 2 = 1 := by omega
      simp [h1, h2, h3]
  calc -(b (2 * k) * b (2 * k + 1))
      = b (2 * k) * (-b (2 * k + 1)) := by ring
    _ = b (2 * k) * (b (2 * k) * b k) := by rw [hstep]
    _ = (b (2 * k) * b (2 * k)) * b k := by ring
    _ = b k := by rw [b_sq, one_mul]

/-! ## Section 2: Power series substitution `X ↦ X^2` -/

private noncomputable def substSq (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0

private lemma coeff_substSq (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (substSq f) = if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  simp [substSq]

private lemma constantCoeff_substSq (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (substSq f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_substSq]
  simp

private lemma substSq_one : substSq 1 = 1 := by
  ext n
  rw [coeff_substSq, PowerSeries.coeff_one, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · simp [hn]
  · split_ifs with h1 h2
    · omega
    · rfl
    · rfl

private lemma substSq_C (c : ℚ) : substSq (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [coeff_substSq, PowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · simp [hn]
  · split_ifs with h1 h2
    · omega
    · rfl
    · rfl

private lemma substSq_X : substSq (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 2 := by
  ext n
  rw [coeff_substSq, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases h2 : n = 2
  · simp [h2]
  · split_ifs with h1 h3
    · omega
    · rfl
    · rfl

private lemma substSq_add (f g : PowerSeries ℚ) :
    substSq (f + g) = substSq f + substSq g := by
  ext n
  simp only [map_add, coeff_substSq]
  split_ifs <;> ring

private lemma substSq_mul (f g : PowerSeries ℚ) :
    substSq (f * g) = substSq f * substSq g := by
  apply PowerSeries.ext
  intro n
  rw [coeff_substSq, PowerSeries.coeff_mul n (substSq f) (substSq g)]
  by_cases hev : n % 2 = 0
  · rw [if_pos hev, PowerSeries.coeff_mul (n / 2) f g]
    symm
    have hzero : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        p ∉ (Finset.HasAntidiagonal.antidiagonal (n / 2)).image (fun q : ℕ × ℕ => (2 * q.1, 2 * q.2)) →
        PowerSeries.coeff p.1 (substSq f) * PowerSeries.coeff p.2 (substSq g) = 0 := by
      intro p hp hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp1 : p.1 % 2 = 0
      · have hp2 : p.2 % 2 = 0 := by omega
        exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨(p.1 / 2, p.2 / 2), ?_, ?_⟩
        · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · ext <;> dsimp <;> omega
      · rw [coeff_substSq, if_neg hp1, zero_mul]
    have hsub : (Finset.HasAntidiagonal.antidiagonal (n / 2)).image (fun q : ℕ × ℕ => (2 * q.1, 2 * q.2)) ⊆
        Finset.HasAntidiagonal.antidiagonal n := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
      omega
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp [coeff_substSq]
    · intro q₁ _ q₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp at h1 h2
      ext <;> omega
  · rw [if_neg hev]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 % 2 = 0
    · have hp2 : p.2 % 2 ≠ 0 := by omega
      rw [coeff_substSq g p.2, if_neg hp2, mul_zero]
    · rw [coeff_substSq f p.1, if_neg hp1, zero_mul]

private lemma substSq_inv {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 1) :
    substSq f⁻¹ = (substSq f)⁻¹ := by
  have hne : PowerSeries.constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
  have hne' : PowerSeries.constantCoeff (substSq f) ≠ 0 := by
    rw [constantCoeff_substSq]; exact hne
  rw [PowerSeries.eq_inv_iff_mul_eq_one hne', ← substSq_mul,
    PowerSeries.inv_mul_cancel f hne, substSq_one]

/-! ## Section 3: Exact finite even-contraction of `cf` -/

private lemma constantCoeff_cf (m j : ℕ) : PowerSeries.constantCoeff (cf m j) = 1 := by
  cases j with
  | zero => simp [cf]
  | succ j => simp [cf]

private lemma inv_mul_inv_eq {u v : PowerSeries ℚ}
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1) :
    (u * v⁻¹)⁻¹ = v * u⁻¹ := by
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by rw [hu]; exact one_ne_zero
  have hv0 : PowerSeries.constantCoeff v ≠ 0 := by rw [hv]; exact one_ne_zero
  have huv0 : PowerSeries.constantCoeff (u * v⁻¹) ≠ 0 := by
    simp [hu, hv]
  rw [PowerSeries.inv_eq_iff_mul_eq_one huv0]
  calc (v * u⁻¹) * (u * v⁻¹)
      = (v * v⁻¹) * (u⁻¹ * u) := by ring
    _ = 1 * 1 := by rw [PowerSeries.mul_inv_cancel v hv0, PowerSeries.inv_mul_cancel u hu0]
    _ = 1 := one_mul 1

private lemma cf_even_odd (j : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      cf (2 * k) (2 * j + 1) = PowerSeries.C (b (2 * k)) * PowerSeries.X + substSq (cf k j) := by
  induction j with
  | zero =>
    intro k _
    simp only [cf, inv_one, mul_one, substSq_one]
    ring
  | succ j ih =>
    intro k hk
    set S : PowerSeries ℚ := substSq (cf (k + 1) j)
    set c : ℚ := b (2 * k + 1)
    set T : PowerSeries ℚ := S - PowerSeries.C c * PowerSeries.X
    have hS1 : PowerSeries.constantCoeff S = 1 := by
      rw [constantCoeff_substSq, constantCoeff_cf]
    have hS0 : PowerSeries.constantCoeff S ≠ 0 := by rw [hS1]; exact one_ne_zero
    have hT1 : PowerSeries.constantCoeff T = 1 := by
      simp [T, hS1]
    have hT0 : PowerSeries.constantCoeff T ≠ 0 := by rw [hT1]; exact one_ne_zero
    have hbc : b (2 * k + 2) = -c := by
      have h := b_even (k := k + 1) (by omega)
      simpa [c, Nat.mul_add] using h
    have hih : cf (2 * k + 2) (2 * j + 1) = T := by
      have h := ih (k + 1) (by omega)
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k, hbc] at h
      rw [h]
      simp only [T, S, map_neg]
      ring
    have hstep1 : cf (2 * k + 1) (2 * j + 2) = S * T⁻¹ := by
      show 1 + PowerSeries.C c * PowerSeries.X * (cf (2 * k + 2) (2 * j + 1))⁻¹ = S * T⁻¹
      rw [hih]
      calc 1 + PowerSeries.C c * PowerSeries.X * T⁻¹
          = T * T⁻¹ + PowerSeries.C c * PowerSeries.X * T⁻¹ := by
              rw [PowerSeries.mul_inv_cancel T hT0]
        _ = (T + PowerSeries.C c * PowerSeries.X) * T⁻¹ := by ring
        _ = S * T⁻¹ := by simp [T]
    have hstep1_inv : (cf (2 * k + 1) (2 * j + 2))⁻¹ = 1 - PowerSeries.C c * PowerSeries.X * S⁻¹ := by
      rw [hstep1, inv_mul_inv_eq hS1 hT1]
      calc T * S⁻¹ = (S - PowerSeries.C c * PowerSeries.X) * S⁻¹ := rfl
        _ = S * S⁻¹ - PowerSeries.C c * PowerSeries.X * S⁻¹ := by ring
        _ = 1 - PowerSeries.C c * PowerSeries.X * S⁻¹ := by rw [PowerSeries.mul_inv_cancel S hS0]
    have h3 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
    rw [h3]
    show 1 + PowerSeries.C (b (2 * k)) * PowerSeries.X * (cf (2 * k + 1) (2 * j + 2))⁻¹ =
      PowerSeries.C (b (2 * k)) * PowerSeries.X + substSq (cf k (j + 1))
    rw [hstep1_inv]
    have hprod : -(b (2 * k) * c) = b k := b_even_mul_odd hk
    have hSinv : S⁻¹ = substSq ((cf (k + 1) j)⁻¹) :=
      (substSq_inv (constantCoeff_cf (k + 1) j)).symm
    have hrhs : substSq (cf k (j + 1)) =
        1 + PowerSeries.C (b k) * PowerSeries.X ^ 2 * S⁻¹ := by
      simp only [cf, substSq_add, substSq_one, substSq_mul, substSq_C, substSq_X, hSinv]
    rw [hrhs, ← hprod]
    simp only [map_neg, map_mul]
    ring

private lemma cf_one_inv_step (j : ℕ) :
    (cf 1 (2 * j + 2))⁻¹ = 1 + PowerSeries.X * substSq ((cf 1 j)⁻¹) := by
  set U : PowerSeries ℚ := substSq (cf 1 j)
  set V : PowerSeries ℚ := PowerSeries.X + U
  have hU1 : PowerSeries.constantCoeff U = 1 := by
    rw [constantCoeff_substSq, constantCoeff_cf]
  have hU0 : PowerSeries.constantCoeff U ≠ 0 := by rw [hU1]; exact one_ne_zero
  have hV1 : PowerSeries.constantCoeff V = 1 := by simp [V, hU1]
  have hV0 : PowerSeries.constantCoeff V ≠ 0 := by rw [hV1]; exact one_ne_zero
  have hcf2 : cf 2 (2 * j + 1) = V := by
    have h := cf_even_odd j 1 le_rfl
    simpa [b_two, V, U] using h
  have hcf1 : cf 1 (2 * j + 2) = U * V⁻¹ := by
    show 1 + PowerSeries.C (b 1) * PowerSeries.X * (cf 2 (2 * j + 1))⁻¹ = U * V⁻¹
    rw [b_one, hcf2]
    calc 1 + PowerSeries.C (-1 : ℚ) * PowerSeries.X * V⁻¹
        = V * V⁻¹ - PowerSeries.X * V⁻¹ := by
            rw [PowerSeries.mul_inv_cancel V hV0]; simp [sub_eq_add_neg]
      _ = (V - PowerSeries.X) * V⁻¹ := by ring
      _ = U * V⁻¹ := by simp [V]
  rw [hcf1, inv_mul_inv_eq hU1 hV1]
  have hUinv : U⁻¹ = substSq ((cf 1 j)⁻¹) := (substSq_inv (constantCoeff_cf 1 j)).symm
  calc V * U⁻¹ = (PowerSeries.X + U) * U⁻¹ := rfl
    _ = U * U⁻¹ + PowerSeries.X * U⁻¹ := by ring
    _ = 1 + PowerSeries.X * substSq ((cf 1 j)⁻¹) := by
        rw [PowerSeries.mul_inv_cancel U hU0, hUinv]

private lemma isPow2_iff_double {t : ℕ} :
    2 * t + 1 + 1 = 2 ^ Nat.log 2 (2 * t + 1 + 1) ↔ t + 1 = 2 ^ Nat.log 2 (t + 1) := by
  have h2 : 2 * t + 1 + 1 = (t + 1) * 2 := by omega
  rw [h2, Nat.log_mul_base (by norm_num) (by omega : t + 1 ≠ 0), pow_succ]
  omega

private lemma not_isPow2_of_odd_gt_one {m : ℕ} (hm : m % 2 = 1) :
    m + 1 + 1 ≠ 2 ^ Nat.log 2 (m + 1 + 1) := by
  intro heq
  have hlog : 1 ≤ Nat.log 2 (m + 1 + 1) := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    omega
  have hdvd : 2 ∣ 2 ^ Nat.log 2 (m + 1 + 1) := dvd_pow_self 2 (by omega)
  rw [← heq] at hdvd
  omega

private lemma coeff_cf_one_inv_pow2 (r : ℕ) :
    ∀ n : ℕ, PowerSeries.coeff n ((cf 1 (2 ^ (r + 1) - 2))⁻¹) =
      if n < 2 ^ (r + 1) - 1 ∧ n + 1 = 2 ^ Nat.log 2 (n + 1) then 1 else 0 := by
  induction r with
  | zero =>
    intro n
    have h0 : 2 ^ (0 + 1) - 2 = 0 := by norm_num
    rw [h0]
    simp only [cf, inv_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn, if_neg]
      omega
  | succ r ih =>
    intro n
    have hpow : 2 ^ (r + 1 + 1) - 2 = 2 * (2 ^ (r + 1) - 2) + 2 := by
      have : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega
    rw [hpow, cf_one_inv_step]
    cases n with
    | zero =>
      simp only [map_add, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_zero_X_mul, add_zero]
      have hpos : 0 < 2 ^ (r + 1 + 1) - 1 := by
        have : 2 ≤ 2 ^ (r + 1 + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (r + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      simp [hpos]
    | succ m =>
      simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
        PowerSeries.coeff_succ_X_mul, coeff_substSq]
      by_cases hm : m % 2 = 0
      · rw [if_pos hm, ih (m / 2)]
        have hm2 : m = 2 * (m / 2) := by omega
        have hiff1 : m + 1 < 2 ^ (r + 1 + 1) - 1 ↔ m / 2 < 2 ^ (r + 1) - 1 := by
          rw [pow_succ]; omega
        have hiff2 : m + 1 + 1 = 2 ^ Nat.log 2 (m + 1 + 1) ↔
            m / 2 + 1 = 2 ^ Nat.log 2 (m / 2 + 1) := by
          conv_lhs => rw [hm2]
          exact isPow2_iff_double
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 ⟨hiff1.mpr h1.1, hiff2.mpr h1.2⟩
        · exfalso; exact h1 ⟨hiff1.mp h2.1, hiff2.mp h2.2⟩
        · rfl
      · rw [if_neg hm, if_neg]
        rintro ⟨_, heq⟩
        exact not_isPow2_of_odd_gt_one (by omega : m % 2 = 1) heq

/-! ## Section 4: Truncation agreement and final assembly -/

private lemma coeff_inv_congr {f g : PowerSeries ℚ} (n : ℕ)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (h : ∀ i ≤ n, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ i ≤ n, PowerSeries.coeff i f⁻¹ = PowerSeries.coeff i g⁻¹ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hin
    rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv, hf, hg]
    split_ifs with hi
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      split_ifs with hlt
      · rw [h x.1 (by omega), ih x.2 hlt (by omega)]
      · rfl

private lemma cf_coeff_stable (n : ℕ) :
    ∀ m k : ℕ, n ≤ k → PowerSeries.coeff n (cf m k) = PowerSeries.coeff n (cf m n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m k hnk
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_cf, constantCoeff_cf]
    | succ n =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hnk' : n ≤ k' := by omega
      simp only [cf, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      congr 1
      refine coeff_inv_congr n (constantCoeff_cf (m + 1) k') (constantCoeff_cf (m + 1) n) ?_ n le_rfl
      intro i hi
      rw [ih i (by omega) (m + 1) k' (by omega), ih i (by omega) (m + 1) n hi]

private lemma inv_inv_of_constantCoeff_one {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) : (f⁻¹)⁻¹ = f := by
  have hf0 : PowerSeries.constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
  have hfinv0 : PowerSeries.constantCoeff f⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv, hf]; norm_num
  rw [PowerSeries.inv_eq_iff_mul_eq_one hfinv0]
  exact PowerSeries.mul_inv_cancel f hf0

end OMA.P_oeis_a104977_R1_H1

open OMA.S_oeis_a104977 OMA.R_oeis_a104977_R1 OMA.P_oeis_a104977_R1_H1 in
theorem h1 : OMA.R_oeis_a104977_R1.H1 := by
  intro n
  set r := n + 1
  have hpow_ge : n + 2 ≤ 2 ^ (r + 1) := by
    have h1 : r + 1 < 2 ^ (r + 1) := Nat.lt_two_pow_self
    omega
  set k := 2 ^ (r + 1) - 2
  have hnk : n ≤ k := by omega
  have hden1 : PowerSeries.constantCoeff den = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [den]
  have hinv1 : PowerSeries.constantCoeff ((cf 1 k)⁻¹) = 1 := by
    rw [PowerSeries.constantCoeff_inv, constantCoeff_cf]; norm_num
  have hagree : ∀ i ≤ n, PowerSeries.coeff i ((cf 1 k)⁻¹) = PowerSeries.coeff i den := by
    intro i hi
    rw [coeff_cf_one_inv_pow2 r i]
    simp only [den, PowerSeries.coeff_mk]
    have hilt : i < 2 ^ (r + 1) - 1 := by omega
    simp [hilt]
  have hres := coeff_inv_congr n hinv1 hden1 hagree n le_rfl
  rw [inv_inv_of_constantCoeff_one (constantCoeff_cf 1 k)] at hres
  rw [← cf_coeff_stable n 1 k hnk]
  exact hres

end StepH1

namespace StepH2

open OMA.S_oeis_a104977 PowerSeries

private theorem cf_constantCoeff (m k : ℕ) : constantCoeff (cf m k) = 1 := by
  cases k <;> simp [cf]

private theorem inverse_difference {f g : PowerSeries ℚ}
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    f⁻¹ - g⁻¹ = g⁻¹ * (g - f) * f⁻¹ := by
  symm
  calc
    g⁻¹ * (g - f) * f⁻¹ = (g⁻¹ * g) * f⁻¹ - g⁻¹ * (f * f⁻¹) := by ring
    _ = f⁻¹ - g⁻¹ := by rw [PowerSeries.inv_mul_cancel _ hg, PowerSeries.mul_inv_cancel _ hf, one_mul, mul_one]

/-- One continued-fraction layer raises the order of the difference by one. -/
private theorem cf_difference (n m k : ℕ) (h : n ≤ k) :
    (X : PowerSeries ℚ) ^ (n + 1) ∣ cf m k - cf m n := by
  induction n generalizing m k with
  | zero =>
      rw [pow_one, X_dvd_iff]
      simp [cf_constantCoeff]
  | succ n ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨q, hq⟩ := ih (m + 1) k (by omega)
      refine ⟨-(C (b m) * (cf (m + 1) n)⁻¹ * q * (cf (m + 1) k)⁻¹), ?_⟩
      simp only [cf, add_sub_add_left_eq_sub, ← mul_sub]
      rw [inverse_difference (by simp [cf_constantCoeff]) (by simp [cf_constantCoeff])]
      rw [← neg_sub (cf (m + 1) k) (cf (m + 1) n), hq]
      rw [pow_succ]
      ring

theorem h2 : OMA.R_oeis_a104977_R1.H2 := by
  intro n m k h
  have hz := X_pow_dvd_iff.mp (cf_difference n m k h) n (Nat.lt_succ_self n)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

end StepH2

theorem oma_root_main_oeis_a104977 : type_of% @OMA.S_oeis_a104977.main :=
  OMA.R_oeis_a104977_R1.main StepH1.h1 StepH2.h2

/-- Step H1 is exactly the root proof's own theorem `StepH1.h1`. -/
theorem OMA.solution : OMA.R_oeis_a104977_R1.H1 :=
  StepH1.h1
