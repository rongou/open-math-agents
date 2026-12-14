import OMAStatements.S_arxiv_2212_08422
import Mathlib

/-!
# A counterexample to the Edelman–Reiner conjecture at C(11, 5)

We refute `OMA.S_arxiv_2212_08422.main` at `m = 11`, `δ = 5` (odd, `δ = 2d + 1` with `d = 2`, `m = n + 2d + 1`
with `n = 6`), so in the range of the d-maximal green sequence form of the conjecture.

* `low0` is the lower triangulation of `C(11, 5)` (the 56 Gale-even 6-subsets). `low0_tri` proves that it is a
  triangulation in the sense of `IsTriangulation`: proper intersections from a lifting argument, and the cover from a
  height-minimising barycentric representation plus a finite check of all subsets of `Fin 11`.
* `A` (42 cells) and `B` (27 cells) are reached from `low0` by 14 and 29 increasing flips, so they are triangulations.
* `Le2 11 5 A B`: by the circuit criterion (`Le2 ↔ NoBadCircuit`), checked by a finite computation.
* `¬ Le1 11 5 A B`: `A ≠ B`, `A` has exactly two increasing flips, and for both flips `D`, `NoBadCircuit 5 D B` fails,
  while every `D` with `Le1 D B` satisfies it.

All finite checks run in the kernel (`decide +kernel` on bitmask encodings with proved soundness lemmas).
-/

namespace OMA.P2212_08422

open OMA.S_arxiv_2212_08422
open Finset

abbrev Cells (m : ℕ) := Finset (Finset (Fin m))

def circuitSide {m : ℕ} (H : Finset (Fin m)) (p : ℕ) : Finset (Fin m) :=
  H.filter fun h => (H.filter fun x => h < x).card % 2 = p

def NoBadCircuit {m : ℕ} (δ : ℕ) (T U : Cells m) : Prop :=
  ¬ ∃ S ∈ T, ∃ R ∈ U, ∃ H : Finset (Fin m),
      H.card = δ + 2 ∧ circuitSide H 0 ⊆ S ∧ circuitSide H 1 ⊆ R

/-- The parameter `t_i = i + 1` of vertex `i`. -/
noncomputable def tv {m : ℕ} (i : Fin m) : ℝ := ((i : ℕ) + 1 : ℝ)

lemma tv_injective {m : ℕ} : Function.Injective (tv (m := m)) := by
  intro i j h
  unfold tv at h
  exact Fin.ext (by exact_mod_cast (add_right_cancel h))

lemma tv_lt {m : ℕ} {i j : Fin m} (h : i < j) : tv i < tv j := by
  unfold tv
  have : (i : ℕ) < j := h
  exact_mod_cast Nat.add_lt_add_right this 1

/-! ### Leaf 1: Vandermonde / affine independence of distinct moment points -/

/-- A weight vector supported on at most `δ + 1` vertices that annihilates all powers
`t^0, …, t^δ` is zero. -/
lemma moment_indep_pow {m δ : ℕ} (s : Finset (Fin m)) (hs : s.card ≤ δ + 1)
    (c : Fin m → ℝ) (hc : ∀ i, i ∉ s → c i = 0)
    (hpow : ∀ k ≤ δ, ∑ i, c i * tv i ^ k = 0) : c = 0 := by
  funext j
  by_cases hj : j ∈ s
  swap
  · exact hc j hj
  set P : Polynomial ℝ := ∏ i ∈ s.erase j, (Polynomial.X - Polynomial.C (tv i)) with hP
  have hdeg : P.natDegree < δ + 1 := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    rw [card_erase_of_mem hj]
    omega
  have hsum : ∑ i, c i * P.eval (tv i) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range' hdeg, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    have := hpow k (by simp at hk; omega)
    calc ∑ i, c i * (P.coeff k * tv i ^ k) = P.coeff k * ∑ i, c i * tv i ^ k := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ = 0 := by rw [this, mul_zero]
  have hsingle : ∑ i, c i * P.eval (tv i) = c j * P.eval (tv j) := by
    apply sum_eq_single j
    · intro i _ hij
      by_cases his : i ∈ s
      · have : P.eval (tv i) = 0 := by
          rw [hP, Polynomial.eval_prod]
          apply prod_eq_zero (i := i) (mem_erase.mpr ⟨hij, his⟩)
          simp
        rw [this, mul_zero]
      · rw [hc i his, zero_mul]
    · intro h; exact absurd (mem_univ j) h
  have hne : P.eval (tv j) ≠ 0 := by
    rw [hP, Polynomial.eval_prod]
    apply prod_ne_zero_iff.mpr
    intro i hi
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (fun h => (mem_erase.mp hi).1 (tv_injective h).symm)
  have : c j * P.eval (tv j) = 0 := hsingle ▸ hsum
  simpa [hne] using this

/-- Affine form: zero total weight and zero weighted sum of moment points. -/
lemma moment_indep {m δ : ℕ} (s : Finset (Fin m)) (hs : s.card ≤ δ + 1)
    (c : Fin m → ℝ) (hc : ∀ i, i ∉ s → c i = 0)
    (h0 : ∑ i, c i = 0) (h1 : ∑ i, c i • momentPt δ i = 0) : c = 0 := by
  apply moment_indep_pow s hs c hc
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa using h0
  · have := congrFun h1 ⟨k - 1, by omega⟩
    rw [Finset.sum_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, momentPt, Pi.zero_apply] at this
    have hk' : k - 1 + 1 = k := by omega
    simpa [tv, hk'] using this

/-! ### Leaf 2: parity of the lowerTri sign -/

lemma prod_sign_parity {m : ℕ} (H : Finset (Fin m)) (h : Fin m) :
    0 < ∏ j ∈ H.erase h, (tv h - tv j) ↔ (H.filter (fun x => h < x)).card % 2 = 0 := by
  have hcard : (H.erase h).filter (fun x => h < x) = H.filter (fun x => h < x) := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_gt hlt, hx⟩, hlt⟩
  rw [← hcard, ← prod_filter_mul_prod_filter_not (H.erase h) (fun x => h < x)]
  have hpos : 0 < ∏ j ∈ (H.erase h).filter (fun x => ¬ h < x), (tv h - tv j) := by
    apply prod_pos
    intro j hj
    simp only [mem_filter, mem_erase, not_lt] at hj
    have : j < h := lt_of_le_of_ne hj.2 hj.1.1
    linarith [tv_lt this]
  have hneg : ∏ j ∈ (H.erase h).filter (fun x => h < x), (tv h - tv j) =
      (-1) ^ ((H.erase h).filter (fun x => h < x)).card *
        ∏ j ∈ (H.erase h).filter (fun x => h < x), (tv j - tv h) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  have hpos2 : 0 < ∏ j ∈ (H.erase h).filter (fun x => h < x), (tv j - tv h) :=
    prod_pos fun j hj => by
      simp only [mem_filter] at hj
      linarith [tv_lt hj.2]
  rw [hneg]
  rcases Nat.even_or_odd ((H.erase h).filter (fun x => h < x)).card with he | ho
  · rw [he.neg_one_pow, one_mul, Nat.even_iff.mp he]
    exact ⟨fun _ => rfl, fun _ => mul_pos hpos2 hpos⟩
  · rw [ho.neg_one_pow, Nat.odd_iff.mp ho]
    constructor
    · intro hp
      have := mul_pos hpos2 hpos
      nlinarith
    · intro h; exact absurd h (by norm_num)

/-! ### Leaf 3: Le2 → NoBadCircuit (forbidden circuit gives violating weights) -/

/-- The circuit weights `c_j = 1 / ∏_{i ≠ j} (t_j - t_i)` on `H`, zero off `H`. -/
noncomputable def cw {m : ℕ} (H : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ H then (∏ i ∈ H.erase j, (tv j - tv i))⁻¹ else 0

/-- Divided differences of `t^k` (Lagrange). -/
lemma cw_pow {m : ℕ} (H : Finset (Fin m)) (k : ℕ) (hk : k < H.card) :
    ∑ j, cw H j * tv j ^ k = if k = H.card - 1 then 1 else 0 := by
  have hinj : Set.InjOn tv (H : Set (Fin m)) := tv_injective.injOn
  have hdeg : (Polynomial.X ^ k : Polynomial ℝ).degree < H.card := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast hk
  have hL := Lagrange.coeff_eq_sum hinj hdeg
  rw [Polynomial.coeff_X_pow] at hL
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hL
  have e : ∑ j, cw H j * tv j ^ k = ∑ j ∈ H, tv j ^ k / ∏ i ∈ H.erase j, (tv j - tv i) := by
    rw [← sum_subset (subset_univ H) (fun j _ hj => by simp [cw, hj])]
    apply sum_congr rfl
    intro j hj
    simp only [cw, if_pos hj]
    ring
  rw [e, ← hL]
  split_ifs <;> first | rfl | omega

lemma cw_pos {m : ℕ} (H : Finset (Fin m)) (j : Fin m) (hj : j ∈ circuitSide H 0) :
    0 < cw H j := by
  simp only [circuitSide, mem_filter] at hj
  simp only [cw, if_pos hj.1]
  exact inv_pos.mpr ((prod_sign_parity H j).mpr hj.2)

lemma cw_neg {m : ℕ} (H : Finset (Fin m)) (j : Fin m) (hj : j ∈ circuitSide H 1) :
    cw H j < 0 := by
  simp only [circuitSide, mem_filter] at hj
  simp only [cw, if_pos hj.1]
  have hne : ∏ i ∈ H.erase j, (tv j - tv i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr fun h => (mem_erase.mp hi).1 (tv_injective h).symm
  have hnp : ¬ 0 < ∏ i ∈ H.erase j, (tv j - tv i) := fun hp => by
    have := (prod_sign_parity H j).mp hp
    omega
  exact inv_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hnp) hne)

lemma cw_nonpos {m : ℕ} (H : Finset (Fin m)) (j : Fin m) (hj : j ∉ circuitSide H 0) :
    cw H j ≤ 0 := by
  by_cases hH : j ∈ H
  · have h1 : j ∈ circuitSide H 1 := by
      simp only [circuitSide, mem_filter]
      refine ⟨hH, ?_⟩
      by_contra hc
      exact hj (by simp only [circuitSide, mem_filter]; exact ⟨hH, by omega⟩)
    exact (cw_neg H j h1).le
  · simp [cw, hH]

lemma cw_nonneg {m : ℕ} (H : Finset (Fin m)) (j : Fin m) (hj : j ∉ circuitSide H 1) :
    0 ≤ cw H j := by
  by_cases hH : j ∈ H
  · have h0 : j ∈ circuitSide H 0 := by
      simp only [circuitSide, mem_filter]
      refine ⟨hH, ?_⟩
      by_contra hc
      exact hj (by simp only [circuitSide, mem_filter]; exact ⟨hH, by omega⟩)
    exact (cw_pos H j h0).le
  · simp [cw, hH]

lemma le2_noBadCircuit {m δ : ℕ} {T U : Cells m} (hδ : 1 ≤ δ) (h : Le2 m δ T U) :
    NoBadCircuit δ T U := by
  rintro ⟨S, hS, R, hR, H, hH, h0, h1⟩
  set P := ∑ j, max (cw H j) 0 with hP
  have hne : H.Nonempty := card_pos.mp (by omega)
  have hmax : H.max' hne ∈ circuitSide H 0 := by
    simp only [circuitSide, mem_filter]
    refine ⟨max'_mem _ _, ?_⟩
    have : H.filter (fun x => H.max' hne < x) = ∅ :=
      filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (le_max' _ _ hx)
    rw [this]
    rfl
  have hPpos : 0 < P := by
    apply lt_of_lt_of_le (b := max (cw H (H.max' hne)) 0)
    · exact lt_max_of_lt_left (cw_pos H _ hmax)
    · exact single_le_sum (f := fun j => max (cw H j) 0) (fun j _ => le_max_right _ _)
        (mem_univ _)
  have hk : ∀ k ≤ δ + 1, ∑ j, cw H j * tv j ^ k = if k = δ + 1 then 1 else 0 := by
    intro k hk'
    rw [cw_pow H k (by rw [hH]; omega), hH, show δ + 2 - 1 = δ + 1 by omega]
  have key : ∀ x y : ℝ, max x 0 / P * y - max (-x) 0 / P * y = x * y / P := by
    intro x y
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
    congr 1
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  have hw0 : ∑ j, cw H j = 0 := by
    have := hk 0 (by omega)
    rw [if_neg (by omega)] at this
    simpa using this
  have hQ : ∑ j, max (-cw H j) 0 = P := by
    have : ∑ j, (max (cw H j) 0 - max (-cw H j) 0) = ∑ j, cw H j := by
      apply sum_congr rfl
      intro j _
      rcases le_total (cw H j) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    rw [sum_sub_distrib, hw0] at this
    linarith
  have ha : IsBary S (fun j => max (cw H j) 0 / P) := by
    refine ⟨fun i => div_nonneg (le_max_right _ _) hPpos.le, fun i hi => ?_, ?_⟩
    · have : cw H i ≤ 0 := cw_nonpos H i (fun h' => hi (h0 h'))
      simp only [max_eq_right this, zero_div]
    · rw [← sum_div, div_self hPpos.ne']
  have hb : IsBary R (fun j => max (-cw H j) 0 / P) := by
    refine ⟨fun i => div_nonneg (le_max_right _ _) hPpos.le, fun i hi => ?_, ?_⟩
    · have : -cw H i ≤ 0 := by linarith [cw_nonneg H i (fun h' => hi (h1 h'))]
      simp only [max_eq_right this, zero_div]
    · rw [← sum_div, hQ, div_self hPpos.ne']
  have hmom : ∑ i, (max (cw H i) 0 / P) • momentPt δ i
      = ∑ i, (max (-cw H i) 0 / P) • momentPt δ i := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, momentPt]
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp only [key]
    rw [← sum_div]
    have := hk (k.val + 1) (by have := k.2; omega)
    rw [if_neg (by have := k.2; omega)] at this
    simp only [tv] at this
    rw [this, zero_div]
  have hle := h S hS R hR _ _ ha hb hmom
  have hgt : ∑ i, max (-cw H i) 0 / P * liftHeight δ i
      < ∑ i, max (cw H i) 0 / P * liftHeight δ i := by
    rw [← sub_pos, ← sum_sub_distrib]
    simp only [key]
    rw [← sum_div]
    have := hk (δ + 1) le_rfl
    rw [if_pos rfl] at this
    simp only [tv] at this
    simp only [liftHeight]
    rw [this]
    exact div_pos one_pos hPpos
  linarith

/-! ### NoBadCircuit → Le2 -/

lemma tv_pos {m : ℕ} (j : Fin m) : 0 < tv j := by
  unfold tv; positivity

lemma exists_pos_of_height {m n : ℕ} (d : Fin m → ℝ) (h : 0 < ∑ j, d j * tv j ^ n) :
    ∃ j, 0 < d j := by
  by_contra hc
  push_neg at hc
  have : ∑ j, d j * tv j ^ n ≤ 0 := sum_nonpos fun j _ => by
    have := hc j
    have := pow_nonneg (tv_pos j).le n
    nlinarith
  linarith

/-- Sign changes: a vector annihilating `t^0, …, t^(n-1)` with positive `t^n`-moment has an
alternating chain of `n + 1` support points whose top point is positive. -/
lemma altChain {m : ℕ} (n : ℕ) : ∀ d : Fin m → ℝ, (∀ k < n, ∑ j, d j * tv j ^ k = 0) →
    0 < ∑ j, d j * tv j ^ n →
    ∃ H : Finset (Fin m), H.card = n + 1 ∧
      (∀ j ∈ H, (H.filter (fun x => j < x)).card % 2 = 0 → 0 < d j) ∧
      (∀ j ∈ H, (H.filter (fun x => j < x)).card % 2 = 1 → d j < 0) := by
  induction n with
  | zero =>
    intro d _ hh
    obtain ⟨j, hj⟩ := exists_pos_of_height d hh
    refine ⟨{j}, card_singleton j, ?_, ?_⟩
    · intro i hi _
      rw [mem_singleton] at hi
      subst hi
      exact hj
    · intro i hi hodd
      rw [mem_singleton] at hi
      rw [hi] at hodd
      have h0 : ({j} : Finset (Fin m)).filter (fun x => j < x) = ∅ :=
        filter_eq_empty_iff.mpr fun x hx => by
          rw [mem_singleton] at hx
          rw [hx]
          exact lt_irrefl _
      rw [h0] at hodd
      exact absurd hodd (by norm_num)
  | succ n ih =>
    intro d hmom hh
    obtain ⟨j0, hj0⟩ := exists_pos_of_height d hh
    obtain ⟨r, hrpos, habove⟩ : ∃ r, 0 < d r ∧ ∀ j, r < j → d j ≤ 0 := by
      have hne : (univ.filter (fun j => 0 < d j)).Nonempty := ⟨j0, by simp [hj0]⟩
      refine ⟨_, (mem_filter.mp (max'_mem _ hne)).2, fun j hj => ?_⟩
      by_contra hc
      push_neg at hc
      exact absurd hj (not_lt.mpr (le_max' _ j (by simp [hc])))
    have he_mom : ∀ k, ∑ j, d j * (tv j - tv r) * tv j ^ k
        = ∑ j, d j * tv j ^ (k + 1) - tv r * ∑ j, d j * tv j ^ k := by
      intro k
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    obtain ⟨H', hcard, hpos, hneg⟩ := ih (fun j => d j * (tv j - tv r))
      (fun k hk => by
        rw [he_mom, hmom k (by omega), hmom (k + 1) (by omega)]
        ring)
      (by
        rw [he_mom, hmom n (by omega)]
        simpa using hh)
    have hH'ne : H'.Nonempty := card_pos.mp (by omega)
    have hlt : ∀ j ∈ H', j < r := by
      intro j hj
      have hg := H'.max'_mem hH'ne
      have hgtop : (H'.filter (fun x => H'.max' hH'ne < x)).card % 2 = 0 := by
        have : H'.filter (fun x => H'.max' hH'ne < x) = ∅ :=
          filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (le_max' _ _ hx)
        rw [this]
        rfl
      have hepos : 0 < d (H'.max' hH'ne) * (tv (H'.max' hH'ne) - tv r) := hpos _ hg hgtop
      have hgr : H'.max' hH'ne < r := by
        by_contra hc
        push_neg at hc
        rcases hc.lt_or_eq with hc | hc
        · have h1 := habove _ hc
          have h2 : 0 ≤ tv (H'.max' hH'ne) - tv r := by linarith [tv_lt hc]
          nlinarith
        · rw [← hc, sub_self, mul_zero] at hepos
          exact lt_irrefl _ hepos
      exact lt_of_le_of_lt (le_max' _ _ hj) hgr
    have hrH' : r ∉ H' := fun h => lt_irrefl _ (hlt r h)
    have hfil_r : ((insert r H').filter (fun x => r < x)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact lt_irrefl _
      · exact not_lt.mpr (hlt x hx).le
    have hfil_j : ∀ j ∈ H', ((insert r H').filter (fun x => j < x)).card
        = (H'.filter (fun x => j < x)).card + 1 := by
      intro j hj
      rw [filter_insert, if_pos (hlt j hj),
        card_insert_of_notMem (fun h => hrH' (mem_filter.mp h).1)]
    have hsign : ∀ j ∈ H', tv j - tv r < 0 := fun j hj => by linarith [tv_lt (hlt j hj)]
    refine ⟨insert r H', by rw [card_insert_of_notMem hrH', hcard], ?_, ?_⟩
    · intro j hj hpar
      rcases mem_insert.mp hj with rfl | hj'
      · exact hrpos
      · rw [hfil_j j hj'] at hpar
        have h1 : d j * (tv j - tv r) < 0 := hneg j hj' (by omega)
        have h2 := hsign j hj'
        nlinarith
    · intro j hj hpar
      rcases mem_insert.mp hj with rfl | hj'
      · rw [hfil_r] at hpar
        exact absurd hpar (by norm_num)
      · rw [hfil_j j hj'] at hpar
        have h1 : 0 < d j * (tv j - tv r) := hpos j hj' (by omega)
        have h2 := hsign j hj'
        nlinarith

lemma noBadCircuit_le2 {m δ : ℕ} {T U : Cells m} (h : NoBadCircuit δ T U) :
    Le2 m δ T U := by
  intro σ hσ σ' hσ' a b ha hb hab
  by_contra hlt
  push_neg at hlt
  apply h
  have hmom : ∀ k < δ + 1, ∑ j, (a j - b j) * tv j ^ k = 0 := by
    intro k hk
    simp only [sub_mul, sum_sub_distrib]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero, mul_one, ha.2.2, hb.2.2, sub_self]
    · have hk' : k - 1 + 1 = k := by omega
      have h2 := congrFun hab ⟨k - 1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, momentPt, hk'] at h2
      simp only [tv]
      linarith
  have hh : 0 < ∑ j, (a j - b j) * tv j ^ (δ + 1) := by
    simp only [sub_mul, sum_sub_distrib, tv]
    simp only [liftHeight] at hlt
    linarith
  obtain ⟨H, hcard, hpos, hneg⟩ := altChain (δ + 1) (fun j => a j - b j) hmom hh
  refine ⟨σ, hσ, σ', hσ', H, hcard, ?_, ?_⟩
  · intro j hj
    simp only [circuitSide, mem_filter] at hj
    have h1 : 0 < a j - b j := hpos j hj.1 hj.2
    by_contra hns
    have h2 := ha.2.1 j hns
    have h3 := hb.1 j
    linarith
  · intro j hj
    simp only [circuitSide, mem_filter] at hj
    have h1 : a j - b j < 0 := hneg j hj.1 hj.2
    by_contra hns
    have h2 := hb.2.1 j hns
    have h3 := ha.1 j
    linarith

variable {m δ : ℕ} {T U : Cells m}

theorem circuitCriterion (hδ : 1 ≤ δ) :
    Le2 m δ T U ↔ NoBadCircuit δ T U :=
  ⟨le2_noBadCircuit hδ, noBadCircuit_le2⟩

lemma bary_mem_simplexHull {m δ : ℕ} {σ : Finset (Fin m)} {a : Fin m → ℝ} (ha : IsBary σ a) :
    ∑ i, a i • momentPt δ i ∈ simplexHull δ σ := by
  have e : ∑ i, a i • momentPt δ i = ∑ i ∈ σ, a i • momentPt δ i :=
    (sum_subset (subset_univ σ) (fun j _ hj => by simp [ha.2.1 j hj])).symm
  rw [e]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => ha.1 i)
  · rw [sum_subset (subset_univ σ) (fun j _ hj => ha.2.1 j hj)]
    exact ha.2.2
  · intro i hi
    exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩

lemma simplexHull_bary {m δ : ℕ} {σ : Finset (Fin m)} {x : Fin δ → ℝ}
    (hx : x ∈ simplexHull δ σ) : ∃ a, IsBary σ a ∧ ∑ i, a i • momentPt δ i = x := by
  classical
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hx⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose g hg using hz
  refine ⟨fun j => ∑ i, if g i = j then w i else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact sum_nonneg fun i _ => by split_ifs <;> simp [hw0 i]
  · intro j hj
    apply sum_eq_zero
    intro i _
    rw [if_neg]
    rintro rfl
    exact hj (hg i).1
  · rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true]
    exact hw1
  · simp only [sum_smul]
    rw [sum_comm]
    rw [← hx]
    apply sum_congr rfl
    intro i _
    simp only [ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true]
    rw [(hg i).2]

lemma bary_unique {m δ : ℕ} {σ : Finset (Fin m)} (hσ : σ.card = δ + 1) {a c : Fin m → ℝ}
    (ha : IsBary σ a) (hc : IsBary σ c)
    (h : ∑ i, a i • momentPt δ i = ∑ i, c i • momentPt δ i) : a = c := by
  have := moment_indep σ hσ.le (fun i => a i - c i)
    (fun i hi => by simp [ha.2.1 i hi, hc.2.1 i hi])
    (by rw [sum_sub_distrib, ha.2.2, hc.2.2, sub_self])
    (by simp only [sub_smul, sum_sub_distrib, h, sub_self])
  funext i
  have := congrFun this i
  simp only [Pi.zero_apply] at this
  linarith

lemma isBary_inter_left {m : ℕ} {σ τ : Finset (Fin m)} {c : Fin m → ℝ} (hc : IsBary (σ ∩ τ) c) :
    IsBary σ c := ⟨hc.1, fun i hi => hc.2.1 i (fun h => hi (mem_inter.mp h).1), hc.2.2⟩

lemma isBary_inter_right {m : ℕ} {σ τ : Finset (Fin m)} {c : Fin m → ℝ}
    (hc : IsBary (σ ∩ τ) c) : IsBary τ c :=
  ⟨hc.1, fun i hi => hc.2.1 i (fun h => hi (mem_inter.mp h).2), hc.2.2⟩

lemma isBary_mono {m : ℕ} {σ τ : Finset (Fin m)} {c : Fin m → ℝ} (h : σ ⊆ τ) (hc : IsBary σ c) :
    IsBary τ c := ⟨hc.1, fun i hi => hc.2.1 i (fun h' => hi (h h')), hc.2.2⟩

/-- Two cells of one triangulation: barycentric representations of a common point agree. -/
lemma same_cells_eq {m δ : ℕ} {T : Cells m} (hT : IsTriangulation m δ T) {σ σ' : Finset (Fin m)}
    (hσ : σ ∈ T) (hσ' : σ' ∈ T) {a b : Fin m → ℝ} (ha : IsBary σ a) (hb : IsBary σ' b)
    (hx : ∑ i, a i • momentPt δ i = ∑ i, b i • momentPt δ i) : a = b := by
  have hxa := bary_mem_simplexHull (δ := δ) ha
  have hxb := bary_mem_simplexHull (δ := δ) hb
  rw [hx] at hxa
  have hin : ∑ i, b i • momentPt δ i ∈ simplexHull δ (σ ∩ σ') := by
    rw [← hT.2.2 _ hσ _ hσ']
    exact ⟨hxa, hxb⟩
  obtain ⟨c, hc, hcx⟩ := simplexHull_bary hin
  have h1 := bary_unique (hT.1 _ hσ) ha (isBary_inter_left hc) (hx.trans hcx.symm)
  have h2 := bary_unique (hT.1 _ hσ') hb (isBary_inter_right hc) hcx.symm
  rw [h1, h2]

lemma cw_shift {m δ : ℕ} (H : Finset (Fin m)) (hH : H.card = δ + 2) (b : Fin m → ℝ) (t : ℝ) :
    ∑ i, (b i - t * cw H i) • momentPt δ i = ∑ i, b i • momentPt δ i ∧
    ∑ i, (b i - t * cw H i) = ∑ i, b i ∧
    ∑ i, (b i - t * cw H i) * liftHeight δ i = ∑ i, b i * liftHeight δ i - t := by
  have h0 := cw_pow H 0 (by omega)
  rw [if_neg (by omega)] at h0
  have h1 := cw_pow H (δ + 1) (by omega)
  rw [if_pos (by omega)] at h1
  refine ⟨?_, ?_, ?_⟩
  · funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, momentPt, sub_mul, sum_sub_distrib]
    have := cw_pow H (k.val + 1) (by have := k.2; omega)
    rw [if_neg (by have := k.2; omega)] at this
    simp only [tv] at this
    have e : ∑ i, t * cw H i * ((i : ℕ) + 1 : ℝ) ^ (k.val + 1)
        = t * ∑ i, cw H i * ((i : ℕ) + 1 : ℝ) ^ (k.val + 1) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [e, this, mul_zero, sub_zero]
  · rw [sum_sub_distrib, ← mul_sum]
    simp only [pow_zero, mul_one] at h0
    rw [h0, mul_zero, sub_zero]
  · simp only [sub_mul, sum_sub_distrib]
    have e : ∑ i, t * cw H i * liftHeight δ i = t * ∑ i, cw H i * tv i ^ (δ + 1) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; simp only [liftHeight, tv]; ring
    rw [e, h1, mul_one]

/-- Lower cells cover the circuit, from below: any representation on `H` can be moved down. -/
lemma lower_cover {m δ : ℕ} (H : Finset (Fin m)) (hH : H.card = δ + 2) (b : Fin m → ℝ)
    (hb : IsBary H b) : ∃ h0 ∈ circuitSide H 0, ∃ c, IsBary (H.erase h0) c ∧
      ∑ i, c i • momentPt δ i = ∑ i, b i • momentPt δ i ∧
      ∑ i, c i * liftHeight δ i ≤ ∑ i, b i * liftHeight δ i := by
  have hne : (circuitSide H 0).Nonempty := by
    have hHne : H.Nonempty := card_pos.mp (by omega)
    refine ⟨H.max' hHne, ?_⟩
    simp only [circuitSide, mem_filter]
    refine ⟨max'_mem _ _, ?_⟩
    have : H.filter (fun x => H.max' hHne < x) = ∅ :=
      filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (le_max' _ _ hx)
    rw [this]
    rfl
  obtain ⟨h0, hh0, hmin⟩ := exists_min_image (circuitSide H 0) (fun i => b i / cw H i) hne
  set t := b h0 / cw H h0 with ht
  have htnn : 0 ≤ t := div_nonneg (hb.1 h0) (cw_pos H h0 hh0).le
  obtain ⟨e1, e2, e3⟩ := cw_shift (δ := δ) H hH b t
  refine ⟨h0, hh0, fun i => b i - t * cw H i, ⟨fun i => ?_, fun i hi => ?_, ?_⟩, e1, ?_⟩
  · by_cases hi0 : i ∈ circuitSide H 0
    · have := hmin i hi0
      have hc := cw_pos H i hi0
      have := (le_div_iff₀ hc).mp this
      linarith
    · have := cw_nonpos H i hi0
      have := hb.1 i
      nlinarith
  · rcases eq_or_ne i h0 with rfl | hne'
    · simp only [ht]
      field_simp [(cw_pos H i hh0).ne']
      ring
    · have hiH : i ∉ H := fun h => hi (mem_erase.mpr ⟨hne', h⟩)
      simp [hb.2.1 i hiH, cw, hiH]
  · rw [e2, hb.2.2]
  · rw [e3]
    linarith

/-- Upper cells cover the circuit, from above. -/
lemma upper_cover {m δ : ℕ} (H : Finset (Fin m)) (hH : H.card = δ + 2) (b : Fin m → ℝ)
    (hb : IsBary H b) : ∃ h1 ∈ circuitSide H 1, ∃ c, IsBary (H.erase h1) c ∧
      ∑ i, c i • momentPt δ i = ∑ i, b i • momentPt δ i ∧
      ∑ i, b i * liftHeight δ i ≤ ∑ i, c i * liftHeight δ i := by
  have hne : (circuitSide H 1).Nonempty := by
    have hHne : H.Nonempty := card_pos.mp (by omega)
    have h2 : (H.erase (H.max' hHne)).Nonempty := by
      rw [← card_pos, card_erase_of_mem (max'_mem _ _)]; omega
    set g := H.max' hHne with hg
    refine ⟨(H.erase g).max' h2, ?_⟩
    have hmem := max'_mem _ h2
    simp only [circuitSide, mem_filter]
    refine ⟨(mem_erase.mp hmem).2, ?_⟩
    have : H.filter (fun x => (H.erase g).max' h2 < x) = {g} := by
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hx, hlt⟩
        by_contra hxg
        exact absurd hlt (not_lt.mpr (le_max' _ _ (mem_erase.mpr ⟨hxg, hx⟩)))
      · rintro rfl
        refine ⟨max'_mem _ _, ?_⟩
        exact lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hmem).2) (mem_erase.mp hmem).1
    rw [this, card_singleton]
  obtain ⟨h1, hh1, hmax⟩ := exists_max_image (circuitSide H 1) (fun i => b i / cw H i) hne
  set t := b h1 / cw H h1 with ht
  have htnp : t ≤ 0 := div_nonpos_of_nonneg_of_nonpos (hb.1 h1) (cw_neg H h1 hh1).le
  obtain ⟨e1, e2, e3⟩ := cw_shift (δ := δ) H hH b t
  refine ⟨h1, hh1, fun i => b i - t * cw H i, ⟨fun i => ?_, fun i hi => ?_, ?_⟩, e1, ?_⟩
  · by_cases hi1 : i ∈ circuitSide H 1
    · have := hmax i hi1
      have hc := cw_neg H i hi1
      have := (div_le_iff_of_neg hc).mp this
      linarith
    · have := cw_nonneg H i hi1
      have := hb.1 i
      nlinarith
  · rcases eq_or_ne i h1 with rfl | hne'
    · simp only [ht]
      field_simp [(cw_neg H i hh1).ne]
      ring
    · have hiH : i ∉ H := fun h => hi (mem_erase.mpr ⟨hne', h⟩)
      simp [hb.2.1 i hiH, cw, hiH]
  · rw [e2, hb.2.2]
  · rw [e3]
    linarith

lemma erase_subset_of_mem_tri {m : ℕ} {H : Finset (Fin m)} {τ : Finset (Fin m)} (p : ℕ)
    (hτ : τ ∈ (circuitSide H p).image (fun h => H.erase h)) : τ ⊆ H := by
  obtain ⟨h, _, rfl⟩ := mem_image.mp hτ
  exact erase_subset _ _

/-- One increasing flip raises the section: `Le2 T T'`. -/
lemma flip_le2 {m δ : ℕ} {T T' : Cells m} (hT : IsTriangulation m δ T) (hf : IncFlip m δ T T') :
    Le2 m δ T T' := by
  obtain ⟨H, hH, hL, rfl⟩ := hf
  intro σ hσ σ' hσ' a b ha hb hx
  rcases mem_union.mp hσ' with hold | hup
  · rw [same_cells_eq hT hσ (mem_sdiff.mp hold).1 ha hb hx]
  · have hbH : IsBary H b := isBary_mono (erase_subset_of_mem_tri 1 hup) hb
    obtain ⟨h0, hh0, c, hc, hcx, hcle⟩ := lower_cover H hH b hbH
    have hσ0 : H.erase h0 ∈ T := hL (mem_image.mpr ⟨h0, hh0, rfl⟩)
    rw [same_cells_eq hT hσ hσ0 ha hc (hx.trans hcx.symm)]
    exact hcle

lemma le2_refl {m δ : ℕ} {T : Cells m} (hT : IsTriangulation m δ T) : Le2 m δ T T := by
  intro σ hσ σ' hσ' a b ha hb hx
  rw [same_cells_eq hT hσ hσ' ha hb hx]

lemma le2_trans {m δ : ℕ} {T T' T'' : Cells m} (hT : IsTriangulation m δ T)
    (hT' : IsTriangulation m δ T') (h1 : Le2 m δ T T') (h2 : Le2 m δ T' T'') : Le2 m δ T T'' := by
  intro σ hσ σ'' hσ'' a b ha hb hx
  have hxT : ∑ i, a i • momentPt δ i ∈ cyclicPolytope m δ := by
    rw [← hT.2.1]
    exact Set.mem_iUnion₂.mpr ⟨σ, hσ, bary_mem_simplexHull ha⟩
  rw [← hT'.2.1] at hxT
  obtain ⟨σ', hσ', hxσ'⟩ := Set.mem_iUnion₂.mp hxT
  obtain ⟨e, he, hex⟩ := simplexHull_bary hxσ'
  exact (h1 σ hσ σ' hσ' a e ha he hex.symm).trans (h2 σ' hσ' σ'' hσ'' e b he hb (hex.trans hx))

lemma mom_of_eq {m δ : ℕ} {σ σ' : Finset (Fin m)} {a b : Fin m → ℝ} (ha : IsBary σ a)
    (hb : IsBary σ' b) (hab : ∑ i, a i • momentPt δ i = ∑ i, b i • momentPt δ i) :
    ∀ k ≤ δ, ∑ j, (a j - b j) * tv j ^ k = 0 := by
  intro k hk
  simp only [sub_mul, sum_sub_distrib]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [pow_zero, mul_one, ha.2.2, hb.2.2, sub_self]
  · have hk' : k - 1 + 1 = k := by omega
    have h2 := congrFun hab ⟨k - 1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, momentPt, hk'] at h2
    simp only [tv]
    linarith

/-- The kernel of the moment map on `H` is spanned by the circuit weights. -/
lemma kernel_cw {m δ : ℕ} (H : Finset (Fin m)) (hH : H.card = δ + 2) (d : Fin m → ℝ)
    (hd : ∀ i, i ∉ H → d i = 0) (hmom : ∀ k ≤ δ, ∑ j, d j * tv j ^ k = 0) :
    ∀ i, d i = (∑ j, d j * tv j ^ (δ + 1)) * cw H i := by
  set lam := ∑ j, d j * tv j ^ (δ + 1) with hlam
  have e : ∀ k, ∑ i, (d i - lam * cw H i) * tv i ^ k
      = ∑ i, d i * tv i ^ k - lam * ∑ i, cw H i * tv i ^ k := fun k => by
    rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  have := moment_indep_pow (δ := δ + 1) H (by omega) (fun i => d i - lam * cw H i)
    (fun i hi => by simp [hd i hi, cw, hi]) (fun k hk => by
      rw [e, cw_pow H k (by omega)]
      rcases Nat.lt_or_ge k (δ + 1) with hk' | hk'
      · rw [if_neg (by omega), hmom k (by omega)]; ring
      · rw [if_pos (by omega), show k = δ + 1 by omega]; ring)
  intro i
  have := congrFun this i
  simp only [Pi.zero_apply] at this
  linarith

/-- Two upper cells of one circuit: representations of a common point agree. -/
lemma upper_upper {m δ : ℕ} (H : Finset (Fin m)) (hH : H.card = δ + 2) {h h' : Fin m}
    (hh : h ∈ circuitSide H 1) (hh' : h' ∈ circuitSide H 1) {b b' : Fin m → ℝ}
    (hb : IsBary (H.erase h) b) (hb' : IsBary (H.erase h') b')
    (hx : ∑ i, b i • momentPt δ i = ∑ i, b' i • momentPt δ i) : b = b' := by
  have hk := kernel_cw H hH (fun i => b i - b' i)
    (fun i hi => by
      rw [hb.2.1 i (fun h2 => hi (mem_erase.mp h2).2), hb'.2.1 i (fun h2 => hi (mem_erase.mp h2).2),
        sub_zero])
    (mom_of_eq hb hb' hx)
  set lam := ∑ j, (fun i => b i - b' i) j * tv j ^ (δ + 1)
  have e1 := hk h
  have e2 := hk h'
  rw [hb.2.1 h (by simp)] at e1
  rw [hb'.2.1 h' (by simp)] at e2
  have c1 := cw_neg H h hh
  have c2 := cw_neg H h' hh'
  have p1 := hb'.1 h
  have p2 := hb.1 h'
  have hlam : lam = 0 := by nlinarith
  funext i
  have := hk i
  rw [hlam, zero_mul] at this
  linarith

/-- Affine coordinates of any moment point with respect to `δ + 1` moment points (Lagrange). -/
lemma affine_coords {m δ : ℕ} (s : Finset (Fin m)) (hs : s.card = δ + 1) (v : Fin m) :
    ∃ β : Fin m → ℝ, (∀ i, i ∉ s → β i = 0) ∧ ∑ i, β i = 1 ∧
      ∑ i, β i • momentPt δ i = momentPt δ v := by
  have hinj : Set.InjOn tv (s : Set (Fin m)) := tv_injective.injOn
  have key : ∀ k ≤ δ, ∑ i, (if i ∈ s then (Lagrange.basis s tv i).eval (tv v) else 0) * tv i ^ k
      = tv v ^ k := by
    intro k hk
    have hdeg : (Polynomial.X ^ k : Polynomial ℝ).degree < s.card := by
      rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : k < s.card)
    have h := congrArg (Polynomial.eval (tv v)) (Lagrange.eq_interpolate hinj hdeg)
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at h
    rw [h, ← sum_subset (subset_univ s) (fun i _ hi => by simp [hi])]
    apply sum_congr rfl
    intro i hi
    rw [if_pos hi]
    ring
  refine ⟨fun i => if i ∈ s then (Lagrange.basis s tv i).eval (tv v) else 0,
    fun i hi => by simp [hi], ?_, ?_⟩
  · have := key 0 (by omega)
    simpa using this
  · funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, momentPt]
    have := key (k.val + 1) (by have := k.2; omega)
    simpa [tv] using this

/-- A cell of the triangulation containing the negative side of a circuit whose lower
triangulation is in `T` is itself a lower cell. -/
lemma spine_contra {m δ : ℕ} {T : Cells m} (hT : IsTriangulation m δ T)
    {H : Finset (Fin m)} (hH : H.card = δ + 2) (hL : lowerTri H ⊆ T) {ρ : Finset (Fin m)}
    (hρ : ρ ∈ T) (hs : circuitSide H 1 ⊆ ρ) : ρ ∈ lowerTri H := by
  have hρc := hT.1 ρ hρ
  -- the side-1 weights
  set P := ∑ j, max (cw H j) 0 with hP
  have hHne : H.Nonempty := card_pos.mp (by omega)
  have hmax : H.max' hHne ∈ circuitSide H 0 := by
    simp only [circuitSide, mem_filter]
    refine ⟨max'_mem _ _, ?_⟩
    have : H.filter (fun x => H.max' hHne < x) = ∅ :=
      filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (le_max' _ _ hx)
    rw [this]
    rfl
  have hPpos : 0 < P := by
    apply lt_of_lt_of_le (b := max (cw H (H.max' hHne)) 0)
    · exact lt_max_of_lt_left (cw_pos H _ hmax)
    · exact single_le_sum (f := fun j => max (cw H j) 0) (fun j _ => le_max_right _ _)
        (mem_univ _)
  have hw0 : ∑ j, cw H j = 0 := by
    have := cw_pow H 0 (by omega)
    rw [if_neg (by omega)] at this
    simpa using this
  have hQ : ∑ j, max (-cw H j) 0 = P := by
    have : ∑ j, (max (cw H j) 0 - max (-cw H j) 0) = ∑ j, cw H j := by
      apply sum_congr rfl
      intro j _
      rcases le_total (cw H j) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    rw [sum_sub_distrib, hw0] at this
    linarith
  set a1 : Fin m → ℝ := fun j => max (-cw H j) 0 / P with ha1def
  set α : Fin m → ℝ := fun j => |cw H j| / (2 * P) with hαdef
  have hαa1 : ∀ j, α j = a1 j - (-(1 / (2 * P))) * cw H j := by
    intro j
    simp only [hαdef, ha1def]
    rcases le_total (cw H j) 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_left (by linarith)]; field_simp; ring
    · rw [abs_of_nonneg hx, max_eq_right (by linarith)]; field_simp; ring
  obtain ⟨eα1, eα2, -⟩ := cw_shift (δ := δ) H hH a1 (-(1 / (2 * P)))
  have hαpt : ∑ i, α i • momentPt δ i = ∑ i, a1 i • momentPt δ i := by
    rw [← eα1]; exact sum_congr rfl fun j _ => by rw [hαa1 j]
  have ha1sum : ∑ j, a1 j = 1 := by
    simp only [ha1def]; rw [← sum_div, hQ, div_self hPpos.ne']
  have hαsum : ∑ j, α j = 1 := by
    rw [← ha1sum, ← eα2]; exact sum_congr rfl fun j _ => by rw [hαa1 j]
  have hαpos : ∀ j ∈ H, 0 < α j := by
    intro j hj
    simp only [hαdef]
    apply div_pos _ (by linarith)
    apply abs_pos.mpr
    simp only [cw, if_pos hj]
    apply inv_ne_zero
    exact prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr fun h => (mem_erase.mp hi).1 (tv_injective h).symm
  have hα0 : ∀ j, j ∉ H → α j = 0 := fun j hj => by simp [hαdef, cw, hj]
  have ha1nn : ∀ j, 0 ≤ a1 j := fun j => div_nonneg (le_max_right _ _) hPpos.le
  have ha1supp : ∀ j, j ∉ ρ → a1 j = 0 := by
    intro j hj
    have : j ∉ circuitSide H 1 := fun h => hj (hs h)
    have := cw_nonneg H j this
    simp only [ha1def, max_eq_right (by linarith : -cw H j ≤ 0), zero_div]
  -- affine coordinates of the vertices of ρ on the lower cell σ0 = H \ max
  set σ0 := H.erase (H.max' hHne)
  have hσ0c : σ0.card = δ + 1 := by rw [card_erase_of_mem (max'_mem _ _)]; omega
  choose β hβ0 hβ1 hβp using fun v : Fin m => affine_coords (δ := δ) σ0 hσ0c v
  set u : Fin m → ℝ := fun i => if i ∈ ρ then 1 / ((δ : ℝ) + 1) else 0 with hudef
  set γ : Fin m → ℝ := fun i => ∑ v, u v * β v i with hγdef
  have hupt : ∑ i, γ i • momentPt δ i = ∑ i, u i • momentPt δ i := by
    simp only [hγdef, sum_smul, mul_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [← smul_sum, hβp v]
  have husum : ∑ i, u i = 1 := by
    simp only [hudef]
    rw [sum_ite_mem, univ_inter, sum_const, hρc, nsmul_eq_mul]
    push_cast
    field_simp
  have hγsum : ∑ i, γ i = 1 := by
    simp only [hγdef]
    rw [sum_comm]
    simp only [← mul_sum, hβ1, mul_one]
    exact husum
  have hγ0 : ∀ i, i ∉ H → γ i = 0 := by
    intro i hi
    simp only [hγdef]
    apply sum_eq_zero
    intro v _
    rw [hβ0 v i (fun h => hi (mem_erase.mp h).2), mul_zero]
  -- choose ε
  set G := ∑ i, |γ i| + 1 with hG
  have hGpos : 0 < G := by positivity
  obtain ⟨jm, hjm, hjmin⟩ := exists_min_image H α hHne
  set am := α jm
  have hampos : 0 < am := hαpos jm hjm
  set ε := am / (am + G) with hε
  have hεpos : 0 < ε := div_pos hampos (by linarith)
  have hεlt : ε < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hγle : ∀ i, -G ≤ γ i := by
    intro i
    have h1 : |γ i| ≤ ∑ j, |γ j| := single_le_sum (f := fun j => |γ j|) (fun j _ => abs_nonneg _)
      (mem_univ i)
    have := neg_abs_le (γ i)
    linarith
  set R : Fin m → ℝ := fun i => (1 - ε) * α i + ε * γ i with hRdef
  have hRbary : IsBary H R := by
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases hi : i ∈ H
      · have h1 : am ≤ α i := hjmin i hi
        have h2 := hγle i
        have key : (1 - ε) * am - ε * G = 0 := by
          simp only [hε]; field_simp; ring
        simp only [hRdef]
        nlinarith
      · simp only [hRdef, hα0 i hi, hγ0 i hi]; ring_nf; exact le_refl _
    · simp only [hRdef, hα0 i hi, hγ0 i hi]; ring
    · simp only [hRdef, sum_add_distrib, ← mul_sum, hαsum, hγsum]; ring
  set w : Fin m → ℝ := fun i => (1 - ε) * a1 i + ε * u i with hwdef
  have hwbary : IsBary ρ w := by
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · have := ha1nn i
      have : 0 ≤ u i := by simp only [hudef]; split_ifs <;> positivity
      simp only [hwdef]; nlinarith
    · simp only [hwdef, ha1supp i hi, hudef, if_neg hi]; ring
    · simp only [hwdef, sum_add_distrib, ← mul_sum, ha1sum, husum]; ring
  have hwpos : ∀ i ∈ ρ, 0 < w i := by
    intro i hi
    have := ha1nn i
    have hu : u i = 1 / ((δ : ℝ) + 1) := by simp [hudef, hi]
    simp only [hwdef, hu]
    have : 0 < ε * (1 / ((δ : ℝ) + 1)) := by positivity
    nlinarith
  have hpt : ∑ i, R i • momentPt δ i = ∑ i, w i • momentPt δ i := by
    simp only [hRdef, hwdef, add_smul, mul_smul, sum_add_distrib, ← smul_sum, hαpt, hupt]
  obtain ⟨h0, hh0, c, hc, hcx, -⟩ := lower_cover H hH R hRbary
  have hσ : H.erase h0 ∈ T := hL (mem_image.mpr ⟨h0, hh0, rfl⟩)
  have hwc := same_cells_eq hT hρ hσ hwbary hc (by rw [hcx, hpt])
  have hsub : ρ ⊆ H.erase h0 := by
    intro i hi
    by_contra hni
    have := hc.2.1 i hni
    rw [← hwc] at this
    linarith [hwpos i hi]
  have hcard : (H.erase h0).card = δ + 1 := by
    rw [card_erase_of_mem (mem_filter.mp hh0).1]; omega
  have : ρ = H.erase h0 := eq_of_subset_of_card_le hsub (by rw [hcard, hρc])
  rw [this]
  exact mem_image.mpr ⟨h0, hh0, rfl⟩

/-- W6c: an old cell and an upper cell of the flip: representations of a common point agree. -/
lemma old_upper {m δ : ℕ} {T : Cells m} (hT : IsTriangulation m δ T)
    {H : Finset (Fin m)} (hH : H.card = δ + 2) (hL : lowerTri H ⊆ T) {ρ : Finset (Fin m)}
    (hρ : ρ ∈ T) (hρL : ρ ∉ lowerTri H) {h1 : Fin m} (hh1 : h1 ∈ circuitSide H 1)
    {r b : Fin m → ℝ} (hr : IsBary ρ r) (hb : IsBary (H.erase h1) b)
    (hx : ∑ i, r i • momentPt δ i = ∑ i, b i • momentPt δ i) : r = b := by
  have hbH : IsBary H b := isBary_mono (erase_subset _ _) hb
  obtain ⟨h0, hh0, c, hc, hcx, hcle⟩ := lower_cover H hH b hbH
  have hσ0 : H.erase h0 ∈ T := hL (mem_image.mpr ⟨h0, hh0, rfl⟩)
  have hrc := same_cells_eq hT hρ hσ0 hr hc (hx.trans hcx.symm)
  have hcH : IsBary H c := isBary_mono (erase_subset _ _) hc
  have hk := kernel_cw H hH (fun i => b i - c i)
    (fun i hi => by rw [hbH.2.1 i hi, hcH.2.1 i hi, sub_zero])
    (mom_of_eq hbH hcH hcx.symm)
  set lam := ∑ j, (fun i => b i - c i) j * tv j ^ (δ + 1) with hlam
  have hlamnn : 0 ≤ lam := by
    simp only [hlam, sub_mul, sum_sub_distrib]
    simp only [liftHeight] at hcle
    simp only [tv]
    linarith
  rcases hlamnn.lt_or_eq with hpos | hzero
  · exfalso
    apply hρL
    apply spine_contra hT hH hL hρ
    intro i hi
    by_contra hni
    have h1 := hr.2.1 i hni
    rw [hrc] at h1
    have h2 := hk i
    have h3 := cw_neg H i hi
    have h4 := hbH.1 i
    nlinarith
  · funext i
    have h2 := hk i
    rw [← hzero, zero_mul] at h2
    rw [hrc]
    linarith

/-- W6: an increasing flip of a triangulation is a triangulation. -/
lemma flip_tri {m δ : ℕ} (hδ : 1 ≤ δ) {T T' : Cells m} (hT : IsTriangulation m δ T)
    (hf : IncFlip m δ T T') : IsTriangulation m δ T' := by
  obtain ⟨H, hH, hL, rfl⟩ := hf
  -- unique representations in the new family
  have uniq : ∀ σ ∈ (T \ lowerTri H) ∪ upperTri H, ∀ τ ∈ (T \ lowerTri H) ∪ upperTri H,
      ∀ a b : Fin m → ℝ, IsBary σ a → IsBary τ b →
      ∑ i, a i • momentPt δ i = ∑ i, b i • momentPt δ i → a = b := by
    intro σ hσ τ hτ a b ha hb hx
    rcases mem_union.mp hσ with hσo | hσu <;> rcases mem_union.mp hτ with hτo | hτu
    · exact same_cells_eq hT (mem_sdiff.mp hσo).1 (mem_sdiff.mp hτo).1 ha hb hx
    · obtain ⟨h1, hh1, rfl⟩ := mem_image.mp hτu
      exact old_upper hT hH hL (mem_sdiff.mp hσo).1 (mem_sdiff.mp hσo).2 hh1 ha hb hx
    · obtain ⟨h1, hh1, rfl⟩ := mem_image.mp hσu
      exact (old_upper hT hH hL (mem_sdiff.mp hτo).1 (mem_sdiff.mp hτo).2 hh1 hb ha hx.symm).symm
    · obtain ⟨h1, hh1, rfl⟩ := mem_image.mp hσu
      obtain ⟨h2, hh2, rfl⟩ := mem_image.mp hτu
      exact upper_upper H hH hh1 hh2 ha hb hx
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    rcases mem_union.mp hσ with ho | hu
    · exact hT.1 σ (mem_sdiff.mp ho).1
    · obtain ⟨h, hh, rfl⟩ := mem_image.mp hu
      rw [card_erase_of_mem (mem_filter.mp hh).1]
      omega
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
      rcases mem_union.mp hσ with ho | hu
      · rw [← hT.2.1]
        exact Set.mem_iUnion₂.mpr ⟨σ, (mem_sdiff.mp ho).1, hxσ⟩
      · exact convexHull_mono (Set.image_subset_range _ _) hxσ
    · intro x hx
      rw [← hT.2.1] at hx
      obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
      by_cases hσL : σ ∈ lowerTri H
      · obtain ⟨b, hb, hbx⟩ := simplexHull_bary hxσ
        have hbH : IsBary H b := isBary_mono (erase_subset_of_mem_tri 0 hσL) hb
        obtain ⟨h1, hh1, c, hc, hcx, -⟩ := upper_cover H hH b hbH
        refine Set.mem_iUnion₂.mpr ⟨H.erase h1, mem_union.mpr (Or.inr
          (mem_image.mpr ⟨h1, hh1, rfl⟩)), ?_⟩
        rw [← hbx, ← hcx]
        exact bary_mem_simplexHull hc
      · exact Set.mem_iUnion₂.mpr ⟨σ, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hσ, hσL⟩)), hxσ⟩
  · intro σ hσ τ hτ
    apply Set.Subset.antisymm
    · rintro x ⟨hxσ, hxτ⟩
      obtain ⟨a, ha, hax⟩ := simplexHull_bary hxσ
      obtain ⟨b, hb, hbx⟩ := simplexHull_bary hxτ
      have hab := uniq σ hσ τ hτ a b ha hb (hax.trans hbx.symm)
      rw [← hax]
      apply bary_mem_simplexHull
      refine ⟨ha.1, fun i hi => ?_, ha.2.2⟩
      rcases not_and_or.mp (fun h => hi (mem_inter.mpr h)) with h | h
      · exact ha.2.1 i h
      · rw [hab]; exact hb.2.1 i h
    · exact Set.subset_inter
        (convexHull_mono (Set.image_mono (by simp)))
        (convexHull_mono (Set.image_mono (by simp)))

lemma flipChain_proved {m δ : ℕ} {T U : Cells m} (hδ : 1 ≤ δ) (hT : IsTriangulation m δ T)
    (h : Le1 m δ T U) : NoBadCircuit δ T U := by
  have key : IsTriangulation m δ U ∧ Le2 m δ T U := by
    induction h with
    | refl => exact ⟨hT, le2_refl hT⟩
    | tail _ hyz ih =>
      exact ⟨flip_tri hδ ih.1 hyz, le2_trans hT ih.1 ih.2 (flip_le2 ih.1 hyz)⟩
  exact le2_noBadCircuit hδ key.2

/-- Dropping the minimum of an alternating chain keeps it alternating. -/
lemma chain_trunc {m : ℕ} (d : Fin m → ℝ) (c : ℕ) : ∀ n (H : Finset (Fin m)), H.card = c + n →
    (∀ j ∈ H, (H.filter (fun x => j < x)).card % 2 = 0 → 0 < d j) →
    (∀ j ∈ H, (H.filter (fun x => j < x)).card % 2 = 1 → d j < 0) →
    ∃ H' ⊆ H, H'.card = c ∧
      (∀ j ∈ H', (H'.filter (fun x => j < x)).card % 2 = 0 → 0 < d j) ∧
      (∀ j ∈ H', (H'.filter (fun x => j < x)).card % 2 = 1 → d j < 0) := by
  intro n
  induction n with
  | zero =>
    intro H hc hp hn
    exact ⟨H, subset_refl _, by omega, hp, hn⟩
  | succ n ih =>
    intro H hc hp hneg
    have hne : H.Nonempty := card_pos.mp (by omega)
    have hfil : ∀ j ∈ H.erase (H.min' hne),
        (H.erase (H.min' hne)).filter (fun x => j < x) = H.filter (fun x => j < x) := by
      intro j hj
      ext x
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hx⟩, hlt⟩
        exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        refine ⟨⟨?_, hx⟩, hlt⟩
        rintro rfl
        exact absurd (H.min'_le j (mem_of_mem_erase hj)) (not_le.mpr hlt)
    have hcard : (H.erase (H.min' hne)).card = H.card - 1 := card_erase_of_mem (H.min'_mem hne)
    obtain ⟨H', hsub, h1, h2, h3⟩ := ih (H.erase (H.min' hne)) (by omega)
      (fun j hj hpar => hp j (mem_of_mem_erase hj) (by rw [← hfil j hj]; exact hpar))
      (fun j hj hpar => hneg j (mem_of_mem_erase hj) (by rw [← hfil j hj]; exact hpar))
    exact ⟨H', hsub.trans (erase_subset _ _), h1, h2, h3⟩

lemma exists_moment_ne {m : ℕ} (d : Fin m → ℝ) (hd : d ≠ 0) : ∃ n, ∑ j, d j * tv j ^ n ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply hd
  apply moment_indep (δ := m) (univ : Finset (Fin m)) (by simp) d
    (fun i hi => absurd (mem_univ i) hi)
  · have := hc 0
    simpa using this
  · funext k
    have := hc (k.val + 1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, momentPt, Pi.zero_apply]
    simpa [tv] using this

/-- A nonzero affine dependence of the moment points contains a circuit of size `δ + 2`. -/
lemma alt_circuit {m δ : ℕ} (d : Fin m → ℝ) (hd : d ≠ 0)
    (hmom : ∀ k < δ + 1, ∑ j, d j * tv j ^ k = 0) :
    ∃ H : Finset (Fin m), H.card = δ + 2 ∧
      ((∀ j ∈ circuitSide H 0, 0 < d j) ∧ (∀ j ∈ circuitSide H 1, d j < 0) ∨
       (∀ j ∈ circuitSide H 0, d j < 0) ∧ (∀ j ∈ circuitSide H 1, 0 < d j)) := by
  classical
  have hex := exists_moment_ne d hd
  have hn : ∑ j, d j * tv j ^ (Nat.find hex) ≠ 0 := Nat.find_spec hex
  have hlow : ∀ k < Nat.find hex, ∑ j, d j * tv j ^ k = 0 := fun k hk => by
    by_contra h
    exact Nat.find_min hex hk h
  have hδn : δ + 1 ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    exact hn (hmom _ h)
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · obtain ⟨H, hc, hp, hq⟩ := altChain (Nat.find hex) (fun j => - d j)
      (fun k hk => by simp only [neg_mul, sum_neg_distrib, hlow k hk, neg_zero])
      (by simp only [neg_mul, sum_neg_distrib]; linarith)
    obtain ⟨H', -, hc', hp', hq'⟩ :=
      chain_trunc (fun j => - d j) (δ + 2) (Nat.find hex - δ - 1) H (by omega) hp hq
    refine ⟨H', hc', Or.inr ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
    · have h : 0 < - d j := hp' j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      linarith
    · have h : - d j < 0 := hq' j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      linarith
  · obtain ⟨H, hc, hp, hq⟩ := altChain (Nat.find hex) d hlow hpos
    obtain ⟨H', -, hc', hp', hq'⟩ :=
      chain_trunc d (δ + 2) (Nat.find hex - δ - 1) H (by omega) hp hq
    exact ⟨H', hc', Or.inl ⟨fun j hj => hp' j (mem_filter.mp hj).1 (mem_filter.mp hj).2,
      fun j hj => hq' j (mem_filter.mp hj).1 (mem_filter.mp hj).2⟩⟩

/-- No circuit between two simplices (either orientation) ⇒ they meet in a common face. -/
lemma inter_of_noBad {m δ : ℕ} {σ τ : Finset (Fin m)}
    (h1 : ¬ ∃ H : Finset (Fin m), H.card = δ + 2 ∧ circuitSide H 0 ⊆ σ ∧ circuitSide H 1 ⊆ τ)
    (h2 : ¬ ∃ H : Finset (Fin m), H.card = δ + 2 ∧ circuitSide H 0 ⊆ τ ∧ circuitSide H 1 ⊆ σ) :
    simplexHull δ σ ∩ simplexHull δ τ = simplexHull δ (σ ∩ τ) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxσ, hxτ⟩
    obtain ⟨a, ha, rfl⟩ := simplexHull_bary hxσ
    obtain ⟨b, hb, hab⟩ := simplexHull_bary hxτ
    by_cases hd : (fun j => a j - b j) = 0
    · have e : a = b := by
        funext j
        have := congrFun hd j
        simp only [Pi.zero_apply] at this
        linarith
      subst e
      refine bary_mem_simplexHull ⟨ha.1, fun i hi => ?_, ha.2.2⟩
      simp only [mem_inter, not_and_or] at hi
      rcases hi with h | h
      · exact ha.2.1 i h
      · exact hb.2.1 i h
    · exfalso
      have hmom : ∀ k < δ + 1, ∑ j, (a j - b j) * tv j ^ k = 0 := by
        intro k hk
        simp only [sub_mul, sum_sub_distrib]
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp only [pow_zero, mul_one, ha.2.2, hb.2.2, sub_self]
        · have hk' : k - 1 + 1 = k := by omega
          have h2 := congrFun hab.symm ⟨k - 1, by omega⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, momentPt, hk'] at h2
          simp only [tv]
          linarith
      obtain ⟨H, hc, hs⟩ := alt_circuit (δ := δ) _ hd hmom
      have inA : ∀ j, 0 < a j - b j → j ∈ σ := fun j hj => by
        by_contra hns
        have := ha.2.1 j hns
        have := hb.1 j
        linarith
      have inB : ∀ j, a j - b j < 0 → j ∈ τ := fun j hj => by
        by_contra hns
        have := hb.2.1 j hns
        have := ha.1 j
        linarith
      rcases hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact h1 ⟨H, hc, fun j hj => inA j (hp j hj), fun j hj => inB j (hq j hj)⟩
      · exact h2 ⟨H, hc, fun j hj => inB j (hp j hj), fun j hj => inA j (hq j hj)⟩
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono (coe_subset.mpr inter_subset_left)) hx,
      convexHull_mono (Set.image_mono (coe_subset.mpr inter_subset_right)) hx⟩

/-! ## Phase A: Bitmask engine for `Fin 11` and finite disproof core -/

/-- Test bit `i` of a natural number mask `m`. -/
def hasBit (m i : ℕ) : Bool := (m / 2 ^ i) % 2 == 1

/-- Convert an 11-bit mask to a `Finset (Fin 11)`. -/
def maskToFinset (m : ℕ) : Finset (Fin 11) :=
  Finset.univ.filter fun i : Fin 11 => hasBit m i.val = true

/-- Convert a `Finset (Fin 11)` to its 11-bit mask. -/
def toMask (S : Finset (Fin 11)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

/-- Convert a list of 11-bit masks to a family of cells. -/
def masksToCells (L : List ℕ) : Cells 11 :=
  (L.map maskToFinset).toFinset

lemma toMask_lt (S : Finset (Fin 11)) : toMask S < 2048 := by
  have h1 : toMask S ≤ ∑ i : Fin 11, 2 ^ i.val :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have h2 : ∑ i : Fin 11, 2 ^ i.val < 2048 := by decide
  omega

lemma sum_pow_lt_of_lt (i : Fin 11) :
    ∑ j ∈ (Finset.univ : Finset (Fin 11)).filter (· < i), 2 ^ j.val < 2 ^ i.val := by
  fin_cases i <;> decide

lemma hasBit_toMask (S : Finset (Fin 11)) (i : Fin 11) :
    hasBit (toMask S) i.val = decide (i ∈ S) := by
  have hsplit : S = S.filter (· < i) ∪ (S.filter (· = i) ∪ S.filter (i < ·)) := by
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x i with h | rfl | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl ⟨hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hd1 : Disjoint (S.filter (· < i)) (S.filter (· = i) ∪ S.filter (i < ·)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_union, mem_filter] at hx1 hx2
    rcases hx2 with ⟨_, rfl⟩ | ⟨_, h2⟩
    · exact lt_irrefl _ hx1.2
    · exact lt_asymm hx1.2 h2
  have hd2 : Disjoint (S.filter (· = i)) (S.filter (i < ·)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter] at hx1 hx2
    rw [hx1.2] at hx2
    exact lt_irrefl _ hx2.2
  have hsum : toMask S = (∑ j ∈ S.filter (· < i), 2 ^ j.val) +
      ((if i ∈ S then 1 else 0) * 2 ^ i.val + ∑ j ∈ S.filter (i < ·), 2 ^ j.val) := by
    unfold toMask
    conv_lhs => rw [hsplit]
    rw [sum_union hd1, sum_union hd2]
    congr 2
    by_cases hi : i ∈ S
    · have : S.filter (· = i) = {i} := by
        ext x; simp only [mem_filter, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
      rw [this, sum_singleton, if_pos hi, one_mul]
    · have : S.filter (· = i) = ∅ := by
        ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
        rintro hx rfl; exact hi hx
      rw [this, sum_empty, if_neg hi, zero_mul]
  have hlow : ∑ j ∈ S.filter (· < i), 2 ^ j.val < 2 ^ i.val := by
    calc ∑ j ∈ S.filter (· < i), 2 ^ j.val
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin 11)).filter (· < i), 2 ^ j.val :=
          Finset.sum_le_sum_of_subset (fun x hx => by
            simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2)
      _ < 2 ^ i.val := sum_pow_lt_of_lt i
  have hdvd : 2 ^ (i.val + 1) ∣ ∑ j ∈ S.filter (i < ·), 2 ^ j.val := by
    apply Finset.dvd_sum
    intro j hj
    have hlt : i.val < j.val := (mem_filter.mp hj).2
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hpos : 0 < 2 ^ i.val := Nat.two_pow_pos i.val
  have hsum' : toMask S = (∑ j ∈ S.filter (· < i), 2 ^ j.val) +
      ((if i ∈ S then 1 else 0) + 2 * q) * 2 ^ i.val := by
    rw [hsum, hq, pow_succ]; ring
  have hdiv : toMask S / 2 ^ i.val = (if i ∈ S then 1 else 0) + 2 * q := by
    rw [hsum', Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
  unfold hasBit
  rw [hdiv]
  by_cases hi : i ∈ S <;> simp [hi]

lemma maskToFinset_toMask (S : Finset (Fin 11)) : maskToFinset (toMask S) = S := by
  ext i
  simp [maskToFinset, hasBit_toMask]

lemma toMask_injective : Function.Injective toMask := by
  intro S T h
  rw [← maskToFinset_toMask S, ← maskToFinset_toMask T, h]

lemma eq_of_hasBit_eq : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k →
    (∀ i < k, hasBit a i = hasBit b i) → a = b
  | 0, a, b, ha, hb, _ => by omega
  | k + 1, a, b, ha, hb, h => by
    have h0' : a % 2 = 1 ↔ b % 2 = 1 := by
      have h0 := congrArg (· = true) (h 0 (Nat.zero_lt_succ k))
      simp only [hasBit, pow_zero, Nat.div_one, beq_iff_eq] at h0
      exact eq_iff_iff.mp h0
    have hmod : a % 2 = b % 2 := by
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2
      · rcases hb2 with hb2 | hb2
        · omega
        · exact absurd (h0'.mpr hb2) (by omega)
      · rcases hb2 with hb2 | hb2
        · exact absurd (h0'.mp ha2) (by omega)
        · omega
    have hdiv : a / 2 = b / 2 := by
      apply eq_of_hasBit_eq k (a / 2) (b / 2)
      · rw [pow_succ'] at ha; omega
      · rw [pow_succ'] at hb; omega
      · intro i hi
        have := h (i + 1) (by omega)
        simp only [hasBit, pow_succ', ← Nat.div_div_eq_div_mul] at this ⊢
        exact this
    omega

lemma toMask_maskToFinset (m : ℕ) (hm : m < 2048) : toMask (maskToFinset m) = m := by
  apply eq_of_hasBit_eq 11 _ _ (toMask_lt _) (by omega)
  intro i hi
  have := hasBit_toMask (maskToFinset m) ⟨i, hi⟩
  simpa [maskToFinset] using this

lemma mem_masksToCells {L : List ℕ} (hL : ∀ x ∈ L, x < 2048) (σ : Finset (Fin 11)) :
    σ ∈ masksToCells L ↔ toMask σ ∈ L := by
  simp only [masksToCells, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [toMask_maskToFinset x (hL x hx)]
  · intro h
    exact ⟨toMask σ, h, maskToFinset_toMask σ⟩

def memL (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || memL x ys

lemma memL_iff (x : ℕ) (L : List ℕ) : memL x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [memL]
  | cons y ys ih => simp [memL, ih]

def allL (p : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => p x && allL p xs

lemma allL_iff (p : ℕ → Bool) (L : List ℕ) : allL p L = true ↔ ∀ x ∈ L, p x = true := by
  induction L with
  | nil => simp [allL]
  | cons x xs ih => simp [allL, ih]

def anyL (p : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | x :: xs => p x || anyL p xs

lemma anyL_iff (p : ℕ → Bool) (L : List ℕ) : anyL p L = true ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp [anyL]
  | cons x xs ih => simp [anyL, ih]

def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, f => f base
  | k + 1, base, f => allPow2 k base f && allPow2 k (base + 2 ^ k) f

lemma allPow2_iff (k base : ℕ) (f : ℕ → Bool) :
    allPow2 k base f = true ↔ ∀ m, base ≤ m → m < base + 2 ^ k → f m = true := by
  induction k generalizing base with
  | zero =>
    simp only [allPow2, pow_zero]
    exact ⟨fun h m h1 h2 => by have hm : m = base := by omega
                               rw [hm]; exact h,
           fun h => h base le_rfl (by omega)⟩
  | succ k ih =>
    simp only [allPow2, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ m hm1 hm2
      by_cases hlt : m < base + 2 ^ k
      · exact h1 m hm1 hlt
      · exact h2 m (by omega) (by rw [pow_succ] at hm2; omega)
    · intro h
      exact ⟨fun m hm1 hm2 => h m hm1 (by rw [pow_succ]; omega),
             fun m hm1 hm2 => h m (by omega) (by rw [pow_succ]; omega)⟩

def subMask (a b : ℕ) : Bool :=
  decide (a ≤ b) &&
  (!hasBit a 0 || hasBit b 0) && (!hasBit a 1 || hasBit b 1) &&
  (!hasBit a 2 || hasBit b 2) && (!hasBit a 3 || hasBit b 3) &&
  (!hasBit a 4 || hasBit b 4) && (!hasBit a 5 || hasBit b 5) &&
  (!hasBit a 6 || hasBit b 6) && (!hasBit a 7 || hasBit b 7) &&
  (!hasBit a 8 || hasBit b 8) && (!hasBit a 9 || hasBit b 9) &&
  (!hasBit a 10 || hasBit b 10)

lemma subMask_iff (S T : Finset (Fin 11)) :
    subMask (toMask S) (toMask T) = true ↔ S ⊆ T := by
  constructor
  · intro h i hi
    simp only [subMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have hbit : ∀ k : Fin 11, hasBit (toMask S) k.val = true → hasBit (toMask T) k.val = true := by
      intro k hk
      fin_cases k <;> simp_all
    have hs : hasBit (toMask S) i.val = true := by rw [hasBit_toMask]; exact decide_eq_true hi
    have ht := hbit i hs
    rw [hasBit_toMask] at ht
    exact of_decide_eq_true ht
  · intro hsub
    have hle : toMask S ≤ toMask T := Finset.sum_le_sum_of_subset hsub
    have hbit : ∀ k : Fin 11, (!hasBit (toMask S) k.val || hasBit (toMask T) k.val) = true := by
      intro k
      rw [hasBit_toMask, hasBit_toMask]
      by_cases hk : k ∈ S
      · simp [hk, hsub hk]
      · simp [hk]
    simp only [subMask, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle, hbit 0⟩, hbit 1⟩, hbit 2⟩, hbit 3⟩, hbit 4⟩, hbit 5⟩,
      hbit 6⟩, hbit 7⟩, hbit 8⟩, hbit 9⟩, hbit 10⟩

def popCount11 (m : ℕ) : ℕ :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2) +
  ((m / 32) % 2) + ((m / 64) % 2) + ((m / 128) % 2) + ((m / 256) % 2) +
  ((m / 512) % 2) + ((m / 1024) % 2)

lemma bitVal_toMask (S : Finset (Fin 11)) (i : Fin 11) :
    (toMask S / 2 ^ i.val) % 2 = if i ∈ S then 1 else 0 := by
  have h := hasBit_toMask S i
  unfold hasBit at h
  by_cases hi : i ∈ S
  · simp only [hi, decide_true, beq_iff_eq] at h
    simp [hi, h]
  · simp only [hi, decide_false, beq_eq_false_iff_ne] at h
    have hmod : (toMask S / 2 ^ i.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [hi, ↓reduceIte]
    omega

lemma popCount11_toMask (S : Finset (Fin 11)) : popCount11 (toMask S) = S.card := by
  have hcard : S.card = ∑ i : Fin 11, if i ∈ S then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard]
  simp_rw [← bitVal_toMask S]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  unfold popCount11
  norm_num
  omega

def sideMaskAux : ℕ → ℕ → Bool → Bool → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | k + 1, H, target, par, acc =>
      if hasBit H k then
        let acc' := if par == target then acc + 2 ^ k else acc
        sideMaskAux k H target (!par) acc'
      else
        sideMaskAux k H target par acc

def sideMask (H : ℕ) (p : Bool) : ℕ := sideMaskAux 11 H p false 0

lemma sideMaskAux_spec (H : Finset (Fin 11)) (p : Bool) :
    ∀ k ≤ 11,
      sideMaskAux k (toMask H) p
        (decide ((H.filter (fun x => k ≤ x.val)).card % 2 = 1))
        (∑ j ∈ (circuitSide H (if p then 1 else 0)).filter (fun x => k ≤ x.val), 2 ^ j.val)
      = toMask (circuitSide H (if p then 1 else 0)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [sideMaskAux, Nat.zero_le, filter_true]
    rfl
  | succ k ih =>
    intro hk
    let fk : Fin 11 := ⟨k, by omega⟩
    have hbit : hasBit (toMask H) k = decide (fk ∈ H) := hasBit_toMask H fk
    simp only [sideMaskAux, hbit]
    by_cases hfk : fk ∈ H
    · rw [if_pos (decide_eq_true hfk)]
      have habove : H.filter (fun x => k ≤ x.val) = insert fk (H.filter (fun x => k + 1 ≤ x.val)) := by
        ext x; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hx, hle⟩
          rcases eq_or_lt_of_le hle with h | h
          · exact Or.inl (Fin.ext h.symm)
          · exact Or.inr ⟨hx, by omega⟩
        · rintro (rfl | ⟨hx, hle⟩)
          · exact ⟨hfk, le_rfl⟩
          · exact ⟨hx, by omega⟩
      have hnotmem : fk ∉ H.filter (fun x => k + 1 ≤ x.val) := by
        simp [fk]
      have hcard : (H.filter (fun x => k ≤ x.val)).card =
          (H.filter (fun x => k + 1 ≤ x.val)).card + 1 := by
        rw [habove, card_insert_of_notMem hnotmem]
      have hpar : (!(decide ((H.filter (fun x => k + 1 ≤ x.val)).card % 2 = 1))) =
          decide ((H.filter (fun x => k ≤ x.val)).card % 2 = 1) := by
        rw [hcard]
        set c := (H.filter (fun x => k + 1 ≤ x.val)).card
        have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
        rcases hc2 with h0 | h1
        · have h1' : (c + 1) % 2 = 1 := by omega
          simp [h0, h1']
        · have h0' : (c + 1) % 2 = 0 := by omega
          simp [h1, h0']
      have hlt_eq : H.filter (fun x => fk < x) = H.filter (fun x => k + 1 ≤ x.val) := by
        ext x; simp only [mem_filter, Fin.lt_def]; dsimp only [fk]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by omega⟩, fun ⟨hx, h⟩ => ⟨hx, by omega⟩⟩
      have hmem_cs : fk ∈ circuitSide H (if p then 1 else 0) ↔
          (decide ((H.filter (fun x => k + 1 ≤ x.val)).card % 2 = 1) == p) = true := by
        simp only [circuitSide, mem_filter, hlt_eq, hfk, true_and]
        cases p <;> simp
      have hacc : (if (decide ((H.filter (fun x => k + 1 ≤ x.val)).card % 2 = 1) == p) = true
            then (∑ j ∈ (circuitSide H (if p then 1 else 0)).filter (fun x => k + 1 ≤ x.val),
              2 ^ j.val) + 2 ^ k
            else ∑ j ∈ (circuitSide H (if p then 1 else 0)).filter (fun x => k + 1 ≤ x.val),
              2 ^ j.val) =
          ∑ j ∈ (circuitSide H (if p then 1 else 0)).filter (fun x => k ≤ x.val), 2 ^ j.val := by
        by_cases hc : fk ∈ circuitSide H (if p then 1 else 0)
        · rw [if_pos (hmem_cs.mp hc)]
          have hfil : (circuitSide H (if p then 1 else 0)).filter (fun x => k ≤ x.val) =
              insert fk ((circuitSide H (if p then 1 else 0)).filter (fun x => k + 1 ≤ x.val)) := by
            ext x; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨hx, hle⟩
              rcases eq_or_lt_of_le hle with h | h
              · exact Or.inl (Fin.ext h.symm)
              · exact Or.inr ⟨hx, by omega⟩
            · rintro (rfl | ⟨hx, hle⟩)
              · exact ⟨hc, le_rfl⟩
              · exact ⟨hx, by omega⟩
          have hnm : fk ∉ (circuitSide H (if p then 1 else 0)).filter (fun x => k + 1 ≤ x.val) := by
            simp [fk]
          rw [hfil, sum_insert hnm, add_comm]
        · rw [if_neg (fun h => hc (hmem_cs.mpr h))]
          congr 1
          ext x; simp only [mem_filter]
          constructor
          · rintro ⟨hx, hle⟩; exact ⟨hx, by omega⟩
          · rintro ⟨hx, hle⟩
            refine ⟨hx, ?_⟩
            rcases eq_or_lt_of_le hle with h | h
            · have : x = fk := Fin.ext h.symm
              exact absurd (this ▸ hx) hc
            · omega
      rw [hpar, hacc]
      exact ih (by omega)
    · rw [if_neg (by simp [hfk])]
      have habove : H.filter (fun x => k + 1 ≤ x.val) = H.filter (fun x => k ≤ x.val) := by
        ext x; simp only [mem_filter]
        constructor
        · rintro ⟨hx, hle⟩; exact ⟨hx, by omega⟩
        · rintro ⟨hx, hle⟩
          refine ⟨hx, ?_⟩
          rcases eq_or_lt_of_le hle with h | h
          · have : x = fk := Fin.ext h.symm
            exact absurd (this ▸ hx) hfk
          · omega
      have hcs : (circuitSide H (if p then 1 else 0)).filter (fun x => k + 1 ≤ x.val) =
          (circuitSide H (if p then 1 else 0)).filter (fun x => k ≤ x.val) := by
        ext x; simp only [mem_filter]
        constructor
        · rintro ⟨hx, hle⟩; exact ⟨hx, by omega⟩
        · rintro ⟨hx, hle⟩
          refine ⟨hx, ?_⟩
          rcases eq_or_lt_of_le hle with h | h
          · have : x = fk := Fin.ext h.symm
            exact absurd (this ▸ (mem_filter.mp hx).1) hfk
          · omega
      rw [habove, hcs]
      exact ih (by omega)

lemma sideMask_toMask (H : Finset (Fin 11)) (p : Bool) :
    sideMask (toMask H) p = toMask (circuitSide H (if p then 1 else 0)) := by
  have h := sideMaskAux_spec H p 11 le_rfl
  have he1 : H.filter (fun x => 11 ≤ x.val) = ∅ :=
    filter_eq_empty_iff.mpr fun x _ => by have := x.2; omega
  have he2 : (circuitSide H (if p then 1 else 0)).filter (fun x => 11 ≤ x.val) = ∅ :=
    filter_eq_empty_iff.mpr fun x _ => by have := x.2; omega
  rw [he1, he2] at h
  simpa [sideMask] using h

def eraseSideAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, H, s =>
      let rest := eraseSideAux k H s
      if hasBit s k then (H - 2 ^ k) :: rest else rest

def lowerMasks (H : ℕ) : List ℕ := eraseSideAux 11 H (sideMask H false)
def upperMasks (H : ℕ) : List ℕ := eraseSideAux 11 H (sideMask H true)

lemma toMask_erase (H : Finset (Fin 11)) {h : Fin 11} (hh : h ∈ H) :
    toMask (H.erase h) = toMask H - 2 ^ h.val := by
  have := Finset.add_sum_erase H (fun i : Fin 11 => 2 ^ i.val) hh
  unfold toMask
  omega

lemma mem_eraseSideAux (H S : Finset (Fin 11)) (hSH : S ⊆ H) :
    ∀ k ≤ 11, ∀ x, x ∈ eraseSideAux k (toMask H) (toMask S) ↔
      ∃ h ∈ S, h.val < k ∧ x = toMask (H.erase h) := by
  intro k
  induction k with
  | zero =>
    intro _ x
    simp [eraseSideAux]
  | succ k ih =>
    intro hk x
    let fk : Fin 11 := ⟨k, by omega⟩
    have hbit : hasBit (toMask S) k = decide (fk ∈ S) := hasBit_toMask S fk
    simp only [eraseSideAux, hbit]
    by_cases hfk : fk ∈ S
    · rw [if_pos (decide_eq_true hfk), List.mem_cons, ih (by omega)]
      constructor
      · rintro (rfl | ⟨h, hh, hlt, rfl⟩)
        · exact ⟨fk, hfk, by simp [fk], (toMask_erase H (hSH hfk)).symm⟩
        · exact ⟨h, hh, by omega, rfl⟩
      · rintro ⟨h, hh, hlt, rfl⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · left
          have : h = fk := Fin.ext heq
          subst this
          exact toMask_erase H (hSH hfk)
        · exact Or.inr ⟨h, hh, hlt', rfl⟩
    · rw [if_neg (by simp [hfk]), ih (by omega)]
      constructor
      · rintro ⟨h, hh, hlt, rfl⟩; exact ⟨h, hh, by omega, rfl⟩
      · rintro ⟨h, hh, hlt, rfl⟩
        refine ⟨h, hh, ?_, rfl⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · have : h = fk := Fin.ext heq
          exact absurd (this ▸ hh) hfk
        · exact hlt'

lemma mem_lowerMasks (H : Finset (Fin 11)) (x : ℕ) :
    x ∈ lowerMasks (toMask H) ↔ ∃ σ ∈ lowerTri H, x = toMask σ := by
  unfold lowerMasks
  rw [sideMask_toMask H false, if_neg (by decide)]
  rw [mem_eraseSideAux H (circuitSide H 0) (filter_subset _ _) 11 le_rfl]
  simp only [lowerTri, circuitSide, mem_image, mem_filter]
  constructor
  · rintro ⟨h, hh, _, rfl⟩; exact ⟨H.erase h, ⟨h, hh, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, h.2, rfl⟩

lemma mem_upperMasks (H : Finset (Fin 11)) (x : ℕ) :
    x ∈ upperMasks (toMask H) ↔ ∃ σ ∈ upperTri H, x = toMask σ := by
  unfold upperMasks
  rw [sideMask_toMask H true, if_pos rfl]
  rw [mem_eraseSideAux H (circuitSide H 1) (filter_subset _ _) 11 le_rfl]
  simp only [upperTri, circuitSide, mem_image, mem_filter]
  constructor
  · rintro ⟨h, hh, _, rfl⟩; exact ⟨H.erase h, ⟨h, hh, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, h.2, rfl⟩

def flipStepMask (T : List ℕ) (H : ℕ) : Option (List ℕ) :=
  let L := lowerMasks H
  let U := upperMasks H
  if popCount11 H == 7 && allL (fun x => memL x T) L then
    some ((T.filter (fun x => !(memL x L))) ++ U)
  else
    none

def replayChain : List ℕ → List ℕ → Option (List ℕ)
  | T, [] => some T
  | T, H :: Hs =>
      match flipStepMask T H with
      | none => none
      | some T' => replayChain T' Hs

def listSetEq (L1 L2 : List ℕ) : Bool :=
  allL (fun x => memL x L2) L1 && allL (fun x => memL x L1) L2

lemma flipStepMask_sound {T T' : List ℕ} {H : ℕ}
    (hT : ∀ x ∈ T, x < 2048) (hH : H < 2048)
    (hstep : flipStepMask T H = some T') :
    (∀ x ∈ T', x < 2048) ∧ IncFlip 11 5 (masksToCells T) (masksToCells T') := by
  dsimp only [flipStepMask] at hstep
  split_ifs at hstep with hcond
  injection hstep with hT'
  subst hT'
  simp only [Bool.and_eq_true, beq_iff_eq, allL_iff, memL_iff] at hcond
  obtain ⟨hpop, hLsub⟩ := hcond
  let Hf := maskToFinset H
  have hHm : toMask Hf = H := toMask_maskToFinset H hH
  have hT'_lt : ∀ x ∈ T.filter (fun x => !(memL x (lowerMasks H))) ++ upperMasks H, x < 2048 := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact hT x (List.mem_of_mem_filter hx1)
    · rw [← hHm, mem_upperMasks] at hx2
      obtain ⟨σ, _, rfl⟩ := hx2
      exact toMask_lt σ
  refine ⟨hT'_lt, Hf, ?_, ?_, ?_⟩
  · rw [← popCount11_toMask Hf, hHm]; exact hpop
  · intro σ hσ
    rw [mem_masksToCells hT]
    apply hLsub
    rw [← hHm, mem_lowerMasks]
    exact ⟨σ, hσ, rfl⟩
  · ext σ
    rw [mem_masksToCells hT'_lt, mem_union, mem_sdiff, mem_masksToCells hT]
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, memL_iff]
    have hLiff : toMask σ ∈ lowerMasks H ↔ σ ∈ lowerTri Hf := by
      rw [← hHm, mem_lowerMasks]
      exact ⟨fun ⟨τ, hτ, heq⟩ => toMask_injective heq ▸ hτ, fun h => ⟨σ, h, rfl⟩⟩
    have hUiff : toMask σ ∈ upperMasks H ↔ σ ∈ upperTri Hf := by
      rw [← hHm, mem_upperMasks]
      exact ⟨fun ⟨τ, hτ, heq⟩ => toMask_injective heq ▸ hτ, fun h => ⟨σ, h, rfl⟩⟩
    rw [hLiff, hUiff]

lemma replayChain_sound {T T' : List ℕ} {Hs : List ℕ}
    (hT : ∀ x ∈ T, x < 2048) (hHs : ∀ h ∈ Hs, h < 2048)
    (hrep : replayChain T Hs = some T') :
    (∀ x ∈ T', x < 2048) ∧ Le1 11 5 (masksToCells T) (masksToCells T') := by
  induction Hs generalizing T with
  | nil =>
    simp only [replayChain, Option.some.injEq] at hrep
    subst hrep
    exact ⟨hT, Relation.ReflTransGen.refl⟩
  | cons H Hs ih =>
    simp only [replayChain] at hrep
    cases hstep : flipStepMask T H with
    | none => rw [hstep] at hrep; cases hrep
    | some T1 =>
      rw [hstep] at hrep
      have hH : H < 2048 := hHs H (List.mem_cons_self ..)
      have hHs' : ∀ h ∈ Hs, h < 2048 := fun h hh => hHs h (List.mem_cons_of_mem _ hh)
      obtain ⟨hT1, hinc⟩ := flipStepMask_sound hT hH hstep
      obtain ⟨hT', hle⟩ := ih hT1 hHs' hrep
      exact ⟨hT', Relation.ReflTransGen.head hinc hle⟩

lemma listSetEq_sound {L1 L2 : List ℕ}
    (h1 : ∀ x ∈ L1, x < 2048) (h2 : ∀ x ∈ L2, x < 2048)
    (heq : listSetEq L1 L2 = true) :
    masksToCells L1 = masksToCells L2 := by
  simp only [listSetEq, Bool.and_eq_true, allL_iff, memL_iff] at heq
  ext σ
  rw [mem_masksToCells h1, mem_masksToCells h2]
  exact ⟨fun h => heq.1 _ h, fun h => heq.2 _ h⟩

def noBadMask (T U : List ℕ) : Bool :=
  allPow2 11 0 fun H =>
    if popCount11 H == 7 then
      let s0 := sideMask H false
      let s1 := sideMask H true
      !(anyL (subMask s0) T && anyL (subMask s1) U)
    else true

lemma noBadMask_sound {T U : List ℕ}
    (hT : ∀ x ∈ T, x < 2048) (hU : ∀ x ∈ U, x < 2048)
    (hok : noBadMask T U = true) :
    NoBadCircuit 5 (masksToCells T) (masksToCells U) := by
  unfold noBadMask at hok
  rw [allPow2_iff] at hok
  rintro ⟨S, hS, R, hR, H, hHcard, hs0, hs1⟩
  have h1 := hok (toMask H) (Nat.zero_le _) (by simpa using toMask_lt H)
  have hpop : (popCount11 (toMask H) == 7) = true := by
    rw [beq_iff_eq, popCount11_toMask]; exact hHcard
  rw [if_pos hpop] at h1
  have hSm : toMask S ∈ T := (mem_masksToCells hT S).mp hS
  have hRm : toMask R ∈ U := (mem_masksToCells hU R).mp hR
  have ha0 : anyL (subMask (sideMask (toMask H) false)) T = true := by
    rw [anyL_iff]
    refine ⟨toMask S, hSm, ?_⟩
    rw [sideMask_toMask H false, if_neg (by decide), subMask_iff]
    exact hs0
  have ha1 : anyL (subMask (sideMask (toMask H) true)) U = true := by
    rw [anyL_iff]
    refine ⟨toMask R, hRm, ?_⟩
    rw [sideMask_toMask H true, if_pos rfl, subMask_iff]
    exact hs1
  simp [ha0, ha1] at h1

def onlyFlipsMask (T : List ℕ) (h1 h2 : ℕ) : Bool :=
  allPow2 11 0 fun H =>
    if popCount11 H == 7 && allL (fun x => memL x T) (lowerMasks H) then
      (H == h1) || (H == h2)
    else true

lemma onlyFlipsMask_sound {T : List ℕ} {h1 h2 : ℕ}
    (hT : ∀ x ∈ T, x < 2048)
    (hok : onlyFlipsMask T h1 h2 = true) :
    ∀ H : Finset (Fin 11), H.card = 7 → lowerTri H ⊆ masksToCells T →
      H = maskToFinset h1 ∨ H = maskToFinset h2 := by
  unfold onlyFlipsMask at hok
  rw [allPow2_iff] at hok
  intro H hHcard hLsub
  have hres := hok (toMask H) (Nat.zero_le _) (by simpa using toMask_lt H)
  have hcond : (popCount11 (toMask H) == 7 &&
      allL (fun x => memL x T) (lowerMasks (toMask H))) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, allL_iff, memL_iff]
    refine ⟨by rw [popCount11_toMask]; exact hHcard, ?_⟩
    intro x hx
    rw [mem_lowerMasks] at hx
    obtain ⟨σ, hσ, rfl⟩ := hx
    exact (mem_masksToCells hT σ).mp (hLsub hσ)
  rw [if_pos hcond] at hres
  simp only [Bool.or_eq_true, beq_iff_eq] at hres
  rcases hres with h | h
  · left; rw [← maskToFinset_toMask H, h]
  · right; rw [← maskToFinset_toMask H, h]

/-! ### Phase A1: Explicit `C(11, 5)` counterexample data -/

def low0Masks : List ℕ :=
  [63, 111, 123, 126, 207, 219, 222, 243, 246, 252, 399, 411, 414, 435, 438, 444,
   483, 486, 492, 504, 783, 795, 798, 819, 822, 828, 867, 870, 876, 888, 963, 966,
   972, 984, 1008, 1551, 1563, 1566, 1587, 1590, 1596, 1635, 1638, 1644, 1656,
   1731, 1734, 1740, 1752, 1776, 1923, 1926, 1932, 1944, 1968, 2016]

def AMasks : List ℕ :=
  [63, 237, 249, 303, 315, 318, 359, 429, 441, 455, 485, 783, 795, 798, 819, 822,
   867, 870, 963, 966, 996, 1260, 1272, 1340, 1452, 1464, 1551, 1563, 1566, 1587,
   1590, 1635, 1638, 1731, 1734, 1764, 1820, 1844, 1923, 1926, 1956, 2016]

def BMasks : List ℕ :=
  [63, 237, 249, 429, 441, 993, 1071, 1083, 1086, 1127, 1223, 1253, 1260, 1272,
   1325, 1337, 1415, 1445, 1452, 1464, 1761, 1799, 1805, 1817, 1841, 1953, 2016]

def pathAMasks : List ℕ :=
  [1016, 1004, 1784, 1976, 1772, 1964, 1852, 254, 446, 251, 443, 239, 431, 487]

def pathBMasks : List ℕ :=
  [1016, 1004, 998, 995, 1784, 1976, 1772, 1964, 1852, 1766, 1958, 1846, 1822, 1763,
   1955, 1843, 1819, 1807, 254, 446, 1342, 251, 239, 443, 431, 1339, 1327, 1447, 1255]

def H1Mask : ℕ := 319   -- {0, 1, 2, 3, 4, 5, 8}
def H2Mask : ℕ := 2020  -- {2, 5, 6, 7, 8, 9, 10}
def S1Mask : ℕ := 311   -- {0, 1, 2, 4, 5, 8}
def R1Mask : ℕ := 1071  -- {0, 1, 2, 3, 5, 10}
def S2Mask : ℕ := 1508  -- {2, 5, 6, 7, 8, 10}
def R2Mask : ℕ := 2016  -- {5, 6, 7, 8, 9, 10}
def sepMask : ℕ := 303  -- {0, 1, 2, 3, 5, 8}

def low0 : Cells 11 := masksToCells low0Masks
def A : Cells 11 := masksToCells AMasks
def B : Cells 11 := masksToCells BMasks
def H1 : Finset (Fin 11) := maskToFinset H1Mask
def H2 : Finset (Fin 11) := maskToFinset H2Mask

lemma low0Masks_lt : ∀ x ∈ low0Masks, x < 2048 := by
  have h : allL (fun x => decide (x < 2048)) low0Masks = true := by decide +kernel
  intro x hx; exact of_decide_eq_true ((allL_iff _ _).mp h x hx)

lemma AMasks_lt : ∀ x ∈ AMasks, x < 2048 := by
  have h : allL (fun x => decide (x < 2048)) AMasks = true := by decide +kernel
  intro x hx; exact of_decide_eq_true ((allL_iff _ _).mp h x hx)

lemma BMasks_lt : ∀ x ∈ BMasks, x < 2048 := by
  have h : allL (fun x => decide (x < 2048)) BMasks = true := by decide +kernel
  intro x hx; exact of_decide_eq_true ((allL_iff _ _).mp h x hx)

lemma pathAMasks_lt : ∀ x ∈ pathAMasks, x < 2048 := by
  have h : allL (fun x => decide (x < 2048)) pathAMasks = true := by decide +kernel
  intro x hx; exact of_decide_eq_true ((allL_iff _ _).mp h x hx)

lemma pathBMasks_lt : ∀ x ∈ pathBMasks, x < 2048 := by
  have h : allL (fun x => decide (x < 2048)) pathBMasks = true := by decide +kernel
  intro x hx; exact of_decide_eq_true ((allL_iff _ _).mp h x hx)

/-! ### Phase B: Geometric triangulation proof for `low0` -/

lemma low0_card : ∀ σ ∈ low0, σ.card = 6 := by
  have h : allL (fun m => popCount11 m == 6) low0Masks = true := by decide +kernel
  intro σ hσ
  have hm : toMask σ ∈ low0Masks := (mem_masksToCells low0Masks_lt σ).mp hσ
  have hp := (allL_iff _ _).mp h (toMask σ) hm
  rw [beq_iff_eq, popCount11_toMask] at hp
  exact hp

def low0NoSide0Check : Bool :=
  allPow2 11 0 fun H =>
    if popCount11 H == 7 then
      !(anyL (subMask (sideMask H false)) low0Masks)
    else true

lemma low0_noSide0 : ∀ σ ∈ low0, ∀ H : Finset (Fin 11), H.card = 7 → ¬ circuitSide H 0 ⊆ σ := by
  have h : low0NoSide0Check = true := by decide +kernel
  unfold low0NoSide0Check at h
  rw [allPow2_iff] at h
  intro σ hσ H hHcard hsub
  have h1 := h (toMask H) (Nat.zero_le _) (by simpa using toMask_lt H)
  have hpop : (popCount11 (toMask H) == 7) = true := by
    rw [beq_iff_eq, popCount11_toMask]; exact hHcard
  rw [if_pos hpop] at h1
  have ha0 : anyL (subMask (sideMask (toMask H) false)) low0Masks = true := by
    rw [anyL_iff]
    refine ⟨toMask σ, (mem_masksToCells low0Masks_lt σ).mp hσ, ?_⟩
    rw [sideMask_toMask H false, if_neg (by decide), subMask_iff]
    exact hsub
  simp [ha0] at h1

lemma low0_inter : ∀ σ ∈ low0, ∀ τ ∈ low0,
    simplexHull 5 σ ∩ simplexHull 5 τ = simplexHull 5 (σ ∩ τ) := by
  intro σ hσ τ hτ
  exact inter_of_noBad
    (fun ⟨H, hH, hs0, _⟩ => low0_noSide0 σ hσ H hH hs0)
    (fun ⟨H, hH, hs0, _⟩ => low0_noSide0 τ hτ H hH hs0)

def witness70 : List ℕ :=
  [127, 191, 239, 251, 254, 319, 367, 379, 382, 463, 475, 478, 499, 502, 508, 575,
   623, 635, 638, 719, 731, 734, 755, 758, 764, 911, 923, 926, 947, 950, 956, 995,
   998, 1004, 1016, 1087, 1135, 1147, 1150, 1231, 1243, 1246, 1267, 1270, 1276,
   1423, 1435, 1438, 1459, 1462, 1468, 1507, 1510, 1516, 1528, 1807, 1819, 1822,
   1843, 1846, 1852, 1891, 1894, 1900, 1912, 1987, 1990, 1996, 2008, 2032]

def coverExtCheck : Bool :=
  allPow2 11 0 fun m =>
    anyL (subMask m) low0Masks ||
    anyL (fun H => popCount11 H == 7 && subMask (sideMask H false) m) witness70

lemma witness70_lt : ∀ x ∈ witness70, x < 2048 := by
  have h : allL (fun x => decide (x < 2048)) witness70 = true := by decide +kernel
  intro x hx; exact of_decide_eq_true ((allL_iff _ _).mp h x hx)

lemma noSide0_subset_low0 (s : Finset (Fin 11))
    (hno : ∀ H : Finset (Fin 11), H.card = 7 → ¬ circuitSide H 0 ⊆ s) :
    ∃ σ ∈ low0, s ⊆ σ := by
  have h : coverExtCheck = true := by decide +kernel
  unfold coverExtCheck at h
  rw [allPow2_iff] at h
  have hm := h (toMask s) (Nat.zero_le _) (by simpa using toMask_lt s)
  simp only [Bool.or_eq_true, anyL_iff, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨σm, hσm, hsub⟩ | ⟨Hm, hHm, hpop, hsub⟩
  · refine ⟨maskToFinset σm, ?_, ?_⟩
    · unfold low0
      rw [mem_masksToCells low0Masks_lt, toMask_maskToFinset σm (low0Masks_lt σm hσm)]
      exact hσm
    · rw [← subMask_iff, toMask_maskToFinset σm (low0Masks_lt σm hσm)]
      exact hsub
  · exfalso
    let H := maskToFinset Hm
    have eH : toMask H = Hm := toMask_maskToFinset Hm (witness70_lt Hm hHm)
    have hHcard : H.card = 7 := by rw [← popCount11_toMask H, eH]; exact hpop
    have hs0 : circuitSide H 0 ⊆ s := by
      rw [← subMask_iff]
      have hsm := sideMask_toMask H false
      rw [if_neg (by decide), eH] at hsm
      rwa [← hsm]
    exact hno H hHcard hs0

lemma low0_cover : (⋃ σ ∈ low0, simplexHull 5 σ) = cyclicPolytope 11 5 := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨σ, _, hxσ⟩ := Set.mem_iUnion₂.mp hx
    exact convexHull_mono (Set.image_subset_range _ _) hxσ
  · intro x hx
    have hx_univ : x ∈ simplexHull 5 (Finset.univ : Finset (Fin 11)) := by
      unfold simplexHull
      rw [coe_univ, Set.image_univ]
      exact hx
    obtain ⟨a₀, ha₀, ha₀x⟩ := simplexHull_bary hx_univ
    let K : Set (Fin 11 → ℝ) :=
      {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • momentPt 5 i = x}
    have hKne : K.Nonempty := ⟨a₀, ha₀.1, ha₀.2.2, ha₀x⟩
    have hKclosed : IsClosed K := by
      have c1 : IsClosed {a : Fin 11 → ℝ | ∀ i, 0 ≤ a i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
      have c2 : IsClosed {a : Fin 11 → ℝ | ∑ i, a i = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have c3 : IsClosed {a : Fin 11 → ℝ | ∑ i, a i • momentPt 5 i = x} :=
        isClosed_eq (by fun_prop) continuous_const
      exact c1.inter (c2.inter c3)
    have hKsub : K ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
      intro a ha
      refine Set.mem_univ_pi.mpr fun i => ⟨ha.1 i, ?_⟩
      have := Finset.single_le_sum (fun j _ => ha.1 j) (mem_univ i)
      rw [ha.2.1] at this
      exact this
    have hKcompact : IsCompact K :=
      (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
        hKclosed hKsub
    have hcont : Continuous (fun a : Fin 11 → ℝ => ∑ i, a i * liftHeight 5 i) := by fun_prop
    obtain ⟨a, haK, hamin⟩ := hKcompact.exists_isMinOn hKne hcont.continuousOn
    classical
    let s : Finset (Fin 11) := Finset.univ.filter (fun i => a i ≠ 0)
    have hno : ∀ H : Finset (Fin 11), H.card = 7 → ¬ circuitSide H 0 ⊆ s := by
      intro H hH hsub
      have hHne : H.Nonempty := card_pos.mp (by omega)
      have hne0 : (circuitSide H 0).Nonempty := by
        refine ⟨H.max' hHne, ?_⟩
        simp only [circuitSide, mem_filter]
        refine ⟨max'_mem _ _, ?_⟩
        have : H.filter (fun y => H.max' hHne < y) = ∅ :=
          filter_eq_empty_iff.mpr fun y hy => not_lt.mpr (le_max' _ _ hy)
        rw [this]
        rfl
      obtain ⟨h0, hh0, hmin⟩ := exists_min_image (circuitSide H 0) (fun i => a i / cw H i) hne0
      set t := a h0 / cw H h0 with ht
      have hah0_ne : a h0 ≠ 0 := (mem_filter.mp (hsub hh0)).2
      have hah0_pos : 0 < a h0 := lt_of_le_of_ne (haK.1 h0) hah0_ne.symm
      have ht_pos : 0 < t := div_pos hah0_pos (cw_pos H h0 hh0)
      obtain ⟨e1, e2, e3⟩ := cw_shift (δ := 5) H hH a t
      let a' : Fin 11 → ℝ := fun i => a i - t * cw H i
      have ha'K : a' ∈ K := by
        refine ⟨fun i => ?_, ?_, ?_⟩
        · by_cases hi0 : i ∈ circuitSide H 0
          · have h1 := hmin i hi0
            have hc := cw_pos H i hi0
            have h2 := (le_div_iff₀ hc).mp h1
            dsimp only [a']
            linarith
          · have h1 := cw_nonpos H i hi0
            have h2 := haK.1 i
            dsimp only [a']
            nlinarith
        · dsimp only [a']; rw [e2, haK.2.1]
        · dsimp only [a']; rw [e1, haK.2.2]
      have hle : ∑ i, a i * liftHeight 5 i ≤ ∑ i, a' i * liftHeight 5 i := hamin ha'K
      dsimp only [a'] at hle
      rw [e3] at hle
      linarith
    obtain ⟨σ, hσ, hsσ⟩ := noSide0_subset_low0 s hno
    have ha_bary : IsBary σ a := by
      refine ⟨haK.1, fun i hi => ?_, haK.2.1⟩
      by_contra hne
      exact hi (hsσ (mem_filter.mpr ⟨mem_univ i, hne⟩))
    refine Set.mem_iUnion₂.mpr ⟨σ, hσ, ?_⟩
    rw [← haK.2.2]
    exact bary_mem_simplexHull ha_bary

theorem low0_tri : IsTriangulation 11 5 low0 :=
  ⟨low0_card, low0_cover, low0_inter⟩

/-! ### Phase A3: Finite facts (a)-(e) via bitmask checkers + `decide +kernel` -/

lemma le1_low0_A : Le1 11 5 low0 A := by
  have hrep : (replayChain low0Masks pathAMasks).map (listSetEq · AMasks) = some true := by
    decide +kernel
  cases hc : replayChain low0Masks pathAMasks with
  | none => rw [hc] at hrep; cases hrep
  | some T' =>
    rw [hc] at hrep
    simp only [Option.map_some, Option.some.injEq] at hrep
    obtain ⟨hT'_lt, hle⟩ := replayChain_sound low0Masks_lt pathAMasks_lt hc
    have heq := listSetEq_sound hT'_lt AMasks_lt hrep
    unfold low0 A
    rwa [← heq]

lemma le1_low0_B : Le1 11 5 low0 B := by
  have hrep : (replayChain low0Masks pathBMasks).map (listSetEq · BMasks) = some true := by
    decide +kernel
  cases hc : replayChain low0Masks pathBMasks with
  | none => rw [hc] at hrep; cases hrep
  | some T' =>
    rw [hc] at hrep
    simp only [Option.map_some, Option.some.injEq] at hrep
    obtain ⟨hT'_lt, hle⟩ := replayChain_sound low0Masks_lt pathBMasks_lt hc
    have heq := listSetEq_sound hT'_lt BMasks_lt hrep
    unfold low0 B
    rwa [← heq]

lemma noBad_A_B : NoBadCircuit 5 A B := by
  have h : noBadMask AMasks BMasks = true := by decide +kernel
  exact noBadMask_sound AMasks_lt BMasks_lt h

lemma A_only_flips : ∀ H : Finset (Fin 11), H.card = 7 → lowerTri H ⊆ A →
    H = H1 ∨ H = H2 := by
  have h : onlyFlipsMask AMasks H1Mask H2Mask = true := by decide +kernel
  exact onlyFlipsMask_sound AMasks_lt h

lemma not_noBad_flip_witness {Hm Sm Rm : ℕ}
    (hHm : Hm < 2048) (hSm : Sm < 2048) (hRm : Rm < 2048)
    (hpop : popCount11 Hm = 7)
    (hSU : memL Sm (upperMasks Hm) = true)
    (hRB : memL Rm BMasks = true)
    (hs0 : subMask (sideMask Hm false) Sm = true)
    (hs1 : subMask (sideMask Hm true) Rm = true) :
    ¬ NoBadCircuit 5 ((A \ lowerTri (maskToFinset Hm)) ∪ upperTri (maskToFinset Hm)) B := by
  intro hnb
  apply hnb
  let H := maskToFinset Hm
  let S := maskToFinset Sm
  let R := maskToFinset Rm
  have eH : toMask H = Hm := toMask_maskToFinset Hm hHm
  have eS : toMask S = Sm := toMask_maskToFinset Sm hSm
  have eR : toMask R = Rm := toMask_maskToFinset Rm hRm
  have hS_up : S ∈ upperTri H := by
    have h1 := (memL_iff _ _).mp hSU
    rw [← eH, mem_upperMasks] at h1
    obtain ⟨τ, hτ, heq⟩ := h1
    have : S = τ := toMask_injective (eS.trans heq)
    rwa [this]
  have hR_B : R ∈ B := (mem_masksToCells BMasks_lt R).mpr (eR ▸ (memL_iff _ _).mp hRB)
  have hHcard : H.card = 7 := by rw [← popCount11_toMask H, eH]; exact hpop
  have hs0' : circuitSide H 0 ⊆ S := by
    rw [← subMask_iff, eS]
    have := sideMask_toMask H false
    rw [if_neg (by decide), eH] at this
    rwa [← this]
  have hs1' : circuitSide H 1 ⊆ R := by
    rw [← subMask_iff, eR]
    have := sideMask_toMask H true
    rw [if_pos rfl, eH] at this
    rwa [← this]
  exact ⟨S, mem_union_right _ hS_up, R, hR_B, H, hHcard, hs0', hs1'⟩

lemma not_noBad_D1_B : ¬ NoBadCircuit 5 ((A \ lowerTri H1) ∪ upperTri H1) B :=
  not_noBad_flip_witness (Hm := H1Mask) (Sm := S1Mask) (Rm := R1Mask)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma not_noBad_D2_B : ¬ NoBadCircuit 5 ((A \ lowerTri H2) ∪ upperTri H2) B :=
  not_noBad_flip_witness (Hm := H2Mask) (Sm := S2Mask) (Rm := R2Mask)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma A_ne_B : A ≠ B := by
  intro heq
  have hA : memL sepMask AMasks = true := by decide +kernel
  have hB : memL sepMask BMasks = false := by decide +kernel
  have h1 : maskToFinset sepMask ∈ A := by
    unfold A
    rw [mem_masksToCells AMasks_lt, toMask_maskToFinset sepMask (by decide)]
    exact (memL_iff _ _).mp hA
  rw [heq] at h1
  unfold B at h1
  rw [mem_masksToCells BMasks_lt, toMask_maskToFinset sepMask (by decide)] at h1
  have h2 := (memL_iff _ _).mpr h1
  rw [hB] at h2
  cases h2

/-! ### Phase A4: Disproof assembly -/

lemma tri_of_le1 {m δ : ℕ} (hδ : 1 ≤ δ) {T U : Cells m}
    (hT : IsTriangulation m δ T) (h : Le1 m δ T U) : IsTriangulation m δ U := by
  induction h with
  | refl => exact hT
  | tail _ hyz ih => exact flip_tri hδ ih hyz

lemma A_tri : IsTriangulation 11 5 A := tri_of_le1 (by omega) low0_tri le1_low0_A
lemma B_tri : IsTriangulation 11 5 B := tri_of_le1 (by omega) low0_tri le1_low0_B

lemma le2_A_B : Le2 11 5 A B := (circuitCriterion (by omega)).2 noBad_A_B

lemma not_le1_A_B : ¬ Le1 11 5 A B := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with heq | ⟨D, hAD, hDB⟩
  · exact A_ne_B heq
  · have hD_tri : IsTriangulation 11 5 D := flip_tri (by omega) A_tri hAD
    have hnoBad : NoBadCircuit 5 D B := flipChain_proved (by omega) hD_tri hDB
    obtain ⟨H, hHcard, hLsub, rfl⟩ := hAD
    rcases A_only_flips H hHcard hLsub with rfl | rfl
    · exact not_noBad_D1_B hnoBad
    · exact not_noBad_D2_B hnoBad

theorem not_main : ¬ (∀ (m δ : ℕ), 1 ≤ δ → ∀ (T T' : Finset (Finset (Fin m))),
    IsTriangulation m δ T → IsTriangulation m δ T' → (Le1 m δ T T' ↔ Le2 m δ T T')) := by
  intro h
  have hiff := h 11 5 (by omega) A B A_tri B_tri
  exact not_le1_A_B (hiff.mpr le2_A_B)

end OMA.P2212_08422

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_08422.main) := OMA.P2212_08422.not_main
