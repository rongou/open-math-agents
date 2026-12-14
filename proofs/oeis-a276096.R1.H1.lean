import OMAReductions.R_oeis_a276096_R1

-- Step oeis-a276096.R1.H1: hypothesis H1 of reduction oeis-a276096.R1
-- Credit: @scipher888

namespace OMA.P_oeis_a276096_R1_H1

open OMA.S_oeis_a276096 Finset

/-!
## 1. Signed orientation, non-collinearity, and triangle containment
-/

private def orient (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

private lemma orient_swap23 (p q r : ℝ × ℝ) : orient p r q = -orient p q r := by
  unfold orient; ring

private lemma orient_cyc (p q r : ℝ × ℝ) : orient q r p = orient p q r := by
  unfold orient; ring

private lemma orient_ne_zero_not_collinear {p q r : ℝ × ℝ} (h : orient p q r ≠ 0) :
    ¬ Collinear ℝ ({p, q, r} : Set (ℝ × ℝ)) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert p _)).mp hcol
  obtain ⟨t₁, ht₁⟩ := hv q (Set.mem_insert_of_mem _ (Set.mem_insert q _))
  obtain ⟨t₂, ht₂⟩ := hv r (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton r)))
  have hq1 : q.1 - p.1 = t₁ * v.1 := by
    have := congrArg Prod.fst ht₁; simp at this; linarith
  have hq2 : q.2 - p.2 = t₁ * v.2 := by
    have := congrArg Prod.snd ht₁; simp at this; linarith
  have hr1 : r.1 - p.1 = t₂ * v.1 := by
    have := congrArg Prod.fst ht₂; simp at this; linarith
  have hr2 : r.2 - p.2 = t₂ * v.2 := by
    have := congrArg Prod.snd ht₂; simp at this; linarith
  apply h
  unfold orient
  rw [hq1, hq2, hr1, hr2]
  ring

private lemma mem_convexHull_triangle {p q r w : ℝ × ℝ}
    (hD : orient p q r ≠ 0)
    (hα : 0 ≤ orient w q r / orient p q r)
    (hβ : 0 ≤ orient p w r / orient p q r)
    (hγ : 0 ≤ orient p q w / orient p q r) :
    w ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) := by
  set D := orient p q r
  set α := orient w q r / D
  set β := orient p w r / D
  set γ := orient p q w / D
  have hsum : α + β + γ = 1 := by
    have hnum : orient w q r + orient p w r + orient p q w = D := by
      unfold D orient; ring
    dsimp only [α, β, γ]
    rw [← add_div, ← add_div, hnum, div_self hD]
  have hw_eq : α • p + β • q + γ • r = w := by
    ext
    · have hx : orient w q r * p.1 + orient p w r * q.1 + orient p q w * r.1 = D * w.1 := by
        unfold D orient; ring
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      dsimp only [α, β, γ]
      field_simp [hD]
      linarith
    · have hy : orient w q r * p.2 + orient p w r * q.2 + orient p q w * r.2 = D * w.2 := by
        unfold D orient; ring
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      dsimp only [α, β, γ]
      field_simp [hD]
      linarith
  have hp : p ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (Set.mem_insert p _)
  have hq : q ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert q _))
  have hr : r ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton r)))
  have hconv := convex_convexHull ℝ ({p, q, r} : Set (ℝ × ℝ))
  by_cases hab : α + β = 0
  · have ha0 : α = 0 := by linarith
    have hb0 : β = 0 := by linarith
    have hc1 : γ = 1 := by linarith
    have : w = r := by rw [← hw_eq, ha0, hb0, hc1]; simp
    rw [this]; exact hr
  · have hab_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have hm : (α / (α + β)) • p + (β / (α + β)) • q ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) :=
      hconv hp hq (div_nonneg hα hab_pos.le) (div_nonneg hβ hab_pos.le) (by
        rw [← add_div, div_self hab])
    have hw' : (α + β) • ((α / (α + β)) • p + (β / (α + β)) • q) + γ • r = w := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab, mul_div_cancel₀ _ hab]
      exact hw_eq
    rw [← hw']
    exact hconv hm hr hab_pos.le hγ hsum

/-!
## 2. Inductive Horton set construction
-/

private def hB : ℕ → ℝ
  | 0 => 1
  | k + 1 => hB k + (3 * (2 ^ k : ℝ) * hB k + 1)

private def hM (k : ℕ) : ℝ := 3 * (2 ^ k : ℝ) * hB k + 1

private def hy : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, n => if n % 2 = 0 then hy k (n / 2) else hy k (n / 2) + hM k

private def pt (k i : ℕ) : ℝ × ℝ := ((i : ℝ), hy k i)

private noncomputable def H (k : ℕ) : Finset (ℝ × ℝ) := (Finset.range (2 ^ k)).image (pt k)

private lemma hB_pos (k : ℕ) : 0 < hB k := by
  induction k with
  | zero => simp [hB]
  | succ k ih =>
    simp only [hB]
    have : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    nlinarith

private lemma hM_pos (k : ℕ) : 0 < hM k := by
  unfold hM
  have := hB_pos k
  have : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  nlinarith

private lemma hy_bounds (k i : ℕ) : 0 ≤ hy k i ∧ hy k i ≤ hB k := by
  induction k generalizing i with
  | zero => simp [hy, hB]
  | succ k ih =>
    simp only [hy, hB]
    have hm := hM_pos k
    have ⟨h0, h1⟩ := ih (i / 2)
    split_ifs
    · exact ⟨h0, by unfold hM at hm; linarith⟩
    · exact ⟨by linarith, by unfold hM; linarith⟩

private lemma pt_injective (k : ℕ) : Function.Injective (pt k) := by
  intro i j h
  have := congrArg Prod.fst h
  simp only [pt] at this
  exact Nat.cast_injective this

private lemma card_H (k : ℕ) : (H k).card = 2 ^ k := by
  unfold H
  rw [Finset.card_image_of_injective _ (pt_injective k), Finset.card_range]

private lemma hy_even (k i : ℕ) : hy (k + 1) (2 * i) = hy k i := by
  simp [hy]

private lemma hy_odd (k i : ℕ) : hy (k + 1) (2 * i + 1) = hy k i + hM k := by
  simp only [hy]
  rw [if_neg (by omega)]
  have : (2 * i + 1) / 2 = i := by omega
  rw [this]

private lemma orient_even_three (k i₁ i₂ i₃ : ℕ) :
    orient (pt (k + 1) (2 * i₁)) (pt (k + 1) (2 * i₂)) (pt (k + 1) (2 * i₃)) =
      2 * orient (pt k i₁) (pt k i₂) (pt k i₃) := by
  simp only [orient, pt, hy_even]
  push_cast
  ring

private lemma orient_odd_three (k i₁ i₂ i₃ : ℕ) :
    orient (pt (k + 1) (2 * i₁ + 1)) (pt (k + 1) (2 * i₂ + 1)) (pt (k + 1) (2 * i₃ + 1)) =
      2 * orient (pt k i₁) (pt k i₂) (pt k i₃) := by
  simp only [orient, pt, hy_odd]
  push_cast
  ring

private lemma orient_even_even_odd (k : ℕ) {i j l : ℕ}
    (hij : i < j) (hj : j < 2 ^ k) (hl : l < 2 ^ k) :
    0 < orient (pt (k + 1) (2 * i)) (pt (k + 1) (2 * j)) (pt (k + 1) (2 * l + 1)) := by
  simp only [orient, pt, hy_even, hy_odd]
  push_cast
  have hB0 : 0 < hB k := hB_pos k
  have ⟨hi0, hi1⟩ := hy_bounds k i
  have ⟨hj0, hj1⟩ := hy_bounds k j
  have ⟨hl0, hl1⟩ := hy_bounds k l
  have hji : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
    have : i + 1 ≤ j := hij
    have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr this
    push_cast at this; linarith
  have hji_ub : (j : ℝ) - (i : ℝ) ≤ (2 ^ k : ℝ) := by
    have : (j : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hj.le
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hli_lb : -(2 * (2 ^ k : ℝ)) ≤ 2 * (l : ℝ) + 1 - 2 * (i : ℝ) := by
    have : (i : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast (hij.trans hj)
    have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    linarith
  have hli_ub : 2 * (l : ℝ) + 1 - 2 * (i : ℝ) ≤ 2 * (2 ^ k : ℝ) := by
    have : (l : ℝ) + 1 ≤ (2 ^ k : ℝ) := by exact_mod_cast hl
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have h1 : -((2 * (2 ^ k : ℝ)) * hB k) ≤ (2 * (j : ℝ) - 2 * (i : ℝ)) * (hy k l - hy k i) := by
    nlinarith
  have h2 : -((2 * (2 ^ k : ℝ)) * hB k) ≤
      -((2 * (l : ℝ) + 1 - 2 * (i : ℝ)) * (hy k j - hy k i)) := by
    have ha : -(hB k) ≤ hy k j - hy k i := by linarith
    have hb : hy k j - hy k i ≤ hB k := by linarith
    have hmul : (2 * (l : ℝ) + 1 - 2 * (i : ℝ)) * (hy k j - hy k i) ≤ (2 * (2 ^ k : ℝ)) * hB k := by
      rcases le_or_gt 0 (2 * (l : ℝ) + 1 - 2 * (i : ℝ)) with hpos | hneg
      · nlinarith
      · nlinarith
    linarith
  have h3 : 2 * hM k ≤ (2 * (j : ℝ) - 2 * (i : ℝ)) * hM k := by
    have := hM_pos k
    nlinarith
  have hMdef : hM k = 3 * (2 ^ k : ℝ) * hB k + 1 := rfl
  have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  nlinarith

private lemma orient_odd_odd_even (k : ℕ) {i j l : ℕ}
    (hij : i < j) (hj : j < 2 ^ k) (hl : l < 2 ^ k) :
    orient (pt (k + 1) (2 * i + 1)) (pt (k + 1) (2 * j + 1)) (pt (k + 1) (2 * l)) < 0 := by
  simp only [orient, pt, hy_even, hy_odd]
  push_cast
  have hB0 : 0 < hB k := hB_pos k
  have ⟨hi0, hi1⟩ := hy_bounds k i
  have ⟨hj0, hj1⟩ := hy_bounds k j
  have ⟨hl0, hl1⟩ := hy_bounds k l
  have hji : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
    have : i + 1 ≤ j := hij
    have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr this
    push_cast at this; linarith
  have hji_ub : (j : ℝ) - (i : ℝ) ≤ (2 ^ k : ℝ) := by
    have : (j : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hj.le
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hli_lb : -(2 * (2 ^ k : ℝ)) ≤ 2 * (l : ℝ) - (2 * (i : ℝ) + 1) := by
    have : (i : ℝ) + 1 ≤ (2 ^ k : ℝ) := by exact_mod_cast (hij.trans hj)
    have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    linarith
  have hli_ub : 2 * (l : ℝ) - (2 * (i : ℝ) + 1) ≤ 2 * (2 ^ k : ℝ) := by
    have : (l : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hl.le
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have h1 : (2 * (j : ℝ) - 2 * (i : ℝ)) * (hy k l - hy k i) ≤ (2 * (2 ^ k : ℝ)) * hB k := by
    nlinarith
  have h2 : -((2 * (l : ℝ) - (2 * (i : ℝ) + 1)) * (hy k j - hy k i)) ≤
      (2 * (2 ^ k : ℝ)) * hB k := by
    have ha : -(hB k) ≤ hy k j - hy k i := by linarith
    have hb : hy k j - hy k i ≤ hB k := by linarith
    have hmul : -((2 * (2 ^ k : ℝ)) * hB k) ≤
        (2 * (l : ℝ) - (2 * (i : ℝ) + 1)) * (hy k j - hy k i) := by
      rcases le_or_gt 0 (2 * (l : ℝ) - (2 * (i : ℝ) + 1)) with hpos | hneg
      · nlinarith
      · nlinarith
    linarith
  have h3 : 2 * hM k ≤ (2 * (j : ℝ) - 2 * (i : ℝ)) * hM k := by
    have := hM_pos k
    nlinarith
  have hMdef : hM k = 3 * (2 ^ k : ℝ) * hB k + 1 := rfl
  have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  nlinarith

private lemma orient_ne_zero_of_lt (k : ℕ) :
    ∀ {a b c : ℕ}, a < b → b < c → c < 2 ^ k → orient (pt k a) (pt k b) (pt k c) ≠ 0 := by
  induction k with
  | zero => intro a b c hab hbc hc; omega
  | succ k ih =>
    intro a b c hab hbc hc
    have ha2 : a / 2 < 2 ^ k := by omega
    have hb2 : b / 2 < 2 ^ k := by omega
    have hc2 : c / 2 < 2 ^ k := by omega
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc' | hc'
    · have hae : a = 2 * (a / 2) := by omega
      have hbe : b = 2 * (b / 2) := by omega
      have hce : c = 2 * (c / 2) := by omega
      rw [hae, hbe, hce, orient_even_three]
      exact mul_ne_zero two_ne_zero (ih (by omega) (by omega) hc2)
    · have hae : a = 2 * (a / 2) := by omega
      have hbe : b = 2 * (b / 2) := by omega
      have hco : c = 2 * (c / 2) + 1 := by omega
      rw [hae, hbe, hco]
      exact (orient_even_even_odd k (by omega) hb2 hc2).ne'
    · have hae : a = 2 * (a / 2) := by omega
      have hbo : b = 2 * (b / 2) + 1 := by omega
      have hce : c = 2 * (c / 2) := by omega
      rw [hae, hbo, hce, ← neg_ne_zero, ← orient_swap23]
      exact (orient_even_even_odd k (by omega) hc2 hb2).ne'
    · have hae : a = 2 * (a / 2) := by omega
      have hbo : b = 2 * (b / 2) + 1 := by omega
      have hco : c = 2 * (c / 2) + 1 := by omega
      rw [hae, hbo, hco, ← orient_cyc]
      exact (orient_odd_odd_even k (by omega) hc2 ha2).ne
    · have hao : a = 2 * (a / 2) + 1 := by omega
      have hbe : b = 2 * (b / 2) := by omega
      have hce : c = 2 * (c / 2) := by omega
      rw [hao, hbe, hce, ← orient_cyc]
      exact (orient_even_even_odd k (by omega) hc2 ha2).ne'
    · have hao : a = 2 * (a / 2) + 1 := by omega
      have hbe : b = 2 * (b / 2) := by omega
      have hco : c = 2 * (c / 2) + 1 := by omega
      rw [hao, hbe, hco, ← neg_ne_zero, ← orient_swap23]
      exact (orient_odd_odd_even k (by omega) hc2 hb2).ne
    · have hao : a = 2 * (a / 2) + 1 := by omega
      have hbo : b = 2 * (b / 2) + 1 := by omega
      have hce : c = 2 * (c / 2) := by omega
      rw [hao, hbo, hce]
      exact (orient_odd_odd_even k (by omega) hb2 hc2).ne
    · have hao : a = 2 * (a / 2) + 1 := by omega
      have hbo : b = 2 * (b / 2) + 1 := by omega
      have hco : c = 2 * (c / 2) + 1 := by omega
      rw [hao, hbo, hco, orient_odd_three]
      exact mul_ne_zero two_ne_zero (ih (by omega) (by omega) hc2)

private lemma genPos_H (k : ℕ) : GenPos (H k) := by
  intro S hS hcard
  rw [Finset.card_eq_three] at hcard
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := hcard
  have hp : p ∈ H k := hS (by simp)
  have hq : q ∈ H k := hS (by simp)
  have hr : r ∈ H k := hS (by simp)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
  rw [Finset.mem_range] at ha hb hc
  have hab : a ≠ b := fun h => hpq (by rw [h])
  have hac : a ≠ c := fun h => hpr (by rw [h])
  have hbc : b ≠ c := fun h => hqr (by rw [h])
  -- Sort {a, b, c}
  have hne : ∀ x y z : ℕ, x < y → y < z → z < 2 ^ k →
      ¬ Collinear ℝ ({pt k x, pt k y, pt k z} : Set (ℝ × ℝ)) :=
    fun x y z hxy hyz hz => orient_ne_zero_not_collinear (orient_ne_zero_of_lt k hxy hyz hz)
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hac with h3 | h3
  · exact hne a b c h1 h2 hc
  · omega
  · have hset : ({pt k a, pt k b, pt k c} : Set (ℝ × ℝ)) = {pt k a, pt k c, pt k b} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hne a c b h3 h2 hb
  · have hset : ({pt k a, pt k b, pt k c} : Set (ℝ × ℝ)) = {pt k c, pt k a, pt k b} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hne c a b h3 h1 hb
  · have hset : ({pt k a, pt k b, pt k c} : Set (ℝ × ℝ)) = {pt k b, pt k a, pt k c} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hne b a c h1 h3 hc
  · have hset : ({pt k a, pt k b, pt k c} : Set (ℝ × ℝ)) = {pt k b, pt k c, pt k a} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hne b c a h2 h3 ha
  · omega
  · have hset : ({pt k a, pt k b, pt k c} : Set (ℝ × ℝ)) = {pt k c, pt k b, pt k a} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hne c b a h2 h1 ha

/-!
## 3. Upper-open and lower-open index subsets and linear bounds
-/

private def IsUpperOpenIdx (k : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ Finset.range (2 ^ k) ∧
  ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ w ∈ Finset.range (2 ^ k), i < w → w < j →
    orient (pt k i) (pt k j) (pt k w) < 0

private def IsLowerOpenIdx (k : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ Finset.range (2 ^ k) ∧
  ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ w ∈ Finset.range (2 ^ k), i < w → w < j →
    0 < orient (pt k i) (pt k j) (pt k w)

private noncomputable def upperOpen (k r : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range (2 ^ k)).powersetCard r).filter (IsUpperOpenIdx k)

private noncomputable def lowerOpen (k r : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range (2 ^ k)).powersetCard r).filter (IsLowerOpenIdx k)

private def evenHalf (I : Finset ℕ) : Finset ℕ := (I.filter (fun n => n % 2 = 0)).image (· / 2)
private def oddHalf (I : Finset ℕ) : Finset ℕ := (I.filter (fun n => n % 2 = 1)).image (· / 2)

private lemma mem_evenHalf {I : Finset ℕ} {m : ℕ} : m ∈ evenHalf I ↔ 2 * m ∈ I := by
  simp only [evenHalf, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨n, ⟨hn, hmod⟩, rfl⟩
    have : 2 * (n / 2) = n := by omega
    rw [this]; exact hn
  · intro h
    exact ⟨2 * m, ⟨h, by omega⟩, by omega⟩

private lemma mem_oddHalf {I : Finset ℕ} {m : ℕ} : m ∈ oddHalf I ↔ 2 * m + 1 ∈ I := by
  simp only [oddHalf, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨n, ⟨hn, hmod⟩, rfl⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact hn
  · intro h
    exact ⟨2 * m + 1, ⟨h, by omega⟩, by omega⟩

private lemma card_evenHalf_add_oddHalf (I : Finset ℕ) :
    (evenHalf I).card + (oddHalf I).card = I.card := by
  have he : (evenHalf I).card = (I.filter (fun n => n % 2 = 0)).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    omega
  have ho : (oddHalf I).card = (I.filter (fun n => n % 2 = 1)).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    omega
  rw [he, ho]
  have hdisj : Disjoint (I.filter (fun n => n % 2 = 0)) (I.filter (fun n => n % 2 = 1)) := by
    rw [Finset.disjoint_filter]
    intro n _ h0 h1; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · left; exact ⟨h, hm⟩
    · right; exact ⟨h, hm⟩

private lemma eq_of_evenHalf_oddHalf {I J : Finset ℕ}
    (he : evenHalf I = evenHalf J) (ho : oddHalf I = oddHalf J) : I = J := by
  ext n
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, ← mem_evenHalf, ← mem_evenHalf, he]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, ← mem_oddHalf, ← mem_oddHalf, ho]

private lemma upperOpen_oddHalf {k : ℕ} {I : Finset ℕ} (hI : IsUpperOpenIdx (k + 1) I) :
    IsUpperOpenIdx k (oddHalf I) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [mem_oddHalf] at hm
    have := Finset.mem_range.mp (hI.1 hm)
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj hij w hw hiw hwj
    rw [mem_oddHalf] at hi hj
    rw [Finset.mem_range] at hw
    have h := hI.2 (2 * i + 1) hi (2 * j + 1) hj (by omega) (2 * w + 1)
      (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
    rw [orient_odd_three] at h
    linarith

private lemma lowerOpen_evenHalf {k : ℕ} {I : Finset ℕ} (hI : IsLowerOpenIdx (k + 1) I) :
    IsLowerOpenIdx k (evenHalf I) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [mem_evenHalf] at hm
    have := Finset.mem_range.mp (hI.1 hm)
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj hij w hw hiw hwj
    rw [mem_evenHalf] at hi hj
    rw [Finset.mem_range] at hw
    have h := hI.2 (2 * i) hi (2 * j) hj (by omega) (2 * w)
      (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
    rw [orient_even_three] at h
    linarith

private lemma upperOpen_evenHalf_card_le_one {k : ℕ} {I : Finset ℕ}
    (hI : IsUpperOpenIdx (k + 1) I) : (evenHalf I).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  wlog hab : a < b generalizing a b
  · exact this b hb a ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
  rw [mem_evenHalf] at ha hb
  have hb_lt : b < 2 ^ k := by have := Finset.mem_range.mp (hI.1 hb); omega
  have h1 := hI.2 (2 * a) ha (2 * b) hb (by omega) (2 * a + 1)
    (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
  have h2 := orient_even_even_odd k hab hb_lt (hab.trans hb_lt)
  linarith

private lemma lowerOpen_oddHalf_card_le_one {k : ℕ} {I : Finset ℕ}
    (hI : IsLowerOpenIdx (k + 1) I) : (oddHalf I).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  wlog hab : a < b generalizing a b
  · exact this b hb a ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
  rw [mem_oddHalf] at ha hb
  have hb_lt : b < 2 ^ k := by have := Finset.mem_range.mp (hI.1 hb); omega
  have h1 := hI.2 (2 * a + 1) ha (2 * b + 1) hb (by omega) (2 * b)
    (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
  have h2 := orient_odd_odd_even k hab hb_lt hb_lt
  linarith

private lemma upperOpen_left_max {k m : ℕ} {I : Finset ℕ}
    (hI : IsUpperOpenIdx (k + 1) I) (hm : m ∈ evenHalf I)
    (hL : ((oddHalf I).filter (· < m)).Nonempty) :
    ((oddHalf I).filter (· < m)).max' hL + 1 = m := by
  set L := (oddHalf I).filter (· < m)
  set j := L.max' hL
  have hj_mem : j ∈ L := Finset.max'_mem L hL
  have ⟨hj_odd, hjm⟩ := Finset.mem_filter.mp hj_mem
  rw [mem_evenHalf] at hm
  rw [mem_oddHalf] at hj_odd
  have hm_lt : m < 2 ^ k := by have := Finset.mem_range.mp (hI.1 hm); omega
  by_contra hne
  have hj1 : j + 1 < m := by omega
  have h1 := hI.2 (2 * j + 1) hj_odd (2 * m) hm (by omega) (2 * (j + 1) + 1)
    (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
  have h2 := orient_odd_odd_even k (by omega : j < j + 1) (by omega) hm_lt
  rw [orient_swap23] at h1
  linarith

private lemma upperOpen_right_min {k m : ℕ} {I : Finset ℕ}
    (hI : IsUpperOpenIdx (k + 1) I) (hm : m ∈ evenHalf I)
    (hR : ((oddHalf I).filter (m ≤ ·)).Nonempty) :
    ((oddHalf I).filter (m ≤ ·)).min' hR = m := by
  set R := (oddHalf I).filter (m ≤ ·)
  set j := R.min' hR
  have hj_mem : j ∈ R := Finset.min'_mem R hR
  have ⟨hj_odd, hmj⟩ := Finset.mem_filter.mp hj_mem
  rw [mem_evenHalf] at hm
  rw [mem_oddHalf] at hj_odd
  have hj_lt : j < 2 ^ k := by have := Finset.mem_range.mp (hI.1 hj_odd); omega
  have hm_lt : m < 2 ^ k := by have := Finset.mem_range.mp (hI.1 hm); omega
  by_contra hne
  have hmj' : m < j := by omega
  have h1 := hI.2 (2 * m) hm (2 * j + 1) hj_odd (by omega) (2 * m + 1)
    (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
  have h2 := orient_odd_odd_even k hmj' hj_lt hm_lt
  have h3 : orient (pt (k + 1) (2 * m)) (pt (k + 1) (2 * j + 1)) (pt (k + 1) (2 * m + 1)) =
      -orient (pt (k + 1) (2 * m + 1)) (pt (k + 1) (2 * j + 1)) (pt (k + 1) (2 * m)) := by
    unfold orient; ring
  linarith

private lemma lowerOpen_left_max {k m : ℕ} {I : Finset ℕ}
    (hI : IsLowerOpenIdx (k + 1) I) (hm : m ∈ oddHalf I)
    (hL : ((evenHalf I).filter (· ≤ m)).Nonempty) :
    ((evenHalf I).filter (· ≤ m)).max' hL = m := by
  set L := (evenHalf I).filter (· ≤ m)
  set j := L.max' hL
  have hj_mem : j ∈ L := Finset.max'_mem L hL
  have ⟨hj_even, hjm⟩ := Finset.mem_filter.mp hj_mem
  rw [mem_oddHalf] at hm
  rw [mem_evenHalf] at hj_even
  have hm_lt : m < 2 ^ k := by have := Finset.mem_range.mp (hI.1 hm); omega
  by_contra hne
  have hjm' : j < m := by omega
  have h1 := hI.2 (2 * j) hj_even (2 * m + 1) hm (by omega) (2 * m)
    (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
  have h2 := orient_even_even_odd k hjm' hm_lt hm_lt
  rw [orient_swap23] at h1
  linarith

private lemma lowerOpen_right_min {k m : ℕ} {I : Finset ℕ}
    (hI : IsLowerOpenIdx (k + 1) I) (hm : m ∈ oddHalf I)
    (hR : ((evenHalf I).filter (m < ·)).Nonempty) :
    ((evenHalf I).filter (m < ·)).min' hR = m + 1 := by
  set R := (evenHalf I).filter (m < ·)
  set j := R.min' hR
  have hj_mem : j ∈ R := Finset.min'_mem R hR
  have ⟨hj_even, hmj⟩ := Finset.mem_filter.mp hj_mem
  rw [mem_oddHalf] at hm
  rw [mem_evenHalf] at hj_even
  have hj_lt : j < 2 ^ k := by have := Finset.mem_range.mp (hI.1 hj_even); omega
  have hm_lt : m < 2 ^ k := by have := Finset.mem_range.mp (hI.1 hm); omega
  by_contra hne
  have hm1j : m + 1 < j := by omega
  have h1 := hI.2 (2 * m + 1) hm (2 * j) hj_even (by omega) (2 * (m + 1))
    (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
  have h2 := orient_even_even_odd k hm1j hj_lt hm_lt
  have h3 : orient (pt (k + 1) (2 * m + 1)) (pt (k + 1) (2 * j)) (pt (k + 1) (2 * (m + 1))) =
      -orient (pt (k + 1) (2 * (m + 1))) (pt (k + 1) (2 * j)) (pt (k + 1) (2 * m + 1)) := by
    unfold orient; ring
  linarith

private lemma subset_upperOpen {k : ℕ} {I J : Finset ℕ}
    (hI : IsUpperOpenIdx k I) (hJI : J ⊆ I) : IsUpperOpenIdx k J :=
  ⟨hJI.trans hI.1, fun i hi j hj hij w hw hiw hwj => hI.2 i (hJI hi) j (hJI hj) hij w hw hiw hwj⟩

private lemma subset_lowerOpen {k : ℕ} {I J : Finset ℕ}
    (hI : IsLowerOpenIdx k I) (hJI : J ⊆ I) : IsLowerOpenIdx k J :=
  ⟨hJI.trans hI.1, fun i hi j hj hij w hw hiw hwj => hI.2 i (hJI hi) j (hJI hj) hij w hw hiw hwj⟩

-- Helper: cardinality of a finset injecting into a disjoint union / sum of pieces
private lemma card_filter_le_of_inj {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hmap : ∀ a ∈ s, f a ∈ t) (hinj : Set.InjOn f s) :
    s.card ≤ t.card :=
  Finset.card_le_card_of_injOn f (fun a ha => hmap a ha) hinj

private lemma upperOpen_bounds (k : ℕ) :
    (upperOpen k 1).card ≤ 1 * 2 ^ k ∧
    (upperOpen k 2).card ≤ 2 * 2 ^ k ∧
    (upperOpen k 3).card ≤ 5 * 2 ^ k ∧
    (upperOpen k 4).card ≤ 14 * 2 ^ k := by
  classical
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (upperOpen 0 1).card ≤ ((Finset.range 1).powersetCard 1).card :=
            Finset.card_filter_le _ _
        _ = 1 := by simp
    · calc (upperOpen 0 2).card ≤ ((Finset.range 1).powersetCard 2).card :=
            Finset.card_filter_le _ _
        _ = 0 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
        _ ≤ 2 * 2 ^ 0 := by norm_num
    · calc (upperOpen 0 3).card ≤ ((Finset.range 1).powersetCard 3).card :=
            Finset.card_filter_le _ _
        _ = 0 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
        _ ≤ 5 * 2 ^ 0 := by norm_num
    · calc (upperOpen 0 4).card ≤ ((Finset.range 1).powersetCard 4).card :=
            Finset.card_filter_le _ _
        _ = 0 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
        _ ≤ 14 * 2 ^ 0 := by norm_num
  | succ k ih =>
    obtain ⟨hu1, hu2, hu3, hu4⟩ := ih
    -- Common helper: sets with evenHalf = ∅ inject into upperOpen k r
    have h_no_even : ∀ r, ((upperOpen (k + 1) r).filter (fun I => evenHalf I = ∅)).card ≤
        (upperOpen k r).card := by
      intro r
      refine card_filter_le_of_inj _ _ oddHalf ?_ ?_
      · intro I hI
        rw [Finset.mem_filter] at hI
        have hIu := (Finset.mem_filter.mp hI.1).2
        have hIcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI.1).1).2
        have hodd_u := upperOpen_oddHalf hIu
        have hcard : (oddHalf I).card = r := by
          have := card_evenHalf_add_oddHalf I
          rw [hI.2, Finset.card_empty, zero_add] at this
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hodd_u.1, hcard⟩, hodd_u⟩
      · intro I hI J hJ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
        exact eq_of_evenHalf_oddHalf (by rw [hI.2, hJ.2]) hEq
    -- Common helper: split by evenHalf = ∅ vs evenHalf.card = 1
    have h_split : ∀ r, (upperOpen (k + 1) r).card ≤
        (upperOpen k r).card +
        ((upperOpen (k + 1) r).filter (fun I => (evenHalf I).card = 1)).card := by
      intro r
      have hsub : upperOpen (k + 1) r ⊆
          (upperOpen (k + 1) r).filter (fun I => evenHalf I = ∅) ∪
          (upperOpen (k + 1) r).filter (fun I => (evenHalf I).card = 1) := by
        intro I hI
        have hle := upperOpen_evenHalf_card_le_one (Finset.mem_filter.mp hI).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · left; exact ⟨hI, Finset.card_eq_zero.mp h0⟩
        · right; exact ⟨hI, h1⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (h_no_even r) _))
    -- Helper: given I with evenHalf I = {m}, decompose oddHalf I into L (< m) and R (≥ m)
    let getM (I : Finset ℕ) : ℕ := (evenHalf I).sum id
    let getL (I : Finset ℕ) : Finset ℕ := (oddHalf I).filter (· < getM I)
    let getR (I : Finset ℕ) : Finset ℕ := (oddHalf I).filter (getM I ≤ ·)
    have h_even_sing : ∀ I, (evenHalf I).card = 1 → evenHalf I = {getM I} := by
      intro I hc
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hc
      have : getM I = m := by simp [getM, hm]
      rw [this, hm]
    have h_LR_card : ∀ I, (getL I).card + (getR I).card = (oddHalf I).card := by
      intro I
      have hdisj : Disjoint (getL I) (getR I) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [getL, getR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_or_ge x (getM I) with hlt | hge
        · left; exact ⟨h, hlt⟩
        · right; exact ⟨h, hge⟩
    have h_LR_union : ∀ I, getL I ∪ getR I = oddHalf I := by
      intro I; ext x; simp only [getL, getR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_or_ge x (getM I) with hlt | hge
        · left; exact ⟨h, hlt⟩
        · right; exact ⟨h, hge⟩
    have h_getM_lt : ∀ r I, I ∈ upperOpen (k + 1) r → (evenHalf I).card = 1 →
        getM I ∈ Finset.range (2 ^ k) := by
      intro r I hI hc
      have hm : getM I ∈ evenHalf I := by rw [h_even_sing I hc]; simp
      rw [mem_evenHalf] at hm
      have := Finset.mem_range.mp ((Finset.mem_filter.mp hI).2.1 hm)
      exact Finset.mem_range.mpr (by omega)
    have h_L_sing : ∀ r I, I ∈ upperOpen (k + 1) r → (evenHalf I).card = 1 →
        (getL I).card = 1 → getL I = {getM I - 1} := by
      intro r I hI hc hLc
      have hm : getM I ∈ evenHalf I := by rw [h_even_sing I hc]; simp
      have hLne : (getL I).Nonempty := Finset.card_pos.mp (by omega)
      have hmax := upperOpen_left_max (Finset.mem_filter.mp hI).2 hm hLne
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hLc
      have : (getL I).max' hLne = x := by simp [hx]
      rw [this] at hmax
      rw [hx]; congr 1; omega
    have h_R_sing : ∀ r I, I ∈ upperOpen (k + 1) r → (evenHalf I).card = 1 →
        (getR I).card = 1 → getR I = {getM I} := by
      intro r I hI hc hRc
      have hm : getM I ∈ evenHalf I := by rw [h_even_sing I hc]; simp
      have hRne : (getR I).Nonempty := Finset.card_pos.mp (by omega)
      have hmin := upperOpen_right_min (Finset.mem_filter.mp hI).2 hm hRne
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hRc
      have : (getR I).min' hRne = x := by simp [hx]
      rw [this] at hmin
      rw [hx, hmin]
    -- Bound for r = 1
    have h1_bound : (upperOpen (k + 1) 1).card ≤ 1 * 2 ^ (k + 1) := by
      calc (upperOpen (k + 1) 1).card ≤ ((Finset.range (2 ^ (k + 1))).powersetCard 1).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ (k + 1) := by simp
        _ = 1 * 2 ^ (k + 1) := by ring
    -- Bound for r = 2
    have h2_bound : (upperOpen (k + 1) 2).card ≤ 2 * 2 ^ (k + 1) := by
      set S := (upperOpen (k + 1) 2).filter (fun I => (evenHalf I).card = 1)
      have hS : S.card ≤ 2 * 2 ^ k := by
        have hsub : S ⊆ S.filter (fun I => (getL I).card = 1) ∪
            S.filter (fun I => (getR I).card = 1) := by
          intro I hI
          have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1).2
          have h1 := card_evenHalf_add_oddHalf I
          have h2 := h_LR_card I
          have he1 := (Finset.mem_filter.mp hI).2
          have hdisj : (getL I).card = 1 ∨ (getR I).card = 1 := by omega
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hdisj with h | h
          · left; exact ⟨hI, h⟩
          · right; exact ⟨hI, h⟩
        have hA : (S.filter (fun I => (getL I).card = 1)).card ≤ (Finset.range (2 ^ k)).card := by
          refine card_filter_le_of_inj _ _ getM ?_ ?_
          · intro I hI
            exact h_getM_lt 2 I (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
          · intro I hI J hJ hM
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hRI : getR I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hRJ : getR J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hLI := h_L_sing 2 I hI1.1 hI1.2 hI.2
            have hLJ := h_L_sing 2 J hJ1.1 hJ1.2 hJ.2
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J, hLI, hLJ, hRI, hRJ, hM])
        have hB' : (S.filter (fun I => (getR I).card = 1)).card ≤ (Finset.range (2 ^ k)).card := by
          refine card_filter_le_of_inj _ _ getM ?_ ?_
          · intro I hI
            exact h_getM_lt 2 I (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
          · intro I hI J hJ hM
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hLI : getL I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hLJ : getL J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hRI := h_R_sing 2 I hI1.1 hI1.2 hI.2
            have hRJ := h_R_sing 2 J hJ1.1 hJ1.2 hJ.2
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J, hLI, hLJ, hRI, hRJ, hM])
        calc S.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ (Finset.range (2 ^ k)).card + (Finset.range (2 ^ k)).card := Nat.add_le_add hA hB'
          _ = 2 * 2 ^ k := by simp; ring
      have hsp := h_split 2
      change _ ≤ _ + S.card at hsp
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    -- Bound for r = 3
    have h3_bound : (upperOpen (k + 1) 3).card ≤ 5 * 2 ^ (k + 1) := by
      set S := (upperOpen (k + 1) 3).filter (fun I => (evenHalf I).card = 1)
      have hS : S.card ≤ 2 ^ k + (upperOpen k 2).card + (upperOpen k 2).card := by
        have hsub : S ⊆ S.filter (fun I => (getL I).card = 1 ∧ (getR I).card = 1) ∪
            (S.filter (fun I => (getL I).card = 2) ∪ S.filter (fun I => (getR I).card = 2)) := by
          intro I hI
          have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1).2
          have h1 := card_evenHalf_add_oddHalf I
          have h2 := h_LR_card I
          have he1 := (Finset.mem_filter.mp hI).2
          simp only [Finset.mem_union, Finset.mem_filter]
          have hcases : ((getL I).card = 1 ∧ (getR I).card = 1) ∨ (getL I).card = 2 ∨ (getR I).card = 2 := by omega
          rcases hcases with h | h | h
          · left; exact ⟨hI, h⟩
          · right; left; exact ⟨hI, h⟩
          · right; right; exact ⟨hI, h⟩
        have h11 : (S.filter (fun I => (getL I).card = 1 ∧ (getR I).card = 1)).card ≤
            (Finset.range (2 ^ k)).card := by
          refine card_filter_le_of_inj _ _ getM ?_ ?_
          · intro I hI
            exact h_getM_lt 3 I (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
          · intro I hI J hJ hM
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J,
                      h_L_sing 3 I hI1.1 hI1.2 hI.2.1, h_L_sing 3 J hJ1.1 hJ1.2 hJ.2.1,
                      h_R_sing 3 I hI1.1 hI1.2 hI.2.2, h_R_sing 3 J hJ1.1 hJ1.2 hJ.2.2, hM])
        have h20 : (S.filter (fun I => (getL I).card = 2)).card ≤ (upperOpen k 2).card := by
          refine card_filter_le_of_inj _ _ getL ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hLu := subset_upperOpen (upperOpen_oddHalf hIu) (Finset.filter_subset (· < getM I) (oddHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hLu.1, hI.2⟩, hLu⟩
          · intro I hI J hJ hL
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hRI : getR I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hRJ : getR J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hLneI : (getL I).Nonempty := Finset.card_pos.mp (by omega)
            have hLneJ : (getL J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := upperOpen_left_max (Finset.mem_filter.mp hI1.1).2 (by rw [h_even_sing I hI1.2]; simp) hLneI
            have hmJ := upperOpen_left_max (Finset.mem_filter.mp hJ1.1).2 (by rw [h_even_sing J hJ1.2]; simp) hLneJ
            have hM : getM I = getM J := by
              have hmax : (getL I).max' hLneI = (getL J).max' hLneJ := by simp only [hL]
              change (getL I).max' hLneI + 1 = getM I at hmI
              change (getL J).max' hLneJ + 1 = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J, hL, hRI, hRJ])
        have h02 : (S.filter (fun I => (getR I).card = 2)).card ≤ (upperOpen k 2).card := by
          refine card_filter_le_of_inj _ _ getR ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hRu := subset_upperOpen (upperOpen_oddHalf hIu) (Finset.filter_subset (getM I ≤ ·) (oddHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRu.1, hI.2⟩, hRu⟩
          · intro I hI J hJ hR
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hLI : getL I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hLJ : getL J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hRneI : (getR I).Nonempty := Finset.card_pos.mp (by omega)
            have hRneJ : (getR J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := upperOpen_right_min (Finset.mem_filter.mp hI1.1).2 (by rw [h_even_sing I hI1.2]; simp) hRneI
            have hmJ := upperOpen_right_min (Finset.mem_filter.mp hJ1.1).2 (by rw [h_even_sing J hJ1.2]; simp) hRneJ
            have hM : getM I = getM J := by
              have hmin : (getR I).min' hRneI = (getR J).min' hRneJ := by simp only [hR]
              change (getR I).min' hRneI = getM I at hmI
              change (getR J).min' hRneJ = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J, hLI, hLJ, hR])
        calc S.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
          _ ≤ (Finset.range (2 ^ k)).card + ((upperOpen k 2).card + (upperOpen k 2).card) :=
              Nat.add_le_add h11 (Nat.add_le_add h20 h02)
          _ = 2 ^ k + (upperOpen k 2).card + (upperOpen k 2).card := by simp; ring
      have hsp := h_split 3
      change _ ≤ _ + S.card at hsp
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    -- Bound for r = 4
    have h4_bound : (upperOpen (k + 1) 4).card ≤ 14 * 2 ^ (k + 1) := by
      set S := (upperOpen (k + 1) 4).filter (fun I => (evenHalf I).card = 1)
      have hS : S.card ≤ (upperOpen k 3).card + (upperOpen k 3).card +
          (upperOpen k 2).card + (upperOpen k 2).card := by
        have hsub : S ⊆ (S.filter (fun I => (getL I).card = 3) ∪
            S.filter (fun I => (getR I).card = 3)) ∪
            (S.filter (fun I => (getL I).card = 2) ∪
            S.filter (fun I => (getR I).card = 2)) := by
          intro I hI
          have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1).2
          have h1 := card_evenHalf_add_oddHalf I
          have h2 := h_LR_card I
          have he1 := (Finset.mem_filter.mp hI).2
          simp only [Finset.mem_union, Finset.mem_filter]
          have hcases : (getL I).card = 3 ∨ (getR I).card = 3 ∨ (getL I).card = 2 ∨ (getR I).card = 2 := by omega
          rcases hcases with h | h | h | h
          · left; left; exact ⟨hI, h⟩
          · left; right; exact ⟨hI, h⟩
          · right; left; exact ⟨hI, h⟩
          · right; right; exact ⟨hI, h⟩
        have h30 : (S.filter (fun I => (getL I).card = 3)).card ≤ (upperOpen k 3).card := by
          refine card_filter_le_of_inj _ _ getL ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hLu := subset_upperOpen (upperOpen_oddHalf hIu) (Finset.filter_subset (· < getM I) (oddHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hLu.1, hI.2⟩, hLu⟩
          · intro I hI J hJ hL
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hRI : getR I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hRJ : getR J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hLneI : (getL I).Nonempty := Finset.card_pos.mp (by omega)
            have hLneJ : (getL J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := upperOpen_left_max (Finset.mem_filter.mp hI1.1).2 (by rw [h_even_sing I hI1.2]; simp) hLneI
            have hmJ := upperOpen_left_max (Finset.mem_filter.mp hJ1.1).2 (by rw [h_even_sing J hJ1.2]; simp) hLneJ
            have hM : getM I = getM J := by
              have hmax : (getL I).max' hLneI = (getL J).max' hLneJ := by simp only [hL]
              change (getL I).max' hLneI + 1 = getM I at hmI
              change (getL J).max' hLneJ + 1 = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J, hL, hRI, hRJ])
        have h03 : (S.filter (fun I => (getR I).card = 3)).card ≤ (upperOpen k 3).card := by
          refine card_filter_le_of_inj _ _ getR ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hRu := subset_upperOpen (upperOpen_oddHalf hIu) (Finset.filter_subset (getM I ≤ ·) (oddHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRu.1, hI.2⟩, hRu⟩
          · intro I hI J hJ hR
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hLI : getL I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hLJ : getL J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hRneI : (getR I).Nonempty := Finset.card_pos.mp (by omega)
            have hRneJ : (getR J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := upperOpen_right_min (Finset.mem_filter.mp hI1.1).2 (by rw [h_even_sing I hI1.2]; simp) hRneI
            have hmJ := upperOpen_right_min (Finset.mem_filter.mp hJ1.1).2 (by rw [h_even_sing J hJ1.2]; simp) hRneJ
            have hM : getM I = getM J := by
              have hmin : (getR I).min' hRneI = (getR J).min' hRneJ := by simp only [hR]
              change (getR I).min' hRneI = getM I at hmI
              change (getR J).min' hRneJ = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J, hLI, hLJ, hR])
        have h21 : (S.filter (fun I => (getL I).card = 2)).card ≤ (upperOpen k 2).card := by
          refine card_filter_le_of_inj _ _ getL ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hLu := subset_upperOpen (upperOpen_oddHalf hIu) (Finset.filter_subset (· < getM I) (oddHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hLu.1, hI.2⟩, hLu⟩
          · intro I hI J hJ hL
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hRcI : (getR I).card = 1 := by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega
            have hRcJ : (getR J).card = 1 := by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega
            have hLneI : (getL I).Nonempty := Finset.card_pos.mp (by omega)
            have hLneJ : (getL J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := upperOpen_left_max (Finset.mem_filter.mp hI1.1).2 (by rw [h_even_sing I hI1.2]; simp) hLneI
            have hmJ := upperOpen_left_max (Finset.mem_filter.mp hJ1.1).2 (by rw [h_even_sing J hJ1.2]; simp) hLneJ
            have hM : getM I = getM J := by
              have hmax : (getL I).max' hLneI = (getL J).max' hLneJ := by simp only [hL]
              change (getL I).max' hLneI + 1 = getM I at hmI
              change (getL J).max' hLneJ + 1 = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J, hL,
                      h_R_sing 4 I hI1.1 hI1.2 hRcI, h_R_sing 4 J hJ1.1 hJ1.2 hRcJ, hM])
        have h12 : (S.filter (fun I => (getR I).card = 2)).card ≤ (upperOpen k 2).card := by
          refine card_filter_le_of_inj _ _ getR ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hRu := subset_upperOpen (upperOpen_oddHalf hIu) (Finset.filter_subset (getM I ≤ ·) (oddHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRu.1, hI.2⟩, hRu⟩
          · intro I hI J hJ hR
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hLcI : (getL I).card = 1 := by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega
            have hLcJ : (getL J).card = 1 := by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega
            have hRneI : (getR I).Nonempty := Finset.card_pos.mp (by omega)
            have hRneJ : (getR J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := upperOpen_right_min (Finset.mem_filter.mp hI1.1).2 (by rw [h_even_sing I hI1.2]; simp) hRneI
            have hmJ := upperOpen_right_min (Finset.mem_filter.mp hJ1.1).2 (by rw [h_even_sing J hJ1.2]; simp) hRneJ
            have hM : getM I = getM J := by
              have hmin : (getR I).min' hRneI = (getR J).min' hRneJ := by simp only [hR]
              change (getR I).min' hRneI = getM I at hmI
              change (getR J).min' hRneJ = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [h_even_sing I hI1.2, h_even_sing J hJ1.2, hM])
              (by rw [← h_LR_union I, ← h_LR_union J,
                      h_L_sing 4 I hI1.1 hI1.2 hLcI, h_L_sing 4 J hJ1.1 hJ1.2 hLcJ, hR, hM])
        calc S.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := (Finset.card_union_le _ _).trans
              (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
          _ ≤ _ := Nat.add_le_add (Nat.add_le_add h30 h03) (Nat.add_le_add h21 h12)
          _ = _ := by ring
      have hsp := h_split 4
      change _ ≤ _ + S.card at hsp
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    exact ⟨h1_bound, h2_bound, h3_bound, h4_bound⟩

private lemma lowerOpen_bounds (k : ℕ) :
    (lowerOpen k 1).card ≤ 1 * 2 ^ k ∧
    (lowerOpen k 2).card ≤ 2 * 2 ^ k ∧
    (lowerOpen k 3).card ≤ 5 * 2 ^ k ∧
    (lowerOpen k 4).card ≤ 14 * 2 ^ k := by
  classical
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (lowerOpen 0 1).card ≤ ((Finset.range 1).powersetCard 1).card :=
            Finset.card_filter_le _ _
        _ = 1 := by simp
    · calc (lowerOpen 0 2).card ≤ ((Finset.range 1).powersetCard 2).card :=
            Finset.card_filter_le _ _
        _ = 0 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
        _ ≤ 2 * 2 ^ 0 := by norm_num
    · calc (lowerOpen 0 3).card ≤ ((Finset.range 1).powersetCard 3).card :=
            Finset.card_filter_le _ _
        _ = 0 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
        _ ≤ 5 * 2 ^ 0 := by norm_num
    · calc (lowerOpen 0 4).card ≤ ((Finset.range 1).powersetCard 4).card :=
            Finset.card_filter_le _ _
        _ = 0 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
        _ ≤ 14 * 2 ^ 0 := by norm_num
  | succ k ih =>
    obtain ⟨hd1, hd2, hd3, hd4⟩ := ih
    have h_no_odd : ∀ r, ((lowerOpen (k + 1) r).filter (fun I => oddHalf I = ∅)).card ≤
        (lowerOpen k r).card := by
      intro r
      refine card_filter_le_of_inj _ _ evenHalf ?_ ?_
      · intro I hI
        rw [Finset.mem_filter] at hI
        have hIu := (Finset.mem_filter.mp hI.1).2
        have hIcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI.1).1).2
        have heven_u := lowerOpen_evenHalf hIu
        have hcard : (evenHalf I).card = r := by
          have := card_evenHalf_add_oddHalf I
          rw [hI.2, Finset.card_empty, add_zero] at this
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨heven_u.1, hcard⟩, heven_u⟩
      · intro I hI J hJ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
        exact eq_of_evenHalf_oddHalf hEq (by rw [hI.2, hJ.2])
    have h_split : ∀ r, (lowerOpen (k + 1) r).card ≤
        (lowerOpen k r).card +
        ((lowerOpen (k + 1) r).filter (fun I => (oddHalf I).card = 1)).card := by
      intro r
      have hsub : lowerOpen (k + 1) r ⊆
          (lowerOpen (k + 1) r).filter (fun I => oddHalf I = ∅) ∪
          (lowerOpen (k + 1) r).filter (fun I => (oddHalf I).card = 1) := by
        intro I hI
        have hle := lowerOpen_oddHalf_card_le_one (Finset.mem_filter.mp hI).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · left; exact ⟨hI, Finset.card_eq_zero.mp h0⟩
        · right; exact ⟨hI, h1⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (h_no_odd r) _))
    let getM (I : Finset ℕ) : ℕ := (oddHalf I).sum id
    let getL (I : Finset ℕ) : Finset ℕ := (evenHalf I).filter (· ≤ getM I)
    let getR (I : Finset ℕ) : Finset ℕ := (evenHalf I).filter (getM I < ·)
    have h_odd_sing : ∀ I, (oddHalf I).card = 1 → oddHalf I = {getM I} := by
      intro I hc
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hc
      have : getM I = m := by simp [getM, hm]
      rw [this, hm]
    have h_LR_card : ∀ I, (getL I).card + (getR I).card = (evenHalf I).card := by
      intro I
      have hdisj : Disjoint (getL I) (getR I) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [getL, getR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt x (getM I) with hle | hgt
        · left; exact ⟨h, hle⟩
        · right; exact ⟨h, hgt⟩
    have h_LR_union : ∀ I, getL I ∪ getR I = evenHalf I := by
      intro I; ext x; simp only [getL, getR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt x (getM I) with hle | hgt
        · left; exact ⟨h, hle⟩
        · right; exact ⟨h, hgt⟩
    have h_getM_lt : ∀ r I, I ∈ lowerOpen (k + 1) r → (oddHalf I).card = 1 →
        getM I ∈ Finset.range (2 ^ k) := by
      intro r I hI hc
      have hm : getM I ∈ oddHalf I := by rw [h_odd_sing I hc]; simp
      rw [mem_oddHalf] at hm
      have := Finset.mem_range.mp ((Finset.mem_filter.mp hI).2.1 hm)
      exact Finset.mem_range.mpr (by omega)
    have h_L_sing : ∀ r I, I ∈ lowerOpen (k + 1) r → (oddHalf I).card = 1 →
        (getL I).card = 1 → getL I = {getM I} := by
      intro r I hI hc hLc
      have hm : getM I ∈ oddHalf I := by rw [h_odd_sing I hc]; simp
      have hLne : (getL I).Nonempty := Finset.card_pos.mp (by omega)
      have hmax := lowerOpen_left_max (Finset.mem_filter.mp hI).2 hm hLne
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hLc
      have : (getL I).max' hLne = x := by simp [hx]
      rw [this] at hmax
      rw [hx, hmax]
    have h_R_sing : ∀ r I, I ∈ lowerOpen (k + 1) r → (oddHalf I).card = 1 →
        (getR I).card = 1 → getR I = {getM I + 1} := by
      intro r I hI hc hRc
      have hm : getM I ∈ oddHalf I := by rw [h_odd_sing I hc]; simp
      have hRne : (getR I).Nonempty := Finset.card_pos.mp (by omega)
      have hmin := lowerOpen_right_min (Finset.mem_filter.mp hI).2 hm hRne
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hRc
      have : (getR I).min' hRne = x := by simp [hx]
      rw [this] at hmin
      rw [hx, hmin]
    have h1_bound : (lowerOpen (k + 1) 1).card ≤ 1 * 2 ^ (k + 1) := by
      calc (lowerOpen (k + 1) 1).card ≤ ((Finset.range (2 ^ (k + 1))).powersetCard 1).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ (k + 1) := by simp
        _ = 1 * 2 ^ (k + 1) := by ring
    have h2_bound : (lowerOpen (k + 1) 2).card ≤ 2 * 2 ^ (k + 1) := by
      set S := (lowerOpen (k + 1) 2).filter (fun I => (oddHalf I).card = 1)
      have hS : S.card ≤ 2 * 2 ^ k := by
        have hsub : S ⊆ S.filter (fun I => (getL I).card = 1) ∪
            S.filter (fun I => (getR I).card = 1) := by
          intro I hI
          have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1).2
          have h1 := card_evenHalf_add_oddHalf I
          have h2 := h_LR_card I
          have ho1 := (Finset.mem_filter.mp hI).2
          have hdisj : (getL I).card = 1 ∨ (getR I).card = 1 := by omega
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hdisj with h | h
          · left; exact ⟨hI, h⟩
          · right; exact ⟨hI, h⟩
        have hA : (S.filter (fun I => (getL I).card = 1)).card ≤ (Finset.range (2 ^ k)).card := by
          refine card_filter_le_of_inj _ _ getM ?_ ?_
          · intro I hI
            exact h_getM_lt 2 I (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
          · intro I hI J hJ hM
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hRI : getR I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hRJ : getR J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J,
                      h_L_sing 2 I hI1.1 hI1.2 hI.2, h_L_sing 2 J hJ1.1 hJ1.2 hJ.2, hRI, hRJ, hM])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        have hB' : (S.filter (fun I => (getR I).card = 1)).card ≤ (Finset.range (2 ^ k)).card := by
          refine card_filter_le_of_inj _ _ getM ?_ ?_
          · intro I hI
            exact h_getM_lt 2 I (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
          · intro I hI J hJ hM
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hLI : getL I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hLJ : getL J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J, hLI, hLJ,
                      h_R_sing 2 I hI1.1 hI1.2 hI.2, h_R_sing 2 J hJ1.1 hJ1.2 hJ.2, hM])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        calc S.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ (Finset.range (2 ^ k)).card + (Finset.range (2 ^ k)).card := Nat.add_le_add hA hB'
          _ = 2 * 2 ^ k := by simp; ring
      have hsp := h_split 2
      change _ ≤ _ + S.card at hsp
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have h3_bound : (lowerOpen (k + 1) 3).card ≤ 5 * 2 ^ (k + 1) := by
      set S := (lowerOpen (k + 1) 3).filter (fun I => (oddHalf I).card = 1)
      have hS : S.card ≤ 2 ^ k + (lowerOpen k 2).card + (lowerOpen k 2).card := by
        have hsub : S ⊆ S.filter (fun I => (getL I).card = 1 ∧ (getR I).card = 1) ∪
            (S.filter (fun I => (getL I).card = 2) ∪ S.filter (fun I => (getR I).card = 2)) := by
          intro I hI
          have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1).2
          have h1 := card_evenHalf_add_oddHalf I
          have h2 := h_LR_card I
          have ho1 := (Finset.mem_filter.mp hI).2
          simp only [Finset.mem_union, Finset.mem_filter]
          have hcases : ((getL I).card = 1 ∧ (getR I).card = 1) ∨ (getL I).card = 2 ∨ (getR I).card = 2 := by omega
          rcases hcases with h | h | h
          · left; exact ⟨hI, h⟩
          · right; left; exact ⟨hI, h⟩
          · right; right; exact ⟨hI, h⟩
        have h11 : (S.filter (fun I => (getL I).card = 1 ∧ (getR I).card = 1)).card ≤
            (Finset.range (2 ^ k)).card := by
          refine card_filter_le_of_inj _ _ getM ?_ ?_
          · intro I hI
            exact h_getM_lt 3 I (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
          · intro I hI J hJ hM
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J,
                      h_L_sing 3 I hI1.1 hI1.2 hI.2.1, h_L_sing 3 J hJ1.1 hJ1.2 hJ.2.1,
                      h_R_sing 3 I hI1.1 hI1.2 hI.2.2, h_R_sing 3 J hJ1.1 hJ1.2 hJ.2.2, hM])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        have h20 : (S.filter (fun I => (getL I).card = 2)).card ≤ (lowerOpen k 2).card := by
          refine card_filter_le_of_inj _ _ getL ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hLu := subset_lowerOpen (lowerOpen_evenHalf hIu) (Finset.filter_subset (· ≤ getM I) (evenHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hLu.1, hI.2⟩, hLu⟩
          · intro I hI J hJ hL
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hRI : getR I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hRJ : getR J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hLneI : (getL I).Nonempty := Finset.card_pos.mp (by omega)
            have hLneJ : (getL J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := lowerOpen_left_max (Finset.mem_filter.mp hI1.1).2 (by rw [h_odd_sing I hI1.2]; simp) hLneI
            have hmJ := lowerOpen_left_max (Finset.mem_filter.mp hJ1.1).2 (by rw [h_odd_sing J hJ1.2]; simp) hLneJ
            have hM : getM I = getM J := by
              have hmax : (getL I).max' hLneI = (getL J).max' hLneJ := by simp only [hL]
              change (getL I).max' hLneI = getM I at hmI
              change (getL J).max' hLneJ = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J, hL, hRI, hRJ])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        have h02 : (S.filter (fun I => (getR I).card = 2)).card ≤ (lowerOpen k 2).card := by
          refine card_filter_le_of_inj _ _ getR ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hRu := subset_lowerOpen (lowerOpen_evenHalf hIu) (Finset.filter_subset (getM I < ·) (evenHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRu.1, hI.2⟩, hRu⟩
          · intro I hI J hJ hR
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hLI : getL I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hLJ : getL J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hRneI : (getR I).Nonempty := Finset.card_pos.mp (by omega)
            have hRneJ : (getR J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := lowerOpen_right_min (Finset.mem_filter.mp hI1.1).2 (by rw [h_odd_sing I hI1.2]; simp) hRneI
            have hmJ := lowerOpen_right_min (Finset.mem_filter.mp hJ1.1).2 (by rw [h_odd_sing J hJ1.2]; simp) hRneJ
            have hM : getM I = getM J := by
              have hmin : (getR I).min' hRneI = (getR J).min' hRneJ := by simp only [hR]
              change (getR I).min' hRneI = getM I + 1 at hmI
              change (getR J).min' hRneJ = getM J + 1 at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J, hLI, hLJ, hR])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        calc S.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
          _ ≤ (Finset.range (2 ^ k)).card + ((lowerOpen k 2).card + (lowerOpen k 2).card) :=
              Nat.add_le_add h11 (Nat.add_le_add h20 h02)
          _ = 2 ^ k + (lowerOpen k 2).card + (lowerOpen k 2).card := by simp; ring
      have hsp := h_split 3
      change _ ≤ _ + S.card at hsp
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have h4_bound : (lowerOpen (k + 1) 4).card ≤ 14 * 2 ^ (k + 1) := by
      set S := (lowerOpen (k + 1) 4).filter (fun I => (oddHalf I).card = 1)
      have hS : S.card ≤ (lowerOpen k 3).card + (lowerOpen k 3).card +
          (lowerOpen k 2).card + (lowerOpen k 2).card := by
        have hsub : S ⊆ (S.filter (fun I => (getL I).card = 3) ∪
            S.filter (fun I => (getR I).card = 3)) ∪
            (S.filter (fun I => (getL I).card = 2) ∪
            S.filter (fun I => (getR I).card = 2)) := by
          intro I hI
          have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1).2
          have h1 := card_evenHalf_add_oddHalf I
          have h2 := h_LR_card I
          have ho1 := (Finset.mem_filter.mp hI).2
          simp only [Finset.mem_union, Finset.mem_filter]
          have hcases : (getL I).card = 3 ∨ (getR I).card = 3 ∨ (getL I).card = 2 ∨ (getR I).card = 2 := by omega
          rcases hcases with h | h | h | h
          · left; left; exact ⟨hI, h⟩
          · left; right; exact ⟨hI, h⟩
          · right; left; exact ⟨hI, h⟩
          · right; right; exact ⟨hI, h⟩
        have h30 : (S.filter (fun I => (getL I).card = 3)).card ≤ (lowerOpen k 3).card := by
          refine card_filter_le_of_inj _ _ getL ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hLu := subset_lowerOpen (lowerOpen_evenHalf hIu) (Finset.filter_subset (· ≤ getM I) (evenHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hLu.1, hI.2⟩, hLu⟩
          · intro I hI J hJ hL
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hRI : getR I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hRJ : getR J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hLneI : (getL I).Nonempty := Finset.card_pos.mp (by omega)
            have hLneJ : (getL J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := lowerOpen_left_max (Finset.mem_filter.mp hI1.1).2 (by rw [h_odd_sing I hI1.2]; simp) hLneI
            have hmJ := lowerOpen_left_max (Finset.mem_filter.mp hJ1.1).2 (by rw [h_odd_sing J hJ1.2]; simp) hLneJ
            have hM : getM I = getM J := by
              have hmax : (getL I).max' hLneI = (getL J).max' hLneJ := by simp only [hL]
              change (getL I).max' hLneI = getM I at hmI
              change (getL J).max' hLneJ = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J, hL, hRI, hRJ])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        have h03 : (S.filter (fun I => (getR I).card = 3)).card ≤ (lowerOpen k 3).card := by
          refine card_filter_le_of_inj _ _ getR ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hRu := subset_lowerOpen (lowerOpen_evenHalf hIu) (Finset.filter_subset (getM I < ·) (evenHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRu.1, hI.2⟩, hRu⟩
          · intro I hI J hJ hR
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hLI : getL I = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega)
            have hLJ : getL J = ∅ := Finset.card_eq_zero.mp (by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega)
            have hRneI : (getR I).Nonempty := Finset.card_pos.mp (by omega)
            have hRneJ : (getR J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := lowerOpen_right_min (Finset.mem_filter.mp hI1.1).2 (by rw [h_odd_sing I hI1.2]; simp) hRneI
            have hmJ := lowerOpen_right_min (Finset.mem_filter.mp hJ1.1).2 (by rw [h_odd_sing J hJ1.2]; simp) hRneJ
            have hM : getM I = getM J := by
              have hmin : (getR I).min' hRneI = (getR J).min' hRneJ := by simp only [hR]
              change (getR I).min' hRneI = getM I + 1 at hmI
              change (getR J).min' hRneJ = getM J + 1 at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J, hLI, hLJ, hR])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        have h21 : (S.filter (fun I => (getL I).card = 2)).card ≤ (lowerOpen k 2).card := by
          refine card_filter_le_of_inj _ _ getL ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hLu := subset_lowerOpen (lowerOpen_evenHalf hIu) (Finset.filter_subset (· ≤ getM I) (evenHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hLu.1, hI.2⟩, hLu⟩
          · intro I hI J hJ hL
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hRcI : (getR I).card = 1 := by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega
            have hRcJ : (getR J).card = 1 := by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega
            have hLneI : (getL I).Nonempty := Finset.card_pos.mp (by omega)
            have hLneJ : (getL J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := lowerOpen_left_max (Finset.mem_filter.mp hI1.1).2 (by rw [h_odd_sing I hI1.2]; simp) hLneI
            have hmJ := lowerOpen_left_max (Finset.mem_filter.mp hJ1.1).2 (by rw [h_odd_sing J hJ1.2]; simp) hLneJ
            have hM : getM I = getM J := by
              have hmax : (getL I).max' hLneI = (getL J).max' hLneJ := by simp only [hL]
              change (getL I).max' hLneI = getM I at hmI
              change (getL J).max' hLneJ = getM J at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J, hL,
                      h_R_sing 4 I hI1.1 hI1.2 hRcI, h_R_sing 4 J hJ1.1 hJ1.2 hRcJ, hM])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        have h12 : (S.filter (fun I => (getR I).card = 2)).card ≤ (lowerOpen k 2).card := by
          refine card_filter_le_of_inj _ _ getR ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            have hIu := (Finset.mem_filter.mp (Finset.mem_filter.mp hI.1).1).2
            have hRu := subset_lowerOpen (lowerOpen_evenHalf hIu) (Finset.filter_subset (getM I < ·) (evenHalf I))
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRu.1, hI.2⟩, hRu⟩
          · intro I hI J hJ hR
            rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
            have hI1 := Finset.mem_filter.mp hI.1
            have hJ1 := Finset.mem_filter.mp hJ.1
            have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI1.1).1).2
            have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ1.1).1).2
            have hLcI : (getL I).card = 1 := by have := card_evenHalf_add_oddHalf I; have := h_LR_card I; omega
            have hLcJ : (getL J).card = 1 := by have := card_evenHalf_add_oddHalf J; have := h_LR_card J; omega
            have hRneI : (getR I).Nonempty := Finset.card_pos.mp (by omega)
            have hRneJ : (getR J).Nonempty := Finset.card_pos.mp (by omega)
            have hmI := lowerOpen_right_min (Finset.mem_filter.mp hI1.1).2 (by rw [h_odd_sing I hI1.2]; simp) hRneI
            have hmJ := lowerOpen_right_min (Finset.mem_filter.mp hJ1.1).2 (by rw [h_odd_sing J hJ1.2]; simp) hRneJ
            have hM : getM I = getM J := by
              have hmin : (getR I).min' hRneI = (getR J).min' hRneJ := by simp only [hR]
              change (getR I).min' hRneI = getM I + 1 at hmI
              change (getR J).min' hRneJ = getM J + 1 at hmJ
              omega
            exact eq_of_evenHalf_oddHalf
              (by rw [← h_LR_union I, ← h_LR_union J,
                      h_L_sing 4 I hI1.1 hI1.2 hLcI, h_L_sing 4 J hJ1.1 hJ1.2 hLcJ, hR, hM])
              (by rw [h_odd_sing I hI1.2, h_odd_sing J hJ1.2, hM])
        calc S.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := (Finset.card_union_le _ _).trans
              (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
          _ ≤ _ := Nat.add_le_add (Nat.add_le_add h30 h03) (Nat.add_le_add h21 h12)
          _ = _ := by ring
      have hsp := h_split 4
      change _ ≤ _ + S.card at hsp
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    exact ⟨h1_bound, h2_bound, h3_bound, h4_bound⟩

/-!
## 4. Counting 5-holes in H_k
-/

private noncomputable def holeIdx (k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range (2 ^ k)).powersetCard 5).filter (fun I => IsHole5 (H k) (I.image (pt k)))

private lemma holes_eq_card_holeIdx (k : ℕ) : holes (H k) = (holeIdx k).card := by
  classical
  unfold holes
  have hEq : {S : Finset (ℝ × ℝ) | IsHole5 (H k) S} =
      (((holeIdx k).image (fun I => I.image (pt k))) : Set (Finset (ℝ × ℝ))) := by
    ext S
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, holeIdx, Finset.mem_filter,
      Finset.mem_powersetCard]
    constructor
    · intro hS
      let I := (Finset.range (2 ^ k)).filter (fun i => pt k i ∈ S)
      have hIm : I.image (pt k) = S := by
        ext p
        simp only [I, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨_, hp⟩, rfl⟩; exact hp
        · intro hp
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS.1 hp)
          exact ⟨i, ⟨hi, hp⟩, rfl⟩
      have hcard : I.card = 5 := by
        have := Finset.card_image_of_injective I (pt_injective k)
        rw [hIm, hS.2.1] at this
        exact this.symm
      exact ⟨I, ⟨⟨Finset.filter_subset _ _, hcard⟩, by rwa [hIm]⟩, hIm⟩
    · rintro ⟨I, ⟨_, hS⟩, rfl⟩
      exact hS
  rw [hEq, Set.ncard_coe_finset]
  apply Finset.card_image_of_injective
  intro I J hIJ
  dsimp only at hIJ
  ext i
  have : pt k i ∈ I.image (pt k) ↔ pt k i ∈ J.image (pt k) := by rw [hIJ]
  simpa only [Finset.mem_image, (pt_injective k).eq_iff, exists_eq_right] using this

private noncomputable def linearEven : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (2 * p.1, p.2)
  invFun p := (p.1 / 2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by
    ext
    · dsimp; ring
    · rfl
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring

private noncomputable def affineEven : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := linearEven.toAffineEquiv

private noncomputable def affineOdd (k : ℕ) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  affineEven.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ) ((1 : ℝ), hM k))

private lemma affineEven_pt (k i : ℕ) : affineEven (pt k i) = pt (k + 1) (2 * i) := by
  ext <;> simp [affineEven, linearEven, pt, hy_even]

private lemma affineOdd_pt (k i : ℕ) : affineOdd k (pt k i) = pt (k + 1) (2 * i + 1) := by
  ext
  · simp [affineOdd, affineEven, linearEven, pt]; ring
  · simp [affineOdd, affineEven, linearEven, pt, hy_odd]; ring

private lemma isHole5_of_affineEquiv {T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)} {P Q S : Finset (ℝ × ℝ)}
    (hmap : ∀ p ∈ P, T p ∈ Q)
    (hhole : IsHole5 Q (S.image T)) (hSP : S ⊆ P) :
    IsHole5 P S := by
  obtain ⟨_, hcard, hind, hempty⟩ := hhole
  refine ⟨hSP, ?_, ?_, ?_⟩
  · have := Finset.card_image_of_injective S T.injective
    omega
  · have hind' : ConvexIndependent ℝ (fun x : ((S.image T : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) => (x : ℝ × ℝ)) := hind
    rw [convexIndependent_set_iff_inter_convexHull_subset] at hind'
    change ConvexIndependent ℝ (fun x : ((S : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) => (x : ℝ × ℝ))
    rw [convexIndependent_set_iff_inter_convexHull_subset]
    intro t ht x ⟨hxS, hxt⟩
    have hx' : T x ∈ ((S.image T : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      rw [Finset.coe_image]; exact ⟨x, hxS, rfl⟩
    have hsub : T '' t ⊆ ((S.image T : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      rw [Finset.coe_image]; exact Set.image_mono ht
    have hmem' : T x ∈ convexHull ℝ (T '' t) := by
      have hEq : T '' convexHull ℝ t = convexHull ℝ (T '' t) :=
        AffineMap.image_convexHull T.toAffineMap t
      rw [← hEq]
      exact ⟨x, hxt, rfl⟩
    obtain ⟨y, hy, hEq⟩ := hind' (T '' t) hsub ⟨hx', hmem'⟩
    exact T.injective hEq ▸ hy
  · intro x hxP hxS hmem
    apply hempty (T x) (hmap x hxP)
    · simp only [Finset.mem_image, not_exists, not_and]
      intro y hy hEq
      exact hxS (T.injective hEq ▸ hy)
    · rw [Finset.coe_image]
      have hEq : T '' convexHull ℝ (S : Set (ℝ × ℝ)) = convexHull ℝ (T '' (S : Set (ℝ × ℝ))) :=
        AffineMap.image_convexHull T.toAffineMap (S : Set (ℝ × ℝ))
      rw [← hEq]
      exact ⟨x, hmem, rfl⟩

private lemma split_hole_upperOpen {k : ℕ} {I : Finset ℕ}
    (hI : I ∈ holeIdx (k + 1)) (hodd : (oddHalf I).Nonempty) :
    IsUpperOpenIdx k (evenHalf I) := by
  classical
  obtain ⟨hIsub, hIhole⟩ := Finset.mem_filter.mp hI
  have hIrange : I ⊆ Finset.range (2 ^ (k + 1)) := (Finset.mem_powersetCard.mp hIsub).1
  obtain ⟨l, hl⟩ := hodd
  rw [mem_oddHalf] at hl
  have hl_lt : l < 2 ^ k := by have := Finset.mem_range.mp (hIrange hl); omega
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [mem_evenHalf] at hm
    have := Finset.mem_range.mp (hIrange hm)
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj hij w hw hiw hwj
    rw [mem_evenHalf] at hi hj
    rw [Finset.mem_range] at hw
    have hj_lt : j < 2 ^ k := by have := Finset.mem_range.mp (hIrange hj); omega
    have hne := orient_ne_zero_of_lt k hiw hwj hj_lt
    -- Suppose orient (pt k i) (pt k j) (pt k w) > 0; derive contradiction via triangle (2i, 2j, 2l+1)
    by_contra hle
    have hpos : 0 < orient (pt k i) (pt k j) (pt k w) := by
      have : orient (pt k i) (pt k j) (pt k w) ≠ 0 := by
        rw [orient_swap23]; exact neg_ne_zero.mpr hne
      exact lt_of_le_of_ne (not_lt.mp hle) (Ne.symm this)
    set p := pt (k + 1) (2 * i)
    set q := pt (k + 1) (2 * j)
    set r := pt (k + 1) (2 * l + 1)
    set u := pt (k + 1) (2 * w)
    have hD : 0 < orient p q r := orient_even_even_odd k hij hj_lt hl_lt
    have hα : 0 < orient u q r := orient_even_even_odd k hwj hj_lt hl_lt
    have hβ : 0 < orient p u r := orient_even_even_odd k hiw (hwj.trans hj_lt) hl_lt
    have hγ : 0 < orient p q u := by
      show 0 < orient (pt (k + 1) (2 * i)) (pt (k + 1) (2 * j)) (pt (k + 1) (2 * w))
      rw [orient_even_three]
      linarith
    have hu_tri : u ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) :=
      mem_convexHull_triangle hD.ne'
        (div_nonneg hα.le hD.le) (div_nonneg hβ.le hD.le) (div_nonneg hγ.le hD.le)
    have hpS : p ∈ I.image (pt (k + 1)) := Finset.mem_image.mpr ⟨2 * i, hi, rfl⟩
    have hqS : q ∈ I.image (pt (k + 1)) := Finset.mem_image.mpr ⟨2 * j, hj, rfl⟩
    have hrS : r ∈ I.image (pt (k + 1)) := Finset.mem_image.mpr ⟨2 * l + 1, hl, rfl⟩
    have huP : u ∈ H (k + 1) := Finset.mem_image.mpr ⟨2 * w, Finset.mem_range.mpr (by omega), rfl⟩
    by_cases huS : u ∈ I.image (pt (k + 1))
    · have hind := (convexIndependent_set_iff_inter_convexHull_subset).mp hIhole.2.2.1
      have hsub : ({p, q, r} : Set (ℝ × ℝ)) ⊆ ((I.image (pt (k + 1)) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {u} := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨hpS, fun h => ?_⟩
          have := pt_injective (k + 1) h; omega
        · refine ⟨hqS, fun h => ?_⟩
          have := pt_injective (k + 1) h; omega
        · refine ⟨hrS, fun h => ?_⟩
          have := pt_injective (k + 1) h; omega
      have hcontra := hind _ Set.sdiff_subset ⟨huS, convexHull_mono hsub hu_tri⟩
      exact hcontra.2 rfl
    · apply hIhole.2.2.2 u huP huS
      have hsub : ({p, q, r} : Set (ℝ × ℝ)) ⊆ ((I.image (pt (k + 1)) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact hpS
        · exact hqS
        · exact hrS
      exact convexHull_mono hsub hu_tri

private lemma split_hole_lowerOpen {k : ℕ} {I : Finset ℕ}
    (hI : I ∈ holeIdx (k + 1)) (heven : (evenHalf I).Nonempty) :
    IsLowerOpenIdx k (oddHalf I) := by
  classical
  obtain ⟨hIsub, hIhole⟩ := Finset.mem_filter.mp hI
  have hIrange : I ⊆ Finset.range (2 ^ (k + 1)) := (Finset.mem_powersetCard.mp hIsub).1
  obtain ⟨l, hl⟩ := heven
  rw [mem_evenHalf] at hl
  have hl_lt : l < 2 ^ k := by have := Finset.mem_range.mp (hIrange hl); omega
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [mem_oddHalf] at hm
    have := Finset.mem_range.mp (hIrange hm)
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj hij w hw hiw hwj
    rw [mem_oddHalf] at hi hj
    rw [Finset.mem_range] at hw
    have hj_lt : j < 2 ^ k := by have := Finset.mem_range.mp (hIrange hj); omega
    have hne := orient_ne_zero_of_lt k hiw hwj hj_lt
    by_contra hge
    have hneg : orient (pt k i) (pt k j) (pt k w) < 0 := by
      have : orient (pt k i) (pt k j) (pt k w) ≠ 0 := by
        rw [orient_swap23]; exact neg_ne_zero.mpr hne
      exact lt_of_le_of_ne (not_lt.mp hge) this
    set p := pt (k + 1) (2 * i + 1)
    set q := pt (k + 1) (2 * j + 1)
    set r := pt (k + 1) (2 * l)
    set u := pt (k + 1) (2 * w + 1)
    have hD : orient p q r < 0 := orient_odd_odd_even k hij hj_lt hl_lt
    have hα : orient u q r < 0 := orient_odd_odd_even k hwj hj_lt hl_lt
    have hβ : orient p u r < 0 := orient_odd_odd_even k hiw (hwj.trans hj_lt) hl_lt
    have hγ : orient p q u < 0 := by
      show orient (pt (k + 1) (2 * i + 1)) (pt (k + 1) (2 * j + 1)) (pt (k + 1) (2 * w + 1)) < 0
      rw [orient_odd_three]
      linarith
    have hu_tri : u ∈ convexHull ℝ ({p, q, r} : Set (ℝ × ℝ)) :=
      mem_convexHull_triangle hD.ne
        (div_nonneg_of_nonpos hα.le hD.le)
        (div_nonneg_of_nonpos hβ.le hD.le)
        (div_nonneg_of_nonpos hγ.le hD.le)
    have hpS : p ∈ I.image (pt (k + 1)) := Finset.mem_image.mpr ⟨2 * i + 1, hi, rfl⟩
    have hqS : q ∈ I.image (pt (k + 1)) := Finset.mem_image.mpr ⟨2 * j + 1, hj, rfl⟩
    have hrS : r ∈ I.image (pt (k + 1)) := Finset.mem_image.mpr ⟨2 * l, hl, rfl⟩
    have huP : u ∈ H (k + 1) := Finset.mem_image.mpr ⟨2 * w + 1, Finset.mem_range.mpr (by omega), rfl⟩
    by_cases huS : u ∈ I.image (pt (k + 1))
    · have hind := (convexIndependent_set_iff_inter_convexHull_subset).mp hIhole.2.2.1
      have hsub : ({p, q, r} : Set (ℝ × ℝ)) ⊆ ((I.image (pt (k + 1)) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \ {u} := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨hpS, fun h => ?_⟩
          have := pt_injective (k + 1) h; omega
        · refine ⟨hqS, fun h => ?_⟩
          have := pt_injective (k + 1) h; omega
        · refine ⟨hrS, fun h => ?_⟩
          have := pt_injective (k + 1) h; omega
      have hcontra := hind _ Set.sdiff_subset ⟨huS, convexHull_mono hsub hu_tri⟩
      exact hcontra.2 rfl
    · apply hIhole.2.2.2 u huP huS
      have hsub : ({p, q, r} : Set (ℝ × ℝ)) ⊆ ((I.image (pt (k + 1)) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact hpS
        · exact hqS
        · exact hrS
      exact convexHull_mono hsub hu_tri

private lemma card_holeIdx_le (k : ℕ) : (holeIdx k).card ≤ 24 * (2 ^ k) ^ 2 := by
  classical
  induction k with
  | zero =>
    have h0 : (holeIdx 0).card ≤ ((Finset.range 1).powersetCard 5).card := Finset.card_filter_le _ _
    have h1 : ((Finset.range 1).powersetCard 5).card = 0 := by
      rw [Finset.card_powersetCard, Finset.card_range]; decide
    omega
  | succ k ih =>
    -- Partition holeIdx (k + 1) into: oddHalf = ∅, evenHalf = ∅, and split (a = 1, 2, 3, 4)
    let S0 := (holeIdx (k + 1)).filter (fun I => oddHalf I = ∅)
    let S5 := (holeIdx (k + 1)).filter (fun I => evenHalf I = ∅)
    let Sa (a : ℕ) := (holeIdx (k + 1)).filter (fun I => (evenHalf I).card = a)
    have hpart : holeIdx (k + 1) ⊆ S0 ∪ S5 ∪ (Sa 1 ∪ Sa 2 ∪ (Sa 3 ∪ Sa 4)) := by
      intro I hI
      have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      have hsum := card_evenHalf_add_oddHalf I
      simp only [S0, S5, Sa, Finset.mem_union, Finset.mem_filter]
      by_cases h0 : (oddHalf I).card = 0
      · left; left; exact ⟨hI, Finset.card_eq_zero.mp h0⟩
      · by_cases h5 : (evenHalf I).card = 0
        · left; right; exact ⟨hI, Finset.card_eq_zero.mp h5⟩
        · right
          have hcases : (evenHalf I).card = 1 ∨ (evenHalf I).card = 2 ∨ (evenHalf I).card = 3 ∨ (evenHalf I).card = 4 := by omega
          rcases hcases with h | h | h | h
          · left; left; exact ⟨hI, h⟩
          · left; right; exact ⟨hI, h⟩
          · right; left; exact ⟨hI, h⟩
          · right; right; exact ⟨hI, h⟩
    have hS0 : S0.card ≤ (holeIdx k).card := by
      refine card_filter_le_of_inj _ _ evenHalf ?_ ?_
      · intro I hI
        rw [Finset.mem_filter] at hI
        have hIsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI.1).1).1
        have hIcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI.1).1).2
        have hIhole := (Finset.mem_filter.mp hI.1).2
        have he_sub : evenHalf I ⊆ Finset.range (2 ^ k) := by
          intro m hm; rw [mem_evenHalf] at hm
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hIsub hm); omega)
        have he_card : (evenHalf I).card = 5 := by
          have := card_evenHalf_add_oddHalf I
          rw [hI.2, Finset.card_empty, add_zero] at this; omega
        have hIm : ((evenHalf I).image (pt k)).image affineEven = I.image (pt (k + 1)) := by
          rw [Finset.image_image]
          ext p
          simp only [Finset.mem_image, Function.comp_apply, affineEven_pt]
          constructor
          · rintro ⟨m, hm, rfl⟩
            exact ⟨2 * m, mem_evenHalf.mp hm, rfl⟩
          · rintro ⟨n, hn, rfl⟩
            have hmod : n % 2 = 0 := by
              by_contra h1
              have heq : 2 * (n / 2) + 1 = n := by omega
              have hmem : n / 2 ∈ oddHalf I := mem_oddHalf.mpr (heq.symm ▸ hn)
              rw [hI.2] at hmem; exact Finset.notMem_empty _ hmem
            have heq : 2 * (n / 2) = n := by omega
            exact ⟨n / 2, mem_evenHalf.mpr (heq.symm ▸ hn), by rw [heq]⟩
        have hhole' : IsHole5 (H k) ((evenHalf I).image (pt k)) := by
          apply isHole5_of_affineEquiv (T := affineEven) (Q := H (k + 1))
          · intro p hp
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
            rw [affineEven_pt]
            exact Finset.mem_image.mpr ⟨2 * i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩
          · rwa [hIm]
          · exact Finset.image_subset_image he_sub
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨he_sub, he_card⟩, hhole'⟩
      · intro I hI J hJ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
        exact eq_of_evenHalf_oddHalf hEq (by rw [hI.2, hJ.2])
    have hS5 : S5.card ≤ (holeIdx k).card := by
      refine card_filter_le_of_inj _ _ oddHalf ?_ ?_
      · intro I hI
        rw [Finset.mem_filter] at hI
        have hIsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI.1).1).1
        have hIcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI.1).1).2
        have hIhole := (Finset.mem_filter.mp hI.1).2
        have ho_sub : oddHalf I ⊆ Finset.range (2 ^ k) := by
          intro m hm; rw [mem_oddHalf] at hm
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hIsub hm); omega)
        have ho_card : (oddHalf I).card = 5 := by
          have := card_evenHalf_add_oddHalf I
          rw [hI.2, Finset.card_empty, zero_add] at this; omega
        have hIm : ((oddHalf I).image (pt k)).image (affineOdd k) = I.image (pt (k + 1)) := by
          rw [Finset.image_image]
          ext p
          simp only [Finset.mem_image, Function.comp_apply, affineOdd_pt]
          constructor
          · rintro ⟨m, hm, rfl⟩
            exact ⟨2 * m + 1, mem_oddHalf.mp hm, rfl⟩
          · rintro ⟨n, hn, rfl⟩
            have hmod : n % 2 = 1 := by
              by_contra h0
              have heq : 2 * (n / 2) = n := by omega
              have hmem : n / 2 ∈ evenHalf I := mem_evenHalf.mpr (heq.symm ▸ hn)
              rw [hI.2] at hmem; exact Finset.notMem_empty _ hmem
            have heq : 2 * (n / 2) + 1 = n := by omega
            exact ⟨n / 2, mem_oddHalf.mpr (heq.symm ▸ hn), by rw [heq]⟩
        have hhole' : IsHole5 (H k) ((oddHalf I).image (pt k)) := by
          apply isHole5_of_affineEquiv (T := affineOdd k) (Q := H (k + 1))
          · intro p hp
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
            rw [affineOdd_pt]
            exact Finset.mem_image.mpr ⟨2 * i + 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩
          · rwa [hIm]
          · exact Finset.image_subset_image ho_sub
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨ho_sub, ho_card⟩, hhole'⟩
      · intro I hI J hJ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
        exact eq_of_evenHalf_oddHalf (by rw [hI.2, hJ.2]) hEq
    have hSa : ∀ a, 1 ≤ a → a ≤ 4 →
        (Sa a).card ≤ (upperOpen k a).card * (lowerOpen k (5 - a)).card := by
      intro a ha1 ha4
      have hprod : (Sa a).card ≤ ((upperOpen k a) ×ˢ (lowerOpen k (5 - a))).card := by
        refine card_filter_le_of_inj _ _ (fun I => (evenHalf I, oddHalf I)) ?_ ?_
        · intro I hI
          rw [Finset.mem_filter] at hI
          have hIc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI.1).1).2
          have hsum := card_evenHalf_add_oddHalf I
          have ho_card : (oddHalf I).card = 5 - a := by omega
          have hene : (evenHalf I).Nonempty := Finset.card_pos.mp (by omega)
          have hone : (oddHalf I).Nonempty := Finset.card_pos.mp (by omega)
          have hu := split_hole_upperOpen hI.1 hone
          have hd := split_hole_lowerOpen hI.1 hene
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hu.1, hI.2⟩, hu⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hd.1, ho_card⟩, hd⟩⟩
        · intro I _ J _ hEq
          exact eq_of_evenHalf_oddHalf (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
      simpa [Finset.card_product] using hprod
    obtain ⟨hu1, hu2, hu3, hu4⟩ := upperOpen_bounds k
    obtain ⟨hd1, hd2, hd3, hd4⟩ := lowerOpen_bounds k
    have ha1 := (hSa 1 (by omega) (by omega)).trans (Nat.mul_le_mul hu1 hd4)
    have ha2 := (hSa 2 (by omega) (by omega)).trans (Nat.mul_le_mul hu2 hd3)
    have ha3 := (hSa 3 (by omega) (by omega)).trans (Nat.mul_le_mul hu3 hd2)
    have ha4 := (hSa 4 (by omega) (by omega)).trans (Nat.mul_le_mul hu4 hd1)
    have hcard_le : (holeIdx (k + 1)).card ≤
        S0.card + S5.card + ((Sa 1).card + (Sa 2).card + ((Sa 3).card + (Sa 4).card)) :=
      (Finset.card_le_card hpart).trans
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_union_le _ _)
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))))
    have hpow : (2 ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
    have hsq : 2 ^ k * 2 ^ k = (2 ^ k) ^ 2 := by ring
    nlinarith

end OMA.P_oeis_a276096_R1_H1

theorem OMA.solution : OMA.R_oeis_a276096_R1.H1 := by
  refine ⟨24, 0, fun k _ => ⟨OMA.P_oeis_a276096_R1_H1.H k,
    OMA.P_oeis_a276096_R1_H1.card_H k,
    OMA.P_oeis_a276096_R1_H1.genPos_H k, ?_⟩⟩
  rw [OMA.P_oeis_a276096_R1_H1.card_H k, OMA.P_oeis_a276096_R1_H1.holes_eq_card_holeIdx k]
  exact OMA.P_oeis_a276096_R1_H1.card_holeIdx_le k
