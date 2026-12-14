import OMAReductions.R_ComplexityTheory_P_ne_NP_R1
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R1.H2
-- Credit: @Eloitor

/-!
A quantitative reduction via Yao's next-bit test (1982).

The generator stretches by just one bit. A predictor receives the prefix
and a uniform random completion, whose length also supplies the remaining
budget. Summing its excess success probabilities over the n+1 positions
avoids division by n+1. A single length with total advantage below 1/2
suffices for each uniform predictor.

The two machine constructions are independent of any hardness assumption.
The finite hybrid argument below works pointwise in the generated string.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3

open ComplexityTheory Finset
open scoped BigOperators

/-- Weak next-bit unpredictability against uniform polynomial-time predictors. -/
def H1 : Prop :=
  ∃ G : List Bool → List Bool, IsPolyTime G ∧ (∀ s, (G s).length = s.length + 1) ∧
    ∀ A : List Bool × List Bool → Bool, IsPolyTime A → ∃ n : ℕ,
      (𝔼 s : (Fin n → Bool),
        let x := G (List.ofFn s)
        ∑ i ∈ range (n + 1),
          ((𝔼 r : (Fin (n - i + 1) → Bool),
            if A (x.take i, List.ofFn r) = x[i]?.getD false then (1 : ℚ) else 0) - 1/2))
        < 1/2

/-- Check the width and compare the input with the output on the unpadded seed. -/
def H2 : Prop :=
  ∀ G : List Bool → List Bool, IsPolyTime G →
    IsPolyTime (fun p : List Bool × List Bool =>
      decide (p.2.length = p.1.length + 1) && (G (p.2.drop 2) == p.1))

/-- Run a test on the completed prefix. Keep the guess on acceptance and flip it otherwise. -/
def H3 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun p : List Bool × List Bool => D (p.1 ++ p.2) == p.2.headD false)

/-- Separate the first random bit from a uniform suffix. -/
lemma split_coin (m : ℕ) (f : List Bool → ℚ) :
    (𝔼 r : (Fin (m + 1) → Bool), f (List.ofFn r)) =
      𝔼 t : (Fin m → Bool), (f (true :: List.ofFn t) + f (false :: List.ofFn t)) / 2 := by
  let e := Fin.consEquiv (n := m) (fun _ => Bool)
  calc
    _ = 𝔼 z : (Bool × (Fin m → Bool)), f (z.1 :: List.ofFn z.2) := by
      symm
      apply Fintype.expect_equiv e
      rintro ⟨b, t⟩
      simp [e, Fin.consEquiv, List.ofFn_succ]
    _ = _ := by
      rw [← univ_product_univ, expect_product, expect_comm]
      apply expect_congr rfl
      intro t _
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      simp

/-- The advantage at one position is exactly the change in test acceptance. -/
lemma hybrid_step (D : List Bool → Bool) (p : List Bool) (b : Bool) (m : ℕ) :
    (𝔼 r : (Fin (m + 1) → Bool),
      if (D (p ++ List.ofFn r) == (List.ofFn r).headD false) = b then (1 : ℚ) else 0) - 1/2 =
    (𝔼 t : (Fin m → Bool), if D (p ++ b :: List.ofFn t) then (1 : ℚ) else 0) -
    (𝔼 r : (Fin (m + 1) → Bool), if D (p ++ List.ofFn r) then (1 : ℚ) else 0) := by
  rw [split_coin m (fun r => if (D (p ++ r) == r.headD false) = b then (1 : ℚ) else 0),
      split_coin m (fun r => if D (p ++ r) then (1 : ℚ) else 0),
      ← Fintype.expect_const (ι := Fin m → Bool) (1/2 : ℚ),
      ← expect_sub_distrib, ← expect_sub_distrib]
  apply expect_congr rfl
  intro t _
  cases b <;> cases ht : D (p ++ true :: List.ofFn t) <;>
    cases hf : D (p ++ false :: List.ofFn t) <;> norm_num [ht, hf]

/-- Telescoping the gains leaves the gap between the fixed string and uniform input. -/
lemma total_gain (D : List Bool → Bool) (x : List Bool) (n : ℕ) (hx : x.length = n + 1) :
    (∑ i ∈ range (n + 1),
      ((𝔼 r : (Fin (n - i + 1) → Bool),
        if (D (x.take i ++ List.ofFn r) == (List.ofFn r).headD false) = x[i]?.getD false
          then (1 : ℚ) else 0) - 1/2)) =
    (if D x then (1 : ℚ) else 0) -
      (𝔼 r : (Fin (n + 1) → Bool), if D (List.ofFn r) then (1 : ℚ) else 0) := by
  let h := fun i : ℕ =>
    𝔼 r : (Fin (n + 1 - i) → Bool), if D (x.take i ++ List.ofFn r) then (1 : ℚ) else 0
  trans ∑ i ∈ range (n + 1), (h (i + 1) - h i)
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hix : i < x.length := by omega
    rw [List.getElem?_eq_getElem hix]
    dsimp only [h, Option.getD_some]
    rw [show n + 1 - (i + 1) = n - i by omega, show n + 1 - i = n - i + 1 by omega,
      List.take_succ_eq_append_getElem hix]
    simp only [List.append_assoc, List.singleton_append]
    exact hybrid_step D (x.take i) x[i] (n - i)
  · rw [sum_range_sub]
    simp [h, List.take_of_length_le (show x.length ≤ n + 1 by omega)]

lemma image_density (G : List Bool → List Bool) (n : ℕ) :
    (univ.image (fun s : Fin n → Bool => G (List.ofFn s))).card ≤ 2 ^ n := by
  apply card_image_le.trans
  simp

/-- At most half the strings pass a correct range test, even when seeds collide. -/
lemma range_bound (G : List Bool → List Bool) (hg : ∀ s, (G s).length = s.length + 1)
    (D : List Bool → Bool) (hd : ∀ x, D x = true ↔ x ∈ Set.range G) (n : ℕ) :
    (𝔼 r : (Fin (n + 1) → Bool), if D (List.ofFn r) then (1 : ℚ) else 0) ≤ 1/2 := by
  have hc : (univ.filter (fun r : Fin (n + 1) → Bool => D (List.ofFn r) = true)).card ≤ 2^n := by
    refine le_trans (card_le_card_of_injOn List.ofFn ?_ List.ofFn_injective.injOn)
      (image_density G n)
    intro r hr
    obtain ⟨s, hs⟩ := (hd _).mp (mem_filter.mp hr).2
    have hl := hg s
    rw [hs, List.length_ofFn] at hl
    have he : s.length = n := by omega
    subst n
    exact mem_image.mpr ⟨s.get, mem_univ _, by simpa using hs⟩
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  rw [div_le_iff₀ (by positivity)]
  have hc' := (Nat.cast_le (α := ℚ)).mpr hc
  push_cast at hc'
  linarith

/-- Two arbitrary padding bits put an n-bit seed at exactly the required width n+2. -/
lemma range_verifier (G : List Bool → List Bool) (hg : ∀ s, (G s).length = s.length + 1)
    (x : List Bool) :
    (∃ w : List Bool, w.length = x.length + 1 ∧ G (w.drop 2) = x) ↔ x ∈ Set.range G := by
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨_, hw⟩
  · rintro ⟨s, rfl⟩
    exact ⟨false :: false :: s, by simp [hg], rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  classical
  rintro ⟨G, hG, hg, hard⟩ verify predict
  let R := fun p : List Bool × List Bool =>
    decide (p.2.length = p.1.length + 1) && (G (p.2.drop 2) == p.1)
  let D := fun x => decide (x ∈ Set.range G)
  have hd : ∀ x, D x = true ↔ x ∈ Set.range G := fun _ => decide_eq_true_iff
  refine ⟨1, R, D, verify G hG, ?_, ?_, ?_⟩
  · intro x w hw
    simpa only [pow_one] using of_decide_eq_true (Bool.and_eq_true_iff.mp hw).1
  · intro x
    rw [hd, ← range_verifier G hg]
    simp [R]
  · intro hD
    obtain ⟨n, hn⟩ := hard _ (predict D hD)
    have ht (s : Fin n → Bool) :=
      total_gain D (G (List.ofFn s)) n (by simp [hg])
    have ha (s : Fin n → Bool) : D (G (List.ofFn s)) = true := (hd _).mpr ⟨_, rfl⟩
    simp only [ht, ha, if_true, Fintype.expect_const] at hn
    linarith [range_bound G hg D hd n]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3
