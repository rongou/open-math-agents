import OMAStatements.S_mo_446642

namespace OMA.P_mo_446642

open OMA.S_mo_446642
open scoped BigOperators

private lemma sum_update_mul {n : ℕ} (w : Fin n → ℤ) (α : Fin n → ℤ) (i : Fin n) (δ : ℤ) :
    (∑ k : Fin n, w k * Function.update α i (α i + δ) k) =
      (∑ k : Fin n, w k * α k) + w i * δ := by
  have h1 :
      (∑ k : Fin n, w k * Function.update α i (α i + δ) k) =
        w i * (α i + δ) + ∑ k ∈ Finset.univ.erase i, w k * Function.update α i (α i + δ) k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  have h2 :
      (∑ k : Fin n, w k * α k) =
        w i * α i + ∑ k ∈ Finset.univ.erase i, w k * α k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h3 :
      (∑ k ∈ Finset.univ.erase i, w k * Function.update α i (α i + δ) k) =
        ∑ k ∈ Finset.univ.erase i, w k * α k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h1, h2, h3, mul_add]
  omega

private lemma linForm_update_left {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) (i : Fin s) :
    linForm a b (Function.update α i (α i - 1)) β = linForm a b α β - (a i : ℤ) := by
  unfold linForm
  have h := sum_update_mul (fun k => (a k : ℤ)) α i (-1)
  have heq : Function.update α i (α i - 1) = Function.update α i (α i + -1) := by
    rw [sub_eq_add_neg]
  rw [heq, h]
  omega

private lemma linForm_update_right {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) (j : Fin t) :
    linForm a b α (Function.update β j (β j - 1)) = linForm a b α β + (b j : ℤ) := by
  unfold linForm
  have h := sum_update_mul (fun k => (b k : ℤ)) β j (-1)
  have heq : Function.update β j (β j - 1) = Function.update β j (β j + -1) := by
    rw [sub_eq_add_neg]
  rw [heq, h]
  omega

private lemma linForm_zero {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) (hα : ∀ i, α i = 0) (hβ : ∀ j, β j = 0) :
    linForm a b α β = 0 := by
  unfold linForm
  have h1 : (∑ i : Fin s, (a i : ℤ) * α i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hα i, mul_zero]
  have h2 : (∑ j : Fin t, (b j : ℤ) * β j) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hβ j, mul_zero]
  rw [h1, h2, sub_self]

private def coneSeries {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (doneX : List (Fin s)) (doneY : List (Fin t)) (sx sy : Bool) (v : ℤ) :
    ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  fun n α β =>
    if n = linForm a b α β - c ∧
        (∀ i, if i ∈ doneX then α i = 0 else if sx then α i < 0 else 0 ≤ α i) ∧
        (∀ j, if j ∈ doneY then β j = 0 else if sy then β j < 0 else 0 ≤ β j)
    then v else 0

private lemma mulOneSubX_coneSeries {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (doneX : List (Fin s)) (doneY : List (Fin t)) (sx sy : Bool) (v : ℤ)
    (i : Fin s) (hi : i ∉ doneX) :
    mulOneSubX a i (coneSeries a b c doneX doneY sx sy v) =
      coneSeries a b c (i :: doneX) doneY sx sy (if sx then -v else v) := by
  funext n α β
  unfold mulOneSubX coneSeries
  have hlin :
      (n - (a i : ℤ) = linForm a b (Function.update α i (α i - 1)) β - c) ↔
        (n = linForm a b α β - c) := by
    rw [linForm_update_left]
    omega
  by_cases hn : n = linForm a b α β - c
  · by_cases hY : ∀ j, if j ∈ doneY then β j = 0 else if sy then β j < 0 else 0 ≤ β j
    · by_cases hXother :
        ∀ k, k ≠ i → (if k ∈ doneX then α k = 0 else if sx then α k < 0 else 0 ≤ α k)
      · have h1iff :
            (∀ k, if k ∈ doneX then α k = 0 else if sx then α k < 0 else 0 ≤ α k) ↔
              (if sx then α i < 0 else 0 ≤ α i) := by
          constructor
          · intro h; simpa [hi] using h i
          · intro h k
            by_cases hk : k = i
            · subst hk; simpa [hi] using h
            · exact hXother k hk
        have h2iff :
            (∀ k, if k ∈ doneX then Function.update α i (α i - 1) k = 0
              else if sx then Function.update α i (α i - 1) k < 0
              else 0 ≤ Function.update α i (α i - 1) k) ↔
              (if sx then α i - 1 < 0 else 0 ≤ α i - 1) := by
          constructor
          · intro h; simpa [hi] using h i
          · intro h k
            by_cases hk : k = i
            · subst hk; simpa [hi] using h
            · rw [Function.update_of_ne hk]; exact hXother k hk
        have h3iff :
            (∀ k, if k ∈ i :: doneX then α k = 0 else if sx then α k < 0 else 0 ≤ α k) ↔
              α i = 0 := by
          constructor
          · intro h; simpa using h i
          · intro h k
            by_cases hk : k = i
            · subst hk; simpa using h
            · simp only [List.mem_cons, hk, false_or]; exact hXother k hk
        simp only [hlin, eq_true hn, eq_true hY, true_and, and_true, h1iff, h2iff, h3iff]
        cases sx <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · by_cases h0 : α i = 0
          · simp [h0]
          · by_cases hge : 0 ≤ α i
            · have hge' : 0 ≤ α i - 1 := by omega
              simp only [h0, hge, hge', ↓reduceIte, sub_self]
            · have hge' : ¬ (0 ≤ α i - 1) := by omega
              simp only [h0, hge, hge', ↓reduceIte, sub_self]
        · by_cases h0 : α i = 0
          · simp [h0]
          · by_cases hlt : α i < 0
            · have hlt' : α i - 1 < 0 := by omega
              simp only [h0, hlt, hlt', ↓reduceIte, sub_self]
            · have hlt' : ¬ (α i - 1 < 0) := by omega
              simp only [h0, hlt, hlt', ↓reduceIte, sub_self]
      · have hf1 : ¬ (∀ k, if k ∈ doneX then α k = 0 else if sx then α k < 0 else 0 ≤ α k) :=
          fun h => hXother fun k _ => h k
        have hf2 :
            ¬ (∀ k, if k ∈ doneX then Function.update α i (α i - 1) k = 0
              else if sx then Function.update α i (α i - 1) k < 0
              else 0 ≤ Function.update α i (α i - 1) k) := by
          intro h
          apply hXother
          intro k hk
          simpa [Function.update_of_ne hk] using h k
        have hf3 :
            ¬ (∀ k, if k ∈ i :: doneX then α k = 0 else if sx then α k < 0 else 0 ≤ α k) := by
          intro h
          apply hXother
          intro k hk
          simpa [List.mem_cons, hk] using h k
        simp only [hf1, hf2, hf3, false_and, and_false, ↓reduceIte, sub_self]
    · simp [hY]
  · have hn' : ¬ (n - (a i : ℤ) = linForm a b (Function.update α i (α i - 1)) β - c) :=
      fun h => hn (hlin.mp h)
    simp [hn, hn']

private lemma mulOneSubY_coneSeries {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (doneX : List (Fin s)) (doneY : List (Fin t)) (sx sy : Bool) (v : ℤ)
    (j : Fin t) (hj : j ∉ doneY) :
    mulOneSubY b j (coneSeries a b c doneX doneY sx sy v) =
      coneSeries a b c doneX (j :: doneY) sx sy (if sy then -v else v) := by
  funext n α β
  unfold mulOneSubY coneSeries
  have hlin :
      (n + (b j : ℤ) = linForm a b α (Function.update β j (β j - 1)) - c) ↔
        (n = linForm a b α β - c) := by
    rw [linForm_update_right]
    omega
  by_cases hn : n = linForm a b α β - c
  · by_cases hX : ∀ i, if i ∈ doneX then α i = 0 else if sx then α i < 0 else 0 ≤ α i
    · by_cases hYother :
        ∀ k, k ≠ j → (if k ∈ doneY then β k = 0 else if sy then β k < 0 else 0 ≤ β k)
      · have h1iff :
            (∀ k, if k ∈ doneY then β k = 0 else if sy then β k < 0 else 0 ≤ β k) ↔
              (if sy then β j < 0 else 0 ≤ β j) := by
          constructor
          · intro h; simpa [hj] using h j
          · intro h k
            by_cases hk : k = j
            · subst hk; simpa [hj] using h
            · exact hYother k hk
        have h2iff :
            (∀ k, if k ∈ doneY then Function.update β j (β j - 1) k = 0
              else if sy then Function.update β j (β j - 1) k < 0
              else 0 ≤ Function.update β j (β j - 1) k) ↔
              (if sy then β j - 1 < 0 else 0 ≤ β j - 1) := by
          constructor
          · intro h; simpa [hj] using h j
          · intro h k
            by_cases hk : k = j
            · subst hk; simpa [hj] using h
            · rw [Function.update_of_ne hk]; exact hYother k hk
        have h3iff :
            (∀ k, if k ∈ j :: doneY then β k = 0 else if sy then β k < 0 else 0 ≤ β k) ↔
              β j = 0 := by
          constructor
          · intro h; simpa using h j
          · intro h k
            by_cases hk : k = j
            · subst hk; simpa using h
            · simp only [List.mem_cons, hk, false_or]; exact hYother k hk
        simp only [hlin, eq_true hn, eq_true hX, true_and, h1iff, h2iff, h3iff]
        cases sy <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · by_cases h0 : β j = 0
          · simp [h0]
          · by_cases hge : 0 ≤ β j
            · have hge' : 0 ≤ β j - 1 := by omega
              simp only [h0, hge, hge', ↓reduceIte, sub_self]
            · have hge' : ¬ (0 ≤ β j - 1) := by omega
              simp only [h0, hge, hge', ↓reduceIte, sub_self]
        · by_cases h0 : β j = 0
          · simp [h0]
          · by_cases hlt : β j < 0
            · have hlt' : β j - 1 < 0 := by omega
              simp only [h0, hlt, hlt', ↓reduceIte, sub_self]
            · have hlt' : ¬ (β j - 1 < 0) := by omega
              simp only [h0, hlt, hlt', ↓reduceIte, sub_self]
      · have hf1 : ¬ (∀ k, if k ∈ doneY then β k = 0 else if sy then β k < 0 else 0 ≤ β k) :=
          fun h => hYother fun k _ => h k
        have hf2 :
            ¬ (∀ k, if k ∈ doneY then Function.update β j (β j - 1) k = 0
              else if sy then Function.update β j (β j - 1) k < 0
              else 0 ≤ Function.update β j (β j - 1) k) := by
          intro h
          apply hYother
          intro k hk
          simpa [Function.update_of_ne hk] using h k
        have hf3 :
            ¬ (∀ k, if k ∈ j :: doneY then β k = 0 else if sy then β k < 0 else 0 ≤ β k) := by
          intro h
          apply hYother
          intro k hk
          simpa [List.mem_cons, hk] using h k
        simp only [hf1, hf2, hf3, and_false, ↓reduceIte, sub_self]
    · simp [hX]
  · have hn' : ¬ (n + (b j : ℤ) = linForm a b α (Function.update β j (β j - 1)) - c) :=
      fun h => hn (hlin.mp h)
    simp [hn, hn']

private lemma foldl_mulOneSubX_coneSeries {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (xs doneX : List (Fin s)) (doneY : List (Fin t)) (sx sy : Bool) (v : ℤ)
    (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ doneX) :
    xs.foldl (fun acc i => mulOneSubX a i acc) (coneSeries a b c doneX doneY sx sy v) =
      coneSeries a b c (xs.reverse ++ doneX) doneY sx sy
        ((if sx then (-1 : ℤ) else 1) ^ xs.length * v) := by
  induction xs generalizing doneX v with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∉ doneX := hdisj x (List.mem_cons_self ..)
    simp only [List.foldl_cons, mulOneSubX_coneSeries a b c doneX doneY sx sy v x hx]
    have hdisj' : ∀ y ∈ xs, y ∉ x :: doneX := fun y hy hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hmem'
    rw [ih (x :: doneX) (if sx then -v else v) hnd.2 hdisj']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      pow_succ]
    cases sx <;> simp [mul_neg, neg_mul]

private lemma foldl_mulOneSubY_coneSeries {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (doneX : List (Fin s)) (ys doneY : List (Fin t)) (sx sy : Bool) (v : ℤ)
    (hnd : ys.Nodup) (hdisj : ∀ y ∈ ys, y ∉ doneY) :
    ys.foldl (fun acc j => mulOneSubY b j acc) (coneSeries a b c doneX doneY sx sy v) =
      coneSeries a b c doneX (ys.reverse ++ doneY) sx sy
        ((if sy then (-1 : ℤ) else 1) ^ ys.length * v) := by
  induction ys generalizing doneY v with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    have hy : y ∉ doneY := hdisj y (List.mem_cons_self ..)
    simp only [List.foldl_cons, mulOneSubY_coneSeries a b c doneX doneY sx sy v y hy]
    have hdisj' : ∀ z ∈ ys, z ∉ y :: doneY := fun z hz hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnd.1 hz
      · exact hdisj z (List.mem_cons_of_mem y hz) hmem'
    rw [ih (y :: doneY) (if sy then -v else v) hnd.2 hdisj']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      pow_succ]
    cases sy <;> simp [mul_neg, neg_mul]

private lemma mulDenom_coneSeries {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (sx sy : Bool) (v : ℤ)
    (hv : (if sy then (-1 : ℤ) else 1) ^ t * ((if sx then (-1 : ℤ) else 1) ^ s * v) = 1) :
    mulDenom a b (coneSeries a b c [] [] sx sy v) = monomialZ (-c) := by
  unfold mulDenom
  rw [foldl_mulOneSubX_coneSeries a b c (List.finRange s) [] [] sx sy v
        (List.nodup_finRange s) (fun _ _ h => List.not_mem_nil h)]
  rw [foldl_mulOneSubY_coneSeries a b c ((List.finRange s).reverse ++ []) (List.finRange t) [] sx sy
        ((if sx then (-1 : ℤ) else 1) ^ (List.finRange s).length * v)
        (List.nodup_finRange t) (fun _ _ h => List.not_mem_nil h)]
  rw [List.length_finRange, List.length_finRange, hv]
  funext n α β
  unfold coneSeries monomialZ
  have hmemX : ∀ i : Fin s, i ∈ (List.finRange s).reverse ++ [] := fun i => by
    simp [List.mem_finRange]
  have hmemY : ∀ j : Fin t, j ∈ (List.finRange t).reverse ++ [] := fun j => by
    simp [List.mem_finRange]
  simp only [hmemX, hmemY, ↓reduceIte]
  by_cases hα : ∀ i, α i = 0
  · by_cases hβ : ∀ j, β j = 0
    · rw [linForm_zero a b α β hα hβ, zero_sub]
    · simp [hβ]
  · simp [hα]

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
  rw [← mul_pow]
  simp

private lemma part1_inversions {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesAnn a b c) = monomialZ (-c) ∧
    mulDenom a b (seriesZero a b c) = monomialZ (-c) ∧
    mulDenom a b (seriesInfty a b c) = monomialZ (-c) := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : seriesAnn a b c = coneSeries a b c [] [] false false 1 := by
      funext n α β; simp [seriesAnn, coneSeries]
    rw [heq]
    exact mulDenom_coneSeries a b c false false 1 (by simp)
  · have heq : seriesZero a b c = coneSeries a b c [] [] false true ((-1 : ℤ) ^ t) := by
      funext n α β; simp [seriesZero, coneSeries]
    rw [heq]
    exact mulDenom_coneSeries a b c false true ((-1 : ℤ) ^ t) (by
      simp [neg_one_pow_mul_self])
  · have heq : seriesInfty a b c = coneSeries a b c [] [] true false ((-1 : ℤ) ^ s) := by
      funext n α β; simp [seriesInfty, coneSeries]
    rw [heq]
    exact mulDenom_coneSeries a b c true false ((-1 : ℤ) ^ s) (by
      simp [neg_one_pow_mul_self])

private lemma int_sum_le_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    omega

private lemma int_sum_nonneg {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
  have h0 := int_sum_le_sum s (fun _ => 0) f h
  simpa using h0

private lemma linForm_ge_sum_b {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, β j < 0) :
    (∑ j : Fin t, (b j : ℤ)) ≤ linForm a b α β := by
  unfold linForm
  have h1 : 0 ≤ ∑ i : Fin s, (a i : ℤ) * α i :=
    int_sum_nonneg Finset.univ _ fun i _ => Int.mul_nonneg (Int.natCast_nonneg (a i)) (hα i)
  have h2 : (∑ j : Fin t, (b j : ℤ) * β j) ≤ -(∑ j : Fin t, (b j : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine int_sum_le_sum Finset.univ _ _ fun j _ => ?_
    have hbj : (0 : ℤ) ≤ (b j : ℤ) := Int.natCast_nonneg (b j)
    have hle : β j ≤ -1 := by have := hβ j; omega
    calc (b j : ℤ) * β j ≤ (b j : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left hle hbj
      _ = -(b j : ℤ) := by rw [mul_neg_one]
  omega

private lemma linForm_le_neg_sum_a {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) (hα : ∀ i, α i < 0) (hβ : ∀ j, 0 ≤ β j) :
    linForm a b α β ≤ -(∑ i : Fin s, (a i : ℤ)) := by
  unfold linForm
  have h1 : (∑ i : Fin s, (a i : ℤ) * α i) ≤ -(∑ i : Fin s, (a i : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine int_sum_le_sum Finset.univ _ _ fun i _ => ?_
    have hai : (0 : ℤ) ≤ (a i : ℤ) := Int.natCast_nonneg (a i)
    have hle : α i ≤ -1 := by have := hα i; omega
    calc (a i : ℤ) * α i ≤ (a i : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left hle hai
      _ = -(a i : ℤ) := by rw [mul_neg_one]
  have h2 : 0 ≤ ∑ j : Fin t, (b j : ℤ) * β j :=
    int_sum_nonneg Finset.univ _ fun j _ => Int.mul_nonneg (Int.natCast_nonneg (b j)) (hβ j)
  omega

private lemma seriesZero_support {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (n : ℤ) (α : Fin s → ℤ) (β : Fin t → ℤ)
    (hn : n < (∑ j : Fin t, (b j : ℤ)) - c) :
    seriesZero a b c n α β = 0 := by
  unfold seriesZero
  split_ifs with h
  · exfalso
    have hge := linForm_ge_sum_b a b α β h.2.1 h.2.2
    omega
  · rfl

private lemma seriesInfty_support {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (n : ℤ) (α : Fin s → ℤ) (β : Fin t → ℤ)
    (hn : -(∑ i : Fin s, (a i : ℤ)) - c < n) :
    seriesInfty a b c n α β = 0 := by
  unfold seriesInfty
  split_ifs with h
  · exfalso
    have hle := linForm_le_neg_sum_a a b α β h.2.1 h.2.2
    omega
  · rfl

private def subSeries {s t : ℕ} (F G : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  fun n α β => F n α β - G n α β

private lemma mulOneSubX_sub {s t : ℕ} (a : Fin s → ℕ) (i : Fin s)
    (F G : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    mulOneSubX a i (subSeries F G) = subSeries (mulOneSubX a i F) (mulOneSubX a i G) := by
  funext n α β; unfold mulOneSubX subSeries; dsimp only; omega

private lemma mulOneSubY_sub {s t : ℕ} (b : Fin t → ℕ) (j : Fin t)
    (F G : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    mulOneSubY b j (subSeries F G) = subSeries (mulOneSubY b j F) (mulOneSubY b j G) := by
  funext n α β; unfold mulOneSubY subSeries; dsimp only; omega

private lemma foldl_mulOneSubX_sub {s t : ℕ} (a : Fin s → ℕ) (xs : List (Fin s))
    (F G : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    xs.foldl (fun acc i => mulOneSubX a i acc) (subSeries F G) =
      subSeries (xs.foldl (fun acc i => mulOneSubX a i acc) F)
        (xs.foldl (fun acc i => mulOneSubX a i acc) G) := by
  induction xs generalizing F G with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, mulOneSubX_sub, ih]

private lemma foldl_mulOneSubY_sub {s t : ℕ} (b : Fin t → ℕ) (ys : List (Fin t))
    (F G : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    ys.foldl (fun acc j => mulOneSubY b j acc) (subSeries F G) =
      subSeries (ys.foldl (fun acc j => mulOneSubY b j acc) F)
        (ys.foldl (fun acc j => mulOneSubY b j acc) G) := by
  induction ys generalizing F G with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons, mulOneSubY_sub, ih]

private lemma mulDenom_sub {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (F G : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    mulDenom a b (subSeries F G) = subSeries (mulDenom a b F) (mulDenom a b G) := by
  unfold mulDenom
  rw [foldl_mulOneSubX_sub, foldl_mulOneSubY_sub]

private lemma mulOneSubX_bddBelow {s t : ℕ} (a : Fin s → ℕ) (i : Fin s)
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0) :
    ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, mulOneSubX a i F n α β = 0 := by
  rcases hF with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn α β => ?_⟩
  unfold mulOneSubX
  rw [hN₀ n hn, hN₀ (n - (a i : ℤ)) (by omega), sub_self]

private lemma mulOneSubY_bddBelow {s t : ℕ} (b : Fin t → ℕ) (j : Fin t)
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0) :
    ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, mulOneSubY b j F n α β = 0 := by
  rcases hF with ⟨N₀, hN₀⟩
  refine ⟨N₀ - (b j : ℤ), fun n hn α β => ?_⟩
  unfold mulOneSubY
  rw [hN₀ n (by omega), hN₀ (n + (b j : ℤ)) (by omega), sub_self]

private lemma mulOneSubX_bddAbove {s t : ℕ} (a : Fin s → ℕ) (i : Fin s)
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0) :
    ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, mulOneSubX a i F n α β = 0 := by
  rcases hF with ⟨N₁, hN₁⟩
  refine ⟨N₁ + (a i : ℤ), fun n hn α β => ?_⟩
  unfold mulOneSubX
  rw [hN₁ n (by omega), hN₁ (n - (a i : ℤ)) (by omega), sub_self]

private lemma mulOneSubY_bddAbove {s t : ℕ} (b : Fin t → ℕ) (j : Fin t)
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0) :
    ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, mulOneSubY b j F n α β = 0 := by
  rcases hF with ⟨N₁, hN₁⟩
  refine ⟨N₁, fun n hn α β => ?_⟩
  unfold mulOneSubY
  rw [hN₁ n hn, hN₁ (n + (b j : ℤ)) (by omega), sub_self]

private lemma mulOneSubX_eq_zero_of_bddBelow {s t : ℕ} (a : Fin s → ℕ) (i : Fin s)
    (hai : 0 < a i) {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0)
    (h0 : mulOneSubX a i F = 0) : F = 0 := by
  rcases hF with ⟨N₀, hN₀⟩
  have hstep : ∀ n α β, F n α β = F (n - (a i : ℤ)) (Function.update α i (α i - 1)) β := by
    intro n α β
    have h := congrFun (congrFun (congrFun h0 n) α) β
    unfold mulOneSubX at h
    exact sub_eq_zero.mp h
  have hiter : ∀ (k : ℕ) (n : ℤ) (α : Fin s → ℤ) (β : Fin t → ℤ),
      F n α β = F (n - (k : ℤ) * (a i : ℤ)) (Function.update α i (α i - (k : ℤ))) β := by
    intro k
    induction k with
    | zero =>
      intro n α β
      simp
    | succ k ih =>
      intro n α β
      rw [hstep n α β, ih]
      congr 1
      · push_cast; rw [add_mul, one_mul]; omega
      · ext m
        by_cases hm : m = i
        · subst hm; simp; omega
        · simp [Function.update_of_ne hm]
  funext n α β
  let k : ℕ := (n - N₀ + 1).toNat
  rw [hiter k n α β]
  apply hN₀
  have hk : n - N₀ + 1 ≤ (k : ℤ) := by omega
  have h1 : (1 : ℤ) ≤ (a i : ℤ) := by omega
  have hmul : (k : ℤ) ≤ (k : ℤ) * (a i : ℤ) := by
    calc (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
      _ ≤ (k : ℤ) * (a i : ℤ) := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
  omega

private lemma mulOneSubY_eq_zero_of_bddBelow {s t : ℕ} (b : Fin t → ℕ) (j : Fin t)
    (hbj : 0 < b j) {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0)
    (h0 : mulOneSubY b j F = 0) : F = 0 := by
  rcases hF with ⟨N₀, hN₀⟩
  have hstep : ∀ n α β, F n α β = F (n - (b j : ℤ)) α (Function.update β j (β j + 1)) := by
    intro n α β
    have h := congrFun (congrFun (congrFun h0 (n - (b j : ℤ))) α) (Function.update β j (β j + 1))
    unfold mulOneSubY at h
    have h1 : n - (b j : ℤ) + (b j : ℤ) = n := by omega
    have h2 : Function.update (Function.update β j (β j + 1)) j
        (Function.update β j (β j + 1) j - 1) = β := by
      ext m
      by_cases hm : m = j
      · subst hm; simp
      · simp [Function.update_of_ne hm]
    rw [h1, h2] at h
    exact (sub_eq_zero.mp h).symm
  have hiter : ∀ (k : ℕ) (n : ℤ) (α : Fin s → ℤ) (β : Fin t → ℤ),
      F n α β = F (n - (k : ℤ) * (b j : ℤ)) α (Function.update β j (β j + (k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      intro n α β
      simp
    | succ k ih =>
      intro n α β
      rw [hstep n α β, ih]
      congr 1
      · push_cast; rw [add_mul, one_mul]; omega
      · ext m
        by_cases hm : m = j
        · subst hm; simp; omega
        · simp [Function.update_of_ne hm]
  funext n α β
  let k : ℕ := (n - N₀ + 1).toNat
  rw [hiter k n α β]
  apply hN₀
  have hk : n - N₀ + 1 ≤ (k : ℤ) := by omega
  have h1 : (1 : ℤ) ≤ (b j : ℤ) := by omega
  have hmul : (k : ℤ) ≤ (k : ℤ) * (b j : ℤ) := by
    calc (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
      _ ≤ (k : ℤ) * (b j : ℤ) := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
  omega

private lemma mulOneSubX_eq_zero_of_bddAbove {s t : ℕ} (a : Fin s → ℕ) (i : Fin s)
    (hai : 0 < a i) {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0)
    (h0 : mulOneSubX a i F = 0) : F = 0 := by
  rcases hF with ⟨N₁, hN₁⟩
  have hstep : ∀ n α β, F n α β = F (n + (a i : ℤ)) (Function.update α i (α i + 1)) β := by
    intro n α β
    have h := congrFun (congrFun (congrFun h0 (n + (a i : ℤ))) (Function.update α i (α i + 1))) β
    unfold mulOneSubX at h
    have h1 : n + (a i : ℤ) - (a i : ℤ) = n := by omega
    have h2 : Function.update (Function.update α i (α i + 1)) i
        (Function.update α i (α i + 1) i - 1) = α := by
      ext m
      by_cases hm : m = i
      · subst hm; simp
      · simp [Function.update_of_ne hm]
    rw [h1, h2] at h
    exact (sub_eq_zero.mp h).symm
  have hiter : ∀ (k : ℕ) (n : ℤ) (α : Fin s → ℤ) (β : Fin t → ℤ),
      F n α β = F (n + (k : ℤ) * (a i : ℤ)) (Function.update α i (α i + (k : ℤ))) β := by
    intro k
    induction k with
    | zero =>
      intro n α β
      simp
    | succ k ih =>
      intro n α β
      rw [hstep n α β, ih]
      congr 1
      · push_cast; rw [add_mul, one_mul]; omega
      · ext m
        by_cases hm : m = i
        · subst hm; simp; omega
        · simp [Function.update_of_ne hm]
  funext n α β
  let k : ℕ := (N₁ - n + 1).toNat
  rw [hiter k n α β]
  apply hN₁
  have hk : N₁ - n + 1 ≤ (k : ℤ) := by omega
  have h1 : (1 : ℤ) ≤ (a i : ℤ) := by omega
  have hmul : (k : ℤ) ≤ (k : ℤ) * (a i : ℤ) := by
    calc (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
      _ ≤ (k : ℤ) * (a i : ℤ) := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
  omega

private lemma mulOneSubY_eq_zero_of_bddAbove {s t : ℕ} (b : Fin t → ℕ) (j : Fin t)
    (hbj : 0 < b j) {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0)
    (h0 : mulOneSubY b j F = 0) : F = 0 := by
  rcases hF with ⟨N₁, hN₁⟩
  have hstep : ∀ n α β, F n α β = F (n + (b j : ℤ)) α (Function.update β j (β j - 1)) := by
    intro n α β
    have h := congrFun (congrFun (congrFun h0 n) α) β
    unfold mulOneSubY at h
    exact sub_eq_zero.mp h
  have hiter : ∀ (k : ℕ) (n : ℤ) (α : Fin s → ℤ) (β : Fin t → ℤ),
      F n α β = F (n + (k : ℤ) * (b j : ℤ)) α (Function.update β j (β j - (k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      intro n α β
      simp
    | succ k ih =>
      intro n α β
      rw [hstep n α β, ih]
      congr 1
      · push_cast; rw [add_mul, one_mul]; omega
      · ext m
        by_cases hm : m = j
        · subst hm; simp; omega
        · simp [Function.update_of_ne hm]
  funext n α β
  let k : ℕ := (N₁ - n + 1).toNat
  rw [hiter k n α β]
  apply hN₁
  have hk : N₁ - n + 1 ≤ (k : ℤ) := by omega
  have h1 : (1 : ℤ) ≤ (b j : ℤ) := by omega
  have hmul : (k : ℤ) ≤ (k : ℤ) * (b j : ℤ) := by
    calc (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
      _ ≤ (k : ℤ) * (b j : ℤ) := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
  omega

private lemma foldl_mulOneSubX_bddBelow {s t : ℕ} (a : Fin s → ℕ) (xs : List (Fin s))
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0) :
    ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, xs.foldl (fun acc i => mulOneSubX a i acc) F n α β = 0 := by
  induction xs generalizing F with
  | nil => exact hF
  | cons x xs ih => exact ih (mulOneSubX_bddBelow a x hF)

private lemma foldl_mulOneSubX_bddAbove {s t : ℕ} (a : Fin s → ℕ) (xs : List (Fin s))
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0) :
    ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, xs.foldl (fun acc i => mulOneSubX a i acc) F n α β = 0 := by
  induction xs generalizing F with
  | nil => exact hF
  | cons x xs ih => exact ih (mulOneSubX_bddAbove a x hF)

private lemma foldl_mulOneSubX_eq_zero_of_bddBelow {s t : ℕ} (a : Fin s → ℕ)
    (ha : ∀ i, 0 < a i) (xs : List (Fin s))
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0)
    (h0 : xs.foldl (fun acc i => mulOneSubX a i acc) F = 0) : F = 0 := by
  induction xs generalizing F with
  | nil => exact h0
  | cons x xs ih =>
    have hx := ih (mulOneSubX_bddBelow a x hF) h0
    exact mulOneSubX_eq_zero_of_bddBelow a x (ha x) hF hx

private lemma foldl_mulOneSubY_eq_zero_of_bddBelow {s t : ℕ} (b : Fin t → ℕ)
    (hb : ∀ j, 0 < b j) (ys : List (Fin t))
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0)
    (h0 : ys.foldl (fun acc j => mulOneSubY b j acc) F = 0) : F = 0 := by
  induction ys generalizing F with
  | nil => exact h0
  | cons y ys ih =>
    have hy := ih (mulOneSubY_bddBelow b y hF) h0
    exact mulOneSubY_eq_zero_of_bddBelow b y (hb y) hF hy

private lemma foldl_mulOneSubX_eq_zero_of_bddAbove {s t : ℕ} (a : Fin s → ℕ)
    (ha : ∀ i, 0 < a i) (xs : List (Fin s))
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0)
    (h0 : xs.foldl (fun acc i => mulOneSubX a i acc) F = 0) : F = 0 := by
  induction xs generalizing F with
  | nil => exact h0
  | cons x xs ih =>
    have hx := ih (mulOneSubX_bddAbove a x hF) h0
    exact mulOneSubX_eq_zero_of_bddAbove a x (ha x) hF hx

private lemma foldl_mulOneSubY_eq_zero_of_bddAbove {s t : ℕ} (b : Fin t → ℕ)
    (hb : ∀ j, 0 < b j) (ys : List (Fin t))
    {F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ}
    (hF : ∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0)
    (h0 : ys.foldl (fun acc j => mulOneSubY b j acc) F = 0) : F = 0 := by
  induction ys generalizing F with
  | nil => exact h0
  | cons y ys ih =>
    have hy := ih (mulOneSubY_bddAbove b y hF) h0
    exact mulOneSubY_eq_zero_of_bddAbove b y (hb y) hF hy

private lemma part2_laurent_uniqueness {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (∀ n α β, n < (∑ j : Fin t, (b j : ℤ)) - c → seriesZero a b c n α β = 0) ∧
    (∀ F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ,
      (∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0) →
      mulDenom a b F = monomialZ (-c) →
      F = seriesZero a b c) ∧
    (∀ n α β, -(∑ i : Fin s, (a i : ℤ)) - c < n → seriesInfty a b c n α β = 0) ∧
    (∀ F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ,
      (∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0) →
      mulDenom a b F = monomialZ (-c) →
      F = seriesInfty a b c) := by
  refine ⟨seriesZero_support a b c, ?_, seriesInfty_support a b c, ?_⟩
  · intro F hF hD
    rcases hF with ⟨N₀, hN₀⟩
    have hdiff_bdd : ∃ M : ℤ, ∀ n < M, ∀ α β, subSeries F (seriesZero a b c) n α β = 0 := by
      refine ⟨min N₀ ((∑ j : Fin t, (b j : ℤ)) - c), fun n hn α β => ?_⟩
      unfold subSeries
      rw [hN₀ n (lt_of_lt_of_le hn (min_le_left _ _)),
        seriesZero_support a b c n α β (lt_of_lt_of_le hn (min_le_right _ _)), sub_self]
    have hdiff_zero : mulDenom a b (subSeries F (seriesZero a b c)) = 0 := by
      rw [mulDenom_sub, hD, (part1_inversions a b c).2.1]
      funext n α β; exact sub_self _
    have hXzero : (List.finRange s).foldl (fun acc i => mulOneSubX a i acc)
        (subSeries F (seriesZero a b c)) = 0 :=
      foldl_mulOneSubY_eq_zero_of_bddBelow b hb (List.finRange t)
        (foldl_mulOneSubX_bddBelow a (List.finRange s) hdiff_bdd) hdiff_zero
    have hsub0 : subSeries F (seriesZero a b c) = 0 :=
      foldl_mulOneSubX_eq_zero_of_bddBelow a ha (List.finRange s) hdiff_bdd hXzero
    funext n α β
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun hsub0 n) α) β)
  · intro F hF hD
    rcases hF with ⟨N₁, hN₁⟩
    have hdiff_bdd : ∃ M : ℤ, ∀ n, M < n → ∀ α β, subSeries F (seriesInfty a b c) n α β = 0 := by
      refine ⟨max N₁ (-(∑ i : Fin s, (a i : ℤ)) - c), fun n hn α β => ?_⟩
      unfold subSeries
      rw [hN₁ n (lt_of_le_of_lt (le_max_left _ _) hn),
        seriesInfty_support a b c n α β (lt_of_le_of_lt (le_max_right _ _) hn), sub_self]
    have hdiff_zero : mulDenom a b (subSeries F (seriesInfty a b c)) = 0 := by
      rw [mulDenom_sub, hD, (part1_inversions a b c).2.2]
      funext n α β; exact sub_self _
    have hXzero : (List.finRange s).foldl (fun acc i => mulOneSubX a i acc)
        (subSeries F (seriesInfty a b c)) = 0 :=
      foldl_mulOneSubY_eq_zero_of_bddAbove b hb (List.finRange t)
        (foldl_mulOneSubX_bddAbove a (List.finRange s) hdiff_bdd) hdiff_zero
    have hsub0 : subSeries F (seriesInfty a b c) = 0 :=
      foldl_mulOneSubX_eq_zero_of_bddAbove a ha (List.finRange s) hdiff_bdd hXzero
    funext n α β
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun hsub0 n) α) β)

private lemma neg_neg_one_pow {s : ℕ} (hs : 0 < s) :
    -((-1 : ℤ) ^ s) = (-1 : ℤ) ^ (s - 1) := by
  have h : s = (s - 1) + 1 := by omega
  conv_lhs => rw [h]
  rw [pow_succ]
  omega

private lemma part3_residues_and_cm {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (hs : 0 < s) :
    (∀ α β, seriesAnn a b c 0 α β = hilbMc a b c α β) ∧
    (∀ α β, resZero (seriesZero a b c) α β = (-1 : ℤ) ^ t * hilbHt a b c α β) ∧
    (∀ α β, resInfty (seriesInfty a b c) α β = (-1 : ℤ) ^ (s - 1) * hilbHs a b c α β) ∧
    (c < ∑ j : Fin t, (b j : ℤ) →
      ∀ α β, resZero (seriesZero a b c) α β = 0 ∧ hilbHt a b c α β = 0) ∧
    (-(∑ i : Fin s, (a i : ℤ)) < c →
      ∀ α β, resInfty (seriesInfty a b c) α β = 0 ∧ hilbHs a b c α β = 0) ∧
    ((∀ α β, resZero (seriesZero a b c) α β = 0 ∧ resInfty (seriesInfty a b c) α β = 0) ↔
      (∀ α β, hilbHt a b c α β = 0 ∧ hilbHs a b c α β = 0)) := by
  have hres0 : ∀ α β, resZero (seriesZero a b c) α β = (-1 : ℤ) ^ t * hilbHt a b c α β := by
    intro α β
    unfold resZero seriesZero hilbHt
    have hiff : (0 = linForm a b α β - c) ↔ (linForm a b α β = c) := by omega
    by_cases h : linForm a b α β = c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0)
    · have h' : 0 = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0) :=
        ⟨hiff.mpr h.1, h.2⟩
      rw [if_pos h', if_pos h, mul_one]
    · have h' : ¬ (0 = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0)) :=
        fun hx => h ⟨hiff.mp hx.1, hx.2⟩
      rw [if_neg h', if_neg h, mul_zero]
  have hresInf : ∀ α β, resInfty (seriesInfty a b c) α β = (-1 : ℤ) ^ (s - 1) * hilbHs a b c α β := by
    intro α β
    unfold resInfty seriesInfty hilbHs
    have hiff : (0 = linForm a b α β - c) ↔ (linForm a b α β = c) := by omega
    by_cases h : linForm a b α β = c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j)
    · have h' : 0 = linForm a b α β - c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) :=
        ⟨hiff.mpr h.1, h.2⟩
      rw [if_pos h', if_pos h, mul_one, neg_neg_one_pow hs]
    · have h' : ¬ (0 = linForm a b α β - c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j)) :=
        fun hx => h ⟨hiff.mp hx.1, hx.2⟩
      rw [if_neg h', if_neg h, neg_zero, mul_zero]
  refine ⟨?_, hres0, hresInf, ?_, ?_, ?_⟩
  · intro α β
    unfold seriesAnn hilbMc
    have hiff : (0 = linForm a b α β - c) ↔ (linForm a b α β = c) := by omega
    by_cases h : linForm a b α β = c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j)
    · have h' : 0 = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) :=
        ⟨hiff.mpr h.1, h.2⟩
      rw [if_pos h', if_pos h]
    · have h' : ¬ (0 = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j)) :=
        fun hx => h ⟨hiff.mp hx.1, hx.2⟩
      rw [if_neg h', if_neg h]
  · intro hc α β
    have h0 : resZero (seriesZero a b c) α β = 0 :=
      seriesZero_support a b c 0 α β (by omega)
    refine ⟨h0, ?_⟩
    rw [hres0 α β] at h0
    have hne : (-1 : ℤ) ^ t ≠ 0 := pow_ne_zero t (by decide)
    exact (mul_eq_zero.mp h0).resolve_left hne
  · intro hc α β
    have h0 : resInfty (seriesInfty a b c) α β = 0 := by
      unfold resInfty
      rw [seriesInfty_support a b c 0 α β (by omega), neg_zero]
    refine ⟨h0, ?_⟩
    rw [hresInf α β] at h0
    have hne : (-1 : ℤ) ^ (s - 1) ≠ 0 := pow_ne_zero (s - 1) (by decide)
    exact (mul_eq_zero.mp h0).resolve_left hne
  · constructor
    · intro h α β
      have h1 := (h α β).1
      have h2 := (h α β).2
      rw [hres0 α β] at h1
      rw [hresInf α β] at h2
      exact ⟨(mul_eq_zero.mp h1).resolve_left (pow_ne_zero t (by decide)),
        (mul_eq_zero.mp h2).resolve_left (pow_ne_zero (s - 1) (by decide))⟩
    · intro h α β
      rw [hres0 α β, hresInf α β, (h α β).1, (h α β).2, mul_zero, mul_zero]
      exact ⟨rfl, rfl⟩

private lemma linFormMulti_update {k n : ℕ} (A : Fin k → Fin n → ℤ)
    (α : Fin n → ℤ) (j : Fin n) (r : Fin k) :
    linFormMulti A (Function.update α j (α j - 1)) r = linFormMulti A α r - A r j := by
  unfold linFormMulti
  have h := sum_update_mul (A r) α j (-1)
  have heq : Function.update α j (α j - 1) = Function.update α j (α j + -1) := by
    rw [sub_eq_add_neg]
  rw [heq, h]
  omega

private lemma linFormMulti_zero {k n : ℕ} (A : Fin k → Fin n → ℤ)
    (α : Fin n → ℤ) (hα : ∀ j, α j = 0) (r : Fin k) :
    linFormMulti A α r = 0 := by
  unfold linFormMulti
  exact Finset.sum_eq_zero fun j _ => by rw [hα j, mul_zero]

private def coneSeriesMulti {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ)
    (σ : Fin n → Bool) (done : List (Fin n)) (v : ℤ) :
    (Fin k → ℤ) → (Fin n → ℤ) → ℤ :=
  fun m α =>
    if (∀ r, m r = linFormMulti A α r - c r) ∧
        (∀ j, if j ∈ done then α j = 0 else if σ j then α j < 0 else 0 ≤ α j)
    then v else 0

private lemma mulOneSubMulti_coneSeriesMulti {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ)
    (σ : Fin n → Bool) (done : List (Fin n)) (v : ℤ) (j : Fin n) (hj : j ∉ done) :
    mulOneSubMulti A j (coneSeriesMulti A c σ done v) =
      coneSeriesMulti A c σ (j :: done) (if σ j then -v else v) := by
  funext m α
  unfold mulOneSubMulti coneSeriesMulti
  have hlin :
      (∀ r, m r - A r j = linFormMulti A (Function.update α j (α j - 1)) r - c r) ↔
        (∀ r, m r = linFormMulti A α r - c r) := by
    constructor <;> intro h r
    · have hr := h r; rw [linFormMulti_update] at hr; omega
    · rw [linFormMulti_update]; have hr := h r; omega
  by_cases hm : ∀ r, m r = linFormMulti A α r - c r
  · by_cases hother :
      ∀ l, l ≠ j → (if l ∈ done then α l = 0 else if σ l then α l < 0 else 0 ≤ α l)
    · have h1iff :
          (∀ l, if l ∈ done then α l = 0 else if σ l then α l < 0 else 0 ≤ α l) ↔
            (if σ j then α j < 0 else 0 ≤ α j) := by
        constructor
        · intro h; simpa [hj] using h j
        · intro h l
          by_cases hl : l = j
          · subst hl; simpa [hj] using h
          · exact hother l hl
      have h2iff :
          (∀ l, if l ∈ done then Function.update α j (α j - 1) l = 0
            else if σ l then Function.update α j (α j - 1) l < 0
            else 0 ≤ Function.update α j (α j - 1) l) ↔
            (if σ j then α j - 1 < 0 else 0 ≤ α j - 1) := by
        constructor
        · intro h; simpa [hj] using h j
        · intro h l
          by_cases hl : l = j
          · subst hl; simpa [hj] using h
          · rw [Function.update_of_ne hl]; exact hother l hl
      have h3iff :
          (∀ l, if l ∈ j :: done then α l = 0 else if σ l then α l < 0 else 0 ≤ α l) ↔
            α j = 0 := by
        constructor
        · intro h; simpa using h j
        · intro h l
          by_cases hl : l = j
          · subst hl; simpa using h
          · simp only [List.mem_cons, hl, false_or]; exact hother l hl
      simp only [hlin, eq_true hm, true_and, h1iff, h2iff, h3iff]
      cases hσ : σ j <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases h0 : α j = 0
        · simp [h0]
        · by_cases hge : 0 ≤ α j
          · have hge' : 0 ≤ α j - 1 := by omega
            simp only [h0, hge, hge', ↓reduceIte, sub_self]
          · have hge' : ¬ (0 ≤ α j - 1) := by omega
            simp only [h0, hge, hge', ↓reduceIte, sub_self]
      · by_cases h0 : α j = 0
        · simp [h0]
        · by_cases hlt : α j < 0
          · have hlt' : α j - 1 < 0 := by omega
            simp only [h0, hlt, hlt', ↓reduceIte, sub_self]
          · have hlt' : ¬ (α j - 1 < 0) := by omega
            simp only [h0, hlt, hlt', ↓reduceIte, sub_self]
    · have hf1 : ¬ (∀ l, if l ∈ done then α l = 0 else if σ l then α l < 0 else 0 ≤ α l) :=
        fun h => hother fun l _ => h l
      have hf2 :
          ¬ (∀ l, if l ∈ done then Function.update α j (α j - 1) l = 0
            else if σ l then Function.update α j (α j - 1) l < 0
            else 0 ≤ Function.update α j (α j - 1) l) := by
        intro h; apply hother; intro l hl
        simpa [Function.update_of_ne hl] using h l
      have hf3 :
          ¬ (∀ l, if l ∈ j :: done then α l = 0 else if σ l then α l < 0 else 0 ≤ α l) := by
        intro h; apply hother; intro l hl
        simpa [List.mem_cons, hl] using h l
      simp only [hf1, hf2, hf3, and_false, ↓reduceIte, sub_self]
  · have hm' : ¬ (∀ r, m r - A r j = linFormMulti A (Function.update α j (α j - 1)) r - c r) :=
      fun h => hm (hlin.mp h)
    simp [hm, hm']

private lemma foldl_mulOneSubMulti_coneSeriesMulti {k n : ℕ} (A : Fin k → Fin n → ℤ)
    (c : Fin k → ℤ) (σ : Fin n → Bool) (js done : List (Fin n)) (v : ℤ)
    (hnd : js.Nodup) (hdisj : ∀ j ∈ js, j ∉ done) :
    js.foldl (fun acc j => mulOneSubMulti A j acc) (coneSeriesMulti A c σ done v) =
      coneSeriesMulti A c σ (js.reverse ++ done) ((-1 : ℤ) ^ (js.countP σ) * v) := by
  induction js generalizing done v with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at hnd
    have hj : j ∉ done := hdisj j (List.mem_cons_self ..)
    simp only [List.foldl_cons, mulOneSubMulti_coneSeriesMulti A c σ done v j hj]
    have hdisj' : ∀ l ∈ js, l ∉ j :: done := fun l hl hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnd.1 hl
      · exact hdisj l (List.mem_cons_of_mem j hl) hmem'
    rw [ih (j :: done) (if σ j then -v else v) hnd.2 hdisj']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.countP_cons]
    cases hσ : σ j <;> simp [pow_succ, mul_neg, neg_mul]

private lemma part4_multivariate {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ)
    (σ : Fin n → Bool) :
    mulDenomMulti A (seriesMulti A c σ) = monomialZMulti (fun r => -c r) ∧
    ∀ α, seriesMulti A c σ (fun _ => 0) α =
      (-1 : ℤ) ^ ((List.finRange n).countP σ) * hilbConeMulti A c σ α := by
  refine ⟨?_, ?_⟩
  · have heq : seriesMulti A c σ =
        coneSeriesMulti A c σ [] ((-1 : ℤ) ^ ((List.finRange n).countP σ)) := by
      funext m α; simp [seriesMulti, coneSeriesMulti]
    rw [heq]
    unfold mulDenomMulti
    rw [foldl_mulOneSubMulti_coneSeriesMulti A c σ (List.finRange n) []
          ((-1 : ℤ) ^ ((List.finRange n).countP σ))
          (List.nodup_finRange n) (fun _ _ h => List.not_mem_nil h)]
    rw [neg_one_pow_mul_self]
    funext m α
    unfold coneSeriesMulti monomialZMulti
    have hmem : ∀ j : Fin n, j ∈ (List.finRange n).reverse ++ [] := fun j => by
      simp [List.mem_finRange]
    simp only [hmem, ↓reduceIte]
    by_cases hα : ∀ j, α j = 0
    · have hlin : ∀ r, linFormMulti A α r - c r = -c r := fun r => by
        rw [linFormMulti_zero A α hα r, zero_sub]
      simp [hα, hlin]
    · simp [hα]
  · intro α
    unfold seriesMulti hilbConeMulti
    have hiff : (∀ r, (0 : ℤ) = linFormMulti A α r - c r) ↔
        (∀ r, linFormMulti A α r = c r) := by
      constructor <;> intro h r <;> have hr := h r <;> omega
    by_cases h : (∀ r, linFormMulti A α r = c r) ∧ (∀ j, if σ j then α j < 0 else 0 ≤ α j)
    · have h' : (∀ r, (0 : ℤ) = linFormMulti A α r - c r) ∧
          (∀ j, if σ j then α j < 0 else 0 ≤ α j) := ⟨hiff.mpr h.1, h.2⟩
      rw [if_pos h', if_pos h, mul_one]
    · have h' : ¬ ((∀ r, (0 : ℤ) = linFormMulti A α r - c r) ∧
          (∀ j, if σ j then α j < 0 else 0 ≤ α j)) := fun hx => h ⟨hiff.mp hx.1, hx.2⟩
      rw [if_neg h', if_neg h, mul_zero]

end OMA.P_mo_446642

theorem OMA.solution : type_of% @OMA.S_mo_446642.main :=
  ⟨fun a b c => OMA.P_mo_446642.part1_inversions a b c,
   fun a b c ha hb => OMA.P_mo_446642.part2_laurent_uniqueness a b c ha hb,
   fun a b c hs => OMA.P_mo_446642.part3_residues_and_cm a b c hs,
   fun A c σ => OMA.P_mo_446642.part4_multivariate A c σ⟩
