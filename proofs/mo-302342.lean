import OMAStatements.S_mo_302342
import Mathlib

/-!
# Entropy of selected longest zero-run locations (MathOverflow 302342)

Proves both parts of `OMA.S_mo_302342.main`:
1. Lower bound: for all sufficiently large `n`, selecting `count n` elements from
   `starts w (threshold n)` whenever enough runs exist (and a fixed impossible fallback set `S₀`
   otherwise) yields entropy at least `(1 / 4) * count n * logb 2 (logb 2 n)`, using the
   disjointness of cyclic run blocks and Chebyshev's inequality.
2. Upper bound: any selection of constant size `k` has entropy at most `logb 2 (n.choose k)`
   by `Real.log_le_sub_one_of_pos`.
-/

open Filter
open scoped Topology
open OMA.S_mo_302342

private lemma cyclic_add {n : ℕ} (i : Fin n) (a b : ℕ) :
    cyclic (cyclic i a) b = cyclic i (a + b) := by
  ext
  simp only [cyclic, Nat.mod_add_mod, Nat.add_assoc]

private lemma cyclic_inj_right {n : ℕ} (i : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (h : cyclic i a = cyclic i b) : a = b := by
  have hi : i.val < n := i.isLt
  have hm : (i.val + a) % n = (i.val + b) % n := congrArg Fin.val h
  have hmod : Nat.ModEq n (i.val + a) (i.val + b) := hm
  have hdiff : Nat.ModEq n a b := Nat.ModEq.add_left_cancel' i.val hmod
  exact Nat.ModEq.eq_of_lt_of_lt hdiff ha hb

private lemma cyclic_inj_left {n : ℕ} {i i' : Fin n} (a : ℕ)
    (h : cyclic i a = cyclic i' a) : i = i' := by
  have hm : (i.val + a) % n = (i'.val + a) % n := congrArg Fin.val h
  have hmod : Nat.ModEq n (i.val + a) (i'.val + a) := hm
  have hdiff : Nat.ModEq n i.val i'.val := Nat.ModEq.add_right_cancel' a hmod
  ext
  exact Nat.ModEq.eq_of_lt_of_lt hdiff i.isLt i'.isLt

private noncomputable def runBlock (n t : ℕ) (i : Fin n) : Finset (Fin n) :=
  insert (cyclic i (n - 1)) ((Finset.range t).image (cyclic i))

private lemma runBlock_card {n t : ℕ} (ht : t < n) (i : Fin n) :
    (runBlock n t i).card = t + 1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt ht
  have hinj : Set.InjOn (cyclic i) (Finset.range t : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact cyclic_inj_right i (ha.trans ht) (hb.trans ht) hab
  have hnot : cyclic i (n - 1) ∉ (Finset.range t).image (cyclic i) := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    rw [Finset.mem_range] at hj
    have heq := cyclic_inj_right i (hj.trans ht) (Nat.sub_lt hn Nat.one_pos) hjeq
    omega
  rw [runBlock, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
    Finset.card_range]

private lemma mem_starts_iff_runBlock {n t : ℕ} (ht : t < n) (w : Fin n → Bool) (i : Fin n) :
    i ∈ starts w t ↔ ∀ x ∈ runBlock n t i, w x = decide (x = cyclic i (n - 1)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt ht
  constructor
  · intro hi x hx
    simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [runBlock, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨j, hj, rfl⟩
    · simp [hi.1]
    · rw [Finset.mem_range] at hj
      have hne : cyclic i j ≠ cyclic i (n - 1) := by
        intro heq
        have hj' := cyclic_inj_right i (hj.trans ht) (Nat.sub_lt hn Nat.one_pos) heq
        omega
      simp [hi.2 j hj, hne]
  · intro hx
    simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · have h1 := hx (cyclic i (n - 1)) (Finset.mem_insert_self _ _)
      simpa using h1
    · intro j hj
      have hmem : cyclic i j ∈ runBlock n t i :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
      have h2 := hx (cyclic i j) hmem
      have hne : cyclic i j ≠ cyclic i (n - 1) := by
        intro heq
        have hj' := cyclic_inj_right i (hj.trans ht) (Nat.sub_lt hn Nat.one_pos) heq
        omega
      simpa [hne] using h2

private lemma runBlock_disjoint_of_mem_starts {n t : ℕ} (ht : t < n)
    (w : Fin n → Bool) {i j : Fin n}
    (hi : i ∈ starts w t) (hj : j ∈ starts w t) (hij : i ≠ j) :
    Disjoint (runBlock n t i) (runBlock n t j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt ht
  simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [runBlock, Finset.mem_insert, Finset.mem_image] at hxi hxj
  rcases hxi with rfl | ⟨a, ha, rfl⟩
  · rcases hxj with h | ⟨b, hb, h⟩
    · exact hij (cyclic_inj_left (n - 1) h)
    · rw [Finset.mem_range] at hb
      have ht1 : w (cyclic i (n - 1)) = true := hi.1
      have hf1 : w (cyclic j b) = false := hj.2 b hb
      rw [← h] at ht1
      exact Bool.false_ne_true (hf1.symm.trans ht1)
  · rw [Finset.mem_range] at ha
    rcases hxj with h | ⟨b, hb, h⟩
    · have hf1 : w (cyclic i a) = false := hi.2 a ha
      have ht1 : w (cyclic j (n - 1)) = true := hj.1
      rw [h] at hf1
      exact Bool.false_ne_true (hf1.symm.trans ht1)
    · rw [Finset.mem_range] at hb
      rcases lt_trichotomy a b with hab | rfl | hab
      · have hm : Nat.ModEq n (i.val + a) (j.val + b) := (congrArg Fin.val h).symm
        have hin : Nat.ModEq n (i.val + a + n) (i.val + a) := by
          simp [Nat.ModEq, Nat.add_mod]
        have hm' : Nat.ModEq n (i.val + (n - 1) + (a + 1)) (j.val + (b - a - 1) + (a + 1)) := by
          have h1 : i.val + (n - 1) + (a + 1) = i.val + a + n := by omega
          have h2 : j.val + (b - a - 1) + (a + 1) = j.val + b := by omega
          rw [h1, h2]
          exact hin.trans hm
        have hstep : cyclic i (n - 1) = cyclic j (b - a - 1) := by
          ext
          exact Nat.ModEq.add_right_cancel' (a + 1) hm'
        have ht1 : w (cyclic i (n - 1)) = true := hi.1
        have hf1 : w (cyclic j (b - a - 1)) = false := hj.2 (b - a - 1) (by omega)
        rw [hstep] at ht1
        exact Bool.false_ne_true (hf1.symm.trans ht1)
      · exact hij (cyclic_inj_left a h.symm)
      · have hm : Nat.ModEq n (i.val + a) (j.val + b) := (congrArg Fin.val h).symm
        have hm' : Nat.ModEq n (i.val + (a - b - 1) + (b + 1)) (j.val + (n - 1) + (b + 1)) := by
          have h1 : i.val + (a - b - 1) + (b + 1) = i.val + a := by omega
          have h2 : j.val + (n - 1) + (b + 1) = (j.val + b) + n := by omega
          rw [h1, h2]
          have hjn : Nat.ModEq n (j.val + b) ((j.val + b) + n) := by
            simp [Nat.ModEq, Nat.add_mod]
          exact hm.trans hjn
        have hstep : cyclic i (a - b - 1) = cyclic j (n - 1) := by
          ext
          exact Nat.ModEq.add_right_cancel' (b + 1) hm'
        have hf1 : w (cyclic i (a - b - 1)) = false := hi.2 (a - b - 1) (by omega)
        have ht1 : w (cyclic j (n - 1)) = true := hj.1
        rw [hstep] at hf1
        exact Bool.false_ne_true (hf1.symm.trans ht1)

private lemma card_filter_eq_on {n : ℕ} (A : Finset (Fin n)) (val : Fin n → Bool) :
    (Finset.univ.filter (fun w : Fin n → Bool => ∀ x ∈ A, w x = val x)).card =
      2 ^ (n - A.card) := by
  classical
  let e : {w : Fin n → Bool // ∀ x ∈ A, w x = val x} ≃ ({x : Fin n // x ∉ A} → Bool) :=
    { toFun := fun w x => w.1 x.1
      invFun := fun g =>
        ⟨fun x => if hx : x ∈ A then val x else g ⟨x, hx⟩, by
          intro x hx
          simp [hx]⟩
      left_inv := by
        rintro ⟨w, hw⟩
        ext x
        by_cases hx : x ∈ A
        · simp [hx, hw x hx]
        · simp [hx]
      right_inv := by
        intro g
        ext ⟨x, hx⟩
        simp [hx] }
  have h1 : (Finset.univ.filter (fun w : Fin n → Bool => ∀ x ∈ A, w x = val x)).card =
      Fintype.card {w : Fin n → Bool // ∀ x ∈ A, w x = val x} := by
    rw [Fintype.card_subtype]
  have h2 : Fintype.card {x : Fin n // x ∉ A} = n - A.card := by
    rw [Fintype.card_subtype]
    have hcomp : Finset.univ.filter (fun x : Fin n => x ∉ A) = Finset.univ \ A := by
      ext x
      simp
    rw [hcomp, Finset.card_sdiff]
    simp [Finset.inter_univ]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, h2]

private lemma card_filter_mem_starts {n t : ℕ} (ht : t < n) (i : Fin n) :
    (Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t)).card =
      2 ^ (n - (t + 1)) := by
  have hset : Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t) =
      Finset.univ.filter (fun w : Fin n → Bool =>
        ∀ x ∈ runBlock n t i, w x = decide (x = cyclic i (n - 1))) := by
    ext w
    simp [mem_starts_iff_runBlock ht]
  rw [hset, card_filter_eq_on, runBlock_card ht i]

private lemma card_filter_subset_starts {n t : ℕ} (ht : t < n) (S : Finset (Fin n)) :
    (Finset.univ.filter (fun w : Fin n → Bool => S ⊆ starts w t)).card ≤
      2 ^ (n - S.card * (t + 1)) := by
  by_cases hne : (Finset.univ.filter (fun w : Fin n → Bool => S ⊆ starts w t)).Nonempty
  · rcases hne with ⟨w₀, hw₀⟩
    rw [Finset.mem_filter] at hw₀
    have hw₀S : S ⊆ starts w₀ t := hw₀.2
    let A := S.biUnion (runBlock n t)
    have hdisj : (S : Set (Fin n)).PairwiseDisjoint (runBlock n t) := by
      intro i hi j hj hij
      exact runBlock_disjoint_of_mem_starts ht w₀ (hw₀S hi) (hw₀S hj) hij
    have hAcard : A.card = S.card * (t + 1) := by
      rw [Finset.card_biUnion hdisj]
      simp [runBlock_card ht]
    have hsub : Finset.univ.filter (fun w : Fin n → Bool => S ⊆ starts w t) ⊆
        Finset.univ.filter (fun w : Fin n → Bool => ∀ x ∈ A, w x = w₀ x) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨i, hiS, hxi⟩
      have h1 := (mem_starts_iff_runBlock ht w i).1 (hw.2 hiS) x hxi
      have h2 := (mem_starts_iff_runBlock ht w₀ i).1 (hw₀S hiS) x hxi
      exact h1.trans h2.symm
    calc
      (Finset.univ.filter (fun w : Fin n → Bool => S ⊆ starts w t)).card
          ≤ (Finset.univ.filter (fun w : Fin n → Bool => ∀ x ∈ A, w x = w₀ x)).card :=
        Finset.card_le_card hsub
      _ = 2 ^ (n - A.card) := card_filter_eq_on A w₀
      _ = 2 ^ (n - S.card * (t + 1)) := by rw [hAcard]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_filter_pair_starts {n t : ℕ} (ht : t < n) {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t ∧ j ∈ starts w t)).card ≤
      2 ^ (n - 2 * (t + 1)) := by
  have hset : Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t ∧ j ∈ starts w t) =
      Finset.univ.filter (fun w : Fin n → Bool => ({i, j} : Finset (Fin n)) ⊆ starts w t) := by
    ext w
    simp [Finset.insert_subset_iff]
  rw [hset]
  have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
  simpa [hcard] using card_filter_subset_starts ht ({i, j} : Finset (Fin n))

private lemma pow_ge_16_mul : ∀ m : ℕ, 7 ≤ m → 16 * m ≤ 2 ^ m
  | 7, _ => by norm_num
  | m + 1, hm => by
      have hm7 : 7 ≤ m ∨ m = 6 := by omega
      rcases hm7 with hm' | rfl
      · have ih := pow_ge_16_mul m hm'
        have h16 : 16 ≤ 2 ^ m := by omega
        calc
          16 * (m + 1) = 16 * m + 16 := by ring
          _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih h16
          _ = 2 ^ (m + 1) := by ring
      · omega

private lemma entropy_term_nonneg {n : ℕ}
    (select : (Fin n → Bool) → Finset (Fin n)) (S : Finset (Fin n)) :
    0 ≤ -(probability select S) * Real.logb 2 (probability select S) := by
  have hp0 : 0 ≤ probability select S := by
    unfold probability
    positivity
  have hp1 : probability select S ≤ 1 := by
    unfold probability
    rw [div_le_one (by positivity)]
    have hcard : (Finset.univ.filter (fun w : Fin n → Bool => select w = S)).card ≤
        (Finset.univ : Finset (Fin n → Bool)).card :=
      Finset.card_le_univ _
    have hpow : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      simp
    exact_mod_cast hcard.trans_eq hpow
  rcases eq_or_lt_of_le hp0 with hpzero | hppos
  · simp [← hpzero]
  · have hlog : Real.logb 2 (probability select S) ≤ 0 :=
      Real.logb_nonpos (by norm_num) hp0 hp1
    nlinarith

private lemma sum_probability_eq_one {n : ℕ}
    (select : (Fin n → Bool) → Finset (Fin n)) :
    ∑ S : Finset (Fin n), probability select S = 1 := by
  simp only [probability, ← Finset.sum_div]
  have hcard_sum :
      ∑ S : Finset (Fin n),
        (Finset.univ.filter (fun w : Fin n → Bool => select w = S)).card = 2 ^ n := by
    rw [← Finset.card_biUnion]
    · have huniv :
          (Finset.univ.biUnion fun S : Finset (Fin n) =>
            Finset.univ.filter (fun w : Fin n → Bool => select w = S)) = Finset.univ := by
        ext w
        simp
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    · intro S _ T _ hST
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwS hwT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwS hwT
      exact hST (hwS.symm.trans hwT)
  rw [← Nat.cast_sum, hcard_sum]
  push_cast
  exact div_self (by positivity)

private lemma upper_bound_part (n k : ℕ) (select : (Fin n → Bool) → Finset (Fin n))
    (hcard : ∀ w, (select w).card = k) :
    entropy select ≤ Real.logb 2 (n.choose k : ℝ) := by
  let F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hFcard : F.card = n.choose k := by
    simp [F]
  have hFne : F.Nonempty := by
    refine ⟨select (fun _ => false), ?_⟩
    simp [F, hcard]
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    rw [← hFcard]
    exact Nat.cast_pos.mpr hFne.card_pos
  have hpzero : ∀ S ∉ F, probability select S = 0 := by
    intro S hSF
    have hScard : S.card ≠ k := by
      simpa [F] using hSF
    have hemp : Finset.univ.filter (fun w : Fin n → Bool => select w = S) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_filter] at hw
      exact hScard (by rw [← hw.2, hcard w])
    simp [probability, hemp]
  have hsumF : ∑ S ∈ F, probability select S = 1 := by
    rw [← sum_probability_eq_one select]
    exact Finset.sum_subset (Finset.subset_univ F) (fun S _ hSF => hpzero S hSF)
  have hentF : entropy select =
      (∑ S ∈ F, -(probability select S) * Real.log (probability select S)) / Real.log 2 := by
    unfold entropy
    have h1 :
        ∑ S : Finset (Fin n), -(probability select S) * Real.logb 2 (probability select S) =
          ∑ S ∈ F, -(probability select S) * Real.logb 2 (probability select S) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ F)
      intro S _ hSF
      simp [hpzero S hSF]
    rw [h1]
    simp only [Real.logb, neg_mul, mul_div_assoc', ← Finset.sum_div]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hentF, Real.logb, div_le_div_iff_of_pos_right hlog2]
  set M : ℝ := (n.choose k : ℝ)
  have hpoint : ∀ S ∈ F,
      -(probability select S) * Real.log (probability select S) -
        probability select S * Real.log M ≤ 1 / M - probability select S := by
    intro S _
    set p : ℝ := probability select S
    have hp0 : 0 ≤ p := by
      dsimp [p]
      unfold probability
      positivity
    rcases eq_or_lt_of_le hp0 with hpz | hpp
    · rw [← hpz]
      simp only [neg_zero, zero_mul, sub_zero]
      positivity
    · have hlog_le : Real.log (1 / (M * p)) ≤ 1 / (M * p) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog_eq : Real.log (1 / (M * p)) = -(Real.log M + Real.log p) := by
        rw [one_div, Real.log_inv, Real.log_mul hchoose_pos.ne' hpp.ne']
      rw [hlog_eq] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hp0
      have hrhs : p * (1 / (M * p) - 1) = 1 / M - p := by
        field_simp [hpp.ne', hchoose_pos.ne']
      have hlhs : p * -(Real.log M + Real.log p) = -p * Real.log p - p * Real.log M := by
        ring
      linarith
  have hsum_le := Finset.sum_le_sum hpoint
  have hrhs_sum : ∑ S ∈ F, (1 / M - probability select S) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hFcard, hsumF]
    have hMne : M ≠ 0 := hchoose_pos.ne'
    field_simp [hMne]
    ring
  have hlhs_sum :
      ∑ S ∈ F, (-(probability select S) * Real.log (probability select S) -
          probability select S * Real.log M) =
        (∑ S ∈ F, -(probability select S) * Real.log (probability select S)) - Real.log M := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumF, one_mul]
  linarith

private lemma lower_bound_for_large_n (n : ℕ) (hn : 1024 ≤ n) :
    0 < count n ∧ ∃ select : (Fin n → Bool) → Finset (Fin n),
      (∀ w, (select w).card = count n) ∧
      (∀ w, count n ≤ (starts w (threshold n)).card →
        select w ⊆ starts w (threshold n)) ∧
      (1 / 4 : ℝ) * (count n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ entropy select := by
  classical
  set m : ℕ := Nat.log 2 n
  set t : ℕ := threshold n
  set k : ℕ := count n
  have hn0 : 0 < n := by omega
  have hm10 : 10 ≤ m := by
    have hpow : 2 ^ 10 ≤ n := by norm_num; exact hn
    exact (Nat.le_log_iff_pow_le (by norm_num) hn0.ne').2 hpow
  have hm_pow : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0.ne'
  have hm_ge16 : 16 * m ≤ n := (pow_ge_16_mul m (by omega)).trans hm_pow
  have hmaxm : max 1 m = m := max_eq_right (by omega)
  have hk_def : k = n / (8 * m) := by
    simp only [k, count, m, hmaxm]
  have hk2 : 2 ≤ k := by
    rw [hk_def]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hk_pos : 0 < k := by omega
  have hk_le_n : k ≤ n := by
    rw [hk_def]
    exact Nat.div_le_self n _
  have hm_pos : 0 < m := by omega
  have ht3 : 3 ≤ t := by
    have hpow : 2 ^ 3 ≤ m := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) hm_pos.ne').2 hpow
  have ht_pow : 2 ^ t ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
  have ht_le_m : t ≤ m := (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans ht_pow
  have ht_lt_n : t < n := by omega
  have h2t_le_n : 2 * (t + 1) ≤ n := by omega
  have htn1 : t + 1 ≤ n := by omega
  have hkt_le_n : k * (t + 1) ≤ n := by
    have ht1_le_8m : t + 1 ≤ 8 * m := by omega
    have hk_mul : k * (8 * m) ≤ n := by
      rw [hk_def]
      exact Nat.div_mul_le_self n (8 * m)
    exact (Nat.mul_le_mul_left k ht1_le_8m).trans hk_mul
  -- S0 = {0, 1, ..., k - 1} in Fin n
  let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hS0_card : S0.card = k := by
    let e : {i : Fin n // i.val < k} ≃ Fin k :=
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun j => ⟨⟨j.val, j.isLt.trans_le hk_le_n⟩, j.isLt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  have hS0_not_sub : ∀ w : Fin n → Bool, ¬ (S0 ⊆ starts w t) := by
    intro w hsub
    have h0 : (⟨0, hn0⟩ : Fin n) ∈ S0 := by
      simp [S0, hk_pos]
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ S0 := by
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hs0 := hsub h0
    have hs1 := hsub h1
    simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and] at hs0 hs1
    have hwf : w ⟨0, hn0⟩ = false := by
      have := hs0.2 0 (by omega)
      simpa [cyclic, Nat.mod_eq_of_lt hn0] using this
    have hwt : w ⟨0, hn0⟩ = true := by
      have hcyc : cyclic (⟨1, by omega⟩ : Fin n) (n - 1) = ⟨0, hn0⟩ := by
        ext
        simp [cyclic]
        have : 1 + (n - 1) = n := by omega
        rw [this, Nat.mod_self]
      rw [← hcyc]
      exact hs1.1
    exact Bool.false_ne_true (hwf.symm.trans hwt)
  let select : (Fin n → Bool) → Finset (Fin n) := fun w =>
    if h : k ≤ (starts w t).card then
      Classical.choose (Finset.exists_subset_card_eq h)
    else
      S0
  refine ⟨hk_pos, select, ?_, ?_, ?_⟩
  · intro w
    by_cases h : k ≤ (starts w t).card
    · simp only [select, dif_pos h]
      exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).2
    · simp only [select, dif_neg h, hS0_card]
  · intro w hw
    simp only [select, dif_pos hw]
    exact (Classical.choose_spec (Finset.exists_subset_card_eq hw)).1
  · -- Prove the entropy lower bound via Chebyshev's inequality
    set p : ℝ := 1 / (2 : ℝ) ^ (t + 1)
    set μ : ℝ := (n : ℝ) * p
    have hp_pos : 0 < p := by positivity
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow_sub1 : (2 : ℝ) ^ (n - (t + 1)) = (2 : ℝ) ^ n * p := by
      have h : (2 : ℝ) ^ (n - (t + 1)) * (2 : ℝ) ^ (t + 1) = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel htn1]
      rw [← h]
      simp [p]
    have hpow_sub2 : (2 : ℝ) ^ (n - 2 * (t + 1)) = (2 : ℝ) ^ n * p ^ 2 := by
      have h : (2 : ℝ) ^ (n - 2 * (t + 1)) * ((2 : ℝ) ^ (t + 1)) ^ 2 = (2 : ℝ) ^ n := by
        rw [← pow_mul, ← pow_add, Nat.mul_comm (t + 1) 2, Nat.sub_add_cancel h2t_le_n]
      rw [← h]
      simp [p]
    let X : (Fin n → Bool) → ℝ := fun w => ((starts w t).card : ℝ)
    have hEX : ∑ w : Fin n → Bool, X w = (2 : ℝ) ^ n * μ := by
      have hX_eq : ∀ w, X w = ∑ i : Fin n, (if i ∈ starts w t then (1 : ℝ) else 0) := by
        intro w
        simp [X]
      simp_rw [hX_eq]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin n,
          (∑ w : Fin n → Bool, (if i ∈ starts w t then (1 : ℝ) else 0)) = (2 : ℝ) ^ n * p := by
        intro i
        have hc := card_filter_mem_starts ht_lt_n i
        simp only [Finset.sum_boole]
        have : ((Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t)).card : ℝ) =
            (2 : ℝ) ^ (n - (t + 1)) := by
          exact_mod_cast hc
        rw [this, hpow_sub1]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [μ]
      ring
    have hEX2 : ∑ w : Fin n → Bool, (X w) ^ 2 ≤ (2 : ℝ) ^ n * (μ + μ ^ 2) := by
      have hX2_eq : ∀ w, (X w) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            (if i ∈ starts w t ∧ j ∈ starts w t then (1 : ℝ) else 0) := by
        intro w
        have hX_eq : X w = ∑ i : Fin n, (if i ∈ starts w t then (1 : ℝ) else 0) := by
          simp [X]
        rw [hX_eq, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : i ∈ starts w t <;> by_cases hj : j ∈ starts w t <;> simp [hi, hj]
      simp_rw [hX2_eq]
      rw [Finset.sum_comm]
      have hcomm :
          (∑ i : Fin n, ∑ w : Fin n → Bool, ∑ j : Fin n,
            (if i ∈ starts w t ∧ j ∈ starts w t then (1 : ℝ) else 0)) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ w : Fin n → Bool,
            (if i ∈ starts w t ∧ j ∈ starts w t then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [hcomm]
      have hterm : ∀ i j : Fin n,
          (∑ w : Fin n → Bool, (if i ∈ starts w t ∧ j ∈ starts w t then (1 : ℝ) else 0)) ≤
            (if i = j then (2 : ℝ) ^ n * p else 0) + (2 : ℝ) ^ n * p ^ 2 := by
        intro i j
        simp only [Finset.sum_boole]
        by_cases hij : i = j
        · subst hij
          have hc := card_filter_mem_starts ht_lt_n i
          have h1 : ((Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t ∧ i ∈ starts w t)).card : ℝ) =
              (2 : ℝ) ^ (n - (t + 1)) := by
            have hfilt : Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t ∧ i ∈ starts w t) =
                Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t) := by
              ext w; simp
            rw [hfilt]
            exact_mod_cast hc
          rw [h1, hpow_sub1]
          simp only [↓reduceIte]
          have hnonneg : 0 ≤ (2 : ℝ) ^ n * p ^ 2 := by positivity
          linarith
        · have hc := card_filter_pair_starts ht_lt_n hij
          have h2 : ((Finset.univ.filter (fun w : Fin n → Bool => i ∈ starts w t ∧ j ∈ starts w t)).card : ℝ) ≤
              (2 : ℝ) ^ (n - 2 * (t + 1)) := by
            exact_mod_cast hc
          rw [hpow_sub2] at h2
          simpa [hij] using h2
      have hsum_le :
          (∑ i : Fin n, ∑ j : Fin n,
            ∑ w : Fin n → Bool, (if i ∈ starts w t ∧ j ∈ starts w t then (1 : ℝ) else 0)) ≤
          ∑ i : Fin n, ∑ j : Fin n,
            ((if i = j then (2 : ℝ) ^ n * p else 0) + (2 : ℝ) ^ n * p ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      refine hsum_le.trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [μ]
      ring
    have hVar : ∑ w : Fin n → Bool, (X w - μ) ^ 2 ≤ (2 : ℝ) ^ n * μ := by
      have hsq : ∀ w, (X w - μ) ^ 2 = (X w) ^ 2 - 2 * μ * X w + μ ^ 2 := fun w => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [hEX]
      linarith
    have hmu8 : 8 ≤ μ := by
      have hpow_le : (2 : ℝ) ^ (t + 1) ≤ 2 * (m : ℝ) := by
        have hnat : 2 ^ (t + 1) ≤ 2 * m := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left 2 ht_pow
        exact_mod_cast hnat
      have hm16 : 16 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_ge16
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      calc
        (8 : ℝ) = (16 * (m : ℝ)) / (2 * (m : ℝ)) := by field_simp [hm_rpos.ne']; norm_num
        _ ≤ (n : ℝ) / (2 * (m : ℝ)) := by exact div_le_div_of_nonneg_right hm16 (by positivity)
        _ ≤ (n : ℝ) / (2 : ℝ) ^ (t + 1) := by exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
        _ = μ := by simp [μ, p, div_eq_mul_inv]
    have hk_le_mu2 : (k : ℝ) ≤ μ / 2 := by
      have hpow_le : (2 : ℝ) ^ (t + 1) ≤ 2 * (m : ℝ) := by
        have hnat : 2 ^ (t + 1) ≤ 2 * m := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left 2 ht_pow
        exact_mod_cast hnat
      have hk_r : (k : ℝ) ≤ (n : ℝ) / (8 * (m : ℝ)) := by
        have hkn : k * (8 * m) ≤ n := by rw [hk_def]; exact Nat.div_mul_le_self n (8 * m)
        have hkn_r : (k : ℝ) * (8 * (m : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hkn
        exact (le_div_iff₀ (by positivity)).2 hkn_r
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      calc
        (k : ℝ) ≤ (n : ℝ) / (8 * (m : ℝ)) := hk_r
        _ = (1 / 4) * ((n : ℝ) / (2 * (m : ℝ))) := by ring
        _ ≤ (1 / 4) * ((n : ℝ) / (2 : ℝ) ^ (t + 1)) := by
          gcongr
        _ = μ / 4 := by simp [μ, p, div_eq_mul_inv]; ring
        _ ≤ μ / 2 := by linarith
    let B : Finset (Fin n → Bool) := Finset.univ.filter (fun w => (starts w t).card < k)
    have hB_le : (B.card : ℝ) ≤ (2 : ℝ) ^ n / 2 := by
      have hpoint : ∀ w ∈ B, (μ / 2) ^ 2 ≤ (X w - μ) ^ 2 := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have hXw : X w < (k : ℝ) := by
          dsimp [X]
          exact_mod_cast hw.2
        have hdiff : μ / 2 ≤ μ - X w := by linarith
        have hsq : (μ / 2) ^ 2 ≤ (X w - μ) ^ 2 := by nlinarith
        exact hsq
      have hsumB : (B.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ w ∈ B, (X w - μ) ^ 2 := by
        have := Finset.sum_le_sum hpoint
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      have hsum_all : ∑ w ∈ B, (X w - μ) ^ 2 ≤ ∑ w : Fin n → Bool, (X w - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ => sq_nonneg _
      have htot : (B.card : ℝ) * (μ / 2) ^ 2 ≤ (2 : ℝ) ^ n * μ :=
        hsumB.trans (hsum_all.trans hVar)
      have hmu_pos : 0 < μ := by linarith
      have hB1 : (B.card : ℝ) * (μ / 4) ≤ (2 : ℝ) ^ n := by nlinarith
      have hB2 : (B.card : ℝ) * 2 ≤ (B.card : ℝ) * (μ / 4) := by nlinarith
      linarith
    have hS0_prob : probability select S0 ≤ 1 / 2 := by
      have hfilt : Finset.univ.filter (fun w : Fin n → Bool => select w = S0) = B := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
        constructor
        · intro hw
          by_contra hge
          have hge' : k ≤ (starts w t).card := not_lt.1 hge
          have hsub : select w ⊆ starts w t := by
            simp only [select, dif_pos hge']
            exact (Classical.choose_spec (Finset.exists_subset_card_eq hge')).1
          rw [hw] at hsub
          exact hS0_not_sub w hsub
        · intro hw
          have hnot : ¬ k ≤ (starts w t).card := not_le.2 hw
          simp only [select, dif_neg hnot]
      rw [probability, hfilt]
      exact (div_le_iff₀ h2n_pos).2 (by linarith)
    have hsum_other : (1 / 2 : ℝ) ≤ ∑ S ∈ Finset.univ.erase S0, probability select S := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun S => probability select S) (Finset.mem_univ S0)
      rw [sum_probability_eq_one select] at hsplit
      linarith
    have hterm_lb : ∀ S ∈ Finset.univ.erase S0,
        probability select S * ((k : ℝ) * ((t : ℝ) + 1)) ≤
          -(probability select S) * Real.logb 2 (probability select S) := by
      intro S hS
      have hSne : S ≠ S0 := (Finset.mem_erase.1 hS).1
      set pS : ℝ := probability select S
      have hpS0 : 0 ≤ pS := by
        dsimp [pS]
        unfold probability
        positivity
      rcases eq_or_lt_of_le hpS0 with hpz | hpp
      · rw [← hpz]; simp
      · have hfilt_sub :
            Finset.univ.filter (fun w : Fin n → Bool => select w = S) ⊆
              Finset.univ.filter (fun w : Fin n → Bool => S ⊆ starts w t) := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hge : k ≤ (starts w t).card
          · rw [← hw.2]
            simp only [select, dif_pos hge]
            exact (Classical.choose_spec (Finset.exists_subset_card_eq hge)).1
          · have : select w = S0 := by simp [select, dif_neg hge]
            exact False.elim (hSne (hw.2.symm.trans this))
        have hScard_k : S.card = k := by
          have hne : (Finset.univ.filter (fun w : Fin n → Bool => select w = S)).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have : pS = 0 := by simp [pS, probability, hemp]
            linarith
          rcases hne with ⟨w, hw⟩
          rw [Finset.mem_filter] at hw
          rw [← hw.2]
          by_cases hge : k ≤ (starts w t).card
          · simp only [select, dif_pos hge]
            exact (Classical.choose_spec (Finset.exists_subset_card_eq hge)).2
          · simp only [select, dif_neg hge, hS0_card]
        have hcard_le :
            (Finset.univ.filter (fun w : Fin n → Bool => select w = S)).card ≤
              2 ^ (n - k * (t + 1)) := by
          calc
            (Finset.univ.filter (fun w : Fin n → Bool => select w = S)).card
                ≤ (Finset.univ.filter (fun w : Fin n → Bool => S ⊆ starts w t)).card :=
              Finset.card_le_card hfilt_sub
            _ ≤ 2 ^ (n - S.card * (t + 1)) := card_filter_subset_starts ht_lt_n S
            _ = 2 ^ (n - k * (t + 1)) := by rw [hScard_k]
        have hpS_le : pS ≤ (2 : ℝ) ^ (n - k * (t + 1)) / (2 : ℝ) ^ n := by
          unfold pS probability
          gcongr
          exact_mod_cast hcard_le
        have hpow_div : (2 : ℝ) ^ (n - k * (t + 1)) / (2 : ℝ) ^ n =
            1 / (2 : ℝ) ^ (k * (t + 1)) := by
          have hmul : (2 : ℝ) ^ (n - k * (t + 1)) * (2 : ℝ) ^ (k * (t + 1)) = (2 : ℝ) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel hkt_le_n]
          field_simp [h2n_pos.ne']
          linarith [hmul]
        rw [hpow_div] at hpS_le
        have hlog_le : Real.logb 2 pS ≤ -((k : ℝ) * ((t : ℝ) + 1)) := by
          have hlog_mono : Real.logb 2 pS ≤ Real.logb 2 (1 / (2 : ℝ) ^ (k * (t + 1))) :=
            Real.logb_le_logb_of_le (by norm_num) hpp hpS_le
          have hlog_rhs : Real.logb 2 (1 / (2 : ℝ) ^ (k * (t + 1))) = -((k : ℝ) * ((t : ℝ) + 1)) := by
            rw [one_div, Real.logb_inv, Real.logb_pow]
            simp
          exact hlog_mono.trans_eq hlog_rhs
        nlinarith
    have hent_ge : (1 / 2 : ℝ) * (k : ℝ) * ((t : ℝ) + 1) ≤ entropy select := by
      have h1 :
          ∑ S ∈ Finset.univ.erase S0, -(probability select S) * Real.logb 2 (probability select S) ≤
            entropy select := by
        unfold entropy
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset S0 Finset.univ)
          fun S _ _ => entropy_term_nonneg select S
      have h2 :
          (∑ S ∈ Finset.univ.erase S0, probability select S) * ((k : ℝ) * ((t : ℝ) + 1)) ≤
            ∑ S ∈ Finset.univ.erase S0,
              -(probability select S) * Real.logb 2 (probability select S) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum hterm_lb
      have h3 : (1 / 2 : ℝ) * ((k : ℝ) * ((t : ℝ) + 1)) ≤
          (∑ S ∈ Finset.univ.erase S0, probability select S) * ((k : ℝ) * ((t : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hsum_other (by positivity)
      linarith
    have hloglog : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ 2 * ((t : ℝ) + 1) := by
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ (2 * m) := by
        have hn_nat : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        have h2m : m + 1 ≤ 2 * m := by omega
        have hn_nat2 : n < 2 ^ (2 * m) :=
          hn_nat.trans_le (Nat.pow_le_pow_right (by norm_num) h2m)
        exact_mod_cast hn_nat2
      have hlogn_lt : Real.logb 2 (n : ℝ) < 2 * (m : ℝ) := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlt_log : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (2 * m)) :=
          Real.log_lt_log (by positivity) hn_lt
        have hlt : Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ (2 * m)) :=
          div_lt_div_of_pos_right hlt_log hlog2
        have hpow : Real.logb 2 ((2 : ℝ) ^ (2 * m)) = 2 * (m : ℝ) := by
          rw [Real.logb_pow]
          simp
        exact hlt.trans_eq hpow
      have hm_lt : (m : ℝ) < (2 : ℝ) ^ (t + 1) := by
        have hm_nat : m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
        exact_mod_cast hm_nat
      have hlogn_lt2 : Real.logb 2 (n : ℝ) < (2 : ℝ) ^ (t + 2) := by
        calc
          Real.logb 2 (n : ℝ) < 2 * (m : ℝ) := hlogn_lt
          _ < 2 * (2 : ℝ) ^ (t + 1) := by linarith
          _ = (2 : ℝ) ^ (t + 2) := by ring
      have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by
        have h1024 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
        exact Real.logb_pos (by norm_num) (by linarith)
      have hll_lt : Real.logb 2 (Real.logb 2 (n : ℝ)) < (t : ℝ) + 2 := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlt_log : Real.log (Real.logb 2 (n : ℝ)) < Real.log ((2 : ℝ) ^ (t + 2)) :=
          Real.log_lt_log hlogn_pos hlogn_lt2
        have hlt : Real.logb 2 (Real.logb 2 (n : ℝ)) < Real.logb 2 ((2 : ℝ) ^ (t + 2)) :=
          div_lt_div_of_pos_right hlt_log hlog2
        have hpow : Real.logb 2 ((2 : ℝ) ^ (t + 2)) = (t : ℝ) + 2 := by
          rw [Real.logb_pow]
          simp
        exact hlt.trans_eq hpow
      have ht_r3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      linarith
    have hk_rnonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_302342.main := by
  refine ⟨⟨1 / 4, by norm_num, ?_⟩, ?_⟩
  · rw [Filter.eventually_atTop]
    exact ⟨1024, lower_bound_for_large_n⟩
  · exact upper_bound_part
