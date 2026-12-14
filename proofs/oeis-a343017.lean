import OMAStatements.S_oeis_a343017
import Mathlib

/-!
# Proof of `oeis-a343017`

Proves that `a(n) = O((37/20)^n)`, where `37/20 = 1.85 < (1 + sqrt(3 + 2*sqrt(5))) / 2`.

Let `S_n = subsetSums (initialSegment n)` and `T_n = (initialSegment n).sum`.
By subset-sum symmetry `x ∈ S_n ↔ T_n - x ∈ S_n`, the `n` missing subset sums in
`(a(n), a(n+1))` reflect to missing subset sums above `T_{n-1}`.
For every `n ≥ 9`, letting `g₁` be the second-largest gap in `(a(n-3), a(n-2))`:
- We always have `a(n) ≤ T_{n-1} - g₁` and `a(n) ≤ T_{n-1} - a(n-3)`.
- If `T_{n-4} ≤ g₁`, then `a(n) ≤ T_{n-1} - T_{n-4} = a(n-1) + a(n-2) + a(n-3)`.
- If `g₁ < T_{n-4}`, then there are `n - 4` gaps in `(a(n-3), T_{n-4}]` plus at least
  `2` reflected gaps in `(T_{n-4}, T_{n-3} - a(n-4)]`, yielding `a(n-2) ≤ T_{n-3} - a(n-4)`,
  and hence `a(n) ≤ a(n-1) + a(n-3) + a(n-4) + 2 * T_{n-5}`.
Both branches are dominated by the tribonacci constant `≈ 1.8393 < 37/20 < establishedBase`.
-/

namespace OMA.P_oeis_a343017

open OMA.S_oeis_a343017

private noncomputable def S (n : ℕ) : Finset ℕ :=
  subsetSums (initialSegment n)

private noncomputable def T (n : ℕ) : ℕ :=
  (initialSegment n).sum

private lemma zero_mem_subsetSums : ∀ l : List ℕ, 0 ∈ subsetSums l
  | [] => by simp [subsetSums]
  | x :: xs => Finset.mem_union_left _ (zero_mem_subsetSums xs)

private lemma subsetSums_append_singleton (l : List ℕ) (x : ℕ) :
    subsetSums (l ++ [x]) = subsetSums l ∪ (subsetSums l).image (x + ·) := by
  induction l with
  | nil =>
    simp [subsetSums]
  | cons y ys ih =>
    simp only [List.cons_append, subsetSums, ih]
    ext z
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((hz | ⟨t, ht, rfl⟩) | ⟨u, hu | ⟨t, ht, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl hz)
      · exact Or.inr ⟨t, Or.inl ht, rfl⟩
      · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
      · exact Or.inr ⟨y + t, Or.inr ⟨t, ht, rfl⟩, by omega⟩
    · rintro ((hz | ⟨u, hu, rfl⟩) | ⟨v, hv | ⟨t, ht, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl hz)
      · exact Or.inr ⟨u, Or.inl hu, rfl⟩
      · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
      · exact Or.inr ⟨x + t, Or.inr ⟨t, ht, rfl⟩, by omega⟩

private lemma le_sum_of_mem_subsetSums : ∀ {l : List ℕ} {s : ℕ}, s ∈ subsetSums l → s ≤ l.sum
  | [], s, hs => by
    simp only [subsetSums, Finset.mem_singleton] at hs
    simp [hs]
  | x :: xs, s, hs => by
    simp only [subsetSums, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with h | ⟨t, ht, rfl⟩
    · have := le_sum_of_mem_subsetSums h
      simp only [List.sum_cons]
      omega
    · have := le_sum_of_mem_subsetSums ht
      simp only [List.sum_cons]
      omega

private lemma sub_mem_subsetSums_of_mem :
    ∀ {l : List ℕ} {s : ℕ}, s ∈ subsetSums l → (l.sum - s) ∈ subsetSums l
  | [], s, hs => by
    simp only [subsetSums, Finset.mem_singleton] at hs
    simp [subsetSums, hs]
  | x :: xs, s, hs => by
    simp only [subsetSums, Finset.mem_union, Finset.mem_image] at hs
    simp only [List.sum_cons, subsetSums, Finset.mem_union, Finset.mem_image]
    rcases hs with h | ⟨t, ht, rfl⟩
    · have hle := le_sum_of_mem_subsetSums h
      right
      refine ⟨xs.sum - s, sub_mem_subsetSums_of_mem h, ?_⟩
      omega
    · have hle := le_sum_of_mem_subsetSums ht
      left
      have heq : x + xs.sum - (x + t) = xs.sum - t := by omega
      rw [heq]
      exact sub_mem_subsetSums_of_mem ht

private lemma sub_mem_subsetSums_iff {l : List ℕ} {s : ℕ} (hs : s ≤ l.sum) :
    (l.sum - s) ∈ subsetSums l ↔ s ∈ subsetSums l := by
  constructor
  · intro h
    have h2 := sub_mem_subsetSums_of_mem h
    have heq : l.sum - (l.sum - s) = s := by omega
    rwa [heq] at h2
  · exact sub_mem_subsetSums_of_mem

private lemma length_initialSegment : ∀ n : ℕ, (initialSegment n).length = n
  | 0 => rfl
  | n + 1 => by simp [initialSegment, length_initialSegment n]

private lemma a_zero : a 0 = 0 := rfl

private lemma a_succ (n : ℕ) : a (n + 1) = nextTerm (initialSegment n) := by
  simp [a, initialSegment]

private lemma S_zero : S 0 = {0} := rfl

private lemma S_succ (n : ℕ) : S (n + 1) = S n ∪ (S n).image (a (n + 1) + ·) := by
  simp [S, initialSegment, subsetSums_append_singleton, a_succ]

private lemma T_zero : T 0 = 0 := rfl

private lemma T_succ (n : ℕ) : T (n + 1) = T n + a (n + 1) := by
  simp [T, initialSegment, a_succ]

private lemma getLastD_le_sum : ∀ l : List ℕ, l.getLastD 0 ≤ l.sum
  | [] => by simp
  | [x] => by simp
  | x :: y :: zs => by
    have ih := getLastD_le_sum (y :: zs)
    simp only [List.getLastD, List.getLast_cons (List.cons_ne_nil y zs), List.sum_cons] at ih ⊢
    omega

private lemma a_le_T (n : ℕ) : a n ≤ T n :=
  getLastD_le_sum (initialSegment n)

private lemma eligible_infinite (l : List ℕ) : (Set.ofPred (eligible l)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun m => ?_
  refine ⟨max m l.sum + 1, ?_, by omega⟩
  refine ⟨?_, ?_⟩
  · have := getLastD_le_sum l
    omega
  · intro hmem
    have := le_sum_of_mem_subsetSums hmem
    omega

private lemma eligible_a_succ (n : ℕ) : eligible (initialSegment n) (a (n + 1)) := by
  rw [a_succ, nextTerm]
  exact Nat.nth_mem_of_infinite (eligible_infinite (initialSegment n)) _

private lemma a_lt_a_succ (n : ℕ) : a n < a (n + 1) :=
  (eligible_a_succ n).1

private lemma a_strictMono : StrictMono a :=
  strictMono_nat_of_lt_succ a_lt_a_succ

private lemma mem_S_succ_iff_of_lt {n m : ℕ} (hm : m < a (n + 1)) :
    m ∈ S (n + 1) ↔ m ∈ S n := by
  rw [S_succ, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨t, _, ht⟩)
    · exact h
    · omega
  · exact Or.inl

private lemma mem_S_iff_of_lt_a_succ {k n m : ℕ} (hkn : n ≤ k) (hm : m < a (n + 1)) :
    m ∈ S k ↔ m ∈ S n := by
  induction k with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ k ih =>
    by_cases h : n ≤ k
    · have hlt : m < a (k + 1) := lt_of_lt_of_le hm (a_strictMono.monotone (by omega))
      rw [mem_S_succ_iff_of_lt hlt, ih h]
    · have hnk : n = k + 1 := by omega
      subst hnk
      rfl

private noncomputable def gapInterval (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (a n) (a (n + 1))).filter (· ∉ S n)

private lemma mem_gapInterval_iff {n m : ℕ} :
    m ∈ gapInterval n ↔ eligible (initialSegment n) m ∧ m < a (n + 1) := by
  rw [gapInterval, Finset.mem_filter, Finset.mem_Ioo]
  simp only [eligible, a, S]
  tauto

private lemma card_gapInterval (n : ℕ) : (gapInterval n).card = n := by
  classical
  have hinf := eligible_infinite (initialSegment n)
  have hcount : Nat.count (eligible (initialSegment n)) (a (n + 1)) = n := by
    rw [a_succ, nextTerm, length_initialSegment]
    exact Nat.count_nth_of_infinite hinf n
  rw [Nat.count_eq_card_filter_range] at hcount
  have heq : gapInterval n = (Finset.range (a (n + 1))).filter (eligible (initialSegment n)) := by
    ext m
    rw [mem_gapInterval_iff, Finset.mem_filter, Finset.mem_range]
    tauto
  rw [heq, hcount]

private lemma a_succ_le_of_card_le {n B : ℕ} {F : Finset ℕ}
    (hcard : n + 1 ≤ F.card)
    (hmem : ∀ y ∈ F, a n < y ∧ y ≤ B ∧ y ∉ S n) :
    a (n + 1) ≤ B := by
  by_contra hlt
  push Not at hlt
  have hsub : F ⊆ gapInterval n := by
    intro y hy
    rcases hmem y hy with ⟨h1, h2, h3⟩
    simp only [gapInterval, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨h1, lt_of_le_of_lt h2 hlt⟩, h3⟩
  have hle := Finset.card_le_card hsub
  rw [card_gapInterval] at hle
  omega

-- Base-case computation of a(1)..a(6)
private instance decidableEligible (l : List ℕ) : DecidablePred (eligible l) := by
  intro m
  unfold eligible
  infer_instance

private lemma nextTerm_eq {l : List ℕ} {v : ℕ}
    (hv : eligible l v)
    (hcnt : ((Finset.range v).filter (eligible l)).card = l.length) :
    nextTerm l = v := by
  rw [nextTerm, ← hcnt, ← Nat.count_eq_card_filter_range]
  exact Nat.nth_count hv

private lemma seg1 : initialSegment 1 = [1] := by
  rw [initialSegment]
  have h : nextTerm [] = 1 := nextTerm_eq (by decide) (by decide)
  simp [initialSegment, h]

private lemma seg2 : initialSegment 2 = [1, 3] := by
  rw [initialSegment, seg1]
  have h : nextTerm [1] = 3 := nextTerm_eq (by decide) (by decide)
  simp [h]

private lemma seg3 : initialSegment 3 = [1, 3, 7] := by
  rw [initialSegment, seg2]
  have h : nextTerm [1, 3] = 7 := nextTerm_eq (by decide) (by decide)
  simp [h]

private lemma seg4 : initialSegment 4 = [1, 3, 7, 14] := by
  rw [initialSegment, seg3]
  have h : nextTerm [1, 3, 7] = 14 := nextTerm_eq (by decide) (by decide)
  simp [h]

private lemma seg5 : initialSegment 5 = [1, 3, 7, 14, 26] := by
  rw [initialSegment, seg4]
  have h : nextTerm [1, 3, 7, 14] = 26 := nextTerm_eq (by decide) (by decide)
  simp [h]

private lemma seg6 : initialSegment 6 = [1, 3, 7, 14, 26, 39] := by
  rw [initialSegment, seg5]
  have h : nextTerm [1, 3, 7, 14, 26] = 39 := nextTerm_eq (by decide) (by decide)
  simp [h]

private lemma a6_le_T5 : a 6 ≤ T 5 := by
  simp [a, T, seg6, seg5]

-- Reflection of gaps in S_n
private lemma reflect_not_mem_S {n g : ℕ} (hg : g ≤ T n) (hnot : g ∉ S n) :
    (T n - g) ∉ S n := by
  intro hmem
  exact hnot ((sub_mem_subsetSums_iff hg).mp hmem)

-- Maas's bound: if a n ≤ T (n - 1) and n ≥ 4, then a (n + 1) ≤ T n - a (n - 2)
private lemma a_succ_le_T_sub_a {n : ℕ} (hn : 4 ≤ n) (hle : a n ≤ T (n - 1)) :
    a (n + 1) ≤ T n - a (n - 2) := by
  classical
  let G : Finset ℕ := gapInterval (n - 2) ∪ gapInterval (n - 1)
  have hdisj : Disjoint (gapInterval (n - 2)) (gapInterval (n - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [gapInterval, Finset.mem_filter, Finset.mem_Ioo] at hx1 hx2
    have h1 : n - 2 + 1 = n - 1 := by omega
    rw [h1] at hx1
    omega
  have hGcard : G.card = 2 * n - 3 := by
    rw [Finset.card_union_of_disjoint hdisj, card_gapInterval, card_gapInterval]
    omega
  have hGprops : ∀ g ∈ G, a (n - 2) < g ∧ g < a n ∧ g ∉ S n := by
    intro g hg
    rcases Finset.mem_union.mp hg with h1 | h2
    · simp only [gapInterval, Finset.mem_filter, Finset.mem_Ioo] at h1
      have hidx : n - 2 + 1 = n - 1 := by omega
      have hlt1 : g < a (n - 1) := by rw [← hidx]; exact h1.1.2
      have hlt2 : g < a n := lt_trans hlt1 (a_strictMono (by omega))
      have hnot : g ∉ S n := by
        intro hmem
        exact h1.2 ((mem_S_iff_of_lt_a_succ (k := n) (n := n - 2) (by omega) h1.1.2).mp hmem)
      exact ⟨h1.1.1, hlt2, hnot⟩
    · simp only [gapInterval, Finset.mem_filter, Finset.mem_Ioo] at h2
      have hidx : n - 1 + 1 = n := by omega
      have hlt2 : g < a n := by rw [← hidx]; exact h2.1.2
      have hgt1 : a (n - 2) < g := lt_trans (a_strictMono (by omega)) h2.1.1
      have hnot : g ∉ S n := by
        intro hmem
        exact h2.2 ((mem_S_iff_of_lt_a_succ (k := n) (n := n - 1) (by omega) h2.1.2).mp hmem)
      exact ⟨hgt1, hlt2, hnot⟩
  let F : Finset ℕ := G.image (fun g => T n - g)
  have hinj : Set.InjOn (fun g => T n - g) (G : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hxlt := (hGprops x hx).2.1
    have hylt := (hGprops y hy).2.1
    have haT := a_le_T n
    omega
  have hFcard : n + 1 ≤ F.card := by
    rw [Finset.card_image_of_injOn hinj, hGcard]
    omega
  have hTn : T n = T (n - 1) + a n := by
    have hidx : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hidx, T_succ]
    rw [← hidx]
  refine a_succ_le_of_card_le hFcard fun y hy => ?_
  rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
  rcases hGprops g hg with ⟨hgt, hlt, hnot⟩
  have hgle : g ≤ T n := le_trans (le_of_lt hlt) (a_le_T n)
  refine ⟨by omega, by omega, reflect_not_mem_S hgle hnot⟩

private lemma a_le_T_pred : ∀ m : ℕ, 6 ≤ m → a m ≤ T (m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 5
    · subst hk
      exact a6_le_T5
    · have hk6 : 6 ≤ k := by omega
      have hprev := ih hk6
      have hbd := a_succ_le_T_sub_a (by omega) hprev
      simpa using le_trans hbd (Nat.sub_le _ _)

private lemma a_le_T_pred_sub_a3 {m : ℕ} (hm : 7 ≤ m) :
    a m ≤ T (m - 1) - a (m - 3) := by
  have hm1 : m = (m - 1) + 1 := by omega
  have h := a_succ_le_T_sub_a (n := m - 1) (by omega) (a_le_T_pred (m - 1) (by omega))
  have h2 : m - 1 - 2 = m - 3 := by omega
  rwa [← hm1, h2] at h

-- Two-case recurrence for n ≥ 9
private lemma a_two_cases {n : ℕ} (hn : 9 ≤ n) :
    a n ≤ a (n - 1) + a (n - 2) + a (n - 3) ∨
      a n ≤ a (n - 1) + a (n - 3) + a (n - 4) + 2 * T (n - 5) := by
  classical
  let E : Finset ℕ := gapInterval (n - 3)
  have hEcard : E.card = n - 3 := card_gapInterval (n - 3)
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  let g2 : ℕ := E.max' hEne
  have hg2E : g2 ∈ E := Finset.max'_mem E hEne
  let E' : Finset ℕ := E.erase g2
  have hE'card : E'.card = n - 4 := by
    rw [Finset.card_erase_of_mem hg2E, hEcard]
    omega
  have hE'ne : E'.Nonempty := Finset.card_pos.mp (by omega)
  let g1 : ℕ := E'.max' hE'ne
  have hg1E' : g1 ∈ E' := Finset.max'_mem E' hE'ne
  have hg1E : g1 ∈ E := Finset.mem_of_mem_erase hg1E'
  have hg1_ne_g2 : g1 ≠ g2 := (Finset.mem_erase.mp hg1E').1
  have hg1_lt_g2 : g1 < g2 := lt_of_le_of_ne (Finset.le_max' E g1 hg1E) hg1_ne_g2
  -- First establish a n ≤ T (n - 1) - g1
  have han_le : a n ≤ T (n - 1) - g1 := by
    let P : Finset ℕ := {g1, g2} ∪ gapInterval (n - 2)
    have hg1_props : a (n - 3) < g1 ∧ g1 < a (n - 2) ∧ g1 ∉ S (n - 3) := by
      have h := hg1E
      simp only [E, gapInterval, Finset.mem_filter, Finset.mem_Ioo] at h
      have hidx : n - 3 + 1 = n - 2 := by omega
      rw [hidx] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    have hg2_props : a (n - 3) < g2 ∧ g2 < a (n - 2) ∧ g2 ∉ S (n - 3) := by
      have h := hg2E
      simp only [E, gapInterval, Finset.mem_filter, Finset.mem_Ioo] at h
      have hidx : n - 3 + 1 = n - 2 := by omega
      rw [hidx] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    have hdisj : Disjoint ({g1, g2} : Finset ℕ) (gapInterval (n - 2)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [gapInterval, Finset.mem_filter, Finset.mem_Ioo] at hx2
      rcases hx1 with rfl | rfl <;> omega
    have hPcard : P.card = n := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hg1_ne_g2, card_gapInterval]
      omega
    have hPprops : ∀ g ∈ P, g1 ≤ g ∧ g < a (n - 1) ∧ g ∉ S (n - 1) := by
      intro g hg
      rcases Finset.mem_union.mp hg with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl
        · have hlt : g1 < a (n - 1) := lt_trans hg1_props.2.1 (a_strictMono (by omega))
          have hnot : g1 ∉ S (n - 1) := by
            intro hmem
            have hidx : n - 3 + 1 = n - 2 := by omega
            have hg1lt : g1 < a (n - 3 + 1) := by rw [hidx]; exact hg1_props.2.1
            exact hg1_props.2.2
              ((mem_S_iff_of_lt_a_succ (k := n - 1) (n := n - 3) (by omega) hg1lt).mp hmem)
          exact ⟨le_rfl, hlt, hnot⟩
        · have hlt : g2 < a (n - 1) := lt_trans hg2_props.2.1 (a_strictMono (by omega))
          have hnot : g2 ∉ S (n - 1) := by
            intro hmem
            have hidx : n - 3 + 1 = n - 2 := by omega
            have hg2lt : g2 < a (n - 3 + 1) := by rw [hidx]; exact hg2_props.2.1
            exact hg2_props.2.2
              ((mem_S_iff_of_lt_a_succ (k := n - 1) (n := n - 3) (by omega) hg2lt).mp hmem)
          exact ⟨le_of_lt hg1_lt_g2, hlt, hnot⟩
      · simp only [gapInterval, Finset.mem_filter, Finset.mem_Ioo] at h2
        have hidx : n - 2 + 1 = n - 1 := by omega
        have hlt : g < a (n - 1) := by rw [← hidx]; exact h2.1.2
        have hnot : g ∉ S (n - 1) := by
          intro hmem
          exact h2.2 ((mem_S_iff_of_lt_a_succ (k := n - 1) (n := n - 2) (by omega) h2.1.2).mp hmem)
        exact ⟨le_of_lt (lt_trans hg1_props.2.1 h2.1.1), hlt, hnot⟩
    let F : Finset ℕ := P.image (fun g => T (n - 1) - g)
    have hinj : Set.InjOn (fun g => T (n - 1) - g) (P : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxlt := (hPprops x hx).2.1
      have hylt := (hPprops y hy).2.1
      have haT := a_le_T (n - 1)
      omega
    have hFcard : (n - 1) + 1 ≤ F.card := by
      rw [Finset.card_image_of_injOn hinj, hPcard]
      omega
    have hTn1 : T (n - 1) = T (n - 2) + a (n - 1) := by
      have hidx : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [hidx, T_succ]
      rw [← hidx]
    have ha_le : a (n - 1) ≤ T (n - 2) := a_le_T_pred (n - 1) (by omega)
    have hres := a_succ_le_of_card_le (n := n - 1) (B := T (n - 1) - g1) hFcard fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
      rcases hPprops g hg with ⟨hge, hlt, hnot⟩
      have hgle : g ≤ T (n - 1) := le_trans (le_of_lt hlt) (a_le_T (n - 1))
      exact ⟨by omega, by omega, reflect_not_mem_S hgle hnot⟩
    have hidx : (n - 1) + 1 = n := by omega
    rwa [hidx] at hres
  -- Unroll T identities
  have hT_step : ∀ k : ℕ, 1 ≤ k → T k = T (k - 1) + a k := by
    intro k hk
    have hidx : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hidx, T_succ]
    rw [← hidx]
  have hT1 : T (n - 1) = T (n - 2) + a (n - 1) := hT_step (n - 1) (by omega)
  have hT2 : T (n - 2) = T (n - 3) + a (n - 2) := hT_step (n - 2) (by omega)
  have hT3 : T (n - 3) = T (n - 4) + a (n - 3) := hT_step (n - 3) (by omega)
  have hT4 : T (n - 4) = T (n - 5) + a (n - 4) := hT_step (n - 4) (by omega)
  -- Split on T (n - 4) ≤ g1 vs g1 < T (n - 4)
  by_cases hcase : T (n - 4) ≤ g1
  · left
    omega
  · right
    push Not at hcase
    -- Show a (n - 2) ≤ T (n - 3) - a (n - 4)
    let H : Finset ℕ := gapInterval (n - 4)
    have hHcard : H.card = n - 4 := card_gapInterval (n - 4)
    have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
    let h2 : ℕ := H.max' hHne
    have hh2H : h2 ∈ H := Finset.max'_mem H hHne
    let H' : Finset ℕ := H.erase h2
    have hH'ne : H'.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hh2H, hHcard]
      omega
    let h1 : ℕ := H'.max' hH'ne
    have hh1H' : h1 ∈ H' := Finset.max'_mem H' hH'ne
    have hh1H : h1 ∈ H := Finset.mem_of_mem_erase hh1H'
    have hh1_ne_h2 : h1 ≠ h2 := (Finset.mem_erase.mp hh1H').1
    have hHprops : ∀ x ∈ H, a (n - 4) < x ∧ x < a (n - 3) ∧ x ∉ S (n - 3) := by
      intro x hx
      simp only [H, gapInterval, Finset.mem_filter, Finset.mem_Ioo] at hx
      have hidx : n - 4 + 1 = n - 3 := by omega
      have hlt : x < a (n - 3) := by rw [← hidx]; exact hx.1.2
      have hnot : x ∉ S (n - 3) := by
        intro hmem
        exact hx.2 ((mem_S_iff_of_lt_a_succ (k := n - 3) (n := n - 4) (by omega) hx.1.2).mp hmem)
      exact ⟨hx.1.1, hlt, hnot⟩
    have hh1p := hHprops h1 hh1H
    have hh2p := hHprops h2 hh2H
    have ha3_le_T4 : a (n - 3) ≤ T (n - 4) := a_le_T_pred (n - 3) (by omega)
    let y1 : ℕ := T (n - 3) - h1
    let y2 : ℕ := T (n - 3) - h2
    have hy1_ne_y2 : y1 ≠ y2 := by
      have haT := a_le_T (n - 3)
      omega
    have hdisj2 : Disjoint E' ({y1, y2} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxle : x ≤ g1 := Finset.le_max' E' x hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl <;> omega
    let Q : Finset ℕ := E' ∪ {y1, y2}
    have hQcard : (n - 3) + 1 ≤ Q.card := by
      rw [Finset.card_union_of_disjoint hdisj2, hE'card, Finset.card_pair hy1_ne_y2]
      omega
    have ha2_le : a (n - 2) ≤ T (n - 3) - a (n - 4) := by
      have hres := a_succ_le_of_card_le (n := n - 3) (B := T (n - 3) - a (n - 4)) hQcard fun y hy => by
        rcases Finset.mem_union.mp hy with h1' | h2'
        · have hyE : y ∈ E := Finset.mem_of_mem_erase h1'
          have hyle : y ≤ g1 := Finset.le_max' E' y h1'
          simp only [E, gapInterval, Finset.mem_filter, Finset.mem_Ioo] at hyE
          refine ⟨hyE.1.1, ?_, hyE.2⟩
          have ha4_lt : a (n - 4) < a (n - 3) := a_strictMono (by omega)
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2'
          rcases h2' with rfl | rfl
          · have hle1 : h1 ≤ T (n - 3) := le_trans (le_of_lt hh1p.2.1) (a_le_T (n - 3))
            exact ⟨by omega, by omega, reflect_not_mem_S hle1 hh1p.2.2⟩
          · have hle2 : h2 ≤ T (n - 3) := le_trans (le_of_lt hh2p.2.1) (a_le_T (n - 3))
            exact ⟨by omega, by omega, reflect_not_mem_S hle2 hh2p.2.2⟩
      have hidx : (n - 3) + 1 = n - 2 := by omega
      rwa [hidx] at hres
    have hmaas : a n ≤ T (n - 1) - a (n - 3) := a_le_T_pred_sub_a3 (by omega)
    omega

-- Real geometric sum bound for T k
private lemma T_eq_sum : ∀ n : ℕ, (T n : ℝ) = ∑ i ∈ Finset.range n, (a (i + 1) : ℝ)
  | 0 => by simp [T_zero]
  | n + 1 => by
    rw [T_succ, Nat.cast_add, T_eq_sum n, Finset.sum_range_succ]

private lemma sum_geom_le {r : ℝ} (hr : 1 < r) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ (i + 1) ≤ r ^ (n + 1) / (r - 1) := by
  have h1 : ∑ i ∈ Finset.range n, r ^ (i + 1) = r * ∑ i ∈ Finset.range n, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, geom_sum_eq (ne_of_gt hr)]
  have hpos : 0 < r - 1 := by linarith
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]
  have : r * (r ^ n - 1) = r ^ (n + 1) - r := by ring
  linarith

-- Main exponential bound with r = 37/20
private lemma a_le_C_mul_pow :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (a n : ℝ) ≤ C * ((37 / 20 : ℝ) ^ n) := by
  let r : ℝ := 37 / 20
  have hr1 : 1 < r := by norm_num [r]
  have hr0 : 0 < r := by linarith
  let M : ℝ := (Finset.range 9).sup' ⟨0, by simp⟩ fun k => (a k : ℝ) / (r ^ k)
  have hM0 : 0 ≤ M := by
    have h0 : (0 : ℕ) ∈ Finset.range 9 := by simp
    have hle := Finset.le_sup' (fun k => (a k : ℝ) / (r ^ k)) h0
    simp only [a_zero, Nat.cast_zero, zero_div] at hle
    exact hle
  let C : ℝ := M + 1
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 9
    · have hmem : n ∈ Finset.range 9 := Finset.mem_range.mpr hn
      have hle : (a n : ℝ) / (r ^ n) ≤ M :=
        Finset.le_sup' (fun k => (a k : ℝ) / (r ^ k)) hmem
      have hleC : (a n : ℝ) / (r ^ n) ≤ C := by linarith
      have hpow : 0 < r ^ n := pow_pos hr0 n
      exact (div_le_iff₀ hpow).mp hleC
    · push Not at hn
      have hT5 : (T (n - 5) : ℝ) ≤ C * (r ^ (n - 4) / (r - 1)) := by
        rw [T_eq_sum]
        have hstep : ∑ i ∈ Finset.range (n - 5), (a (i + 1) : ℝ) ≤
            ∑ i ∈ Finset.range (n - 5), C * r ^ (i + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          exact ih (i + 1) (by omega)
        calc ∑ i ∈ Finset.range (n - 5), (a (i + 1) : ℝ)
            ≤ ∑ i ∈ Finset.range (n - 5), C * r ^ (i + 1) := hstep
          _ = C * ∑ i ∈ Finset.range (n - 5), r ^ (i + 1) := by rw [← Finset.mul_sum]
          _ ≤ C * (r ^ (n - 5 + 1) / (r - 1)) := by
              exact mul_le_mul_of_nonneg_left (sum_geom_le hr1 (n - 5)) (le_of_lt hC0)
          _ = C * (r ^ (n - 4) / (r - 1)) := by
              have hidx : n - 5 + 1 = n - 4 := by omega
              rw [hidx]
      have h1 : (a (n - 1) : ℝ) ≤ C * r ^ (n - 1) := ih (n - 1) (by omega)
      have h2 : (a (n - 2) : ℝ) ≤ C * r ^ (n - 2) := ih (n - 2) (by omega)
      have h3 : (a (n - 3) : ℝ) ≤ C * r ^ (n - 3) := ih (n - 3) (by omega)
      have h4 : (a (n - 4) : ℝ) ≤ C * r ^ (n - 4) := ih (n - 4) (by omega)
      rcases a_two_cases hn with hc1 | hc2
      · have hcast : (a n : ℝ) ≤ (a (n - 1) : ℝ) + (a (n - 2) : ℝ) + (a (n - 3) : ℝ) := by
          exact_mod_cast hc1
        have hpow_eq : r ^ (n - 1) = r ^ (n - 3) * r ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hpow_eq2 : r ^ (n - 2) = r ^ (n - 3) * r := by
          rw [← pow_succ]; congr 1; omega
        have hpow_eq0 : r ^ n = r ^ (n - 3) * r ^ 3 := by
          rw [← pow_add]; congr 1; omega
        have hpoly : r ^ 2 + r + 1 ≤ r ^ 3 := by norm_num [r]
        have hfac : 0 ≤ C * r ^ (n - 3) := mul_nonneg (le_of_lt hC0) (pow_nonneg (le_of_lt hr0) _)
        calc (a n : ℝ)
            ≤ C * r ^ (n - 1) + C * r ^ (n - 2) + C * r ^ (n - 3) := by linarith
          _ = C * r ^ (n - 3) * (r ^ 2 + r + 1) := by rw [hpow_eq, hpow_eq2]; ring
          _ ≤ C * r ^ (n - 3) * r ^ 3 := mul_le_mul_of_nonneg_left hpoly hfac
          _ = C * r ^ n := by rw [hpow_eq0]; ring
      · have hcast : (a n : ℝ) ≤
            (a (n - 1) : ℝ) + (a (n - 3) : ℝ) + (a (n - 4) : ℝ) + 2 * (T (n - 5) : ℝ) := by
          exact_mod_cast hc2
        have hpow_eq1 : r ^ (n - 1) = r ^ (n - 4) * r ^ 3 := by
          rw [← pow_add]; congr 1; omega
        have hpow_eq3 : r ^ (n - 3) = r ^ (n - 4) * r := by
          rw [← pow_succ]; congr 1; omega
        have hpow_eq0 : r ^ n = r ^ (n - 4) * r ^ 4 := by
          rw [← pow_add]; congr 1; omega
        have hpoly : r ^ 3 + r + 1 + 2 / (r - 1) ≤ r ^ 4 := by norm_num [r]
        have hfac : 0 ≤ C * r ^ (n - 4) := mul_nonneg (le_of_lt hC0) (pow_nonneg (le_of_lt hr0) _)
        calc (a n : ℝ)
            ≤ C * r ^ (n - 1) + C * r ^ (n - 3) + C * r ^ (n - 4) +
                2 * (C * (r ^ (n - 4) / (r - 1))) := by linarith
          _ = C * r ^ (n - 4) * (r ^ 3 + r + 1 + 2 / (r - 1)) := by
              rw [hpow_eq1, hpow_eq3]; ring
          _ ≤ C * r ^ (n - 4) * r ^ 4 := mul_le_mul_of_nonneg_left hpoly hfac
          _ = C * r ^ n := by rw [hpow_eq0]; ring

private lemma ratio_lt_establishedBase : (37 / 20 : ℝ) < establishedBase := by
  unfold establishedBase
  have hsqrt5 : (429 / 200 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2 : (27 / 10 : ℝ) < Real.sqrt (3 + 2 * Real.sqrt 5) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

private theorem proof_main : type_of% @OMA.S_oeis_a343017.main := by
  refine ⟨37 / 20, by norm_num, ratio_lt_establishedBase, ?_⟩
  rcases a_le_C_mul_pow with ⟨C, hC0, hbound⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
  exact hbound n

end OMA.P_oeis_a343017

theorem OMA.solution : type_of% @OMA.S_oeis_a343017.main :=
  OMA.P_oeis_a343017.proof_main
