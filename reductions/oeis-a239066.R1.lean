import OMAStatements.S_oeis_a239066
import Mathlib

/-!
# A239066: certify the exact degree-five minimum and the listed witnesses

Source: https://oeis.org/A239066 and its b-file.
For degree five, enumerate all nondecreasing six-tuples in [1,16],
partition them by first power sum, and sort compact integral fingerprints
of the remaining four power sums. Each finite fingerprint list is strictly
increasing in its sorted order. Equal powers would give identical
fingerprints, so distinct multisets with maximum at most 16 are impossible.
The other four degrees have explicit witnesses, leaving their lower bounds.
-/

namespace OMA.R_oeis_a239066_R1

open OMA.S_oeis_a239066

/-- Nondecreasing lists with entries between lo and 16 and a prescribed sum. -/
private def candidates : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, s => if s = 0 then [[]] else []
  | k+1, lo, s => (List.range' lo (17-lo)).flatMap fun x =>
    if x * (k+1) ≤ s ∧ s ≤ x + 16*k then
      (candidates k x (s-x)).map (x :: ·) else []

private theorem sum_lower {l : List ℕ} {a : ℕ} (h : ∀ x ∈ l, a ≤ x) :
    a * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hax := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]
    rw [Nat.mul_add, mul_one]
    omega

private theorem sum_upper {l : List ℕ} (h : ∀ x ∈ l, x ≤ 16) :
    l.sum ≤ 16 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hax := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]
    rw [Nat.mul_add, mul_one]
    omega

theorem mem_candidates {l : List ℕ} (lo : ℕ) (hsort : l.Pairwise (· ≤ ·))
    (h : ∀ x ∈ l, lo ≤ x ∧ x ≤ 16) : l ∈ candidates l.length lo l.sum := by
  induction l generalizing lo with
  | nil => simp [candidates]
  | cons x l ih =>
    obtain ⟨hxl, hsort'⟩ := List.pairwise_cons.mp hsort
    have hx := h x (by simp)
    have hu : ∀ y ∈ l, y ≤ 16 := fun y hy => (h y (by simp [hy])).2
    have hl := sum_lower (l := x::l) (a := x) (by intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exact le_rfl; exact hxl y hy)
    have hs := sum_upper hu
    have hmem := ih x hsort' (fun y hy => ⟨hxl y hy, hu y hy⟩)
    simp only [List.length_cons, List.sum_cons, candidates, List.mem_flatMap]
    refine ⟨x, List.mem_range'.2 ⟨x-lo, by omega, by omega⟩, ?_⟩
    rw [if_pos ⟨hl, by omega⟩]
    exact List.mem_map.2 ⟨l, by simpa using hmem, rfl⟩

/-- Pack moments two through five to compare them with one integer comparison. -/
private def tag (l : List ℕ) : ℕ :=
  113 * (l.map (· ^ 2)).sum + 211 * (l.map (· ^ 3)).sum +
    313 * (l.map (· ^ 4)).sum + 911 * (l.map (· ^ 5)).sum

private def distinct : List ℕ → Bool
  | [] => true
  | [_] => true
  | a::b::rest => a.blt b && distinct (b::rest)

theorem distinct_chain {l : List ℕ} (h : distinct l = true) :
    l.IsChain (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [distinct, Bool.and_eq_true, Nat.blt_eq] at h
      exact List.isChain_cons_cons.2 ⟨h.1, ih h.2⟩

private def mergeTags : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | fuel+1, a::l, b::r =>
    if a.ble b then a :: mergeTags fuel l (b::r)
    else b :: mergeTags fuel (a::l) r

theorem mergeTags_perm (fuel : ℕ) (l r : List ℕ) :
    List.Perm (mergeTags fuel l r) (l ++ r) := by
  induction fuel generalizing l r with
  | zero => exact .refl _
  | succ fuel ih =>
    cases l with
    | nil => exact .refl _
    | cons a l =>
      cases r with
      | nil => simp [mergeTags]
      | cons b r =>
        simp only [mergeTags]
        split
        · exact (ih l (b::r)).cons a
        · exact ((ih (a::l) r).cons b).trans (List.perm_middle.symm)

private def mergePass : List (List ℕ) → List (List ℕ)
  | [] => []
  | [x] => [x]
  | x::y::rest => mergeTags 2000 x y :: mergePass rest

theorem mergePass_perm (l : List (List ℕ)) :
    List.Perm (mergePass l).flatten l.flatten := by
  induction l using List.twoStepInduction with
  | nil => simp [mergePass]
  | singleton x => simp [mergePass]
  | cons_cons x y rest ih1 ih2 =>
    simp only [mergePass, List.flatten_cons]
    exact (List.Perm.append (mergeTags_perm 2000 x y) ih1).trans (by simp)

private def sortRuns : ℕ → List (List ℕ) → List (List ℕ)
  | 0, l => l
  | k+1, l => sortRuns k (mergePass l)

theorem sortRuns_perm (fuel : ℕ) (l : List (List ℕ)) :
    List.Perm (sortRuns fuel l).flatten l.flatten := by
  induction fuel generalizing l with
  | zero => rfl
  | succ k ih => exact (ih (mergePass l)).trans (mergePass_perm l)

private def sortTags (l : List ℕ) : List ℕ :=
  (sortRuns 11 (l.map fun x => [x])).flatten

theorem sortTags_perm (l : List ℕ) : List.Perm (sortTags l) l := by
  have h : (l.map fun x => [x]).flatten = l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  unfold sortTags
  simpa only [h] using sortRuns_perm 11 (l.map fun x => [x])

private def sortedTags (s : ℕ) : List ℕ := sortTags ((candidates 6 1 s).map tag)

theorem eq_of_tag {s : ℕ} (hc : distinct (sortedTags s) = true)
    {l r : List ℕ} (hl : l ∈ candidates 6 1 s) (hr : r ∈ candidates 6 1 s)
    (heq : tag l = tag r) : l = r := by
  have hn : (sortedTags s).Nodup := ((distinct_chain hc).pairwise).imp (fun h => ne_of_lt h)
  have hn' : ((candidates 6 1 s).map tag).Nodup :=
    (sortTags_perm _).nodup_iff.mp hn
  exact List.inj_on_of_nodup_map hn' hl hr heq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finite_tags (s : ℕ) (hs : s ≤ 96) :
    distinct (sortedTags s) = true := by
  interval_cases s <;> decide +kernel


private theorem sort_moment (X : Multiset ℕ) (k : ℕ) :
    (X.sort.map (· ^ k)).sum = (X.map (· ^ k)).sum := by
  simpa only [Multiset.map_coe, Multiset.sum_coe] using
    congrArg (fun U : Multiset ℕ => (U.map (· ^ k)).sum) (Multiset.sort_eq X (· ≤ ·))

theorem no_small_pair (X Y : Multiset ℕ)
    (h : IsPositiveIdealMultigrade 5 X Y)
    (hX : ∀ x ∈ X, x ≤ 16) (hY : ∀ y ∈ Y, y ≤ 16) : False := by
  rcases h with ⟨hx, hy, hne, hxp, hyp, hp⟩
  have hL := mem_candidates 1 (Multiset.pairwise_sort X (· ≤ ·))
    (fun x hx' => ⟨hxp x (Multiset.mem_sort (· ≤ ·) |>.mp hx'),
      hX x (Multiset.mem_sort (· ≤ ·) |>.mp hx')⟩)
  have hR := mem_candidates 1 (Multiset.pairwise_sort Y (· ≤ ·))
    (fun y hy' => ⟨hyp y (Multiset.mem_sort (· ≤ ·) |>.mp hy'),
      hY y (Multiset.mem_sort (· ≤ ·) |>.mp hy')⟩)
  have hs : X.sort.sum = Y.sort.sum := by
    simpa [pow_one] using (sort_moment X 1).trans
      ((hp 1 (by decide)).trans (sort_moment Y 1).symm)
  have ht : tag X.sort = tag Y.sort := by
    unfold tag
    simp only [sort_moment]
    rw [hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide)]
  have hsum := sum_upper (l := X.sort) (fun x hx' => hX x (Multiset.mem_sort (· ≤ ·) |>.mp hx'))
  rw [Multiset.length_sort, hx] at hsum hL
  rw [Multiset.length_sort, hy, ← hs] at hR
  have heq := eq_of_tag (finite_tags _ hsum) hL hR ht
  exact hne (by simpa using congrArg (fun l : List ℕ => (l : Multiset ℕ)) heq)

theorem degree5 : IsSmallestMaxIdealMultigrade 5 17 := by
  constructor
  · refine ⟨([1,4,6,12,14,17] : List ℕ), ([2,2,9,9,16,16] : List ℕ), ?_⟩
    refine ⟨⟨by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp
    · simp
    · intro k hk
      have hlo := (Finset.mem_Icc.mp hk).1
      have hhi := (Finset.mem_Icc.mp hk).2
      interval_cases k <;> decide
    · simp
    · simp
  · intro X Y h
    by_contra hin
    push Not at hin
    exact no_small_pair X Y h
      (fun x hx => by have := hin.1 x hx; omega)
      (fun y hy => by have := hin.2 y hy; omega)


/-- The published degree-six maximum cannot be lowered. -/
def H1 : Prop := ∀ X Y : Multiset ℕ, IsPositiveIdealMultigrade 6 X Y →
  (∀ x ∈ X, x < 85) → (∀ y ∈ Y, y < 85) → False

/-- The published degree-seven maximum cannot be lowered. -/
def H2 : Prop := ∀ X Y : Multiset ℕ, IsPositiveIdealMultigrade 7 X Y →
  (∀ x ∈ X, x < 51) → (∀ y ∈ Y, y < 51) → False

/-- The published degree-eight maximum cannot be lowered. -/
def H3 : Prop := ∀ X Y : Multiset ℕ, IsPositiveIdealMultigrade 8 X Y →
  (∀ x ∈ X, x < 199) → (∀ y ∈ Y, y < 199) → False

/-- The published degree-nine maximum cannot be lowered. -/
def H4 : Prop := ∀ X Y : Multiset ℕ, IsPositiveIdealMultigrade 9 X Y →
  (∀ x ∈ X, x < 627) → (∀ y ∈ Y, y < 627) → False

private theorem build_minimality {n M : ℕ}
    (X Y : Multiset ℕ) (h : IsPositiveIdealMultigrade n X Y)
    (hX : ∀ x ∈ X, x ≤ M) (hY : ∀ y ∈ Y, y ≤ M)
    (lower : ∀ A B : Multiset ℕ, IsPositiveIdealMultigrade n A B →
      (∀ x ∈ A, x < M) → (∀ y ∈ B, y < M) → False) :
    IsSmallestMaxIdealMultigrade n M := by
  refine ⟨⟨X,Y,h,hX,hY⟩, ?_⟩
  intro A B hp
  by_contra hh
  push Not at hh
  exact lower A B hp hh.1 hh.2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a239066.main := by
  intro h6 h7 h8 h9
  refine ⟨degree5, ?_, ?_, ?_, ?_⟩
  · refine build_minimality ([1, 19, 20, 51, 57, 80, 82] : List ℕ) ([2, 12, 31, 40, 69, 71, 85] : List ℕ)
      ⟨by decide, by decide, by decide, by simp, by simp, ?_⟩ (by simp) (by simp) h6
    intro k hk
    have hl := (Finset.mem_Icc.mp hk).1
    have hu := (Finset.mem_Icc.mp hk).2
    interval_cases k <;> decide +kernel
  · refine build_minimality ([1, 5, 10, 24, 28, 42, 47, 51] : List ℕ) ([2, 3, 12, 21, 31, 40, 49, 50] : List ℕ)
      ⟨by decide, by decide, by decide, by simp, by simp, ?_⟩ (by simp) (by simp) h7
    intro k hk
    have hl := (Finset.mem_Icc.mp hk).1
    have hu := (Finset.mem_Icc.mp hk).2
    interval_cases k <;> decide +kernel
  · refine build_minimality ([1, 25, 31, 84, 87, 134, 158, 182, 198] : List ℕ) ([2, 18, 42, 66, 113, 116, 169, 175, 199] : List ℕ)
      ⟨by decide, by decide, by decide, by simp, by simp, ?_⟩ (by simp) (by simp) h8
    intro k hk
    have hl := (Finset.mem_Icc.mp hk).1
    have hu := (Finset.mem_Icc.mp hk).2
    interval_cases k <;> decide +kernel
  · refine build_minimality ([1, 13, 126, 214, 215, 413, 414, 502, 615, 627] : List ℕ) ([6, 7, 134, 183, 243, 385, 445, 494, 621, 622] : List ℕ)
      ⟨by decide, by decide, by decide, by simp, by simp, ?_⟩ (by simp) (by simp) h9
    intro k hk
    have hl := (Finset.mem_Icc.mp hk).1
    have hu := (Finset.mem_Icc.mp hk).2
    interval_cases k <;> decide +kernel

/-- A full solution also gives each of the four residual lower bounds. -/
theorem converse : (type_of% @OMA.S_oeis_a239066.main) → H1 ∧ H2 ∧ H3 ∧ H4 := by
  rintro ⟨_,h6,h7,h8,h9⟩
  refine ⟨?_,?_,?_,?_⟩ <;> intro X Y h hx hy
  · rcases h6.2 X Y h with ⟨x,hm,hl⟩ | ⟨y,hm,hl⟩
    · exact (Nat.not_lt_of_ge hl) (hx x hm)
    · exact (Nat.not_lt_of_ge hl) (hy y hm)
  · rcases h7.2 X Y h with ⟨x,hm,hl⟩ | ⟨y,hm,hl⟩
    · exact (Nat.not_lt_of_ge hl) (hx x hm)
    · exact (Nat.not_lt_of_ge hl) (hy y hm)
  · rcases h8.2 X Y h with ⟨x,hm,hl⟩ | ⟨y,hm,hl⟩
    · exact (Nat.not_lt_of_ge hl) (hx x hm)
    · exact (Nat.not_lt_of_ge hl) (hy y hm)
  · rcases h9.2 X Y h with ⟨x,hm,hl⟩ | ⟨y,hm,hl⟩
    · exact (Nat.not_lt_of_ge hl) (hx x hm)
    · exact (Nat.not_lt_of_ge hl) (hy y hm)

end OMA.R_oeis_a239066_R1
