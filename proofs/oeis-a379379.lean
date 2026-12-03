import OMAStatements.S_oeis_a379379
import Mathlib.Data.List.SplitBy
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace OMA.P_oeis_a379379

open OMA.S_oeis_a379379
open scoped Classical

private abbrev gap (b d : ℕ) := decide (2 * b < d)
private abbrev small (b d : ℕ) := decide (d ≤ 2 * b)
private abbrev starts (D : Finset ℕ) (d : ℕ) := ∀ j ∈ D, j < d → 2 * j < d

private lemma adjacent_cons (f : ℕ → ℕ → Bool) (b d : ℕ) (xs : List ℕ) :
    adjacentSum f b (d :: xs) = (if f b d then d else 0) + adjacentSum f d xs := by
  cases h : f b d <;> simp [adjacentSum, h]

private lemma loop_heads (xs : List ℕ) (b : ℕ) (run : List ℕ) (acc : List (List ℕ)) :
    ((List.splitBy.loop small xs b run acc).map (·.headD 0)).sum =
      (acc.map (·.headD 0)).sum + (b :: run).getLast?.getD 0 + adjacentSum gap b xs := by
  induction xs generalizing b run acc with
  | nil => simp [List.splitBy.loop, adjacentSum, List.map_reverse, Nat.add_comm, List.getLast?_cons]
  | cons d xs ih =>
    rw [List.splitBy.loop, adjacent_cons]
    by_cases h : d ≤ 2 * b
    · simp only [show small b d = true by simp [small, h], show gap b d = false by simp [gap]; omega]
      rw [ih]; simp [List.getLast?_cons, Nat.add_assoc]
    · simp only [show small b d = false by simp [small, h], show gap b d = true by simp [gap]; omega, ↓reduceIte]
      rw [ih]; simp [List.getLast?_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private lemma remaining_sum (D : Finset ℕ) (xs : List ℕ) (b : ℕ) (hb : b = 0 ∨ b ∈ D)
    (inside : ∀ j ∈ xs, j ∈ D) (cover : ∀ j ∈ D, j ≤ b ∨ j ∈ xs)
    (order : (b :: xs).Pairwise (· < ·)) :
    adjacentSum gap b xs = (xs.filter fun d => decide (starts D d)).sum := by
  induction xs generalizing b with
  | nil => rfl
  | cons d tail ih =>
    obtain ⟨hbefore, htail⟩ := List.pairwise_cons.mp order
    have hbd : b < d := hbefore d (by simp)
    have hd : d ∈ D := inside d (by simp)
    have hcover : ∀ j ∈ D, j ≤ d ∨ j ∈ tail := fun j hj =>
      (cover j hj).elim (fun h => Or.inl (by omega)) fun h =>
        (List.mem_cons.mp h).elim (fun e => Or.inl (by omega)) Or.inr
    have hcrit : starts D d ↔ 2 * b < d :=
      ⟨fun hs => hb.elim (fun h0 => by omega) (fun hbD => hs b hbD hbd),
       fun h j hj hjd => (cover j hj).elim (fun hle => by omega) fun hm =>
         (List.mem_cons.mp hm).elim (fun e => by omega) fun ht => by
           have := (List.pairwise_cons.mp htail).1 j ht; omega⟩
    rw [adjacent_cons, ih d (Or.inr hd) (fun j hj => inside j (by simp [hj])) hcover htail, List.filter_cons]
    by_cases h : 2 * b < d
    · simp [gap, h]; rw [if_pos (hcrit.mpr h), List.sum_cons]
    · simp [gap, h]; rw [if_neg fun hs => h (hcrit.mp hs)]

theorem main_proof : type_of% @OMA.S_oeis_a379379.main := by
  intro n _
  have hpos : ∀ d ∈ n.divisors.sort (· ≤ ·), 0 < d := fun _ h => Nat.pos_of_mem_divisors ((Finset.mem_sort _).mp h)
  have hgap : a n = adjacentSum gap 0 (n.divisors.sort (· ≤ ·)) := by
    have hord : adjacentSum gap 0 (n.divisors.sort (· ≤ ·)) =
        ((n.divisors.sort (· ≤ ·)).filter fun d => decide (starts n.divisors d)).sum :=
      remaining_sum n.divisors _ 0 (Or.inl rfl) (fun _ h => (Finset.mem_sort _).mp h)
        (fun j hj => Or.inr ((Finset.mem_sort _).mpr hj))
        (List.pairwise_cons.mpr ⟨hpos, n.divisors.sortedLT_sort.pairwise⟩)
    rw [hord, a]
    refine congrArg List.sum (List.filter_congr fun d hd => ?_)
    have hdD := (Finset.mem_sort _).mp hd
    have hdp := Nat.pos_of_mem_divisors hdD
    simp only [decide_eq_decide]
    refine ⟨fun ⟨⟨t, ht⟩, hw⟩ j hj hlt => by have := hw j hj hlt; omega, fun hs =>
      ⟨Nat.not_even_iff_odd.mp fun ⟨u, hu⟩ => ?_, fun j hj hlt => (hs j hj hlt).le⟩⟩
    obtain ⟨hdn, hn0⟩ := Nat.mem_divisors.mp hdD
    have := hs u (Nat.mem_divisors.mpr ⟨dvd_trans ⟨2, by omega⟩ hdn, hn0⟩) (by omega)
    omega
  have hblocks : blockSum n = adjacentSum gap 0 (n.divisors.sort (· ≤ ·)) := by
    unfold blockSum
    cases hl : n.divisors.sort (· ≤ ·) with
    | nil => rfl
    | cons d xs =>
      have hd : 0 < d := hpos d (by rw [hl]; simp)
      rw [List.splitBy, loop_heads, adjacent_cons]; simp [gap, hd]
  have hodd : a n + excludedSum n = oddSum n := by
    unfold a excludedSum oddSum
    generalize n.divisors.sort (· ≤ ·) = xs
    induction xs with
    | nil => rfl
    | cons d xs ih =>
      by_cases ho : Odd d
      · by_cases hall : ∀ j ∈ n.divisors, j < d → 2 * j ≤ d
        · have hy : eligible n.divisors d := ⟨ho, hall⟩
          have hn : ¬ excluded n.divisors d := fun ⟨_, j, hj, hlt, hc⟩ => by have := hall j hj hlt; omega
          simp [hy, hn, ho, Nat.add_assoc, ih]
        · have hn : ¬ eligible n.divisors d := fun h => hall h.2
          have hy : excluded n.divisors d := ⟨ho, by push Not at hall; exact hall⟩
          simp [hy, hn, ho]; omega
      · simpa [show ¬ eligible n.divisors d from fun h => ho h.1,
          show ¬ excluded n.divisors d from fun h => ho h.1, ho] using ih
  have hadj : ∀ (xs : List ℕ) (b : ℕ), adjacentSum gap b xs + adjacentSum small b xs = xs.sum := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons d xs ih =>
      intro b; rw [adjacent_cons, adjacent_cons, List.sum_cons]; have := ih d
      by_cases h : d ≤ 2 * b
      · simp [gap, small, h, not_lt_of_ge h]; omega
      · simp [gap, small, h, show 2 * b < d by omega, Nat.add_assoc, this]
  have hd := hadj (n.divisors.sort (· ≤ ·)) 0
  change adjacentSum gap 0 _ + adjacentSum (fun b d => decide (d ≤ 2 * b)) 0 _ = _ at hd
  exact ⟨hgap.trans hblocks.symm, hgap, by omega, by rw [hgap, ← hd]; omega⟩

end OMA.P_oeis_a379379

theorem OMA.solution : type_of% @OMA.S_oeis_a379379.main := OMA.P_oeis_a379379.main_proof
