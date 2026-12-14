import OMAStatements.S_oeis_a173419
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

open OMA.S_oeis_a173419

namespace A173419

def lim : ℕ → ℤ
  | 0 => 83535
  | 1 => 289
  | 2 => 17
  | 3 => 4
  | 4 => 2
  | 5 => 1
  | _ => 0

lemma lim_nonneg (k : ℕ) : 0 ≤ lim k := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> try decide
  change (0 : ℤ) ≤ 0
  decide

lemma lim_lt (k : ℕ) : lim k < 83536 := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> try decide
  change (0 : ℤ) < 83536
  decide

lemma lim_step (k : ℕ) : lim (k+1) * lim (k+1) ≤ lim k ∧
    lim (k+1) + lim (k+1) ≤ lim k ∧ lim (k+1) ≤ lim k := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> try decide
  change (0 : ℤ) * 0 ≤ 0 ∧ (0 : ℤ) + 0 ≤ 0 ∧ (0 : ℤ) ≤ 0
  decide

lemma bounded (k : ℕ) (xs : List ℤ) (h : ∀ a ∈ xs, |a| ≤ lim k) :
    ¬ reachable k 83536 xs := by
  induction k generalizing xs with
  | zero =>
    intro hr
    have hh := h 83536 hr
    norm_num [lim] at hh
  | succ k ih =>
    intro hr
    rcases hr with ht | ⟨a, ha, b, hb, c, hc, -, ht⟩
    · have hh := h 83536 ht
      have hl := lim_lt (k+1)
      norm_num at hh
      omega
    · apply ih (c :: xs) _ ht
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have h₁ := h a ha
        have h₂ := h b hb
        obtain ⟨hm, hs, _⟩ := lim_step k
        rcases hc with rfl | rfl | rfl
        · exact (abs_add_le a b).trans ((add_le_add h₁ h₂).trans hs)
        · rw [sub_eq_add_neg]
          exact (abs_add_le a (-b)).trans (by rw [abs_neg]; exact (add_le_add h₁ h₂).trans hs)
        · rw [abs_mul]
          exact (mul_le_mul h₁ h₂ (abs_nonneg _) (lim_nonneg _)).trans hm
      · exact (h x hx).trans (lim_step k).2.2

lemma add_choice (a b : ℤ) : |a+b| = |a|+|b| ∨ |a+b| = |(|a|-|b|)| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · left
    rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
  · right
    rw [abs_of_nonneg ha, abs_of_nonpos hb]
    congr 1 <;> ring
  · right
    rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_sub_comm]
    congr 1 <;> ring
  · left
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]
    ring

def rawNext (xs : List ℤ) : List ℤ :=
  xs.flatMap fun a => xs.flatMap fun b => [a+b, |a-b|, a*b]

def next (xs : List ℤ) : List ℤ := (rawNext xs).eraseDups

lemma mem_next (xs : List ℤ) (a b c : ℤ) (ha : |a| ∈ xs) (hb : |b| ∈ xs)
    (hc : c = a+b ∨ c = a-b ∨ c = a*b) : |c| ∈ next xs := by
  simp only [next, rawNext, List.mem_eraseDups, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨|a|, ha, |b|, hb, ?_⟩
  rcases hc with rfl | rfl | rfl
  · rcases add_choice a b with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases add_choice a (-b) with h | h
    · exact Or.inl (by simpa [sub_eq_add_neg] using h)
    · exact Or.inr (Or.inl (by simpa [sub_eq_add_neg] using h))
  · exact Or.inr (Or.inr (abs_mul a b))

def search : ℕ → List ℤ → Bool
  | 0, xs => xs.contains 83536
  | 1, xs =>
    if xs.any (fun a => decide (lim 1 < a)) then
      xs.contains 83536 || (rawNext xs).contains 83536
    else false
  | k+2, xs =>
    if xs.any (fun a => decide (lim (k+2) < a)) then
      search (k+1) xs || (next xs).any (fun c => !xs.contains c && c != 0 && search (k+1) (c :: xs))
    else false

lemma skip_true (k : ℕ) (xs : List ℤ)
    (he : xs.any (fun a => decide (lim (k+1) < a)) = true)
    (hs : search k xs = true) : search (k+1) xs = true := by
  cases k <;> simp [search, he, hs] at *
  exact Or.inl hs

lemma add_true (k : ℕ) (xs : List ℤ) (c : ℤ)
    (he : xs.any (fun a => decide (lim (k+1) < a)) = true)
    (hm : c ∈ next xs) (hf : c ∉ xs) (hz : c ≠ 0)
    (hs : search k (c :: xs) = true) : search (k+1) xs = true := by
  cases k with
  | zero =>
    have h : 83536 ∈ c :: xs := by simpa [search] using hs
    rw [search, if_pos he]
    simp only [Bool.or_eq_true, List.contains_iff_mem]
    rcases List.mem_cons.mp h with h | h
    · right
      rw [h]
      simpa [next] using hm
    · exact Or.inl h
  | succ k =>
    rw [search, if_pos he]
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    refine ⟨c, hm, ?_⟩
    simp [hf, hz, hs]

lemma reach_mem (k : ℕ) (t : ℤ) (xs : List ℤ) (h : t ∈ xs) : reachable k t xs := by
  cases k with
  | zero => exact h
  | succ k => exact Or.inl h

lemma sound (k : ℕ) (xs ys : List ℤ)
    (cover : ∀ a ∈ xs, a ≠ 0 → |a| ∈ ys)
    (h : reachable k 83536 xs) : search k ys = true := by
  induction k generalizing xs ys with
  | zero =>
    have hh := cover 83536 h (by decide)
    simpa [search] using hh
  | succ k ih =>
    have he : ys.any (fun a => decide (lim (k+1) < a)) = true := by
      by_contra hn
      apply bounded (k+1) xs _ h
      intro a ha
      by_cases hz : a = 0
      · subst a
        simpa using lim_nonneg (k+1)
      have hh : ys.any (fun a => decide (lim (k+1) < a)) = false := by
        cases hb : ys.any (fun a => decide (lim (k+1) < a))
        · rfl
        · exact False.elim (hn hb)
      have hn' := List.any_eq_false.mp hh |a| (cover a ha hz)
      simpa using hn'
    rcases h with h | ⟨a, ha, b, hb, c, hc, _, hr⟩
    · exact skip_true k ys he (ih xs ys cover (reach_mem k 83536 xs h))
    · by_cases hskip : c = 0 ∨ |c| ∈ ys
      · have cover' : ∀ x ∈ c :: xs, x ≠ 0 → |x| ∈ ys := by
          intro x hx hz
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hskip.resolve_left hz
          · exact cover x hx hz
        exact skip_true k ys he (ih _ _ cover' hr)
      · have hcn : c ≠ 0 := fun hz => hskip (Or.inl hz)
        have hcm : |c| ∉ ys := fun hm => hskip (Or.inr hm)
        have han : a ≠ 0 := by
          intro hz
          subst a
          rcases hc with rfl | rfl | rfl
          · simp at hcn hcm
            exact hcm (cover b hb hcn)
          · simp at hcn hcm
            exact hcm (cover b hb hcn)
          · simp at hcn
        have hbn : b ≠ 0 := by
          intro hz
          subst b
          rcases hc with rfl | rfl | rfl <;> simp_all
        have cover' : ∀ x ∈ c :: xs, x ≠ 0 → |x| ∈ |c| :: ys := by
          intro x hx hz
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (cover x hx hz)
        exact add_true k ys |c| he
          (mem_next ys a b c (cover a ha han) (cover b hb hbn) hc)
          hcm (by simpa using hcn) (ih _ _ cover' hr)

def advance (xss : List (List ℤ)) : List (List ℤ) :=
  (xss.flatMap fun xs => xs :: ((next xs).filter (fun c => !xs.contains c && c != 0)).map
    (fun c => c :: xs)).eraseDups

lemma back (k : ℕ) (xss : List (List ℤ))
    (h : ∀ xs ∈ advance xss, search (k+1) xs = false) :
    ∀ xs ∈ xss, search (k+2) xs = false := by
  intro xs hx
  have hs : xs ∈ advance xss := by
    simp only [advance, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨xs, hx, List.mem_cons_self ..⟩
  rw [search]
  split
  · rw [h xs hs, Bool.false_or]
    apply List.any_eq_false.mpr
    intro c hc htrue
    simp only [Bool.and_eq_true] at htrue
    have hmem : c :: xs ∈ advance xss := by
      simp only [advance, List.mem_eraseDups, List.mem_flatMap]
      refine ⟨xs, hx, List.mem_cons_of_mem _ ?_⟩
      apply List.mem_map.mpr
      refine ⟨c, List.mem_filter.mpr ⟨hc, Bool.and_eq_true_iff.mpr htrue.1⟩, rfl⟩
    rw [h (c :: xs) hmem] at htrue
    exact Bool.false_ne_true htrue.2
  · rfl

lemma prime_reach : reachable 7 83537 [1] := by
  right
  refine ⟨1, by decide, 1, by decide, 2, Or.inl rfl, by decide, ?_⟩
  right
  refine ⟨2, by decide, 2, by decide, 4, Or.inl rfl, by decide, ?_⟩
  right
  refine ⟨4, by decide, 4, by decide, 16, Or.inr (Or.inr rfl), by decide, ?_⟩
  right
  refine ⟨16, by decide, 1, by decide, 17, Or.inl rfl, by decide, ?_⟩
  right
  refine ⟨17, by decide, 17, by decide, 289, Or.inr (Or.inr rfl), by decide, ?_⟩
  right
  refine ⟨289, by decide, 289, by decide, 83521, Or.inr (Or.inr rfl), by decide, ?_⟩
  right
  refine ⟨83521, by decide, 16, by decide, 83537, Or.inl rfl, by decide, ?_⟩
  exact List.mem_cons_self ..

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma calculated : search 7 [1] = false := by
  have h4 : ∀ xs ∈ advance (advance (advance (advance [[1]]))), search 3 xs = false := by
    intro xs hx
    have hf : advance (advance (advance (advance [[1]]))) =
      [[1],
      [2, 1],
      [4, 2, 1],
      [3, 2, 1],
      [8, 4, 2, 1],
      [16, 4, 2, 1],
      [6, 4, 2, 1],
      [5, 4, 2, 1],
      [3, 4, 2, 1],
      [6, 3, 2, 1],
      [9, 3, 2, 1],
      [5, 3, 2, 1],
      [4, 3, 2, 1],
      [16, 8, 4, 2, 1],
      [64, 8, 4, 2, 1],
      [12, 8, 4, 2, 1],
      [32, 8, 4, 2, 1],
      [10, 8, 4, 2, 1],
      [6, 8, 4, 2, 1],
      [9, 8, 4, 2, 1],
      [7, 8, 4, 2, 1],
      [5, 8, 4, 2, 1],
      [3, 8, 4, 2, 1],
      [32, 16, 4, 2, 1],
      [256, 16, 4, 2, 1],
      [20, 16, 4, 2, 1],
      [12, 16, 4, 2, 1],
      [64, 16, 4, 2, 1],
      [18, 16, 4, 2, 1],
      [14, 16, 4, 2, 1],
      [17, 16, 4, 2, 1],
      [15, 16, 4, 2, 1],
      [8, 16, 4, 2, 1],
      [6, 16, 4, 2, 1],
      [5, 16, 4, 2, 1],
      [3, 16, 4, 2, 1],
      [12, 6, 4, 2, 1],
      [36, 6, 4, 2, 1],
      [10, 6, 4, 2, 1],
      [24, 6, 4, 2, 1],
      [8, 6, 4, 2, 1],
      [7, 6, 4, 2, 1],
      [5, 6, 4, 2, 1],
      [16, 6, 4, 2, 1],
      [3, 6, 4, 2, 1],
      [10, 5, 4, 2, 1],
      [25, 5, 4, 2, 1],
      [9, 5, 4, 2, 1],
      [20, 5, 4, 2, 1],
      [7, 5, 4, 2, 1],
      [3, 5, 4, 2, 1],
      [6, 5, 4, 2, 1],
      [8, 5, 4, 2, 1],
      [16, 5, 4, 2, 1],
      [6, 3, 4, 2, 1],
      [9, 3, 4, 2, 1],
      [7, 3, 4, 2, 1],
      [12, 3, 4, 2, 1],
      [5, 3, 4, 2, 1],
      [8, 3, 4, 2, 1],
      [16, 3, 4, 2, 1],
      [12, 6, 3, 2, 1],
      [36, 6, 3, 2, 1],
      [9, 6, 3, 2, 1],
      [18, 6, 3, 2, 1],
      [8, 6, 3, 2, 1],
      [4, 6, 3, 2, 1],
      [7, 6, 3, 2, 1],
      [5, 6, 3, 2, 1],
      [18, 9, 3, 2, 1],
      [81, 9, 3, 2, 1],
      [12, 9, 3, 2, 1],
      [6, 9, 3, 2, 1],
      [27, 9, 3, 2, 1],
      [11, 9, 3, 2, 1],
      [7, 9, 3, 2, 1],
      [10, 9, 3, 2, 1],
      [8, 9, 3, 2, 1],
      [5, 9, 3, 2, 1],
      [4, 9, 3, 2, 1],
      [10, 5, 3, 2, 1],
      [25, 5, 3, 2, 1],
      [8, 5, 3, 2, 1],
      [15, 5, 3, 2, 1],
      [7, 5, 3, 2, 1],
      [6, 5, 3, 2, 1],
      [4, 5, 3, 2, 1],
      [9, 5, 3, 2, 1],
      [8, 4, 3, 2, 1],
      [16, 4, 3, 2, 1],
      [7, 4, 3, 2, 1],
      [12, 4, 3, 2, 1],
      [6, 4, 3, 2, 1],
      [5, 4, 3, 2, 1],
      [9, 4, 3, 2, 1]] := by decide +kernel
    rw [hf] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have h3 := back 2 (advance (advance (advance [[1]]))) h4
  have h2 := back 3 (advance (advance [[1]])) h3
  have h1 := back 4 (advance [[1]]) h2
  have h0 := back 5 [[1]] h1
  exact h0 [1] (by simp)

end A173419

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a173419.main) := by
  intro h
  have hp : Nat.Prime 83537 := by norm_num
  have hr := h 83537 hp 7 A173419.prime_reach
  have he := A173419.sound 7 [1] [1] (by simp) hr
  exact Bool.false_ne_true (A173419.calculated.symm.trans he)
