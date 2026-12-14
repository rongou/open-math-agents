import OMAReductions.R_oeis_a352568_R1

-- Step oeis-a352568.R1.H1: hypothesis H1 of reduction oeis-a352568.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 8 → ∀ L : Multiset ℕ, L.card = n - 1 →     (∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2) →     (realizable n L ↔ divisorCondition n L)

/-!
Proof outline.
* `realizable → divisorCondition` holds for every `n`: an edge whose type is divisible by `d ∣ n`
  joins two labels with the same residue mod `d`, and a path through all `n` labels must change
  residue class at least `d - 1` times, so at most `n - d` of its `n - 1` steps have type divisible by `d`.
* `divisorCondition → realizable` for `n ≤ 8`: a multiset with entries in `[1, 4]` is determined by
  its four counts. For every count vector satisfying the conditions, the table `tbl` lists a vertex
  order realizing it; `allOk` checks this by kernel evaluation over all count vectors below 8.
  The table was produced by an exhaustive search over all orders of `n ≤ 8` labels.
-/

open OMA.S_oeis_a352568

namespace OMA.A352568H1

def tbl : ℕ → List ((ℕ × ℕ × ℕ × ℕ) × List ℕ)
  | 1 => [
      ((0, 0, 0, 0), [0])]
  | 2 => [
      ((1, 0, 0, 0), [0, 1])]
  | 3 => [
      ((2, 0, 0, 0), [0, 1, 2])]
  | 4 => [
      ((1, 2, 0, 0), [0, 2, 1, 3]),
      ((2, 1, 0, 0), [0, 1, 3, 2]),
      ((3, 0, 0, 0), [0, 1, 2, 3])]
  | 5 => [
      ((0, 4, 0, 0), [0, 2, 4, 1, 3]),
      ((1, 3, 0, 0), [0, 2, 3, 1, 4]),
      ((2, 2, 0, 0), [0, 1, 3, 2, 4]),
      ((3, 1, 0, 0), [0, 1, 2, 4, 3]),
      ((4, 0, 0, 0), [0, 1, 2, 3, 4])]
  | 6 => [
      ((0, 2, 3, 0), [0, 3, 1, 4, 2, 5]),
      ((0, 3, 2, 0), [0, 2, 5, 3, 1, 4]),
      ((0, 4, 1, 0), [0, 2, 4, 1, 3, 5]),
      ((1, 1, 3, 0), [0, 3, 1, 4, 5, 2]),
      ((1, 2, 2, 0), [0, 1, 4, 2, 5, 3]),
      ((1, 3, 1, 0), [0, 1, 3, 5, 2, 4]),
      ((1, 4, 0, 0), [0, 2, 4, 3, 1, 5]),
      ((2, 0, 3, 0), [0, 3, 2, 5, 4, 1]),
      ((2, 1, 2, 0), [0, 1, 4, 3, 5, 2]),
      ((2, 2, 1, 0), [0, 1, 3, 4, 2, 5]),
      ((2, 3, 0, 0), [0, 1, 3, 5, 4, 2]),
      ((3, 0, 2, 0), [0, 1, 4, 3, 2, 5]),
      ((3, 1, 1, 0), [0, 1, 2, 5, 3, 4]),
      ((3, 2, 0, 0), [0, 1, 2, 4, 3, 5]),
      ((4, 0, 1, 0), [0, 1, 2, 5, 4, 3]),
      ((4, 1, 0, 0), [0, 1, 2, 3, 5, 4]),
      ((5, 0, 0, 0), [0, 1, 2, 3, 4, 5])]
  | 7 => [
      ((0, 0, 6, 0), [0, 3, 6, 2, 5, 1, 4]),
      ((0, 1, 5, 0), [0, 3, 6, 2, 4, 1, 5]),
      ((0, 2, 4, 0), [0, 2, 5, 1, 4, 6, 3]),
      ((0, 3, 3, 0), [0, 2, 4, 1, 5, 3, 6]),
      ((0, 4, 2, 0), [0, 2, 4, 1, 6, 3, 5]),
      ((0, 5, 1, 0), [0, 2, 4, 6, 1, 5, 3]),
      ((0, 6, 0, 0), [0, 2, 4, 6, 1, 3, 5]),
      ((1, 0, 5, 0), [0, 3, 4, 1, 5, 2, 6]),
      ((1, 1, 4, 0), [0, 2, 5, 1, 4, 3, 6]),
      ((1, 2, 3, 0), [0, 1, 4, 2, 5, 3, 6]),
      ((1, 3, 2, 0), [0, 1, 3, 5, 2, 6, 4]),
      ((1, 4, 1, 0), [0, 1, 3, 5, 2, 4, 6]),
      ((1, 5, 0, 0), [0, 2, 4, 5, 3, 1, 6]),
      ((2, 0, 4, 0), [0, 1, 4, 3, 6, 2, 5]),
      ((2, 1, 3, 0), [0, 1, 3, 6, 2, 5, 4]),
      ((2, 2, 2, 0), [0, 1, 2, 5, 3, 6, 4]),
      ((2, 3, 1, 0), [0, 1, 2, 4, 6, 3, 5]),
      ((2, 4, 0, 0), [0, 1, 3, 5, 6, 4, 2]),
      ((3, 0, 3, 0), [0, 1, 4, 3, 6, 5, 2]),
      ((3, 1, 2, 0), [0, 1, 2, 5, 4, 6, 3]),
      ((3, 2, 1, 0), [0, 1, 2, 4, 5, 3, 6]),
      ((3, 3, 0, 0), [0, 1, 2, 4, 6, 5, 3]),
      ((4, 0, 2, 0), [0, 1, 2, 5, 4, 3, 6]),
      ((4, 1, 1, 0), [0, 1, 2, 3, 6, 4, 5]),
      ((4, 2, 0, 0), [0, 1, 2, 3, 5, 4, 6]),
      ((5, 0, 1, 0), [0, 1, 2, 3, 6, 5, 4]),
      ((5, 1, 0, 0), [0, 1, 2, 3, 4, 6, 5]),
      ((6, 0, 0, 0), [0, 1, 2, 3, 4, 5, 6])]
  | 8 => [
      ((0, 0, 3, 4), [0, 4, 1, 5, 2, 6, 3, 7]),
      ((0, 0, 4, 3), [0, 3, 7, 4, 1, 5, 2, 6]),
      ((0, 0, 5, 2), [0, 3, 6, 2, 5, 1, 4, 7]),
      ((0, 0, 6, 1), [0, 3, 6, 1, 5, 2, 7, 4]),
      ((0, 0, 7, 0), [0, 3, 6, 1, 4, 7, 2, 5]),
      ((0, 1, 2, 4), [0, 4, 1, 5, 3, 7, 2, 6]),
      ((0, 1, 3, 3), [0, 2, 6, 3, 7, 4, 1, 5]),
      ((0, 1, 4, 2), [0, 2, 5, 1, 4, 7, 3, 6]),
      ((0, 1, 5, 1), [0, 3, 5, 2, 6, 1, 4, 7]),
      ((0, 1, 6, 0), [0, 3, 5, 2, 7, 4, 1, 6]),
      ((0, 2, 1, 4), [0, 4, 2, 6, 1, 5, 3, 7]),
      ((0, 2, 2, 3), [0, 2, 6, 1, 5, 3, 7, 4]),
      ((0, 2, 3, 2), [0, 2, 4, 7, 3, 6, 1, 5]),
      ((0, 2, 4, 1), [0, 2, 5, 3, 7, 4, 1, 6]),
      ((0, 2, 5, 0), [0, 2, 5, 3, 6, 1, 4, 7]),
      ((0, 3, 1, 3), [0, 2, 6, 4, 1, 5, 3, 7]),
      ((0, 3, 2, 2), [0, 2, 4, 1, 5, 7, 3, 6]),
      ((0, 3, 3, 1), [0, 2, 4, 1, 6, 3, 7, 5]),
      ((0, 3, 4, 0), [0, 2, 5, 3, 6, 1, 7, 4]),
      ((0, 4, 1, 2), [0, 2, 4, 6, 1, 5, 3, 7]),
      ((0, 4, 2, 1), [0, 2, 4, 7, 1, 5, 3, 6]),
      ((0, 4, 3, 0), [0, 2, 4, 1, 6, 3, 5, 7]),
      ((0, 5, 1, 1), [0, 2, 4, 6, 1, 3, 7, 5]),
      ((0, 5, 2, 0), [0, 2, 4, 1, 7, 5, 3, 6]),
      ((0, 6, 1, 0), [0, 2, 4, 6, 1, 3, 5, 7]),
      ((1, 0, 2, 4), [0, 4, 1, 5, 2, 6, 7, 3]),
      ((1, 0, 3, 3), [0, 1, 5, 2, 6, 3, 7, 4]),
      ((1, 0, 4, 2), [0, 1, 4, 7, 3, 6, 2, 5]),
      ((1, 0, 5, 1), [0, 3, 4, 7, 2, 5, 1, 6]),
      ((1, 0, 6, 0), [0, 3, 6, 1, 4, 5, 2, 7]),
      ((1, 1, 1, 4), [0, 4, 1, 5, 3, 7, 6, 2]),
      ((1, 1, 2, 3), [0, 1, 5, 2, 6, 4, 7, 3]),
      ((1, 1, 3, 2), [0, 1, 4, 7, 3, 5, 2, 6]),
      ((1, 1, 4, 1), [0, 1, 4, 6, 3, 7, 2, 5]),
      ((1, 1, 5, 0), [0, 1, 4, 7, 2, 5, 3, 6]),
      ((1, 2, 0, 4), [0, 4, 2, 6, 5, 1, 3, 7]),
      ((1, 2, 1, 3), [0, 1, 5, 3, 7, 2, 6, 4]),
      ((1, 2, 2, 2), [0, 1, 3, 7, 4, 6, 2, 5]),
      ((1, 2, 3, 1), [0, 1, 3, 6, 2, 5, 7, 4]),
      ((1, 2, 4, 0), [0, 1, 3, 6, 4, 7, 2, 5]),
      ((1, 3, 0, 3), [0, 2, 6, 4, 3, 7, 1, 5]),
      ((1, 3, 1, 2), [0, 1, 3, 7, 5, 2, 6, 4]),
      ((1, 3, 2, 1), [0, 1, 3, 5, 2, 6, 4, 7]),
      ((1, 3, 3, 0), [0, 1, 3, 5, 2, 7, 4, 6]),
      ((1, 4, 0, 2), [0, 2, 4, 6, 5, 1, 3, 7]),
      ((1, 4, 1, 1), [0, 1, 3, 5, 7, 2, 6, 4]),
      ((1, 4, 2, 0), [0, 1, 3, 6, 4, 2, 5, 7]),
      ((1, 5, 0, 1), [0, 2, 4, 6, 5, 3, 7, 1]),
      ((1, 5, 1, 0), [0, 1, 3, 5, 7, 2, 4, 6]),
      ((1, 6, 0, 0), [0, 2, 4, 6, 5, 3, 1, 7]),
      ((2, 0, 1, 4), [0, 4, 1, 5, 6, 2, 3, 7]),
      ((2, 0, 2, 3), [0, 1, 5, 4, 7, 3, 6, 2]),
      ((2, 0, 3, 2), [0, 1, 4, 5, 2, 6, 3, 7]),
      ((2, 0, 4, 1), [0, 1, 4, 5, 2, 7, 3, 6]),
      ((2, 0, 5, 0), [0, 1, 4, 7, 2, 5, 6, 3]),
      ((2, 1, 0, 4), [0, 4, 3, 7, 1, 5, 6, 2]),
      ((2, 1, 1, 3), [0, 1, 5, 2, 6, 4, 3, 7]),
      ((2, 1, 2, 2), [0, 1, 3, 7, 4, 5, 2, 6]),
      ((2, 1, 3, 1), [0, 1, 3, 6, 2, 5, 4, 7]),
      ((2, 1, 4, 0), [0, 1, 3, 6, 5, 2, 7, 4]),
      ((2, 2, 0, 3), [0, 1, 5, 3, 7, 6, 2, 4]),
      ((2, 2, 1, 2), [0, 1, 2, 6, 4, 7, 3, 5]),
      ((2, 2, 2, 1), [0, 1, 2, 5, 3, 7, 4, 6]),
      ((2, 2, 3, 0), [0, 1, 2, 5, 3, 6, 4, 7]),
      ((2, 3, 0, 2), [0, 1, 3, 7, 5, 4, 2, 6]),
      ((2, 3, 1, 1), [0, 1, 2, 4, 6, 3, 7, 5]),
      ((2, 3, 2, 0), [0, 1, 2, 4, 7, 5, 3, 6]),
      ((2, 4, 0, 1), [0, 1, 3, 5, 7, 6, 2, 4]),
      ((2, 4, 1, 0), [0, 1, 2, 4, 6, 3, 5, 7]),
      ((2, 5, 0, 0), [0, 1, 3, 5, 7, 6, 4, 2]),
      ((3, 0, 0, 4), [0, 4, 3, 7, 6, 2, 1, 5]),
      ((3, 0, 1, 3), [0, 1, 5, 2, 6, 7, 3, 4]),
      ((3, 0, 2, 2), [0, 1, 2, 6, 3, 7, 4, 5]),
      ((3, 0, 3, 1), [0, 1, 2, 5, 4, 7, 3, 6]),
      ((3, 0, 4, 0), [0, 1, 4, 3, 6, 5, 2, 7]),
      ((3, 1, 0, 3), [0, 1, 5, 4, 2, 6, 7, 3]),
      ((3, 1, 1, 2), [0, 1, 2, 6, 3, 7, 5, 4]),
      ((3, 1, 2, 1), [0, 1, 2, 4, 7, 3, 6, 5]),
      ((3, 1, 3, 0), [0, 1, 2, 5, 3, 6, 7, 4]),
      ((3, 2, 0, 2), [0, 1, 2, 6, 4, 3, 7, 5]),
      ((3, 2, 1, 1), [0, 1, 2, 4, 5, 7, 3, 6]),
      ((3, 2, 2, 0), [0, 1, 2, 3, 6, 4, 7, 5]),
      ((3, 3, 0, 1), [0, 1, 2, 4, 6, 5, 3, 7]),
      ((3, 3, 1, 0), [0, 1, 2, 3, 5, 7, 4, 6]),
      ((3, 4, 0, 0), [0, 1, 2, 4, 6, 7, 5, 3]),
      ((4, 0, 0, 3), [0, 1, 5, 4, 3, 7, 6, 2]),
      ((4, 0, 1, 2), [0, 1, 2, 6, 5, 4, 7, 3]),
      ((4, 0, 2, 1), [0, 1, 2, 7, 3, 6, 5, 4]),
      ((4, 0, 3, 0), [0, 1, 2, 5, 4, 7, 6, 3]),
      ((4, 1, 0, 2), [0, 1, 2, 6, 5, 7, 3, 4]),
      ((4, 1, 1, 1), [0, 1, 2, 3, 7, 4, 6, 5]),
      ((4, 1, 2, 0), [0, 1, 2, 3, 6, 5, 7, 4]),
      ((4, 2, 0, 1), [0, 1, 2, 3, 7, 5, 4, 6]),
      ((4, 2, 1, 0), [0, 1, 2, 3, 5, 6, 4, 7]),
      ((4, 3, 0, 0), [0, 1, 2, 3, 5, 7, 6, 4]),
      ((5, 0, 0, 2), [0, 1, 2, 6, 5, 4, 3, 7]),
      ((5, 0, 1, 1), [0, 1, 2, 3, 7, 4, 5, 6]),
      ((5, 0, 2, 0), [0, 1, 2, 3, 6, 5, 4, 7]),
      ((5, 1, 0, 1), [0, 1, 2, 3, 7, 6, 4, 5]),
      ((5, 1, 1, 0), [0, 1, 2, 3, 4, 7, 5, 6]),
      ((5, 2, 0, 0), [0, 1, 2, 3, 4, 6, 5, 7]),
      ((6, 0, 0, 1), [0, 1, 2, 3, 7, 6, 5, 4]),
      ((6, 0, 1, 0), [0, 1, 2, 3, 4, 7, 6, 5]),
      ((6, 1, 0, 0), [0, 1, 2, 3, 4, 5, 7, 6]),
      ((7, 0, 0, 0), [0, 1, 2, 3, 4, 5, 6, 7])]
  | _ => []

/-- The list with `c.1` ones, `c.2.1` twos, `c.2.2.1` threes and `c.2.2.2` fours. -/
def mk (c : ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  List.replicate c.1 1 ++ List.replicate c.2.1 2 ++ List.replicate c.2.2.1 3 ++ List.replicate c.2.2.2 4

/-- Boolean form of `divisorCondition` for a list; divisors of `n > 0` are at most `n`. -/
def divB (n : ℕ) (l : List ℕ) : Bool :=
  (List.range (n + 1)).all fun d => d == 0 || n % d != 0 || decide ((l.filter fun s => decide (d ∣ s)).length ≤ n - d)

/-- The tabulated vertex order for `c` is a permutation of `range n` whose steps have the counts `c`. -/
def checkW (n : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : Bool :=
  match (tbl n).lookup c with
  | some w => w.isPerm (List.range n) && (steps n w).isPerm (mk c)
  | none => false

/-- Every admissible count vector satisfying the divisor condition has a valid table entry. -/
def okB (n : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : Bool :=
  if 0 < n ∧ c.1 + c.2.1 + c.2.2.1 + c.2.2.2 = n - 1 ∧ (mk c).all (fun s => decide (s ≤ n / 2)) = true ∧ divB n (mk c) = true
  then checkW n c else true

theorem allOk : ∀ n < 9, ∀ a < 8, ∀ b < 8, ∀ c < 8, ∀ e < 8, okB n (a, b, c, e) = true := by
  decide +kernel

theorem res_of_dvd {n d a b : ℕ} (ha : a < n) (hb : b < n) (hdn : d ∣ n) (h : d ∣ edgeType n a b) :
    a % d = b % d := by
  have hdist : d ∣ Nat.dist a b := by
    unfold edgeType at h
    rcases min_choice (Nat.dist a b) (n - Nat.dist a b) with h' | h'
    · rwa [h'] at h
    · rw [h'] at h
      have hle : Nat.dist a b ≤ n := by unfold Nat.dist; omega
      have := Nat.dvd_sub hdn h
      rwa [Nat.sub_sub_self hle] at this
  unfold Nat.dist at hdist
  rcases le_total a b with hab | hab
  · rw [Nat.sub_eq_zero_of_le hab, zero_add] at hdist
    exact (Nat.modEq_iff_dvd' hab).mpr hdist
  · rw [Nat.sub_eq_zero_of_le hab, add_zero] at hdist
    exact ((Nat.modEq_iff_dvd' hab).mpr hdist).symm

theorem count_le (n d : ℕ) (hdn : d ∣ n) : ∀ w : List ℕ, (∀ x ∈ w, x < n) →
    ((steps n w).filter (fun s => decide (d ∣ s))).length + (w.map (· % d)).toFinset.card ≤ w.length
  | [], _ => by simp [steps]
  | [a], _ => by simp [steps]
  | a :: b :: t, hw => by
    have ih := count_le n d hdn (b :: t) (fun x hx => hw x (List.mem_cons_of_mem a hx))
    have hcard := Finset.card_insert_le (a % d) ((List.map (· % d) (b :: t)).toFinset)
    have hl : (a :: b :: t).length = (b :: t).length + 1 := rfl
    rw [hl, steps, List.filter_cons, List.map_cons, List.toFinset_cons]
    by_cases hdv : d ∣ edgeType n a b
    · have hr := res_of_dvd (hw a (by simp)) (hw b (by simp)) hdn hdv
      have hin : a % d ∈ (List.map (· % d) (b :: t)).toFinset := by simp [hr]
      rw [Finset.insert_eq_of_mem hin]
      simp only [hdv, decide_true, if_true, List.length_cons] at ih ⊢
      omega
    · simp only [hdv, decide_false]
      simp only [Bool.false_eq_true, if_false]
      omega

theorem fwd (n : ℕ) (hn : 0 < n) (L : Multiset ℕ) : realizable n L → divisorCondition n L := by
  rintro ⟨w, hw, rfl⟩ d hd hdn
  have hlen : w.length = n := by simpa using hw.length_eq
  have hmem : ∀ x ∈ w, x < n := fun x hx => List.mem_range.mp (hw.subset hx)
  have key := count_le n d hdn w hmem
  have hsub : Finset.range d ⊆ (w.map (· % d)).toFinset := by
    intro r hr
    rw [Finset.mem_range] at hr
    have : r ∈ w := hw.symm.subset (List.mem_range.mpr (lt_of_lt_of_le hr (Nat.le_of_dvd hn hdn)))
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨r, this, Nat.mod_eq_of_lt hr⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  rw [Multiset.filter_coe, Multiset.coe_card]
  omega

theorem repr (L : Multiset ℕ) (hL : ∀ s ∈ L, 1 ≤ s ∧ s ≤ 4) :
    L = ↑(mk (L.count 1, L.count 2, L.count 3, L.count 4)) := by
  ext a
  rw [Multiset.coe_count]
  simp only [mk, List.count_append, List.count_replicate]
  by_cases ha : 1 ≤ a ∧ a ≤ 4
  · obtain ⟨h1, h4⟩ := ha
    interval_cases a <;> simp
  · have : a ∉ L := fun h => ha (hL a h)
    rw [Multiset.count_eq_zero.mpr this]
    have h1 : a ≠ 1 := by omega
    have h2 : a ≠ 2 := by omega
    have h3 : a ≠ 3 := by omega
    have h4 : a ≠ 4 := by omega
    simp [h1.symm, h2.symm, h3.symm, h4.symm]

end OMA.A352568H1

open OMA.A352568H1 in
theorem OMA.solution : OMA.R_oeis_a352568_R1.H1 := by
  intro n hn hn8 L hcard hL
  refine ⟨fwd n hn L, fun hdc => ?_⟩
  have hL4 : ∀ s ∈ L, 1 ≤ s ∧ s ≤ 4 := fun s hs => ⟨(hL s hs).1, by have := (hL s hs).2; omega⟩
  obtain ⟨⟨a, b, c, e⟩, rfl⟩ : ∃ c, L = ↑(mk c) := ⟨_, repr L hL4⟩
  have hsum : a + b + c + e = n - 1 := by
    rw [Multiset.coe_card] at hcard
    simpa [mk, Nat.add_assoc] using hcard
  have hok := allOk n (by omega) a (by omega) b (by omega) c (by omega) e (by omega)
  have hall : (mk (a, b, c, e)).all (fun s => decide (s ≤ n / 2)) = true := by
    rw [List.all_eq_true]
    intro s hs
    exact decide_eq_true (hL s (Multiset.mem_coe.mpr hs)).2
  have hdiv : divB n (mk (a, b, c, e)) = true := by
    rw [divB, List.all_eq_true]
    intro d hd
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · simp [h0]
    by_cases hnd : n % d = 0
    · have := hdc d hpos (Nat.dvd_of_mod_eq_zero hnd)
      rw [Multiset.filter_coe, Multiset.coe_card] at this
      simp [this]
    · simp [hnd]
  rw [okB, if_pos ⟨hn, hsum, hall, hdiv⟩, checkW] at hok
  split at hok
  · next w _ =>
    rw [Bool.and_eq_true, List.isPerm_iff, List.isPerm_iff] at hok
    exact ⟨w, hok.1, Multiset.coe_eq_coe.mpr hok.2⟩
  · exact absurd hok (by simp)
