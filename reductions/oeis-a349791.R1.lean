import OMAStatements.S_oeis_a349791

-- Reduction oeis-a349791.R1 of A349791: a(n) is the median of the primes between n^2 and (n+1)^2.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a349791_R1

open Filter
open OMA.S_oeis_a349791 (a primesBetween)
open scoped Classical

-- Lower estimate for the total number of primes in a square interval.
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
  (1 - δ) * ((n : ℝ) / Real.log n) ≤ ((primesBetween n).length : ℝ)

-- Each outer portion has a uniform upper bound below half the expected total.
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, c < 1 / 2 ∧
  ∀ᶠ n : ℕ in atTop,
    let x : ℝ := n
    let L := primesBetween n
    let lo := x ^ 2 + (1 - ε) * x
    let hi := x ^ 2 + (1 + ε) * x
    ((L.filter fun p : ℕ => (p : ℝ) ≤ lo).length : ℝ) ≤ c * (x / Real.log x) ∧
    ((L.filter fun p : ℕ => hi ≤ (p : ℝ)).length : ℝ) ≤ c * (x / Real.log x)

lemma count_le_of_getElem_le {β : Type*} [LinearOrder β]
    {key : ℕ → β} (hkey : Monotone key) {l : List ℕ} {i : ℕ} {lo : β}
    (hs : l.SortedLE) (hi : i < l.length) (hx : key l[i] ≤ lo) :
    i + 1 ≤ (l.filter (fun x => key x ≤ lo)).length := by
  have hfilter : (l.take (i + 1)).filter (fun x => key x ≤ lo) = l.take (i + 1) := by
    apply List.filter_eq_self.mpr
    intro x hxmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxmem
    rw [List.getElem_take]
    have hjle : j ≤ i := by
      rw [List.length_take] at hj
      omega
    exact decide_eq_true (le_trans (hkey (hs.getElem_le_getElem_of_le (hj := hi) hjle)) hx)
  have hsub := (List.take_sublist (i + 1) l).filter (fun x => key x ≤ lo)
  rw [hfilter] at hsub
  simpa [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length)] using hsub.length_le

lemma count_ge_of_le_getElem {β : Type*} [LinearOrder β]
    {key : ℕ → β} (hkey : Monotone key) {l : List ℕ} {i : ℕ} {hi : β}
    (hs : l.SortedLE) (hj : i < l.length) (hx : hi ≤ key l[i]) :
    l.length - i ≤ (l.filter (fun x => hi ≤ key x)).length := by
  have hfilter : (l.drop i).filter (fun x => hi ≤ key x) = l.drop i := by
    apply List.filter_eq_self.mpr
    intro x hxmem
    obtain ⟨j, hidx, rfl⟩ := List.mem_iff_getElem.mp hxmem
    rw [List.getElem_drop]
    exact decide_eq_true (le_trans hx (hkey (hs.getElem_le_getElem_of_le (by omega))))
  have hsub := (List.drop_sublist i l).filter (fun x => hi ≤ key x)
  rw [hfilter] at hsub
  simpa using hsub.length_le

lemma central_getD_between {β : Type*} [LinearOrder β]
    {key : ℕ → β} (hkey : Monotone key) {l : List ℕ} {lo hi : β} (hs : l.SortedLE)
    (hlo : 2 * (l.filter (fun x => key x ≤ lo)).length < l.length)
    (hhi : 2 * (l.filter (fun x => hi ≤ key x)).length < l.length) :
    (lo < key (l.getD ((l.length - 1) / 2) 0) ∧ key (l.getD ((l.length - 1) / 2) 0) < hi) ∧
    (lo < key (l.getD (l.length / 2) 0) ∧ key (l.getD (l.length / 2) 0) < hi) := by
  have bound (i : ℕ) (hil : (l.length - 1) / 2 ≤ i) (hir : i ≤ l.length / 2) :
      lo < key (l.getD i 0) ∧ key (l.getD i 0) < hi := by
    have hiidx : i < l.length := by omega
    rw [List.getD_eq_getElem l 0 hiidx]
    constructor
    · by_contra! h
      have hcount := count_le_of_getElem_le hkey hs hiidx h
      omega
    · by_contra! h
      have hcount := count_ge_of_le_getElem hkey hs hiidx h
      omega
  exact ⟨bound _ le_rfl (by omega), bound _ (by omega) le_rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349791.main := by
  intro hTotal hTail
  apply Metric.tendsto_nhds.2
  intro e he
  let ε := min (e / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεOne : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεe : ε < e := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨c, hc, hTails⟩ := hTail ε hε hεOne
  let δ := (1 - 2 * c) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [hTotal δ hδ, hTails, eventually_ge_atTop (2 : ℕ)] with n hN hTailN hn
  let x : ℝ := n
  let L := primesBetween n
  let lo := x ^ 2 + (1 - ε) * x
  let hi := x ^ 2 + (1 + ε) * x
  let scale := x / Real.log x
  have hxOne : 1 < x := by
    change (1 : ℝ) < (n : ℝ)
    exact_mod_cast (show 1 < n by omega)
  have hx : 0 < x := zero_lt_one.trans hxOne
  have hScale : 0 < scale := div_pos hx (Real.log_pos hxOne)
  change (1 - δ) * scale ≤ (L.length : ℝ) at hN
  change ((L.filter fun p : ℕ => (p : ℝ) ≤ lo).length : ℝ) ≤ c * scale ∧
    ((L.filter fun p : ℕ => hi ≤ (p : ℝ)).length : ℝ) ≤ c * scale at hTailN
  have hWindow : 2 * (c * scale) < (L.length : ℝ) := calc
    2 * (c * scale) = (2 * c) * scale := by ring
    _ < (1 - δ) * scale := mul_lt_mul_of_pos_right (by dsimp [δ]; linarith) hScale
    _ ≤ (L.length : ℝ) := hN
  have hLow : 2 * (L.filter fun p : ℕ => (p : ℝ) ≤ lo).length < L.length := by
    exact_mod_cast (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hTailN.1 (by norm_num : (0 : ℝ) ≤ 2)) hWindow)
  have hHigh : 2 * (L.filter fun p : ℕ => hi ≤ (p : ℝ)).length < L.length := by
    exact_mod_cast (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hTailN.2 (by norm_num : (0 : ℝ) ≤ 2)) hWindow)
  have hMedian : lo < (a n : ℝ) ∧ (a n : ℝ) < hi := by
    have hSorted : L.SortedLE := by
      unfold L primesBetween
      exact (Finset.pairwise_sort _ _).sortedLE
    obtain ⟨⟨hloLeft, hhiLeft⟩, ⟨hloRight, hhiRight⟩⟩ :=
      central_getD_between (Nat.mono_cast (α := ℝ)) hSorted hLow hHigh
    have hMean : (a n : ℝ) =
        ((L.getD ((L.length - 1) / 2) 0 : ℝ) + (L.getD (L.length / 2) 0 : ℝ)) / 2 := by
      simp [a, L]
    rw [hMean]
    constructor <;> linarith
  have hLower : x + (1 - ε) < (a n : ℝ) / x := by
    apply (lt_div_iff₀ hx).2
    simpa only [lo, add_mul, pow_two] using hMedian.1
  have hUpper : (a n : ℝ) / x < x + (1 + ε) := by
    apply (div_lt_iff₀ hx).2
    simpa only [hi, add_mul, pow_two] using hMedian.2
  rw [Real.dist_eq]
  change |(a n : ℝ) / x - x - 1| < e
  exact abs_lt.2 ⟨by linarith only [hLower, hεe], by linarith only [hUpper, hεe]⟩

end OMA.R_oeis_a349791_R1
