import OMAStatements.S_oeis_a247556

/-!
# The gaps in the greedy difference basis A247556

Stage `k` starts with `listA k`. Every stage consumes the least missing positive
difference as its final gap, and adds at most two terms. The length of the list
minus `k + 1` therefore counts the preceding stages that added two terms.

If `d` is the least missing difference and `D` counts those two-term stages,
the final gap of the stage has value `d` at an index `j` with
`d - D ≤ 2*d - j ≤ 2*(d - D)`. The lower bound for every gap follows
unconditionally. The upper side is equivalent to `(d - D)/k` approaching zero
along a subsequence.

The construction and both conjectures are due to Thomas Ordowski, OEIS A247556
(https://oeis.org/A247556). The published Lean statement is credited to @max-otc.
-/

namespace OMA.R_oeis_a247556_R1

open OMA.S_oeis_a247556 Filter

private theorem difference_iff (L : List ℕ) (x : ℕ) :
    inS L x = true ↔ ∃ j < L.length, ∃ i < j, L.getD j 0 - L.getD i 0 = x := by
  simp [inS]

private theorem difference_of_prefix {L T : List ℕ} (h : L <+: T) {x : ℕ}
    (hx : inS L x = true) : inS T x = true := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨j, hj, i, hi, hji⟩ := (difference_iff _ _).mp hx
  apply (difference_iff _ _).mpr
  refine ⟨j, by simp; omega, i, hi, ?_⟩
  rwa [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (hi.trans hj)]

private theorem missing_above {L : List ℕ} {b x : ℕ}
    (hb : ∀ y ∈ L, y ≤ b) (hx : b < x) : inS L x = false := by
  cases h : inS L x with
  | false => rfl
  | true =>
    obtain ⟨j, hj, i, _, hji⟩ := (difference_iff _ _).mp h
    have hle := hb L[j] (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj] at hji
    omega

private theorem first_new (L R : List ℕ) (x : ℕ) :
    (L ++ x :: R).getD L.length 0 = x := by
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

private theorem second_new (L R : List ℕ) (x y : ℕ) :
    (L ++ x :: y :: R).getD (L.length + 1) 0 = y := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rfl

private theorem last_one (L : List ℕ) (x : ℕ) :
    (L ++ [x]).getD ((L ++ [x]).length - 1) 0 = x := by
  simpa only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
    using first_new L [] x

private theorem last_two (L : List ℕ) (x y : ℕ) :
    (L ++ [x,y]).getD ((L ++ [x,y]).length - 1) 0 = y := by
  have h : (L ++ [x,y]).length - 1 = L.length + 1 := by simp
  rw [h, second_new]

/-- The bounded searches in the definition succeed. In the two-term case the
first gap is itself missing, hence is at least the least missing difference. -/
private theorem step_description (L : List ℕ) (hb : ∀ y ∈ L, y ≤ L.getD (L.length - 1) 0) :
    let b := L.getD (L.length - 1) 0
    ∃ d : ℕ, 0 < d ∧ inS L d = false ∧ (∀ x, 0 < x → x < d → inS L x = true) ∧
      (stepA L = L ++ [b + d] ∨ ∃ r, d ≤ r ∧ stepA L = L ++ [b + r, b + r + d]) := by
  let b := L.getD (L.length - 1) 0
  let missing := fun x : ℕ => decide (0 < x) && !inS L x
  have hlarge : missing (b + 1) = true := by
    simp [missing, missing_above hb (Nat.lt_succ_self b)]
  obtain ⟨d, hd⟩ : ∃ d, (List.range (b + 2)).find? missing = some d := by
    cases hs : (List.range (b + 2)).find? missing with
    | some d => exact ⟨d, rfl⟩
    | none =>
      have h := List.find?_eq_none.mp hs (b + 1) (List.mem_range.mpr (by omega))
      exact (h hlarge).elim
  obtain ⟨hdm, _, hmin⟩ := List.find?_range_eq_some.mp hd
  have hd' : 0 < d ∧ inS L d = false := by simpa [missing] using hdm
  have smaller (x : ℕ) (hx : 0 < x) (hxd : x < d) : inS L x = true := by
    simpa [missing, hx] using hmin x hxd
  refine ⟨d, hd'.1, hd'.2, smaller, ?_⟩
  let indices := List.range' 1 (L.length - 1)
  let good := fun r : ℕ => indices.all fun i =>
    !inS L (b + r - L.getD i 0) && !inS L (b + r + d - L.getD i 0)
  have hdval : ((List.range (b + 2)).find? missing).getD 1 = d := by rw [hd]; rfl
  have hform : stepA L = (if indices.all (fun i => !inS L (b + d - L.getD i 0))
      then L ++ [b + d] else
        let r := ((List.range' 1 (b + 1)).find? good).getD 1
        L ++ [b + r, b + r + d]) := by
    unfold stepA
    dsimp only
    dsimp only [missing, b] at hdval
    rw [hdval]
  rw [hform]
  by_cases hsingle : indices.all (fun i => !inS L (b + d - L.getD i 0)) = true
  · exact Or.inl (if_pos hsingle)
  · rw [if_neg hsingle]
    have hlen : 1 < L.length := by
      by_contra! h
      have hz : L.length - 1 = 0 := by omega
      simp [indices, hz] at hsingle
    have hsafe : good (b + 1) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have hi' := List.mem_range'_1.mp hi
      have hil : i < L.length := by omega
      have hle : L.getD i 0 ≤ b := by
        rw [List.getD_eq_getElem _ _ hil]
        exact hb _ (List.getElem_mem hil)
      change (!inS L (b + (b + 1) - L.getD i 0) &&
        !inS L (b + (b + 1) + d - L.getD i 0)) = true
      rw [missing_above hb (show b < b + (b + 1) - L.getD i 0 by omega),
        missing_above hb (show b < b + (b + 1) + d - L.getD i 0 by omega)]
      rfl
    obtain ⟨r, hr⟩ : ∃ r, (List.range' 1 (b + 1)).find? good = some r := by
      cases hs : (List.range' 1 (b + 1)).find? good with
      | some r => exact ⟨r, rfl⟩
      | none =>
        have h := List.find?_eq_none.mp hs (b + 1) (List.mem_range'_1.mpr (by omega))
        exact (h hsafe).elim
    obtain ⟨hrg, hrmem, _⟩ := List.find?_range'_eq_some.mp hr
    have hrpos : 0 < r := (List.mem_range'_1.mp hrmem).1
    have hlast := List.all_eq_true.mp hrg (L.length - 1) (List.mem_range'_1.mpr (by omega))
    have hrmiss : inS L r = false := by
      have := (Bool.and_eq_true_iff.mp hlast).1
      simpa [← show L.getD (L.length - 1) 0 = b from rfl] using this
    refine Or.inr ⟨r, ?_, ?_⟩
    · by_contra! h
      have hused := smaller r hrpos h
      simp [hrmiss] at hused
    · change L ++ [b + ((List.range' 1 (b + 1)).find? good).getD 1,
          b + ((List.range' 1 (b + 1)).find? good).getD 1 + d] = _
      rw [hr]
      rfl

private theorem stage_bounds (k : ℕ) :
    k + 1 ≤ (listA k).length ∧ (listA k).length ≤ 2*k + 1 ∧
    ∀ y ∈ listA k, y ≤ (listA k).getD ((listA k).length - 1) 0 := by
  induction k with
  | zero => simp [listA]
  | succ k ih =>
    obtain ⟨hlo, hhi, hmax⟩ := ih
    obtain ⟨d, _, _, _, hstep⟩ := step_description (listA k) hmax
    change _ ≤ (stepA (listA k)).length ∧ _
    simp only [listA] at *
    rcases hstep with h | ⟨r, _, h⟩
    · rw [h, last_one]
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.mem_append, List.mem_singleton]
      refine ⟨by omega, by omega, ?_⟩
      rintro y (hy | rfl)
      · exact (hmax y hy).trans (Nat.le_add_right _ _)
      · exact le_rfl
    · rw [h, last_two]
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨by omega, by omega, ?_⟩
      rintro y (hy | rfl | rfl)
      · have := hmax y hy
        omega
      · omega
      · exact le_rfl

private theorem stage_prefix_succ (k : ℕ) : listA k <+: listA (k+1) := by
  obtain ⟨d, _, _, _, h | ⟨r, _, h⟩⟩ :=
    step_description (listA k) (stage_bounds k).2.2
  · exact ⟨_, h.symm⟩
  · exact ⟨_, h.symm⟩

private theorem stage_prefix {k m : ℕ} (h : k ≤ m) : listA k <+: listA m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (stage_prefix_succ m)

private theorem prefix_value {L T : List ℕ} (h : L <+: T) {n : ℕ} (hn : n < L.length) :
    L.getD n 0 = T.getD n 0 := by
  obtain ⟨R, rfl⟩ := h
  exact (List.getD_append _ _ _ _ hn).symm

private theorem a_on_stage {n k : ℕ} (hn : n < (listA k).length) :
    a n = (listA k).getD n 0 := by
  rcases le_total (n + 1) k with h | h
  · exact prefix_value (stage_prefix h) (by have := (stage_bounds (n+1)).1; omega)
  · exact (prefix_value (stage_prefix h) hn).symm

/-- Every stage installs its selected difference and preserves all old differences. -/
theorem covered_through (k x : ℕ) (hx : 0 < x) (hxk : x ≤ k) :
    inS (listA k) x = true := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    have hlen := (stage_bounds k).1
    obtain ⟨d, hd, hmissing, hmin, hstep⟩ :=
      step_description (listA k) (stage_bounds k).2.2
    have hdk : k < d := by
      by_contra! h
      have := ih d hd h
      simp_all
    rcases lt_or_eq_of_le (show x ≤ d by omega) with h | rfl
    · exact difference_of_prefix (stage_prefix_succ k) (hmin x hx h)
    · apply (difference_iff _ _).mpr
      change ∃ j < (stepA (listA k)).length, ∃ i < j, _
      rcases hstep with h | ⟨r, _, h⟩
      · simp only [listA] at ⊢
        rw [h]
        refine ⟨(listA k).length, by simp, (listA k).length - 1, by omega, ?_⟩
        rw [first_new, List.getD_append _ _ _ _ (by omega)]
        omega
      · simp only [listA] at ⊢
        rw [h]
        refine ⟨(listA k).length + 1, by simp, (listA k).length, by omega, ?_⟩
        rw [second_new, first_new]
        omega

/-- At the final gap of a stage equality holds with the least missing
difference. Every other gap in that stage is at least as large. -/
theorem stage_gaps (k : ℕ) :
    ∃ d, k < d ∧ inS (listA k) d = false ∧
      (∀ x, 0 < x → inS (listA k) x = false → d ≤ x) ∧
      ∃ j, (listA k).length ≤ j + 1 ∧ j ≤ (listA k).length ∧
        (listA (k+1)).length = j + 2 ∧ a j + d = a (j+1) ∧
        ∀ n, (listA k).length ≤ n + 1 → n ≤ j → a n + d ≤ a (n+1) := by
  let l := (listA k).length
  let b := (listA k).getD (l - 1) 0
  have hl : 0 < l := (Nat.zero_lt_succ k).trans_le (stage_bounds k).1
  have hprev : a (l - 1) = b := a_on_stage (k := k) (by change l - 1 < l; omega)
  obtain ⟨d, hd, hmiss, hmin, hstep⟩ := step_description (listA k) (stage_bounds k).2.2
  have hdk : k < d := by
    by_contra! hc
    have := covered_through k d hd hc
    simp_all
  refine ⟨d, hdk, hmiss, ?_, ?_⟩
  · intro x hx hxm
    by_contra! hc
    have := hmin x hx hc
    simp_all
  · rcases hstep with h | ⟨r, hdr, h⟩
    · change listA (k+1) = listA k ++ [b+d] at h
      have hlen : (listA (k+1)).length = l + 1 := by rw [h]; simp [l]
      have hnext : a l = b + d := by
        rw [a_on_stage (k := k+1) (by omega), h]
        exact first_new _ _ _
      have heq : a (l-1) + d = a ((l-1)+1) := by
        rw [show l - 1 + 1 = l by omega, hprev, hnext]
      refine ⟨l-1, by change l ≤ l - 1 + 1; omega, by change l - 1 ≤ l; omega,
        by omega, heq, ?_⟩
      intro n hn hj
      change l ≤ n + 1 at hn
      obtain rfl : n = l-1 := by omega
      exact heq.le
    · change listA (k+1) = listA k ++ [b+r, b+r+d] at h
      have hlen : (listA (k+1)).length = l + 2 := by rw [h]; simp [l]
      have hnext : a l = b + r := by
        rw [a_on_stage (k := k+1) (by omega), h]
        exact first_new _ _ _
      have hlast : a (l+1) = b + r + d := by
        rw [a_on_stage (k := k+1) (by omega), h]
        exact second_new _ _ _ _
      refine ⟨l, by change l ≤ l + 1; omega, le_rfl, hlen, by rw [hnext, hlast], ?_⟩
      intro n hn hj
      change l ≤ n + 1 at hn
      rcases (show n = l - 1 ∨ n = l by omega) with rfl | rfl
      · rw [show l - 1 + 1 = l by omega, hprev, hnext]
        omega
      · rw [hnext, hlast]

private theorem stage_of_gap (n : ℕ) :
    ∃ k, (listA k).length ≤ n + 1 ∧ n + 1 < (listA (k+1)).length := by
  have aux (m : ℕ) : n + 1 < (listA m).length →
      ∃ k, (listA k).length ≤ n + 1 ∧ n + 1 < (listA (k+1)).length := by
    induction m with
    | zero => simp [listA]
    | succ m ih =>
      intro h
      by_cases hm : n + 1 < (listA m).length
      · exact ih hm
      · exact ⟨m, by omega, h⟩
  exact aux (n+2) (by have := (stage_bounds (n+2)).1; omega)

/-- The gap at index n is at least (n+1)/2 for every n, including the initial gap. -/
theorem gap_lower (n : ℕ) : 2 * a n + (n+1) ≤ 2 * a (n+1) := by
  obtain ⟨k, hn₁, hn₂⟩ := stage_of_gap n
  obtain ⟨d, hd, _, _, j, _, hj, hlen, _, hall⟩ := stage_gaps k
  have h := hall n hn₁ (by omega)
  have := (stage_bounds k).2.1
  omega

/-- Counting the extra term in each two-term stage gives the total number of
such stages directly from the length of the greedy list. -/
theorem double_stage_count (k : ℕ) :
    ((Finset.range k).filter fun i => (listA (i + 1)).length = (listA i).length + 2).card =
      (listA k).length - (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlo := (stage_bounds k).1
    obtain ⟨_, _, _, _, j, hj₁, hj₂, hlen, _, _⟩ := stage_gaps k
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : (listA (k + 1)).length = (listA k).length + 2
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [if_neg h, ih]
      omega

/-- At arbitrarily late stages a positive unused difference is close to the
number of preceding two-term stages, with error arbitrarily small relative to
the stage number. -/
def H1 : Prop := ∀ q N : ℕ, ∃ k ≥ N, ∃ d : ℕ, 0 < d ∧ inS (listA k) d = false ∧
    q * (d - ((Finset.range k).filter fun i =>
      (listA (i + 1)).length = (listA i).length + 2).card) ≤ k

/-- The proposed growth relative to the shifted Mian–Chowla sequence. -/
def H2 : Prop := Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => Real.log (Real.log n) * (B n : ℝ))

/-- The cofinal counting condition is necessary and sufficient for the upper
side of the proposed liminf. -/
theorem upper_gaps_iff : H1 ↔ ∀ ε : ℝ, 0 < ε →
    ∃ᶠ n : ℕ in atTop, ((a (n+1) : ℝ) - a n) / n < 1/2 + ε := by
  constructor
  · intro h ε hε
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
    have hqε := (div_lt_iff₀ hε).mp hq
    apply frequently_atTop.mpr
    intro N
    obtain ⟨k, hk, x, hx, hxm, hqx⟩ := h q (max N 1)
    obtain ⟨d, hd, _, hmin, j, hj₁, _, _, hgap, _⟩ := stage_gaps k
    let D := (listA k).length - (k + 1)
    have hlo := (stage_bounds k).1
    have hhi := (stage_bounds k).2.1
    have hD : D ≤ k := by dsimp [D]; omega
    have hlen : (listA k).length = k + 1 + D := by dsimp [D]; omega
    have hdle := hmin x hx hxm
    rw [double_stage_count] at hqx
    have hsmall : q * (d - D) ≤ j := by
      change q * (x - D) ≤ k at hqx
      exact (Nat.mul_le_mul_left q (Nat.sub_le_sub_right hdle D)).trans (by omega)
    have herr : 2 * d ≤ j + 2 * (d - D) := by omega
    have hδ : (0 : ℝ) < (d - D : ℕ) := by exact_mod_cast (show 0 < d - D by omega)
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hsmall' : (q : ℝ) * (d - D : ℕ) ≤ (j : ℝ) := by exact_mod_cast hsmall
    have hδj : ((d - D : ℕ) : ℝ) < ε * j := by
      nlinarith only [mul_lt_mul_of_pos_right hqε hδ,
        mul_le_mul_of_nonneg_left hsmall' hε.le]
    have herr' : (2:ℝ)*d ≤ j + 2*((d-D : ℕ) : ℝ) := by exact_mod_cast herr
    have hgap' : (a j : ℝ) + d = a (j+1) := by exact_mod_cast hgap
    refine ⟨j, by omega, (div_lt_iff₀ hjpos).mpr ?_⟩
    linarith only [hδj, herr', hgap']
  · intro h q N
    let t : ℝ := 6 * ((q : ℝ) + 1)
    have ht : 0 < t := by dsimp [t]; positivity
    obtain ⟨n, hn, hratio⟩ := frequently_atTop.mp (h (1/t) (by positivity)) (2*N + 3)
    obtain ⟨k, hn₁, hn₂⟩ := stage_of_gap n
    obtain ⟨d, hd, hmiss, _, j, _, hj, hlen, _, hall⟩ := stage_gaps k
    have hgap := hall n hn₁ (by omega)
    have hlo := (stage_bounds k).1
    have hhi := (stage_bounds k).2.1
    let D := (listA k).length - (k+1)
    have hD : D ≤ k := by dsimp [D]; omega
    have hlen' : (listA k).length = k + 1 + D := by dsimp [D]; omega
    have herr : (d - D) + n + 2 * a n ≤ 2 * a (n+1) := by omega
    have herr' : ((d-D : ℕ) : ℝ) + n + 2*(a n : ℝ) ≤ 2*(a (n+1) : ℝ) := by
      exact_mod_cast herr
    have hnk : (n : ℝ) ≤ 3*k := by exact_mod_cast (show n ≤ 3*k by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hmul : ((a (n+1) : ℝ) - a n - n/2) * t < n := by
      apply (lt_div_iff₀ ht).mp
      calc
        (a (n+1) : ℝ) - a n - n/2 < (1/2 + 1/t) * n - n/2 :=
          sub_lt_sub_right ((div_lt_iff₀ hnpos).mp hratio) _
        _ = n / t := by ring
    refine ⟨k, by omega, d, by omega, hmiss, ?_⟩
    rw [double_stage_count]
    change q * (d - D) ≤ k
    have hbound := mul_le_mul_of_nonneg_right herr' ht.le
    dsimp [t] at hmul hbound
    have hresult : (q : ℝ) * (d-D : ℕ) ≤ (k : ℝ) := by
      nlinarith only [hbound, hmul, hnk, Nat.cast_nonneg (α := ℝ) (d-D)]
    exact_mod_cast hresult

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247556.main := by
  intro hcount hgrowth
  refine ⟨fun ε hε => ⟨?_, upper_gaps_iff.mp hcount ε hε⟩, hgrowth⟩
  apply eventually_atTop.mpr
  refine ⟨1, ?_⟩
  intro n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlower : 2 * (a n : ℝ) + ((n : ℝ) + 1) ≤ 2 * a (n+1) := by
    exact_mod_cast gap_lower n
  apply (lt_div_iff₀ hnpos).mpr
  nlinarith only [hlower, mul_pos hε hnpos]

end OMA.R_oeis_a247556_R1
