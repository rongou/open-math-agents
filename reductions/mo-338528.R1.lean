import OMAStatements.S_mo_338528

/-!
MathOverflow 338528, the greedy no-three-in-line sequence A236266.
The upper bound of two occurrences is recorded by Alois P. Heinz in OEIS A236266.
The same reasoning applies to all rational slopes, so the graph eventually
leaves each fixed-width strip having rational slope. Double counting the horizontal
and slope-1/2 intercepts also gives infinitely many i with 5i ≤ 8u(i) + 4.
Counting the excess of the paired heights u(i) and i+C-u(i) across twelve
consecutive blocks gives infinitely many i with 469i ≤ 468u(i) + 240.
The two residuals ask for a first visit to every row and a return after its first visit.
The complete conjecture remains open.

Sources: https://mathoverflow.net/questions/338528 and https://oeis.org/A236266.
The auxiliary growth estimate is an independent double-counting argument.
-/

namespace ParallelMO338528

open OMA.S_mo_338528

private def bad (n j i m : ℕ) : Prop :=
  ((u j : ℤ) - u i) * ((n : ℤ) - j) = ((m : ℤ) - u j) * ((j : ℤ) - i)

private def admissible (n : ℕ) := {m : ℕ | ∀ j < n, ∀ i < j, ¬ bad n j i m}

private theorem u_eq (n : ℕ) : u n = sInf (admissible n) := by rw [u]; rfl

private noncomputable def blockedHeight (n : ℕ) (p : Σ _ : ℕ, ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ m, bad n p.1 p.2 m then h.choose else 0

private def earlierPairs (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range n).sigma fun j => Finset.range j

private theorem blocked_of_bad {n j i m : ℕ} (hj : j < n) (hi : i < j) (h : bad n j i m) :
    m ∈ (earlierPairs n).image (blockedHeight n) := by
  have hex : ∃ t, bad n j i t := ⟨m, h⟩
  refine Finset.mem_image.mpr ⟨⟨j, i⟩, ?_, ?_⟩
  · simpa [earlierPairs] using And.intro hj hi
  · simp only [blockedHeight, dif_pos hex]
    have h' := hex.choose_spec
    have hd : (j : ℤ) - i ≠ 0 := sub_ne_zero_of_ne (by exact_mod_cast hi.ne')
    have hx : (hex.choose : ℤ) - u j = (m : ℤ) - u j :=
      mul_right_cancel₀ hd (h'.symm.trans h)
    omega

private theorem admissible_of_not_blocked {n m : ℕ}
    (h : m ∉ (earlierPairs n).image (blockedHeight n)) : m ∈ admissible n :=
  fun _ hj _ hi hm => h (blocked_of_bad hj hi hm)

private theorem noThree (n j i : ℕ) (hj : j < n) (hi : i < j) : ¬ bad n j i (u n) := by
  obtain ⟨m, hm⟩ := ((Finset.finite_toSet ((earlierPairs n).image (blockedHeight n)))).exists_notMem
  have hs : sInf (admissible n) ∈ admissible n :=
    Nat.sInf_mem ⟨m, admissible_of_not_blocked hm⟩
  rw [u_eq]
  exact hs j hj i hi

/-- The n-th entry is at most the number of pairs of earlier entries. -/
theorem quadratic_upper_bound (n : ℕ) : u n ≤ n.choose 2 := by
  have sub : Finset.range (u n) ⊆ (earlierPairs n).image (blockedHeight n) := by
    intro m hm
    by_contra h
    have upper := Nat.sInf_le (admissible_of_not_blocked h)
    rw [← u_eq] at upper
    exact (Finset.mem_range.mp hm).not_ge upper
  calc
    u n = (Finset.range (u n)).card := (Finset.card_range _).symm
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (earlierPairs n).card := Finset.card_image_le
    _ = n.choose 2 := by simp [earlierPairs, Finset.card_sigma, Finset.sum_range_id, Nat.choose_two_right]

private theorem small_of_no_three (s : Set ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k → False) :
    s.Finite ∧ s.ncard ≤ 2 := by
  classical
  by_cases hs : s.Nonempty
  · let i := sInf s
    have hi : i ∈ s := Nat.sInf_mem hs
    let rest := s \ {i}
    by_cases hr : rest.Nonempty
    · let j := sInf rest
      have hj : j ∈ rest := Nat.sInf_mem hr
      have hij : i < j := lt_of_le_of_ne (Nat.sInf_le hj.1) (Ne.symm hj.2)
      have sub : s ⊆ {i, j} := by
        intro k hk
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra! hne
        have hkr : k ∈ rest := ⟨hk, hne.1⟩
        exact h i hi j hj.1 k hk hij (lt_of_le_of_ne (Nat.sInf_le hkr) hne.2.symm)
      exact ⟨(Set.toFinite _).subset sub,
        (Set.ncard_le_ncard sub).trans (by simp [Set.ncard_pair hij.ne])⟩
    · have sub : s ⊆ {i} := by
        intro k hk
        by_contra hn
        exact hr ⟨k, hk, hn⟩
      exact ⟨(Set.finite_singleton i).subset sub, (Set.ncard_le_ncard sub).trans (by simp)⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

/-- Every nonvertical integral affine line meets the graph at most twice. -/
theorem line_fibers (a b c : ℤ) (ha : a ≠ 0) :
    {n : ℕ | a * u n - b * n = c}.Finite ∧
      {n : ℕ | a * u n - b * n = c}.ncard ≤ 2 := by
  apply small_of_no_three
  intro i hi j hj n hn hij hjn
  apply noThree n j i hjn hij
  change a * u i - b * i = c at hi
  change a * u j - b * j = c at hj
  change a * u n - b * n = c at hn
  unfold bad
  apply mul_left_cancel₀ ha
  linear_combination ((n : ℤ) - j) * (hj - hi) - ((j : ℤ) - i) * (hn - hj)

/-- Any finite collection of integral intercepts contains at most two indices per intercept. -/
theorem intercept_count (a b : ℤ) (ha : a ≠ 0) (offsets : Finset ℤ) :
    let f (n : ℕ) := a * u n - b * n
    (f ⁻¹' (offsets : Set ℤ)).ncard ≤ 2 * offsets.card := by
  classical
  let f (n : ℕ) : ℤ := a * u n - b * n
  have hf : (f ⁻¹' (offsets : Set ℤ)).Finite :=
    offsets.finite_toSet.preimage' fun c _ => (line_fibers a b c ha).1
  change (f ⁻¹' (offsets : Set ℤ)).ncard ≤ _
  rw [Set.ncard_eq_toFinset_card _ hf]
  apply Finset.card_le_mul_card_image_of_maps_to (f := f)
  · intro n hn
    exact hf.mem_toFinset.mp hn
  · intro c _
    rw [← Set.ncard_coe_finset]
    have sub : ((hf.toFinset.filter fun n => f n = c) : Set ℕ) ⊆ {n | f n = c} :=
      fun n hn => (Finset.mem_filter.mp hn).2
    exact (Set.ncard_le_ncard sub (line_fibers a b c ha).1).trans (line_fibers a b c ha).2

/-- In particular, each nonnegative value occurs at most twice. -/
theorem at_most_twice (v : ℕ) : {n : ℕ | u n = v}.Finite ∧ {n : ℕ | u n = v}.ncard ≤ 2 := by
  simpa using line_fibers 1 0 v one_ne_zero

/-- The sequence eventually leaves every fixed-width strip of rational slope. -/
theorem escapes_rational_strip (a b : ℤ) (ha : a ≠ 0) :
    Filter.Tendsto (fun n : ℕ => |a * u n - b * n|) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro C
  let f (n : ℕ) : ℤ := a * u n - b * n
  have finite : (f ⁻¹' Set.Icc (-C) C).Finite :=
    (Set.finite_Icc _ _).preimage' fun c _ => (line_fibers a b c ha).1
  obtain ⟨N, hN⟩ := finite.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra! hC
  have hmem : n ∈ f ⁻¹' Set.Icc (-C) C := by
    change -C ≤ f n ∧ f n ≤ C
    exact ⟨(abs_lt.mp hC).1.le, (abs_lt.mp hC).2.le⟩
  have := hN hmem
  omega

private theorem large_entry_in_prefix (k : ℕ) : ∃ i ≤ 2*k, k ≤ u i := by
  classical
  by_contra! h
  have sub : ∀ i ∈ Finset.range (2*k + 1), u i ∈ Finset.range k := by
    intro i hi
    exact Finset.mem_range.mpr (h i (by have := Finset.mem_range.mp hi; omega))
  have count := Finset.card_le_mul_card_image_of_maps_to sub 2 (fun c _ => by
    rw [← Set.ncard_coe_finset]
    have subset : (((Finset.range (2*k + 1)).filter (fun n => u n = c)) : Set ℕ) ⊆
        {n | u n = c} := fun _ hn => (Finset.mem_filter.mp hn).2
    exact (Set.ncard_le_ncard subset (at_most_twice c).1).trans (at_most_twice c).2)
  simp at count

/-- The graph rises arbitrarily far above the half-slope line on every tail. -/
theorem unbounded_above_half_slope (B N : ℕ) : ∃ n ≥ N, n + B < 2 * u n := by
  classical
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp (escapes_rational_strip 2 1 (by decide))) ((B : ℤ) + 1)
  let L := max N K
  let H := (Finset.range L).sup u
  obtain ⟨n, hn, hhigh⟩ := large_entry_in_prefix (H + 1)
  have hlate : L ≤ n := by
    by_contra! h
    have hle : u n ≤ H := Finset.le_sup (f := u) (Finset.mem_range.mpr h)
    omega
  have hpos : (0 : ℤ) ≤ 2 * u n - n := by omega
  have habs := hK n ((le_max_right N K).trans hlate)
  simp only [one_mul, abs_of_nonneg hpos] at habs
  exact ⟨n, (le_max_left N K).trans hlate, by omega⟩

end ParallelMO338528


namespace ParallelMO338528

open OMA.S_mo_338528 Finset

private theorem lower_sum_from_small_fibers (k : ℕ) (f : ℕ → ℕ)
    (hf : ∀ c < k, ((range (2*k)).filter fun i => f i = c).card ≤ 2) :
    k*k ≤ k + ∑ i ∈ range (2*k), f i := by
  let S := range (2*k)
  have level (r : ℕ) (hr : r < k) : 2*k ≤ (S.filter (fun i => r < f i)).card + 2*(r+1) := by
    have mapsto : ∀ i ∈ S.filter (fun i => f i ≤ r), f i ∈ range (r+1) := by
      intro i hi
      exact mem_range.mpr (by have := (mem_filter.mp hi).2; omega)
    have low := card_le_mul_card_image_of_maps_to mapsto 2 (fun c hc => by
      apply le_trans _ (hf c (by have := mem_range.mp hc; omega))
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩)
    have partition := card_filter_add_card_filter_not (s := S) (fun i => f i ≤ r)
    simp only [not_le, S, card_range] at partition low ⊢
    omega
  have counted := sum_le_sum (s := range k) (fun r hr => level r (mem_range.mp hr))
  have cap : (∑ r ∈ range k, (S.filter (fun i => r < f i)).card) ≤ ∑ i ∈ S, f i := by
    calc
      _ = ∑ r ∈ range k, ∑ i ∈ S, if r < f i then 1 else 0 := by simp
      _ = ∑ i ∈ S, ∑ r ∈ range k, if r < f i then 1 else 0 := sum_comm
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        simpa using (card_le_card (show ((range k).filter fun r => r < f i) ⊆ range (f i) from
          fun r hr => mem_range.mpr (mem_filter.mp hr).2))
  have arith : 2 * (∑ r ∈ range k, r) + k = k*k := by
    have h := sum_range_id_mul_two k
    cases k with
    | zero => simp
    | succ k => simp at h ⊢; nlinarith
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, mul_one] at counted
  change k*k ≤ k + ∑ i ∈ S, f i
  nlinarith

private theorem twice_fiber_sum_lower (k : ℕ) (f : ℕ → ℕ)
    (hf : ∀ c, ((range (2*k)).filter fun i => f i = c).card ≤ 2) :
    k*k ≤ k + ∑ i ∈ range (2*k), f i := by
  exact lower_sum_from_small_fibers k f (fun c _ => hf c)

/-- The maximum half-slope intercept on the first 2k indices grows at least as k/2 - 1. -/
theorem prefix_half_slope (k : ℕ) (hk : 0 < k) :
    ∃ i < 2*k, i + i + k ≤ 4*u i + 2 := by
  classical
  let s := range (2*k)
  let f (i : ℕ) := (2 : ℤ) * u i - i
  have nonempty : s.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image f nonempty
  let M := f j
  let g (i : ℕ) := (M - f i).toNat
  have hg (i : ℕ) (hi : i ∈ s) : (g i : ℤ) = M - f i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmax _ hi))
  have hU := twice_fiber_sum_lower k u (fun c => by
    rw [← Set.ncard_coe_finset]
    have sub : (((range (2*k)).filter fun i => u i = c) : Set ℕ) ⊆ {i | u i = c} :=
      fun _ hi => (mem_filter.mp hi).2
    exact (Set.ncard_le_ncard sub (at_most_twice c).1).trans (at_most_twice c).2)
  have hG := twice_fiber_sum_lower k g (fun c => by
    rw [← Set.ncard_coe_finset]
    have sub : (((range (2*k)).filter fun i => g i = c) : Set ℕ) ⊆ {i | f i = M-c} := by
      intro i hi
      have hm := mem_filter.mp hi
      have eq := hg i hm.1
      rw [hm.2] at eq
      change f i = M - (c : ℤ)
      linarith only [eq]
    exact (Set.ncard_le_ncard sub (by simpa [f] using (line_fibers 2 1 (M-c) (by decide)).1)).trans
      (by simpa [f] using (line_fibers 2 1 (M-c) (by decide)).2))
  have idsum : 2 * (∑ i ∈ s, (i : ℤ)) = (2*(k:ℤ)) * (2*k-1) := by
    have h := sum_range_id_mul_two (2*k)
    have ht : 0 < 2*k := by omega
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2*k)] at h'
    dsimp [s]
    linarith only [h']
  have relation : (∑ i ∈ s, (g i : ℤ)) + 2*(∑ i ∈ s, (u i : ℤ)) =
      (2*(k:ℤ))*M + ∑ i ∈ s, (i : ℤ) := by
    calc
      _ = ∑ i ∈ s, ((g i : ℤ) + 2 * u i) := by rw [sum_add_distrib, mul_sum]
      _ = ∑ i ∈ s, (M + i) := by
        apply sum_congr rfl
        intro i hi
        rw [hg _ hi]
        unfold f
        ring
      _ = _ := by simp [sum_add_distrib, s]
  have hUi : (k:ℤ)*k ≤ k + ∑ i ∈ s, (u i : ℤ) := by exact_mod_cast hU
  have hGi : (k:ℤ)*k ≤ k + ∑ i ∈ s, (g i : ℤ) := by exact_mod_cast hG
  have Mbound : (k:ℤ) ≤ 2*M + 2 := by
    by_contra! h
    have hkz : (0:ℤ) < k := by exact_mod_cast hk
    nlinarith [mul_pos hkz (sub_pos.mpr h)]
  refine ⟨j, mem_range.mp hj, ?_⟩
  dsimp [M, f] at Mbound
  omega

/-- On every tail a term reaches the line of slope 5/8 up to an absolute additive constant. -/
theorem infinitely_often_five_eighths (N : ℕ) : ∃ i ≥ N, 5*i ≤ 8*u i + 4 := by
  classical
  let H := (range N).sup u
  let k := 4*H+3
  obtain ⟨i, hi, h⟩ := prefix_half_slope k (by dsimp [k]; omega)
  have hlate : N ≤ i := by
    by_contra! hsmall
    have hle : u i ≤ H := le_sup (f := u) (mem_range.mpr hsmall)
    dsimp [k] at h
    omega
  exact ⟨i, hlate, by omega⟩

private theorem prefix_excess (C k : ℕ) (bound : ∀ i < 2*k, u i ≤ i + C) :
    ∑ i ∈ range (2*k), ((u i - k) + ((i+C-u i)-k)) ≤ (2*C+1)*k := by
  let v (i : ℕ) := i + C - u i
  let s := range (2*k)
  have hv (i : ℕ) (hi : i < 2*k) : (v i : ℤ) = i + C - u i := by
    dsimp [v]
    push_cast [Nat.cast_sub (bound i hi)]
    rfl
  have capped (f : ℕ → ℕ) (h : ∀ c, (s.filter fun i => f i = c).card ≤ 2) :
      k*k ≤ k + ∑ i ∈ s, min (f i) k := by
    apply lower_sum_from_small_fibers k (fun i => min (f i) k)
    intro c hc
    apply le_trans _ (h c)
    apply card_le_card
    intro i hi
    obtain ⟨hm, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm, by change min (f i) k = c at he; omega⟩
  have hu := capped u (fun c => by
    rw [← Set.ncard_coe_finset]
    have sub : ((s.filter fun i => u i = c) : Set ℕ) ⊆ {i | u i = c} :=
      fun _ hi => (mem_filter.mp hi).2
    exact (Set.ncard_le_ncard sub (at_most_twice c).1).trans (at_most_twice c).2)
  have hv' := capped v (fun c => by
    rw [← Set.ncard_coe_finset]
    have sub : ((s.filter fun i => v i = c) : Set ℕ) ⊆
        {i | (1:ℤ) * u i - 1*i = C-c} := by
      intro i hi
      have he := (mem_filter.mp hi).2
      have hvz := hv i (mem_range.mp (mem_filter.mp hi).1)
      rw [he] at hvz
      change 1 * (u i : ℤ) - 1*i = C - c
      omega
    exact (Set.ncard_le_ncard sub (line_fibers 1 1 (C-c) (by decide)).1).trans
      (line_fibers 1 1 (C-c) (by decide)).2)
  have identity :
      (∑ i ∈ s, ((u i - k) + (v i-k))) +
        (∑ i ∈ s, min (u i) k) + (∑ i ∈ s, min (v i) k) =
        (∑ i ∈ s, i) + (2*k)*C := by
    calc
      _ = ∑ i ∈ s, ((u i - k) + (v i-k) + min (u i) k + min (v i) k) := by
        simp only [sum_add_distrib]
      _ = ∑ i ∈ s, (i + C) := sum_congr rfl (fun i hi => by
        have := bound i (mem_range.mp hi)
        dsimp [v]
        omega)
      _ = _ := by simp [sum_add_distrib, s]
  have hsum := sum_range_id_mul_two (2*k)
  change (∑ i ∈ s, ((u i - k) + (v i-k))) ≤ (2*C+1)*k
  have hsum' : 2 * (∑ i ∈ s, i) + 2*k = (2*k)*(2*k) := by
    by_cases h : k = 0
    · subst k; simp [s]
    · have l : 2*k = (2*k-1)+1 := by omega
      simpa only [s] using (show 2*(∑ i ∈ range (2*k), i)+2*k = 2*k*(2*k) by
        nlinarith [congrArg (fun t : ℕ => (2*k)*t) l])
  nlinarith


/-- On every prefix of length 24h the maximum of u(i)-i controls the prefix length. -/
theorem prefix_above_diagonal (h C : ℕ) (hh : 0 < h)
    (bound : ∀ i < 24*h, u i ≤ i+C) : 24*h ≤ 468*C + 240 := by
  classical
  let S := range (24*h)
  let good (i : ℕ) : Prop := |(2:ℤ)*u i - i| ≤ 4*h
  let bad := S.filter fun i => ¬ good i
  have goodCount : (S.filter good).card ≤ 16*h + 2 := by
    let offsets := Finset.Icc (-(4*(h:ℤ))) (4*h)
    let f (i : ℕ) : ℤ := 2*u i - i
    have mapsto : ∀ i ∈ S.filter good, f i ∈ offsets := by
      intro i hi
      exact Finset.mem_Icc.mpr (abs_le.mp (mem_filter.mp hi).2)
    have all := card_le_mul_card_image_of_maps_to mapsto 2 (fun c _ => by
      rw [← Set.ncard_coe_finset]
      have sub : (((S.filter good).filter fun i => f i = c) : Set ℕ) ⊆ {i | f i = c} :=
        fun _ hi => (mem_filter.mp hi).2
      have line := line_fibers 2 1 c (by decide)
      simp only [one_mul] at line
      exact (Set.ncard_le_ncard sub line.1).trans line.2)
    dsimp [offsets] at all
    rw [Int.card_Icc] at all
    omega
  have block (t : ℕ) (ht : t < 12) :
      (bad.filter (fun i => i / (2*h) = t)).card ≤ (t+1)*(2*C+1) := by
    let T := bad.filter fun i => i / (2*h) = t
    let k := (t+1)*h
    let cost (i : ℕ) := (u i - k) + ((i+C-u i)-k)
    have hk : k ≤ 12*h := Nat.mul_le_mul_right h (by omega : t+1 ≤ 12)
    have wh : 0 < 2*h := by omega
    have info (i : ℕ) (hi : i ∈ T) : i < 2*k ∧ h ≤ cost i := by
      obtain ⟨hb, he⟩ := mem_filter.mp hi
      have lo := Nat.div_mul_le_self i (2*h)
      rw [he] at lo
      have up : i < (t+1)*(2*h) := (Nat.div_lt_iff_lt_mul wh).mp (by omega)
      have id : 2*k = t*(2*h)+2*h := by dsimp [k]; ring
      have limit : i < 2*k := by nlinarith
      have hbi := bound i (by omega)
      have outside := (mem_filter.mp hb).2
      change ¬ |(2:ℤ)*u i - i| ≤ 4*h at outside
      have hc : h ≤ cost i := by
        dsimp [cost]
        simp only [abs_le, not_and_or, not_le] at outside
        omega
      exact ⟨limit, hc⟩
    have localBound : T.card*h ≤ (2*C+1)*k := calc
      T.card*h = ∑ _i ∈ T, h := by simp
      _ ≤ ∑ i ∈ T, cost i := sum_le_sum fun i hi => (info i hi).2
      _ ≤ ∑ i ∈ range (2*k), cost i := sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (info i hi).1) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := prefix_excess C k (fun i hi => bound i (by omega))
    have eq : (2*C+1)*k = ((t+1)*(2*C+1))*h := by dsimp [k]; ring
    rw [eq] at localBound
    exact Nat.le_of_mul_le_mul_right localBound hh
  have maps : ∀ i ∈ bad, i / (2*h) ∈ range 12 := by
    intro i hi
    have hlt := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*h)).mpr (by omega))
  have badCount : bad.card ≤ 78*(2*C+1) := calc
    _ = ∑ t ∈ range 12, (bad.filter fun i => i / (2*h) = t).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ t ∈ range 12, (t+1)*(2*C+1) := sum_le_sum fun t ht => block t (mem_range.mp ht)
    _ = _ := by rw [← sum_mul]; congr 1
  have partition := card_filter_add_card_filter_not (s := S) good
  change _ + bad.card = _ at partition
  have cardS : S.card = 24*h := card_range _
  rw [cardS] at partition
  omega

/-- An explicit slope strictly larger than one is reached, up to a fixed additive constant,
on every tail of the no-three-collinear sequence. -/
theorem infinitely_often_above_diagonal (N : ℕ) :
    ∃ i ≥ N, 469*i ≤ 468*u i + 240 := by
  classical
  let H := (range N).sup u
  let h := 468*H+241
  have hh : 0 < h := by dsimp [h]; omega
  let S := range (24*h)
  let excess (i : ℕ) := u i - i
  have nonempty : S.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image excess nonempty
  have cap := prefix_above_diagonal h (excess i) hh (fun j hj => by
    have upper := hmax j (mem_range.mpr hj)
    dsimp [excess] at upper ⊢
    omega)
  have late : N ≤ i := by
    by_contra! early
    have small : u i ≤ H := le_sup (f := u) (mem_range.mpr early)
    dsimp [h, excess] at cap
    omega
  have short := mem_range.mp hi
  dsimp [excess] at cap
  exact ⟨i, late, by dsimp [h] at cap short; omega⟩

end ParallelMO338528

namespace OMA.R_mo_338528_R1

open OMA.S_mo_338528

/-- Every horizontal row receives a first point. -/
def H1 : Prop := ∀ v : ℕ, ∃ i, u i = v

/-- A row with a first point eventually receives a second point. -/
def H2 : Prop := ∀ v i : ℕ, u i = v → (∀ k < i, u k ≠ v) → ∃ j > i, u j = v

theorem necessary (h : type_of% @OMA.S_mo_338528.main) : H1 ∧ H2 := by
  constructor
  · intro v
    have hn : 0 < {i : ℕ | u i = v}.ncard := by rw [h]; decide
    exact (Set.ncard_pos (ParallelMO338528.at_most_twice v).1).mp hn
  · intro v i hi hfirst
    have hn : 1 < {i : ℕ | u i = v}.ncard := by rw [h]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (ParallelMO338528.at_most_twice v).1).mp hn
    change u a = v at ha
    change u b = v at hb
    by_cases he : a = i
    · refine ⟨b, ?_, hb⟩
      have : ¬ b < i := fun hlt => hfirst b hlt hb
      omega
    · refine ⟨a, ?_, ha⟩
      have : ¬ a < i := fun hlt => hfirst a hlt ha
      omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_338528.main := by
  classical
  intro hfirst hreturn v
  obtain ⟨finite, upper⟩ := ParallelMO338528.at_most_twice v
  let row := {i : ℕ | u i = v}
  have nonempty : row.Nonempty := hfirst v
  let i := sInf row
  have hi : i ∈ row := Nat.sInf_mem nonempty
  obtain ⟨j, hij, hj⟩ := hreturn v i hi (by
    intro k hk h
    have : i ≤ k := Nat.sInf_le (show k ∈ row from h)
    omega)
  have lower : 1 < row.ncard := (Set.one_lt_ncard finite).mpr ⟨i, hi, j, hj, hij.ne⟩
  change row.ncard ≤ 2 at upper
  change row.ncard = 2
  omega

end OMA.R_mo_338528_R1
