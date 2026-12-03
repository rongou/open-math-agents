import OMAStatements.S_oeis_a157261

/-!
# A157261 is multiplicative

The completed clusters satisfy the ruler recurrence. A cluster depends only on
its one-based index's 2-adic valuation, and the value at every odd index is 1.

We derive the required block-and-glue identities from the curling recurrence,
following van de Bult, Gijswijt, Linderman, Sloane and Wilks,
*A Slow-Growing Sequence Defined by an Unusual Recurrence*, §3, Lemmas 1–3,
Theorems 4–5 and Corollaries 6–7 (https://arxiv.org/abs/math/0602498).
The finite-word proof uses no external theorem about Gijswijt's sequence.
-/

/-! Local verification of the ruler recurrence and the registered Nat.find.
This file isolates the finite-prefix certificate required from the block/glue theory. -/

namespace Round8.A157261

open OMA.S_oeis_a157261

def ruler (c : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => ruler c r ++ [c r] ++ ruler c r

private def surround (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => x :: a :: surround x as

private theorem surround_split (x b : ℕ) (ys zs : List ℕ) :
    surround x (ys ++ [b] ++ zs) = surround x ys ++ [b] ++ surround x zs := by
  induction ys with
  | nil => rfl
  | cons a as ih =>
    change x :: a :: surround x (as ++ [b] ++ zs) =
      x :: a :: (surround x as ++ [b] ++ surround x zs)
    rw [ih]

private theorem ruler_succ (c : ℕ → ℕ) (r : ℕ) :
    ruler c (r + 1) = surround (c 0) (ruler (fun i => c (i + 1)) r) := by
  induction r with
  | zero => simp [ruler, surround]
  | succ r ih =>
    change ruler c (r + 1) ++ [c (r + 1)] ++ ruler c (r + 1) = _
    rw [ih, ← surround_split]
    rfl

private theorem surround_length (x : ℕ) (xs : List ℕ) :
    (surround x xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [surround, ih]; omega

private theorem surround_even (x j : ℕ) (xs : List ℕ) (hj : j ≤ xs.length) :
    (surround x xs).getD (2 * j) 0 = x := by
  induction xs generalizing j with
  | nil =>
    have : j = 0 := by simpa using hj
    simp [this, surround]
  | cons a as ih =>
    cases j with
    | zero => simp [surround]
    | succ j =>
      have hj' : j ≤ as.length := by simpa using hj
      have hindex : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      simpa [surround, hindex] using ih j hj'

private theorem surround_odd (x j : ℕ) (xs : List ℕ) (hj : j < xs.length) :
    (surround x xs).getD (2 * j + 1) 0 = xs.getD j 0 := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => simp [surround]
    | succ j =>
      have hj' : j < as.length := by simpa using hj
      have hindex : 2 * (j + 1) + 1 = ((2 * j + 1) + 1) + 1 := by omega
      simpa [surround, hindex] using ih j hj'

theorem ruler_length (c : ℕ → ℕ) (r : ℕ) :
    (ruler c r).length = 2 ^ r - 1 := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    rw [ruler_succ, surround_length, ih, pow_succ]
    have hp : 0 < (2 : ℕ) ^ r := by positivity
    omega

private theorem ruler_value (c : ℕ → ℕ) (r i : ℕ) (hi : i < (ruler c r).length) :
    (ruler c r).getD i 0 = c ((i + 1).factorization 2) := by
  induction r generalizing c i with
  | zero => simp [ruler] at hi
  | succ r ih =>
    rw [ruler_succ] at hi ⊢
    rw [surround_length] at hi
    let j := i / 2
    by_cases hpar : i % 2 = 0
    · have hie : i = 2 * j := by dsimp [j]; omega
      rw [hie, surround_even _ _ _ (by omega)]
      have hnd : ¬ (2 : ℕ) ∣ 2 * j + 1 := by omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    · have hio : i = 2 * j + 1 := by dsimp [j]; omega
      have hj : j < (ruler (fun i => c (i + 1)) r).length := by omega
      rw [hio, surround_odd _ _ _ hj, ih _ _ hj]
      have hmul : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      rw [hmul, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0)
        (Nat.succ_ne_zero j), Finsupp.add_apply]
      have hself : (2 : ℕ).factorization 2 = 1 := by
        exact Nat.prime_two.factorization_self
      rw [hself, Nat.add_comm]

private theorem completedRunsAux_prefix (target : ℕ) (xs ys : List ℕ) (cur : ℕ) :
    completedRunsAux target xs cur <+: completedRunsAux target (xs ++ ys) cur := by
  induction xs generalizing cur with
  | nil => simp [completedRunsAux]
  | cons x xs ih =>
    simp only [List.cons_append, completedRunsAux]
    split
    · exact ih _
    · split
      · exact ih _
      · exact (List.cons_prefix_cons).2 ⟨rfl, ih _⟩

theorem completedRuns_prefix_of_prefix (target : ℕ) {xs ys : List ℕ}
    (h : xs <+: ys) : completedRuns target xs <+: completedRuns target ys := by
  obtain ⟨tail, rfl⟩ := h
  exact completedRunsAux_prefix target xs tail 0

private theorem gijswijtPrefix_succ (N : ℕ) :
    gijswijtPrefix N <+: gijswijtPrefix (N + 1) := by
  cases N with
  | zero => simp [gijswijtPrefix, gijswijtPrefixRev]
  | succ N =>
    simp only [gijswijtPrefix, gijswijtPrefixRev, Function.iterate_succ_apply',
      gijswijtStep, List.reverse_cons]
    exact List.prefix_append _ _

private theorem gijswijtPrefix_mono {N M : ℕ} (h : N ≤ M) :
    gijswijtPrefix N <+: gijswijtPrefix M := by
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ M _ ih => exact ih.trans (gijswijtPrefix_succ M)

theorem completedClusters_mono {N M : ℕ} (h : N ≤ M) :
    completedClusters N <+: completedClusters M :=
  completedRuns_prefix_of_prefix 3
    (completedRuns_prefix_of_prefix 2 (gijswijtPrefix_mono h))

theorem value_of_completed (N i : ℕ) (hi : i < (completedClusters N).length) :
    a157261 (i + 1) = (completedClusters N).getD i 0 := by
  classical
  have hh : ∃ K, i + 1 ≤ (completedClusters K).length := ⟨N, by omega⟩
  change (if h : ∃ K, i + 1 ≤ (completedClusters K).length then
    (completedClusters (Nat.find h)).getD i 0 else 0) = _
  simp only [dif_pos hh]
  have hfind := Nat.find_spec hh
  have hmin : Nat.find hh ≤ N := Nat.find_min' hh (by omega)
  obtain ⟨suffix, heq⟩ := completedClusters_mono hmin
  rw [← heq, List.getD_append _ _ _ _ (by omega)]

theorem multiplicative_of_ruler_prefixes (c : ℕ → ℕ) (h1 : c 0 = 1)
    (hc : ∀ r : ℕ, ∃ N : ℕ, completedClusters N = ruler c r) :
    a157261.IsMultiplicative := by
  have hav : ∀ n : ℕ, 0 < n → a157261 n = c (n.factorization 2) := by
    intro n hn
    obtain ⟨N, heq⟩ := hc n
    have hi : n - 1 < (ruler c n).length := by
      rw [ruler_length]
      have hp : ∀ d : ℕ, d < (2 : ℕ) ^ d := by
        intro d
        induction d with
        | zero => decide
        | succ d ih =>
          rw [pow_succ]
          omega
      have := hp n
      omega
    have hiv : n - 1 < (completedClusters N).length := by rwa [heq]
    have hnSucc : n - 1 + 1 = n := by omega
    calc
      a157261 n = a157261 (n - 1 + 1) := congrArg a157261 hnSucc.symm
      _ = (completedClusters N).getD (n - 1) 0 := value_of_completed N (n - 1) hiv
      _ = c (n.factorization 2) := by
        rw [heq, ruler_value c n (n - 1) hi, hnSucc]
  refine ⟨?_, ?_⟩
  · simpa [h1] using hav 1 (by decide)
  · intro m n hcop
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [hav _ (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)),
      hav m (Nat.pos_of_ne_zero hm), hav n (Nat.pos_of_ne_zero hn),
      Nat.factorization_mul hm hn, Finsupp.add_apply]
    by_cases hmd : 2 ∣ m
    · have hnd : ¬ (2 : ℕ) ∣ n := by
        intro h
        have hg : (2 : ℕ) ∣ Nat.gcd m n := Nat.dvd_gcd hmd h
        exact (by decide : ¬ (2 : ℕ) ∣ 1) (hcop.gcd_eq_one ▸ hg)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd, h1]
    · simp [Nat.factorization_eq_zero_of_not_dvd hmd, h1]

end Round8.A157261

/-! The registered function is the classical maximal suffix-repetition count. -/

namespace Round8.A157261

open OMA.S_oeis_a157261

def copies (y : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => y ++ copies y k

private theorem copies_length (y : List ℕ) (k : ℕ) :
    (copies y k).length = y.length * k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, ih, Nat.mul_succ, Nat.add_comm]

private theorem repeats_spec (y u : List ℕ) (fuel k : ℕ) :
    k ≤ countPrefixRepeats fuel y u ↔ k ≤ fuel ∧ copies y k <+: u := by
  induction fuel generalizing u k with
  | zero => cases k <;> simp [copies, countPrefixRepeats]
  | succ f ih =>
    cases k with
    | zero => simp [copies]
    | succ k =>
      by_cases hy : y <+: u
      · obtain ⟨v, rfl⟩ := hy
        have hb := List.isPrefixOf_iff_prefix.mpr (List.prefix_append y v)
        rw [countPrefixRepeats, if_pos hb, copies, List.prefix_append_right_inj]
        have hd : (y ++ v).drop y.length = v := by simp
        rw [hd, Nat.add_comm 1]
        simpa only [Nat.succ_le_succ_iff, Nat.succ_eq_add_one] using ih v k
      · have hb : ¬ y.isPrefixOf u := fun h => hy (List.isPrefixOf_iff_prefix.mp h)
        have hnc : ¬ copies y (k + 1) <+: u := by
          intro h
          exact hy ((List.prefix_append y (copies y k)).trans h)
        simp [countPrefixRepeats, hb, hnc]

private theorem fold_max_spec (f : ℕ → ℕ) (xs : List ℕ) (a k : ℕ) :
    k ≤ xs.foldl (fun b l => max b (f l)) a ↔ k ≤ a ∨ ∃ l ∈ xs, k ≤ f l := by
  induction xs generalizing a with
  | nil => simp
  | cons l xs ih =>
    simp only [List.foldl_cons, ih, le_max_iff, List.mem_cons, exists_eq_or_imp]
    tauto

theorem curlingNumberRev_spec (w : List ℕ) (k : ℕ) (hk : 0 < k) :
    k ≤ curlingNumberRev w ↔ ∃ y : List ℕ, y ≠ [] ∧ copies y k <+: w := by
  rw [curlingNumberRev, fold_max_spec]
  simp only [Nat.le_zero, hk.ne', false_or]
  constructor
  · rintro ⟨l, hl, h⟩
    have hl' := List.mem_range'_1.mp hl
    refine ⟨w.take l, ?_, (repeats_spec _ _ _ _).mp h |>.2⟩
    intro hz
    have hlen : (w.take l).length = l := List.length_take_of_le (by omega)
    rw [hz] at hlen
    simp at hlen
    omega
  · rintro ⟨y, hne, hy⟩
    have hyl : 0 < y.length := List.length_pos_iff.mpr hne
    have hstart : y <+: w := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact (List.prefix_append y (copies y j)).trans hy
    have hlen : y.length ≤ w.length := hstart.length_le
    have htake : w.take y.length = y := (List.prefix_iff_eq_take.mp hstart).symm
    have hcopies : k ≤ w.length := by
      have hp := hy.length_le
      rw [copies_length] at hp
      have hlo : k ≤ y.length * k := by
        simpa using Nat.mul_le_mul_right k hyl
      exact hlo.trans hp
    refine ⟨y.length, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [htake]
    exact (repeats_spec _ _ _ _).2 ⟨hcopies, hy⟩

private theorem copies_comm_tail (y : List ℕ) (k : ℕ) :
    copies y k ++ y = y ++ copies y k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp only [copies, List.append_assoc, ih]

private theorem copies_reverse (y : List ℕ) (k : ℕ) :
    (copies y k).reverse = copies y.reverse k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies, List.reverse_append, ih, copies_comm_tail, copies]

theorem curlingNumber_suffix_spec (w : List ℕ) (k : ℕ) (hk : 0 < k) :
    k ≤ curlingNumberRev w.reverse ↔ ∃ y : List ℕ, y ≠ [] ∧ copies y k <:+ w := by
  rw [curlingNumberRev_spec _ _ hk]
  constructor
  · rintro ⟨y, hne, hy⟩
    refine ⟨y.reverse, by simpa, ?_⟩
    have h := List.reverse_suffix.mpr hy
    rw [copies_reverse, List.reverse_reverse] at h
    exact h
  · rintro ⟨y, hne, hy⟩
    refine ⟨y.reverse, by simpa, ?_⟩
    have h := List.reverse_prefix.mpr hy
    rwa [copies_reverse] at h

end Round8.A157261

/-! Local derivation from the level-one and level-two block/glue data.
The existence of that data for the registered curling sequence is the external
block/glue theorem, and is deliberately not asserted in this file. -/

namespace Round8.A157261

open OMA.S_oeis_a157261

def pending (d : ℕ) : List ℕ → ℕ → ℕ
  | [], cur => cur
  | x :: xs, cur => pending d xs (if x = d then cur + 1 else 0)

private theorem pending_append (d : ℕ) (xs ys : List ℕ) (cur : ℕ) :
    pending d (xs ++ ys) cur = pending d ys (pending d xs cur) := by
  induction xs generalizing cur with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, pending, ih]

private theorem scan_append (d : ℕ) (xs ys : List ℕ) (cur : ℕ) :
    completedRunsAux d (xs ++ ys) cur =
      completedRunsAux d xs cur ++ completedRunsAux d ys (pending d xs cur) := by
  induction xs generalizing cur with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : x = d
    · simp [completedRunsAux, pending, he, ih]
    · by_cases hz : cur = 0
      · simp [completedRunsAux, pending, he, hz, ih]
      · simp [completedRunsAux, pending, he, hz, ih]

private theorem scan_break (d x : ℕ) (xs : List ℕ) (cur : ℕ) (hne : x ≠ d) :
    completedRunsAux d (x :: xs) cur =
      (if cur = 0 then [] else [cur]) ++ completedRuns d (x :: xs) := by
  by_cases hz : cur = 0 <;> simp [completedRunsAux, completedRuns, hne, hz]

private theorem all_target (d : ℕ) (xs : List ℕ) (cur : ℕ)
    (h : ∀ x ∈ xs, x = d) :
    completedRunsAux d xs cur = [] ∧ pending d xs cur = cur + xs.length := by
  induction xs generalizing cur with
  | nil => simp [completedRunsAux, pending]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hrest : ∀ y ∈ xs, y = d := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [completedRunsAux, pending, if_pos hx, List.length_cons]
    obtain ⟨h1, h2⟩ := ih (cur + 1) hrest
    exact ⟨h1, h2.trans (by omega)⟩

private theorem suffix_after_one (B T : List ℕ) (h : ∃ p, B = p ++ [1] ++ T) :
    pending 2 B 0 = pending 2 T 0 := by
  obtain ⟨p, rfl⟩ := h
  rw [pending_append, pending_append]
  rfl

private theorem glue_runs_all_three (B T S : List ℕ)
    (ht : ∃ p, B = p ++ [1] ++ T)
    (h : ∀ x ∈ completedRuns 2 (T ++ S), x = 3) :
    ∀ x ∈ completedRunsAux 2 S (pending 2 B 0), x = 3 := by
  intro x hx
  rw [suffix_after_one B T ht] at hx
  apply h x
  exact (show x ∈ completedRunsAux 2 (T ++ S) 0 by
    rw [scan_append]
    exact List.mem_append_right _ hx)

private theorem two_runs_of_double (B S : List ℕ) (hb : [1] <+: B) :
    completedRuns 2 (B ++ B ++ S) =
      completedRuns 2 B ++ (if pending 2 B 0 = 0 then [] else [pending 2 B 0]) ++
        completedRuns 2 B ++ completedRunsAux 2 S (pending 2 B 0) := by
  have hp (cur : ℕ) : pending 2 B cur = pending 2 B 0 := by
    obtain ⟨xs, rfl⟩ := hb
    rfl
  have hs (cur : ℕ) : completedRunsAux 2 B cur =
      (if cur = 0 then [] else [cur]) ++ completedRuns 2 B := by
    obtain ⟨xs, rfl⟩ := hb
    exact scan_break 2 1 xs cur (by decide)
  change completedRunsAux 2 (B ++ B ++ S) 0 = _
  rw [scan_append, scan_append, pending_append, hp (pending 2 B 0),
    hs (pending 2 B 0)]
  simp [completedRuns, List.append_assoc]

private theorem scan_bridge (R : List ℕ) (t q : ℕ) (hr : [1] <+: R) (hq : q ≠ 0) :
    completedRunsAux 3 ((if t = 0 then [] else [t]) ++ R) q =
      [q + if t = 3 then 1 else 0] ++ completedRuns 3 R ∧
    pending 3 ((if t = 0 then [] else [t]) ++ R) q = pending 3 R 0 := by
  obtain ⟨xs, rfl⟩ := hr
  by_cases ht : t = 0
  · subst t
    simp [completedRuns, completedRunsAux, pending, hq]
  · by_cases ht3 : t = 3
    · subst t
      simp [completedRuns, completedRunsAux, pending]
    · simp [completedRuns, completedRunsAux, pending, ht, ht3, hq]

def clustersOf (B : List ℕ) := completedRuns 3 (completedRuns 2 B)

def clusterTail (B : List ℕ) := pending 3 (completedRuns 2 B) 0

def center (B : List ℕ) : ℕ :=
  clusterTail B + if pending 2 B 0 = 3 then 1 else 0

theorem double_block_clusters (B S : List ℕ) (hb : [1] <+: B)
    (hr : [1] <+: completedRuns 2 B) (hq : 0 < clusterTail B)
    (hg : ∀ x ∈ completedRunsAux 2 S (pending 2 B 0), x = 3) :
    clustersOf (B ++ B ++ S) = clustersOf B ++ [center B] ++ clustersOf B ∧
    0 < clusterTail (B ++ B ++ S) := by
  let R := completedRuns 2 B
  let F := if pending 2 B 0 = 0 then [] else [pending 2 B 0]
  let G := completedRunsAux 2 S (pending 2 B 0)
  let q := clusterTail B
  have hR : completedRuns 2 (B ++ B ++ S) = R ++ (F ++ R) ++ G := by
    rw [two_runs_of_double B S hb]
    simp [R, F, G, List.append_assoc]
  obtain ⟨hbridge, hstate⟩ := scan_bridge R (pending 2 B 0) q hr hq.ne'
  have hs : completedRunsAux 3 (F ++ R) q = [center B] ++ clustersOf B := hbridge
  have ht : pending 3 (F ++ R) q = q := hstate
  obtain ⟨hglue, htail⟩ := all_target 3 G q hg
  constructor
  · change completedRunsAux 3 (completedRuns 2 (B ++ B ++ S)) 0 = _
    rw [hR, scan_append, scan_append]
    change (completedRunsAux 3 R 0 ++ completedRunsAux 3 (F ++ R) q) ++
      completedRunsAux 3 G (pending 3 (R ++ (F ++ R)) 0) = _
    rw [pending_append]
    change (clustersOf B ++ completedRunsAux 3 (F ++ R) q) ++
      completedRunsAux 3 G (pending 3 (F ++ R) q) = _
    rw [hs, ht, hglue]
    simp [List.append_assoc]
  · change 0 < pending 3 (completedRuns 2 (B ++ B ++ S)) 0
    rw [hR, pending_append, pending_append]
    change 0 < pending 3 G (pending 3 (F ++ R) q)
    rw [ht, htail]
    omega

/-- The block facts needed from the published Gijswijt theorem. The first
two level-one blocks and first level-two block are accounted for by
starting at B^1_3 and B^2_2. -/
structure BlockData where
  B : ℕ → List ℕ
  S : ℕ → List ℕ
  T : ℕ → List ℕ
  D : ℕ → List ℕ
  U : ℕ → List ℕ
  initial_block : B 0 = [1, 1, 2, 1, 1, 2, 2, 2, 3]
  initial_glue_prefix : T 0 = [2, 2, 2, 3]
  block_step : ∀ r, B (r + 1) = B r ++ B r ++ S r
  glue_step : ∀ r, T (r + 1) = T r ++ S r
  registered_prefix : ∀ r, B r = gijswijtPrefix (B r).length
  initial_level_two : D 0 = [2, 2, 2, 3]
  level_two_step : ∀ r, D (r + 1) = D r ++ D r ++ D r ++ U r
  level_two_glue : ∀ r x, x ∈ U r → x ≠ 2
  glue_prefix_in_level_two : ∀ r, ∃ j, T r <+: D j

private theorem no_twos (xs : List ℕ) (h : ∀ x ∈ xs, x ≠ 2) :
    completedRunsAux 2 xs 0 = [] ∧ pending 2 xs 0 = 0 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    simpa [completedRunsAux, pending, hx] using
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem level_two_triples (data : BlockData) (r : ℕ) :
    (∀ x ∈ completedRuns 2 (data.D r), x = 3) ∧
      pending 2 (data.D r) 0 = 0 := by
  induction r with
  | zero =>
    rw [data.initial_level_two]
    change (∀ x ∈ [3], x = 3) ∧ 0 = 0
    simp
  | succ r ih =>
    obtain ⟨hs, ht⟩ := no_twos (data.U r) (data.level_two_glue r)
    rw [data.level_two_step]
    constructor
    · intro x hx
      simp only [completedRuns, scan_append, pending_append, ih.2, hs, List.append_nil] at hx
      simp only [List.mem_append] at hx
      rcases hx with (h | h) | h <;> exact ih.1 x h
    · simp only [pending_append, ih.2, ht]

private theorem glue_triples (data : BlockData) (r x : ℕ)
    (hx : x ∈ completedRuns 2 (data.T r)) : x = 3 := by
  obtain ⟨j, hj⟩ := data.glue_prefix_in_level_two r
  obtain ⟨s, heq⟩ := completedRuns_prefix_of_prefix 2 hj
  apply (level_two_triples data j).1 x
  rw [← heq]
  exact List.mem_append_left _ hx

private theorem initial_prefix (data : BlockData) (r : ℕ) :
    data.B 0 <+: data.B r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [data.block_step]
    exact ih.trans ((List.prefix_append (data.B r) (data.B r)).trans
      (List.prefix_append _ (data.S r)))

private theorem terminal_glue_prefix (data : BlockData) (r : ℕ) :
    ∃ p, data.B r = p ++ [1] ++ data.T r := by
  induction r with
  | zero =>
    refine ⟨[1, 1, 2, 1], ?_⟩
    rw [data.initial_block, data.initial_glue_prefix]
    rfl
  | succ r ih =>
    obtain ⟨p, hp⟩ := ih
    use data.B r ++ p
    rw [data.block_step, data.glue_step]
    nth_rw 2 [hp]
    simp [List.append_assoc]

private theorem cluster_family (data : BlockData) (r : ℕ) :
    clustersOf (data.B r) = ruler (fun i => center (data.B i)) r ∧
    0 < clusterTail (data.B r) := by
  induction r with
  | zero => simp only [data.initial_block, ruler]; decide
  | succ r ih =>
    have hb : [1] <+: data.B r := by
      refine (show [1] <+: data.B 0 by rw [data.initial_block]; decide).trans
        (initial_prefix data r)
    have hr : [1] <+: completedRuns 2 (data.B r) := by
      refine (show [1] <+: completedRuns 2 (data.B 0) by
        rw [data.initial_block]; decide).trans
        (completedRuns_prefix_of_prefix 2 (initial_prefix data r))
    have hg := glue_runs_all_three (data.B r) (data.T r) (data.S r)
      (terminal_glue_prefix data r) (by
        rw [← data.glue_step r]
        exact glue_triples data (r + 1))
    obtain ⟨h, hpos⟩ := double_block_clusters (data.B r) (data.S r) hb hr ih.2 hg
    rw [data.block_step]
    exact ⟨by rw [h, ih.1, ruler], hpos⟩

theorem multiplicative_of_block_data (data : BlockData) : a157261.IsMultiplicative := by
  apply multiplicative_of_ruler_prefixes (fun i => center (data.B i))
  · rw [data.initial_block]
    decide
  · intro r
    refine ⟨(data.B r).length, ?_⟩
    have h := (cluster_family data r).1
    unfold clustersOf at h
    rw [data.registered_prefix r] at h
    exact h

end Round8.A157261

/-! Promoted curling words and the period restriction in Lemma 1 of
van de Bult, Gijswijt, Linderman, Sloane and Wilks, arXiv:math/0602498v1. -/

namespace Round9.A157261

open OMA.S_oeis_a157261 Round8.A157261

def forwardCurl (w : List ℕ) : ℕ :=
  curlingNumberRev w.reverse

theorem forwardCurl_spec (w : List ℕ) (k : ℕ) (hk : 0 < k) :
    k ≤ forwardCurl w ↔ ∃ y : List ℕ, y ≠ [] ∧ copies y k <:+ w :=
  curlingNumber_suffix_spec w k hk

theorem forwardCurl_ge_one {w : List ℕ} (hw : w ≠ []) : 1 ≤ forwardCurl w := by
  apply (forwardCurl_spec w 1 (by decide)).mpr
  exact ⟨w, hw, by simp [copies]⟩

theorem forwardCurl_suffix_mono {x y : List ℕ} (h : x <:+ y) :
    forwardCurl x ≤ forwardCurl y := by
  by_cases hc : forwardCurl x = 0
  · simp [hc]
  obtain ⟨u, hu, hs⟩ := (forwardCurl_spec x _ (Nat.pos_of_ne_zero hc)).mp le_rfl
  exact (forwardCurl_spec y _ (Nat.pos_of_ne_zero hc)).mpr ⟨u, hu, hs.trans h⟩

def promotedStep (m : ℕ) (wRev : List ℕ) : List ℕ :=
  max m (curlingNumberRev wRev) :: wRev

def promotedRev (m n : ℕ) : List ℕ :=
  (promotedStep m)^[n] []

def promoted (m n : ℕ) : List ℕ :=
  (promotedRev m n).reverse

theorem promoted_succ (m n : ℕ) :
    promoted m (n + 1) = promoted m n ++ [max m (forwardCurl (promoted m n))] := by
  simp [promoted, promotedRev, promotedStep, forwardCurl, Function.iterate_succ_apply']

theorem promoted_length (m n : ℕ) : (promoted m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [promoted_succ, ih]

theorem promoted_one_eq_registered (n : ℕ) : promoted 1 n = gijswijtPrefix n := by
  suffices heq : promotedRev 1 n = gijswijtPrefixRev n by
    exact congrArg List.reverse heq
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      have hs : promotedRev 1 (n + 1 + 1) = promotedStep 1 (promotedRev 1 (n + 1)) := by
        simp [promotedRev, Function.iterate_succ_apply']
      have ht : gijswijtPrefixRev (n + 1 + 1) = gijswijtStep (gijswijtPrefixRev (n + 1)) := by
        simp [gijswijtPrefixRev, Function.iterate_succ_apply']
      rw [hs, ht, ← ih, promotedStep, gijswijtStep, max_eq_right]
      have hrev : promotedRev 1 (n + 1) ≠ [] := by
        intro h
        have hlen := promoted_length 1 (n + 1)
        simp [promoted, h] at hlen
      apply (curlingNumberRev_spec _ 1 (by decide)).mpr
      exact ⟨_, hrev, by simp [copies]⟩

def FollowsCurl (m : ℕ) (w : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < w.length), w[i] = max m (forwardCurl (w.take i))

theorem followsCurl_append (m : ℕ) (w : List ℕ) (h : FollowsCurl m w) :
    FollowsCurl m (w ++ [max m (forwardCurl w)]) := by
  intro i hi
  by_cases hlt : i < w.length
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
    exact h i hlt
  · have heq : i = w.length := by
      simp at hi
      omega
    subst i
    rw [List.take_append_of_le_length le_rfl, List.take_length]
    simp [List.getElem_append_right le_rfl]

theorem promoted_followsCurl (m n : ℕ) : FollowsCurl m (promoted m n) := by
  induction n with
  | zero => simp [FollowsCurl, promoted, promotedRev]
  | succ n ih =>
    rw [promoted_succ]
    exact followsCurl_append m (promoted m n) ih

theorem followsCurl_at_cons {m : ℕ} {w p s : List ℕ} {x : ℕ}
    (h : FollowsCurl m w) (heq : w = p ++ x :: s) :
    x = max m (forwardCurl p) := by
  subst w
  have hi : p.length < (p ++ x :: s).length := by simp
  have hval := h p.length hi
  rw [List.take_append_of_le_length le_rfl, List.take_length] at hval
  simpa [List.getElem_append_right le_rfl] using hval

private theorem copies_rotate (g h : List ℕ) (k : ℕ) :
    copies (g ++ h) (k + 1) = g ++ copies (h ++ g) k ++ h := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, ih, copies]
    simp [List.append_assoc]

/-- Lemma 1 in its finite form. In a word generated by the promoted
curling recurrence, each letter in a block repeated k+1 times is at least k. -/
theorem letter_ge_of_repeat_infix {m k : ℕ} {w y : List ℕ}
    (hw : FollowsCurl m w) (hk : 0 < k) (hy : copies y (k + 1) <:+: w) :
    ∀ x ∈ y, k ≤ x := by
  intro x hx
  obtain ⟨g, h, rfl⟩ := List.append_of_mem hx
  obtain ⟨p, s, heq⟩ := hy
  rw [copies_rotate] at heq
  have heq' : w = (p ++ g ++ copies ((x :: h) ++ g) k) ++ (x :: (h ++ s)) := by
    simpa only [List.append_assoc, List.cons_append] using heq.symm
  have hv : k ≤ forwardCurl (p ++ g ++ copies ((x :: h) ++ g) k) := by
    apply (forwardCurl_spec _ _ hk).mpr
    exact ⟨(x :: h) ++ g, by simp, List.suffix_append _ _⟩
  have he : x = max m (forwardCurl (p ++ g ++ copies ((x :: h) ++ g) k)) :=
    followsCurl_at_cons hw heq'
  exact hv.trans ((le_max_right _ _).trans he.symm.le)

theorem promoted_letter_ge_of_repeat_infix {m n k : ℕ} {y : List ℕ}
    (hk : 0 < k) (hy : copies y (k + 1) <:+: promoted m n) :
    ∀ x ∈ y, k ≤ x :=
  letter_ge_of_repeat_infix (promoted_followsCurl m n) hk hy

theorem registered_letter_ge_of_repeat_infix {n k : ℕ} {y : List ℕ}
    (hk : 0 < k) (hy : copies y (k + 1) <:+: gijswijtPrefix n) :
    ∀ x ∈ y, k ≤ x := by
  rw [← promoted_one_eq_registered n] at hy
  exact promoted_letter_ge_of_repeat_infix hk hy

end Round9.A157261

/-! Finite block geometry for the proof of van de Bult et al., §3.
A marker is the lower value m, absent from the glue. -/

namespace Round9.A157261

open Round8.A157261

theorem copies_succ_right (w : List ℕ) (r : ℕ) :
    copies w (r + 1) = copies w r ++ w := by
  induction r with
  | zero => simp [copies]
  | succ r ih =>
    calc
      copies w (r + 1 + 1) = w ++ copies w (r + 1) := rfl
      _ = w ++ (copies w r ++ w) := congrArg (w ++ ·) ih
      _ = copies w (r + 1) ++ w := by rw [copies, List.append_assoc]

theorem marker_free_prefix {m : ℕ} {w a b : List ℕ}
    (h : w <+: a ++ (m :: b)) (hf : m ∉ w) : w <+: a := by
  induction a generalizing w with
  | nil =>
    rcases w with _ | ⟨x, xs⟩
    · simp
    · simp only [List.nil_append, List.cons_prefix_cons] at h
      exact (hf (by simp [h.1])).elim
  | cons y ys ih =>
    rcases w with _ | ⟨x, xs⟩
    · simp
    · simp only [List.cons_append, List.cons_prefix_cons] at h ⊢
      exact ⟨h.1, ih h.2 (fun hh => hf (List.mem_cons_of_mem x hh))⟩

/-- An occurrence avoiding the marker lies on one side of it.
Keep the left context in the first case and the right context in the second. -/
theorem split_occurrence_at_marker {m : ℕ} {a b p w q : List ℕ}
    (h : a ++ (m :: b) = p ++ (w ++ q)) (hf : m ∉ w) :
    (∃ tail, a = p ++ (w ++ tail)) ∨ (∃ lead, b = lead ++ (w ++ q)) := by
  have hp : p <+: a ++ (m :: b) := ⟨w ++ q, h.symm⟩
  by_cases hlen : p.length ≤ a.length
  · left
    obtain ⟨ar, ha⟩ :=
      List.prefix_of_prefix_length_le hp (List.prefix_append a (m :: b)) hlen
    have heq : ar ++ (m :: b) = w ++ q := by
      apply List.append_cancel_left (as := p)
      simpa only [← List.append_assoc, ha] using h
    have hw : w <+: ar ++ (m :: b) := ⟨q, heq.symm⟩
    obtain ⟨ar', har⟩ := marker_free_prefix hw hf
    exact ⟨ar', by rw [har, ha]⟩
  · right
    have hm : a ++ [m] <+: a ++ (m :: b) := ⟨b, by simp [List.append_assoc]⟩
    have hlen' : (a ++ [m]).length ≤ p.length := by
      simp only [List.length_append, List.length_singleton]
      omega
    obtain ⟨pr, hpr⟩ := List.prefix_of_prefix_length_le hm hp hlen'
    have heq : (a ++ [m]) ++ b = (a ++ [m]) ++ (pr ++ (w ++ q)) := by
      rw [← List.append_assoc, hpr]
      simpa [List.append_assoc] using h
    exact ⟨pr, List.append_cancel_left heq⟩

private theorem factor_in_copies {m : ℕ} {B w : List ℕ}
    (hhead : ∃ xs, B = m :: xs) (hwn : w ≠ []) (hw : m ∉ w) (r : ℕ)
    (hin : w <:+: copies B r) : w <:+: B := by
  induction r with
  | zero =>
    have hb := hin.length_le
    cases w <;> simp [copies] at hb hwn
  | succ r ih =>
    rw [copies_succ_right] at hin
    obtain ⟨p, q, hin⟩ := hin
    obtain ⟨xs, hxs⟩ := hhead
    have heq : copies B r ++ (m :: xs) = p ++ (w ++ q) := by
      simpa only [← List.append_assoc, ← hxs] using hin.symm
    rcases split_occurrence_at_marker heq hw with ⟨t, ht⟩ | ⟨l, hl⟩
    · exact ih ⟨p, t, by simpa only [List.append_assoc] using ht.symm⟩
    · refine ⟨m :: l, q, ?_⟩
      rw [hxs, hl]
      simp [List.append_assoc]

def UniqueFinal (T B : List ℕ) : Prop :=
  ∀ p q, B = p ++ (T ++ q) → q = []

structure TerminatedBlock (m : ℕ) (B T : List ℕ) : Prop where
  head : ∃ xs, B = m :: xs
  suffix : ∃ p, B = p ++ (m :: T)
  marker_free : m ∉ T
  nonempty : T ≠ []
  unique : UniqueFinal T B

theorem unique_final_new_letter (xs : List ℕ) (x : ℕ) (hx : x ∉ xs) :
    UniqueFinal [x] (xs ++ [x]) := by
  intro p q heq
  cases q with
  | nil => rfl
  | cons y ys =>
    exfalso
    have hp : p ++ [x] <+: xs ++ [x] :=
      ⟨y :: ys, by simpa only [List.append_assoc] using heq.symm⟩
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hpre : p ++ [x] <+: xs :=
      List.prefix_of_prefix_length_le hp (List.prefix_append xs [x]) (by
        simp only [List.length_append, List.length_singleton]
        omega)
    exact hx (hpre.sublist.subset (List.mem_append_right p (by simp)))

theorem initial_terminated_block (m : ℕ) :
    TerminatedBlock m (copies [m] (m + 1) ++ [m + 1]) [m + 1] := by
  have hm : m + 1 ∉ copies [m] (m + 1) := by
    have hc : ∀ r, m + 1 ∉ copies [m] r := by
      intro r
      induction r with
      | zero => simp [copies]
      | succ r ih => simp [copies, ih]
    exact hc _
  refine ⟨?_, ?_, by simp, by simp, unique_final_new_letter _ _ hm⟩
  · exact ⟨copies [m] m ++ [m + 1], rfl⟩
  · refine ⟨copies [m] m, ?_⟩
    rw [copies_succ_right]
    simp [List.append_assoc]

/-- No nonempty continuation of the distinguished tail can occur inside a
block or inside a word made solely of copies of that block. -/
theorem extended_tail_not_in_copies {m : ℕ} {B T S : List ℕ}
    (hb : TerminatedBlock m B T) (hf : m ∉ S) (hs : S ≠ []) (r : ℕ) :
    ¬ (T ++ S) <:+: copies B r := by
  intro hin
  have hfree : m ∉ T ++ S := by simp [hb.marker_free, hf]
  have hn : T ++ S ≠ [] := by simp [hs]
  obtain ⟨p, q, heq⟩ := factor_in_copies hb.head hn hfree r hin
  have hq := hb.unique p (S ++ q) (by simpa only [List.append_assoc] using heq.symm)
  exact hs (List.append_eq_nil_iff.mp hq).1

/-- Finite form of published Lemma 2, preserved by each block extension. -/
theorem extend_terminated_block {m : ℕ} {B T S : List ℕ}
    (hb : TerminatedBlock m B T) (hsf : m ∉ S) (hsn : S ≠ []) (r : ℕ) :
    TerminatedBlock m (copies B (r + 1) ++ S) (T ++ S) := by
  obtain ⟨pre, hp⟩ := hb.suffix
  have hsep : copies B (r + 1) ++ S =
      (copies B r ++ pre) ++ (m :: (T ++ S)) := by
    rw [copies_succ_right]
    calc
      (copies B r ++ B) ++ S = (copies B r ++ (pre ++ (m :: T))) ++ S :=
        congrArg (fun X => (copies B r ++ X) ++ S) hp
      _ = _ := by simp [List.append_assoc]
  refine ⟨?_, ⟨copies B r ++ pre, hsep⟩, ?_, ?_, ?_⟩
  · obtain ⟨xs, hx⟩ := hb.head
    exact ⟨xs ++ copies B r ++ S, by rw [copies]; nth_rw 1 [hx]; rfl⟩
  · simp [hb.marker_free, hsf]
  · simp [hsn]
  · intro p q hocc
    have hfree : m ∉ T ++ S := by simp [hb.marker_free, hsf]
    rw [hsep] at hocc
    rcases split_occurrence_at_marker hocc hfree with ⟨last, hleft⟩ | ⟨first, hright⟩
    · exfalso
      apply extended_tail_not_in_copies hb hsf hsn (r + 1)
      have hin : T ++ S <:+: copies B r ++ pre :=
        ⟨p, last, by simpa only [List.append_assoc] using hleft.symm⟩
      have hprefix : copies B r ++ pre <+: copies B (r + 1) := by
        refine ⟨m :: T, ?_⟩
        rw [copies_succ_right]
        simpa only [List.append_assoc] using
          congrArg (copies B r ++ ·) hp.symm
      exact hin.trans hprefix.isInfix
    · have hlen := congrArg List.length hright
      simp only [List.length_append] at hlen
      exact List.length_eq_zero_iff.mp (by omega)

end Round9.A157261

/-! The curling number in the interior of a nonempty glue prefix is
insensitive to the preceding copies of the terminated block. -/

namespace Round9.A157261

open Round8.A157261

theorem marker_free_suffix {m : ℕ} {w a b : List ℕ}
    (h : w <:+ a ++ (m :: b)) (hf : m ∉ w) : w <:+ b := by
  apply List.reverse_prefix.mp
  have hr := List.reverse_prefix.mpr h
  have hr' : w.reverse <+: b.reverse ++ (m :: a.reverse) := by
    simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] using hr
  exact marker_free_prefix hr' (by simpa)

theorem suffix_after_marker_grid {m : ℕ} {p t y : List ℕ}
    (hf : m ∉ t) (hy : y <:+ p ++ (m :: t)) (hm : m ∈ y) : t <:+ y := by
  have ht : t <:+ p ++ (m :: t) :=
    ⟨p ++ [m], by simp [List.append_assoc]⟩
  apply List.suffix_of_suffix_length_le ht hy
  by_contra! hlen
  exact hf ((List.suffix_of_suffix_length_le hy ht hlen.le).sublist.subset hm)

private theorem marker_not_in_copies {m : ℕ} {Y : List ℕ}
    (hf : m ∉ Y) (k : ℕ) : m ∉ copies Y k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, hf, ih]

theorem glue_period_avoids_marker {m r k : ℕ} {B T V Y : List ℕ}
    (hb : TerminatedBlock m B T) (hv : m ∉ V) (hvn : V ≠ [])
    (hy : copies Y (k + 2) <:+ copies B (r + 1) ++ V) :
    m ∉ Y := by
  intro hm
  obtain ⟨pre, hp⟩ := hb.suffix
  have hshape : copies B (r + 1) ++ V =
      (copies B r ++ pre) ++ (m :: (T ++ V)) := by
    rw [copies_succ_right]
    exact (congrArg (fun X => (copies B r ++ X) ++ V) hp).trans (by
      simp [List.append_assoc])
  have hySuffix : Y <:+ copies B (r + 1) ++ V := by
    apply List.IsSuffix.trans _ hy
    exact ⟨copies Y (k + 1), (copies_succ_right Y (k + 1)).symm⟩
  have hTV : T ++ V <:+ Y := by
    rw [hshape] at hySuffix
    exact suffix_after_marker_grid (by simp [hb.marker_free, hv]) hySuffix hm
  obtain ⟨z, hz⟩ : V <:+ Y := (List.suffix_append T V).trans hTV
  obtain ⟨p, hp⟩ := hy
  have hrep : copies Y (k + 2) = (copies Y k ++ Y) ++ Y := by
    rw [copies_succ_right Y (k + 1), copies_succ_right Y k]
  have heq : (p ++ copies Y k ++ Y ++ z) ++ V = copies B (r + 1) ++ V := by
    calc
      (p ++ copies Y k ++ Y ++ z) ++ V = p ++ ((copies Y k ++ Y) ++ (z ++ V)) := by
        simp [List.append_assoc]
      _ = _ := by rw [hz, ← hrep, hp]
  have hY : Y <:+: copies B (r + 1) := ⟨p ++ copies Y k, z, List.append_cancel_right heq⟩
  exact extended_tail_not_in_copies hb hv hvn _ (hTV.isInfix.trans hY)

theorem forwardCurl_glue_continuation {m r : ℕ} {B T V : List ℕ}
    (hb : TerminatedBlock m B T) (hv : m ∉ V) (hvn : V ≠ []) :
    forwardCurl (copies B (r + 1) ++ V) = forwardCurl (T ++ V) := by
  obtain ⟨pre, hp⟩ := hb.suffix
  have hshape : copies B (r + 1) ++ V =
      (copies B r ++ pre) ++ (m :: (T ++ V)) := by
    rw [copies_succ_right]
    exact (congrArg (fun X => (copies B r ++ X) ++ V) hp).trans (by
      simp [List.append_assoc])
  apply le_antisymm
  · by_cases hlo : forwardCurl (copies B (r + 1) ++ V) ≤ 1
    · exact hlo.trans (forwardCurl_ge_one (by simp [hvn]))
    · obtain ⟨k, hk⟩ : ∃ k, forwardCurl (copies B (r + 1) ++ V) = k + 2 :=
        ⟨forwardCurl (copies B (r + 1) ++ V) - 2, by omega⟩
      obtain ⟨Y, hY, hᵣ⟩ :=
        (forwardCurl_spec _ (k + 2) (by omega)).mp hk.ge
      have hm := glue_period_avoids_marker hb hv hvn hᵣ
      rw [hshape] at hᵣ
      rw [hk]
      exact (forwardCurl_spec _ (k + 2) (by omega)).mpr
        ⟨Y, hY, marker_free_suffix hᵣ (marker_not_in_copies hm _)⟩
  · apply forwardCurl_suffix_mono
    rw [hshape]
    exact ⟨(copies B r ++ pre) ++ [m], by simp [List.append_assoc]⟩

/-- Every occurrence of the terminal tail in a word of copies ends
at the end of a whole block. -/
theorem terminal_occurrence_grid {m : ℕ} {B T : List ℕ}
    (hb : TerminatedBlock m B T) (r : ℕ) {p q : List ℕ}
    (h : copies B r = p ++ (T ++ q)) : ∃ j, q = copies B j := by
  induction r generalizing p q with
  | zero =>
    have he := congrArg List.length h
    simp only [copies, List.length_nil, List.length_append] at he
    exact (hb.nonempty (List.length_eq_zero_iff.mp (by omega))).elim
  | succ r ih =>
    rw [copies_succ_right] at h
    obtain ⟨xs, hx⟩ := hb.head
    have heq : copies B r ++ (m :: xs) = p ++ (T ++ q) := by
      simpa only [← hx] using h
    rcases split_occurrence_at_marker heq hb.marker_free with ⟨tail, ht⟩ | ⟨lead, hl⟩
    · obtain ⟨j, hj⟩ := ih ht
      refine ⟨j + 1, ?_⟩
      rw [copies_succ_right, ← hj]
      have hq : p ++ (T ++ q) = p ++ (T ++ (tail ++ B)) := by
        rw [← h, ht]
        simp [List.append_assoc]
      exact List.append_cancel_left (List.append_cancel_left hq)
    · refine ⟨0, hb.unique (m :: lead) q ?_⟩
      rw [hx, hl]
      rfl

private theorem copies_len (Y : List ℕ) (k : ℕ) :
    (copies Y k).length = Y.length * k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, ih, Nat.mul_succ, Nat.add_comm]

theorem marker_period_is_power {m r k : ℕ} {B T Y : List ℕ}
    (hb : TerminatedBlock m B T) (hm : m ∈ Y)
    (hy : copies Y (k + 2) <:+ copies B (r + 1)) :
    ∃ j > 0, Y = copies B j := by
  obtain ⟨pre, hpre⟩ := hb.suffix
  have hshape : copies B (r + 1) = (copies B r ++ pre) ++ (m :: T) := by
    rw [copies_succ_right]
    exact (congrArg (copies B r ++ ·) hpre).trans (by simp [List.append_assoc])
  have hY : Y <:+ copies B (r + 1) := by
    apply List.IsSuffix.trans _ hy
    exact ⟨copies Y (k + 1), (copies_succ_right Y (k + 1)).symm⟩
  rw [hshape] at hY
  obtain ⟨z, hz⟩ := suffix_after_marker_grid hb.marker_free hY hm
  obtain ⟨p, hp⟩ := hy
  have hocc : copies B (r + 1) = (p ++ copies Y k ++ z) ++ (T ++ Y) := by
    calc
      copies B (r + 1) = p ++ copies Y (k + 2) := hp.symm
      _ = p ++ ((copies Y k ++ Y) ++ Y) := by
        rw [copies_succ_right Y (k + 1), copies_succ_right Y k]
      _ = p ++ ((copies Y k ++ (z ++ T)) ++ Y) :=
        congrArg (fun X => p ++ ((copies Y k ++ X) ++ Y)) hz.symm
      _ = _ := by simp [List.append_assoc]
  obtain ⟨j, hj⟩ := terminal_occurrence_grid hb _ hocc
  refine ⟨j, Nat.pos_of_ne_zero ?_, hj⟩
  intro hzero
  subst j
  simp [copies, hj] at hm

/-- The whole-block boundary has just two possible sources of repetitions. -/
theorem forwardCurl_copies {m r : ℕ} {B T : List ℕ}
    (hb : TerminatedBlock m B T) :
    forwardCurl (copies B (r + 1)) = max (r + 1) (forwardCurl T) := by
  obtain ⟨pre, hpre⟩ := hb.suffix
  have hshape : copies B (r + 1) = (copies B r ++ pre) ++ (m :: T) := by
    rw [copies_succ_right]
    exact (congrArg (copies B r ++ ·) hpre).trans (by simp [List.append_assoc])
  have hB : B ≠ [] := by
    obtain ⟨xs, rfl⟩ := hb.head
    simp
  apply le_antisymm
  · by_cases hlo : forwardCurl (copies B (r + 1)) ≤ 1
    · exact hlo.trans (le_max_of_le_left (by omega))
    · obtain ⟨k, hk⟩ : ∃ k, forwardCurl (copies B (r + 1)) = k + 2 :=
        ⟨forwardCurl (copies B (r + 1)) - 2, by omega⟩
      obtain ⟨Y, hY, hrep⟩ := (forwardCurl_spec _ (k + 2) (by omega)).mp hk.ge
      rw [hk]
      by_cases hm : m ∈ Y
      · obtain ⟨j, hj, he⟩ := marker_period_is_power hb hm hrep
        have hlen := hrep.length_le
        rw [copies_len, copies_len, he, copies_len, Nat.mul_assoc] at hlen
        have hjk : k + 2 ≤ j * (k + 2) := by
          simpa using Nat.mul_le_mul_right (k + 2) hj
        have hpos : 0 < B.length := List.length_pos_iff.mpr hB
        exact le_max_of_le_left (hjk.trans (Nat.le_of_mul_le_mul_left hlen hpos))
      · rw [hshape] at hrep
        exact le_max_of_le_right ((forwardCurl_spec _ (k + 2) (by omega)).mpr
          ⟨Y, hY, marker_free_suffix hrep (marker_not_in_copies hm _)⟩)
  · apply max_le
    · exact (forwardCurl_spec _ (r + 1) (by omega)).mpr ⟨B, hB, List.suffix_refl _⟩
    · apply forwardCurl_suffix_mono
      rw [hshape]
      exact ⟨(copies B r ++ pre) ++ [m], by simp [List.append_assoc]⟩

end Round9.A157261

/-! Transfer of finite glue prefixes to the next promoted sequence, and
the first-occurrence bound used to finish glue once unboundedness is known. -/

namespace Round9.A157261

open Round8.A157261

theorem followsCurl_prefix {m : ℕ} {w p : List ℕ}
    (hw : FollowsCurl m w) (hp : p <+: w) : FollowsCurl m p := by
  obtain ⟨s, rfl⟩ := hp
  intro i hi
  have hv := hw i (hi.trans_le (List.length_append .. ▸ Nat.le_add_right ..))
  rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at hv

theorem followsCurl_eq_promoted {m : ℕ} {w : List ℕ}
    (hw : FollowsCurl m w) : w = promoted m w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton p x ih =>
    have heq := ih (followsCurl_prefix hw (List.prefix_append p [x]))
    have hx := followsCurl_at_cons hw (s := []) rfl
    simp only [List.length_append, List.length_singleton, promoted_succ]
    rw [← heq, ← hx]

theorem next_glue_transfer {m : ℕ} {B T V : List ℕ}
    (hb : TerminatedBlock m B T) (ht : forwardCurl T ≤ m) (hv : m ∉ V) :
    max (m + 1) (forwardCurl (copies B (m + 1) ++ V)) =
      max (m + 1) (forwardCurl (T ++ V)) := by
  by_cases hn : V = []
  · subst V
    rw [List.append_nil, List.append_nil, forwardCurl_copies hb]
    omega
  · rw [forwardCurl_glue_continuation hb hv hn]

theorem glue_prefix_follows {m : ℕ} {B T V : List ℕ}
    (hb : TerminatedBlock m B T) (ht : forwardCurl T ≤ m)
    (hT : FollowsCurl (m + 1) T) (hv : m ∉ V)
    (hw : FollowsCurl m (copies B (m + 1) ++ V)) :
    FollowsCurl (m + 1) (T ++ V) := by
  induction V using List.reverseRecOn with
  | nil => simpa using hT
  | append_singleton V x ih =>
    have hv' : m ∉ V := fun h => hv (List.mem_append_left _ h)
    have hx : x ≠ m := fun h => hv (by simp [h])
    rw [← List.append_assoc] at hw ⊢
    have hprev := ih hv' (followsCurl_prefix hw (List.prefix_append _ [x]))
    have hnow := followsCurl_at_cons hw (s := []) rfl
    have xge : m + 1 ≤ x := by omega
    have heq : x = max (m + 1) (forwardCurl (T ++ V)) := by
      rw [← next_glue_transfer hb ht hv']
      omega
    rw [heq]
    exact followsCurl_append _ _ hprev

theorem forwardCurl_at_first_letter {p : List ℕ} {x : ℕ}
    (hx : x ∉ p) : forwardCurl (p ++ [x]) = 1 := by
  have hlo : 1 ≤ forwardCurl (p ++ [x]) := forwardCurl_ge_one (by simp)
  apply le_antisymm _ hlo
  by_contra! hgt
  obtain ⟨Y, hY, hs⟩ := (forwardCurl_spec (p ++ [x]) 2 (by decide)).mp (by omega)
  have hy : Y <:+ p ++ [x] := by
    apply List.IsSuffix.trans _ hs
    exact ⟨copies Y 1, (copies_succ_right Y 1).symm⟩
  have hlen : [x].length ≤ Y.length := by
    simpa only [List.length_singleton] using Nat.succ_le_of_lt (List.length_pos_iff.mpr hY)
  obtain ⟨lead, hlead⟩ := List.suffix_of_suffix_length_le
    (List.suffix_append p [x]) hy hlen
  obtain ⟨before, hbefore⟩ := hs
  have htwo : copies Y 2 = Y ++ Y := by simp [copies]
  rw [htwo] at hbefore
  have heq : (before ++ Y ++ lead) ++ [x] = p ++ [x] := by
    calc
      (before ++ Y ++ lead) ++ [x] = before ++ (Y ++ (lead ++ [x])) := by
        simp [List.append_assoc]
      _ = _ := by rw [hlead, hbefore]
  have hp : before ++ Y ++ lead = p := List.append_cancel_right heq
  have hxy : x ∈ Y := by rw [← hlead]; simp
  exact hx (hp ▸ List.mem_append_left _ (List.mem_append_right _ hxy))

theorem first_letter_return_to_floor {m x : ℕ} {p s : List ℕ}
    (hw : FollowsCurl m ((p ++ [x]) ++ s))
    (hm : 1 ≤ m) (hx : x ∉ p) (hs : s ≠ []) :
    s.head hs = m := by
  cases s with
  | nil => contradiction
  | cons y ys =>
    have he := followsCurl_at_cons hw rfl
    change y = m
    rw [he, forwardCurl_at_first_letter hx, max_eq_left hm]

end Round9.A157261

/-! Reduce a failure of replication to an exact floor-containing repeated
suffix at an interior position. This is the first-discrepancy setup of
van de Bult et al., Theorem 5. -/

namespace Round9.A157261

open Round8.A157261

theorem floor_mem_of_mem_copies {m : ℕ} {Y : List ℕ} (k : ℕ)
    (hm : m ∈ copies Y k) : m ∈ Y := by
  induction k with
  | zero => simp [copies] at hm
  | succ k ih =>
    rw [copies, List.mem_append] at hm
    exact hm.elim id ih

theorem interior_replication_obstruction {m : ℕ} {L W : List ℕ}
    (hWL : L <:+ W) (hmL : m ∈ L) (hW : FollowsCurl m W)
    (hbad : max m (forwardCurl L) < max m (forwardCurl W)) :
    ∃ Y : List ℕ, Y ≠ [] ∧ m ∈ Y ∧
      copies Y (m + 1) <:+ W ∧ L <:+ copies Y (m + 1) ∧
      L ≠ copies Y (m + 1) ∧ forwardCurl L ≤ m := by
  obtain ⟨k, hk⟩ : ∃ k, forwardCurl W = k + 1 :=
    ⟨forwardCurl W - 1, by omega⟩
  obtain ⟨Y, hY, hYrep⟩ := (forwardCurl_spec W (k + 1) (by omega)).mp hk.ge
  have hlen : L.length < (copies Y (k + 1)).length := by
    by_contra! hle
    have hs := List.suffix_of_suffix_length_le hYrep hWL hle
    have hc := (forwardCurl_spec L (k + 1) (by omega)).mpr ⟨Y, hY, hs⟩
    omega
  have hLR := List.suffix_of_suffix_length_le hWL hYrep hlen.le
  have hmY := floor_mem_of_mem_copies (k + 1) (hLR.sublist.subset hmL)
  have hkm : k ≤ m := by
    by_cases hz : k = 0
    · omega
    · exact letter_ge_of_repeat_infix hW (Nat.pos_of_ne_zero hz) hYrep.isInfix m hmY
  have he : k = m := by omega
  subst k
  refine ⟨Y, hY, hmY, hYrep, hLR, ?_, by omega⟩
  intro h
  rw [h] at hlen
  omega

/-- Copy boundaries through copy m have the required next floor value. -/
theorem next_at_copy_boundary {m r : ℕ} {B T : List ℕ}
    (hb : TerminatedBlock m B T) (ht : forwardCurl T ≤ m) (hr : r + 1 ≤ m) :
    max m (forwardCurl (copies B (r + 1))) = m := by
  rw [forwardCurl_copies hb]
  omega

/-- The first proposed disagreement cannot be a decrease, since the
earlier copy's context is a suffix of the current context. -/
theorem not_decrease_at_copy_position {m : ℕ} {L W : List ℕ}
    (hWL : L <:+ W) :
    max m (forwardCurl L) ≤ max m (forwardCurl W) :=
  max_le_max_left m (forwardCurl_suffix_mono hWL)

end Round9.A157261

/-! Finite block/glue recursion. A completed block retains both sequence
prefixes, its unique tail, and the precise stop condition on the tail. -/

namespace Round9.A157261

open Round8.A157261

theorem length_copies (B : List ℕ) (r : ℕ) :
    (copies B r).length = B.length * r := by
  induction r with
  | zero => simp [copies]
  | succ r ih => simp [copies, ih, Nat.mul_succ, Nat.add_comm]

theorem forwardCurl_le_length (w : List ℕ) : forwardCurl w ≤ w.length := by
  by_cases h : forwardCurl w = 0
  · simp [h]
  obtain ⟨Y, hY, hs⟩ :=
    (forwardCurl_spec _ _ (Nat.pos_of_ne_zero h)).mp (Nat.le_refl (forwardCurl w))
  have hl := hs.length_le
  rw [length_copies] at hl
  have hpos : 0 < Y.length := List.length_pos_iff.mpr hY
  exact (by simpa using Nat.mul_le_mul_right (forwardCurl w) hpos : _ ≤ _).trans hl

theorem forwardCurl_copies_singleton (m r : ℕ) :
    forwardCurl (copies [m] r) = r := by
  apply le_antisymm
  · simpa [length_copies] using forwardCurl_le_length (copies [m] r)
  · cases r with
    | zero => omega
    | succ r =>
      exact (forwardCurl_spec _ _ (by omega)).mpr ⟨[m], by simp, List.suffix_refl _⟩

theorem followsCurl_copies_singleton (m r : ℕ) (hr : r ≤ m + 1) :
    FollowsCurl m (copies [m] r) := by
  induction r with
  | zero => simp [copies, FollowsCurl]
  | succ r ih =>
    have he : max m (forwardCurl (copies [m] r)) = m := by
      rw [forwardCurl_copies_singleton, max_eq_left (by omega)]
    simpa only [copies_succ_right, he] using
      followsCurl_append m (copies [m] r) (ih (by omega))

inductive FinishedBlock (m : ℕ) : List ℕ → List ℕ → Prop where
  | initial : FinishedBlock m (copies [m] (m + 1) ++ [m + 1]) [m + 1]
  | extend {B T S} :
      FinishedBlock m B T →
      m ∉ S →
      S ≠ [] →
      FollowsCurl m (copies B (m + 1) ++ S) →
      forwardCurl (T ++ S) ≤ m →
      FinishedBlock m (copies B (m + 1) ++ S) (T ++ S)

theorem FinishedBlock.invariants {m : ℕ} (hm : 1 ≤ m) {B T : List ℕ}
    (h : FinishedBlock m B T) :
    TerminatedBlock m B T ∧ FollowsCurl m B ∧
      FollowsCurl (m + 1) T ∧ forwardCurl T ≤ m := by
  induction h with
  | initial =>
    refine ⟨initial_terminated_block m, ?_, ?_, ?_⟩
    · have he : max m (forwardCurl (copies [m] (m + 1))) = m + 1 := by
        rw [forwardCurl_copies_singleton, max_eq_right (by omega)]
      simpa only [he] using
        followsCurl_append m _ (followsCurl_copies_singleton m (m + 1) le_rfl)
    · have he : max (m + 1) (forwardCurl []) = m + 1 :=
        max_eq_left ((forwardCurl_le_length []).trans (by simp))
      simpa only [List.nil_append, he] using
        followsCurl_append (m + 1) [] (by simp [FollowsCurl])
    · have he : forwardCurl [m + 1] = 1 := forwardCurl_at_first_letter (p := []) (by simp)
      omega
  | extend h hf hn hw hstop ih =>
    exact ⟨extend_terminated_block ih.1 hf hn m, hw,
      glue_prefix_follows ih.1 ih.2.2.2 ih.2.2.1 hf hw, hstop⟩

/-- The precise finite replication statement needed before building the
next glue. At successive copy boundaries the next floor letter is
already supplied by `next_at_copy_boundary`. -/
def ReplicatesFinishedBlocks : Prop :=
  ∀ m ≥ 1, ∀ B T : List ℕ, FinishedBlock m B T →
    FollowsCurl m (copies B (m + 1))

/-- When the next occurrence of the floor is located in a generated
word, the preceding nonempty marker-free glue finishes a block,
without a new return-to-floor premise on the promoted tail. -/
theorem FinishedBlock.extend_at_floor {m : ℕ} (hm : 1 ≤ m) {B T S : List ℕ}
    (h : FinishedBlock m B T) (hf : m ∉ S) (hn : S ≠ [])
    (hw : FollowsCurl m ((copies B (m + 1) ++ S) ++ [m])) :
    FinishedBlock m (copies B (m + 1) ++ S) (T ++ S) := by
  have he : m = max m (forwardCurl (copies B (m + 1) ++ S)) :=
    followsCurl_at_cons hw (s := []) rfl
  have hc := forwardCurl_glue_continuation (h.invariants hm).1 hf hn (r := m)
  exact h.extend hf hn (followsCurl_prefix hw (List.prefix_append _ [m])) (by omega)

end Round9.A157261

/-! Finite-word form of Corollaries 6 and 7 of van de Bult et al.
Replication supplies arbitrary continuation through different glue strings
or through an arbitrarily long prefix of the current one. -/

namespace Round9.A157261

open Round8.A157261

theorem promoted_prefix_mono {m i j : ℕ} (h : i ≤ j) :
    promoted m i <+: promoted m j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j hj ih =>
    exact ih.trans (by rw [promoted_succ]; exact List.prefix_append _ _)

theorem followsCurl_has_extension {m : ℕ} {W : List ℕ}
    (hW : FollowsCurl m W) (n : ℕ) :
    ∃ V : List ℕ, V.length = n ∧ FollowsCurl m (W ++ V) := by
  have hp := promoted_prefix_mono (m := m) (i := W.length) (j := W.length + n) (by omega)
  rw [← followsCurl_eq_promoted hW] at hp
  obtain ⟨V, hV⟩ := hp
  have hlen := congrArg List.length hV
  rw [promoted_length, List.length_append] at hlen
  exact ⟨V, by omega, hV ▸ promoted_followsCurl m (W.length + n)⟩

theorem split_first_letter {m : ℕ} {V : List ℕ} (h : m ∈ V) :
    ∃ S rest : List ℕ, m ∉ S ∧ V = S ++ m :: rest := by
  induction V with
  | nil => simp at h
  | cons x xs ih =>
    by_cases he : x = m
    · subst x
      exact ⟨[], xs, by simp, rfl⟩
    · obtain ⟨S, rest, hS, hxs⟩ := ih (List.mem_cons.mp h |>.resolve_left (Ne.symm he))
      exact ⟨x :: S, rest, by simp [Ne.symm he, hS], by rw [hxs]; rfl⟩

private theorem glue_context_suffix {m : ℕ} {B T V : List ℕ}
    (hb : TerminatedBlock m B T) : T ++ V <:+ copies B (m + 1) ++ V := by
  obtain ⟨p, hp⟩ := hb.suffix
  refine ⟨(copies B m ++ p) ++ [m], ?_⟩
  rw [copies_succ_right]
  exact (by simp [List.append_assoc] : _ = (copies B m ++ (p ++ m :: T)) ++ V).trans
    (congrArg (fun X => (copies B m ++ X) ++ V) hp.symm)

private theorem glue_is_nonempty {m : ℕ} {B T S rest : List ℕ}
    (hb : TerminatedBlock m B T)
    (h : FollowsCurl m (copies B (m + 1) ++ (S ++ m :: rest))) :
    S ≠ [] := by
  intro hz
  subst S
  simp only [List.nil_append] at h
  have he := followsCurl_at_cons h rfl
  have hc := forwardCurl_copies hb (r := m)
  omega

/-- Every desired length of the next promoted word is visible within
some finite word of the current floor, assuming block replication. This
works even when a particular glue has yet to terminate. -/
theorem FinishedBlock.extend_tail_to_length (rep : ReplicatesFinishedBlocks)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {B T : List ℕ}
    (h : FinishedBlock m B T) :
    ∃ W U : List ℕ, FollowsCurl m W ∧ FollowsCurl (m + 1) U ∧
      T <+: U ∧ U <:+ W ∧ T.length + n ≤ U.length := by
  induction n using Nat.strong_induction_on generalizing B T with
  | h n ih =>
    obtain ⟨hb, hB, hT, ht⟩ := h.invariants hm
    obtain ⟨V, hlen, hv⟩ := followsCurl_has_extension (rep m hm B T h) n
    by_cases hmv : m ∈ V
    · obtain ⟨S, rest, hf, hV⟩ := split_first_letter hmv
      rw [hV] at hv hlen
      have hn := glue_is_nonempty hb hv
      have hpos : 0 < S.length := List.length_pos_iff.mpr hn
      have hs : S.length ≤ n := by
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hv' : FollowsCurl m ((copies B (m + 1) ++ S) ++ [m]) := by
        apply followsCurl_prefix hv
        refine ⟨rest, ?_⟩
        simp [List.append_assoc]
      have hfinished := h.extend_at_floor hm hf hn hv'
      obtain ⟨W, U, hw, hu, hp, hsu, hlen'⟩ :=
        ih (n - S.length) (by omega) hfinished
      refine ⟨W, U, hw, hu, (List.prefix_append T S).trans hp, hsu, ?_⟩
      simp only [List.length_append] at hlen'
      omega
    · exact ⟨_, _, hv, glue_prefix_follows hb ht hT hmv hv,
        List.prefix_append T V, glue_context_suffix hb, by simp [hlen]⟩

theorem promoted_next_prefix_infix (rep : ReplicatesFinishedBlocks)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ j, promoted (m + 1) n <:+: promoted m j := by
  obtain ⟨W, U, hw, hu, _, hs, hlen⟩ :=
    (FinishedBlock.initial (m := m)).extend_tail_to_length rep hm n
  refine ⟨W.length, ?_⟩
  rw [← followsCurl_eq_promoted hw]
  apply List.IsInfix.trans _ hs.isInfix
  rw [followsCurl_eq_promoted hu]
  exact (promoted_prefix_mono (by omega)).isInfix

theorem promoted_contains_every_letter (rep : ReplicatesFinishedBlocks)
    {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    ∃ j, m + d ∈ promoted m j := by
  induction d generalizing m with
  | zero =>
    refine ⟨1, ?_⟩
    have he : max m (forwardCurl []) = m :=
      max_eq_left ((forwardCurl_le_length []).trans (by simp))
    change m ∈ promoted m (0 + 1)
    rw [promoted_succ]
    change m ∈ [] ++ [max m (forwardCurl [])]
    simp [he]
  | succ d ih =>
    obtain ⟨j, hj⟩ := ih (m := m + 1) (by omega)
    obtain ⟨k, hk⟩ := promoted_next_prefix_infix rep hm j
    have hk' := hk.sublist.subset hj
    exact ⟨k, by simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hk'⟩

private theorem exists_fresh_above (m : ℕ) (W : List ℕ) : ∃ x ≥ m, x ∉ W := by
  have hb : ∃ u, ∀ x ∈ W, x < u := by
    induction W with
    | nil => exact ⟨0, by simp⟩
    | cons y ys ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨max (y + 1) u, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      · exact lt_of_lt_of_le (hu x hx) (le_max_right _ _)
  obtain ⟨u, hu⟩ := hb
  exact ⟨max m u, le_max_left _ _, fun h => (not_lt_of_ge (le_max_right m u)) (hu _ h)⟩

theorem followsCurl_can_return_to_floor (rep : ReplicatesFinishedBlocks)
    {m : ℕ} (hm : 1 ≤ m) {W : List ℕ}
    (hw : FollowsCurl m W) :
    ∃ S : List ℕ, m ∉ S ∧ FollowsCurl m ((W ++ S) ++ [m]) := by
  obtain ⟨x, hmx, hnew⟩ := exists_fresh_above m W
  obtain ⟨j, hj⟩ := promoted_contains_every_letter rep hm (x - m)
  rw [Nat.add_sub_of_le hmx] at hj
  let N := max j W.length
  have hWpre : W <+: promoted m N := by
    rw [followsCurl_eq_promoted hw]
    exact promoted_prefix_mono (le_max_right _ _)
  have hx := (promoted_prefix_mono (m := m) (le_max_left j W.length)).sublist.subset hj
  obtain ⟨P, R, hP, he⟩ := split_first_letter hx
  have hPx : P ++ [x] <+: promoted m N :=
    ⟨R, by simpa [N, List.append_assoc] using he.symm⟩
  have hlen : W.length ≤ P.length := by
    by_contra! hlt
    have hmem : x ∈ W :=
      (List.prefix_of_prefix_length_le hPx hWpre (by simp; omega)).sublist.subset
        (List.mem_append_right P (by simp))
    exact hnew hmem
  have hpre : P <+: promoted m N := (List.prefix_append P [x]).trans hPx
  obtain ⟨V, hV⟩ := List.prefix_of_prefix_length_le hWpre hpre hlen
  have hmnext : max m (forwardCurl (P ++ [x])) = m := by
    rw [forwardCurl_at_first_letter hP, max_eq_left hm]
  have hn : FollowsCurl m ((P ++ [x]) ++ [m]) := by
    simpa only [hmnext] using
      followsCurl_append m _ (followsCurl_prefix (promoted_followsCurl m N) hPx)
  rw [← hV, List.append_assoc, List.append_assoc] at hn
  have hall : m ∈ V ++ ([x] ++ [m]) := by simp
  obtain ⟨S, tail, hs, htail⟩ := split_first_letter hall
  rw [htail] at hn
  exact ⟨S, hs, followsCurl_prefix hn ⟨tail, by simp [List.append_assoc]⟩⟩

theorem FinishedBlock.exists_extension (rep : ReplicatesFinishedBlocks)
    {m : ℕ} (hm : 1 ≤ m) {B T : List ℕ}
    (h : FinishedBlock m B T) :
    ∃ S : List ℕ, m ∉ S ∧ S ≠ [] ∧
      FinishedBlock m (copies B (m + 1) ++ S) (T ++ S) := by
  obtain ⟨S, hs, hw⟩ := followsCurl_can_return_to_floor rep hm (rep m hm B T h)
  have hw' : FollowsCurl m (copies B (m + 1) ++ (S ++ m :: [])) := by
    simpa only [List.append_assoc] using hw
  have hn := glue_is_nonempty (h.invariants hm).1 hw'
  exact ⟨S, hs, hn, h.extend_at_floor hm hs hn hw⟩

end Round9.A157261

/-! Terminal-tail geometry at the first possible discrepancy in a block copy. -/

namespace Round9.A157261

open Round8.A157261

private theorem terminal_gap_ge_block {m r : ℕ} {B T p q p' q' : List ℕ}
    (hb : TerminatedBlock m B T)
    (h : copies B r = p ++ (T ++ q))
    (h' : copies B r = p' ++ (T ++ q'))
    (hlt : q.length < q'.length) : B.length ≤ q'.length - q.length := by
  obtain ⟨i, hi⟩ := terminal_occurrence_grid hb r h
  obtain ⟨j, hj⟩ := terminal_occurrence_grid hb r h'
  rw [hi, hj, length_copies, length_copies] at hlt ⊢
  have hij : i + 1 ≤ j := by
    by_contra! hji
    exact (not_lt_of_ge (Nat.mul_le_mul_left B.length (show j ≤ i by omega))) hlt
  have hgap := Nat.mul_le_mul_left B.length hij
  rw [Nat.mul_succ] at hgap
  omega

/-- A terminal tail inside a short repeated period cannot move one period
in either direction. A shift would give two distinct grid positions. -/
private theorem terminal_tail_cannot_shift {m r k : ℕ} {B T P R Y A L : List ℕ}
    (hb : TerminatedBlock m B T) (hY : Y ≠ []) (hshort : Y.length < B.length)
    (hfull : copies B r = P ++ (copies Y (k + 1) ++ R))
    (hcut : copies Y (k + 1) = A ++ (T ++ L)) :
    A.length < Y.length ∧ L.length < Y.length := by
  have hpos := List.length_pos_iff.mpr hY
  have hocc : copies B r = (P ++ A) ++ (T ++ (L ++ R)) := by
    rw [hfull, hcut]
    simp [List.append_assoc]
  constructor
  · by_contra! hge
    have hYpre : Y <+: copies Y (k + 1) := ⟨copies Y k, rfl⟩
    obtain ⟨A', hA⟩ := List.prefix_of_prefix_length_le hYpre ⟨T ++ L, hcut.symm⟩ hge
    have hm : copies Y k = A' ++ (T ++ L) := by
      apply List.append_cancel_left (as := Y)
      simpa only [copies, List.append_assoc, ← hA] using hcut
    have hocc' : copies B r = (P ++ A') ++ (T ++ (L ++ Y ++ R)) := by
      rw [hfull, copies_succ_right Y k, hm]
      simp [List.append_assoc]
    have hgap := terminal_gap_ge_block hb hocc hocc' (by simp; omega)
    simp only [List.length_append] at hgap
    omega
  · by_contra! hge
    have hYsu : Y <:+ copies Y (k + 1) := ⟨copies Y k, (copies_succ_right Y k).symm⟩
    have hLsu : L <:+ copies Y (k + 1) := ⟨A ++ T, by simpa [List.append_assoc] using hcut.symm⟩
    obtain ⟨L', hL⟩ := List.suffix_of_suffix_length_le hYsu hLsu hge
    have hm : copies Y k = A ++ (T ++ L') := by
      apply List.append_cancel_right (bs := Y)
      simpa only [copies_succ_right Y k, List.append_assoc, ← hL] using hcut
    have hocc' : copies B r = (P ++ Y ++ A) ++ (T ++ (L' ++ R)) := by
      rw [hfull, copies, hm]
      simp [List.append_assoc]
    have hgap := terminal_gap_ge_block hb hocc' hocc (by rw [← hL]; simp; omega)
    rw [← hL] at hgap
    simp only [List.length_append] at hgap
    omega

/-- If the period covers the old terminal tail, a floor-one period must
straddle the unique boundary. At higher floors it cannot occur at all. -/
theorem covering_terminal_tail {m j : ℕ} {B T L Y : List ℕ}
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) (hb : TerminatedBlock m B T)
    (hL : L <+: B) (hLstrict : L ≠ B) (hY : m ∈ Y)
    (hrep : copies Y (m + 1) <:+ copies B j ++ L)
    (hcover : T ++ L <:+ copies Y (m + 1)) :
    m = 1 ∧ j = 1 ∧ ∃ P V W : List ℕ,
      V ≠ [] ∧ W ≠ [] ∧ T = V ++ W ∧ Y = W ++ L ∧ B = P ++ Y ++ W := by
  have hrepLen := hrep.length_le
  obtain ⟨P, hP⟩ := hrep
  obtain ⟨A, hA⟩ := hcover
  obtain ⟨R, hR⟩ := hL
  have hlen := congrArg List.length hR
  simp only [List.length_append] at hlen
  have hlt : L.length < B.length := by
    have hne : R ≠ [] := by
      intro hz
      subst R
      exact hLstrict (by simpa using hR)
    have := List.length_pos_iff.mpr hne
    omega
  have hshort : Y.length < B.length := by
    by_contra! hle
    have hs := hrepLen
    simp only [length_copies, List.length_append] at hs
    have hmul := Nat.mul_le_mul (show B.length ≤ Y.length by omega) (show j + 1 ≤ m + 1 by omega)
    rw [Nat.mul_succ] at hmul
    omega
  have hfull : copies B (j + 1) = P ++ (copies Y (m + 1) ++ R) := by
    rw [copies_succ_right]
    calc
      copies B j ++ B = copies B j ++ (L ++ R) := congrArg (copies B j ++ ·) hR.symm
      _ = P ++ (copies Y (m + 1) ++ R) := by rw [← List.append_assoc, ← hP, List.append_assoc]
  have hcut : copies Y (m + 1) = A ++ (T ++ L) := hA.symm
  have hYn : Y ≠ [] := by intro h; simp [h] at hY
  obtain ⟨hAshort, hLshort⟩ := terminal_tail_cannot_shift hb hYn hshort hfull hcut
  obtain ⟨V, hV⟩ : A <+: Y :=
    List.prefix_of_prefix_length_le ⟨T ++ L, hcut.symm⟩ ⟨copies Y m, rfl⟩ hAshort.le
  obtain ⟨W, hW⟩ : L <:+ Y :=
    List.suffix_of_suffix_length_le ⟨A ++ T, by simpa [List.append_assoc] using hcut.symm⟩
      ⟨copies Y m, (copies_succ_right Y m).symm⟩ hLshort.le
  have hVn : V ≠ [] := by
    intro h
    subst V
    simp only [List.append_nil] at hV
    exact (Nat.ne_of_lt hAshort) (congrArg List.length hV)
  have hWn : W ≠ [] := by
    intro h
    subst W
    simp only [List.nil_append] at hW
    exact (Nat.ne_of_lt hLshort) (congrArg List.length hW)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hexpand : copies Y (k + 1 + 1) = Y ++ copies Y k ++ Y := by
    rw [copies_succ_right Y (k + 1)]
    rfl
  have hT : T = V ++ copies Y k ++ W := by
    apply List.append_cancel_left (as := A)
    apply List.append_cancel_right (bs := L)
    calc
      (A ++ T) ++ L = copies Y (k + 1 + 1) := by simpa [List.append_assoc] using hcut.symm
      _ = (A ++ (V ++ copies Y k ++ W)) ++ L := by
        rw [hexpand]
        calc
          Y ++ copies Y k ++ Y = (A ++ V) ++ copies Y k ++ (W ++ L) := by rw [hV, hW]
          _ = _ := by simp [List.append_assoc]
  have hk : k = 0 := by
    by_contra h
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    apply hb.marker_free
    simp [hT, copies, hY]
  subst k
  have hjone : j = 1 := by omega
  subst j
  have hB : B = P ++ Y ++ W := by
    apply List.append_cancel_right (bs := L)
    calc
      B ++ L = P ++ copies Y (0 + 1 + 1) := by simpa [copies] using hP.symm
      _ = (P ++ Y ++ W) ++ L := by
        rw [hexpand]
        simpa [copies, List.append_assoc] using congrArg ((P ++ Y) ++ ·) hW.symm
  exact ⟨rfl, rfl, P, V, W, hVn, hWn, by simpa [copies] using hT, hW.symm, hB⟩

/-- If the repeat fits into the terminal tail and the local prefix, its
second period begins in the local prefix and forces a repeat there. -/
theorem repeat_in_terminal_tail_impossible {m : ℕ} {T L Y : List ℕ}
    (hm : 1 ≤ m) (hfree : m ∉ T) (hTm : ∀ x ∈ T, m ≤ x)
    (hL : FollowsCurl m L) (hY : m ∈ Y)
    (hrep : copies Y (m + 1) <:+ T ++ L)
    (hlocal : L <:+ copies Y (m + 1)) (hstrict : L ≠ copies Y (m + 1))
    (hc : forwardCurl L ≤ m) : False := by
  obtain ⟨P, hP⟩ := hrep
  have hshape : T ++ L = (P ++ Y) ++ copies Y m := by
    simpa only [copies, List.append_assoc] using hP.symm
  have hlen : (copies Y m).length ≤ L.length := by
    by_contra! hlt
    have hle : (P ++ Y).length ≤ T.length := by
      have h := congrArg List.length hshape
      simp only [List.length_append] at h ⊢
      omega
    have hpre : P ++ Y <+: T :=
      List.prefix_of_prefix_length_le ⟨copies Y m, hshape.symm⟩ (List.prefix_append T L) hle
    exact hfree (hpre.sublist.subset (List.mem_append_right P hY))
  have hlocalsuf : L <:+ T ++ L := ⟨T, rfl⟩
  have hs : copies Y m <:+ L :=
    List.suffix_of_suffix_length_le ⟨P ++ Y, hshape.symm⟩ hlocalsuf hlen
  obtain ⟨X, hX⟩ := hs
  have hXL : X.length < Y.length := by
    have h : L.length < (copies Y (m + 1)).length :=
      lt_of_le_of_ne hlocal.length_le (fun he => hstrict (hlocal.eq_of_length he))
    have hXlen := congrArg List.length hX
    simp only [List.length_append] at hXlen
    have he : (copies Y (m + 1)).length = Y.length + (copies Y m).length := by
      rw [copies, List.length_append]
    rw [he] at h
    omega
  have hcomp : P ++ Y = T ++ X := by
    apply List.append_cancel_right (bs := copies Y m)
    rw [← hshape, List.append_assoc, hX]
  obtain ⟨V, hV⟩ : X <:+ Y :=
    List.suffix_of_suffix_length_le ⟨T, hcomp.symm⟩ ⟨P, rfl⟩ hXL.le
  have hVn : V ≠ [] := by
    intro hz
    subst V
    simp only [List.nil_append] at hV
    exact (Nat.ne_of_lt hXL) (congrArg List.length hV)
  obtain ⟨x, V', rfl⟩ := List.exists_cons_of_ne_nil hVn
  have hTc : P ++ (x :: V') = T := by
    apply List.append_cancel_right (bs := X)
    rw [List.append_assoc, hV, hcomp]
  have hxT : x ∈ T := by rw [← hTc]; simp
  have hx : m < x := lt_of_le_of_ne (hTm x hxT) (fun h => hfree (h.symm ▸ hxT))
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hLX : L = X ++ x :: ((V' ++ X) ++ copies Y k) := by
    rw [← hX, copies]
    exact congrArg (fun Z => X ++ (Z ++ copies Y k)) hV.symm
  have hval := followsCurl_at_cons hL hLX
  have hYL : Y <:+ L := ⟨X ++ copies Y k, by rw [← hX, copies_succ_right]; simp [List.append_assoc]⟩
  have hXY : X <:+ Y := ⟨x :: V', hV⟩
  have hle := forwardCurl_suffix_mono (hXY.trans hYL)
  omega

end Round9.A157261

/-! Shortest periods for the floor-one case in the replication proof. -/

namespace Round9.A157261

open Round8.A157261

structure ShortestPeriod (P Y : List ℕ) (k : ℕ) : Prop where
  nonempty : Y ≠ []
  repeat_suffix : copies Y k <:+ P
  minimal : ∀ Z, Z ≠ [] → copies Z k <:+ P → Y.length ≤ Z.length

theorem shortestPeriod_exists {P : List ℕ} {k : ℕ} (hk : 0 < k)
    (h : k ≤ forwardCurl P) : ∃ Y, ShortestPeriod P Y k := by
  classical
  obtain ⟨Z, hZ, hrep⟩ := (forwardCurl_spec P k hk).mp h
  let fits : ℕ → Prop := fun n => ∃ Y : List ℕ, Y.length = n ∧ Y ≠ [] ∧ copies Y k <:+ P
  have hex : ∃ n, fits n := ⟨Z.length, Z, rfl, hZ, hrep⟩
  obtain ⟨Y, hlen, hY, hy⟩ := Nat.find_spec hex
  exact ⟨Y, hY, hy, fun U hu hU => hlen.trans_le (Nat.find_min' hex ⟨U, rfl, hu, hU⟩)⟩

theorem ShortestPeriod.of_suffix {P L Y Z : List ℕ} {k : ℕ}
    (h : ShortestPeriod P Y k) (hs : L <:+ P)
    (hZ : Z ≠ []) (hzt : copies Z k <:+ L) : ShortestPeriod L Y k := by
  have hle := h.minimal Z hZ (hzt.trans hs)
  have hfit : (copies Y k).length ≤ L.length := by
    simpa only [length_copies] using (Nat.mul_le_mul_right k hle).trans (by
      simpa only [length_copies] using hzt.length_le)
  exact ⟨h.nonempty, List.suffix_of_suffix_length_le h.repeat_suffix hs hfit,
    fun U hu hU => h.minimal U hu (hU.trans hs)⟩

theorem copies_prefix_position {B P : List ℕ} {x : ℕ} (r : ℕ)
    (hp : P ++ [x] <+: copies B r) :
    ∃ j < r, ∃ L R, P = copies B j ++ L ∧ B = L ++ x :: R := by
  induction r generalizing P with
  | zero => have h := hp.length_le; simp [copies] at h
  | succ r ih =>
    have hP : P <+: copies B (r + 1) := (List.prefix_append P [x]).trans hp
    have hB : B <+: copies B (r + 1) := ⟨copies B r, rfl⟩
    by_cases hlt : P.length < B.length
    · obtain ⟨R, hR⟩ := List.prefix_of_prefix_length_le hp hB (by simp; omega)
      exact ⟨0, by omega, P, R, by simp [copies], by simpa [List.append_assoc] using hR.symm⟩
    · obtain ⟨L, hL⟩ := List.prefix_of_prefix_length_le hB hP (by omega)
      have hl : L ++ [x] <+: copies B r := by
        obtain ⟨Q, hQ⟩ := hp
        refine ⟨Q, List.append_cancel_left (as := B) ?_⟩
        simpa only [← hL, List.append_assoc, copies] using hQ
      obtain ⟨j, hj, U, R, hU, hR⟩ := ih hl
      exact ⟨j + 1, by omega, U, R, by rw [← hL, hU, copies, List.append_assoc], hR⟩

/-- A shortest floor-bearing period at a high letter in a finished
floor-one block is the singleton floor or an earlier complete block. -/
theorem FinishedBlock.shortest_floor_period {B T : List ℕ} (hB : FinishedBlock 1 B T)
    {P R Y : List ℕ} {x : ℕ} (hpos : B = P ++ x :: R) (hx : 2 ≤ x)
    (hY : ShortestPeriod P Y x) (hy : 1 ∈ Y) :
    Y = [1] ∨ ∃ U, FinishedBlock 1 Y U ∧ copies Y 2 <+: B := by
  induction hB generalizing P R Y x with
  | initial =>
    have hn : (copies [1] (1 + 1)).length = 2 := rfl
    have hple : P.length ≤ 2 := by
      have hl := congrArg List.length hpos
      simp only [List.length_append, List.length_cons, List.length_nil, hn] at hl
      omega
    have hp : P ++ [x] <+: copies [1] (1 + 1) ++ [1 + 1] :=
      ⟨R, by simpa [List.append_assoc] using hpos.symm⟩
    have hplen : P.length = 2 := by
      by_contra! hne
      have hs : P ++ [x] <+: copies [1] (1 + 1) :=
        List.prefix_of_prefix_length_le hp (List.prefix_append _ _) (by simp [hn]; omega)
      have hxmem := hs.sublist.subset (show x ∈ P ++ [x] by simp)
      have hx1 := floor_mem_of_mem_copies (1 + 1) hxmem
      simp at hx1
      omega
    have hP : P = copies [1] (1 + 1) := by
      apply List.IsPrefix.eq_of_length _ (by omega)
      exact List.prefix_of_prefix_length_le ((List.prefix_append P [x]).trans hp)
        (List.prefix_append _ _) (by omega)
    have hxu : x ≤ 2 := by
      have hc := hY.repeat_suffix.length_le
      rw [hP, length_copies, hn] at hc
      have hlen := List.length_pos_iff.mpr hY.nonempty
      have hmul := Nat.mul_le_mul_right x hlen
      simp only [Nat.one_mul] at hmul
      omega
    have hx2 : x = 2 := by omega
    have hl := hY.minimal [1] (by simp) (by rw [hP, hx2])
    have hly : Y.length = 1 := by
      have hpY := List.length_pos_iff.mpr hY.nonempty
      simp at hl
      omega
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hly
    simp [eq_comm] at hy
    exact Or.inl (congrArg (fun z : ℕ => [z]) hy)
  | @extend B T S hprev hf hn hgen hstop ih =>
    have hP : P <+: copies B (1 + 1) ++ S := ⟨x :: R, hpos.symm⟩
    have hPx : P ++ [x] <+: copies B (1 + 1) ++ S :=
      ⟨R, by simpa [List.append_assoc] using hpos.symm⟩
    obtain ⟨hb, hgenB, _, ht⟩ := hprev.invariants (by decide)
    by_cases hi : P.length < (copies B (1 + 1)).length
    · have hwithin : P ++ [x] <+: copies B (1 + 1) :=
        List.prefix_of_prefix_length_le hPx (List.prefix_append _ _) (by simp; omega)
      obtain ⟨j, hj, L, Q, hp, hB⟩ := copies_prefix_position _ hwithin
      have hxval := followsCurl_at_cons hgenB hB
      have hxCurl : x ≤ forwardCurl L := by omega
      obtain ⟨Z, hZ, hz⟩ := (forwardCurl_spec L x (by omega)).mp hxCurl
      have hLs : L <:+ P := ⟨copies B j, hp.symm⟩
      rcases ih hB hx (hY.of_suffix hLs hZ hz) hy with he | ⟨U, hU, hpre⟩
      · exact Or.inl he
      · apply Or.inr
        refine ⟨U, hU, hpre.trans ?_⟩
        exact (show B <+: copies B (1 + 1) from ⟨copies B 1, rfl⟩).trans (List.prefix_append _ _)
    · obtain ⟨V, hV⟩ := List.prefix_of_prefix_length_le (List.prefix_append (copies B (1 + 1)) S)
          hP (by omega)
      by_cases hVz : V = []
      · subst V
        simp only [List.append_nil] at hV
        have hxval := followsCurl_at_cons hgen hpos
        have hc := forwardCurl_copies hb (r := 1)
        rw [← hV] at hxval
        have hx2 : x = 2 := by omega
        have hYY : copies Y (0 + 2) <:+ copies B (1 + 1) := by
          simpa only [hV, hx2] using hY.repeat_suffix
        obtain ⟨j, hj, hshape⟩ := marker_period_is_power hb hy hYY
        have hBn : B ≠ [] := by obtain ⟨Z, rfl⟩ := hb.head; simp
        have hylen := hY.minimal B hBn (by simpa only [hV, hx2] using
          (List.suffix_refl (copies B (1 + 1))))
        have hBlen := List.length_pos_iff.mpr hBn
        rw [hshape, length_copies] at hylen
        have hj1 : j = 1 := by
          by_contra! h
          have hn2 := Nat.mul_le_mul_left B.length (show 2 ≤ j by omega)
          rw [Nat.mul_succ, Nat.mul_one] at hn2
          omega
        have hYB : Y = B := by simpa [hj1, copies] using hshape
        rw [hYB]
        exact Or.inr ⟨T, hprev, List.prefix_append _ _⟩
      · have hS : S = V ++ x :: R := by
          apply List.append_cancel_left (as := copies B (1 + 1))
          rw [hpos, ← hV, List.append_assoc]
        have hVfree : 1 ∉ V := fun ht => hf ((show V <+: S from ⟨x :: R, hS.symm⟩).sublist.subset ht)
        obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
        exact (glue_period_avoids_marker hb hVfree hVz (by simpa only [← hV] using hY.repeat_suffix) hy).elim

end Round9.A157261

/-! Finite replication of the completed curling blocks, using the first
possible disagreement in a new copy. -/

namespace Round9.A157261

open Round8.A157261

private theorem copies_suffix_mono (Y : List ℕ) {j k : ℕ} (h : j ≤ k) :
    copies Y j <:+ copies Y k := by
  induction k, h using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ k hk ih => exact ih.trans ⟨Y, rfl⟩

private theorem followsCurl_floor {m : ℕ} {W : List ℕ} (h : FollowsCurl m W)
    {x : ℕ} (hx : x ∈ W) : m ≤ x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [h i hi]
  exact le_max_left _ _

private theorem terminal_tail_suffix {m : ℕ} {B T : List ℕ}
    (h : TerminatedBlock m B T) : T <:+ B := by
  obtain ⟨P, hP⟩ := h.suffix
  exact ⟨P ++ [m], by simpa [List.append_assoc] using hP.symm⟩

private theorem shortest_square_not_inside {P Y Q : List ℕ} (hY : ShortestPeriod P Y 2)
    (hQ : Q ≠ []) (hs : copies Q 2 <:+ Y) : False := by
  have hY2 : Y <:+ copies Y 2 := ⟨Y, by simp [copies]⟩
  have hYP := hY2.trans hY.repeat_suffix
  have hd := hY.minimal Q hQ (hs.trans hYP)
  have hp := List.length_pos_iff.mpr hQ
  have hl := hs.length_le
  rw [length_copies] at hl
  omega

private theorem prefix_ending_in_tail_eq_block {Q U L : List ℕ}
    (hQ : TerminatedBlock 1 Q U) (hL : L <+: copies Q 2)
    (hU : U <:+ L) (hlt : L.length < (copies Q 2).length) : L = Q := by
  have hlen := hU.length_le
  have hpos := List.length_pos_iff.mpr hQ.nonempty
  obtain ⟨R, hR⟩ := hL
  obtain ⟨P, hP⟩ := hU
  obtain ⟨k, hk⟩ := terminal_occurrence_grid hQ 2 (p := P) (q := R) (by
    rw [← hR, ← hP]; simp [List.append_assoc])
  have h := congrArg List.length hR
  rw [hk, List.length_append, length_copies, length_copies] at h
  rw [length_copies] at hlt
  have hk1 : k = 1 := by
    rcases k with _ | k
    · simp at h
      omega
    · by_contra! hn
      have hmul := Nat.mul_le_mul_left Q.length (show 2 ≤ k + 1 by omega)
      omega
  rw [hk1, Nat.mul_one, Nat.mul_succ, Nat.mul_one] at h
  have hQpre : Q <+: copies Q 2 := ⟨copies Q 1, rfl⟩
  have hLp : L <+: copies Q 2 := ⟨R, hR⟩
  exact (List.prefix_of_prefix_length_le hLp hQpre (by omega)).eq_of_length (by omega)

private theorem floor_one_cover_impossible {B T L Y P V W : List ℕ}
    (hB : FinishedBlock 1 B T) (hL : L <+: B) (hLmem : 1 ∈ L)
    (hW : W ≠ []) (hT : T = V ++ W) (hY : Y = W ++ L)
    (hshape : B = P ++ Y ++ W) (hmin : ShortestPeriod (B ++ L) Y 2) : False := by
  obtain ⟨hb, hgen, hgent, hstop⟩ := hB.invariants (by decide)
  obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_ne_nil hW
  have hwT : w ∈ T := by rw [hT]; simp
  have hw := followsCurl_floor hgent hwT
  have hpos := followsCurl_at_cons hgen hshape
  have hc : w ≤ forwardCurl (P ++ Y) := by omega
  obtain ⟨Q, hQ⟩ := shortestPeriod_exists (by omega) hc
  have hYH : Y <:+ P ++ Y := List.suffix_append _ _
  have hQLong : Y.length < (copies Q w).length := by
    by_contra! h
    exact shortest_square_not_inside hmin hQ.nonempty
      ((copies_suffix_mono Q hw).trans
        (List.suffix_of_suffix_length_le hQ.repeat_suffix hYH h))
  have hYL : L <:+ Y := ⟨w :: ws, hY.symm⟩
  have hYm := hYL.sublist.subset hLmem
  have hQm := floor_mem_of_mem_copies w
    ((List.suffix_of_suffix_length_le hYH hQ.repeat_suffix hQLong.le).sublist.subset hYm)
  have hQ2 : copies Q 2 <:+ P ++ Y := (copies_suffix_mono Q hw).trans hQ.repeat_suffix
  rcases hB.shortest_floor_period hshape hw hQ hQm with he | ⟨U, hsmall, hpre⟩
  · have hLpos : 0 < L.length := List.length_pos_of_mem hLmem
    have hYlen : (copies Q 2).length ≤ Y.length := by
      rw [he, hY]
      simp [copies]
      omega
    exact shortest_square_not_inside hmin hQ.nonempty
      (List.suffix_of_suffix_length_le hQ2 hYH hYlen)
  · have hQL : L.length < (copies Q 2).length := by
      by_contra! h
      exact shortest_square_not_inside hmin hQ.nonempty
        ((List.suffix_of_suffix_length_le hQ2 (hYL.trans hYH) h).trans hYL)
    have hQterm := (hsmall.invariants (by decide)).1
    have hQsu : Q <:+ copies Q 2 := ⟨copies Q 1, (copies_succ_right Q 1).symm⟩
    have hUH := ((terminal_tail_suffix hQterm).trans hQsu).trans hQ2
    have hUL : U <:+ L := by
      have hs := hYL.trans hYH
      by_contra! h
      have hlt : L.length < U.length := by
        by_contra! hle
        exact h (List.suffix_of_suffix_length_le hUH hs hle)
      exact hQterm.marker_free
        ((List.suffix_of_suffix_length_le hs hUH hlt.le).sublist.subset hLmem)
    have hLeq : L = Q :=
      prefix_ending_in_tail_eq_block hQterm
        (List.prefix_of_prefix_length_le hL hpre hQL.le) hUL hQL
    have hYQ : Y <:+ copies Q 2 := by
      apply List.suffix_of_suffix_length_le hYH hQ2
      by_contra! h
      exact shortest_square_not_inside hmin hQ.nonempty
        (List.suffix_of_suffix_length_le hQ2 hYH h.le)
    obtain ⟨A, hA⟩ := hYQ
    have hWQ : w :: ws <:+ Q := by
      refine ⟨A, List.append_cancel_right (bs := Q) ?_⟩
      simpa only [hY, hLeq, List.append_assoc, copies, List.append_nil] using hA
    obtain ⟨D, hD⟩ := hWQ
    have hWB : copies (w :: ws) 2 <:+ B := by
      refine ⟨P ++ (w :: ws) ++ D, ?_⟩
      rw [hshape, hY, hLeq, copies, copies, copies, List.append_nil]
      simpa only [List.append_assoc] using congrArg (fun Z => P ++ ((w :: ws) ++ (Z ++ (w :: ws)))) hD
    have hWfree : 1 ∉ w :: ws := fun hw' => hb.marker_free (by rw [hT]; exact List.mem_append_right V hw')
    have hrepeatFree : 1 ∉ copies (w :: ws) 2 := by
      change 1 ∉ (w :: ws) ++ ((w :: ws) ++ [])
      rw [List.append_nil, List.mem_append, not_or]
      exact ⟨hWfree, hWfree⟩
    obtain ⟨K, hK⟩ := hb.suffix
    rw [hK] at hWB
    have hWW := marker_free_suffix hWB hrepeatFree
    have := (forwardCurl_spec T 2 (by decide)).mpr ⟨w :: ws, by simp, hWW⟩
    omega

private theorem no_interior_increase {m j : ℕ} {B T L : List ℕ}
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) (hB : FinishedBlock m B T)
    (hL : L <+: B) (hstrict : L ≠ B) (hmL : m ∈ L)
    (hW : FollowsCurl m (copies B j ++ L)) :
    max m (forwardCurl (copies B j ++ L)) ≤ max m (forwardCurl L) := by
  by_contra! hbad
  have hLs : L <:+ copies B j ++ L := List.suffix_append _ _
  obtain ⟨Z, hZ, _, hz, _, _, hcurlL⟩ := interior_replication_obstruction hLs hmL hW hbad
  have hk : 0 < m + 1 := by omega
  have hc := (forwardCurl_spec _ _ hk).mpr ⟨Z, hZ, hz⟩
  obtain ⟨Y, hY⟩ := shortestPeriod_exists hk hc
  have hlen : L.length < (copies Y (m + 1)).length := by
    by_contra! h
    have hs := List.suffix_of_suffix_length_le hY.repeat_suffix hLs h
    have hc' := (forwardCurl_spec L _ hk).mpr ⟨Y, hY.nonempty, hs⟩
    omega
  have hLY := List.suffix_of_suffix_length_le hLs hY.repeat_suffix hlen.le
  have hYm := floor_mem_of_mem_copies (m + 1) (hLY.sublist.subset hmL)
  obtain ⟨hb, hgen, hgent, _⟩ := hB.invariants hm
  have hTs : T ++ L <:+ copies B j ++ L := by
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    obtain ⟨P, hP⟩ := terminal_tail_suffix hb
    refine ⟨copies B r ++ P, ?_⟩
    rw [copies_succ_right]
    simpa only [List.append_assoc] using congrArg (fun X => copies B r ++ (X ++ L)) hP
  rcases List.suffix_or_suffix_of_suffix hTs hY.repeat_suffix with hcov | hfit
  · obtain ⟨rfl, rfl, P, V, W, _, hw, hT, he, hB'⟩ :=
      covering_terminal_tail hm hj hjm hb hL hstrict hYm hY.repeat_suffix hcov
    have hmin : ShortestPeriod (B ++ L) Y 2 := by simpa [copies] using hY
    exact floor_one_cover_impossible hB hL hmL hw hT he hB' hmin
  · exact repeat_in_terminal_tail_impossible hm hb.marker_free (fun _ hx =>
      (Nat.le_succ m).trans (followsCurl_floor hgent hx))
      (followsCurl_prefix hgen hL) hYm hfit hLY
      (fun h => (Nat.ne_of_lt hlen) (congrArg List.length h)) hcurlL

private theorem followsCurl_of_correct_next {m : ℕ} {W : List ℕ}
    (h : ∀ P x Q, W = P ++ x :: Q → FollowsCurl m P → x = max m (forwardCurl P)) :
    FollowsCurl m W := by
  suffices hs : ∀ n ≤ W.length, FollowsCurl m (W.take n) by simpa using hs W.length le_rfl
  intro n
  induction n with
  | zero => simp [FollowsCurl]
  | succ n ih =>
    intro hn
    have hlt : n < W.length := by omega
    have hp : FollowsCurl m (W.take n) := ih (by omega)
    obtain ⟨Q, hQ⟩ := List.take_prefix (n + 1) W
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some] at hQ ⊢
    have hx := h (W.take n) W[n] Q (by simpa only [List.append_assoc, List.singleton_append] using hQ.symm) hp
    simpa only [hx] using followsCurl_append m _ hp

theorem replicatesFinishedBlocks : ReplicatesFinishedBlocks := by
  intro m hm B T hB
  apply followsCurl_of_correct_next
  intro P x Q hpos hP
  have hpre : P ++ [x] <+: copies B (m + 1) := ⟨Q, by simpa [List.append_assoc] using hpos.symm⟩
  obtain ⟨j, hj, L, R, hPL, hBL⟩ := copies_prefix_position _ hpre
  obtain ⟨hb, hgen, _, ht⟩ := hB.invariants hm
  have hx := followsCurl_at_cons hgen hBL
  by_cases hjz : j = 0
  · subst j
    simpa [hPL, copies] using hx
  have hjp : 1 ≤ j := by omega
  by_cases hLz : L = []
  · subst L
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    obtain ⟨Z, hZ⟩ := hb.head
    have hxm : x = m := by simpa [hZ] using congrArg List.head? hBL.symm
    simpa [hPL, hxm] using (next_at_copy_boundary hb ht (r := k) (by omega)).symm
  · have hLP : L <+: B := ⟨x :: R, hBL.symm⟩
    have hne : L ≠ B := by
      intro h
      have he := congrArg List.length hBL
      rw [h] at he
      simp at he
    have hmL : m ∈ L := by
      obtain ⟨Z, hZ⟩ := hb.head
      rw [hZ] at hLP
      cases L with
      | nil => exact (hLz rfl).elim
      | cons a A => simp only [List.cons_prefix_cons] at hLP; simp [hLP.1]
    rw [hPL] at hP ⊢
    have ha := no_interior_increase hm hjp (by omega) hB hLP hne hmL hP
    have hb := not_decrease_at_copy_position (m := m) (List.suffix_append (copies B j) L)
    exact hx.trans (Nat.le_antisymm hb ha)

end Round9.A157261

/-! Assemble the two finite block families needed by the registered scanner. -/

namespace Round9.A157261

open Round8.A157261

private structure BlockState (m : ℕ) where
  block : List ℕ
  tail : List ℕ
  finished : FinishedBlock m block tail

private noncomputable def nextGlue (rep : ReplicatesFinishedBlocks) {m : ℕ}
    (hm : 1 ≤ m) (s : BlockState m) : List ℕ :=
  Classical.choose (s.finished.exists_extension rep hm)

private theorem nextGlue_spec (rep : ReplicatesFinishedBlocks) {m : ℕ}
    (hm : 1 ≤ m) (s : BlockState m) :
    m ∉ nextGlue rep hm s ∧ nextGlue rep hm s ≠ [] ∧
      FinishedBlock m (copies s.block (m + 1) ++ nextGlue rep hm s)
        (s.tail ++ nextGlue rep hm s) :=
  Classical.choose_spec (s.finished.exists_extension rep hm)

private noncomputable def nextBlock (rep : ReplicatesFinishedBlocks) {m : ℕ}
    (hm : 1 ≤ m) (s : BlockState m) : BlockState m :=
  ⟨copies s.block (m + 1) ++ nextGlue rep hm s, s.tail ++ nextGlue rep hm s,
    (nextGlue_spec rep hm s).2.2⟩

private noncomputable def blockFamily (rep : ReplicatesFinishedBlocks) {m : ℕ}
    (hm : 1 ≤ m) (seed : BlockState m) : ℕ → BlockState m
  | 0 => seed
  | n + 1 => nextBlock rep hm (blockFamily rep hm seed n)

private theorem blockFamily_length (rep : ReplicatesFinishedBlocks) {m : ℕ}
    (hm : 1 ≤ m) (seed : BlockState m) (n : ℕ) :
    n ≤ (blockFamily rep hm seed n).block.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let s := blockFamily rep hm seed n
    have hp := List.length_pos_iff.mpr (nextGlue_spec rep hm s).2.1
    have hle := Nat.mul_le_mul_left s.block.length (show 1 ≤ m + 1 by omega)
    rw [Nat.mul_one] at hle
    change n + 1 ≤ (copies s.block (m + 1) ++ nextGlue rep hm s).length
    rw [List.length_append, length_copies]
    change n ≤ s.block.length at ih
    omega

private def seedOne : BlockState 1 where
  block := [1, 1, 2, 1, 1, 2, 2, 2, 3]
  tail := [2, 2, 2, 3]
  finished := by
    change FinishedBlock 1 (copies (copies [1] (1 + 1) ++ [1 + 1]) (1 + 1) ++ [2, 2, 3])
      ([1 + 1] ++ [2, 2, 3])
    refine FinishedBlock.initial.extend (by decide) (by decide) ?_ (by decide)
    change FollowsCurl 1 [1, 1, 2, 1, 1, 2, 2, 2, 3]
    have h : promoted 1 9 = [1, 1, 2, 1, 1, 2, 2, 2, 3] := by decide
    simpa only [h] using promoted_followsCurl 1 9

private def seedTwo : BlockState 2 :=
  ⟨[2, 2, 2, 3], [3], FinishedBlock.initial⟩

noncomputable def blockDataOfReplication (rep : ReplicatesFinishedBlocks) : BlockData := by
  let one := blockFamily rep (m := 1) (by decide) seedOne
  let two := blockFamily rep (m := 2) (by decide) seedTwo
  refine {
    B := fun n => (one n).block
    S := fun n => nextGlue rep (by decide) (one n)
    T := fun n => (one n).tail
    D := fun n => (two n).block
    U := fun n => nextGlue rep (by decide) (two n)
    initial_block := rfl
    initial_glue_prefix := rfl
    block_step := ?_
    glue_step := fun _ => rfl
    registered_prefix := ?_
    initial_level_two := rfl
    level_two_step := ?_
    level_two_glue := ?_
    glue_prefix_in_level_two := ?_ }
  · intro n
    change copies (one n).block 2 ++ nextGlue rep _ (one n) = _
    simp [copies, List.append_assoc]
  · intro n
    rw [← promoted_one_eq_registered]
    exact followsCurl_eq_promoted ((one n).finished.invariants (by decide)).2.1
  · intro n
    change copies (two n).block 3 ++ nextGlue rep _ (two n) = _
    simp [copies, List.append_assoc]
  · intro n x hx he
    subst x
    exact (nextGlue_spec rep (by decide) (two n)).1 hx
  · intro n
    let j := (one n).tail.length
    refine ⟨j, ?_⟩
    have hT := followsCurl_eq_promoted ((one n).finished.invariants (by decide)).2.2.1
    have hD := followsCurl_eq_promoted ((two j).finished.invariants (by decide)).2.1
    rw [hT, hD]
    exact promoted_prefix_mono (blockFamily_length rep (by decide) seedTwo j)

end Round9.A157261

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a157261.main) := by
  intro h
  exact h (Round8.A157261.multiplicative_of_block_data
    (Round9.A157261.blockDataOfReplication Round9.A157261.replicatesFinishedBlocks))
