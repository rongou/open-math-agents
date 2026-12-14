import OMAStatements.S_oeis_a346979

namespace OMA.R_oeis_a346979_R1

open OMA.S_oeis_a346979 Finset Filter

/-- Every string of 84 successive decimal truncations contains a nonprime. -/
def H1 : Prop := ∀ m : ℕ, ∃ i < 84, ¬ (m / 10 ^ i).Prime

/-- The first 83 generations of prime children of each positive root contain at most 83 nodes. -/
def H2 : Prop :=
  let advance := fun S : Finset ℕ =>
    S.biUnion fun k => (Ico (10 * k) (10 * k + 10)).filter Nat.Prime
  ∀ n : ℕ, 0 < n → ((Icc 1 83).biUnion fun j => advance^[j] {n}).card ≤ 83

theorem nonzero_iff_prime_child (k : ℕ) : a k ≠ 0 ↔ ∃ p : ℕ, p.Prime ∧ p / 10 = k := by
  rw [a, Set.encard_ne_zero]
  constructor
  · rintro ⟨m, j, hj, root, chain⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact ⟨m / 10 ^ t, chain t (by omega), by simpa [Nat.div_div_eq_div_mul, pow_succ] using root⟩
  · rintro ⟨p, hp, hk⟩
    refine ⟨p, 1, le_rfl, by simpa using hk, ?_⟩
    intro i hi
    interval_cases i
    simpa using hp

/-- The parent map sends each prime to just one root. This counts all nonzero terms through N. -/
theorem count_nonzero_le (N : ℕ) (hN : 0 < N) :
    ((range (N + 1)).filter fun k => a k ≠ 0).card ≤ (20 * N).primeCounting := by
  classical
  have incl : ((range (N + 1)).filter fun k => a k ≠ 0) ⊆
      (20 * N).primesLE.image (fun p => p / 10) := by
    intro k hk
    obtain ⟨bound, nonzero⟩ := mem_filter.mp hk
    obtain ⟨p, prime, parent⟩ := (nonzero_iff_prime_child k).mp nonzero
    have := mem_range.mp bound
    exact mem_image.mpr ⟨p, Nat.mem_primesLE.mpr ⟨by omega, prime⟩, parent⟩
  exact (card_le_card incl).trans (card_image_le.trans (Nat.primesLE_card_eq_primeCounting _).le)

/-- The density argument uses the first generation observation in nijv's project note 626025. -/
theorem zero_density :
    Tendsto (fun N : ℕ => (Set.ncard {k : ℕ | k ≤ N ∧ a k = 0} : ℝ) / N) atTop (nhds 1) := by
  classical
  let bad (N : ℕ) := ((range (N + 1)).filter fun k => a k ≠ 0).card
  let good (N : ℕ) := ((range (N + 1)).filter fun k => a k = 0).card
  have scale : Tendsto (fun N : ℕ => (20 : ℝ) * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have sparse : Tendsto (fun N : ℕ => (bad N : ℝ) / N) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      ((Real.tendsto_log_atTop.comp scale).const_div_atTop (20 * (Real.log 4 + 1)))
    filter_upwards [eventually_ge_atTop 1, scale.eventually (Chebyshev.eventually_primeCounting_le
      (ε := 1) zero_lt_one)] with N hN hπ
    have hx : (20 : ℝ) * N = ((20 * N : ℕ) : ℝ) := by push_cast; rfl
    rw [hx, Nat.floor_natCast, ← hx] at hπ
    have count : (bad N : ℝ) ≤ ((20 * N).primeCounting : ℝ) := by
      exact_mod_cast count_nonzero_le N hN
    apply (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
    refine (count.trans hπ).trans_eq ?_
    dsimp only [Function.comp_apply]
    ring
  have allRoots : ∀ N, good N + bad N = N + 1 := fun N => by
    simpa [good, bad] using (range (N + 1)).card_filter_add_card_filter_not (fun k => a k = 0)
  have limit : Tendsto (fun N : ℕ => 1 + (1 : ℝ) / N - (bad N : ℝ) / N) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).sub sparse
  apply limit.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hs : {k : ℕ | k ≤ N ∧ a k = 0} =
      (↑((range (N + 1)).filter fun k => a k = 0) : Set ℕ) := by ext k; simp
  rw [hs, Set.ncard_coe_finset]
  change 1 + 1 / (N : ℝ) - (bad N : ℝ) / N = (good N : ℝ) / N
  have hsum : (good N : ℝ) + bad N = N + 1 := by exact_mod_cast allRoots N
  field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0)]
  linarith

/-- The generation of a node can be read from its consecutive truncations. -/
theorem mem_generation (advance : Finset ℕ → Finset ℕ)
    (rule : ∀ S m, m ∈ advance S ↔ m.Prime ∧ m / 10 ∈ S) (n j m : ℕ) :
    m ∈ advance^[j] {n} ↔ m / 10 ^ j = n ∧ ∀ i < j, (m / 10 ^ i).Prime := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', rule, ih]
    simp only [Nat.div_div_eq_div_mul, pow_succ' (10 : ℕ) j]
    constructor
    · rintro ⟨hp, hn, chain⟩
      refine ⟨hn, ?_⟩
      intro i hi
      cases i with
      | zero => simpa using hp
      | succ i => simpa [pow_succ'] using chain i (by omega)
    · rintro ⟨hn, chain⟩
      refine ⟨by simpa using chain 0 (by omega), hn, ?_⟩
      intro i hi
      simpa [pow_succ'] using chain (i + 1) (by omega)

theorem child_rule (S : Finset ℕ) (m : ℕ) :
    m ∈ (S.biUnion fun k => (Ico (10 * k) (10 * k + 10)).filter Nat.Prime) ↔
      m.Prime ∧ m / 10 ∈ S := by
  simp only [mem_biUnion, mem_filter, mem_Ico]
  constructor
  · rintro ⟨k, hk, ⟨lower, upper⟩, prime⟩
    exact ⟨prime, by rwa [show m / 10 = k by omega]⟩
  · rintro ⟨prime, hk⟩
    exact ⟨m / 10, hk, ⟨by omega, by omega⟩, prime⟩

theorem desc_iff_parent (n m : ℕ) :
    IsDesc n m ↔ m.Prime ∧ (m / 10 = n ∨ IsDesc n (m / 10)) := by
  constructor
  · rintro ⟨j, hj, root, chain⟩
    refine ⟨by simpa using chain 0 (by omega), ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    cases t with
    | zero => exact Or.inl (by simpa using root)
    | succ t =>
      right
      refine ⟨t + 1, by omega, ?_, ?_⟩
      · simpa [Nat.div_div_eq_div_mul, pow_succ' (10 : ℕ) (t + 1)] using root
      · intro i hi
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using chain (i + 1) (by omega)
  · rintro ⟨prime, parent | ⟨j, hj, root, chain⟩⟩
    · exact ⟨1, le_rfl, by simpa using parent, fun i hi => by
        obtain rfl : i = 0 := by omega
        simpa using prime⟩
    · refine ⟨j + 1, by omega, ?_, ?_⟩
      · simpa [Nat.div_div_eq_div_mul, pow_succ'] using root
      · intro i hi
        cases i with
        | zero => simpa using prime
        | succ i => simpa [Nat.div_div_eq_div_mul, pow_succ'] using chain i (by omega)

/-- Every possible least prime divisor divides the factorial of the integer square root. -/
theorem prime_of_coprime_factorial (n : ℕ) (hn : 2 ≤ n)
    (coprime : Nat.gcd n n.sqrt.factorialBinarySplitting = 1) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro d hd hs dvd
  rw [← Nat.factorial_eq_factorialBinarySplitting] at coprime
  have common := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega : 0 < d) hs)
  rw [coprime, Nat.dvd_one] at common
  omega

/-- A finite table closed under prime children and parents determines the whole tree at zero. -/
theorem table_at_zero (nodes : List ℕ)
    (primes : ∀ m ∈ nodes, Nat.Prime m)
    (parents : ∀ m ∈ nodes, m / 10 ∈ 0 :: nodes)
    (children : ∀ k ∈ 0 :: nodes, ∀ d < 10, Nat.Prime (10 * k + d) → 10 * k + d ∈ nodes)
    (m : ℕ) : IsDesc 0 m ↔ m ∈ nodes := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [desc_iff_parent]
    constructor
    · rintro ⟨prime, parent⟩
      have smaller := Nat.div_lt_self prime.pos (by decide : 1 < 10)
      have mem : m / 10 ∈ 0 :: nodes := List.mem_cons.mpr (parent.imp_right (ih _ smaller).mp)
      have rebuild : 10 * (m / 10) + m % 10 = m := by omega
      simpa [rebuild] using children _ mem (m % 10) (by omega) (rebuild.symm ▸ prime)
    · intro mem
      have prime := primes m mem
      have smaller := Nat.div_lt_self prime.pos (by decide : 1 < 10)
      exact ⟨prime, (List.mem_cons.mp (parents m mem)).imp_right (ih _ smaller).mpr⟩

set_option maxHeartbeats 4000000 in
/-- Zero has exactly 83 descendants. The second table supplies proper divisors for every
excluded child greater than one. Both tables are checked in the kernel. -/
theorem root_zero : a 0 = 83 := by
  let nodes : List ℕ := [
    2, 3, 5, 7, 23, 29, 31, 37, 53, 59, 71, 73, 79,
    233, 239, 293, 311, 313, 317, 373, 379, 593, 599, 719, 733, 739, 797,
    2333, 2339, 2393, 2399, 2939, 3119, 3137, 3733, 3739, 3793, 3797, 5939,
    7193, 7331, 7333, 7393, 23333, 23339, 23399, 23993, 29399, 31193, 31379,
    37337, 37339, 37397, 59393, 59399, 71933, 73331, 73939, 233993, 239933,
    293999, 373379, 373393, 593933, 593993, 719333, 739391, 739393, 739397,
    739399, 2339933, 2399333, 2939999, 3733799, 5939333, 7393913, 7393931,
    7393933, 23399339, 29399999, 37337999, 59393339, 73939133]
  let divisors : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 79, 83,
    101, 103, 107, 127, 131, 137, 139, 149, 157, 163, 167, 173, 179, 193, 197, 211,
    311, 313, 353, 367, 431, 487, 653, 691, 1619, 1789, 5003, 9521, 11941]
  have primes : ∀ m ∈ nodes, Nat.Prime m := by
    have checked : (nodes.all fun n => decide (2 ≤ n) &&
        (Nat.gcd n n.sqrt.factorialBinarySplitting == 1)) = true := by decide +kernel
    intro m hm
    obtain ⟨hm2, checks⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked m hm)
    exact prime_of_coprime_factorial m (of_decide_eq_true hm2) (beq_iff_eq.mp checks)
  have parents : (nodes.all fun m => (0 :: nodes).contains (m / 10)) = true := by decide +kernel
  have children : ((0 :: nodes).all fun k => (List.range 10).all fun d =>
      let m := 10 * k + d
      nodes.contains m || decide (m < 2) ||
        divisors.any fun q => decide (2 ≤ q ∧ q < m ∧ m % q = 0)) = true := by decide +kernel
  have eqset : {m | IsDesc 0 m} = (↑nodes.toFinset : Set ℕ) := by
    ext m
    rw [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    apply table_at_zero nodes primes ?_ ?_ m
    · intro k hk
      simpa using List.all_eq_true.mp parents k hk
    · intro k hk d hd hp
      have h := List.all_eq_true.mp (List.all_eq_true.mp children k hk) d (List.mem_range.mpr hd)
      simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq,
        List.any_eq_true] at h
      rcases h with (mem | small) | ⟨q, _, hq, lt, divides⟩
      · exact mem
      · exact (Nat.not_lt_of_ge hp.two_le small).elim
      · exact (Nat.prime_def_lt'.mp hp).2 q hq lt (Nat.dvd_of_mod_eq_zero divides) |>.elim
  have distinct : nodes.Nodup := by decide +kernel
  rw [a, eqset, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup distinct]
  rfl

/-- Each prime on one truncation path is a distinct descendant of the root. -/
theorem truncation_count (m L : ℕ) (chain : ∀ i < L, (m / 10 ^ i).Prime) :
    (L : ℕ∞) ≤ a (m / 10 ^ L) := by
  let f : Fin L → ℕ := fun i => m / 10 ^ (i : ℕ)
  have decreases : StrictAnti f := by
    intro i j hij
    have less : i.val < j.val := hij
    have split : j.val = i.val + (j.val - i.val) := by omega
    change m / 10 ^ j.val < m / 10 ^ i.val
    conv_lhs => rw [split, pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.div_lt_self (chain i i.isLt).pos (one_lt_pow₀ (by decide) (by omega))
  have inside : Set.range f ⊆ {x | IsDesc (m / 10 ^ L) x} := by
    rintro _ ⟨i, rfl⟩
    have hi := i.isLt
    refine ⟨L - i.val, by omega, ?_, ?_⟩
    · change m / 10 ^ i.val / 10 ^ (L - i.val) = m / 10 ^ L
      rw [Nat.div_div_eq_div_mul, ← pow_add, show i.val + (L - i.val) = L by omega]
    · intro k hk
      change (m / 10 ^ i.val / 10 ^ k).Prime
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      exact chain _ (by omega)
  simpa [a] using decreases.injective.encard_range.trans (Set.encard_le_encard inside)

/-- Truncating a number ending in nines leaves a shorter string of nines. -/
theorem truncate_nines {t L i : ℕ} (ht : 0 < t) (hi : i ≤ L) :
    (10 ^ L * t - 1) / 10 ^ i = 10 ^ (L - i) * t - 1 := by
  have base : 0 < (10 : ℕ) ^ i := by positivity
  have product : 0 < 10 ^ (L - i) * t := by positivity
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero product.ne'
  change 10 ^ (L - i) * t = b + 1 at hb
  have split : 10 ^ L * t = 10 ^ i * (b + 1) := by
    rw [← hb, ← mul_assoc, ← pow_add, show i + (L - i) = L by omega]
  rw [split, hb, Nat.add_sub_cancel]
  have rewriteNumerator : 10 ^ i * (b + 1) - 1 = (10 ^ i - 1) + b * 10 ^ i := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (10 ^ i) b]
    omega
  rw [rewriteNumerator, Nat.add_mul_div_right _ _ base, Nat.div_eq_of_lt (by omega), zero_add]

/-- A simultaneous prime value of these 84 affine forms would exceed the proposed bound. -/
theorem nines_obstruction {t : ℕ} (ht : 0 < t)
    (prime : ∀ j ∈ Finset.Icc 1 84, (10 ^ j * t - 1).Prime) : 84 ≤ a (t - 1) := by
  have chain : ∀ i < 84, ((10 ^ 84 * t - 1) / 10 ^ i).Prime := by
    intro i hi
    rw [truncate_nines ht (by omega)]
    exact prime (84 - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have count := truncation_count _ _ chain
  rw [truncate_nines ht (le_refl 84)] at count
  simpa using count

/-- Multiples of the factorial avoid every prime divisor up to any prescribed bound
for the entire family of affine forms at once. -/
theorem nines_no_local_obstruction (B : ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∀ p ≤ B, p.Prime → ∀ j : ℕ, ¬ p ∣ 10 ^ j * t - 1 := by
  refine ⟨B.factorial, Nat.factorial_pos _, ?_⟩
  intro p hp prime j divides
  have factor : p ∣ 10 ^ j * B.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial prime.pos hp) _
  have pos : 0 < 10 ^ j * B.factorial := by positivity
  have sum : 10 ^ j * B.factorial - 1 + 1 = 10 ^ j * B.factorial := by omega
  have one : p ∣ 1 := (Nat.dvd_add_iff_right divides).mpr (sum.symm ▸ factor)
  exact prime.not_dvd_one one


/-- The two finite obstructions are also necessary for the original uniform bound. -/
theorem necessary_conditions (bound : ∀ n, a n ≤ 83) : H1 ∧ H2 := by
  constructor
  · intro m
    by_contra! chain
    have too_many := (truncation_count m 84 chain).trans (bound _)
    exact (by decide : ¬(84 : ℕ∞) ≤ 83) too_many
  · let advance := fun S : Finset ℕ =>
      S.biUnion fun k => (Ico (10 * k) (10 * k + 10)).filter Nat.Prime
    intro n _
    let tree := (Icc 1 83).biUnion fun j => advance^[j] {n}
    have sub : (↑tree : Set ℕ) ⊆ {m | IsDesc n m} := by
      intro m hm
      obtain ⟨j, hj, gen⟩ := mem_biUnion.mp hm
      exact ⟨j, (mem_Icc.mp hj).1, (mem_generation advance child_rule n j m).mp gen⟩
    have count := (Set.encard_le_encard sub).trans (bound n)
    rw [Set.encard_coe_eq_coe_finsetCard] at count
    exact_mod_cast count


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346979.main := by
  intro truncations breadth
  refine ⟨fun n => ?_, zero_density⟩
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · exact root_zero.le
  let advance := fun S : Finset ℕ =>
    S.biUnion fun k => (Ico (10 * k) (10 * k + 10)).filter Nat.Prime
  let tree := (Icc 1 83).biUnion fun j => advance^[j] {n}
  have sub : {m | IsDesc n m} ⊆ (↑tree : Set ℕ) := by
    rintro m ⟨j, hj, root, chain⟩
    obtain ⟨i, hi, composite⟩ := truncations m
    have bound : j ≤ 83 := by
      by_contra! larger
      exact composite (chain i (by omega))
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj, bound⟩,
      (mem_generation advance child_rule n j m).mpr ⟨root, chain⟩⟩
  have count : tree.card ≤ 83 := breadth n positive
  exact (Set.encard_le_encard sub).trans (by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast count)

end OMA.R_oeis_a346979_R1
