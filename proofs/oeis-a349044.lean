import OMAStatements.S_oeis_a349044
import Mathlib

-- Problem: A349044: Non-Brauer numbers.
-- Statement: statements/oeis-a349044.lean (declaration OMA.S_oeis_a349044.main)
-- Credit: @mjkang-estrella

/-!
Refutation of the conjecture that Restore is never necessary for a shortest program of the
A349044 cache machine. Witness: `tgt u = 2^(16u) + 2^(7u) + ... + 2^u + 1` with `u = 2^34`.
* `prog u` is a cache program of `16u + 7` steps (two Restores) ending at `tgt u`.
* `restoreFree_lower`: every Restore-free program (star chain) for `tgt u` has at least
  `16u + 8` steps. Method of W. Hansen (1959) and A. Flammenkamp (Thm 5.12): a potential bound
  gives at most 28 non-doubling steps; the exponent multisets of the chain, shifted by the
  doublings still to come, grow by inclusion; binary carrying puts every exponent in a window of
  width `2^28` below a bit of `tgt u`; the first step that reaches the window of each of the
  eight low bits is a small step (the binary length does not grow), and distinct low bits need
  distinct steps; a chain has exactly `L - 16u` small steps.
-/

namespace OMA.S_oeis_a349044

/-- bits of a sum of distinct powers of two -/
lemma testBit_sum_nodup (S : Multiset ℕ) (hS : S.Nodup) (e : ℕ) :
    (S.map (2 ^ ·)).sum.testBit e = true ↔ e ∈ S := by
  set F : Finset ℕ := ⟨S, hS⟩ with hF
  have h1 : (S.map (2 ^ ·)).sum = ((F.sort).map (fun i => 2 ^ i)).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rw [h1, ← Nat.mem_bitIndices, Nat.bitIndices_sum_map_two_pow (Finset.sortedLT_sort F),
    Finset.mem_sort]
  rfl

/-- binary carrying: every summand exponent sits at most `card - 1` below a bit, and every bit
has a summand exponent at most `card - 1` below it. -/
lemma carry : ∀ (k : ℕ) (S : Multiset ℕ), Multiset.card S = k →
    (∀ s ∈ S, ∃ e, (S.map (2 ^ ·)).sum.testBit e = true ∧ s ≤ e ∧ e < s + k) ∧
    (∀ e, (S.map (2 ^ ·)).sum.testBit e = true → ∃ s ∈ S, s ≤ e ∧ e < s + k) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [Multiset.card_eq_zero] at hS
    subst hS
    simp
  | succ k ih =>
    intro S hS
    by_cases hnd : S.Nodup
    · refine ⟨fun s hs => ⟨s, (testBit_sum_nodup S hnd s).2 hs, le_rfl, by omega⟩,
        fun e he => ⟨e, (testBit_sum_nodup S hnd e).1 he, le_rfl, by omega⟩⟩
    · rw [Multiset.nodup_iff_count_le_one] at hnd
      simp only [not_forall, not_le] at hnd
      obtain ⟨h, hh⟩ := hnd
      have hm1 : h ∈ S := Multiset.count_pos.1 (by omega)
      have hm2 : h ∈ S.erase h := Multiset.count_pos.1 (by rw [Multiset.count_erase_self]; omega)
      set S0 := (S.erase h).erase h with hS0
      have hSeq : S = h ::ₘ h ::ₘ S0 := by
        rw [hS0, Multiset.cons_erase hm2, Multiset.cons_erase hm1]
      set S' := (h + 1) ::ₘ S0 with hS'
      have hcard : Multiset.card S' = k := by
        rw [hSeq] at hS
        simp [hS'] at hS ⊢
        omega
      have hsum : (S'.map (2 ^ ·)).sum = (S.map (2 ^ ·)).sum := by
        rw [hSeq, hS']
        simp [pow_succ]
        ring
      obtain ⟨ih1, ih2⟩ := ih S' hcard
      rw [hsum] at ih1 ih2
      refine ⟨fun s hs => ?_, fun e he => ?_⟩
      · rw [hSeq] at hs
        rcases Multiset.mem_cons.1 hs with rfl | hs
        · obtain ⟨e, he, h1, h2⟩ := ih1 (s + 1) (Multiset.mem_cons_self _ _)
          exact ⟨e, he, by omega, by omega⟩
        rcases Multiset.mem_cons.1 hs with rfl | hs
        · obtain ⟨e, he, h1, h2⟩ := ih1 (s + 1) (Multiset.mem_cons_self _ _)
          exact ⟨e, he, by omega, by omega⟩
        · obtain ⟨e, he, h1, h2⟩ := ih1 s (Multiset.mem_cons_of_mem hs)
          exact ⟨e, he, h1, by omega⟩
      · obtain ⟨s, hs, h1, h2⟩ := ih2 e he
        rcases Multiset.mem_cons.1 hs with rfl | hs
        · exact ⟨h, hm1, by omega, by omega⟩
        · refine ⟨s, ?_, h1, by omega⟩
          rw [hSeq]
          exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)


/-- the target `2^(16u) + 2^(7u) + ... + 2^u + 1` -/
def tgt (u : ℕ) : ℕ :=
  2 ^ (16 * u) + 2 ^ (7 * u) + 2 ^ (6 * u) + 2 ^ (5 * u) + 2 ^ (4 * u) + 2 ^ (3 * u) +
    2 ^ (2 * u) + 2 ^ u + 1

/-- `2^(3u) + 2^(2u) + 2^u + 1` -/
def xx (u : ℕ) : ℕ := 2 ^ (3 * u) + 2 ^ (2 * u) + 2 ^ u + 1

/-- the cache contents of the two-Restore program of `16u + 7` steps -/
def prog (u i : ℕ) : ℕ :=
  if i ≤ 12 * u then 2 ^ i
  else if i = 12 * u + 1 then 2 ^ (3 * u)
  else if i = 12 * u + 2 then 2 ^ (3 * u) + 2 ^ (2 * u)
  else if i = 12 * u + 3 then 2 ^ (3 * u) + 2 ^ (2 * u) + 2 ^ u
  else if i = 12 * u + 4 then xx u
  else if i = 12 * u + 5 then 2 ^ (12 * u)
  else if i ≤ 16 * u + 6 then 2 ^ (i - (12 * u + 6)) * (2 ^ (12 * u) + xx u)
  else 2 ^ (4 * u) * (2 ^ (12 * u) + xx u) + xx u

section prog
variable {u : ℕ}

lemma prog_lo {i : ℕ} (h : i ≤ 12 * u) : prog u i = 2 ^ i := by
  unfold prog; rw [if_pos h]

lemma prog_1 : prog u (12 * u + 1) = 2 ^ (3 * u) := by
  unfold prog; rw [if_neg (by omega), if_pos rfl]

lemma prog_2 : prog u (12 * u + 2) = 2 ^ (3 * u) + 2 ^ (2 * u) := by
  unfold prog; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma prog_3 : prog u (12 * u + 3) = 2 ^ (3 * u) + 2 ^ (2 * u) + 2 ^ u := by
  unfold prog; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma prog_4 : prog u (12 * u + 4) = xx u := by
  unfold prog; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl]

lemma prog_5 : prog u (12 * u + 5) = 2 ^ (12 * u) := by
  unfold prog; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]

lemma prog_hi {i : ℕ} (h1 : 12 * u + 6 ≤ i) (h2 : i ≤ 16 * u + 6) :
    prog u i = 2 ^ (i - (12 * u + 6)) * (2 ^ (12 * u) + xx u) := by
  unfold prog; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h2]

lemma prog_end (hu : 1 ≤ u) : prog u (16 * u + 7) = tgt u := by
  unfold prog; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e : ∀ k, (2 : ℕ) ^ (k * u) = (2 ^ u) ^ k := fun k => by rw [mul_comm, pow_mul]
  unfold tgt xx
  rw [e 16, e 12, e 7, e 6, e 5, e 4, e 3, e 2]
  ring

lemma prog_cache (hu : 1 ≤ u) : CacheProgram (16 * u + 7) (prog u) := by
  refine ⟨by rw [prog_lo (by omega)]; rfl, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i (12 * u) with h | h
  · left
    refine ⟨i, le_rfl, ?_⟩
    rw [prog_lo (by omega), prog_lo (by omega), pow_succ]; ring
  rcases Nat.lt_or_ge i (12 * u + 6) with h' | h'
  · have : i = 12 * u ∨ i = 12 * u + 1 ∨ i = 12 * u + 2 ∨ i = 12 * u + 3 ∨ i = 12 * u + 4 ∨
        i = 12 * u + 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · right; exact ⟨3 * u, by omega, by rw [prog_1, prog_lo (by omega)]⟩
    · left; exact ⟨2 * u, by omega, by rw [prog_1, prog_2, prog_lo (by omega)]⟩
    · left; exact ⟨u, by omega, by rw [prog_2, prog_3, prog_lo (by omega)]⟩
    · left; exact ⟨0, by omega, by rw [prog_3, prog_4, prog_lo (by omega)]; rfl⟩
    · right; exact ⟨12 * u, by omega, by rw [prog_5, prog_lo (by omega)]⟩
    · left
      refine ⟨12 * u + 4, by omega, ?_⟩
      rw [prog_5, prog_4, prog_hi (by omega) (by omega)]
      simp
  rcases Nat.lt_or_ge i (16 * u + 6) with h'' | h''
  · left
    refine ⟨i, le_rfl, ?_⟩
    rw [prog_hi (by omega) (by omega), prog_hi (by omega) (by omega),
      show i + 1 - (12 * u + 6) = (i - (12 * u + 6)) + 1 by omega, pow_succ]
    ring
  · have : i = 16 * u + 6 := by omega
    subst this
    left
    refine ⟨12 * u + 4, by omega, ?_⟩
    have h1 : prog u (16 * u + 6 + 1) = 2 ^ (4 * u) * (2 ^ (12 * u) + xx u) + xx u := by
      unfold prog
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [h1, prog_hi (i := 16 * u + 6) (by omega) (by omega), prog_4,
      show 16 * u + 6 - (12 * u + 6) = 4 * u by omega]

end prog

def tok (j : ℕ → ℕ) : ℕ → Multiset ℕ
  | 0 => {0}
  | i + 1 => if j i = i then (tok j i).map (· + 1) else tok j i + tok j (min (j i) i)

/-- a star chain `b` of length `L` with choice function `j` -/
def Chain (L : ℕ) (b j : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ ∀ i < L, j i ≤ i ∧ b (i + 1) = b i + b (j i)

/-- number of non-doubling steps among the first `i` -/
def nd (j : ℕ → ℕ) (i : ℕ) : ℕ := ((Finset.range i).filter (fun k => j k ≠ k)).card

/-- number of doubling steps among the first `i` -/
def db (j : ℕ → ℕ) (i : ℕ) : ℕ := ((Finset.range i).filter (fun k => j k = k)).card

section chain
variable {L : ℕ} {b j : ℕ → ℕ}

lemma nd_succ (i : ℕ) : nd j (i + 1) = nd j i + if j i = i then 0 else 1 := by
  unfold nd
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : j i = i
  · simp [h]
  · simp [h, Finset.card_insert_of_notMem]

lemma db_succ (i : ℕ) : db j (i + 1) = db j i + if j i = i then 1 else 0 := by
  unfold db
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : j i = i
  · simp [h, Finset.card_insert_of_notMem]
  · simp [h]

lemma nd_add_db (i : ℕ) : nd j i + db j i = i := by
  induction i with
  | zero => simp [nd, db]
  | succ i ih => rw [nd_succ, db_succ]; split_ifs <;> omega

lemma nd_mono {i k : ℕ} (h : i ≤ k) : nd j i ≤ nd j k := by
  unfold nd
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

lemma db_mono {i k : ℕ} (h : i ≤ k) : db j i ≤ db j k := by
  unfold db
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

lemma tok_succ_dbl {i : ℕ} (h : j i = i) : tok j (i + 1) = (tok j i).map (· + 1) := by
  rw [tok, if_pos h]

lemma tok_succ_add {i : ℕ} (h : j i ≠ i) (h' : j i ≤ i) : tok j (i + 1) = tok j i + tok j (j i) := by
  rw [tok, if_neg h, min_eq_left h']

lemma chain_pos (hc : Chain L b j) : ∀ i ≤ L, 0 < b i := by
  intro i
  induction i with
  | zero => intro _; rw [hc.1]; exact one_pos
  | succ i ih =>
    intro hi
    rw [(hc.2 i (by omega)).2]
    have := ih (by omega)
    omega

lemma chain_lt (hc : Chain L b j) {i : ℕ} (hi : i < L) : b i < b (i + 1) := by
  rw [(hc.2 i hi).2]
  have := chain_pos hc (j i) (by have := (hc.2 i hi).1; omega)
  omega

lemma chain_mono (hc : Chain L b j) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ L) : b i ≤ b k := by
  induction k with
  | zero => rw [Nat.le_zero.1 hik]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with h | h
    · rw [h]
    · have := ih (by omega) (by omega)
      have := chain_lt hc (i := k) (by omega)
      omega

lemma chain_two (hc : Chain L b j) {i : ℕ} (hi : i < L) : b (i + 1) ≤ 2 * b i := by
  rw [(hc.2 i hi).2]
  have := chain_mono hc (hc.2 i hi).1 (by omega)
  omega

lemma chain_le_pow (hc : Chain L b j) : ∀ i ≤ L, b i ≤ 2 ^ i := by
  intro i
  induction i with
  | zero => intro _; rw [hc.1]; rfl
  | succ i ih =>
    intro hi
    have := chain_two hc (i := i) (by omega)
    have := ih (by omega)
    rw [pow_succ]
    omega

/-- the potential bound behind `at most 28 non-doubling steps` -/
lemma chain_potential (hc : Chain L b j) : ∀ i, i < L →
    (b (i + 1) + b i) * 6 ^ nd j (i + 1) ≤ 3 * 5 ^ nd j (i + 1) * 2 ^ i := by
  intro i
  induction i with
  | zero =>
    intro hL
    have h0 := hc.2 0 hL
    have hj0 : j 0 = 0 := by omega
    rw [h0.2, hj0, hc.1, nd_succ, hj0]
    simp [nd]
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    have h2 := chain_two hc (i := i) (by omega)
    obtain ⟨hji, hb⟩ := hc.2 (i + 1) hi
    rw [nd_succ (i + 1)]
    split_ifs with hd
    · rw [hd] at hb
      rw [add_zero, hb, pow_succ 2 i]
      calc (b (i + 1) + b (i + 1) + b (i + 1)) * 6 ^ nd j (i + 1)
          ≤ 2 * ((b (i + 1) + b i) * 6 ^ nd j (i + 1)) := by
            have : b (i + 1) + b (i + 1) + b (i + 1) ≤ 2 * (b (i + 1) + b i) := by omega
            calc (b (i + 1) + b (i + 1) + b (i + 1)) * 6 ^ nd j (i + 1)
                ≤ (2 * (b (i + 1) + b i)) * 6 ^ nd j (i + 1) := Nat.mul_le_mul_right _ this
              _ = 2 * ((b (i + 1) + b i) * 6 ^ nd j (i + 1)) := by ring
        _ ≤ 2 * (3 * 5 ^ nd j (i + 1) * 2 ^ i) := Nat.mul_le_mul_left _ ih
        _ = 3 * 5 ^ nd j (i + 1) * (2 ^ i * 2) := by ring
    · have hm : b (j (i + 1)) ≤ b i := chain_mono hc (by omega) (by omega)
      have key : 3 * (b (i + 1 + 1) + b (i + 1)) ≤ 5 * (b (i + 1) + b i) := by omega
      calc (b (i + 1 + 1) + b (i + 1)) * 6 ^ (nd j (i + 1) + 1)
          = 2 * (3 * (b (i + 1 + 1) + b (i + 1))) * 6 ^ nd j (i + 1) := by ring
        _ ≤ 2 * (5 * (b (i + 1) + b i)) * 6 ^ nd j (i + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ key)
        _ = 10 * ((b (i + 1) + b i) * 6 ^ nd j (i + 1)) := by ring
        _ ≤ 10 * (3 * 5 ^ nd j (i + 1) * 2 ^ i) := Nat.mul_le_mul_left _ ih
        _ = 3 * 5 ^ (nd j (i + 1) + 1) * 2 ^ (i + 1) := by ring

/-- the four basic facts about the exponent multisets -/
lemma tok_facts (hc : Chain L b j) : ∀ i ≤ L,
    ((tok j i).map (2 ^ ·)).sum = b i ∧ Multiset.card (tok j i) ≤ 2 ^ nd j i ∧
    (∀ s ∈ tok j i, s ≤ db j i) ∧ db j i ∈ tok j i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  cases i with
  | zero => simp [tok, hc.1, nd, db]
  | succ i =>
    obtain ⟨hji, hb⟩ := hc.2 i (by omega)
    obtain ⟨s1, c1, l1, m1⟩ := ih i (by omega) (by omega)
    by_cases hd : j i = i
    · rw [tok_succ_dbl hd, nd_succ, db_succ, if_pos hd, if_pos hd, hb, hd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Multiset.map_map]
        have : ((tok j i).map ((2 ^ ·) ∘ (· + 1))) = (tok j i).map (fun s => 2 * 2 ^ s) := by
          congr 1; funext s; simp [pow_succ]; ring
        rw [this, Multiset.sum_map_mul_left, s1]; ring
      · rw [Multiset.card_map]; simpa using c1
      · intro s hs
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hs
        have := l1 t ht; omega
      · exact Multiset.mem_map.2 ⟨_, m1, rfl⟩
    · obtain ⟨s2, c2, l2, m2⟩ := ih (j i) (by omega) (by omega)
      rw [tok_succ_add hd hji, nd_succ, db_succ, if_neg hd, if_neg hd, hb]
      have hdm := db_mono (j := j) hji
      have hnm := nd_mono (j := j) hji
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Multiset.map_add, Multiset.sum_add, s1, s2]
      · rw [Multiset.card_add, pow_succ]
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hnm
        omega
      · intro s hs
        rcases Multiset.mem_add.1 hs with hs | hs
        · have := l1 s hs; omega
        · have := l2 s hs; omega
      · simpa using Multiset.mem_add.2 (Or.inl m1)

end chain

/-- the exponent multiset of step `i`, shifted by the number of doublings still to come -/
def T (j : ℕ → ℕ) (L i : ℕ) : Multiset ℕ := (tok j i).map (· + (db j L - db j i))

section shifted
variable {L : ℕ} {b j : ℕ → ℕ}

lemma T_succ_dbl {i : ℕ} (hi : i < L) (hd : j i = i) : T j L (i + 1) = T j L i := by
  unfold T
  rw [tok_succ_dbl hd, Multiset.map_map]
  have h1 := db_succ (j := j) i
  rw [if_pos hd] at h1
  have h2 : db j (i + 1) ≤ db j L := db_mono (by omega)
  apply Multiset.map_congr rfl
  intro s _
  simp only [Function.comp_apply]
  omega

lemma T_succ_add (hc : Chain L b j) {i : ℕ} (hi : i < L) (hd : j i ≠ i) :
    T j L (i + 1) = T j L i + (tok j (j i)).map (· + (db j L - db j i)) := by
  unfold T
  rw [tok_succ_add hd (hc.2 i hi).1, Multiset.map_add]
  have h1 := db_succ (j := j) i
  rw [if_neg hd, add_zero] at h1
  rw [h1]

lemma T_le_succ (hc : Chain L b j) {i : ℕ} (hi : i < L) : T j L i ≤ T j L (i + 1) := by
  by_cases hd : j i = i
  · rw [T_succ_dbl hi hd]
  · rw [T_succ_add hc hi hd]
    exact Multiset.le_add_right _ _

lemma T_mono (hc : Chain L b j) {i : ℕ} : ∀ k, i + k ≤ L → T j L i ≤ T j L (i + k) := by
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    exact le_trans (ih (by omega)) (T_le_succ hc (by omega))

lemma T_self : T j L L = tok j L := by
  unfold T
  simp

lemma T_mem (hc : Chain L b j) {i t : ℕ} (hi : i ≤ L) (ht : t ∈ T j L i) : t ∈ tok j L := by
  have h := T_mono hc (i := i) (L - i) (by omega)
  rw [show i + (L - i) = L by omega, T_self] at h
  exact Multiset.mem_of_le h ht

lemma T_facts (hc : Chain L b j) {i : ℕ} (hi : i ≤ L) :
    ((T j L i).map (2 ^ ·)).sum = 2 ^ (db j L - db j i) * b i ∧
    Multiset.card (T j L i) ≤ 2 ^ nd j L ∧ (∀ t ∈ T j L i, t ≤ db j L) ∧ db j L ∈ T j L i := by
  obtain ⟨s1, c1, l1, m1⟩ := tok_facts hc i hi
  have hdb : db j i ≤ db j L := db_mono hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold T
    rw [Multiset.map_map]
    have : (tok j i).map ((2 ^ ·) ∘ (· + (db j L - db j i))) =
        (tok j i).map (fun s => 2 ^ (db j L - db j i) * 2 ^ s) := by
      congr 1; funext s; simp [pow_add, mul_comm]
    rw [this, Multiset.sum_map_mul_left, s1]
  · unfold T
    rw [Multiset.card_map]
    exact le_trans c1 (Nat.pow_le_pow_right (by norm_num) (nd_mono hi))
  · intro t ht
    unfold T at ht
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
    have := l1 s hs
    omega
  · unfold T
    exact Multiset.mem_map.2 ⟨db j i, m1, by omega⟩

/-- number of small steps -/
lemma count_small (hc : Chain L b j) : ∀ k ≤ L,
    ((Finset.range k).filter (fun i => Nat.log 2 (b (i + 1)) = Nat.log 2 (b i))).card +
      Nat.log 2 (b k) = k := by
  intro k
  induction k with
  | zero => intro _; simp [hc.1]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    have hpos := chain_pos hc k (by omega)
    have hlt := chain_lt hc (i := k) (by omega)
    have h2 := chain_two hc (i := k) (by omega)
    have hup : Nat.log 2 (b (k + 1)) ≤ Nat.log 2 (b k) + 1 := by
      rw [← Nat.log_mul_base (by norm_num) (by omega)]
      exact Nat.log_mono_right (by omega)
    have hlo : Nat.log 2 (b k) ≤ Nat.log 2 (b (k + 1)) := Nat.log_mono_right (by omega)
    split_ifs with hs
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

end shifted

/-- the exponents of the bits of `tgt u` -/
def IsBit (u e : ℕ) : Prop :=
  e = 0 ∨ e = u ∨ e = 2 * u ∨ e = 3 * u ∨ e = 4 * u ∨ e = 5 * u ∨ e = 6 * u ∨ e = 7 * u ∨
    e = 16 * u

lemma tgt_eq_list (u : ℕ) : tgt u =
    ([0, u, 2 * u, 3 * u, 4 * u, 5 * u, 6 * u, 7 * u, 16 * u].map (fun i => 2 ^ i)).sum := by
  simp [tgt]
  ring

lemma tgt_testBit {u : ℕ} (hu : 1 ≤ u) (e : ℕ) : (tgt u).testBit e = true ↔ IsBit u e := by
  rw [← Nat.mem_bitIndices, tgt_eq_list, Nat.bitIndices_sum_map_two_pow]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, IsBit]
  · rw [List.sortedLT_iff_pairwise]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

lemma bit_sep {u e e' : ℕ} (hu : 1 ≤ u) (h : IsBit u e) (h' : IsBit u e') (hne : e ≠ e') :
    e + u ≤ e' ∨ e' + u ≤ e := by
  unfold IsBit at h h'
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma bit_cases {u e : ℕ} (h : IsBit u e) : e = 16 * u ∨ e ≤ 7 * u := by
  unfold IsBit at h
  omega

lemma log_add_small {H R m : ℕ} (hdvd : 2 ^ m ∣ H) (hH : 0 < H) (hR : R < 2 ^ m) :
    Nat.log 2 (H + R) = Nat.log 2 H := by
  obtain ⟨h, rfl⟩ := hdvd
  have hh : 0 < h := Nat.pos_of_mul_pos_left hH
  set k := Nat.log 2 (2 ^ m * h) with hk
  have h1 : 2 ^ k ≤ 2 ^ m * h := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ m * h < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hmk : m ≤ k := by
    have : 2 ^ m < 2 ^ (k + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hh) h2
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega
  have e1 : (2 : ℕ) ^ (k + 1) = 2 ^ m * 2 ^ (k + 1 - m) := by
    rw [← pow_add]; congr 1; omega
  rw [e1] at h2
  have h3 : h < 2 ^ (k + 1 - m) := Nat.lt_of_mul_lt_mul_left h2
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact le_trans h1 (Nat.le_add_right _ _)
  · rw [e1]
    calc 2 ^ m * h + R < 2 ^ m * h + 2 ^ m := by omega
      _ = 2 ^ m * (h + 1) := by ring
      _ ≤ 2 ^ m * 2 ^ (k + 1 - m) := Nat.mul_le_mul_left _ h3

lemma log_two_pow_mul (c x : ℕ) (hx : 0 < x) : Nat.log 2 (2 ^ c * x) = c + Nat.log 2 x := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  · rw [show c + Nat.log 2 x + 1 = c + (Nat.log 2 x + 1) by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by norm_num) x) (by positivity)

/-- splitting a sum of powers of two by a predicate -/
lemma sum_split (p : ℕ → Prop) [DecidablePred p] (X : Multiset ℕ) :
    (X.map (2 ^ ·)).sum = ((X.filter p).map (2 ^ ·)).sum +
      ((X.filter (fun t => ¬ p t)).map (2 ^ ·)).sum := by
  conv_lhs => rw [← Multiset.filter_add_not p X]
  rw [Multiset.map_add, Multiset.sum_add]

lemma sum_low_le (X : Multiset ℕ) (c B : ℕ) (hX : ∀ t ∈ X, t ≤ c) (hcard : Multiset.card X ≤ B) :
    (X.map (2 ^ ·)).sum ≤ B * 2 ^ c := by
  have := Multiset.sum_le_card_nsmul (X.map (2 ^ ·)) (2 ^ c) (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    exact Nat.pow_le_pow_right (by norm_num) (hX t ht))
  rw [Multiset.card_map, smul_eq_mul] at this
  exact le_trans this (Nat.mul_le_mul_right _ hcard)

lemma dvd_sum_high (X : Multiset ℕ) (m : ℕ) (hX : ∀ t ∈ X, m ≤ t) : 2 ^ m ∣ (X.map (2 ^ ·)).sum := by
  apply Multiset.dvd_sum
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  exact pow_dvd_pow 2 (hX t ht)

/-- some exponent of the shifted multiset of step `i` lies in the window of width `2^28` below `e` -/
def Hit (j : ℕ → ℕ) (L e i : ℕ) : Prop := ∃ t ∈ T j L i, t ≤ e ∧ e < t + 268435456

/-- the core: no star chain for `tgt u` has at most `16u + 7` steps -/
theorem lower_core (u L : ℕ) (b j : ℕ → ℕ) (hu : 1073741824 ≤ u) (hc : Chain L b j)
    (hN : b L = tgt u) (hL : L ≤ 16 * u + 7) : False := by
  have hu1 : 1 ≤ u := by omega
  -- the target
  have hT1 : 2 ^ (16 * u) < tgt u := by
    unfold tgt
    simp only [add_assoc]
    exact Nat.lt_add_of_pos_right (by positivity)
  have hT2 : tgt u < 2 ^ (16 * u + 1) := by
    have a1 : 2 ^ (6 * u) ≤ 2 ^ (7 * u) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : 2 ^ (5 * u) ≤ 2 ^ (7 * u) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 : 2 ^ (4 * u) ≤ 2 ^ (7 * u) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a4 : 2 ^ (3 * u) ≤ 2 ^ (7 * u) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a5 : 2 ^ (2 * u) ≤ 2 ^ (7 * u) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a6 : 2 ^ u ≤ 2 ^ (7 * u) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a7 : 1 ≤ 2 ^ (7 * u) := Nat.one_le_two_pow
    have big : 2 ^ (7 * u + 3) < 2 ^ (16 * u) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_add] at big
    have e2 : 2 ^ (16 * u + 1) = 2 * 2 ^ (16 * u) := by rw [pow_succ]; ring
    unfold tgt
    omega
  have hlog : Nat.log 2 (tgt u) = 16 * u := Nat.log_eq_of_pow_le_of_lt_pow hT1.le hT2
  -- more steps than bits
  have hL1 : 16 * u < L := by
    have h1 := chain_le_pow hc L le_rfl
    rw [hN] at h1
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_lt_of_le hT1 h1)
  -- at most 28 non-doubling steps
  have hn : nd j L ≤ 28 := by
    by_contra hn
    have hp := chain_potential hc (L - 1) (by omega)
    rw [show L - 1 + 1 = L by omega, hN] at hp
    have h6 : 192 * 5 ^ nd j L ≤ 6 ^ nd j L := by
      obtain ⟨m, hm⟩ : ∃ m, nd j L = 29 + m := ⟨nd j L - 29, by omega⟩
      rw [hm, pow_add, pow_add]
      have h56 : 5 ^ m ≤ 6 ^ m := Nat.pow_le_pow_left (by norm_num) m
      have h29 : 192 * 5 ^ 29 ≤ 6 ^ 29 := by norm_num
      calc 192 * (5 ^ 29 * 5 ^ m) = (192 * 5 ^ 29) * 5 ^ m := by ring
        _ ≤ 6 ^ 29 * 6 ^ m := Nat.mul_le_mul h29 h56
    have h2 : 2 ^ (L - 1) ≤ 2 ^ (16 * u + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : 2 ^ (16 * u) * 6 ^ nd j L < 2 ^ (16 * u) * (192 * 5 ^ nd j L) := by
      calc 2 ^ (16 * u) * 6 ^ nd j L < (tgt u + b (L - 1)) * 6 ^ nd j L := by
            apply mul_lt_mul_of_pos_right _ (by positivity)
            omega
        _ ≤ 3 * 5 ^ nd j L * 2 ^ (L - 1) := hp
        _ ≤ 3 * 5 ^ nd j L * 2 ^ (16 * u + 6) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (16 * u) * (192 * 5 ^ nd j L) := by rw [pow_add]; ring
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  -- doublings
  have hnd := nd_add_db (j := j) L
  have hdL1 : 16 * u + 1 ≤ db j L + 28 := by omega
  obtain ⟨tS, tC, tLe, tM⟩ := tok_facts hc L le_rfl
  rw [hN] at tS
  have hW : (2 : ℕ) ^ nd j L ≤ 268435456 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hn) (by norm_num)
  have hcard : Multiset.card (tok j L) ≤ 268435456 := le_trans tC hW
  obtain ⟨C1, C2⟩ := carry _ (tok j L) rfl
  rw [tS] at C1 C2
  have B1 : ∀ s ∈ tok j L, ∃ e, IsBit u e ∧ s ≤ e ∧ e < s + 268435456 := by
    intro s hs
    obtain ⟨e, he, h1, h2⟩ := C1 s hs
    exact ⟨e, (tgt_testBit hu1 e).1 he, h1, by omega⟩
  have B2 : ∀ e, IsBit u e → ∃ s ∈ tok j L, s ≤ e ∧ e < s + 268435456 := by
    intro e he
    obtain ⟨s, hs, h1, h2⟩ := C2 e ((tgt_testBit hu1 e).2 he)
    exact ⟨s, hs, h1, by omega⟩
  have hdL2 : db j L ≤ 16 * u := by
    obtain ⟨e, he, h1, _⟩ := B1 _ tM
    rcases bit_cases he with h | h <;> omega
  have BT : ∀ i ≤ L, ∀ t ∈ T j L i, ∃ e, IsBit u e ∧ t ≤ e ∧ e < t + 268435456 :=
    fun i hi t ht => B1 t (T_mem hc hi ht)
  have lowtok : ∀ i ≤ L, ∀ t ∈ T j L i, ¬ (16 * u ≤ t + 268435456) → t ≤ 7 * u := by
    intro i hi t ht hp
    obtain ⟨e, he, h1, h2⟩ := BT i hi t ht
    rcases bit_cases he with h | h <;> omega
  have hbit : ∀ k < 8, IsBit u (k * u) := by
    intro k hk
    interval_cases k <;> unfold IsBit <;> omega
  -- the first step at which the window of a low bit is hit
  have FS : ∀ e, IsBit u e → e ≤ 7 * u → ∃ i < L, j i ≠ i ∧
      (∃ s ∈ tok j (j i), s + (db j L - db j i) ≤ e ∧ e < s + (db j L - db j i) + 268435456) ∧
      ∀ k ≤ i, ¬ Hit j L e k := by
    intro e he he7
    have hHL : Hit j L e L := by
      obtain ⟨s, hs, h1, h2⟩ := B2 e he
      exact ⟨s, by rw [T_self]; exact hs, h1, h2⟩
    have hex : ∃ i, Hit j L e i := ⟨L, hHL⟩
    classical
    obtain ⟨f, hf, hfmin⟩ : ∃ f, Hit j L e f ∧ ∀ k < f, ¬ Hit j L e k :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have hfL : f ≤ L := by
      by_contra h
      exact hfmin L (by omega) hHL
    have hf0 : f ≠ 0 := by
      rintro rfl
      obtain ⟨t, ht, h1, h2⟩ := hf
      have hdb0 : db j 0 = 0 := by simp [db]
      unfold T at ht
      simp only [tok, hdb0, Multiset.map_singleton, Multiset.mem_singleton] at ht
      omega
    obtain ⟨i, rfl⟩ : ∃ i, f = i + 1 := Nat.exists_eq_succ_of_ne_zero hf0
    have hmin : ∀ k ≤ i, ¬ Hit j L e k := fun k hk => hfmin k (by omega)
    have hd : j i ≠ i := by
      intro hd
      unfold Hit at hf
      rw [T_succ_dbl (by omega) hd] at hf
      exact hmin i le_rfl hf
    refine ⟨i, by omega, hd, ?_, hmin⟩
    obtain ⟨t, ht, h1, h2⟩ := hf
    rw [T_succ_add hc (by omega) hd] at ht
    rcases Multiset.mem_add.1 ht with ht | ht
    · exact absurd ⟨t, ht, h1, h2⟩ (hmin i le_rfl)
    · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
      exact ⟨s, hs, h1, h2⟩
  -- at that step the added part comes from far back
  have GAP : ∀ e i s, IsBit u e → i < L → s ∈ tok j (j i) →
      s + (db j L - db j i) ≤ e → e < s + (db j L - db j i) + 268435456 →
      (∀ k ≤ i, ¬ Hit j L e k) → db j (j i) + 268435456 < db j i := by
    intro e i s he hi hs h1 h2 hmin
    have hji := (hc.2 i hi).1
    have hdm : db j (j i) ≤ db j i := db_mono hji
    have hdi : db j i ≤ db j L := db_mono (by omega)
    have hmem : s + (db j L - db j (j i)) ∈ T j L (j i) := Multiset.mem_map.2 ⟨s, hs, rfl⟩
    obtain ⟨e', he', h1', h2'⟩ := BT (j i) (by omega) _ hmem
    have hne : e ≠ e' := by
      rintro rfl
      exact hmin (j i) hji ⟨_, hmem, h1', h2'⟩
    have hsep := bit_sep hu1 he he' hne
    omega
  -- so everything added lies below the top window
  have ARR : ∀ i, i < L → db j (j i) + 268435456 < db j i → ∀ s ∈ tok j (j i),
      s + (db j L - db j i) + 268435456 < 16 * u := by
    intro i hi hg s hs
    have hji := (hc.2 i hi).1
    have := (tok_facts hc (j i) (by omega)).2.2.1 s hs
    have hdi : db j i ≤ db j L := db_mono (by omega)
    omega
  -- and the step is small
  have SMALL : ∀ i, i < L → j i ≠ i →
      (∀ s ∈ tok j (j i), s + (db j L - db j i) + 268435456 < 16 * u) →
      Nat.log 2 (b (i + 1)) = Nat.log 2 (b i) := by
    intro i hi hd harr
    have hdb1 : db j (i + 1) = db j i := by
      have := db_succ (j := j) i
      rw [if_neg hd] at this
      omega
    obtain ⟨s0, -, -, m0⟩ := T_facts hc (i := i) (by omega)
    obtain ⟨s1, -, -, -⟩ := T_facts hc (i := i + 1) (by omega)
    rw [hdb1] at s1
    have hA : ((tok j (j i)).map (· + (db j L - db j i))).filter
        (fun t => 16 * u ≤ t + 268435456) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
      have := harr s hs
      omega
    have htop : (T j L (i + 1)).filter (fun t => 16 * u ≤ t + 268435456) =
        (T j L i).filter (fun t => 16 * u ≤ t + 268435456) := by
      rw [T_succ_add hc hi hd, Multiset.filter_add, hA, add_zero]
    have hsp0 := sum_split (fun t => 16 * u ≤ t + 268435456) (T j L i)
    have hsp1 := sum_split (fun t => 16 * u ≤ t + 268435456) (T j L (i + 1))
    rw [htop] at hsp1
    have hdvd : 2 ^ (16 * u - 268435456) ∣
        (((T j L i).filter (fun t => 16 * u ≤ t + 268435456)).map (2 ^ ·)).sum := by
      apply dvd_sum_high
      intro t ht
      have : 16 * u ≤ t + 268435456 := (Multiset.mem_filter.1 ht).2
      omega
    have hHpos : 0 < (((T j L i).filter (fun t => 16 * u ≤ t + 268435456)).map (2 ^ ·)).sum := by
      have hm : db j L ∈ (T j L i).filter (fun t => 16 * u ≤ t + 268435456) :=
        Multiset.mem_filter.2 ⟨m0, by omega⟩
      have h1 : 2 ^ db j L ≤ (((T j L i).filter (fun t => 16 * u ≤ t + 268435456)).map (2 ^ ·)).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map.2 ⟨_, hm, rfl⟩)
      have h2 : 0 < 2 ^ db j L := by positivity
      omega
    have hR : ∀ k, k ≤ L →
        (((T j L k).filter (fun t => ¬ (16 * u ≤ t + 268435456))).map (2 ^ ·)).sum <
          2 ^ (16 * u - 268435456) := by
      intro k hk
      have h1 := sum_low_le ((T j L k).filter (fun t => ¬ (16 * u ≤ t + 268435456))) (7 * u)
        268435456
        (fun t ht => lowtok k hk t (Multiset.mem_filter.1 ht).1 (Multiset.mem_filter.1 ht).2)
        (le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
          (le_trans (T_facts hc hk).2.1 hW))
      have h2 : 268435456 * 2 ^ (7 * u) < 2 ^ (16 * u - 268435456) := by
        have e28 : (268435456 : ℕ) = 2 ^ 28 := by norm_num
        rw [e28, ← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have e0 : Nat.log 2 (2 ^ (db j L - db j i) * b i) =
        Nat.log 2 (((T j L i).filter (fun t => 16 * u ≤ t + 268435456)).map (2 ^ ·)).sum := by
      rw [← s0, hsp0]
      exact log_add_small hdvd hHpos (hR i (by omega))
    have e1 : Nat.log 2 (2 ^ (db j L - db j i) * b (i + 1)) =
        Nat.log 2 (((T j L i).filter (fun t => 16 * u ≤ t + 268435456)).map (2 ^ ·)).sum := by
      rw [← s1, hsp1]
      exact log_add_small hdvd hHpos (hR (i + 1) (by omega))
    rw [log_two_pow_mul _ _ (chain_pos hc i (by omega))] at e0
    rw [log_two_pow_mul _ _ (chain_pos hc (i + 1) (by omega))] at e1
    omega
  -- two low bits cannot first appear at the same step
  have INJ : ∀ e e' i s s', IsBit u e → IsBit u e' → i < L →
      db j (j i) + 268435456 < db j i →
      s ∈ tok j (j i) → s + (db j L - db j i) ≤ e → e < s + (db j L - db j i) + 268435456 →
      s' ∈ tok j (j i) → s' + (db j L - db j i) ≤ e' → e' < s' + (db j L - db j i) + 268435456 →
      e = e' := by
    intro e e' i s s' he he' hi hg hs h1 h2 hs' h1' h2'
    by_contra hne
    have hji := (hc.2 i hi).1
    obtain ⟨_, _, lj, mj⟩ := tok_facts hc (j i) (by omega)
    have hdi : db j i ≤ db j L := db_mono (by omega)
    have hdm : db j (j i) ≤ db j i := db_mono hji
    have harr := ARR i hi hg
    have hd : j i ≠ i := by
      intro h
      rw [h] at hg
      omega
    have hz : db j (j i) + (db j L - db j i) ≤ 7 * u := by
      have hmemA : db j (j i) + (db j L - db j i) ∈ T j L (i + 1) := by
        rw [T_succ_add hc hi hd]
        exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map.2 ⟨_, mj, rfl⟩))
      exact lowtok (i + 1) (by omega) _ hmemA (by have := harr _ mj; omega)
    have near : ∀ x ∈ tok j (j i), 16 * u < x + (db j L - db j (j i)) + 268435456 := by
      intro x hx
      have hmem : x + (db j L - db j (j i)) ∈ T j L (j i) := Multiset.mem_map.2 ⟨x, hx, rfl⟩
      obtain ⟨e1, he1, k1, k2⟩ := BT (j i) (by omega) _ hmem
      rcases bit_cases he1 with h | h
      · omega
      · exfalso
        omega
    have n1 := near s hs
    have n2 := near s' hs'
    have l1 := lj s hs
    have l2 := lj s' hs'
    have hsep := bit_sep hu1 he he' hne
    omega
  -- choose the first step for each of the eight low bits
  have FS' : ∀ k, ∃ i, k < 8 → (i < L ∧ j i ≠ i ∧
      (∃ s ∈ tok j (j i), s + (db j L - db j i) ≤ k * u ∧
        k * u < s + (db j L - db j i) + 268435456) ∧
      ∀ k' ≤ i, ¬ Hit j L (k * u) k') := by
    intro k
    by_cases hk : k < 8
    · obtain ⟨i, hi, rest⟩ := FS (k * u) (hbit k hk) (Nat.mul_le_mul_right _ (by omega))
      exact ⟨i, fun _ => ⟨hi, rest⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose g hg using FS'
  have hcount := count_small hc L le_rfl
  rw [hN, hlog] at hcount
  have hinj := Finset.card_le_card_of_injOn g (s := Finset.range 8)
    (t := (Finset.range L).filter (fun i => Nat.log 2 (b (i + 1)) = Nat.log 2 (b i)))
    (by
      intro k hk
      have hk : k < 8 := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      obtain ⟨hi, hd, ⟨s, hs, h1, h2⟩, hmin⟩ := hg k hk
      have hgap := GAP _ _ _ (hbit k hk) hi hs h1 h2 hmin
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi,
        SMALL _ hi hd (ARR _ hi hgap)⟩))
    (by
      intro k1 hk1 k2 hk2 heq
      have hk1 : k1 < 8 := Finset.mem_range.1 (Finset.mem_coe.1 hk1)
      have hk2 : k2 < 8 := Finset.mem_range.1 (Finset.mem_coe.1 hk2)
      obtain ⟨hi, hd, ⟨s, hs, h1, h2⟩, hmin⟩ := hg k1 hk1
      obtain ⟨hi', hd', ⟨s', hs', h1', h2'⟩, hmin'⟩ := hg k2 hk2
      have hgap := GAP _ _ _ (hbit k1 hk1) hi hs h1 h2 hmin
      have heq' : g k2 = g k1 := heq.symm
      rw [heq'] at hs' h1' h2'
      have := INJ _ _ _ _ _ (hbit k1 hk1) (hbit k2 hk2) hi hgap hs h1 h2 hs' h1' h2'
      exact Nat.eq_of_mul_eq_mul_right (by omega) this)
  rw [Finset.card_range] at hinj
  omega

/-- every Restore-free program for `tgt u` has at least `16u + 8` steps -/
theorem restoreFree_lower {u L : ℕ} {b : ℕ → ℕ} (hu : 1073741824 ≤ u) (hb : RestoreFree L b)
    (hN : b L = tgt u) : 16 * u + 8 ≤ L := by
  by_contra hL
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, ∀ i < L, j i ≤ i ∧ b (i + 1) = b i + b (j i) := by
    refine ⟨fun i => if h : i < L then Classical.choose (hb.2 i h) else 0, fun i hi => ?_⟩
    simp only [dif_pos hi]
    exact Classical.choose_spec (hb.2 i hi)
  exact lower_core u L b j hu ⟨hb.1, hj⟩ hN (by omega)

/-- the refutation, for any spacing `u ≥ 2^30` -/
theorem main_of_spacing (u : ℕ) (hu : 1073741824 ≤ u) : ¬ ∀ n : ℕ, 0 < n →
      ∃ (L : ℕ) (b : ℕ → ℕ), RestoreFree L b ∧ b L = n ∧
        ∀ (K : ℕ) (a : ℕ → ℕ), CacheProgram K a → a K = n → L ≤ K := by
  intro h
  have hpos : 0 < tgt u := by unfold tgt; positivity
  obtain ⟨L, b, hb, hbL, hmin⟩ := h (tgt u) hpos
  have h1 := hmin (16 * u + 7) (prog u) (prog_cache (by omega)) (prog_end (by omega))
  have h2 := restoreFree_lower hu hb hbL
  omega

theorem main_proof : ¬ ∀ n : ℕ, 0 < n →
      ∃ (L : ℕ) (b : ℕ → ℕ), RestoreFree L b ∧ b L = n ∧
        ∀ (K : ℕ) (a : ℕ → ℕ), CacheProgram K a → a K = n → L ≤ K :=
  main_of_spacing (2 ^ 34) (by norm_num)

end OMA.S_oeis_a349044

theorem OMA.solution : type_of% @OMA.S_oeis_a349044.main := OMA.S_oeis_a349044.main_proof
