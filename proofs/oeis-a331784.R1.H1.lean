import OMAReductions.R_oeis_a331784_R1

-- Step oeis-a331784.R1.H1 (proverK1q). Everything up to the marked section at the end is
-- the merged root proof proofs/oeis-a331784.lean (by @shubhamphal, PR #223783) verbatim.
-- Reduction R1: reductions/oeis-a331784.R1.lean on main.


/-
Core of the proof from proofs/oeis-a331912.lean, PR #223783 by Shubham Phal (@shubhamphal).
Original conjecture by Gus Wiseman. Statement credit: @max-otc.
The original greedy list definitions are reproduced from statements/oeis-a331912.lean.
New here is the bridge between those lists and the Finset and Nat.nth definitions of A331784.
-/

/-!
# Proof of the OEIS A331912 / A331784 Ratio Conjecture

We prove Gus Wiseman's conjecture (OEIS A331912) that `A331912(n) / A331784(n) → 1`
as `n → ∞`, where `A331912` (resp. `A331784`) is the greedy strictly increasing sequence
of positive integers having at most one distinct prime factor (resp. prime factor counted
with multiplicity) whose prime index `π(p)` already appears in the sequence.

We establish the sharper individual asymptotics `A331912(n) ~ n log log n` and
`A331784(n) ~ n log log n` in a unified, self-contained framework without using the
Prime Number Theorem:
1. Characterize sequence membership and counting functions `countSys S N` for both systems.
2. Prove elementary Chebyshev bounds and Mertens' first and second theorems, together with
   Brun's pure sieve for integers having at most one marked prime factor.
3. Combine Brun's sieve at truncation `z(N) = ⌊exp(log N / (log log N)^2)⌋` with Abel
   summation over marked primes `q` (using `|{q ≤ N : π(q) ∈ S}| = countSys S (π(N))`) and a
   log-log jump-versus-density dichotomy to force unconditional decay of the sieve factor
   `FN S N = (∏ (1 - 1/q)) (1 + σ(N))`, yielding `countSys S N ~ N · FN S N`.
4. Solve the resulting delayed log-log recurrence for `GN S N = 1 / FN S N` via a
   self-healing unit-step iteration to obtain `GN S N ~ log log N`, hence
   `countSys S N ~ N / log log N`, `a(n) ~ n log log n`, `b(n) ~ n log log n`, and
   `a(n) / b(n) → 1`.
-/

namespace OMA.S_oeis_a331784

open Filter Finset Real
open scoped Topology

/-- Greedy list of the first n terms, given an admissibility predicate on a candidate and the earlier terms. -/
private noncomputable def gen (ok : ℕ → List ℕ → Prop) : ℕ → List ℕ
  | 0 => []
  | n + 1 => gen ok n ++ [sInf {k | (gen ok n).getLastD 0 < k ∧ 0 < k ∧ ok k (gen ok n)}]

/-- A331912 condition: at most one distinct prime index of k lies in the list. -/
private def okDistinct (k : ℕ) (l : List ℕ) : Prop :=
  ((k.primeFactors).filter (fun p => Nat.primeCounting p ∈ l)).card ≤ 1

/-- A331784 condition: at most one prime index of k, counted with multiplicity, lies in the list. -/
private noncomputable def okMult (k : ℕ) (l : List ℕ) : Prop :=
  (∑ p ∈ k.primeFactors.filter (fun p => Nat.primeCounting p ∈ l), k.factorization p) ≤ 1

/-- A331912(n), n ≥ 1. -/
private noncomputable def genDistinct (n : ℕ) : ℕ := (gen okDistinct n).getLastD 0

/-- A331784(n), n ≥ 1. -/
private noncomputable def genMult (n : ℕ) : ℕ := (gen okMult n).getLastD 0

/-! ### Part 1: Elementary inequalities and prime-index greedy characterization -/

private lemma primeCounting_lt_self {p : ℕ} (hp : p.Prime) : Nat.primeCounting p < p := by
  rw [Nat.primeCounting, Nat.primeCounting']
  have hsub : (range (p + 1)).filter Nat.Prime ⊆ Icc 2 p := by
    intro q hq
    simp only [mem_filter, mem_range, mem_Icc] at hq ⊢
    exact ⟨hq.2.two_le, Nat.lt_succ_iff.mp hq.1⟩
  rw [Nat.count_eq_card_filter_range]
  calc ((range (p + 1)).filter Nat.Prime).card
      ≤ (Icc 2 p).card := card_le_card hsub
    _ = p + 1 - 2 := Nat.card_Icc 2 p
    _ < p := by have := hp.two_le; omega

private lemma primeCounting_lt_of_mem_primeFactors {k p : ℕ} (hp : p ∈ k.primeFactors) :
    Nat.primeCounting p < k := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hle : p ≤ k := Nat.le_of_mem_primeFactors hp
  exact lt_of_lt_of_le (primeCounting_lt_self hpp) hle

private noncomputable def inDistinct (n : ℕ) : Bool :=
  Nat.lt_wfRel.wf.fix (fun m ih =>
    match m with
    | 0 => false
    | k + 1 =>
      decide (((k + 1).primeFactors.attach.filter (fun (p : {x // x ∈ (k + 1).primeFactors}) =>
        ih (Nat.primeCounting p.1) (primeCounting_lt_of_mem_primeFactors p.2))).card ≤ 1)) n

private noncomputable def inMult (n : ℕ) : Bool :=
  Nat.lt_wfRel.wf.fix (fun m ih =>
    match m with
    | 0 => false
    | k + 1 =>
      decide ((∑ p ∈ (k + 1).primeFactors.attach.filter (fun (p : {x // x ∈ (k + 1).primeFactors}) =>
        ih (Nat.primeCounting p.1) (primeCounting_lt_of_mem_primeFactors p.2)),
        (k + 1).factorization p.1) ≤ 1)) n

private lemma inDistinct_zero : inDistinct 0 = false := by
  rw [inDistinct, WellFounded.fix_eq]

private lemma inMult_zero : inMult 0 = false := by
  rw [inMult, WellFounded.fix_eq]

private lemma inDistinct_spec {k : ℕ} (hk : 0 < k) :
    (inDistinct k = true) ↔
      (k.primeFactors.filter (fun p => inDistinct (Nat.primeCounting p) = true)).card ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  conv_lhs => rw [inDistinct, WellFounded.fix_eq]
  dsimp only
  rw [decide_eq_true_eq]
  have hcard :
      ((m + 1).primeFactors.attach.filter (fun p => inDistinct (Nat.primeCounting p.1) = true)).card =
      ((m + 1).primeFactors.filter (fun p => inDistinct (Nat.primeCounting p) = true)).card := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1; ext x; simp [and_comm]
  exact Iff.of_eq (congrArg (· ≤ 1) hcard)

private lemma inMult_spec {k : ℕ} (hk : 0 < k) :
    (inMult k = true) ↔
      (∑ p ∈ k.primeFactors.filter (fun p => inMult (Nat.primeCounting p) = true),
        k.factorization p) ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  conv_lhs => rw [inMult, WellFounded.fix_eq]
  dsimp only
  rw [decide_eq_true_eq]
  have hsum :
      (∑ p ∈ (m + 1).primeFactors.attach.filter (fun p => inMult (Nat.primeCounting p.1) = true),
        (m + 1).factorization p.1) =
      (∑ p ∈ (m + 1).primeFactors.filter (fun p => inMult (Nat.primeCounting p) = true),
        (m + 1).factorization p) := by
    refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp; simp only [mem_filter, mem_attach, true_and] at hp ⊢; exact ⟨p.2, hp⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro q hq; simp only [mem_filter] at hq
      exact ⟨⟨q, hq.1⟩, mem_filter.mpr ⟨mem_attach _ _, hq.2⟩, rfl⟩
  exact Iff.of_eq (congrArg (· ≤ 1) hsum)

/-- Abstract interface capturing both A331912 (`mult = false`) and A331784 (`mult = true`). -/
private structure PrimeIndexSys where
  mem : ℕ → Bool
  mult : Bool
  mem_zero : mem 0 = false
  mem_prime : ∀ p : ℕ, p.Prime → mem p = true
  spec_false : mult = false → ∀ k : ℕ, 0 < k →
    (mem k = true ↔ (k.primeFactors.filter (fun p => mem (Nat.primeCounting p) = true)).card ≤ 1)
  spec_true : mult = true → ∀ k : ℕ, 0 < k →
    (mem k = true ↔
      (∑ p ∈ k.primeFactors.filter (fun p => mem (Nat.primeCounting p) = true),
        k.factorization p) ≤ 1)

private noncomputable def sysA : PrimeIndexSys where
  mem := inDistinct
  mult := false
  mem_zero := inDistinct_zero
  mem_prime p hp := by
    rw [inDistinct_spec hp.pos, hp.primeFactors]
    exact (card_filter_le _ _).trans (by simp)
  spec_false _ _ hk := inDistinct_spec hk
  spec_true h := by cases h

private noncomputable def sysB : PrimeIndexSys where
  mem := inMult
  mult := true
  mem_zero := inMult_zero
  mem_prime p hp := by
    rw [inMult_spec hp.pos, hp.primeFactors]
    calc ∑ q ∈ ({p} : Finset ℕ).filter (fun q => inMult (Nat.primeCounting q) = true),
            p.factorization q
        ≤ ∑ q ∈ ({p} : Finset ℕ), p.factorization q :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = 1 := by simp [hp.factorization]
  spec_false h := by cases h
  spec_true _ _ hk := inMult_spec hk

private def countSys (S : PrimeIndexSys) (N : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun k => S.mem k = true)).card

private lemma gen_spec (S : PrimeIndexSys) (ok : ℕ → List ℕ → Prop)
    (hok : ∀ k (l : List ℕ), 0 < k →
      (∀ p ∈ k.primeFactors, Nat.primeCounting p ∈ l ↔ S.mem (Nat.primeCounting p) = true) →
      (ok k l ↔ S.mem k = true)) :
    ∀ n : ℕ,
      (gen ok n).length = n ∧
      (∀ m ∈ gen ok n, m ≤ (gen ok n).getLastD 0) ∧
      (∀ m : ℕ, m ∈ gen ok n ↔
        m ≤ (gen ok n).getLastD 0 ∧ S.mem m = true) ∧
      (gen ok n).Nodup ∧
      (n = 0 ∨ S.mem ((gen ok n).getLastD 0) = true) := by
  intro n
  induction n with
  | zero =>
    simp [gen, S.mem_zero]
  | succ n ih =>
    rcases ih with ⟨hlen, hle, hiff, hnodup, _⟩
    set l := gen ok n
    set L := l.getLastD 0
    have hex : ∃ k, L < k ∧ S.mem k = true := by
      obtain ⟨p, hLp, hp⟩ := Nat.exists_infinite_primes (L + 1)
      exact ⟨p, by omega, S.mem_prime p hp⟩
    set T : Set ℕ := {k | L < k ∧ S.mem k = true}
    have hTne : T.Nonempty := hex
    set k₀ := sInf T
    have hk₀_mem : k₀ ∈ T := Nat.sInf_mem hTne
    have hk₀_pos : 0 < k₀ := by have := hk₀_mem.1; omega
    have hk₀_min : ∀ j, L < j → j < k₀ → S.mem j = false := by
      intro j hLj hjk
      cases h : S.mem j with
      | false => rfl
      | true => exact absurd (Nat.sInf_le (show j ∈ T from ⟨hLj, h⟩)) (not_le.mpr hjk)
    have hagree : ∀ k, L < k → k ≤ k₀ → (ok k l ↔ S.mem k = true) := by
      intro k hLk hkk₀
      apply hok k l (by omega)
      intro p hp
      have hplt : Nat.primeCounting p < k₀ :=
        lt_of_lt_of_le (primeCounting_lt_of_mem_primeFactors hp) hkk₀
      by_cases hpL : Nat.primeCounting p ≤ L
      · rw [hiff]; exact ⟨fun h => h.2, fun h => ⟨hpL, h⟩⟩
      · have hgt : L < Nat.primeCounting p := by omega
        have hnotS : S.mem (Nat.primeCounting p) = false := hk₀_min _ hgt hplt
        have hnotl : Nat.primeCounting p ∉ l := fun hm => hpL (hle _ hm)
        simp [hnotl, hnotS]
    set U : Set ℕ := {k | L < k ∧ 0 < k ∧ ok k l}
    have hk₀_U : k₀ ∈ U := ⟨hk₀_mem.1, hk₀_pos, (hagree k₀ hk₀_mem.1 le_rfl).mpr hk₀_mem.2⟩
    have hsInf_eq : sInf U = k₀ := by
      apply le_antisymm (Nat.sInf_le hk₀_U)
      by_contra hlt
      push Not at hlt
      have hmU : sInf U ∈ U := Nat.sInf_mem ⟨k₀, hk₀_U⟩
      have hmS : S.mem (sInf U) = true := (hagree _ hmU.1 hlt.le).mp hmU.2.2
      exact absurd hmS (by simp [hk₀_min _ hmU.1 hlt])
    have hgen : gen ok (n + 1) = l ++ [k₀] := by
      rw [gen]; exact congrArg (l ++ [·]) hsInf_eq
    have hlast : (l ++ [k₀]).getLastD 0 = k₀ := by simp
    rw [hgen]
    refine ⟨by simp [hlen], ?_, ?_, ?_, Or.inr (by rw [hlast]; exact hk₀_mem.2)⟩
    · intro m hm
      rw [hlast]
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact (hle m hm).trans hk₀_mem.1.le
      · exact le_rfl
    · intro m
      rw [hlast, List.mem_append, List.mem_singleton, hiff]
      constructor
      · rintro (⟨hmL, hmS⟩ | rfl)
        · exact ⟨hmL.trans hk₀_mem.1.le, hmS⟩
        · exact ⟨le_rfl, hk₀_mem.2⟩
      · rintro ⟨hmk₀, hmS⟩
        by_cases hmL : m ≤ L
        · exact Or.inl ⟨hmL, hmS⟩
        · by_cases hmeq : m = k₀
          · exact Or.inr hmeq
          · have := hk₀_min m (by omega) (by omega)
            simp [this] at hmS
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact ((hle x hx).trans_lt hk₀_mem.1).ne

private lemma countSys_gen (S : PrimeIndexSys) (ok : ℕ → List ℕ → Prop)
    (hok : ∀ k (l : List ℕ), 0 < k →
      (∀ p ∈ k.primeFactors, Nat.primeCounting p ∈ l ↔ S.mem (Nat.primeCounting p) = true) →
      (ok k l ↔ S.mem k = true))
    {n : ℕ} :
    let u := (gen ok n).getLastD 0
    countSys S u = n ∧ n ≤ u := by
  obtain ⟨hlen, _, hiff, hnodup, _⟩ := gen_spec S ok hok n
  set l := gen ok n
  set u := l.getLastD 0
  have heq : l.toFinset = (Icc 1 u).filter (fun k => S.mem k = true) := by
    ext m
    simp only [List.mem_toFinset, mem_filter, mem_Icc, hiff]
    constructor
    · rintro ⟨hmu, hmS⟩
      have hm0 : m ≠ 0 := by rintro rfl; simp [S.mem_zero] at hmS
      exact ⟨⟨by omega, hmu⟩, hmS⟩
    · rintro ⟨⟨_, hmu⟩, hmS⟩; exact ⟨hmu, hmS⟩
  have hcard : countSys S u = n := by
    rw [countSys, ← heq, List.toFinset_card_of_nodup hnodup, hlen]
  have hle : n ≤ u := by
    calc n = ((Icc 1 u).filter (fun k => S.mem k = true)).card := hcard.symm
      _ ≤ (Icc 1 u).card := card_filter_le _ _
      _ ≤ u := by simp
  exact ⟨hcard, hle⟩

private lemma okDistinct_spec (k : ℕ) (l : List ℕ) (hk : 0 < k)
    (hagree : ∀ p ∈ k.primeFactors,
      Nat.primeCounting p ∈ l ↔ sysA.mem (Nat.primeCounting p) = true) :
    okDistinct k l ↔ sysA.mem k = true := by
  rw [okDistinct, sysA.spec_false rfl k hk, filter_congr hagree]

private lemma okMult_spec (k : ℕ) (l : List ℕ) (hk : 0 < k)
    (hagree : ∀ p ∈ k.primeFactors,
      Nat.primeCounting p ∈ l ↔ sysB.mem (Nat.primeCounting p) = true) :
    okMult k l ↔ sysB.mem k = true := by
  rw [okMult, sysB.spec_true rfl k hk, filter_congr hagree]

private lemma countSys_a {n : ℕ} (hn : 1 ≤ n) :
    countSys sysA (genDistinct n) = n ∧ n ≤ genDistinct n := by
  have _ := hn
  exact countSys_gen sysA okDistinct okDistinct_spec

private lemma countSys_b {n : ℕ} (hn : 1 ≤ n) :
    countSys sysB (genMult n) = n ∧ n ≤ genMult n := by
  have _ := hn
  exact countSys_gen sysB okMult okMult_spec

/-! ### Equality with the Finset scan and one-based Nat.nth enumeration -/

private lemma cnt1_eq_sum (k : ℕ) (s : Finset ℕ) :
    cnt1 k s =
      ∑ p ∈ k.primeFactors.filter (fun p => Nat.primeCounting p ∈ s), k.factorization p := by
  rw [cnt1, List.filter_map, List.length_map]
  let l := k.primeFactorsList.filter (fun p => decide (Nat.primeCounting p ∈ s))
  have hset : (l : Multiset ℕ).toFinset =
      k.primeFactors.filter (fun p => Nat.primeCounting p ∈ s) := by
    ext p
    change p ∈ l.toFinset ↔ _
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter,
      Nat.mem_primeFactors_iff_mem_primeFactorsList]
  change l.length = _
  calc
    _ = ∑ p ∈ (l : Multiset ℕ).toFinset, (l : Multiset ℕ).count p :=
      (Multiset.toFinset_sum_count_eq _).symm
    _ = _ := by
      rw [hset]
      apply sum_congr rfl
      intro p hp
      rw [Multiset.coe_count, ← Nat.primeFactorsList_count_eq]
      exact List.count_filter (by simpa only [decide_eq_true_eq] using (mem_filter.mp hp).2)

private lemma primeCounting_inj_on_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : Nat.primeCounting p = Nat.primeCounting q) : p = q := by
  have hc (x : ℕ) (hx : x.Prime) : Nat.primeCounting x = Nat.count Nat.Prime x + 1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ, if_pos hx]
  rw [hc p hp, hc q hq] at h
  have hn := congrArg (Nat.nth Nat.Prime) (Nat.add_right_cancel h)
  simpa only [Nat.nth_count hp, Nat.nth_count hq] using hn

private lemma cnt2_eq_card (k : ℕ) (s : Finset ℕ) :
    cnt2 k s = (k.primeFactors.filter (fun p => Nat.primeCounting p ∈ s)).card := by
  rw [cnt2, filter_image]
  apply card_image_of_injOn
  intro p hp q hq h
  exact primeCounting_inj_on_primes
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) h

private lemma build_mem_iff (S : PrimeIndexSys) (c : ℕ → Finset ℕ → ℕ)
    (hc : ∀ k (s : Finset ℕ), 0 < k →
      (∀ p ∈ k.primeFactors, Nat.primeCounting p ∈ s ↔ S.mem (Nat.primeCounting p) = true) →
      (c k s ≤ 1 ↔ S.mem k = true)) (k : ℕ) :
    (0 < k ∧ k ∈ build c k) ↔ S.mem k = true := by
  have hbuild (n : ℕ) : build c n = (Icc 1 n).filter (fun m => S.mem m = true) := by
    induction n with
    | zero => simp [build]
    | succ n ih =>
      rw [build, ih]
      have hstep := hc (n + 1) ((Icc 1 n).filter (fun m => S.mem m = true)) (by omega) (by
        intro p hp
        have hlt := primeCounting_lt_of_mem_primeFactors hp
        have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
        have hpos : 1 ≤ Nat.primeCounting p := by
          by_contra h
          have hz : Nat.primeCounting p = 0 := by omega
          have := Nat.primeCounting_eq_zero_iff.mp hz
          omega
        simp [mem_Icc, hpos, show Nat.primeCounting p ≤ n by omega])
      have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext m
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, filter_insert]
      simp only [hstep]
  rw [hbuild, mem_filter, mem_Icc]
  by_cases hk : 0 < k
  · simp [hk, Nat.succ_le_of_lt hk]
  · have hk0 : k = 0 := by omega
    simp [hk0, S.mem_zero]

private lemma nth_eq_gen_last (S : PrimeIndexSys) (ok : ℕ → List ℕ → Prop)
    (hok : ∀ k (l : List ℕ), 0 < k →
      (∀ p ∈ k.primeFactors, Nat.primeCounting p ∈ l ↔ S.mem (Nat.primeCounting p) = true) →
      (ok k l ↔ S.mem k = true))
    {P : ℕ → Prop} (hP : ∀ m, P m ↔ S.mem m = true) {n : ℕ} (hn : 1 ≤ n) :
    Nat.nth P (n - 1) = (gen ok n).getLastD 0 := by
  set u := (gen ok n).getLastD 0
  have hu : S.mem u = true := (gen_spec S ok hok n).2.2.2.2.resolve_left (by omega)
  have hc : countSys S u = n := (countSys_gen S ok hok (n := n)).1
  have hIcc : (range (u + 1)).filter (fun m => S.mem m = true) =
      (Icc 1 u).filter (fun m => S.mem m = true) := by
    ext m
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hm, hmS⟩
      have hm0 : m ≠ 0 := by rintro rfl; simp [S.mem_zero] at hmS
      exact ⟨⟨by omega, by omega⟩, hmS⟩
    · rintro ⟨⟨_, hm⟩, hmS⟩
      exact ⟨by omega, hmS⟩
  have hrank : Nat.count (fun m => S.mem m = true) u = n - 1 := by
    have hcount : Nat.count (fun m => S.mem m = true) (u + 1) = n := by
      rw [Nat.count_eq_card_filter_range, hIcc]
      exact hc
    rw [Nat.count_succ, if_pos hu] at hcount
    omega
  rw [show P = (fun m => S.mem m = true) from funext fun m => propext (hP m), ← hrank]
  exact Nat.nth_count hu

private lemma a_eq_genMult {n : ℕ} (hn : 1 ≤ n) : a n = genMult n := by
  change Nat.nth P1 (n - 1) = _
  refine nth_eq_gen_last sysB okMult okMult_spec ?_ hn
  intro k
  refine build_mem_iff sysB cnt1 ?_ k
  intro m s hm hagree
  rw [cnt1_eq_sum, sysB.spec_true rfl m hm, filter_congr hagree]

private lemma b_eq_genDistinct {n : ℕ} (hn : 1 ≤ n) : b n = genDistinct n := by
  change Nat.nth P2 (n - 1) = _
  refine nth_eq_gen_last sysA okDistinct okDistinct_spec ?_ hn
  intro k
  refine build_mem_iff sysA cnt2 ?_ k
  intro m s hm hagree
  rw [cnt2_eq_card, sysA.spec_false rfl m hm, filter_congr hagree]

/-! ### Part 2: Elementary Chebyshev and Mertens estimates (no PNT) -/

private def primesUpTo (N : ℕ) : Finset ℕ := (Icc 2 N).filter Nat.Prime
private def primesIoc (A B : ℕ) : Finset ℕ := (Ioc A B).filter Nat.Prime

private lemma card_primesUpTo (N : ℕ) : (primesUpTo N).card = Nat.primeCounting N := by
  rw [primesUpTo, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨by omega, hp⟩, fun ⟨h1, hp⟩ => ⟨⟨hp.two_le, by omega⟩, hp⟩⟩

private noncomputable def chebTheta (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, Real.log (p : ℝ)

private lemma chebTheta_mono : Monotone chebTheta := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [primesUpTo, mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hab⟩, hp.2⟩
  · intro p hp _
    simp only [primesUpTo, mem_filter, mem_Icc] at hp
    have hp2 : 2 ≤ p := hp.1.1; exact Real.log_nonneg (Nat.one_le_cast.mpr (by omega))

private lemma chebTheta_step (m : ℕ) (hm : 1 ≤ m) :
    chebTheta (2 * m) - chebTheta m ≤ (2 * Real.log 2) * (m : ℝ) := by
  have hsub : primesUpTo m ⊆ primesUpTo (2 * m) := by
    intro p hp; simp only [primesUpTo, mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hsdiff : primesUpTo (2 * m) \ primesUpTo m = primesIoc m (2 * m) := by
    ext p; simp only [Finset.mem_sdiff, primesUpTo, primesIoc, mem_filter, mem_Icc, mem_Ioc]
    refine ⟨fun ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩ =>
      ⟨⟨by by_contra h; exact hnot ⟨⟨h1, by omega⟩, hp⟩, h2⟩, hp⟩,
      fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨_, h⟩, _⟩ => by omega⟩⟩
  have hdiff : chebTheta (2 * m) - chebTheta m = ∑ p ∈ primesIoc m (2 * m), Real.log (p : ℝ) := by
    rw [chebTheta, chebTheta, ← sum_sdiff hsub, hsdiff, add_sub_cancel_right]
  rw [hdiff]
  have hdvd : (∏ p ∈ primesIoc m (2 * m), p) ∣ Nat.choose (2 * m) m := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (mem_filter.mp hp).2.prime
    · intro p hp
      simp only [primesIoc, mem_filter, mem_Ioc] at hp
      have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rw [show 2 * m - m = m by omega] at hfac
      have hd1 : p ∣ Nat.choose (2 * m) m * m.factorial * m.factorial :=
        hfac.symm ▸ hp.2.dvd_factorial.mpr hp.1.2
      have hnd : ¬ p ∣ m.factorial := fun h => by have := hp.2.dvd_factorial.mp h; omega
      exact ((hp.2.dvd_mul.mp ((hp.2.dvd_mul.mp hd1).resolve_right hnd)).resolve_right hnd)
  have hpos_ch : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hle_prod : ∏ p ∈ primesIoc m (2 * m), p ≤ 2 ^ (2 * m) := by
    calc ∏ p ∈ primesIoc m (2 * m), p
        ≤ Nat.choose (2 * m) m := Nat.le_of_dvd hpos_ch hdvd
      _ ≤ 2 ^ (2 * m) := by
          rw [← Nat.sum_range_choose (2 * m)]
          exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hprod_pos : 0 < ∏ p ∈ primesIoc m (2 * m), p :=
    prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hlog : Real.log ((∏ p ∈ primesIoc m (2 * m), p : ℕ) : ℝ) ≤
      Real.log ((2 ^ (2 * m) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hle_prod)
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero)] at hlog
  push_cast at hlog
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma chebTheta_le (N : ℕ) : chebTheta N ≤ (4 * Real.log 2) * (N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebTheta, primesUpTo]
    | 1 => simp only [chebTheta, show primesUpTo 1 = ∅ by decide, sum_empty, Nat.cast_one, mul_one]; positivity
    | 2 =>
      have : primesUpTo 2 = {2} := by decide
      simp only [chebTheta, this, sum_singleton, Nat.cast_ofNat]
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    | 3 =>
      have : primesUpTo 3 = {2, 3} := by decide
      rw [chebTheta, this, sum_pair (by decide), ← Real.log_mul (by norm_num) (by norm_num)]
      have h1 : (12 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 12) := by rw [Real.log_pow]; ring
      have h2 : (4 * Real.log 2) * ((3 : ℕ) : ℝ) = 12 * Real.log 2 := by push_cast; ring
      rw [h2, h1]
      exact Real.log_le_log (by norm_num) (by norm_num)
    | k + 4 =>
      set m := (k + 5) / 2
      have hm1 : 1 ≤ m := by omega
      have hmn : m < k + 4 := by omega
      have hn2m : k + 4 ≤ 2 * m := by omega
      have h6m : (6 : ℝ) * (m : ℝ) ≤ 4 * ((k + 4 : ℕ) : ℝ) := by
        have : 6 * m ≤ 4 * (k + 4) := by omega
        exact_mod_cast this
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc chebTheta (k + 4)
          ≤ chebTheta (2 * m) := chebTheta_mono hn2m
        _ ≤ chebTheta m + (2 * Real.log 2) * (m : ℝ) := by linarith [chebTheta_step m hm1]
        _ ≤ (4 * Real.log 2) * (m : ℝ) + (2 * Real.log 2) * (m : ℝ) := by gcongr; exact ih m hmn
        _ = Real.log 2 * (6 * (m : ℝ)) := by ring
        _ ≤ Real.log 2 * (4 * ((k + 4 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h6m hlog2
        _ = (4 * Real.log 2) * ((k + 4 : ℕ) : ℝ) := by ring

private lemma primeCounting_upper {N : ℕ} (hN : 2 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ 10 * (N : ℝ) / Real.log (N : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  set s := Nat.sqrt N
  have hs_sq : (s : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    rw [sq]; exact_mod_cast Nat.sqrt_le N
  have hsplit : (primesUpTo N).card ≤ s + (primesIoc s N).card := by
    have hsub : primesUpTo N ⊆ Icc 1 s ∪ primesIoc s N := by
      intro p hp
      simp only [primesUpTo, primesIoc, mem_filter, mem_Icc, mem_union, mem_Ioc] at hp ⊢
      by_cases hps : p ≤ s
      · exact Or.inl ⟨by omega, hps⟩
      · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    calc (primesUpTo N).card ≤ (Icc 1 s ∪ primesIoc s N).card := card_le_card hsub
      _ ≤ (Icc 1 s).card + (primesIoc s N).card := card_union_le _ _
      _ = s + (primesIoc s N).card := by simp
  have hlarge : ((primesIoc s N).card : ℝ) * ((1 / 2) * Real.log (N : ℝ)) ≤ chebTheta N := by
    have h1 : ∑ _p ∈ primesIoc s N, (1 / 2) * Real.log (N : ℝ) ≤
        ∑ p ∈ primesIoc s N, Real.log (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      simp only [primesIoc, mem_filter, mem_Ioc] at hp
      have hgt : N < p * p := by
        have hsp : s + 1 ≤ p := hp.1.1
        have hlt := Nat.lt_succ_sqrt N
        nlinarith
      have hlogp : Real.log (N : ℝ) ≤ 2 * Real.log (p : ℝ) := by
        have := Real.log_le_log (by positivity) (show (N : ℝ) ≤ (p : ℝ) ^ 2 by
          rw [sq]; exact_mod_cast hgt.le)
        rw [Real.log_pow] at this; push_cast at this; linarith
      linarith
    have h2 : ∑ p ∈ primesIoc s N, Real.log (p : ℝ) ≤ chebTheta N := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp; simp only [primesIoc, primesUpTo, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
        exact ⟨⟨hp.2.two_le, hp.1.2⟩, hp.2⟩
      · intro p hp _; exact Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.one_le)
    simp only [sum_const, nsmul_eq_mul] at h1
    exact h1.trans h2
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hcard2 : ((primesIoc s N).card : ℝ) ≤ 8 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN]
    have hth := chebTheta_le N
    have : chebTheta N ≤ 4 * (N : ℝ) :=
      hth.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    linarith
  have hs_bound : (s : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN]
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hlog_sq : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hl : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) :=
        (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      have : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        rw [Real.log_sqrt (Nat.cast_nonneg _)]; ring
      linarith
    calc (s : ℝ) * Real.log (N : ℝ)
        ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul hs_sq hlog_sq hlogN.le (Real.sqrt_nonneg _)
      _ = 2 * (N : ℝ) := by nlinarith
  rw [← card_primesUpTo]
  have hsp : ((primesUpTo N).card : ℝ) ≤ (s : ℝ) + ((primesIoc s N).card : ℝ) := by
    exact_mod_cast hsplit
  have h10 : 2 * (N : ℝ) / Real.log (N : ℝ) + 8 * (N : ℝ) / Real.log (N : ℝ) =
      10 * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private lemma factorization_factorial_eq {p : ℕ} (hp : p.Prime) (n b : ℕ) (hb : Nat.log p n < b) :
    n.factorial.factorization p = ∑ k ∈ Ico 1 b, n / p ^ k := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hbm : Nat.log p m < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.le_succ m)) hb
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, ih hbm]
    have hstep : ∀ k ∈ Ico 1 b, (m + 1) / p ^ k =
        m / p ^ k + if p ^ k ∣ m + 1 then 1 else 0 := by
      intro k hk
      by_cases hd : p ^ k ∣ m + 1
      · rcases exists_eq_mul_right_of_dvd hd with ⟨q, hq⟩
        have hpk : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by have := (mem_Ico.mp hk).1; omega)
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq
        have hm_eq : m = (p ^ k - 1) + (q - 1) * p ^ k := by
          have : p ^ k * q = (q - 1) * p ^ k + p ^ k := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega]
            ring
          omega
        have h1 : (m + 1) / p ^ k = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        have h2 : m / p ^ k = q - 1 := by
          rw [hm_eq, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
        rw [if_pos hd, h1, h2]; omega
      · simp only [hd, ↓reduceIte, add_zero]
        have hpk : 0 < p ^ k := pow_pos hp.pos k
        have h1 := Nat.div_add_mod m (p ^ k)
        have h2 := Nat.mod_lt m hpk
        have hm_mod : m % p ^ k + 1 < p ^ k := by
          by_contra hge
          have heq : m % p ^ k + 1 = p ^ k := by omega
          exact hd ⟨m / p ^ k + 1, by rw [mul_add, mul_one]; omega⟩
        have hm1_eq : m + 1 = (m % p ^ k + 1) + (m / p ^ k) * p ^ k := by
          rw [mul_comm (m / p ^ k)]; omega
        rw [hm1_eq, Nat.add_mul_div_right _ _ hpk, Nat.div_eq_zero_iff.mpr (Or.inr hm_mod), zero_add]
    rw [sum_congr rfl hstep, sum_add_distrib, add_comm ((m + 1).factorization p)]
    congr 1
    set v := (m + 1).factorization p
    have hvb : v < b :=
      lt_of_le_of_lt (Nat.le_log_of_pow_le hp.one_lt
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (m + 1) p))) hb
    have hiff : ∀ k : ℕ, (p ^ k ∣ m + 1) ↔ k ≤ v := fun _ =>
      hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)
    have hfilt : ∑ k ∈ Ico 1 b, (if p ^ k ∣ m + 1 then 1 else 0) = (Ico 1 (v + 1)).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext k; simp only [mem_filter, mem_Ico, hiff]
      omega
    rw [hfilt, Nat.card_Ico]; omega

private lemma primeCounting_lower {N : ℕ} (hN : 4 ≤ N) :
    (N : ℝ) * (Real.log 2 / 4) / Real.log (N : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
  set m := N / 2
  have hm : 2 ≤ m := by omega
  have h2m_le : 2 * m ≤ N := by omega
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog2m : 0 < Real.log ((2 * m : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * m by omega))
  have hch_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hch_lower : 2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
    calc 2 ^ (2 * m) = ∑ k ∈ range (2 * m + 1), Nat.choose (2 * m) k :=
          (Nat.sum_range_choose (2 * m)).symm
      _ ≤ ∑ _k ∈ range (2 * m + 1), Nat.choose (2 * m) m := by
          apply sum_le_sum; intro k _
          simpa [show 2 * m / 2 = m by omega] using Nat.choose_le_middle k (2 * m)
      _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp
  have hch_upper : Nat.choose (2 * m) m ≤ (2 * m) ^ (primesUpTo (2 * m)).card := by
    set c := Nat.choose (2 * m) m
    have hfac : ∏ p ∈ c.primeFactors, p ^ c.factorization p = c :=
      Nat.prod_factorization_pow_eq_self hch_pos.ne'
    have hsub : c.primeFactors ⊆ primesUpTo (2 * m) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ (2 * m).factorial :=
        (Nat.dvd_of_mem_primeFactors hp).trans ⟨m.factorial * (2 * m - m).factorial, by
          have hcm := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
          linarith⟩
      simp only [primesUpTo, mem_filter, mem_Icc]
      exact ⟨⟨hpp.two_le, (hpp.dvd_factorial.mp hdvd)⟩, hpp⟩
    have hpow_le : ∀ p ∈ c.primeFactors, p ^ c.factorization p ≤ 2 * m := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have heq_mul : c * (m.factorial * m.factorial) = (2 * m).factorial := by
        have hcm := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [show 2 * m - m = m by omega, mul_assoc] at hcm
        exact hcm
      have hfv : c.factorization p + 2 * m.factorial.factorization p =
          (2 * m).factorial.factorization p := by
        have h1 := congrArg (fun x => x.factorization p) heq_mul
        rw [Nat.factorization_mul hch_pos.ne' (by positivity),
          Nat.factorization_mul (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero m)] at h1
        simp only [Finsupp.coe_add, Pi.add_apply] at h1
        omega
      set L := Nat.log p (2 * m)
      have hf1 : (2 * m).factorial.factorization p = ∑ k ∈ Ico 1 (L + 1), (2 * m) / p ^ k := by
        exact factorization_factorial_eq hpp (2 * m) (L + 1) (Nat.lt_succ_self L)
      have hf2 : m.factorial.factorization p = ∑ k ∈ Ico 1 (L + 1), m / p ^ k := by
        have hLm : Nat.log p m < L + 1 :=
          Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
        exact factorization_factorial_eq hpp m (L + 1) hLm
      have hdiff : c.factorization p ≤ L := by
        have : c.factorization p = ∑ k ∈ Ico 1 (L + 1), ((2 * m) / p ^ k - 2 * (m / p ^ k)) := by
          have hle_each : ∀ k ∈ Ico 1 (L + 1), 2 * (m / p ^ k) ≤ (2 * m) / p ^ k := by
            intro k _; exact Nat.mul_div_le_mul_div_assoc 2 m (p ^ k)
          have hsum2 : 2 * ∑ k ∈ Ico 1 (L + 1), m / p ^ k =
              ∑ k ∈ Ico 1 (L + 1), 2 * (m / p ^ k) := mul_sum ..
          have hadd : (∑ k ∈ Ico 1 (L + 1), ((2 * m) / p ^ k - 2 * (m / p ^ k))) +
              ∑ k ∈ Ico 1 (L + 1), 2 * (m / p ^ k) = ∑ k ∈ Ico 1 (L + 1), (2 * m) / p ^ k := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun k hk => Nat.sub_add_cancel (hle_each k hk)
          omega
        rw [this]
        calc ∑ k ∈ Ico 1 (L + 1), ((2 * m) / p ^ k - 2 * (m / p ^ k))
            ≤ ∑ _k ∈ Ico 1 (L + 1), 1 := by
              apply sum_le_sum; intro k _
              set d := p ^ k
              have hd : 0 < d := pow_pos hpp.pos k
              have h1 := Nat.div_add_mod m d
              have h2 := Nat.mod_lt m hd
              have h3 := Nat.div_add_mod (2 * m) d
              have h4 := Nat.mod_lt (2 * m) hd
              have : (2 * m) / d < 2 * (m / d) + 2 := by
                by_contra hge
                have hm' : d * (2 * (m / d) + 2) ≤ d * ((2 * m) / d) :=
                  Nat.mul_le_mul_left d (by omega)
                rw [mul_add] at hm'
                have hdm : d * (2 * (m / d)) = 2 * (d * (m / d)) := by ring
                omega
              omega
          _ = L := by simp
      calc p ^ c.factorization p ≤ p ^ L := Nat.pow_le_pow_right hpp.pos hdiff
        _ ≤ 2 * m := Nat.pow_log_le_self p (by omega)
    calc c = ∏ p ∈ c.primeFactors, p ^ c.factorization p := hfac.symm
      _ ≤ ∏ _p ∈ c.primeFactors, (2 * m) := prod_le_prod' hpow_le
      _ = (2 * m) ^ c.primeFactors.card := by simp
      _ ≤ (2 * m) ^ (primesUpTo (2 * m)).card :=
          Nat.pow_le_pow_right (by omega) (card_le_card hsub)
  have hcomb : 2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m) ^ (primesUpTo (2 * m)).card :=
    hch_lower.trans (Nat.mul_le_mul_left _ hch_upper)
  have hlog := Real.log_le_log (by positivity)
    (show ((2 ^ (2 * m) : ℕ) : ℝ) ≤ (((2 * m + 1) * (2 * m) ^ (primesUpTo (2 * m)).card : ℕ) : ℝ)
      from by exact_mod_cast hcomb)
  push_cast at hlog
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  -- Note (2*m+1) ≤ 2^m for m ≥ 3, and check m = 2 directly
  have hcard_ge : (N : ℝ) * (Real.log 2 / 4) ≤ ((primesUpTo (2 * m)).card : ℝ) * Real.log (N : ℝ) := by
    have hlog_le : Real.log ((2 * m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2m_le)
    have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hm3 : 3 ≤ m
    · have h2m1 : 2 * m + 1 ≤ 2 ^ m := by
        have h2m1' : ∀ t : ℕ, 3 ≤ t → 2 * t + 1 ≤ 2 ^ t := fun t ht => by
          induction t, ht using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
            have : 2 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
            rw [Nat.pow_succ]; omega
        exact h2m1' m hm3
      have hlog_2m1 : Real.log ((2 * m : ℝ) + 1) ≤ (m : ℝ) * Real.log 2 := by
        have := Real.log_le_log (by positivity)
          (show ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) from by exact_mod_cast h2m1)
        push_cast at this; rw [Real.log_pow] at this; exact this
      have hN3m : (N : ℝ) ≤ 4 * (m : ℝ) := by
        have : N ≤ 4 * m := by omega
        exact_mod_cast this
      have h1 : (m : ℝ) * Real.log 2 ≤
          ((primesUpTo (2 * m)).card : ℝ) * Real.log ((2 * m : ℕ) : ℝ) := by
        push_cast; linarith
      have h2 : ((primesUpTo (2 * m)).card : ℝ) * Real.log ((2 * m : ℕ) : ℝ) ≤
          ((primesUpTo (2 * m)).card : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
      nlinarith
    · have hm2 : m = 2 := by omega
      have hN5 : N ≤ 5 := by omega
      have hc2 : (primesUpTo (2 * m)).card = 2 := by rw [hm2]; decide
      rw [hc2]; push_cast
      have hN_le : (N : ℝ) ≤ 5 := by exact_mod_cast hN5
      have hN_ge : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog4 : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
        have : (2 : ℝ) * Real.log 2 = Real.log 4 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; ring
        rw [this]; exact Real.log_le_log (by norm_num) hN_ge
      nlinarith
  rw [div_le_iff₀ hlogN]
  have hmono : (primesUpTo (2 * m)).card ≤ Nat.primeCounting N := by
    rw [← card_primesUpTo]
    exact card_le_card fun p hp => by
      simp only [primesUpTo, mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans h2m_le⟩, hp.2⟩
  exact hcard_ge.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) hlogN.le)

private noncomputable def mertensL (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ)

private lemma log_factorial_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log (N.factorial : ℝ) ∧
      Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  refine ⟨?_, ?_⟩
  · induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero k)]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hstep : ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - (k : ℝ) * Real.log (k : ℝ) - 1 ≤
          Real.log ((k : ℝ) + 1) := by
        have h1 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) hkpos.ne'] at h1
        have h2 : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤
            (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left h1 hkpos.le
        have h3 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by field_simp; ring
        linarith
      push_cast; linarith
  · have hle : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
    have := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
      (show (N.factorial : ℝ) ≤ ((N ^ N : ℕ) : ℝ) from by exact_mod_cast hle)
    push_cast at this; rw [Real.log_pow] at this; exact this

private lemma sum_log_div_sq_bounded :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ N : ℕ,
      ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ C₀ := by
  have hsumm : Summable (fun m : ℕ => (4 : ℝ) / ((m : ℝ) ^ ((3 : ℝ) / 2))) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).mul_left (4 : ℝ)
  refine ⟨∑' m : ℕ, (4 : ℝ) / ((m : ℝ) ^ ((3 : ℝ) / 2)),
    tsum_nonneg fun m => by positivity, fun N => ?_⟩
  calc ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ primesUpTo N, (4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
        apply sum_le_sum; intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
        have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hlogp : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
          have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show (0 : ℝ) < p by linarith))
          have := Real.log_sqrt (show (0 : ℝ) ≤ p by linarith)
          linarith
        have hrpow : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
            Real.rpow_add (by linarith), Real.rpow_one]
        rw [hrpow, div_le_div_iff₀ (by nlinarith) (mul_pos (by linarith)
          (Real.sqrt_pos.mpr (by linarith)))]
        have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
          Real.mul_self_sqrt (by linarith)
        calc Real.log (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))
            ≤ (2 * Real.sqrt (p : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hlogp (by positivity)
          _ = 4 * ((p : ℝ) * ((p : ℝ) / 2)) := by nlinarith
          _ ≤ 4 * ((p : ℝ) * ((p : ℝ) - 1)) := by nlinarith
    _ ≤ ∑' m : ℕ, (4 : ℝ) / ((m : ℝ) ^ ((3 : ℝ) / 2)) :=
        hsumm.sum_le_tsum _ fun m _ => by positivity

private lemma mertens_first :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ N : ℕ, 1 ≤ N → |mertensL N - Real.log (N : ℝ)| ≤ C₁ := by
  obtain ⟨C₀, hC₀, htail_bd⟩ := sum_log_div_sq_bounded
  refine ⟨C₀ + 4 * Real.log 2 + 2, by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpf : N.factorial.primeFactors = primesUpTo N := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Nat.factorial_ne_zero, not_false_eq_true, and_true,
      primesUpTo, mem_filter, mem_Icc]
    exact ⟨fun ⟨hp, hd⟩ => ⟨⟨hp.two_le, hp.dvd_factorial.mp hd⟩, hp⟩,
      fun ⟨⟨_, hle⟩, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle⟩⟩
  have hlogfac : Real.log (N.factorial : ℝ) =
      ∑ p ∈ primesUpTo N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hf : ∏ p ∈ N.factorial.primeFactors, p ^ N.factorial.factorization p = N.factorial := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)
    conv_lhs => rw [← hf]
    rw [hpf, Nat.cast_prod, Real.log_prod fun p hp => by
      have hpp := (mem_filter.mp hp).2.pos; positivity]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hv_bounds : ∀ p ∈ primesUpTo N,
      (N : ℝ) / (p : ℝ) - 1 ≤ (N.factorial.factorization p : ℝ) ∧
        (N.factorial.factorization p : ℝ) ≤
          (N : ℝ) / (p : ℝ) + (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpp := (mem_filter.mp hp).2
    set L := Nat.log p N
    have hL1 : 1 ≤ L := Nat.log_pos hpp.one_lt (mem_Icc.mp (mem_filter.mp hp).1).2
    have hfv : N.factorial.factorization p = ∑ k ∈ Ico 1 (L + 1), N / p ^ k := by
      exact factorization_factorial_eq hpp N (L + 1) (Nat.lt_succ_self L)
    rw [hfv, Nat.cast_sum]
    have hsplit : ∑ k ∈ Ico 1 (L + 1), ((N / p ^ k : ℕ) : ℝ) =
        ((N / p : ℕ) : ℝ) + ∑ k ∈ Ico 2 (L + 1), ((N / p ^ k : ℕ) : ℝ) := by
      rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < L + 1)]; simp
    rw [hsplit]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ ∑ k ∈ Ico 2 (L + 1), ((N / p ^ k : ℕ) : ℝ) :=
        sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hfl : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
        have h1 : (N : ℝ) < (((N / p) + 1 : ℕ) : ℝ) * (p : ℝ) := by
          have : N < (N / p + 1) * p := by
            have := Nat.div_add_mod N p; have := Nat.mod_lt N hpp.pos; nlinarith
          exact_mod_cast this
        push_cast at h1; linarith
      linarith
    · have hfl : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) :=
        Nat.cast_div_le.trans_eq rfl
      have hgeom : ∑ k ∈ Ico 2 (L + 1), ((N / p ^ k : ℕ) : ℝ) ≤
          (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hr : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hr0 : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
        calc ∑ k ∈ Ico 2 (L + 1), ((N / p ^ k : ℕ) : ℝ)
            ≤ ∑ k ∈ Ico 2 (L + 1), (N : ℝ) * ((1 / (p : ℝ)) ^ k) := by
              apply sum_le_sum; intro k _
              have : ((N / p ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ k : ℕ) : ℝ) := Nat.cast_div_le
              simpa [one_div, div_eq_mul_inv] using this
          _ = (N : ℝ) * ∑ k ∈ Ico 2 (L + 1), (1 / (p : ℝ)) ^ k := (mul_sum ..).symm
          _ ≤ (N : ℝ) * ∑' k : ℕ, (1 / (p : ℝ)) ^ (k + 2) := by
              apply mul_le_mul_of_nonneg_left _ hNpos.le
              have hs : Summable (fun k : ℕ => (1 / (p : ℝ)) ^ (k + 2)) :=
                (summable_geometric_of_lt_one hr0 hr).comp_injective (add_left_injective 2)
              have hreindex : ∑ k ∈ Ico 2 (L + 1), (1 / (p : ℝ)) ^ k =
                  ∑ j ∈ range (L - 1), (1 / (p : ℝ)) ^ (j + 2) := by
                refine sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
                · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
                · intro k₁ hk₁ k₂ hk₂ h; simp only [mem_Ico] at hk₁ hk₂; omega
                · intro j hj; simp only [mem_range] at hj
                  exact ⟨j + 2, by simp only [mem_Ico]; omega, by omega⟩
                · intro k hk; simp only [mem_Ico] at hk; congr 1; omega
              rw [hreindex]
              exact hs.sum_le_tsum _ fun _ _ => by positivity
          _ = (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
              have hts : (∑' k : ℕ, (1 / (p : ℝ)) ^ (k + 2)) =
                  (1 / (p : ℝ)) ^ 2 * ∑' k : ℕ, (1 / (p : ℝ)) ^ k := by
                simp_rw [pow_add, mul_comm _ ((1 / (p : ℝ)) ^ 2)]
                exact tsum_mul_left
              rw [hts, tsum_geometric_of_lt_one hr0 hr]
              field_simp
      linarith
  have hlow : (N : ℝ) * mertensL N - chebTheta N ≤ Real.log (N.factorial : ℝ) := by
    rw [hlogfac, mertensL, mul_sum, chebTheta, ← sum_sub_distrib]
    apply sum_le_sum; intro p hp
    have hlp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.one_le)
    have h1 := (hv_bounds p hp).1
    have : (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h1 hlp
  have hhigh : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * mertensL N + (N : ℝ) * C₀ := by
    have h1 : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * mertensL N +
        (N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hlogfac, mertensL, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro p hp
      have hlp : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.one_le)
      have h2 := (hv_bounds p hp).2
      calc (N.factorial.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ((N : ℝ) / (p : ℝ) + (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hlp
        _ = (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (htail_bd N) hNpos.le) _)
  obtain ⟨hfl, hfu⟩ := log_factorial_bounds N hN
  have hth := chebTheta_le N
  rw [abs_le]
  constructor
  · have : (N : ℝ) * (Real.log (N : ℝ) - (C₀ + 4 * Real.log 2 + 2)) ≤ (N : ℝ) * mertensL N := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    exact le_sub_iff_add_le.mpr (by linarith [le_of_mul_le_mul_left this hNpos])
  · have : (N : ℝ) * mertensL N ≤ (N : ℝ) * (Real.log (N : ℝ) + (C₀ + 4 * Real.log 2 + 2)) := by
      nlinarith
    linarith [le_of_mul_le_mul_left this hNpos]

/-- Generic Abel summation: for `A ≤ B`,
`∑_{k ∈ Ioc A B} (f k - f (k-1)) * g k = f B * g B - f A * g A + ∑_{k ∈ Ico A B} f k * (g k - g (k+1))`. -/
private lemma abel_sum (f g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Ioc A B, (f k - f (k - 1)) * g k =
      f B * g B - f A * g A + ∑ k ∈ Ico A B, f k * (g k - g (k + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hioc : Ioc A (m + 1) = insert (m + 1) (Ioc A m) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hioc, sum_insert (by simp), ih, Finset.sum_Ico_succ_top hm]
    simp only [Nat.add_sub_cancel]
    ring

private lemma mertens_second_nat :
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ A B : ℕ, 3 ≤ A → A ≤ B →
      |(∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤
        C₂ / Real.log (A : ℝ) := by
  obtain ⟨C₁, hC₁, hm1⟩ := mertens_first
  refine ⟨3 * C₁ + 2, by linarith, fun A B hA hAB => ?_⟩
  have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hLstep : ∀ k, 2 ≤ k → mertensL k - mertensL (k - 1) =
      if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hsub : primesUpTo (k - 1) ⊆ primesUpTo k := fun p hp => by
      simp only [primesUpTo, mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    rw [mertensL, mertensL, ← sum_sdiff hsub, add_sub_cancel_right]
    split_ifs with hkp
    · have hset : primesUpTo k \ primesUpTo (k - 1) = {k} := by
        ext p; simp only [Finset.mem_sdiff, primesUpTo, mem_filter, mem_Icc, mem_singleton]
        refine ⟨fun ⟨⟨⟨h1, h2⟩, hp⟩, hn⟩ => by
          by_contra hne; exact hn ⟨⟨h1, by omega⟩, hp⟩,
          fun h => by subst h; exact ⟨⟨⟨hkp.two_le, le_rfl⟩, hkp⟩, fun ⟨⟨_, h⟩, _⟩ => by omega⟩⟩
      rw [hset, sum_singleton]
    · have hset : primesUpTo k \ primesUpTo (k - 1) = ∅ := by
        ext p; simp only [Finset.mem_sdiff, primesUpTo, mem_filter, mem_Icc, notMem_empty, iff_false]
        rintro ⟨⟨⟨h1, h2⟩, hp⟩, hn⟩
        have hne : p ≠ k := fun h => hkp (h ▸ hp)
        exact hn ⟨⟨h1, by omega⟩, hp⟩
      rw [hset, sum_empty]
  have hsum_eq : ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Ioc A B, (mertensL k - mertensL (k - 1)) * (1 / Real.log (k : ℝ)) := by
    rw [primesIoc, sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := by simp only [mem_Ioc] at hk; omega
    rw [hLstep k hk2]
    split_ifs with hkp
    · have hlk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hkp.one_lt)).ne'
      field_simp
    · simp
  rw [hsum_eq, abel_sum mertensL (fun k => 1 / Real.log (k : ℝ)) hAB]
  set R : ℕ → ℝ := fun k => mertensL k - Real.log (k : ℝ)
  have hL_decomp : ∀ k, mertensL k = Real.log (k : ℝ) + R k := fun k => by simp [R]
  have hbd_end : |mertensL B * (1 / Real.log (B : ℝ)) - mertensL A * (1 / Real.log (A : ℝ))| ≤
      2 * C₁ / Real.log (A : ℝ) := by
    have h1 : mertensL B * (1 / Real.log (B : ℝ)) - mertensL A * (1 / Real.log (A : ℝ)) =
        R B / Real.log (B : ℝ) - R A / Real.log (A : ℝ) := by
      rw [hL_decomp B, hL_decomp A]; field_simp; ring
    rw [h1]
    have hRB : |R B / Real.log (B : ℝ)| ≤ C₁ / Real.log (A : ℝ) := by
      rw [abs_div, abs_of_pos hlogB]
      calc |R B| / Real.log (B : ℝ) ≤ C₁ / Real.log (B : ℝ) :=
            div_le_div_of_nonneg_right (hm1 B (by omega)) hlogB.le
        _ ≤ C₁ / Real.log (A : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hlogA
              (Real.log_le_log (by exact_mod_cast (show 0 < A by omega)) (by exact_mod_cast hAB))
    have hRA : |R A / Real.log (A : ℝ)| ≤ C₁ / Real.log (A : ℝ) := by
      rw [abs_div, abs_of_pos hlogA]
      exact div_le_div_of_nonneg_right (hm1 A (by omega)) hlogA.le
    calc |R B / Real.log (B : ℝ) - R A / Real.log (A : ℝ)|
        ≤ |R B / Real.log (B : ℝ)| + |R A / Real.log (A : ℝ)| := abs_sub _ _
      _ ≤ 2 * C₁ / Real.log (A : ℝ) := by
          have htwo : C₁ / Real.log (A : ℝ) + C₁ / Real.log (A : ℝ) =
              2 * C₁ / Real.log (A : ℝ) := by ring
          linarith
  have htele : ∑ k ∈ Ico A B, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := by
    have ht := sum_Ico_sub (fun k : ℕ => -(1 / Real.log (k : ℝ))) hAB
    simp only [neg_sub_neg] at ht
    exact ht.trans (by ring)
  have hmain_split :
      ∑ k ∈ Ico A B, mertensL k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        (∑ k ∈ Ico A B, Real.log (k : ℝ) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
        (∑ k ∈ Ico A B, R k *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hL_decomp k, add_mul]
  have hR_sum : |∑ k ∈ Ico A B, R k *
      (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤ C₁ / Real.log (A : ℝ) := by
    calc |∑ k ∈ Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ k ∈ Ico A B, |R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico A B, C₁ * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          apply sum_le_sum; intro k hk
          have hkA : A ≤ k := (mem_Ico.mp hk).1
          have hlk : 0 < Real.log (k : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < k by omega))
          have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hlk
              (Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)))
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_right (hm1 k (by omega)) hdiff_nn
      _ = C₁ * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) := by rw [← mul_sum, htele]
      _ ≤ C₁ / Real.log (A : ℝ) := by
          have : 0 ≤ C₁ * (1 / Real.log (B : ℝ)) := by positivity
          linarith [show C₁ * (1 / Real.log (A : ℝ)) = C₁ / Real.log (A : ℝ) by ring]
  have hloglog_tele : ∑ k ∈ Ico A B,
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) :=
    sum_Ico_sub (fun k => Real.log (Real.log (k : ℝ))) hAB
  have hlog_sum : |(∑ k ∈ Ico A B, Real.log (k : ℝ) *
      (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤ 1 / Real.log (A : ℝ) := by
    rw [← hloglog_tele, ← sum_sub_distrib]
    calc |∑ k ∈ Ico A B, (Real.log (k : ℝ) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))))|
        ≤ ∑ k ∈ Ico A B, |Real.log (k : ℝ) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico A B, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          apply sum_le_sum; intro k hk
          have hk3 : 3 ≤ k := le_trans hA (mem_Ico.mp hk).1
          have hlk : 0 < Real.log (k : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < k by omega))
          have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
          have hterm : Real.log (k : ℝ) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
            field_simp
          have hll_lo : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
              Real.log ((k + 1 : ℕ) : ℝ) ≤
              Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
            have h := Real.log_le_sub_one_of_pos (div_pos hlk hlk1)
            rw [Real.log_div hlk.ne' hlk1.ne'] at h
            have : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) =
                (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
                Real.log ((k + 1 : ℕ) : ℝ) := by field_simp
            linarith
          have hll_hi : Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (div_pos hlk1 hlk)
            rw [Real.log_div hlk1.ne' hlk.ne'] at h
            have : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 =
                (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
              field_simp
            linarith
          have hdk : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 := by
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
            have h := Real.log_le_sub_one_of_pos (div_pos hk1p hkpos)
            rw [Real.log_div hk1p.ne' hkpos.ne'] at h
            have hq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
              rw [Nat.cast_succ, add_div, div_self hkpos.ne']; ring
            have h1k : (1 : ℝ) / (k : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (Nat.one_le_cast.mpr (by omega)) hkpos.le
            linarith
          have hdk0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k))
          have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hlk
              (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.le_succ k))))
          rw [hterm, abs_le]
          refine ⟨?_, by linarith⟩
          have : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) -
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) =
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by ring
          have hmul : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
              1 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hdk hdiff_nn
          linarith
      _ = 1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) := htele
      _ ≤ 1 / Real.log (A : ℝ) := by linarith [show 0 ≤ 1 / Real.log (B : ℝ) by positivity]
  rw [hmain_split]
  set E1 := mertensL B * (1 / Real.log (B : ℝ)) - mertensL A * (1 / Real.log (A : ℝ))
  set E2 := (∑ k ∈ Ico A B, Real.log (k : ℝ) *
      (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))
  set E3 := ∑ k ∈ Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
  have hrewrite : E1 + ((E2 + (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))) + E3) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) = E1 + E2 + E3 := by ring
  calc |(E1 + ((∑ k ∈ Ico A B, Real.log (k : ℝ) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) + E3)) -
          (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))|
      = |E1 + E2 + E3| := by congr 1; simp [E2]; ring
    _ ≤ |E1 + E2| + |E3| := abs_add_le _ _
    _ ≤ |E1| + |E2| + |E3| := by linarith [abs_add_le E1 E2]
    _ ≤ (3 * C₁ + 2) / Real.log (A : ℝ) := by
        have : 2 * C₁ / Real.log (A : ℝ) + 1 / Real.log (A : ℝ) + C₁ / Real.log (A : ℝ) =
            (3 * C₁ + 1) / Real.log (A : ℝ) := by ring
        have : (3 * C₁ + 1) / Real.log (A : ℝ) ≤ (3 * C₁ + 2) / Real.log (A : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hlogA.le
        linarith

/-! ### Part 3: Brun's pure sieve -/

private lemma alternating_choose_bound (b m : ℕ) (hb : 1 ≤ b) :
    (Even m → (0 : ℝ) ≤ ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (Nat.choose b j : ℝ)) ∧
    (Odd m → ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (Nat.choose b j : ℝ) ≤ 0) := by
  have heq : ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (Nat.choose b j : ℝ) =
      (-1 : ℝ) ^ m * (Nat.choose (b - 1) m : ℝ) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      have hch : Nat.choose b (k + 1) = Nat.choose (b - 1) k + Nat.choose (b - 1) (k + 1) := by
        obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        simpa [add_comm] using Nat.choose_succ_succ c k
      rw [hch]; push_cast; rw [pow_succ]; ring
  rw [heq]
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [hm.neg_one_pow, one_mul]; exact Nat.cast_nonneg _
  · rw [hm.neg_one_pow, neg_one_mul]; linarith [show (0 : ℝ) ≤ (Nat.choose (b - 1) m : ℝ) from
      Nat.cast_nonneg _]

private lemma subset_sum_alternating {B : Finset ℕ} (m : ℕ) :
    (Even m → (if B = ∅ then (1 : ℝ) else 0) ≤
      ∑ A ∈ B.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card) ∧
    (Odd m → ∑ A ∈ B.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card ≤
      (if B = ∅ then (1 : ℝ) else 0)) := by
  by_cases hB : B = ∅
  · subst hB
    have hem : ({∅} : Finset (Finset ℕ)).filter (fun A => A.card ≤ m) = {∅} := by
      ext A; simp only [mem_filter, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
    simp [powerset_empty, hem]
  · simp only [hB, ↓reduceIte]
    have hcard : 1 ≤ B.card := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hB)
    have hsum : ∑ A ∈ B.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card =
        ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (Nat.choose B.card j : ℝ) := by
      have hpart : B.powerset.filter (fun A => A.card ≤ m) =
          (range (m + 1)).biUnion (fun j => B.powersetCard j) := by
        ext A; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ => ⟨A.card, by omega, h1, rfl⟩,
          fun ⟨j, hj, h1, h2⟩ => ⟨h1, by omega⟩⟩
      rw [hpart, sum_biUnion]
      · refine sum_congr rfl fun j _ => ?_
        have : ∑ A ∈ B.powersetCard j, (-1 : ℝ) ^ A.card =
            ∑ _A ∈ B.powersetCard j, (-1 : ℝ) ^ j :=
          sum_congr rfl fun A hA => by rw [(mem_powersetCard.mp hA).2]
        rw [this, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
      · intro i _ j _ hij
        exact disjoint_left.mpr fun A hAi hAj =>
          hij ((mem_powersetCard.mp hAi).2.symm.trans (mem_powersetCard.mp hAj).2)
    rw [hsum]
    exact alternating_choose_bound B.card m hcard

private lemma elem_symm_le_pow_div_factorial (R : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ R, 0 ≤ f p) (j : ℕ) :
    ∑ A ∈ R.powersetCard j, ∏ p ∈ A, f p ≤ (∑ p ∈ R, f p) ^ j / (j.factorial : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos j)]
  induction j with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1) : ℝ) * ∑ A ∈ R.powersetCard (k + 1), ∏ p ∈ A, f p ≤
        (∑ p ∈ R, f p) * ∑ B ∈ R.powersetCard k, ∏ q ∈ B, f q := by
      have hlhs : ((k + 1) : ℝ) * ∑ A ∈ R.powersetCard (k + 1), ∏ p ∈ A, f p =
          ∑ A ∈ R.powersetCard (k + 1), ∑ p ∈ A, (f p * ∏ q ∈ A.erase p, f q) := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        have heq : ∀ p ∈ A, f p * ∏ q ∈ A.erase p, f q = ∏ q ∈ A, f q :=
          fun p hp => mul_prod_erase A f hp
        rw [sum_congr rfl heq, sum_const, (mem_powersetCard.mp hA).2, nsmul_eq_mul, Nat.cast_succ]
      rw [hlhs, sum_mul]
      have hlhs2 : ∑ A ∈ R.powersetCard (k + 1), ∑ p ∈ A, (f p * ∏ q ∈ A.erase p, f q) =
          ∑ p ∈ R, f p * ∑ B ∈ (R.erase p).powersetCard k, ∏ q ∈ B, f q := by
        simp_rw [mul_sum]
        rw [sum_sigma', sum_sigma']
        refine sum_bij (fun x hx => ⟨x.2, x.1.erase x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨A, p⟩ hx
          simp only [mem_sigma, mem_powersetCard] at hx ⊢
          refine ⟨hx.1.1 hx.2, ?_, by rw [card_erase_of_mem hx.2, hx.1.2]; omega⟩
          intro q hq
          simp only [mem_erase] at hq ⊢
          exact ⟨hq.1, hx.1.1 hq.2⟩
        · rintro ⟨A₁, p₁⟩ hx₁ ⟨A₂, p₂⟩ hx₂ h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, h2⟩
          have h2' : A₁.erase p₁ = A₂.erase p₁ := eq_of_heq h2
          simp only [mem_sigma] at hx₁ hx₂
          have : A₁ = A₂ := by
            rw [← insert_erase hx₁.2, ← insert_erase hx₂.2, h2']
          subst this; rfl
        · rintro ⟨p, B⟩ hy
          simp only [mem_sigma, mem_powersetCard] at hy
          have hpB : p ∉ B := fun h => (mem_erase.mp (hy.2.1 h)).1 rfl
          refine ⟨⟨insert p B, p⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_powersetCard]
            refine ⟨⟨?_, by rw [card_insert_of_notMem hpB, hy.2.2]⟩, mem_insert_self p B⟩
            intro q hq
            rcases mem_insert.mp hq with rfl | hq
            · exact hy.1
            · exact mem_of_mem_erase (hy.2.1 hq)
          · simp [erase_insert hpB]
        · rintro ⟨A, p⟩ _; rfl
      rw [hlhs2]
      apply sum_le_sum; intro p hp
      apply mul_le_mul_of_nonneg_left _ (hf p hp)
      apply sum_le_sum_of_subset_of_nonneg
      · intro B hB; simp only [mem_powersetCard] at hB ⊢
        exact ⟨hB.1.trans (erase_subset p R), hB.2⟩
      · intro B hB _; exact prod_nonneg fun q hq => hf q ((mem_powersetCard.mp hB).1 hq)
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ']
    have hs0 : 0 ≤ ∑ p ∈ R, f p := sum_nonneg hf
    have hfk : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    have h1 : (∑ A ∈ R.powersetCard (k + 1), ∏ p ∈ A, f p) *
        (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) =
        (k.factorial : ℝ) * (((k + 1) : ℝ) * ∑ A ∈ R.powersetCard (k + 1), ∏ p ∈ A, f p) := by
      push_cast; ring
    rw [h1]
    calc (k.factorial : ℝ) * (((k + 1) : ℝ) * ∑ A ∈ R.powersetCard (k + 1), ∏ p ∈ A, f p)
        ≤ (k.factorial : ℝ) * ((∑ p ∈ R, f p) * ∑ B ∈ R.powersetCard k, ∏ q ∈ B, f q) :=
          mul_le_mul_of_nonneg_left hstep hfk
      _ = (∑ p ∈ R, f p) * ((∑ B ∈ R.powersetCard k, ∏ q ∈ B, f q) * (k.factorial : ℝ)) := by ring
      _ ≤ (∑ p ∈ R, f p) * (∑ p ∈ R, f p) ^ k := mul_le_mul_of_nonneg_left ih hs0

private def coprimeCount (N : ℕ) (R : Finset ℕ) : ℕ :=
  ((Icc 1 N).filter (fun n => ∀ p ∈ R, ¬ p ∣ n)).card

private lemma brun_pure_sieve (N k : ℕ) (R : Finset ℕ) (z : ℝ)
    (hR : ∀ p ∈ R, p.Prime) (hz1 : 1 ≤ z) (hRz : ∀ p ∈ R, (p : ℝ) ≤ z)
    (hs : ∑ p ∈ R, (1 : ℝ) / (p : ℝ) ≤ (k : ℝ)) :
    |(coprimeCount N R : ℝ) - (N : ℝ) * ∏ p ∈ R, (1 - (1 : ℝ) / (p : ℝ))| ≤
      2 * (N : ℝ) * (∑ p ∈ R, (1 : ℝ) / (p : ℝ)) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ) + z ^ (2 * k + 1) := by
  set s := ∑ p ∈ R, (1 : ℝ) / (p : ℝ)
  have hs0 : 0 ≤ s := sum_nonneg fun p _ => by positivity
  have hsieve_eq : ∀ m : ℕ,
      ∑ n ∈ Icc 1 N, ∑ A ∈ (R.filter (· ∣ n)).powerset.filter (fun A => A.card ≤ m),
        (-1 : ℝ) ^ A.card =
      ∑ A ∈ R.powerset.filter (fun A => A.card ≤ m),
        (-1 : ℝ) ^ A.card * ((N / ∏ p ∈ A, p : ℕ) : ℝ) := by
    intro m
    have hrewrite : ∀ n ∈ Icc 1 N,
        ∑ A ∈ (R.filter (· ∣ n)).powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card =
        ∑ A ∈ R.powerset.filter (fun A => A.card ≤ m),
          if (∏ p ∈ A, p) ∣ n then (-1 : ℝ) ^ A.card else 0 := by
      intro n _
      rw [← sum_filter]
      congr 1; ext A
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun p hp => (mem_filter.mp (h1 hp)).1, h2⟩, ?_⟩
        apply Finset.prod_primes_dvd
        · intro p hp; exact (hR p (mem_filter.mp (h1 hp)).1).prime
        · intro p hp; exact (mem_filter.mp (h1 hp)).2
      · rintro ⟨⟨h1, h2⟩, hd⟩
        exact ⟨fun p hp => mem_filter.mpr ⟨h1 hp,
          (Finset.dvd_prod_of_mem (fun x => x) hp).trans hd⟩, h2⟩
    rw [sum_congr rfl hrewrite, sum_comm]
    refine sum_congr rfl fun A hA => ?_
    have hAR : A ⊆ R := mem_powerset.mp (mem_filter.mp hA).1
    set d := ∏ p ∈ A, p
    have hd_pos : 0 < d := prod_pos fun p hp => (hR p (hAR hp)).pos
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hbij : ((Icc 1 N).filter (fun n => d ∣ n)).card = (Icc 1 (N / d)).card := by
      refine card_bij (fun n _ => n / d) ?_ ?_ ?_
      · intro n hn; simp only [mem_filter, mem_Icc] at hn ⊢
        obtain ⟨q, rfl⟩ := hn.2
        have hq : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by subst hq0; simp at hn
        rw [Nat.mul_div_cancel_left q hd_pos]
        exact ⟨hq, Nat.le_div_iff_mul_le hd_pos |>.mpr (by linarith)⟩
      · intro n₁ hn₁ n₂ hn₂ h
        simp only [mem_filter] at hn₁ hn₂
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, h]
      · intro q hq; simp only [mem_Icc] at hq
        refine ⟨d * q, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,
          (mul_comm d q) ▸ (Nat.le_div_iff_mul_le hd_pos |>.mp hq.2)⟩, dvd_mul_right d q⟩,
          Nat.mul_div_cancel_left q hd_pos⟩
    rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
  have hcard_trunc : ∀ m : ℕ, ((R.powerset.filter (fun A => A.card ≤ m)).card : ℝ) ≤ z ^ m := by
    intro m
    set M := ⌊z ^ m⌋₊
    have hinj : ((R.powerset.filter (fun A => A.card ≤ m)).card) ≤ (Icc 1 M).card := by
      refine card_le_card_of_injOn (fun A => ∏ p ∈ A, p) ?_ ?_
      · intro A hA
        simp only [mem_coe, mem_filter, mem_powerset] at hA
        have hd1 : 1 ≤ ∏ p ∈ A, p := Nat.one_le_iff_ne_zero.mpr
          ((prod_pos fun p hp => (hR p (hA.1 hp)).pos).ne')
        have hdz : ((∏ p ∈ A, p : ℕ) : ℝ) ≤ z ^ m := by
          rw [Nat.cast_prod]
          calc ∏ p ∈ A, (p : ℝ) ≤ ∏ _p ∈ A, z :=
                prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun p hp => hRz p (hA.1 hp))
            _ = z ^ A.card := by simp
            _ ≤ z ^ m := pow_le_pow_right₀ hz1 hA.2
        exact mem_Icc.mpr ⟨hd1, Nat.le_floor hdz⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        simp only [mem_coe, mem_filter, mem_powerset] at hA₁ hA₂
        have hpf : ∀ A : Finset ℕ, A ⊆ R → (∏ p ∈ A, p).primeFactors = A := by
          intro A hA
          ext q
          simp only [Nat.mem_primeFactors, ne_eq,
            (prod_pos fun p hp => (hR p (hA hp)).pos).ne', not_false_eq_true, and_true]
          refine ⟨fun ⟨hq, hd⟩ => ?_, fun hq => ⟨hR q (hA hq), Finset.dvd_prod_of_mem (fun x => x) hq⟩⟩
          obtain ⟨p, hpA, hqp⟩ := Prime.exists_mem_finset_dvd hq.prime hd
          rwa [(Nat.prime_dvd_prime_iff_eq hq (hR p (hA hpA))).mp hqp]
        have heq' : ∏ p ∈ A₁, p = ∏ p ∈ A₂, p := heq
        rw [← hpf A₁ hA₁.1, ← hpf A₂ hA₂.1, heq']
    have h1 : ((R.powerset.filter (fun A => A.card ≤ m)).card : ℝ) ≤ (M : ℝ) := by
      have hcM : (Icc 1 M).card = M := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [hcM] at hinj; exact_mod_cast hinj
    exact h1.trans (Nat.floor_le (by positivity))
  have happrox : ∀ m : ℕ, s ≤ ((m + 1 : ℕ) : ℝ) / 2 →
      |(∑ A ∈ R.powerset.filter (fun A => A.card ≤ m),
          (-1 : ℝ) ^ A.card * ((N / ∏ p ∈ A, p : ℕ) : ℝ)) -
        (N : ℝ) * ∏ p ∈ R, (1 - (1 : ℝ) / (p : ℝ))| ≤
      2 * (N : ℝ) * s ^ (m + 1) / ((m + 1).factorial : ℝ) + z ^ m := by
    intro m hsm
    have hprod_expand : ∏ p ∈ R, (1 - (1 : ℝ) / (p : ℝ)) =
        ∑ A ∈ R.powerset, (-1 : ℝ) ^ A.card * (1 / ((∏ p ∈ A, p : ℕ) : ℝ)) := by
      have : ∀ p : ℕ, (1 : ℝ) - 1 / (p : ℝ) = 1 + (-(1 / (p : ℝ))) := fun _ => by ring
      simp_rw [this, prod_one_add]
      refine sum_congr rfl fun A _ => ?_
      have : ∏ p ∈ A, -(1 / (p : ℝ)) = (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ)) := by
        simp_rw [show ∀ p : ℕ, -(1 / (p : ℝ)) = (-1 : ℝ) * (1 / (p : ℝ)) from fun _ => by ring]
        rw [prod_mul_distrib, prod_const]
      rw [this, Nat.cast_prod, one_div, ← prod_inv_distrib]
      congr 1; exact prod_congr rfl fun _ _ => one_div _
    set S_tr := R.powerset.filter (fun A => A.card ≤ m)
    set S_tl := R.powerset.filter (fun A => m < A.card)
    have hfl_err : |(∑ A ∈ S_tr, (-1 : ℝ) ^ A.card * ((N / ∏ p ∈ A, p : ℕ) : ℝ)) -
        ∑ A ∈ S_tr, (-1 : ℝ) ^ A.card * ((N : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ))| ≤ z ^ m := by
      rw [← sum_sub_distrib]
      calc |∑ A ∈ S_tr, ((-1 : ℝ) ^ A.card * ((N / ∏ p ∈ A, p : ℕ) : ℝ) -
              (-1 : ℝ) ^ A.card * ((N : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ)))|
          ≤ ∑ A ∈ S_tr, |(-1 : ℝ) ^ A.card *
              (((N / ∏ p ∈ A, p : ℕ) : ℝ) - (N : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ))| := by
            simp_rw [← mul_sub]; exact abs_sum_le_sum_abs _ _
        _ ≤ ∑ _A ∈ S_tr, (1 : ℝ) := by
            apply sum_le_sum; intro A hA
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hAR := mem_powerset.mp (mem_filter.mp hA).1
            set d := ∏ p ∈ A, p
            have hd : 0 < d := prod_pos fun p hp => (hR p (hAR hp)).pos
            have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
            have hgt : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hd)]
              have : N ≤ (N / d + 1) * d := by
                have := Nat.div_add_mod N d; have := Nat.mod_lt N hd; nlinarith
              exact_mod_cast this
            rw [abs_le]; constructor <;> linarith
        _ = (S_tr.card : ℝ) := by simp
        _ ≤ z ^ m := hcard_trunc m
    have htl_split : ∑ A ∈ R.powerset, (-1 : ℝ) ^ A.card * (1 / ((∏ p ∈ A, p : ℕ) : ℝ)) =
        (∑ A ∈ S_tr, (-1 : ℝ) ^ A.card * (1 / ((∏ p ∈ A, p : ℕ) : ℝ))) +
        (∑ A ∈ S_tl, (-1 : ℝ) ^ A.card * (1 / ((∏ p ∈ A, p : ℕ) : ℝ))) := by
      rw [← sum_filter_add_sum_filter_not R.powerset (fun A => A.card ≤ m)]
      congr 2; ext A; simp [S_tl, not_le]
    have htl_err : |∑ A ∈ S_tl, (-1 : ℝ) ^ A.card * (1 / ((∏ p ∈ A, p : ℕ) : ℝ))| ≤
        2 * s ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hpart : S_tl = (Ico (m + 1) (R.card + 1)).biUnion (fun j => R.powersetCard j) := by
        ext A; simp only [S_tl, mem_filter, mem_powerset, mem_biUnion, mem_Ico, mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ => ⟨A.card, ⟨by omega, Nat.lt_succ_of_le (card_le_card h1)⟩, h1, rfl⟩,
          fun ⟨j, hj, h1, h2⟩ => ⟨h1, by omega⟩⟩
      calc |∑ A ∈ S_tl, (-1 : ℝ) ^ A.card * (1 / ((∏ p ∈ A, p : ℕ) : ℝ))|
          ≤ ∑ A ∈ S_tl, (1 / ((∏ p ∈ A, p : ℕ) : ℝ)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
        _ = ∑ j ∈ Ico (m + 1) (R.card + 1),
              ∑ A ∈ R.powersetCard j, ∏ p ∈ A, ((1 : ℝ) / (p : ℝ)) := by
            rw [hpart, sum_biUnion]
            · refine sum_congr rfl fun j _ => sum_congr rfl fun A _ => ?_
              rw [Nat.cast_prod, one_div, ← prod_inv_distrib]
              exact prod_congr rfl fun _ _ => (one_div _).symm
            · intro i _ j _ hij; exact disjoint_left.mpr fun A hi hj =>
                hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
        _ ≤ ∑ j ∈ Ico (m + 1) (R.card + 1), s ^ j / (j.factorial : ℝ) :=
            sum_le_sum fun j _ =>
              elem_symm_le_pow_div_factorial R (fun p => 1 / (p : ℝ)) (fun _ _ => by positivity) j
        _ ≤ ∑ j ∈ Ico (m + 1) (R.card + 1),
              (s ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ (j - (m + 1))) := by
            apply sum_le_sum; intro j hj
            have hmj : m + 1 ≤ j := (mem_Ico.mp hj).1
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmj
            clear hj hmj
            simp only [add_tsub_cancel_left]
            induction t with
            | zero => simp
            | succ u ih =>
              have h1 : s ^ (m + 1 + (u + 1)) / ((m + 1 + (u + 1)).factorial : ℝ) =
                  (s ^ (m + 1 + u) / ((m + 1 + u).factorial : ℝ)) *
                  (s / ((m + 1 + u + 1 : ℕ) : ℝ)) := by
                rw [show m + 1 + (u + 1) = m + 1 + u + 1 by omega, pow_succ,
                  Nat.factorial_succ, Nat.cast_mul]; ring
              have h2 : s / ((m + 1 + u + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
                rw [div_le_iff₀ (by positivity)]
                have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + u + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : m + 1 ≤ m + 1 + u + 1)
                linarith
              rw [h1, pow_succ]
              calc (s ^ (m + 1 + u) / ((m + 1 + u).factorial : ℝ)) *
                      (s / ((m + 1 + u + 1 : ℕ) : ℝ))
                  ≤ ((s ^ (m + 1) / ((m + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ u) * (1 / 2) :=
                    mul_le_mul ih h2 (by positivity) (by positivity)
                _ = (s ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ u * (1 / 2)) := by
                    ring
        _ ≤ 2 * s ^ (m + 1) / ((m + 1).factorial : ℝ) := by
            rw [← mul_sum]
            have hgeom : ∑ j ∈ Ico (m + 1) (R.card + 1), (1 / 2 : ℝ) ^ (j - (m + 1)) ≤ 2 := by
              have hs_g : Summable (fun t : ℕ => (1 / 2 : ℝ) ^ t) :=
                summable_geometric_of_lt_one (by norm_num) (by norm_num)
              by_cases hle : m + 1 ≤ R.card + 1
              · have hre : ∑ j ∈ Ico (m + 1) (R.card + 1), (1 / 2 : ℝ) ^ (j - (m + 1)) =
                    ∑ t ∈ range (R.card + 1 - (m + 1)), (1 / 2 : ℝ) ^ t := by
                  refine sum_bij (fun j _ => j - (m + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
                  · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
                  · intro j₁ h₁ j₂ h₂ h; simp only [mem_Ico] at h₁ h₂; omega
                  · intro t ht; simp only [mem_range] at ht
                    exact ⟨m + 1 + t, by simp only [mem_Ico]; omega, by omega⟩
                rw [hre]
                exact (hs_g.sum_le_tsum _ fun _ _ => by positivity).trans_eq (by
                  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
              · rw [Ico_eq_empty (by omega), sum_empty]; norm_num
            have hbase : 0 ≤ s ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
            calc (s ^ (m + 1) / ((m + 1).factorial : ℝ)) *
                    ∑ j ∈ Ico (m + 1) (R.card + 1), (1 / 2 : ℝ) ^ (j - (m + 1))
                ≤ (s ^ (m + 1) / ((m + 1).factorial : ℝ)) * 2 :=
                  mul_le_mul_of_nonneg_left hgeom hbase
              _ = 2 * s ^ (m + 1) / ((m + 1).factorial : ℝ) := by ring
    rw [hprod_expand, htl_split, mul_add, mul_sum]
    have hmul_eq : ∑ A ∈ S_tr, (N : ℝ) * ((-1 : ℝ) ^ A.card * (1 / ((∏ p ∈ A, p : ℕ) : ℝ))) =
        ∑ A ∈ S_tr, (-1 : ℝ) ^ A.card * ((N : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ)) :=
      sum_congr rfl fun A _ => by ring
    rw [hmul_eq]
    set X := ∑ A ∈ S_tr, (-1 : ℝ) ^ A.card * ((N / ∏ p ∈ A, p : ℕ) : ℝ)
    set Y := ∑ A ∈ S_tr, (-1 : ℝ) ^ A.card * ((N : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ))
    set Z := ∑ A ∈ S_tl, (-1 : ℝ) ^ A.card * (1 / ((∏ p ∈ A, p : ℕ) : ℝ))
    calc |X - (Y + (N : ℝ) * Z)| = |(X - Y) - (N : ℝ) * Z| := by ring_nf
      _ ≤ |X - Y| + |(N : ℝ) * Z| := abs_sub _ _
      _ = |X - Y| + (N : ℝ) * |Z| := by congr 1; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      _ ≤ z ^ m + (N : ℝ) * (2 * s ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
          add_le_add hfl_err (mul_le_mul_of_nonneg_left htl_err (Nat.cast_nonneg _))
      _ = 2 * (N : ℝ) * s ^ (m + 1) / ((m + 1).factorial : ℝ) + z ^ m := by ring
  have hphi_eq : (coprimeCount N R : ℝ) =
      ∑ n ∈ Icc 1 N, if R.filter (· ∣ n) = ∅ then (1 : ℝ) else 0 := by
    rw [coprimeCount, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, filter_eq_empty_iff]
  have hup : (coprimeCount N R : ℝ) ≤
      ∑ A ∈ R.powerset.filter (fun A => A.card ≤ 2 * k),
        (-1 : ℝ) ^ A.card * ((N / ∏ p ∈ A, p : ℕ) : ℝ) := by
    rw [hphi_eq, ← hsieve_eq (2 * k)]
    exact sum_le_sum fun n _ => (subset_sum_alternating (2 * k)).1 (even_two_mul k)
  have hlo : ∑ A ∈ R.powerset.filter (fun A => A.card ≤ 2 * k + 1),
        (-1 : ℝ) ^ A.card * ((N / ∏ p ∈ A, p : ℕ) : ℝ) ≤ (coprimeCount N R : ℝ) := by
    rw [hphi_eq, ← hsieve_eq (2 * k + 1)]
    exact sum_le_sum fun n _ => (subset_sum_alternating (2 * k + 1)).2 (odd_two_mul_add_one k)
  have hap_up := happrox (2 * k) (by push_cast; linarith)
  have hap_lo := happrox (2 * k + 1) (by push_cast; linarith)
  have hstep_fac : 2 * (N : ℝ) * s ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) ≤
      2 * (N : ℝ) * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    have h1 : 2 * (N : ℝ) * s ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) =
        (2 * (N : ℝ) * s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
        (s / ((2 * k + 2 : ℕ) : ℝ)) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [h1]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_one (by positivity)]; push_cast; linarith
  have hz_step : z ^ (2 * k) ≤ z ^ (2 * k + 1) := pow_le_pow_right₀ hz1 (by omega)
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp hap_lo).1]
  · linarith [(abs_le.mp hap_up).2]

/-! ### Part 4: Asymptotic density `1 / log log N` for any `PrimeIndexSys` -/

private lemma exp_neg_two_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : 1 / (1 - u) ≤ 1 + 2 * u := by
    rw [div_le_iff₀ hpos]; nlinarith
  have h2 : 1 + 2 * u ≤ Real.exp (2 * u) := by
    linarith [Real.add_one_le_exp (2 * u)]
  have h3 : 1 / (1 - u) ≤ Real.exp (2 * u) := h1.trans h2
  rw [div_le_iff₀ hpos] at h3
  have h4 : Real.exp (-2 * u) * 1 ≤ Real.exp (-2 * u) * (Real.exp (2 * u) * (1 - u)) :=
    mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
  rw [← mul_assoc, ← Real.exp_add] at h4
  simpa using h4

private lemma one_sub_le_exp_neg {u : ℝ} : 1 - u ≤ Real.exp (-u) := by
  linarith [Real.add_one_le_exp (-u)]

private noncomputable def prodR (R : Finset ℕ) : ℝ :=
  ∏ p ∈ R, (1 - (1 : ℝ) / (p : ℝ))

private noncomputable def sumR (R : Finset ℕ) : ℝ :=
  ∑ p ∈ R, (1 : ℝ) / (p : ℝ)

private noncomputable def sigR (mult : Bool) (R : Finset ℕ) : ℝ :=
  ∑ p ∈ R, if mult then (1 : ℝ) / (p : ℝ) else (1 : ℝ) / ((p : ℝ) - 1)

private noncomputable def FR (mult : Bool) (R : Finset ℕ) : ℝ :=
  prodR R * (1 + sigR mult R)

private noncomputable def GR (mult : Bool) (R : Finset ℕ) : ℝ :=
  1 / FR mult R

private lemma prodR_pos {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) : 0 < prodR R :=
  prod_pos fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hR p hp).two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith

private lemma sigR_nonneg (mult : Bool) {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    0 ≤ sigR mult R :=
  sum_nonneg fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hR p hp).two_le
    cases mult <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact one_div_nonneg.mpr (by linarith)

private lemma sumR_le_sigR (mult : Bool) {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    sumR R ≤ sigR mult R := by
  apply sum_le_sum; intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hR p hp).two_le
  cases mult
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · simp

private lemma sigR_le_sumR_add_one (mult : Bool) {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    sigR mult R ≤ sumR R + 1 := by
  cases mult
  · have hdiff : sigR false R - sumR R = ∑ p ∈ R, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      simp [sigR, sumR, sum_sub_distrib]
    suffices ∑ p ∈ R, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 by linarith
    set M := R.sup id
    have hsub : R ⊆ Ico 2 (M + 1) := fun p hp =>
      mem_Ico.mpr ⟨(hR p hp).two_le, Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
    calc ∑ p ∈ R, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))
        ≤ ∑ k ∈ Ico 2 (M + 1), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro k hk _
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Ico.mp hk).1
          exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      _ ≤ 1 := by
          by_cases hM : 2 ≤ M + 1
          · have htele := sum_Ico_sub (fun k : ℕ => -((1 : ℝ) / ((k : ℝ) - 1))) hM
            have hcongr : ∑ k ∈ Ico 2 (M + 1), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
                ∑ k ∈ Ico 2 (M + 1), (-((1 : ℝ) / (((k + 1 : ℕ) : ℝ) - 1)) - -((1 : ℝ) / ((k : ℝ) - 1))) :=
              sum_congr rfl fun k _ => by push_cast; ring
            rw [hcongr, htele]
            have hnn : (0 : ℝ) ≤ 1 / (((M + 1 : ℕ) : ℝ) - 1) := by
              have : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hM
              exact one_div_nonneg.mpr (by linarith)
            linarith
          · rw [Ico_eq_empty (by omega), sum_empty]; norm_num
  · simp [sigR, sumR]

private lemma prodR_exp_bounds {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    Real.exp (-2 * sumR R) ≤ prodR R ∧ prodR R ≤ Real.exp (-sumR R) := by
  refine ⟨?_, ?_⟩
  · have : Real.exp (-2 * sumR R) = ∏ p ∈ R, Real.exp (-2 * ((1 : ℝ) / (p : ℝ))) := by
      rw [← Real.exp_sum, sumR, mul_sum]
    rw [this, prodR]
    apply Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _)
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hR p hp).two_le
    exact exp_neg_two_le_one_sub (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  · have : Real.exp (-sumR R) = ∏ p ∈ R, Real.exp (-((1 : ℝ) / (p : ℝ))) := by
      rw [← Real.exp_sum, sumR]; congr 1; simp
    rw [this, prodR]
    apply Finset.prod_le_prod
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hR p hp).two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    · intro p _; exact one_sub_le_exp_neg

private lemma FR_pos (mult : Bool) {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    0 < FR mult R :=
  mul_pos (prodR_pos hR) (by linarith [sigR_nonneg mult hR])

private lemma FR_insert_step (mult : Bool) {R : Finset ℕ} {q : ℕ}
    (hR : ∀ p ∈ R, p.Prime) (hq : q.Prime) (hqR : q ∉ R) :
    FR mult (insert q R) ≤ FR mult R ∧
    FR mult R * (1 - 1 / (q : ℝ)) ≤ FR mult (insert q R) ∧
    GR mult (insert q R) - GR mult R ≤ GR mult R / ((q : ℝ) - 1) ∧
    GR mult R * (sigR mult R / (1 + sigR mult R)) * (1 / (q : ℝ)) ≤
      GR mult (insert q R) - GR mult R := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hP : 0 < prodR R := prodR_pos hR
  have hσ : 0 ≤ sigR mult R := sigR_nonneg mult hR
  have hR' : ∀ p ∈ insert q R, p.Prime := fun p hp => by
    rcases mem_insert.mp hp with rfl | h; exacts [hq, hR p h]
  have hF : 0 < FR mult R := FR_pos mult hR
  have hF' : 0 < FR mult (insert q R) := FR_pos mult hR'
  have hp_ins : prodR (insert q R) = (1 - 1 / (q : ℝ)) * prodR R := prod_insert hqR
  set P := prodR R
  set σ := sigR mult R
  cases mult
  · have hs_ins : sigR false (insert q R) = 1 / ((q : ℝ) - 1) + σ := by
      simp [sigR, sum_insert hqR, σ]
    have hF_eq : FR false (insert q R) = P * (1 + σ - σ / (q : ℝ)) := by
      have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
      have hqm0 : (q : ℝ) - 1 ≠ 0 := hqm1.ne'
      rw [FR, hp_ins, hs_ins]; field_simp; ring
    have hden_pos : 0 < 1 + σ - σ / (q : ℝ) := by
      have : σ / (q : ℝ) ≤ σ := div_le_self hσ (by linarith); linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hF_eq, FR]; exact mul_le_mul_of_nonneg_left (by linarith [div_nonneg hσ hqpos.le]) hP.le
    · rw [hF_eq, FR]
      have : (1 + σ) * (1 - 1 / (q : ℝ)) = 1 + σ - σ / (q : ℝ) - 1 / (q : ℝ) := by ring
      nlinarith [div_nonneg zero_le_one hqpos.le]
    · rw [GR, GR, hF_eq, FR]
      change 1 / (P * (1 + σ - σ / (q : ℝ))) - 1 / (P * (1 + σ)) ≤
        (1 / (P * (1 + σ))) / ((q : ℝ) - 1)
      have h1s : 0 < 1 + σ := by linarith
      have hsub : 1 / (P * (1 + σ - σ / (q : ℝ))) - 1 / (P * (1 + σ)) =
          (1 / (P * (1 + σ))) * (σ / ((q : ℝ) * (1 + σ - σ / (q : ℝ)))) := by
        have hP0 := hP.ne'; have h1s0 := h1s.ne'; have hd0 := hden_pos.ne'; have hq0 := hqpos.ne'
        rw [div_sub_div _ _ (mul_ne_zero hP0 hd0) (mul_ne_zero hP0 h1s0),
          div_mul_div_comm, one_mul, one_mul, mul_one, div_eq_div_iff
          (mul_ne_zero (mul_ne_zero hP0 hd0) (mul_ne_zero hP0 h1s0))
          (mul_ne_zero (mul_ne_zero hP0 h1s0) (mul_ne_zero hq0 hd0))]
        field_simp; ring
      rw [hsub, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (mul_pos hqpos hden_pos), ← div_eq_inv_mul, le_div_iff₀ hqm1]
      have : (q : ℝ) * (1 + σ - σ / (q : ℝ)) = (q : ℝ) + σ * ((q : ℝ) - 1) := by
        have := hqpos.ne'; field_simp; ring
      nlinarith
    · rw [GR, GR, hF_eq, FR]
      change (1 / (P * (1 + σ))) * (σ / (1 + σ)) * (1 / (q : ℝ)) ≤
        1 / (P * (1 + σ - σ / (q : ℝ))) - 1 / (P * (1 + σ))
      have h1s : 0 < 1 + σ := by linarith
      have hsub : 1 / (P * (1 + σ - σ / (q : ℝ))) - 1 / (P * (1 + σ)) =
          (1 / (P * (1 + σ))) * (σ / ((q : ℝ) * (1 + σ - σ / (q : ℝ)))) := by
        have hP0 := hP.ne'; have h1s0 := h1s.ne'; have hd0 := hden_pos.ne'; have hq0 := hqpos.ne'
        rw [div_sub_div _ _ (mul_ne_zero hP0 hd0) (mul_ne_zero hP0 h1s0),
          div_mul_div_comm, one_mul, one_mul, mul_one, div_eq_div_iff
          (mul_ne_zero (mul_ne_zero hP0 hd0) (mul_ne_zero hP0 h1s0))
          (mul_ne_zero (mul_ne_zero hP0 h1s0) (mul_ne_zero hq0 hd0))]
        field_simp; ring
      rw [hsub, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : σ / (1 + σ) * (1 / (q : ℝ)) = σ / ((q : ℝ) * (1 + σ)) := by rw [div_mul_div_comm, mul_one, mul_comm (1 + σ)]
      rw [this]
      exact div_le_div_of_nonneg_left hσ (mul_pos hqpos hden_pos)
        (mul_le_mul_of_nonneg_left (by linarith [div_nonneg hσ hqpos.le]) hqpos.le)
  · have hs_ins : sigR true (insert q R) = 1 / (q : ℝ) + σ := by
      simp [sigR, sum_insert hqR, σ]
    have hF_eq : FR true (insert q R) = P * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ)) := by
      have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
      rw [FR, hp_ins, hs_ins]; field_simp; ring
    have hden_pos : 0 < 1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ) := by
      have h1 : (σ + 1 / (q : ℝ)) / (q : ℝ) ≤ (σ + 1) / 2 := by
        have : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hqpos.le
        calc (σ + 1 / (q : ℝ)) / (q : ℝ) ≤ (σ + 1) / (q : ℝ) := by gcongr
          _ ≤ (σ + 1) / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hq2
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hF_eq, FR]
      exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (σ + 1 / (q : ℝ)) / (q : ℝ) by positivity]) hP.le
    · rw [hF_eq, FR]
      have h1q : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hqpos.le
      have : (1 + σ) * (1 - 1 / (q : ℝ)) = 1 + σ - (σ + 1) / (q : ℝ) := by ring
      have hle : (σ + 1 / (q : ℝ)) / (q : ℝ) ≤ (σ + 1) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hqpos.le
      nlinarith
    · rw [GR, GR, hF_eq, FR]
      change 1 / (P * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ))) - 1 / (P * (1 + σ)) ≤
        (1 / (P * (1 + σ))) / ((q : ℝ) - 1)
      have h1s : 0 < 1 + σ := by linarith
      have hsub : 1 / (P * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ))) - 1 / (P * (1 + σ)) =
          (1 / (P * (1 + σ))) *
          ((σ + 1 / (q : ℝ)) / ((q : ℝ) * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ)))) := by
        have hP0 := hP.ne'; have h1s0 := h1s.ne'; have hd0 := hden_pos.ne'; have hq0 := hqpos.ne'
        rw [div_sub_div _ _ (mul_ne_zero hP0 hd0) (mul_ne_zero hP0 h1s0),
          div_mul_div_comm, one_mul, one_mul, mul_one, div_eq_div_iff
          (mul_ne_zero (mul_ne_zero hP0 hd0) (mul_ne_zero hP0 h1s0))
          (mul_ne_zero (mul_ne_zero hP0 h1s0) (mul_ne_zero hq0 hd0))]
        field_simp; ring
      rw [hsub, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (mul_pos hqpos hden_pos), ← div_eq_inv_mul, le_div_iff₀ hqm1]
      have : (q : ℝ) * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ)) =
          (q : ℝ) - 1 / (q : ℝ) + σ * ((q : ℝ) - 1) := by
        have := hqpos.ne'; field_simp; ring
      rw [this]
      have : (σ + 1 / (q : ℝ)) * ((q : ℝ) - 1) = σ * ((q : ℝ) - 1) + 1 - 1 / (q : ℝ) := by
        have := hqpos.ne'; field_simp; ring
      linarith
    · rw [GR, GR, hF_eq, FR]
      change (1 / (P * (1 + σ))) * (σ / (1 + σ)) * (1 / (q : ℝ)) ≤
        1 / (P * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ))) - 1 / (P * (1 + σ))
      have h1s : 0 < 1 + σ := by linarith
      have hsub : 1 / (P * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ))) - 1 / (P * (1 + σ)) =
          (1 / (P * (1 + σ))) *
          ((σ + 1 / (q : ℝ)) / ((q : ℝ) * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ)))) := by
        have hP0 := hP.ne'; have h1s0 := h1s.ne'; have hd0 := hden_pos.ne'; have hq0 := hqpos.ne'
        rw [div_sub_div _ _ (mul_ne_zero hP0 hd0) (mul_ne_zero hP0 h1s0),
          div_mul_div_comm, one_mul, one_mul, mul_one, div_eq_div_iff
          (mul_ne_zero (mul_ne_zero hP0 hd0) (mul_ne_zero hP0 h1s0))
          (mul_ne_zero (mul_ne_zero hP0 h1s0) (mul_ne_zero hq0 hd0))]
        field_simp; ring
      rw [hsub, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : σ / (1 + σ) * (1 / (q : ℝ)) = σ / ((q : ℝ) * (1 + σ)) := by rw [div_mul_div_comm, mul_one, mul_comm (1 + σ)]
      rw [this]
      calc σ / ((q : ℝ) * (1 + σ))
          ≤ (σ + 1 / (q : ℝ)) / ((q : ℝ) * (1 + σ)) :=
            div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 1 / q by positivity]) (by positivity)
        _ ≤ (σ + 1 / (q : ℝ)) / ((q : ℝ) * (1 + σ - (σ + 1 / (q : ℝ)) / (q : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hqpos hden_pos)
              (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (σ + 1 / (q : ℝ)) / (q : ℝ) by positivity]) hqpos.le)

private lemma FR_le_one (mult : Bool) {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    FR mult R ≤ 1 := by
  induction R using Finset.induction_on with
  | empty => simp [FR, prodR, sigR]
  | @insert q s hqs ih =>
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hR p (mem_insert_of_mem hp)
    have hq : q.Prime := hR q (mem_insert_self q s)
    exact (FR_insert_step mult hs hq hqs).1.trans (ih hs)

private def markedUpTo (S : PrimeIndexSys) (N : ℕ) : Finset ℕ :=
  (primesUpTo N).filter (fun p => S.mem (Nat.primeCounting p) = true)

private def markedIoc (S : PrimeIndexSys) (A B : ℕ) : Finset ℕ :=
  (primesIoc A B).filter (fun p => S.mem (Nat.primeCounting p) = true)

private lemma markedUpTo_prime (S : PrimeIndexSys) (N : ℕ) :
    ∀ p ∈ markedUpTo S N, p.Prime :=
  fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2

private lemma card_markedUpTo (S : PrimeIndexSys) (N : ℕ) :
    (markedUpTo S N).card = countSys S (Nat.primeCounting N) := by
  have hmaps : Set.MapsTo Nat.primeCounting (primesUpTo N : Set ℕ)
      (Icc 1 (Nat.primeCounting N) : Set ℕ) := by
    intro p hp
    simp only [mem_coe, primesUpTo, mem_filter, mem_Icc] at hp ⊢
    have h2 : Nat.primeCounting 2 = 1 := by decide
    exact ⟨h2 ▸ Nat.monotone_primeCounting hp.1.1, Nat.monotone_primeCounting hp.1.2⟩
  have hinj : Set.InjOn Nat.primeCounting (primesUpTo N : Set ℕ) := by
    intro p hp q hq heq
    simp only [mem_coe, primesUpTo, mem_filter, mem_Icc] at hp hq
    have hstrict : ∀ a b : ℕ, a.Prime → b.Prime → a < b →
        Nat.primeCounting a < Nat.primeCounting b := by
      intro a b _ hb hab
      rw [← card_primesUpTo, ← card_primesUpTo]
      apply card_lt_card
      rw [ssubset_iff_subset_ne]
      refine ⟨fun r hr => ?_, fun h => ?_⟩
      · simp only [primesUpTo, mem_filter, mem_Icc] at hr ⊢
        exact ⟨⟨hr.1.1, hr.1.2.trans hab.le⟩, hr.2⟩
      · have hb_in : b ∈ primesUpTo b := mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.two_le, le_rfl⟩, hb⟩
        rw [← h] at hb_in
        have := (mem_Icc.mp (mem_filter.mp hb_in).1).2
        omega
    rcases lt_trichotomy p q with h | h | h
    · exact absurd heq (hstrict p q hp.2 hq.2 h).ne
    · exact h
    · exact absurd heq.symm (hstrict q p hq.2 hp.2 h).ne
  have hsurj : Set.SurjOn Nat.primeCounting (primesUpTo N : Set ℕ)
      (Icc 1 (Nat.primeCounting N) : Set ℕ) :=
    by
      have himg : (primesUpTo N).image Nat.primeCounting = Icc 1 (Nat.primeCounting N) :=
        eq_of_subset_of_card_le (image_subset_iff.mpr fun p hp => hmaps hp)
          (by rw [card_image_of_injOn hinj, card_primesUpTo, Nat.card_Icc]; omega)
      intro m hm
      have hm' : m ∈ (primesUpTo N).image Nat.primeCounting := himg ▸ hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm'
      exact ⟨p, hp, rfl⟩
  rw [markedUpTo, countSys]
  refine card_bij (fun p _ => Nat.primeCounting p) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter] at hp ⊢
    exact ⟨hmaps hp.1, hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    exact hinj (mem_filter.mp hp₁).1 (mem_filter.mp hp₂).1 h
  · intro m hm
    simp only [mem_filter] at hm
    obtain ⟨p, hp, rfl⟩ := hsurj hm.1
    exact ⟨p, mem_filter.mpr ⟨hp, hm.2⟩, rfl⟩

private noncomputable def FN (S : PrimeIndexSys) (N : ℕ) : ℝ := FR S.mult (markedUpTo S N)
private noncomputable def GN (S : PrimeIndexSys) (N : ℕ) : ℝ := GR S.mult (markedUpTo S N)
private noncomputable def sN (S : PrimeIndexSys) (N : ℕ) : ℝ := sumR (markedUpTo S N)
private noncomputable def sigN (S : PrimeIndexSys) (N : ℕ) : ℝ := sigR S.mult (markedUpTo S N)

private lemma FN_pos (S : PrimeIndexSys) (N : ℕ) : 0 < FN S N :=
  FR_pos S.mult (markedUpTo_prime S N)

private lemma FN_le_one (S : PrimeIndexSys) (N : ℕ) : FN S N ≤ 1 :=
  FR_le_one S.mult (markedUpTo_prime S N)

private lemma GN_ge_one (S : PrimeIndexSys) (N : ℕ) : 1 ≤ GN S N :=
  one_le_one_div (FN_pos S N) (FN_le_one S N)

private lemma markedUpTo_succ (S : PrimeIndexSys) (m : ℕ) :
    (m + 1 ∈ markedUpTo S (m + 1) ∧ markedUpTo S (m + 1) = insert (m + 1) (markedUpTo S m) ∧
      m + 1 ∉ markedUpTo S m ∧ (m + 1).Prime) ∨
    (m + 1 ∉ markedUpTo S (m + 1) ∧ markedUpTo S (m + 1) = markedUpTo S m) := by
  by_cases hm : (m + 1).Prime ∧ S.mem (Nat.primeCounting (m + 1)) = true
  · left
    have hmem : m + 1 ∈ markedUpTo S (m + 1) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm.1.two_le, le_rfl⟩, hm.1⟩, hm.2⟩
    have hnot : m + 1 ∉ markedUpTo S m := fun h => by
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2; omega
    refine ⟨hmem, ?_, hnot, hm.1⟩
    ext p; simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩
    · rintro (rfl | ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩)
      · exact ⟨⟨⟨hm.1.two_le, le_rfl⟩, hm.1⟩, hm.2⟩
      · exact ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩
  · right
    have hnot : m + 1 ∉ markedUpTo S (m + 1) := fun h => by
      simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc] at h
      exact hm ⟨h.1.2, h.2⟩
    refine ⟨hnot, ?_⟩
    ext p; simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩
      have hne : p ≠ m + 1 := fun he => by subst he; exact hm ⟨hp, hS⟩
      exact ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩
      exact ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩

private lemma sN_sub (S : PrimeIndexSys) {A B : ℕ} (hAB : A ≤ B) :
    sN S B - sN S A = ∑ q ∈ markedIoc S A B, (1 : ℝ) / (q : ℝ) := by
  have hsub : markedUpTo S A ⊆ markedUpTo S B := fun p hp => by
    simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hAB⟩, hp.1.2⟩, hp.2⟩
  have hsdiff : markedUpTo S B \ markedUpTo S A = markedIoc S A B := by
    ext p; simp only [Finset.mem_sdiff, markedUpTo, markedIoc, primesUpTo, primesIoc, mem_filter,
      mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, hp⟩, hS⟩, hn⟩
      exact ⟨⟨⟨by by_contra h; exact hn ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩, h2⟩, hp⟩, hS⟩
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩
      exact ⟨⟨⟨⟨hp.two_le, h2⟩, hp⟩, hS⟩, fun ⟨⟨⟨_, h⟩, _⟩, _⟩ => by omega⟩
  rw [sN, sN, sumR, sumR, ← sum_sdiff hsub, hsdiff, add_sub_cancel_right]

private lemma FN_GN_tele (S : PrimeIndexSys) {A B : ℕ} (hAB : A ≤ B) :
    FN S B ≤ FN S A ∧
    GN S A ≤ GN S B ∧
    sigN S A ≤ sigN S B ∧
    FN S A * Real.exp (-2 * (sN S B - sN S A)) ≤ FN S B ∧
    GN S B - GN S A ≤ GN S B * ∑ q ∈ markedIoc S A B, (1 : ℝ) / ((q : ℝ) - 1) ∧
    GN S A * (sigN S A / (1 + sigN S A)) * (sN S B - sN S A) ≤ GN S B - GN S A := by
  induction B, hAB using Nat.le_induction with
  | base =>
    have : markedIoc S A A = ∅ := by ext p; simp [markedIoc, primesIoc]
    simp [this]
  | succ m hm ih =>
    rcases ih with ⟨hFle, hGle, hsigle, hFexp, hGup, hGlo⟩
    have hm_ioc_in : ∀ (hmem : m + 1 ∈ markedUpTo S (m + 1)),
        markedIoc S A (m + 1) = insert (m + 1) (markedIoc S A m) ∧ m + 1 ∉ markedIoc S A m := by
      intro hmem
      simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc] at hmem
      refine ⟨?_, fun h => by simp [markedIoc, primesIoc] at h⟩
      ext p; simp only [markedIoc, primesIoc, mem_filter, mem_Ioc, mem_insert]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩
      · rintro (rfl | ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩)
        · exact ⟨⟨⟨by omega, le_rfl⟩, hmem.1.2⟩, hmem.2⟩
        · exact ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩
    rcases markedUpTo_succ S m with ⟨hmem, hins, hnot, hqp⟩ | ⟨hnot, heq⟩
    · have hstep := FR_insert_step S.mult (markedUpTo_prime S m) hqp hnot
      have hF1 : FN S (m + 1) ≤ FN S m := by simpa [FN, hins] using hstep.1
      have hF2 : FN S m * (1 - 1 / ((m + 1 : ℕ) : ℝ)) ≤ FN S (m + 1) := by
        simpa [FN, hins] using hstep.2.1
      have hG1 : GN S (m + 1) - GN S m ≤ GN S m / (((m + 1 : ℕ) : ℝ) - 1) := by
        simpa [GN, hins] using hstep.2.2.1
      have hG2 : GN S m * (sigN S m / (1 + sigN S m)) * (1 / ((m + 1 : ℕ) : ℝ)) ≤
          GN S (m + 1) - GN S m := by
        simpa [GN, sigN, hins] using hstep.2.2.2
      have hGm_le : GN S m ≤ GN S (m + 1) :=
        one_div_le_one_div_of_le (FN_pos S (m + 1)) hF1
      have hq2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hqp.two_le
      have hsig_step : sigN S m ≤ sigN S (m + 1) := by
        simp only [sigN, sigR, hins, sum_insert hnot]
        cases S.mult <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          linarith [show (0 : ℝ) ≤ 1 / (((m + 1 : ℕ) : ℝ) - 1) from one_div_nonneg.mpr (by linarith),
            show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) from by positivity]
      have hs_step : sN S (m + 1) = sN S m + 1 / ((m + 1 : ℕ) : ℝ) := by
        simp [sN, sumR, hins, sum_insert hnot, add_comm]
      obtain ⟨hioc, hnioc⟩ := hm_ioc_in hmem
      refine ⟨hF1.trans hFle, hGle.trans hGm_le, hsigle.trans hsig_step, ?_, ?_, ?_⟩
      · have hexp_q : Real.exp (-2 * (1 / ((m + 1 : ℕ) : ℝ))) ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) :=
          exp_neg_two_le_one_sub (by positivity)
            (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
        have : -2 * (sN S (m + 1) - sN S A) =
            -2 * (sN S m - sN S A) + (-2 * (1 / ((m + 1 : ℕ) : ℝ))) := by rw [hs_step]; ring
        calc FN S A * Real.exp (-2 * (sN S (m + 1) - sN S A))
            = FN S A * Real.exp (-2 * (sN S m - sN S A)) * Real.exp (-2 * (1 / ((m + 1 : ℕ) : ℝ))) := by
              rw [this, Real.exp_add, ← mul_assoc]
          _ ≤ FN S m * (1 - 1 / ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul hFexp hexp_q (Real.exp_nonneg _) (FN_pos S m).le
          _ ≤ FN S (m + 1) := hF2
      · rw [hioc, sum_insert hnioc, mul_add]
        have hsum_nn : 0 ≤ ∑ q ∈ markedIoc S A m, (1 : ℝ) / ((q : ℝ) - 1) :=
          sum_nonneg fun q hq => by
            have : (2 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (mem_filter.mp (mem_filter.mp hq).1).2.two_le
            exact one_div_nonneg.mpr (by linarith)
        have h1 : GN S m * ∑ q ∈ markedIoc S A m, (1 : ℝ) / ((q : ℝ) - 1) ≤
            GN S (m + 1) * ∑ q ∈ markedIoc S A m, (1 : ℝ) / ((q : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hGm_le hsum_nn
        have h2 : GN S m / (((m + 1 : ℕ) : ℝ) - 1) ≤
            GN S (m + 1) * (1 / (((m + 1 : ℕ) : ℝ) - 1)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hGm_le (by linarith)
        linarith
      · have hsigA0 : 0 ≤ sigN S A := sigR_nonneg S.mult (markedUpTo_prime S A)
        have hsigm0 : 0 ≤ sigN S m := sigR_nonneg S.mult (markedUpTo_prime S m)
        have hfrac_mono : sigN S A / (1 + sigN S A) ≤ sigN S m / (1 + sigN S m) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have hGA0 : 0 ≤ GN S A := (one_pos.trans_le (GN_ge_one S A)).le
        have hstep_lo : GN S A * (sigN S A / (1 + sigN S A)) * (1 / ((m + 1 : ℕ) : ℝ)) ≤
            GN S m * (sigN S m / (1 + sigN S m)) * (1 / ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hGle hfrac_mono (by positivity) (hGA0.trans hGle)) (by positivity)
        have : sN S (m + 1) - sN S A = (sN S m - sN S A) + 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [hs_step]; ring
        rw [this, mul_add]
        linarith
    · have hioc : markedIoc S A (m + 1) = markedIoc S A m := by
        ext p; simp only [markedIoc, primesIoc, mem_filter, mem_Ioc]
        refine ⟨fun ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩ => ?_, fun ⟨⟨⟨h1, h2⟩, hp⟩, hS⟩ =>
          ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩⟩
        have hne : p ≠ m + 1 := fun he => by
          subst he; exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, le_rfl⟩, hp⟩, hS⟩)
        exact ⟨⟨⟨h1, by omega⟩, hp⟩, hS⟩
      have hF' : FN S (m + 1) = FN S m := by simp [FN, heq]
      have hG' : GN S (m + 1) = GN S m := by simp [GN, heq]
      have hs' : sN S (m + 1) = sN S m := by simp [sN, heq]
      have hσ' : sigN S (m + 1) = sigN S m := by simp [sigN, heq]
      rw [hF', hG', hs', hσ', hioc]
      exact ⟨hFle, hGle, hsigle, hFexp, hGup, hGlo⟩

/-! #### Sieving `isGood` numbers -/

private noncomputable def goodCount (mult : Bool) (N : ℕ) (R : Finset ℕ) : ℕ :=
  if mult then
    ((Icc 1 N).filter (fun n => (∑ p ∈ R.filter (· ∣ n), n.factorization p) ≤ 1)).card
  else
    ((Icc 1 N).filter (fun n => (R.filter (· ∣ n)).card ≤ 1)).card

private lemma goodCount_partition (mult : Bool) (N : ℕ) {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime) :
    goodCount mult N R = coprimeCount N R +
      ∑ p ∈ R, coprimeCount (N / p) (if mult then R else R.erase p) := by
  cases mult
  · simp only [goodCount, Bool.false_eq_true, ↓reduceIte]
    set E0 := (Icc 1 N).filter (fun n => ∀ p ∈ R, ¬ p ∣ n)
    set Ep : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun n => R.filter (· ∣ n) = {p})
    have hsplit : (Icc 1 N).filter (fun n => (R.filter (· ∣ n)).card ≤ 1) =
        E0 ∪ R.biUnion Ep := by
      ext n; simp only [E0, Ep, mem_filter, mem_union, mem_biUnion]
      constructor
      · rintro ⟨hn, hle⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · left; exact ⟨hn, fun p hp hd => by
            have : p ∈ R.filter (· ∣ n) := mem_filter.mpr ⟨hp, hd⟩
            rw [card_eq_zero.mp h0] at this; exact notMem_empty p this⟩
        · right
          obtain ⟨p, hp⟩ := card_eq_one.mp h1
          have hpR : p ∈ R := (mem_filter.mp (show p ∈ R.filter (· ∣ n) by rw [hp]; exact mem_singleton_self p)).1
          exact ⟨p, hpR, hn, hp⟩
      · rintro (⟨hn, h0⟩ | ⟨p, _, hn, hp⟩)
        · refine ⟨hn, ?_⟩
          have : R.filter (· ∣ n) = ∅ := filter_eq_empty_iff.mpr h0
          simp [this]
        · exact ⟨hn, by simp [hp]⟩
    have hdisj0 : Disjoint E0 (R.biUnion Ep) := by
      rw [disjoint_left]; intro n hn0 hnp
      simp only [E0, Ep, mem_filter, mem_biUnion] at hn0 hnp
      obtain ⟨p, hpR, _, hp⟩ := hnp
      have : p ∈ R.filter (· ∣ n) := hp ▸ mem_singleton_self p
      exact hn0.2 p hpR (mem_filter.mp this).2
    have hdisjp : Set.PairwiseDisjoint (R : Set ℕ) Ep := fun p₁ _ p₂ _ hne =>
      disjoint_left.mpr fun n h1 h2 => by
        simp only [Ep, mem_filter] at h1 h2
        exact hne (singleton_injective (h1.2.symm.trans h2.2))
    rw [hsplit, card_union_of_disjoint hdisj0, card_biUnion hdisjp, coprimeCount]
    congr 1
    refine sum_congr rfl fun p hpR => ?_
    have hpp := hR p hpR
    rw [coprimeCount]
    refine card_bij (fun n _ => n / p) ?_ ?_ ?_
    · intro n hn; simp only [Ep, mem_filter, mem_Icc] at hn ⊢
      have hpn : p ∣ n := (mem_filter.mp (show p ∈ R.filter (· ∣ n) by rw [hn.2]; exact mem_singleton_self p)).2
      obtain ⟨m, rfl⟩ := hpn
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by subst hm0; simp at hn
      rw [Nat.mul_div_cancel_left m hpp.pos]
      refine ⟨⟨hm1, Nat.le_div_iff_mul_le hpp.pos |>.mpr (by linarith [hn.1.2])⟩, ?_⟩
      intro q hq hqm
      have hqR := mem_of_mem_erase hq
      have hqne := (mem_erase.mp hq).1
      have : q ∈ R.filter (· ∣ p * m) := mem_filter.mpr ⟨hqR, dvd_mul_of_dvd_right hqm p⟩
      rw [hn.2, mem_singleton] at this; exact hqne this
    · intro n₁ h₁ n₂ h₂ heq
      simp only [Ep, mem_filter] at h₁ h₂
      have hd1 : p ∣ n₁ := (mem_filter.mp (show p ∈ R.filter (· ∣ n₁) by rw [h₁.2]; exact mem_singleton_self p)).2
      have hd2 : p ∣ n₂ := (mem_filter.mp (show p ∈ R.filter (· ∣ n₂) by rw [h₂.2]; exact mem_singleton_self p)).2
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    · intro m hm; simp only [mem_filter, mem_Icc] at hm
      refine ⟨p * m, ?_, Nat.mul_div_cancel_left m hpp.pos⟩
      simp only [Ep, mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith [hpp.pos],
        (mul_comm p m) ▸ (Nat.le_div_iff_mul_le hpp.pos |>.mp hm.1.2)⟩, ?_⟩
      ext q; simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hqR, hqd⟩ => ?_, fun h => by rw [h]; exact ⟨hpR, dvd_mul_right p m⟩⟩
      by_contra hne
      have hqpm : q ∣ m := ((hR q hqR).dvd_mul.mp hqd).resolve_left fun hqp =>
        hne ((Nat.prime_dvd_prime_iff_eq (hR q hqR) hpp).mp hqp)
      exact hm.2 q (mem_erase.mpr ⟨hne, hqR⟩) hqpm
  · simp only [goodCount, ↓reduceIte]
    set E0 := (Icc 1 N).filter (fun n => ∀ p ∈ R, ¬ p ∣ n)
    set Ep : ℕ → Finset ℕ := fun p =>
      (Icc 1 N).filter (fun n => R.filter (· ∣ n) = {p} ∧ n.factorization p = 1)
    have hsplit : (Icc 1 N).filter (fun n => (∑ p ∈ R.filter (· ∣ n), n.factorization p) ≤ 1) =
        E0 ∪ R.biUnion Ep := by
      ext n; simp only [E0, Ep, mem_filter, mem_union, mem_biUnion]
      constructor
      · rintro ⟨hn, hle⟩
        have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
        have hpos_f : ∀ q ∈ R.filter (· ∣ n), 1 ≤ n.factorization q := fun q hq =>
          Nat.Prime.factorization_pos_of_dvd (hR q (mem_filter.mp hq).1) hn0 (mem_filter.mp hq).2
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · left; refine ⟨hn, fun p hp hd => ?_⟩
          have hmem : p ∈ R.filter (· ∣ n) := mem_filter.mpr ⟨hp, hd⟩
          have := single_le_sum (fun q _ => Nat.zero_le (n.factorization q)) hmem
          have := hpos_f p hmem; omega
        · right
          have hcard1 : (R.filter (· ∣ n)).card = 1 := by
            have hle1 : (R.filter (· ∣ n)).card ≤ 1 := by
              calc (R.filter (· ∣ n)).card = ∑ _q ∈ R.filter (· ∣ n), 1 := by simp
                _ ≤ ∑ q ∈ R.filter (· ∣ n), n.factorization q := sum_le_sum hpos_f
                _ = 1 := h1
            have hne0 : (R.filter (· ∣ n)).card ≠ 0 := fun hc => by
              rw [card_eq_zero.mp hc, sum_empty] at h1; omega
            omega
          obtain ⟨p, hp⟩ := card_eq_one.mp hcard1
          have hpR : p ∈ R := (mem_filter.mp (show p ∈ R.filter (· ∣ n) by rw [hp]; exact mem_singleton_self p)).1
          rw [hp, sum_singleton] at h1
          exact ⟨p, hpR, hn, hp, h1⟩
      · rintro (⟨hn, h0⟩ | ⟨p, _, hn, hp, hf⟩)
        · refine ⟨hn, ?_⟩
          rw [filter_eq_empty_iff.mpr h0, sum_empty]; omega
        · exact ⟨hn, by rw [hp, sum_singleton, hf]⟩
    have hdisj0 : Disjoint E0 (R.biUnion Ep) := by
      rw [disjoint_left]; intro n hn0 hnp
      simp only [E0, Ep, mem_filter, mem_biUnion] at hn0 hnp
      obtain ⟨p, hpR, _, hp, _⟩ := hnp
      exact hn0.2 p hpR (mem_filter.mp (show p ∈ R.filter (· ∣ n) by rw [hp]; exact mem_singleton_self p)).2
    have hdisjp : Set.PairwiseDisjoint (R : Set ℕ) Ep := fun p₁ _ p₂ _ hne =>
      disjoint_left.mpr fun n h1 h2 => by
        simp only [Ep, mem_filter] at h1 h2
        exact hne (singleton_injective (h1.2.1.symm.trans h2.2.1))
    rw [hsplit, card_union_of_disjoint hdisj0, card_biUnion hdisjp, coprimeCount]
    congr 1
    refine sum_congr rfl fun p hpR => ?_
    have hpp := hR p hpR
    rw [coprimeCount]
    refine card_bij (fun n _ => n / p) ?_ ?_ ?_
    · intro n hn; simp only [Ep, mem_filter, mem_Icc] at hn ⊢
      have hpn : p ∣ n := (mem_filter.mp (show p ∈ R.filter (· ∣ n) by rw [hn.2.1]; exact mem_singleton_self p)).2
      obtain ⟨m, rfl⟩ := hpn
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by subst hm0; simp at hn
      rw [Nat.mul_div_cancel_left m hpp.pos]
      refine ⟨⟨hm1, Nat.le_div_iff_mul_le hpp.pos |>.mpr (by linarith [hn.1.2])⟩, ?_⟩
      intro q hqR hqm
      by_cases hqp : q = p
      · subst hqp
        have hfm : 1 ≤ m.factorization q :=
          hpp.factorization_pos_of_dvd (by omega) hqm
        have := hn.2.2
        rw [Nat.factorization_mul hpp.ne_zero (by omega), Finsupp.coe_add, Pi.add_apply,
          hpp.factorization_self] at this
        omega
      · have : q ∈ R.filter (· ∣ p * m) := mem_filter.mpr ⟨hqR, dvd_mul_of_dvd_right hqm p⟩
        rw [hn.2.1, mem_singleton] at this; exact hqp this
    · intro n₁ h₁ n₂ h₂ heq
      simp only [Ep, mem_filter] at h₁ h₂
      have hd1 : p ∣ n₁ := (mem_filter.mp (show p ∈ R.filter (· ∣ n₁) by rw [h₁.2.1]; exact mem_singleton_self p)).2
      have hd2 : p ∣ n₂ := (mem_filter.mp (show p ∈ R.filter (· ∣ n₂) by rw [h₂.2.1]; exact mem_singleton_self p)).2
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    · intro m hm; simp only [mem_filter, mem_Icc] at hm
      refine ⟨p * m, ?_, Nat.mul_div_cancel_left m hpp.pos⟩
      simp only [Ep, mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith [hpp.pos],
        (mul_comm p m) ▸ (Nat.le_div_iff_mul_le hpp.pos |>.mp hm.1.2)⟩, ?_, ?_⟩
      · ext q; simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨hqR, hqd⟩ => ?_, fun h => by rw [h]; exact ⟨hpR, dvd_mul_right p m⟩⟩
        by_contra hne
        have hqpm : q ∣ m := ((hR q hqR).dvd_mul.mp hqd).resolve_left fun hqp =>
          hne ((Nat.prime_dvd_prime_iff_eq (hR q hqR) hpp).mp hqp)
        exact hm.2 q hqR hqpm
      · rw [Nat.factorization_mul hpp.ne_zero (by omega), Finsupp.coe_add, Pi.add_apply,
          hpp.factorization_self, Nat.factorization_eq_zero_of_not_dvd (hm.2 p hpR)]

private lemma goodCount_brun (mult : Bool) (N k : ℕ) {R : Finset ℕ} (z : ℝ)
    (hR : ∀ p ∈ R, p.Prime) (hz2 : 2 ≤ z) (hRz : ∀ p ∈ R, (p : ℝ) ≤ z)
    (hs : sumR R ≤ (k : ℝ)) :
    |(goodCount mult N R : ℝ) - (N : ℝ) * FR mult R| ≤
      2 * (N : ℝ) * (1 + sumR R) * (sumR R) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) +
        3 * z ^ (2 * k + 2) := by
  have hz1 : 1 ≤ z := by linarith
  set s := sumR R
  set m := 2 * k + 1
  have hs0 : 0 ≤ s := sum_nonneg fun p _ => by positivity
  rw [goodCount_partition mult N hR, Nat.cast_add, Nat.cast_sum]
  have he0 : |(coprimeCount N R : ℝ) - (N : ℝ) * prodR R| ≤
      2 * (N : ℝ) * s ^ m / (m.factorial : ℝ) + z ^ m :=
    brun_pure_sieve N k R z hR hz1 hRz hs
  set Rp : ℕ → Finset ℕ := fun p => if mult then R else R.erase p
  have hmain_sum : ∑ p ∈ R, ((N : ℝ) / (p : ℝ)) * prodR (Rp p) =
      (N : ℝ) * prodR R * sigR mult R := by
    rw [sigR, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hR p hp).two_le
    cases mult
    · simp only [Rp, Bool.false_eq_true, ↓reduceIte]
      have hpr : prodR R = (1 - 1 / (p : ℝ)) * prodR (R.erase p) := by
        rw [prodR, ← mul_prod_erase R _ hp]; rfl
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      rw [hpr]; field_simp
    · simp only [Rp, ↓reduceIte]; ring
  have hep : ∀ p ∈ R, |(coprimeCount (N / p) (Rp p) : ℝ) - ((N : ℝ) / (p : ℝ)) * prodR (Rp p)| ≤
      (2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * (1 / (p : ℝ)) + (z ^ m + 1) := by
    intro p hp
    have hRpsub : Rp p ⊆ R := by cases mult <;> simp [Rp, erase_subset]
    have hRp_pr : ∀ q ∈ Rp p, q.Prime := fun q hq => hR q (hRpsub hq)
    have hsRp : sumR (Rp p) ≤ s :=
      sum_le_sum_of_subset_of_nonneg hRpsub fun _ _ _ => by positivity
    have hb := brun_pure_sieve (N / p) k (Rp p) z hRp_pr hz1
      (fun q hq => hRz q (hRpsub hq)) (hsRp.trans hs)
    have hNp : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hNp_lo : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have hpp := (hR p hp).pos
      rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hpp)]
      have : N ≤ (N / p + 1) * p := by
        have := Nat.div_add_mod N p; have := Nat.mod_lt N hpp; nlinarith
      exact_mod_cast this
    have hpr_le1 : prodR (Rp p) ≤ 1 := (prodR_exp_bounds hRp_pr).2.trans
      (Real.exp_le_one_iff.mpr (by
        have hs' : 0 ≤ sumR (Rp p) := sum_nonneg (fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q))
        linarith))
    have hpr_nn : 0 ≤ prodR (Rp p) := (prodR_pos hRp_pr).le
    have hfl : |((N / p : ℕ) : ℝ) * prodR (Rp p) - ((N : ℝ) / (p : ℝ)) * prodR (Rp p)| ≤ 1 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hpr_nn]
      have : |((N / p : ℕ) : ℝ) - (N : ℝ) / (p : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    have htail_le : 2 * ((N / p : ℕ) : ℝ) * (sumR (Rp p)) ^ m / (m.factorial : ℝ) ≤
        (2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * (1 / (p : ℝ)) := by
      have hpow : (sumR (Rp p)) ^ m ≤ s ^ m :=
        pow_le_pow_left₀ (sum_nonneg (fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q))) hsRp m
      calc 2 * ((N / p : ℕ) : ℝ) * (sumR (Rp p)) ^ m / (m.factorial : ℝ)
          ≤ 2 * ((N : ℝ) / (p : ℝ)) * s ^ m / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (by linarith) hpow (pow_nonneg (sum_nonneg fun q _ =>
                one_div_nonneg.mpr (Nat.cast_nonneg q)) m) (by positivity))
              (Nat.cast_nonneg _)
        _ = (2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * (1 / (p : ℝ)) := by ring
    calc |(coprimeCount (N / p) (Rp p) : ℝ) - ((N : ℝ) / (p : ℝ)) * prodR (Rp p)|
        ≤ |(coprimeCount (N / p) (Rp p) : ℝ) - ((N / p : ℕ) : ℝ) * prodR (Rp p)| +
            |((N / p : ℕ) : ℝ) * prodR (Rp p) - ((N : ℝ) / (p : ℝ)) * prodR (Rp p)| :=
          abs_sub_le _ _ _
      _ ≤ (2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * (1 / (p : ℝ)) + (z ^ m + 1) := by
          change |(coprimeCount (N / p) (Rp p) : ℝ) - ((N / p : ℕ) : ℝ) * prodR (Rp p)| ≤
            2 * ((N / p : ℕ) : ℝ) * (sumR (Rp p)) ^ m / (m.factorial : ℝ) + z ^ m at hb
          linarith
  have hcardR : (R.card : ℝ) ≤ z := by
    have hsub : R ⊆ Icc 1 ⌊z⌋₊ := fun p hp =>
      mem_Icc.mpr ⟨(hR p hp).pos, Nat.le_floor (hRz p hp)⟩
    calc (R.card : ℝ) ≤ ((Icc 1 ⌊z⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ = (⌊z⌋₊ : ℝ) := by simp
      _ ≤ z := Nat.floor_le (by linarith)
  have hsum_err : |(∑ p ∈ R, (coprimeCount (N / p) (Rp p) : ℝ)) -
      (N : ℝ) * prodR R * sigR mult R| ≤
      (2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * s + z * (z ^ m + 1) := by
    rw [← hmain_sum, ← sum_sub_distrib]
    calc |∑ p ∈ R, ((coprimeCount (N / p) (Rp p) : ℝ) - ((N : ℝ) / (p : ℝ)) * prodR (Rp p))|
        ≤ ∑ p ∈ R, ((2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * (1 / (p : ℝ)) + (z ^ m + 1)) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hep)
      _ = (2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * s + (R.card : ℝ) * (z ^ m + 1) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; rfl
      _ ≤ (2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * s + z * (z ^ m + 1) := by gcongr
  have hF_decomp : (N : ℝ) * FR mult R = (N : ℝ) * prodR R + (N : ℝ) * prodR R * sigR mult R := by
    simp [FR]; ring
  have hz_alg : z ^ m + z * (z ^ m + 1) ≤ 3 * z ^ (2 * k + 2) := by
    have hzm : z ≤ z ^ m := le_self_pow₀ hz1 (by omega)
    have h1 : z ^ (2 * k + 2) = z * z ^ m := by
      rw [show 2 * k + 2 = m + 1 by omega, pow_succ']
    rw [h1]; nlinarith [show (1 : ℝ) ≤ z ^ m by linarith]
  rw [hF_decomp]
  calc |((coprimeCount N R : ℝ) + ∑ p ∈ R, (coprimeCount (N / p) (Rp p) : ℝ)) -
          ((N : ℝ) * prodR R + (N : ℝ) * prodR R * sigR mult R)|
      ≤ |(coprimeCount N R : ℝ) - (N : ℝ) * prodR R| +
          |(∑ p ∈ R, (coprimeCount (N / p) (Rp p) : ℝ)) - (N : ℝ) * prodR R * sigR mult R| := by
        have : ((coprimeCount N R : ℝ) + ∑ p ∈ R, (coprimeCount (N / p) (Rp p) : ℝ)) -
            ((N : ℝ) * prodR R + (N : ℝ) * prodR R * sigR mult R) =
            ((coprimeCount N R : ℝ) - (N : ℝ) * prodR R) +
            ((∑ p ∈ R, (coprimeCount (N / p) (Rp p) : ℝ)) - (N : ℝ) * prodR R * sigR mult R) := by
          ring
        rw [this]; exact abs_add_le _ _
    _ ≤ 2 * (N : ℝ) * (1 + s) * s ^ m / (m.factorial : ℝ) + 3 * z ^ (2 * k + 2) := by
        have : 2 * (N : ℝ) * s ^ m / (m.factorial : ℝ) +
            (2 * (N : ℝ) * s ^ m / (m.factorial : ℝ)) * s =
            2 * (N : ℝ) * (1 + s) * s ^ m / (m.factorial : ℝ) := by ring
        linarith

/-! #### Abel summation for `sN`, uniform `zNat` sieve, dichotomy decay, and ODE limit -/

private lemma sN_abel_bounds :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (S : PrimeIndexSys) (A B : ℕ) (β : ℝ),
      3 ≤ A → A ≤ B → 0 ≤ β →
      (∀ k ∈ Icc A B, (countSys S (Nat.primeCounting k) : ℝ) ≤ β * (Nat.primeCounting k : ℝ)) →
      sN S B - sN S A ≤
        β * (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) +
          C₃ / Real.log (A : ℝ)) ∧
      ∀ α : ℝ, 0 ≤ α →
        (∀ k ∈ Icc A B, α * (Nat.primeCounting k : ℝ) ≤ (countSys S (Nat.primeCounting k) : ℝ)) →
        α * (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) -
          C₃ / Real.log (A : ℝ)) - β * (C₃ / Real.log (A : ℝ)) ≤ sN S B - sN S A := by
  obtain ⟨C₂, hC₂, hm2⟩ := mertens_second_nat
  refine ⟨C₂ + 12, by linarith, fun S A B β hA hAB hβ hup => ?_⟩
  have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  set c : ℕ → ℝ := fun k => (countSys S (Nat.primeCounting k) : ℝ)
  set πf : ℕ → ℝ := fun k => (Nat.primeCounting k : ℝ)
  set g : ℕ → ℝ := fun k => (1 : ℝ) / (k : ℝ)
  have hg_diff : ∀ k ∈ Ico A B, 0 ≤ g k - g (k + 1) := fun k hk => by
    have hk1 : 1 ≤ k := by have := (mem_Ico.mp hk).1; omega
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast hk1)
      (by exact_mod_cast Nat.le_succ k))
  have hc_abel : sN S B - sN S A =
      c B * g B - c A * g A + ∑ k ∈ Ico A B, c k * (g k - g (k + 1)) := by
    rw [sN_sub S hAB, ← abel_sum c g hAB, markedIoc, primesIoc, filter_filter, sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    have hstep : c k - c (k - 1) =
        if k.Prime ∧ S.mem (Nat.primeCounting k) = true then 1 else 0 := by
      simp only [c, ← card_markedUpTo]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change ((markedUpTo S (m + 1)).card : ℝ) - ((markedUpTo S m).card : ℝ) = _
      rcases markedUpTo_succ S m with ⟨_, hins, hnot, hp⟩ | ⟨hnot, heq⟩
      · have hS : S.mem (Nat.primeCounting (m + 1)) = true := by
          have hm' : m + 1 ∈ markedUpTo S (m + 1) := hins ▸ mem_insert_self _ _
          exact (mem_filter.mp hm').2
        simp [hins, card_insert_of_notMem hnot, hp, hS]
      · have hnotboth : ¬ ((m + 1).Prime ∧ S.mem (Nat.primeCounting (m + 1)) = true) := fun h =>
          hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.two_le, le_rfl⟩, h.1⟩, h.2⟩)
        simp [heq, hnotboth]
    rw [hstep]; by_cases hcond : k.Prime ∧ S.mem (Nat.primeCounting k) = true <;> simp [hcond, g]
  have hπ_abel : (∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)) =
      πf B * g B - πf A * g A + ∑ k ∈ Ico A B, πf k * (g k - g (k + 1)) := by
    rw [← abel_sum πf g hAB, primesIoc, sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hstep : πf (m + 1) - πf m = if (m + 1).Prime then 1 else 0 := by
      simp only [πf, Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
      split_ifs <;> push_cast <;> ring
    change _ = (πf (m + 1) - πf m) * g (m + 1)
    rw [hstep]
    by_cases hcond : (m + 1).Prime <;> simp [hcond, g]
  have hπg_le : ∀ k : ℕ, A ≤ k → πf k * g k ≤ 10 / Real.log (A : ℝ) := by
    intro k hk
    have hpk := primeCounting_upper (show 2 ≤ k by omega)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlk : Real.log (A : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < A by omega)) (by exact_mod_cast hk)
    calc πf k * g k = (Nat.primeCounting k : ℝ) / (k : ℝ) := by simp [πf, g, div_eq_mul_inv]
      _ ≤ (10 * (k : ℝ) / Real.log (k : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right hpk hkpos.le
      _ = 10 / Real.log (k : ℝ) := by field_simp
      _ ≤ 10 / Real.log (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) hlogA hlk
  have hm := abs_le.mp (hm2 A B hA hAB)
  set Δ := Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))
  have hcA_nn : 0 ≤ c A * g A := by positivity
  have hcA_le : c A * g A ≤ β * (10 / Real.log (A : ℝ)) := by
    calc c A * g A ≤ (β * πf A) * g A :=
          mul_le_mul_of_nonneg_right (hup A (mem_Icc.mpr ⟨le_rfl, hAB⟩)) (by positivity)
      _ = β * (πf A * g A) := by ring
      _ ≤ β * (10 / Real.log (A : ℝ)) := mul_le_mul_of_nonneg_left (hπg_le A le_rfl) hβ
  have hcB_le : c B * g B ≤ β * (πf B * g B) := by
    calc c B * g B ≤ (β * πf B) * g B :=
          mul_le_mul_of_nonneg_right (hup B (mem_Icc.mpr ⟨hAB, le_rfl⟩)) (by positivity)
      _ = β * (πf B * g B) := by ring
  refine ⟨?_, fun α hα hlo => ?_⟩
  · have hsum_le : ∑ k ∈ Ico A B, c k * (g k - g (k + 1)) ≤
        β * ∑ k ∈ Ico A B, πf k * (g k - g (k + 1)) := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk' : k ∈ Icc A B := mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩
      calc c k * (g k - g (k + 1)) ≤ (β * πf k) * (g k - g (k + 1)) :=
            mul_le_mul_of_nonneg_right (hup k hk') (hg_diff k hk)
        _ = β * (πf k * (g k - g (k + 1))) := by ring
    have h1 : sN S B - sN S A ≤ β * ((∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)) + πf A * g A) := by
      rw [hc_abel, hπ_abel]; linarith
    have h2 : (∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)) + πf A * g A ≤
        Δ + (C₂ + 12) / Real.log (A : ℝ) := by
      have hπA := hπg_le A le_rfl
      have h10 : C₂ / Real.log (A : ℝ) + 10 / Real.log (A : ℝ) = (C₂ + 10) / Real.log (A : ℝ) := by
        ring
      have h12 : (C₂ + 10) / Real.log (A : ℝ) ≤ (C₂ + 12) / Real.log (A : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hlogA.le
      linarith [hm.2]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hβ)
  · have hsum_ge : α * ∑ k ∈ Ico A B, πf k * (g k - g (k + 1)) ≤
        ∑ k ∈ Ico A B, c k * (g k - g (k + 1)) := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk' : k ∈ Icc A B := mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩
      calc α * (πf k * (g k - g (k + 1))) = (α * πf k) * (g k - g (k + 1)) := by ring
        _ ≤ c k * (g k - g (k + 1)) := mul_le_mul_of_nonneg_right (hlo k hk') (hg_diff k hk)
    have hcB_nn : 0 ≤ c B * g B := by positivity
    have hπA_nn : 0 ≤ πf A * g A := by positivity
    have hπB := hπg_le B hAB
    have h1 : α * ((∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)) - πf B * g B) - c A * g A ≤
        sN S B - sN S A := by
      rw [hc_abel, hπ_abel]; nlinarith
    have h2 : Δ - (C₂ + 12) / Real.log (A : ℝ) ≤
        (∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)) - πf B * g B := by
      have h10 : C₂ / Real.log (A : ℝ) + 10 / Real.log (A : ℝ) = (C₂ + 10) / Real.log (A : ℝ) := by
        ring
      have h12 : (C₂ + 10) / Real.log (A : ℝ) ≤ (C₂ + 12) / Real.log (A : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hlogA.le
      linarith [hm.1]
    have h3 : c A * g A ≤ β * ((C₂ + 12) / Real.log (A : ℝ)) :=
      hcA_le.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) hlogA.le) hβ)
    linarith [mul_le_mul_of_nonneg_left h2 hα]

private lemma countSys_le_self (S : PrimeIndexSys) (M : ℕ) : countSys S M ≤ M :=
  (card_filter_le _ _).trans (by simp)

private lemma sN_apriori_and_FN_lower :
    ∃ C₄ : ℝ, 1 ≤ C₄ ∧ ∀ (S : PrimeIndexSys) (N : ℕ), 3 ≤ N →
      sN S N ≤ Real.log (Real.log (N : ℝ)) + C₄ ∧
      Real.exp (-2 * C₄) / (Real.log (N : ℝ)) ^ 2 ≤ FN S N := by
  obtain ⟨C₃, _, hab⟩ := sN_abel_bounds
  set C₄ := max 1 (2 + |Real.log (Real.log (3 : ℝ))| + C₃ / Real.log (3 : ℝ))
  refine ⟨C₄, le_max_left _ _, fun S N hN => ?_⟩
  have h1 := (hab S 3 N 1 le_rfl hN zero_le_one fun k _ => by
    rw [one_mul]; exact Nat.cast_le.mpr (countSys_le_self S (Nat.primeCounting k))).1
  have hs3 : sN S 3 ≤ 2 := by
    calc sN S 3 ≤ ∑ p ∈ primesUpTo 3, (1 : ℝ) / (p : ℝ) := by
          unfold sN sumR markedUpTo
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
            one_div_nonneg.mpr (Nat.cast_nonneg q)
      _ ≤ 2 := by
          have : primesUpTo 3 = {2, 3} := by decide
          rw [this, sum_pair (by decide)]; norm_num
  have hsN : sN S N ≤ Real.log (Real.log (N : ℝ)) + C₄ := by
    have hC₄ : 2 + |Real.log (Real.log (3 : ℝ))| + C₃ / Real.log (3 : ℝ) ≤ C₄ := le_max_right _ _
    linarith [neg_abs_le (Real.log (Real.log (3 : ℝ)))]
  refine ⟨hsN, ?_⟩
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hF : Real.exp (-2 * sN S N) ≤ FN S N :=
    (prodR_exp_bounds (markedUpTo_prime S N)).1.trans
      (le_mul_of_one_le_right (prodR_pos (markedUpTo_prime S N)).le
        (by linarith [sigR_nonneg S.mult (markedUpTo_prime S N)]))
  calc Real.exp (-2 * C₄) / (Real.log (N : ℝ)) ^ 2
      = Real.exp (-2 * (Real.log (Real.log (N : ℝ)) + C₄)) := by
        have : -2 * (Real.log (Real.log (N : ℝ)) + C₄) =
            -2 * C₄ + (-(2 * Real.log (Real.log (N : ℝ)))) := by ring
        rw [this, Real.exp_add, Real.exp_neg, show 2 * Real.log (Real.log (N : ℝ)) =
          Real.log ((Real.log (N : ℝ)) ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (sq_pos_of_pos hlogN), div_eq_mul_inv]
    _ ≤ Real.exp (-2 * sN S N) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ FN S N := hF

private noncomputable def zReal (N : ℕ) : ℝ :=
  Real.exp (Real.log (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ 2)

private noncomputable def zNat (N : ℕ) : ℕ := ⌊zReal N⌋₊

private lemma exp_ge_pow_div_fact (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ n / (n.factorial : ℝ) ≤ Real.exp u :=
  Real.pow_div_factorial_le_exp u hu n

private lemma exp_ge_sq_half {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ Real.exp u := by
  simpa [Nat.factorial] using exp_ge_pow_div_fact 2 hu

private lemma exp_ge_cube {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  simpa [Nat.factorial] using exp_ge_pow_div_fact 3 hu

private lemma exp_three_ge_twenty : (20 : ℝ) ≤ Real.exp 3 := by
  have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

private lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have h2 : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg 1) h1 2
  have h3 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

private lemma exp_four_le_sixty : Real.exp 4 ≤ 60 := by
  have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have h2 : (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg 1) h1 4
  have h3 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

private lemma primeCounting_le_self (k : ℕ) : Nat.primeCounting k ≤ k := by
  rw [← card_primesUpTo]
  calc (primesUpTo k).card
      ≤ (Icc 1 k).card := card_le_card fun p hp =>
        mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
    _ = k := by simp

private lemma zNat_props :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log (Real.log (N : ℝ))
      3 ≤ zNat N ∧
      (zNat N : ℝ) ≤ zReal N ∧
      zNat N ≤ N ∧
      (zReal N) ^ 2 ≤ (N : ℝ) ∧
      L - 3 * Real.log L ≤ Real.log (Real.log (zNat N : ℝ)) ∧
      Real.log (Real.log (zNat N : ℝ)) ≤ L ∧
      Real.log (zNat N : ℝ) ≤ Real.log (N : ℝ) / L ^ 2 := by
  have hll_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll_top.eventually_ge_atTop 20, eventually_ge_atTop 10] with N hL hN
  dsimp only
  set L := Real.log (Real.log (N : ℝ))
  have hlogL : 1 < Real.log L := by
    have : Real.exp 1 < L := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hL
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) this)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogN_eq : Real.log (N : ℝ) = Real.exp L := (Real.exp_log hlogN).symm
  have hcube : L ^ 3 / 6 ≤ Real.log (N : ℝ) := by rw [hlogN_eq]; exact exp_ge_cube (by linarith)
  have hratio : 3 ≤ Real.log (N : ℝ) / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hzR_ge : (20 : ℝ) ≤ zReal N := by
    have h3 : (20 : ℝ) ≤ Real.exp 3 := exp_three_ge_twenty
    exact h3.trans (Real.exp_le_exp.mpr hratio)
  have hz3 : 3 ≤ zNat N := Nat.le_floor (by norm_num; linarith)
  have hz_le : (zNat N : ℝ) ≤ zReal N := Nat.floor_le (Real.exp_nonneg _)
  have hzR_sq : (zReal N) ^ 2 ≤ (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [zReal, ← Real.exp_nat_mul, ← Real.exp_log hNpos, Real.exp_le_exp]
    have : (2 : ℝ) * (Real.log (N : ℝ) / L ^ 2) ≤ Real.log (N : ℝ) := by
      have hL2 : (0 : ℝ) < L ^ 2 := by positivity
      rw [← mul_div_assoc, div_le_iff₀ hL2]
      have : (2 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hlogN.le]
    simpa using this
  have hzN : zNat N ≤ N := by
    have : (zNat N : ℝ) ≤ (N : ℝ) := by
      calc (zNat N : ℝ) ≤ zReal N := hz_le
        _ ≤ (zReal N) ^ 2 := by nlinarith
        _ ≤ (N : ℝ) := hzR_sq
    exact Nat.cast_le.mp this
  have hlog_z_hi : Real.log (zNat N : ℝ) ≤ Real.log (N : ℝ) / L ^ 2 :=
    (Real.log_le_log (by exact_mod_cast (show 0 < zNat N by omega)) hz_le).trans_eq (Real.log_exp _)
  have hlog_z_lo : (1 / 2) * (Real.log (N : ℝ) / L ^ 2) ≤ Real.log (zNat N : ℝ) := by
    have hz_gt : zReal N / 2 ≤ (zNat N : ℝ) := by
      have := Nat.lt_floor_add_one (zReal N); unfold zNat; linarith
    have hl := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hz_gt
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hll_hi : Real.log (Real.log (zNat N : ℝ)) ≤ L :=
    Real.log_le_log (by linarith) (hlog_z_hi.trans (div_le_self hlogN.le (by nlinarith)))
  have hll_lo : L - 3 * Real.log L ≤ Real.log (Real.log (zNat N : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hlog_z_lo
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_div hlogN.ne' (by positivity), hlogN_eq, Real.log_exp, Real.log_pow] at h1
    push_cast at h1
    have hloghalf : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  exact ⟨hz3, hz_le, hzN, hzR_sq, hll_lo, hll_hi, hlog_z_hi⟩

private lemma goodCount_sieve_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ (S : PrimeIndexSys) (M : ℕ), N ≤ M →
      |(goodCount S.mult M (markedUpTo S (zNat N)) : ℝ) - (M : ℝ) * FN S (zNat N)| ≤
        (2 / Real.log (N : ℝ)) * ((M : ℝ) * FN S (zNat N)) := by
  obtain ⟨C₄, _, hap⟩ := sN_apriori_and_FN_lower
  have hll_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  set hL_thresh : ℝ := max (max 40 C₄) (24 * Real.exp (2 * C₄))
  filter_upwards [zNat_props, hll_top.eventually_ge_atTop hL_thresh, eventually_ge_atTop 10]
    with N hz hL hN S M hNM
  rcases hz with ⟨hz3, hz_le, hzN, _, _, hll_hi, _⟩
  set L := Real.log (Real.log (N : ℝ))
  have hL40 : 40 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLC₄ : C₄ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLexp : 24 * Real.exp (2 * C₄) ≤ L := le_trans (le_max_right _ _) hL
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogN_eq : Real.log (N : ℝ) = Real.exp L := (Real.exp_log hlogN).symm
  set z := zReal N
  have hz2 : 2 ≤ z := le_trans (by exact_mod_cast (show 2 ≤ zNat N by omega)) hz_le
  set k : ℕ := ⌈8 * L⌉₊ + 1
  have hk_lo : 8 * L ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hk_hi : (k : ℝ) ≤ 8 * L + 2 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 8 * L by linarith)).le
    push_cast [k]; linarith
  set R := markedUpTo S (zNat N)
  have hs_le : sumR R ≤ 2 * L := by
    have := (hap S (zNat N) hz3).1; dsimp only [sN] at this; linarith
  have hs0 : 0 ≤ sumR R := sum_nonneg (fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q))
  have hRz : ∀ p ∈ R, (p : ℝ) ≤ z := fun p hp => by
    have : p ≤ zNat N := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    exact (show (p : ℝ) ≤ (zNat N : ℝ) from by exact_mod_cast this).trans hz_le
  have hbrun := goodCount_brun S.mult M k z (markedUpTo_prime S (zNat N)) hz2 hRz (by linarith)
  have hFN_lo : Real.exp (-2 * C₄) / (Real.log (N : ℝ)) ^ 2 ≤ FN S (zNat N) := by
    have hlogz : 0 < Real.log (zNat N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < zNat N by omega))
    have hlogz_le : Real.log (zNat N : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < zNat N by omega)) (by exact_mod_cast hzN)
    exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) (sq_pos_of_pos hlogz)
      (pow_le_pow_left₀ hlogz.le hlogz_le 2)).trans (hap S (zNat N) hz3).2
  set m := 2 * k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsm : sumR R / (m : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ hm_pos]; push_cast [m]; linarith
  have hfac_bd : (sumR R) ^ m / (m.factorial : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ 8 := by
    have h1 : (sumR R) ^ m / (m.factorial : ℝ) =
        (sumR R / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
      rw [div_pow]; field_simp
    have h2 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m
    have h3 : (sumR R / (m : ℝ)) ^ m * (Real.exp 1) ^ m ≤ (3 / 8 : ℝ) ^ m := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity) _ m
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact (mul_le_mul hsm he3 (Real.exp_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have h4 : (3 / 8 : ℝ) ^ m ≤ (Real.exp (-1)) ^ k := by
      calc (3 / 8 : ℝ) ^ m ≤ (3 / 8 : ℝ) ^ (2 * k) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = ((3 / 8 : ℝ) ^ 2) ^ k := by rw [pow_mul]
        _ ≤ (Real.exp (-1)) ^ k := by
            apply pow_le_pow_left₀ (by norm_num) _ k
            rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
            linarith [Real.exp_one_lt_d9]
    have h5 : (Real.exp (-1)) ^ k ≤ 1 / (Real.log (N : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul, hlogN_eq, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr; push_cast; linarith
    exact (h1 ▸ mul_le_mul_of_nonneg_left h2 (by positivity)).trans ((h3.trans h4).trans h5)
  have hterm1 : 2 * (M : ℝ) * (1 + sumR R) * (sumR R) ^ m / (m.factorial : ℝ) ≤
      (1 / Real.log (N : ℝ)) * ((M : ℝ) * FN S (zNat N)) := by
    have hlogN_ge : L ≤ Real.log (N : ℝ) := by
      rw [hlogN_eq]; linarith [Real.add_one_le_exp L]
    have hcoef : 2 * (1 + sumR R) / (Real.log (N : ℝ)) ^ 8 ≤
        (1 / Real.log (N : ℝ)) * (Real.exp (-2 * C₄) / (Real.log (N : ℝ)) ^ 2) := by
      rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [show (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) =
        Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 by ring]
      have hrhs : Real.exp (-2 * C₄) * (Real.log (N : ℝ)) ^ 8 =
          (Real.exp (-2 * C₄) * (Real.log (N : ℝ)) ^ 5) *
          (Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
      rw [hrhs]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h6 : 6 * L * Real.exp (2 * C₄) ≤ (Real.log (N : ℝ)) ^ 5 := by
        calc 6 * L * Real.exp (2 * C₄) = L * (6 * Real.exp (2 * C₄)) := by ring
          _ ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
          _ ≤ (Real.log (N : ℝ)) ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
      calc 2 * (1 + sumR R) ≤ 6 * L := by linarith
        _ = (6 * L * Real.exp (2 * C₄)) * Real.exp (-2 * C₄) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-2 * C₄) * (Real.log (N : ℝ)) ^ 5 := by
            linarith [mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg (-2 * C₄))]
    calc 2 * (M : ℝ) * (1 + sumR R) * (sumR R) ^ m / (m.factorial : ℝ)
        = (M : ℝ) * (2 * (1 + sumR R) * ((sumR R) ^ m / (m.factorial : ℝ))) := by ring
      _ ≤ (M : ℝ) * (2 * (1 + sumR R) / (Real.log (N : ℝ)) ^ 8) := by
          rw [show 2 * (1 + sumR R) / (Real.log (N : ℝ)) ^ 8 =
            2 * (1 + sumR R) * (1 / (Real.log (N : ℝ)) ^ 8) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac_bd (by positivity))
            (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * ((1 / Real.log (N : ℝ)) * FN S (zNat N)) :=
          mul_le_mul_of_nonneg_left
            (hcoef.trans (mul_le_mul_of_nonneg_left hFN_lo (by positivity))) (Nat.cast_nonneg M)
      _ = (1 / Real.log (N : ℝ)) * ((M : ℝ) * FN S (zNat N)) := by ring
  have hterm2 : 3 * z ^ (2 * k + 2) ≤ (1 / Real.log (N : ℝ)) * ((M : ℝ) * FN S (zNat N)) := by
    have hzpow : z ^ (2 * k + 2) ≤ Real.exp ((1 / 2) * Real.log (N : ℝ)) := by
      rw [show z = zReal N from rfl, zReal, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h2k2 : ((2 * k + 2 : ℕ) : ℝ) ≤ (1 / 2) * L ^ 2 := by push_cast; nlinarith
      have hL0 : L ^ 2 ≠ 0 := (show (0 : ℝ) < L ^ 2 by positivity).ne'
      calc ((2 * k + 2 : ℕ) : ℝ) * (Real.log (N : ℝ) / L ^ 2)
          ≤ ((1 / 2) * L ^ 2) * (Real.log (N : ℝ) / L ^ 2) :=
            mul_le_mul_of_nonneg_right h2k2 (by positivity)
        _ = (1 / 2) * Real.log (N : ℝ) := by field_simp
    have hlog3_le : 3 * Real.exp (2 * C₄) * (Real.log (N : ℝ)) ^ 3 ≤
        Real.exp ((1 / 2) * Real.log (N : ℝ)) := by
      have hs5 := exp_ge_pow_div_fact 4 (show 0 ≤ (1 / 2) * Real.log (N : ℝ) by positivity)
      norm_num [Nat.factorial] at hs5
      have h4 : (Real.log (N : ℝ)) ^ 4 ≤ 384 * Real.exp ((1 / 2) * Real.log (N : ℝ)) := by
        linarith
      have hcL : L ^ 3 / 6 ≤ Real.log (N : ℝ) := by rw [hlogN_eq]; exact exp_ge_cube (by linarith)
      have hbig : 3 * 384 * Real.exp (2 * C₄) ≤ Real.log (N : ℝ) := by nlinarith
      have : 384 * (3 * Real.exp (2 * C₄) * (Real.log (N : ℝ)) ^ 3) ≤ (Real.log (N : ℝ)) ^ 4 := by
        calc 384 * (3 * Real.exp (2 * C₄) * (Real.log (N : ℝ)) ^ 3)
            = (3 * 384 * Real.exp (2 * C₄)) * (Real.log (N : ℝ)) ^ 3 := by ring
          _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_right hbig (by positivity)
          _ = (Real.log (N : ℝ)) ^ 4 := by ring
      linarith
    have hN_eq : (N : ℝ) = Real.exp ((1 / 2) * Real.log (N : ℝ)) *
        Real.exp ((1 / 2) * Real.log (N : ℝ)) := by
      rw [← Real.exp_add, show (1 / 2 : ℝ) * Real.log (N : ℝ) + (1 / 2) * Real.log (N : ℝ) =
        Real.log (N : ℝ) by ring, Real.exp_log (by exact_mod_cast (show 0 < N by omega))]
    have h3z : 3 * z ^ (2 * k + 2) ≤
        (1 / Real.log (N : ℝ)) * ((N : ℝ) * (Real.exp (-2 * C₄) / (Real.log (N : ℝ)) ^ 2)) := by
      rw [show (1 / Real.log (N : ℝ)) * ((N : ℝ) * (Real.exp (-2 * C₄) / (Real.log (N : ℝ)) ^ 2)) =
        ((N : ℝ) * Real.exp (-2 * C₄)) / (Real.log (N : ℝ)) ^ 3 by ring,
        le_div_iff₀ (by positivity)]
      have hid : Real.exp (2 * C₄) * Real.exp (-2 * C₄) = 1 := by rw [← Real.exp_add]; simp
      set E := Real.exp ((1 / 2) * Real.log (N : ℝ))
      calc 3 * z ^ (2 * k + 2) * (Real.log (N : ℝ)) ^ 3
          ≤ 3 * E * (Real.log (N : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = E * ((3 * Real.exp (2 * C₄) * (Real.log (N : ℝ)) ^ 3) * Real.exp (-2 * C₄)) := by
            calc 3 * E * (Real.log (N : ℝ)) ^ 3
                = 3 * E * (Real.log (N : ℝ)) ^ 3 * (Real.exp (2 * C₄) * Real.exp (-2 * C₄)) := by
                  rw [hid, mul_one]
              _ = E * ((3 * Real.exp (2 * C₄) * (Real.log (N : ℝ)) ^ 3) * Real.exp (-2 * C₄)) := by
                  ring
        _ ≤ E * (E * Real.exp (-2 * C₄)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlog3_le (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = (N : ℝ) * Real.exp (-2 * C₄) := by rw [hN_eq]; ring
    exact h3z.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (by exact_mod_cast hNM) hFN_lo (by positivity) (Nat.cast_nonneg M)) (by positivity))
  have h2 : (1 / Real.log (N : ℝ)) * ((M : ℝ) * FN S (zNat N)) +
      (1 / Real.log (N : ℝ)) * ((M : ℝ) * FN S (zNat N)) =
      (2 / Real.log (N : ℝ)) * ((M : ℝ) * FN S (zNat N)) := by ring
  exact hbrun.trans (by linarith)

/-! #### Comparison between `countSys S N` and `goodCount S.mult N (markedUpTo S z)` -/

private lemma pf_filter_marked_eq (S : PrimeIndexSys) {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.primeFactors.filter (fun p => S.mem (Nat.primeCounting p) = true) =
      (markedUpTo S N).filter (· ∣ n) := by
  ext p; simp only [mem_filter, Nat.mem_primeFactors, ne_eq, (show n ≠ 0 by omega),
    not_false_eq_true, and_true, markedUpTo, primesUpTo, mem_Icc]
  exact ⟨fun ⟨⟨hp, hd⟩, hS⟩ => ⟨⟨⟨⟨hp.two_le, (Nat.le_of_dvd (by omega) hd).trans hnN⟩, hp⟩, hS⟩, hd⟩,
    fun ⟨⟨⟨_, hp⟩, hS⟩, hd⟩ => ⟨⟨hp, hd⟩, hS⟩⟩

private def goodPred (mult : Bool) (R : Finset ℕ) (n : ℕ) : Prop :=
  if mult then (∑ p ∈ R.filter (· ∣ n), n.factorization p) ≤ 1
  else (R.filter (· ∣ n)).card ≤ 1

private lemma mem_iff_goodPred (S : PrimeIndexSys) {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    S.mem n = true ↔ goodPred S.mult (markedUpTo S N) n := by
  cases hm : S.mult
  · rw [S.spec_false hm n (by omega), pf_filter_marked_eq S hn1 hnN]; simp [goodPred]
  · rw [S.spec_true hm n (by omega), pf_filter_marked_eq S hn1 hnN]; simp [goodPred]

private lemma goodPred_anti_set (mult : Bool) {R₁ R₂ : Finset ℕ} (hsub : R₁ ⊆ R₂) (n : ℕ)
    (h : goodPred mult R₂ n) : goodPred mult R₁ n := by
  have hf : R₁.filter (· ∣ n) ⊆ R₂.filter (· ∣ n) := filter_subset_filter _ hsub
  cases mult
  · simp only [goodPred, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact (card_le_card hf).trans h
  · simp only [goodPred, ↓reduceIte] at h ⊢
    exact (sum_le_sum_of_subset hf).trans h

private lemma goodPred_dvd (mult : Bool) (R : Finset ℕ) {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n)
    (h : goodPred mult R n) : goodPred mult R m := by
  have hf : R.filter (· ∣ m) ⊆ R.filter (· ∣ n) := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans hd⟩
  cases mult
  · simp only [goodPred, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact (card_le_card hf).trans h
  · simp only [goodPred, ↓reduceIte] at h ⊢
    calc ∑ p ∈ R.filter (· ∣ m), m.factorization p
        ≤ ∑ p ∈ R.filter (· ∣ m), n.factorization p :=
          sum_le_sum fun p _ => (Nat.factorization_le_iff_dvd (by
            rintro rfl; exact hn (zero_dvd_iff.mp hd)) hn).mpr hd p
      _ ≤ ∑ p ∈ R.filter (· ∣ n), n.factorization p := sum_le_sum_of_subset hf
      _ ≤ 1 := h

private lemma countSys_le_goodCount (S : PrimeIndexSys) (N z : ℕ) :
    countSys S N ≤ goodCount S.mult N (markedUpTo S z) := by
  classical
  have hsub : (Icc 1 N).filter (fun n => S.mem n = true) ⊆
      (Icc 1 N).filter (fun n => goodPred S.mult (markedUpTo S z) n) := by
    intro n hn; simp only [mem_filter, mem_Icc] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hg := (mem_iff_goodPred S hn.1.1 (hn.1.2.trans (Nat.le_max_left N z))).mp hn.2
    exact goodPred_anti_set S.mult (fun p hp => by
      simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans (Nat.le_max_right N z)⟩, hp.1.2⟩, hp.2⟩) n hg
  have hgc : goodCount S.mult N (markedUpTo S z) =
      ((Icc 1 N).filter (fun n => goodPred S.mult (markedUpTo S z) n)).card := by
    cases hm : S.mult
    · change ((Icc 1 N).filter _).card = _; apply congrArg Finset.card; ext n; simp [goodPred]
    · change ((Icc 1 N).filter _).card = _; apply congrArg Finset.card; ext n; simp [goodPred]
  rw [countSys, hgc]; exact card_le_card hsub

private lemma bad_exists_marked_dvd (S : PrimeIndexSys) {N z n : ℕ} (hzN : z ≤ N)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hg : goodPred S.mult (markedUpTo S z) n) (hbad : S.mem n = false) :
    ∃ p ∈ markedIoc S z N, p ∣ n := by
  by_contra hno
  push Not at hno
  have heq : (markedUpTo S N).filter (· ∣ n) = (markedUpTo S z).filter (· ∣ n) := by
    ext p; simp only [mem_filter, markedUpTo, primesUpTo, mem_Icc]
    refine ⟨fun ⟨⟨⟨⟨h1, h2⟩, hp⟩, hS⟩, hd⟩ => ?_,
      fun ⟨⟨⟨⟨h1, h2⟩, hp⟩, hS⟩, hd⟩ => ⟨⟨⟨⟨h1, h2.trans hzN⟩, hp⟩, hS⟩, hd⟩⟩
    have hpz : p ≤ z := by
      by_contra hgt
      exact hno p (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h2⟩, hp⟩, hS⟩) hd
    exact ⟨⟨⟨⟨h1, hpz⟩, hp⟩, hS⟩, hd⟩
  have hgN : goodPred S.mult (markedUpTo S N) n := by
    cases hm : S.mult <;> (simp only [goodPred, hm] at hg ⊢; rwa [heq])
  have := (mem_iff_goodPred S hn1 hnN).mpr hgN
  simp [hbad] at this

private lemma goodCount_sub_countSys_crude (S : PrimeIndexSys) {N z : ℕ} (hzN : z ≤ N) :
    (goodCount S.mult N (markedUpTo S z) : ℝ) - (countSys S N : ℝ) ≤
      (N : ℝ) * (sN S N - sN S z) := by
  classical
  set G := (Icc 1 N).filter (fun n => goodPred S.mult (markedUpTo S z) n)
  set A := (Icc 1 N).filter (fun n => S.mem n = true)
  have hAG : A ⊆ G := fun n hn => by
    simp only [A, G, mem_filter, mem_Icc] at hn ⊢
    exact ⟨hn.1, goodPred_anti_set S.mult (fun p hp => by
      simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hzN⟩, hp.1.2⟩, hp.2⟩) n
      ((mem_iff_goodPred S hn.1.1 hn.1.2).mp hn.2)⟩
  have hsub : G \ A ⊆ (markedIoc S z N).biUnion (fun p => (Icc 1 N).filter (fun n => p ∣ n)) := by
    intro n hn; simp only [Finset.mem_sdiff, G, A, mem_filter, mem_Icc, mem_biUnion] at hn ⊢
    have hbad : S.mem n = false := by
      cases h : S.mem n with
      | false => rfl
      | true => exact absurd ⟨hn.1.1, h⟩ hn.2
    obtain ⟨p, hp, hd⟩ := bad_exists_marked_dvd S hzN hn.1.1.1 hn.1.1.2 hn.1.2 hbad
    exact ⟨p, hp, hn.1.1, hd⟩
  have hcard_mul : ∀ p : ℕ, 0 < p → ((Icc 1 N).filter (fun n => p ∣ n)).card ≤ N / p := by
    intro p hp
    calc ((Icc 1 N).filter (fun n => p ∣ n)).card ≤ (Icc 1 (N / p)).card := by
          refine card_le_card_of_injOn (fun n => n / p) ?_ ?_
          · intro n hn; simp only [mem_coe, mem_filter, mem_Icc] at hn ⊢
            obtain ⟨q, rfl⟩ := hn.2
            have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hn
            rw [Nat.mul_div_cancel_left q hp]
            exact ⟨hq, (Nat.le_div_iff_mul_le hp).mpr (by linarith [hn.1.2])⟩
          · intro n₁ h₁ n₂ h₂ he
            have hd1 : p ∣ n₁ := (mem_filter.mp (mem_coe.mp h₁)).2
            have hd2 : p ∣ n₂ := (mem_filter.mp (mem_coe.mp h₂)).2
            have he' : n₁ / p = n₂ / p := he
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, he']
      _ = N / p := by simp
  have hnat : (G \ A).card ≤ ∑ p ∈ markedIoc S z N, N / p :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun p hp =>
      hcard_mul p (mem_filter.mp (mem_filter.mp hp).1).2.pos))
  have hgc : goodCount S.mult N (markedUpTo S z) = G.card := by
    cases hm : S.mult
    · change ((Icc 1 N).filter _).card = _; apply congrArg Finset.card; ext n; simp [G, goodPred, hm]
    · change ((Icc 1 N).filter _).card = _; apply congrArg Finset.card; ext n; simp [G, goodPred, hm]
  have hdiff : (goodCount S.mult N (markedUpTo S z) : ℝ) - (countSys S N : ℝ) = ((G \ A).card : ℝ) := by
    rw [hgc, countSys, card_sdiff_of_subset hAG, Nat.cast_sub (card_le_card hAG)]
  rw [hdiff, sN_sub S hzN, mul_sum]
  exact (show ((G \ A).card : ℝ) ≤ ∑ p ∈ markedIoc S z N, ((N / p : ℕ) : ℝ) from
    by exact_mod_cast hnat).trans (sum_le_sum fun p _ => by
      rw [mul_one_div]; exact Nat.cast_div_le)

private lemma goodCount_sub_countSys_refined (S : PrimeIndexSys) {N z w : ℕ}
    (hwz : w ≤ z) (hz1 : 1 ≤ z) (hzN : z ≤ N) :
    (goodCount S.mult N (markedUpTo S z) : ℝ) - (countSys S N : ℝ) ≤
      (∑ p ∈ (markedIoc S z N).filter (fun p => p ≤ N / z),
        (goodCount S.mult (N / p) (markedUpTo S w) : ℝ)) +
      (∑ m ∈ Icc 1 z, (countSys S (Nat.primeCounting (N / m)) : ℝ)) := by
  classical
  set G := (Icc 1 N).filter (fun n => goodPred S.mult (markedUpTo S z) n)
  set A := (Icc 1 N).filter (fun n => S.mem n = true)
  have hAG : A ⊆ G := fun n hn => by
    simp only [A, G, mem_filter, mem_Icc] at hn ⊢
    exact ⟨hn.1, goodPred_anti_set S.mult (fun p hp => by
      simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hzN⟩, hp.1.2⟩, hp.2⟩) n
      ((mem_iff_goodPred S hn.1.1 hn.1.2).mp hn.2)⟩
  set P1 := (markedIoc S z N).filter (fun p => p ≤ N / z)
  set B1 := P1.biUnion (fun p =>
    (Icc 1 N).filter (fun n => p ∣ n ∧ goodPred S.mult (markedUpTo S w) (n / p)))
  set B2 := (Icc 1 z).biUnion (fun m => (markedUpTo S (N / m)).image (fun p => m * p))
  have hsub : G \ A ⊆ B1 ∪ B2 := by
    intro n hn; simp only [Finset.mem_sdiff, G, A, mem_filter, mem_Icc] at hn
    have hbad : S.mem n = false := by
      cases h : S.mem n with
      | false => rfl
      | true => exact absurd ⟨hn.1.1, h⟩ hn.2
    obtain ⟨p, hp, hd⟩ := bad_exists_marked_dvd S hzN hn.1.1.1 hn.1.1.2 hn.1.2 hbad
    have hpp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
    by_cases hp1 : p ≤ N / z
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hp1⟩,
        mem_filter.mpr ⟨mem_Icc.mpr hn.1.1, hd, ?_⟩⟩
      refine goodPred_anti_set S.mult (fun q hq => ?_) (n / p)
        (goodPred_dvd S.mult (markedUpTo S z) (by omega) (Nat.div_dvd_of_dvd hd) hn.1.2)
      simp only [markedUpTo, primesUpTo, mem_filter, mem_Icc] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.1.2.trans hwz⟩, hq.1.2⟩, hq.2⟩
    · apply mem_union_right
      set m := n / p
      have hpm : m * p = n := Nat.div_mul_cancel hd
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hpm; omega
      have hmz : m ≤ z := by
        have hgt : N < p * z := by
          have h1 : N / z + 1 ≤ p := by omega
          have h2 := Nat.div_add_mod N z
          have h3 := Nat.mod_lt N hz1
          nlinarith
        exact (Nat.lt_of_mul_lt_mul_right (show m * p < z * p by linarith)).le
      have hpNm : p ≤ N / m := (Nat.le_div_iff_mul_le hm1).mpr (by linarith [hn.1.1.2])
      have hp_mk : p ∈ markedUpTo S (N / m) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le, hpNm⟩, hpp⟩, (mem_filter.mp hp).2⟩
      exact mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmz⟩, mem_image.mpr ⟨p, hp_mk, hpm⟩⟩
  have hB1 : B1.card ≤ ∑ p ∈ P1, goodCount S.mult (N / p) (markedUpTo S w) := by
    refine card_biUnion_le.trans (sum_le_sum fun p _ => ?_)
    have hgc : goodCount S.mult (N / p) (markedUpTo S w) =
        ((Icc 1 (N / p)).filter (fun m => goodPred S.mult (markedUpTo S w) m)).card := by
      cases hm : S.mult
      · dsimp only [goodCount]; apply congrArg Finset.card; ext n; simp [goodPred]
      · dsimp only [goodCount]; apply congrArg Finset.card; ext n; simp [goodPred]
    rw [hgc]
    refine card_le_card_of_injOn (fun n => n / p) ?_ ?_
    · intro n hn; simp only [mem_coe, mem_filter, mem_Icc] at hn ⊢
      have hpm := Nat.div_mul_cancel hn.2.1
      have hm1 : 1 ≤ n / p := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hpm; omega
      exact ⟨⟨hm1, Nat.div_le_div_right hn.1.2⟩, hn.2.2⟩
    · intro n₁ h₁ n₂ h₂ he
      have hd1 : p ∣ n₁ := (mem_filter.mp (mem_coe.mp h₁)).2.1
      have hd2 : p ∣ n₂ := (mem_filter.mp (mem_coe.mp h₂)).2.1
      have he' : n₁ / p = n₂ / p := he
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, he']
  have hB2 : B2.card ≤ ∑ m ∈ Icc 1 z, countSys S (Nat.primeCounting (N / m)) :=
    card_biUnion_le.trans (sum_le_sum fun m _ => by rw [← card_markedUpTo]; exact card_image_le)
  have hgc : goodCount S.mult N (markedUpTo S z) = G.card := by
    cases hm : S.mult
    · change ((Icc 1 N).filter _).card = _; apply congrArg Finset.card; ext n; simp [G, goodPred, hm]
    · change ((Icc 1 N).filter _).card = _; apply congrArg Finset.card; ext n; simp [G, goodPred, hm]
  have hdiff : (goodCount S.mult N (markedUpTo S z) : ℝ) - (countSys S N : ℝ) = ((G \ A).card : ℝ) := by
    rw [hgc, countSys, card_sdiff_of_subset hAG, Nat.cast_sub (card_le_card hAG)]
  have hnat : (G \ A).card ≤ (∑ p ∈ P1, goodCount S.mult (N / p) (markedUpTo S w)) +
      (∑ m ∈ Icc 1 z, countSys S (Nat.primeCounting (N / m))) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add hB1 hB2))
  rw [hdiff]; exact_mod_cast hnat

/-! #### Unconditional decay `FN S N ≤ 1 / √(log log N)` via jump/density dichotomy -/

private lemma primeCounting_ge_sqrt :
    ∀ᶠ k : ℕ in atTop, Real.sqrt (k : ℝ) ≤ (Nat.primeCounting k : ℝ) := by
  have hlog_top : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 16, hlog_top.eventually_ge_atTop (32 / Real.log 2)]
    with k hk hlk
  have hlow := primeCounting_lower (by omega : 4 ≤ k)
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlog_sq : Real.log (k : ℝ) ≤ (Real.log 2 / 4) * Real.sqrt (k : ℝ) := by
    have hs := exp_ge_sq_half (show 0 ≤ (1 / 2) * Real.log (k : ℝ) by positivity)
    have hexp : Real.exp ((1 / 2) * Real.log (k : ℝ)) = Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]; congr 1; ring
    rw [hexp] at hs
    have h1 : (Real.log (k : ℝ)) ^ 2 / 8 ≤ Real.sqrt (k : ℝ) := by linarith
    have h2 : 32 * Real.log (k : ℝ) ≤ Real.log 2 * (Real.log (k : ℝ)) ^ 2 := by
      have : 32 ≤ Real.log 2 * Real.log (k : ℝ) := by
        rwa [div_le_iff₀ hlog2, mul_comm] at hlk
      have hm := mul_le_mul_of_nonneg_right this hlogk.le
      linarith [show Real.log 2 * Real.log (k : ℝ) * Real.log (k : ℝ) =
        Real.log 2 * (Real.log (k : ℝ)) ^ 2 by ring]
    have h3 : Real.log 2 * ((Real.log (k : ℝ)) ^ 2 / 8) ≤ Real.log 2 * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_left h1 hlog2.le
    linarith
  have hk_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg k)
  refine le_trans ?_ hlow
  rw [le_div_iff₀ hlogk]
  calc Real.sqrt (k : ℝ) * Real.log (k : ℝ)
      ≤ Real.sqrt (k : ℝ) * ((Real.log 2 / 4) * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_sq hsq_pos.le
    _ = (k : ℝ) * (Real.log 2 / 4) := by
        calc Real.sqrt (k : ℝ) * ((Real.log 2 / 4) * Real.sqrt (k : ℝ))
            = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (Real.log 2 / 4) := by ring
          _ = (k : ℝ) * (Real.log 2 / 4) := by rw [hk_sq]

private noncomputable def uExp (t : ℝ) : ℕ := ⌊Real.exp (Real.exp t)⌋₊

private lemma uExp_mono : Monotone uExp := fun _ _ h =>
  Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h))

private lemma exp_exp_floor_loglog {t : ℝ} (ht : 4 ≤ t) :
    3 ≤ uExp t ∧ t - 1 / 8 ≤ Real.log (Real.log (uExp t : ℝ)) ∧
      Real.log (Real.log (uExp t : ℝ)) ≤ t ∧
      (1 / 2) * Real.exp t ≤ Real.log (uExp t : ℝ) := by
  unfold uExp
  set E := Real.exp t
  have hE : 20 ≤ E := exp_three_ge_twenty.trans (Real.exp_le_exp.mpr (by linarith))
  have heE : 20 ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
  set U := ⌊Real.exp E⌋₊
  have hU3 : 3 ≤ U := Nat.le_floor (by norm_num; linarith)
  have hU_hi : (U : ℝ) ≤ Real.exp E := Nat.floor_le (Real.exp_nonneg E)
  have hU_lo : Real.exp E / 2 ≤ (U : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp E); linarith
  have hlog_hi : Real.log (U : ℝ) ≤ E :=
    (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hU_hi).trans_eq (Real.log_exp E)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog_lo : E - 1 ≤ Real.log (U : ℝ) := by
    have h := Real.log_le_log (by positivity) hU_lo
    rw [Real.log_div (Real.exp_pos E).ne' (by norm_num), Real.log_exp] at h
    linarith
  have hlog_lo' : Real.exp (-1 / 8) * E ≤ Real.log (U : ℝ) := by
    have : Real.exp (-1 / 8) ≤ 1 - 1 / 16 := by
      have h := Real.add_one_le_exp (1 / 8 : ℝ)
      have hpos := Real.exp_pos (1 / 8 : ℝ)
      have hm : Real.exp (-1 / 8) * (1 + 1 / 8) ≤ 1 := by
        calc Real.exp (-1 / 8) * (1 + 1 / 8) ≤ Real.exp (-1 / 8) * Real.exp (1 / 8) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    have : Real.exp (-1 / 8) * E ≤ (1 - 1 / 16) * E :=
      mul_le_mul_of_nonneg_right this (by linarith)
    linarith
  have hll_lo : t - 1 / 8 ≤ Real.log (Real.log (U : ℝ)) := by
    have h := Real.log_le_log (by positivity) hlog_lo'
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp, Real.log_exp] at h
    linarith
  have hll_hi : Real.log (Real.log (U : ℝ)) ≤ t :=
    (Real.log_le_log (by linarith) hlog_hi).trans_eq (Real.log_exp t)
  exact ⟨hU3, hll_lo, hll_hi, by linarith⟩

private lemma FN_le_two_exp_neg_half (S : PrimeIndexSys) (N : ℕ) :
    FN S N ≤ 2 * Real.exp (-(sN S N / 2)) := by
  have hpr := markedUpTo_prime S N
  have h1 : FN S N ≤ Real.exp (-sN S N) * (2 + sN S N) := by
    calc FN S N = prodR (markedUpTo S N) * (1 + sigN S N) := rfl
      _ ≤ Real.exp (-sN S N) * (1 + (sN S N + 1)) :=
          mul_le_mul (prodR_exp_bounds hpr).2
            (by have hle : sigN S N ≤ sN S N + 1 := sigR_le_sumR_add_one S.mult hpr; linarith)
            (by have hnn : 0 ≤ sigN S N := sigR_nonneg S.mult hpr; linarith) (Real.exp_nonneg _)
      _ = Real.exp (-sN S N) * (2 + sN S N) := by ring
  have h2 : 2 + sN S N ≤ 2 * Real.exp (sN S N / 2) := by
    linarith [Real.add_one_le_exp (sN S N / 2)]
  calc FN S N ≤ Real.exp (-sN S N) * (2 * Real.exp (sN S N / 2)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
    _ = 2 * Real.exp (-(sN S N / 2)) := by
        rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma jump_count_lower {K : ℕ} {f : ℕ → ℝ} {Fmax ε₀ h : ℝ}
    (hK1 : 1 ≤ K) (_hε₀ : 0 < ε₀) (hh : 8 ≤ h)
    (hf0 : ∀ j : ℕ, 0 ≤ f j) (hf_mono : ∀ i j : ℕ, i ≤ j → f i ≤ f j)
    (hf_max : ∀ j : ℕ, j ≤ K + 1 → f j ≤ Fmax)
    (hnonjump : ∀ j ∈ Icc 1 K, f (j + 1) - f (j - 1) < ε₀ / 4 →
      ε₀ * h / 16 ≤ f (j + 1) - f j) :
    ε₀ * ((K : ℝ) * h) / 16 ≤ h * Fmax := by
  classical
  have hFmax_nn : 0 ≤ Fmax := (hf0 0).trans (hf_max 0 (by omega))
  have htele1 : ∑ j ∈ Icc 1 K, (f (j + 1) - f j) ≤ Fmax := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_sub f (by omega)]
    linarith [hf0 1, hf_max (K + 1) le_rfl]
  have htele0 : ∑ j ∈ Icc 1 K, (f j - f (j - 1)) ≤ Fmax := by
    have hre : ∑ j ∈ Icc 1 K, (f j - f (j - 1)) = ∑ i ∈ Ico 0 K, (f (i + 1) - f i) := by
      refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc, mem_Ico] at hj ⊢; omega
      · intro j₁ h₁ j₂ h₂ _; simp only [mem_Icc] at h₁ h₂; omega
      · intro i hi; simp only [mem_Ico] at hi
        exact ⟨i + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [show j - 1 + 1 = j by have := (mem_Icc.mp hj).1; omega]
    rw [hre, sum_Ico_sub f (Nat.zero_le K)]
    linarith [hf0 0, hf_max K (by omega)]
  set J := (Icc 1 K).filter (fun j => ε₀ / 4 ≤ f (j + 1) - f (j - 1))
  set J' := (Icc 1 K).filter (fun j => ¬ (ε₀ / 4 ≤ f (j + 1) - f (j - 1)))
  have hJ : (J.card : ℝ) * (ε₀ / 4) ≤ 2 * Fmax := by
    calc (J.card : ℝ) * (ε₀ / 4) = ∑ _j ∈ J, (ε₀ / 4) := by simp
      _ ≤ ∑ j ∈ J, (f (j + 1) - f (j - 1)) := sum_le_sum fun j hj => (mem_filter.mp hj).2
      _ ≤ ∑ j ∈ Icc 1 K, (f (j + 1) - f (j - 1)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
            sub_nonneg.mpr (hf_mono _ _ (by omega))
      _ = (∑ j ∈ Icc 1 K, (f (j + 1) - f j)) + (∑ j ∈ Icc 1 K, (f j - f (j - 1))) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * Fmax := by linarith
  have hJ' : (J'.card : ℝ) * (ε₀ * h / 16) ≤ Fmax := by
    calc (J'.card : ℝ) * (ε₀ * h / 16) = ∑ _j ∈ J', (ε₀ * h / 16) := by simp
      _ ≤ ∑ j ∈ J', (f (j + 1) - f j) := sum_le_sum fun j hj =>
          hnonjump j (mem_filter.mp hj).1 (lt_of_not_ge (mem_filter.mp hj).2)
      _ ≤ ∑ j ∈ Icc 1 K, (f (j + 1) - f j) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
            sub_nonneg.mpr (hf_mono _ _ (by omega))
      _ ≤ Fmax := htele1
  have hK : (J.card : ℝ) + (J'.card : ℝ) = (K : ℝ) := by
    have hcard := Finset.card_filter_add_card_filter_not
      (p := fun j => ε₀ / 4 ≤ f (j + 1) - f (j - 1)) (s := Icc 1 K)
    rw [show (Icc 1 K).card = K by simp] at hcard
    exact_mod_cast hcard
  have hJm : (J.card : ℝ) * (ε₀ * h / 16) ≤ (h / 2) * Fmax := by
    have := mul_le_mul_of_nonneg_right hJ (show 0 ≤ h / 4 by linarith)
    linarith [show (J.card : ℝ) * (ε₀ / 4) * (h / 4) = (J.card : ℝ) * (ε₀ * h / 16) by ring,
      show 2 * Fmax * (h / 4) = (h / 2) * Fmax by ring]
  calc ε₀ * ((K : ℝ) * h) / 16
      = (J.card : ℝ) * (ε₀ * h / 16) + (J'.card : ℝ) * (ε₀ * h / 16) := by rw [← hK]; ring
    _ ≤ (h / 2) * Fmax + Fmax := add_le_add hJm hJ'
    _ ≤ h * Fmax := by nlinarith

private lemma decay_err_aux {C₃ T tj luj : ℝ} (hC₃ : 1 ≤ C₃) (hT : 400 ≤ T)
    (hCT : 64 * C₃ ≤ T) (htj : T / 2 ≤ tj) (hluj : (1 / 2) * Real.exp tj ≤ luj) :
    C₃ / luj ≤ (1 / Real.sqrt T) / 16 := by
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hlpos : 0 < luj := lt_of_lt_of_le (by positivity) hluj
  rw [div_le_iff₀ hlpos]
  have hEt : T ^ 3 / 48 ≤ Real.exp tj := by
    have h1 := exp_ge_cube (show 0 ≤ tj by linarith)
    have h2 : (T / 2) ^ 3 ≤ tj ^ 3 := pow_le_pow_left₀ (by linarith) htj 3
    linarith
  have hsq_le : Real.sqrt T ≤ T := by
    have h1 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by linarith)
    nlinarith
  have h1 : 32 * C₃ * Real.sqrt T ≤ Real.exp tj := by
    have hb : (32 * C₃) * Real.sqrt T ≤ (T / 2) * T :=
      mul_le_mul (by linarith) hsq_le hsqT.le (by linarith)
    have hd : 48 * ((T / 2) * T) ≤ T ^ 3 := by
      calc 48 * ((T / 2) * T) = 24 * T ^ 2 := by ring
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg T)
        _ = T ^ 3 := by ring
    linarith
  have h2 : C₃ ≤ (1 / Real.sqrt T / 16) * ((1 / 2) * Real.exp tj) := by
    rw [show (1 / Real.sqrt T / 16) * ((1 / 2) * Real.exp tj) =
      Real.exp tj / (32 * Real.sqrt T) by ring, le_div_iff₀ (by positivity)]
    linarith
  have _ := hC₃
  exact h2.trans (mul_le_mul_of_nonneg_left hluj (by positivity))

private lemma decay_finish_contra (S : PrimeIndexSys) {N K : ℕ} {T ε₀ h : ℝ}
    (hT : 400 ≤ T) (hsqT : 2048 ≤ Real.sqrt T) (hε₀ : ε₀ = 1 / Real.sqrt T)
    (hh : h = 4 * Real.log T) (hlogT : 4 ≤ Real.log T)
    (hlogT_sq : 8 * (Real.log T) ^ 2 ≤ Real.sqrt T / 128)
    (hK1 : 1 ≤ K) (hKh_lo : T / 8 ≤ (K : ℝ) * h) (hgt : ε₀ < FN S N)
    {u : ℕ → ℕ} (hu_mono : ∀ i j : ℕ, i ≤ j → u i ≤ u j)
    (hu_le_N : ∀ j : ℕ, j ≤ K + 1 → u j ≤ N)
    (hnonjump : ∀ j ∈ Icc 1 K, sN S (u (j + 1)) - sN S (u (j - 1)) < ε₀ / 4 →
      ε₀ * h / 16 ≤ sN S (u (j + 1)) - sN S (u j)) : False := by
  have hsqTp : 0 < Real.sqrt T := by linarith
  have hε₀p : 0 < ε₀ := by rw [hε₀]; positivity
  have hKh : ε₀ * ((K : ℝ) * h) / 16 ≤ h * sN S N :=
    jump_count_lower (f := fun j => sN S (u j)) hK1 hε₀p (by linarith)
      (fun _ => by unfold sN sumR; exact sum_nonneg fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q))
      (fun i j hij => by
        have := sN_sub S (hu_mono i j hij)
        have hnn : (0 : ℝ) ≤ ∑ q ∈ markedIoc S (u i) (u j), 1 / (q : ℝ) :=
          sum_nonneg fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q)
        linarith)
      (fun j hj => by
        have := sN_sub S (hu_le_N j hj)
        have hnn : (0 : ℝ) ≤ ∑ q ∈ markedIoc S (u j) N, 1 / (q : ℝ) :=
          sum_nonneg fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q)
        linarith)
      hnonjump
  have htot : ε₀ * (T / 8) / 16 ≤ h * sN S N :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKh_lo hε₀p.le) (by norm_num)).trans hKh
  have hεT : ε₀ * T = Real.sqrt T := by
    rw [hε₀, one_div_mul_eq_div, div_eq_iff hsqTp.ne']
    exact (Real.mul_self_sqrt (by linarith)).symm
  have h1 : Real.sqrt T / 128 ≤ 4 * Real.log T * sN S N := by
    rw [show ε₀ * (T / 8) / 16 = (ε₀ * T) / 128 by ring, hεT, hh] at htot; exact htot
  have hsN_big : 2 * Real.log T ≤ sN S N := by nlinarith
  have hF_ub : FN S N ≤ 2 / T := by
    calc FN S N ≤ 2 * Real.exp (-(sN S N / 2)) := FN_le_two_exp_neg_half S N
      _ ≤ 2 * Real.exp (-Real.log T) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = 2 / T := by rw [Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv]
  have hlt : 2 / T < ε₀ := by
    rw [hε₀, div_lt_div_iff₀ (by linarith) hsqTp]
    have hmul : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt (by linarith)).symm
    nlinarith
  linarith

private lemma FN_decay (S : PrimeIndexSys) :
    ∀ᶠ N : ℕ in atTop, FN S N ≤ 1 / Real.sqrt (Real.log (Real.log (N : ℝ))) := by
  obtain ⟨C₃, hC₃, hab⟩ := sN_abel_bounds
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp zNat_props
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp goodCount_sieve_uniform
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp primeCounting_ge_sqrt
  set M₀ : ℕ := max (max (max M₁ M₂) M₃) 20
  have hll_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  set T₀ : ℝ := max (max (Real.exp 60) (4 * Real.log ((M₀ : ℝ) + 1) + 20))
    (64 * C₃ + (2048 : ℝ) ^ 2)
  filter_upwards [hll_top.eventually_ge_atTop T₀, eventually_ge_atTop 20] with N hT hN
  set T := Real.log (Real.log (N : ℝ))
  have hTe60 : Real.exp 60 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTM₀ : 4 * Real.log ((M₀ : ℝ) + 1) + 20 ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTbig : 64 * C₃ + (2048 : ℝ) ^ 2 ≤ T := le_trans (le_max_right _ _) hT
  have hT400 : 400 ≤ T := by linarith
  by_contra hgt
  push Not at hgt
  set ε₀ : ℝ := 1 / Real.sqrt T
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hsqT_ge : 2048 ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hε₀_pos : 0 < ε₀ := by positivity
  have hl60 : 60 ≤ Real.log T :=
    (Real.log_exp 60).symm.trans_le (Real.log_le_log (Real.exp_pos 60) hTe60)
  have hlogT : 4 ≤ Real.log T := by linarith
  have hlogT_sq : 8 * (Real.log T) ^ 2 ≤ Real.sqrt T / 128 := by
    set w := (1 / 2) * Real.log T
    have hw30 : 30 ≤ w := by simp only [w]; linarith
    have hs := exp_ge_pow_div_fact 7 (show 0 ≤ w by linarith)
    norm_num [Nat.factorial] at hs
    have hexp : Real.exp w = Real.sqrt T := by
      simp only [w]; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; congr 1; ring
    have hw7 : w ^ 7 / 5040 ≤ Real.sqrt T := hexp ▸ hs
    have hw5 : (4096 * 5040 : ℝ) ≤ w ^ 5 := by
      have : (30 : ℝ) ^ 5 ≤ w ^ 5 := pow_le_pow_left₀ (by norm_num) hw30 5; linarith
    have hmul : 4096 * 5040 * w ^ 2 ≤ w ^ 7 := by
      calc 4096 * 5040 * w ^ 2 ≤ w ^ 5 * w ^ 2 := mul_le_mul_of_nonneg_right hw5 (sq_nonneg w)
        _ = w ^ 7 := by ring
    have hlw : (Real.log T) ^ 2 = 4 * w ^ 2 := by simp only [w]; ring
    linarith
  set h : ℝ := 4 * Real.log T
  have hh_pos : 0 < h := by linarith
  have hh_le : h ≤ T / 16 := by
    have : Real.log T ≤ Real.sqrt T := by nlinarith
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ T by linarith)]
  set K : ℕ := ⌊T / (4 * h)⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one, one_le_div (by positivity)]; linarith)
  have hKh_hi : (K : ℝ) * h ≤ T / 4 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh_pos.le).trans_eq (by field_simp)
  have hKh_lo : T / 8 ≤ (K : ℝ) * h := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (T / (4 * h))).le hh_pos.le
    have h2 : T / (4 * h) * h = T / 4 := by field_simp
    linarith
  set t : ℕ → ℝ := fun j => T / 2 + (j : ℝ) * h
  let u : ℕ → ℕ := fun j => uExp (t j)
  have ht_range : ∀ j : ℕ, j ≤ K + 1 → T / 2 ≤ t j ∧ t j ≤ T := fun j hj => by
    refine ⟨by simp only [t]; linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le], ?_⟩
    have hjh : (j : ℝ) * h ≤ ((K : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh_pos.le
    simp only [t]; linarith
  have hu_mono : ∀ i j : ℕ, i ≤ j → u i ≤ u j := fun i j hij =>
    uExp_mono (by
      have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh_pos.le
      dsimp only [t]; linarith)
  have hu_le_N : ∀ j : ℕ, j ≤ K + 1 → u j ≤ N := fun j hj => by
    have heq : Real.exp (Real.exp T) = (N : ℝ) := by
      simp only [T]
      rw [Real.exp_log (Real.log_pos (Nat.one_lt_cast.mpr (by omega))),
        Real.exp_log (Nat.cast_pos.mpr (by omega))]
    exact Nat.floor_le_of_le (heq ▸ Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht_range j hj).2))
  have hu0_big : M₀ ^ 2 + 100 ≤ u 0 := by
    have h1 : 2 * Real.log ((M₀ : ℝ) + 1) + 10 ≤ Real.exp (t 0) := by
      have : t 0 = T / 2 := by simp [t]
      rw [this]; linarith [Real.add_one_le_exp (T / 2)]
    have h2 : ((M₀ : ℝ) + 1) ^ 2 * Real.exp 10 ≤ Real.exp (Real.exp (t 0)) := by
      have heq : ((M₀ : ℝ) + 1) ^ 2 * Real.exp 10 =
          Real.exp (2 * Real.log ((M₀ : ℝ) + 1) + 10) := by
        rw [Real.exp_add, show 2 * Real.log ((M₀ : ℝ) + 1) =
          Real.log (((M₀ : ℝ) + 1) ^ 2) by rw [Real.log_pow]; ring, Real.exp_log (by positivity)]
      rw [heq]; exact Real.exp_le_exp.mpr h1
    have he10 : (100 : ℝ) ≤ Real.exp 10 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
      have : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hM0_nn : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
    have ha : (M₀ : ℝ) ^ 2 + 100 ≤ ((M₀ : ℝ) + 1) ^ 2 * 100 := by nlinarith
    have hb : ((M₀ : ℝ) + 1) ^ 2 * 100 ≤ ((M₀ : ℝ) + 1) ^ 2 * Real.exp 10 :=
      mul_le_mul_of_nonneg_left he10 (sq_nonneg _)
    exact Nat.le_floor (by push_cast; linarith)
  have hnonjump : ∀ j ∈ Icc 1 K, sN S (u (j + 1)) - sN S (u (j - 1)) < ε₀ / 4 →
      ε₀ * h / 16 ≤ sN S (u (j + 1)) - sN S (u j) := by
    intro j hj hnj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjK : j ≤ K := (mem_Icc.mp hj).2
    have huj_pr := exp_exp_floor_loglog (show 4 ≤ t j by linarith [(ht_range j (by omega)).1])
    have huj1_pr := exp_exp_floor_loglog (show 4 ≤ t (j + 1) by linarith [(ht_range (j + 1) (by omega)).1])
    have _ : 3 ≤ u j := huj_pr.1
    have hdens : ∀ k ∈ Icc (u j) (u (j + 1)),
        (ε₀ / 4) * (Nat.primeCounting k : ℝ) ≤ (countSys S (Nat.primeCounting k) : ℝ) := by
      intro k hk
      have hk_lo : u 0 ≤ k := (hu_mono 0 j (Nat.zero_le j)).trans (mem_Icc.mp hk).1
      have hkM₃ : M₃ ≤ k := by
        have : M₃ ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _); nlinarith
      set v := Nat.primeCounting k
      have hv_sqrt : Real.sqrt (k : ℝ) ≤ (v : ℝ) := hM₃ k hkM₃
      have hvM₀ : M₀ ≤ v := by
        have h1 : (M₀ : ℝ) ≤ Real.sqrt (k : ℝ) :=
          (Real.le_sqrt (Nat.cast_nonneg M₀) (Nat.cast_nonneg k)).mpr
            (by exact_mod_cast (show M₀ ^ 2 ≤ k by omega))
        exact_mod_cast h1.trans hv_sqrt
      have hvM₁ : M₁ ≤ v :=
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hvM₀
      have hvM₂ : M₂ ≤ v :=
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hvM₀
      have hv20 : 20 ≤ v := (le_max_right _ _).trans hvM₀
      have hv_le_uj1 : v ≤ u (j + 1) := (primeCounting_le_self k).trans (mem_Icc.mp hk).2
      obtain ⟨hzv3, _, hzv, _, hll_zv, _, _⟩ := hM₁ v hvM₁
      have hlogv : (1 / 4) * Real.exp (t j) ≤ Real.log (v : ℝ) := by
        have h1 := Real.log_le_log (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hv_sqrt
        rw [Real.log_sqrt (Nat.cast_nonneg k)] at h1
        have h2 := Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (Nat.cast_le.mpr (mem_Icc.mp hk).1)
        linarith [huj_pr.2.2.2]
      have hujm1_le : u (j - 1) ≤ zNat v := by
        have hllv_lo : t j - 2 ≤ Real.log (Real.log (v : ℝ)) := by
          have h1 := Real.log_le_log (by positivity) hlogv
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
          have : (-2 : ℝ) ≤ Real.log (1 / 4 : ℝ) := by
            rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          linarith
        have hllv_hi : Real.log (Real.log (v : ℝ)) ≤ T :=
          Real.log_le_log (Real.log_pos (Nat.one_lt_cast.mpr (by omega)))
            (Real.log_le_log (Nat.cast_pos.mpr (by omega))
              (Nat.cast_le.mpr (hv_le_uj1.trans (hu_le_N (j + 1) (by omega)))))
        have hlog_llv : Real.log (Real.log (Real.log (v : ℝ))) ≤ Real.log T :=
          Real.log_le_log (by linarith [(ht_range j (by omega)).1]) hllv_hi
        have htj_sub : t j - t (j - 1) = h := by simp only [t, Nat.cast_sub hj1, Nat.cast_one]; ring
        have h1 : Real.exp (t (j - 1)) ≤ Real.log (zNat v : ℝ) := by
          have := Real.exp_le_exp.mpr (show t (j - 1) ≤ Real.log (Real.log (zNat v : ℝ)) by linarith)
          rwa [Real.exp_log (Real.log_pos (Nat.one_lt_cast.mpr (by omega)))] at this
        exact Nat.floor_le_of_le ((Real.exp_le_exp.mpr h1).trans_eq
          (Real.exp_log (Nat.cast_pos.mpr (by omega))))
      have hsv_diff : sN S v - sN S (zNat v) < ε₀ / 4 := by
        have h1 : (0 : ℝ) ≤ ∑ q ∈ markedIoc S (u (j - 1)) (zNat v), 1 / (q : ℝ) :=
          sum_nonneg fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q)
        have h2 : (0 : ℝ) ≤ ∑ q ∈ markedIoc S v (u (j + 1)), 1 / (q : ℝ) :=
          sum_nonneg fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q)
        linarith [sN_sub S hujm1_le, sN_sub S hv_le_uj1]
      have hFz_ge : ε₀ ≤ FN S (zNat v) :=
        hgt.le.trans (FN_GN_tele S (hzv.trans (hv_le_uj1.trans (hu_le_N (j + 1) (by omega))))).1
      have hgc_lo : (1 / 2) * ((v : ℝ) * FN S (zNat v)) ≤
          (goodCount S.mult v (markedUpTo S (zNat v)) : ℝ) := by
        have hsieve := (abs_le.mp (hM₂ v hvM₂ S v le_rfl)).1
        have hlogv4 : 4 ≤ Real.log (v : ℝ) := by
          linarith [Real.add_one_le_exp (t j), (ht_range j (by omega)).1]
        have h2lv : 2 / Real.log (v : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith [mul_le_mul_of_nonneg_right h2lv (mul_nonneg (Nat.cast_nonneg v) (FN_pos S (zNat v)).le)]
      linarith [goodCount_sub_countSys_crude S hzv,
        mul_le_mul_of_nonneg_left hFz_ge (Nat.cast_nonneg v),
        mul_le_mul_of_nonneg_left hsv_diff.le (Nat.cast_nonneg v)]
    have hab_lo := (hab S (u j) (u (j + 1)) 1 huj_pr.1 (hu_mono j (j + 1) (by omega)) zero_le_one
      (fun k _ => by rw [one_mul]; exact Nat.cast_le.mpr (countSys_le_self S (Nat.primeCounting k)))).2
      (ε₀ / 4) (by positivity) hdens
    have hΔ : h / 2 ≤ Real.log (Real.log (u (j + 1) : ℝ)) - Real.log (Real.log (u j : ℝ)) := by
      have : t (j + 1) - t j = h := by simp only [t, Nat.cast_succ]; ring
      linarith [huj1_pr.2.1, huj_pr.2.2.1]
    have herr : C₃ / Real.log (u j : ℝ) ≤ ε₀ / 16 :=
      decay_err_aux hC₃ hT400 (by linarith) (ht_range j (by omega)).1 huj_pr.2.2.2
    have hε1 : ε₀ ≤ 1 := div_le_one_of_le₀ (by linarith) hsqT.le
    have h1 : (ε₀ / 4) * (h / 2 - ε₀ / 16) - ε₀ / 16 ≤ sN S (u (j + 1)) - sN S (u j) := by
      linarith [mul_le_mul_of_nonneg_left (show h / 2 - ε₀ / 16 ≤
        Real.log (Real.log (u (j + 1) : ℝ)) - Real.log (Real.log (u j : ℝ)) -
          C₃ / Real.log (u j : ℝ) by linarith) (show 0 ≤ ε₀ / 4 by positivity)]
    have hrem : 0 ≤ ε₀ * (h / 16 - 1 / 16 - ε₀ / 64) := mul_nonneg hε₀_pos.le (by linarith)
    linarith
  exact decay_finish_contra S hT400 hsqT_ge rfl rfl hlogT hlogT_sq hK1 hKh_lo hgt
    hu_mono hu_le_N hnonjump

/-! #### Sieve equivalence `countSys S N ~ N * FN S N` -/

private lemma harmonic_le_log (Z : ℕ) (hZ : 1 ≤ Z) :
    ∑ m ∈ Icc 1 Z, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (Z : ℝ) := by
  induction Z, hZ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hins : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hins, sum_insert (by simp)]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hkpos (Nat.cast_pos.mpr (Nat.succ_pos k)))
      rw [Real.log_div hkpos.ne' (by positivity)] at h
      have : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma countSys_upper_2FN (S : PrimeIndexSys) :
    ∀ᶠ N : ℕ in atTop, (countSys S N : ℝ) ≤ 2 * (N : ℝ) * FN S (zNat N) := by
  filter_upwards [goodCount_sieve_uniform, eventually_ge_atTop 10] with N hsieve hN
  have hlogN : 2 ≤ Real.log (N : ℝ) := by
    have : Real.exp 2 ≤ (10 : ℝ) := exp_two_le_eight.trans (by norm_num)
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 2) (this.trans (by exact_mod_cast hN))
  have h1 : (countSys S N : ℝ) ≤ (goodCount S.mult N (markedUpTo S (zNat N)) : ℝ) := by
    exact_mod_cast countSys_le_goodCount S N (zNat N)
  have h2 := (abs_le.mp (hsieve S N le_rfl)).2
  have h3 : 2 / Real.log (N : ℝ) ≤ 1 := div_le_one_of_le₀ hlogN (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (Nat.cast_nonneg N) (FN_pos S (zNat N)).le)
  linarith

private lemma div_log_sq_mono {a b : ℝ} (ha : Real.exp 2 ≤ a) (hab : a ≤ b) :
    a / (Real.log a) ^ 2 ≤ b / (Real.log b) ^ 2 := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hu : 2 ≤ Real.log a := (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) ha)
  set d := Real.log b - Real.log a
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.log_le_log ha_pos hab)
  have h1 : 1 + d / Real.log a ≤ Real.exp (d / 2) := by
    have : d / Real.log a ≤ d / 2 := div_le_div_of_nonneg_left hd (by norm_num) hu
    linarith [Real.add_one_le_exp (d / 2)]
  have h2 : (Real.log b / Real.log a) ^ 2 ≤ Real.exp d := by
    have heq : Real.log b / Real.log a = 1 + d / Real.log a := by
      have hla : Real.log a ≠ 0 := by linarith
      rw [one_add_div hla]; simp only [d]; ring
    rw [heq]
    calc (1 + d / Real.log a) ^ 2 ≤ (Real.exp (d / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp d := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hed : Real.exp d = b / a := by
    simp only [d]; rw [Real.exp_sub, Real.exp_log hb_pos, Real.exp_log ha_pos]
  rw [hed, div_pow, div_le_div_iff₀ (by positivity) ha_pos] at h2
  have hlb : 0 < Real.log b := lt_of_lt_of_le (by linarith) (Real.log_le_log ha_pos hab)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma sN_w_to_N_tendsto_zero (S : PrimeIndexSys) :
    Tendsto (fun N : ℕ => sN S N - sN S (zNat (zNat N))) atTop (nhds 0) := by
  obtain ⟨C₃, hC₃, hab⟩ := sN_abel_bounds
  obtain ⟨M_z, hMz⟩ := eventually_atTop.mp zNat_props
  obtain ⟨M_c, hMc⟩ := eventually_atTop.mp (countSys_upper_2FN S)
  obtain ⟨M_d, hMd⟩ := eventually_atTop.mp (FN_decay S)
  obtain ⟨M_p, hMp⟩ := eventually_atTop.mp primeCounting_ge_sqrt
  have hzn_top : Tendsto zNat atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hll.eventually_ge_atTop (max 20 (6 * Real.log ((b : ℝ) + 2) + 6)))
    refine ⟨max N₁ 10, fun N hN => ?_⟩
    have hL := hN₁ N (le_max_left _ _ |>.trans hN)
    set L := Real.log (Real.log (N : ℝ))
    have hL20 : 20 ≤ L := (le_max_left _ _).trans hL
    have hLb : 6 * Real.log ((b : ℝ) + 2) + 6 ≤ L := (le_max_right _ _).trans hL
    have hN10 : 10 ≤ N := (le_max_right _ _).trans hN
    have hc : L ^ 3 / 6 ≤ Real.log (N : ℝ) := by
      have : Real.log (N : ℝ) = Real.exp L :=
        (Real.exp_log (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))).symm
      rw [this]; exact exp_ge_cube (by linarith)
    have hrat : Real.log ((b : ℝ) + 2) ≤ Real.log (N : ℝ) / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : Real.log ((b : ℝ) + 2) ≤ L / 6 := by linarith
      nlinarith [sq_nonneg L]
    have : (b : ℝ) + 2 ≤ zReal N := by
      calc (b : ℝ) + 2 = Real.exp (Real.log ((b : ℝ) + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ zReal N := Real.exp_le_exp.mpr hrat
    exact Nat.le_floor (by linarith)
  have hw_top : Tendsto (fun N => zNat (zNat N)) atTop atTop := hzn_top.comp hzn_top
  -- Bound sN S N - sN S w ≤ 60 * log L / √L → 0
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound_zero : Tendsto (fun N : ℕ =>
      60 * Real.log (Real.log (Real.log (N : ℝ))) /
        Real.sqrt (Real.log (Real.log (N : ℝ)))) atTop (nhds 0) := by
    have hf : Tendsto (fun L : ℝ => 60 * Real.log L / Real.sqrt L) atTop (nhds 0) := by
      have hup : Tendsto (fun L : ℝ => 240 / Real.sqrt (Real.sqrt L)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)
      refine squeeze_zero' ?_ ?_ hup
      · filter_upwards [eventually_ge_atTop 1] with L hL
        exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (Real.sqrt_nonneg L)
      · filter_upwards [eventually_ge_atTop 1] with L hL
        have hq : 0 < Real.sqrt (Real.sqrt L) :=
          Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
        have hlogq : Real.log L = 4 * Real.log (Real.sqrt (Real.sqrt L)) := by
          rw [Real.log_sqrt (Real.sqrt_nonneg L), Real.log_sqrt (by linarith)]; ring
        have hle : Real.log (Real.sqrt (Real.sqrt L)) ≤ Real.sqrt (Real.sqrt L) :=
          (Real.log_le_sub_one_of_pos hq).trans (by linarith)
        have hsq : Real.sqrt (Real.sqrt L) * Real.sqrt (Real.sqrt L) = Real.sqrt L :=
          Real.mul_self_sqrt (Real.sqrt_nonneg L)
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) hq]
        nlinarith
    exact hf.comp hll
  refine squeeze_zero' ?_ ?_ hbound_zero
  · filter_upwards [zNat_props, hzn_top.eventually zNat_props] with N hz1 hz2
    have hwN : zNat (zNat N) ≤ N := hz2.2.2.1.trans hz1.2.2.1
    linarith [sN_sub S hwN, show (0 : ℝ) ≤ ∑ q ∈ markedIoc S (zNat (zNat N)) N, 1 / (q : ℝ) from
      sum_nonneg (fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q))]
  · set M_all := max (max (max M_z M_c) (max M_d M_p)) 100
    have hsqrt_w : Tendsto (fun N => Nat.sqrt (zNat (zNat N))) atTop atTop := by
      rw [tendsto_atTop]; intro b
      filter_upwards [hw_top.eventually_ge_atTop (b * b)] with N hN
      exact Nat.le_sqrt.mpr hN
    have hz_sqrt_w : Tendsto (fun N => zNat (Nat.sqrt (zNat (zNat N)))) atTop atTop :=
      hzn_top.comp hsqrt_w
    filter_upwards [zNat_props, hzn_top.eventually zNat_props,
      hw_top.eventually_ge_atTop (M_all + 1),
      hsqrt_w.eventually_ge_atTop (M_all + 1),
      hz_sqrt_w.eventually_ge_atTop (M_all + 1),
      hll.eventually_ge_atTop (max 400 (4 * C₃))] with N hzN hzzN hwM hswM hzswM hL
    set L := Real.log (Real.log (N : ℝ))
    have hL400 : 400 ≤ L := (le_max_left _ _).trans hL
    have hLC₃ : 4 * C₃ ≤ L := (le_max_right _ _).trans hL
    have hlogL : 4 ≤ Real.log L := by
      have he4 : Real.exp 4 ≤ 400 := exp_four_le_sixty.trans (by norm_num)
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 4) (he4.trans hL400)
    have hlogL_le : 16 * Real.log L ≤ L := by

      -- Need L ≥ 16 log L: for L ≥ 400, (log L)^3 / 6 ≤ L and (log L)^2 ≥ 16 gives 16/6 log L;
      -- use degree 4: (log L)^4 / 24 ≤ L, and (log L)^3 ≥ 4^3 = 64... with log L ≥ log 400 > 5.99:
      -- 5.99^3 / 24 = 8.9; degree 5: 5.99^4 / 120 = 10.7; degree 6: 5.99^5 / 720 = 10.7;
      -- Bound log(L/32) ≤ L/32 - 1, giving log L ≤ L/16 for L ≥ 96
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 32 by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at h1
      have hlog32 : Real.log (32 : ℝ) ≤ 5 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    set z := zNat N
    set w := zNat z
    set w₀ := zNat (Nat.sqrt w)
    have hwN : w ≤ N := hzzN.2.2.1.trans hzN.2.2.1
    have hw100 : 100 ≤ w := le_trans (le_max_right _ _) (Nat.le_of_succ_le hwM)
    have hsw100 : 100 ≤ Nat.sqrt w := le_trans (le_max_right _ _) (Nat.le_of_succ_le hswM)
    have hz3' : 3 ≤ z := hzN.1
    have hll_w : L - 6 * Real.log L ≤ Real.log (Real.log (w : ℝ)) := by
      have h1 : Real.log (Real.log (Real.log (z : ℝ))) ≤ Real.log L :=
        Real.log_le_log (by linarith [hzN.2.2.2.2.1]) hzN.2.2.2.2.2.1
      linarith [hzN.2.2.2.2.1, hzzN.2.2.2.2.1]
    have hll_w₀ : L / 4 ≤ Real.log (Real.log (w₀ : ℝ)) := by
      have hsw_prop := hMz (Nat.sqrt w) (by
        have : M_z ≤ M_all := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
        omega)
      have hsw_lo : (1 / 2) * Real.sqrt (w : ℝ) ≤ (Nat.sqrt w : ℝ) := by
        have h1 : Real.sqrt (w : ℝ) < (Nat.sqrt w : ℝ) + 1 := by
          rw [Real.sqrt_lt' (by positivity), sq]
          have : w < (Nat.sqrt w + 1) * (Nat.sqrt w + 1) := Nat.lt_succ_sqrt w
          exact_mod_cast this
        have h2 : (10 : ℝ) ≤ Real.sqrt (w : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
          have : 100 ≤ w := by have : 100 ≤ M_all := le_max_right _ _; omega
          exact_mod_cast this
        linarith
      have hlog_sw : (1 / 4) * Real.log (w : ℝ) ≤ Real.log (Nat.sqrt w : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hsw_lo
        rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne',
          Real.log_sqrt (Nat.cast_nonneg w)] at h1
        have hlogw : 8 ≤ Real.log (w : ℝ) := by
          have : L / 2 ≤ Real.log (Real.log (w : ℝ)) := by linarith
          have hlw : 0 < Real.log (w : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < w by omega))
          linarith [Real.add_one_le_exp (Real.log (Real.log (w : ℝ))), Real.exp_log hlw]
        have : (-1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
          rw [one_div, Real.log_inv]
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith
      have hll_sw : Real.log (Real.log (w : ℝ)) - 2 ≤ Real.log (Real.log (Nat.sqrt w : ℝ)) := by
        have hlw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
        have h1 := Real.log_le_log (by positivity) hlog_sw
        rw [Real.log_mul (by norm_num) hlw_pos.ne'] at h1
        have : (-2 : ℝ) ≤ Real.log (1 / 4 : ℝ) := by
          rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith
      have hll_sw_hi : Real.log (Real.log (Nat.sqrt w : ℝ)) ≤ L :=
        Real.log_le_log (Real.log_pos (Nat.one_lt_cast.mpr (by omega)))
          (Real.log_le_log (Nat.cast_pos.mpr (by omega))
            (by exact_mod_cast (Nat.sqrt_le_self w).trans hwN))
      have hlog_sw_hi : Real.log (Real.log (Real.log (Nat.sqrt w : ℝ))) ≤ Real.log L :=
        Real.log_le_log (by linarith) hll_sw_hi
      linarith [hsw_prop.2.2.2.2.1]
    have hFw₀ : FN S w₀ ≤ 2 / Real.sqrt L := by
      have hd := hMd w₀ (by
        have : M_d ≤ M_all := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        omega)
      have hsq : Real.sqrt L / 2 ≤ Real.sqrt (Real.log (Real.log (w₀ : ℝ))) := by
        have := Real.sqrt_le_sqrt hll_w₀
        rwa [Real.sqrt_div (by linarith), show Real.sqrt 4 = (2 : ℝ) by norm_num] at this
      calc FN S w₀ ≤ 1 / Real.sqrt (Real.log (Real.log (w₀ : ℝ))) := hd
        _ ≤ 1 / (Real.sqrt L / 2) :=
            one_div_le_one_div_of_le (div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)) hsq
        _ = 2 / Real.sqrt L := by ring
    have hzNat_mono_w : ∀ v : ℕ, Nat.sqrt w ≤ v → w₀ ≤ zNat v := by
      intro v hv
      apply Nat.floor_mono; apply Real.exp_le_exp.mpr
      apply div_log_sq_mono
      · have : L / 4 ≤ Real.log (Real.log (Nat.sqrt w : ℝ)) :=
          hll_w₀.trans (hMz (Nat.sqrt w) (by
            have : M_z ≤ M_all := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
            omega)).2.2.2.2.2.1
        have h1 : Real.exp 2 ≤ Real.exp (Real.log (Real.log (Nat.sqrt w : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_log (Real.log_pos (by exact_mod_cast (show 1 < Nat.sqrt w by omega)))] at h1
      · exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hv)
    have hup_k : ∀ k ∈ Icc w N,
        (countSys S (Nat.primeCounting k) : ℝ) ≤ (4 / Real.sqrt L) * (Nat.primeCounting k : ℝ) := by
      intro k hk
      have hkw : w ≤ k := (mem_Icc.mp hk).1
      have hpk_sq : Real.sqrt (k : ℝ) ≤ (Nat.primeCounting k : ℝ) := hMp k (by
        have : M_p ≤ M_all := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        omega)
      have hsw_le : Nat.sqrt w ≤ Nat.primeCounting k := by
        have h1 : (Nat.sqrt w : ℝ) ≤ Real.sqrt (w : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le w
        have h2 : Real.sqrt (w : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hkw)
        exact_mod_cast (h1.trans h2).trans hpk_sq
      have hc := hMc (Nat.primeCounting k) (by
        have : M_c ≤ M_all := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
        omega)
      have hF : FN S (zNat (Nat.primeCounting k)) ≤ 2 / Real.sqrt L :=
        (FN_GN_tele S (hzNat_mono_w _ hsw_le)).1.trans hFw₀
      calc (countSys S (Nat.primeCounting k) : ℝ)
          ≤ 2 * (Nat.primeCounting k : ℝ) * FN S (zNat (Nat.primeCounting k)) := hc
        _ ≤ 2 * (Nat.primeCounting k : ℝ) * (2 / Real.sqrt L) :=
            mul_le_mul_of_nonneg_left hF (by positivity)
        _ = (4 / Real.sqrt L) * (Nat.primeCounting k : ℝ) := by ring
    have hab_up := (hab S w N (4 / Real.sqrt L) (by omega) hwN (by positivity) hup_k).1
    have hlogw_ge : C₃ ≤ Real.log (w : ℝ) := by
      have : L / 2 ≤ Real.log (Real.log (w : ℝ)) := by linarith
      have hlw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
      linarith [Real.add_one_le_exp (Real.log (Real.log (w : ℝ))), Real.exp_log hlw]
    have hC3 : C₃ / Real.log (w : ℝ) ≤ 1 := div_le_one_of_le₀ hlogw_ge (by linarith)
    have hbracket : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (w : ℝ)) +
        C₃ / Real.log (w : ℝ) ≤ 15 * Real.log L := by linarith
    calc sN S N - sN S w
        ≤ (4 / Real.sqrt L) * (15 * Real.log L) :=
          hab_up.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))
      _ = 60 * Real.log L / Real.sqrt L := by ring

private lemma countSys_equiv_FN (S : PrimeIndexSys) :
    Tendsto (fun N : ℕ => (countSys S N : ℝ) / ((N : ℝ) * FN S N)) atTop (nhds 1) := by
  have hzn_top : Tendsto zNat atTop atTop := by
    rw [tendsto_atTop]; intro b
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hll.eventually_ge_atTop (max 20 (6 * Real.log ((b : ℝ) + 2) + 6)),
      eventually_ge_atTop 10] with N hL hN
    set L := Real.log (Real.log (N : ℝ))
    have hc : L ^ 3 / 6 ≤ Real.log (N : ℝ) := by
      have : Real.log (N : ℝ) = Real.exp L :=
        (Real.exp_log (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))).symm
      rw [this]; exact exp_ge_cube (by linarith [le_max_left 20 (6 * Real.log ((b : ℝ) + 2) + 6)])
    have h1 := (le_max_left _ _).trans hL
    have h2 := (le_max_right _ _).trans hL
    have hrat : Real.log ((b : ℝ) + 2) ≤ Real.log (N : ℝ) / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg L]
    have : (b : ℝ) + 2 ≤ zReal N :=
      (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hrat)
    exact Nat.le_floor (by linarith)
  have hsw0 := sN_w_to_N_tendsto_zero S
  have hsz0 : Tendsto (fun N : ℕ => sN S N - sN S (zNat N)) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hsw0
    · filter_upwards [zNat_props] with N hz
      linarith [sN_sub S hz.2.2.1, show (0 : ℝ) ≤ ∑ q ∈ markedIoc S (zNat N) N, 1 / (q : ℝ) from
        sum_nonneg (fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q))]
    · filter_upwards [hzn_top.eventually zNat_props] with N hzz
      linarith [sN_sub S hzz.2.2.1, show (0 : ℝ) ≤ ∑ q ∈ markedIoc S (zNat (zNat N)) (zNat N),
        1 / (q : ℝ) from sum_nonneg (fun q _ => one_div_nonneg.mpr (Nat.cast_nonneg q))]
  have hFw_ratio : Tendsto (fun N : ℕ => FN S (zNat (zNat N)) / FN S N) atTop (nhds 1) := by
    have hexp1 : Tendsto (fun N : ℕ => Real.exp (2 * (sN S N - sN S (zNat (zNat N))))) atTop (nhds 1) := by
      have h0 : Tendsto (fun N : ℕ => 2 * (sN S N - sN S (zNat (zNat N)))) atTop (nhds 0) := by
        simpa using hsw0.const_mul 2
      have h1 := (Real.continuous_exp.tendsto 0).comp h0
      rwa [Real.exp_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp1 ?_ ?_
    · filter_upwards [zNat_props, hzn_top.eventually zNat_props] with N hz hzz
      exact (one_le_div (FN_pos S N)).mpr (FN_GN_tele S (hzz.2.2.1.trans hz.2.2.1)).1
    · filter_upwards [zNat_props, hzn_top.eventually zNat_props] with N hz hzz
      have h := (FN_GN_tele S (hzz.2.2.1.trans hz.2.2.1)).2.2.2.1
      rw [div_le_iff₀ (FN_pos S N)]
      have hm := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (2 * (sN S N - sN S (zNat (zNat N)))))
      rw [← mul_left_comm, ← Real.exp_add] at hm
      simpa [mul_comm] using hm
  have hFz_ratio : Tendsto (fun N : ℕ => FN S (zNat N) / FN S N) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFw_ratio ?_ ?_
    · filter_upwards [zNat_props] with N hz
      exact (one_le_div (FN_pos S N)).mpr (FN_GN_tele S hz.2.2.1).1
    · filter_upwards [hzn_top.eventually zNat_props] with N hzz
      exact div_le_div_of_nonneg_right (FN_GN_tele S hzz.2.2.1).1 (FN_pos S N).le
  -- goodCount / (N * FN S N) → 1
  have hgc_lim : Tendsto (fun N : ℕ =>
      (goodCount S.mult N (markedUpTo S (zNat N)) : ℝ) / ((N : ℝ) * FN S N)) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ =>
        (goodCount S.mult N (markedUpTo S (zNat N)) : ℝ) / ((N : ℝ) * FN S (zNat N))) atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hinv : Tendsto (fun N : ℕ => 2 / Real.log (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (goodCount_sieve_uniform.and
        ((hinv.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 2)))
      refine ⟨N₀, fun N hN => ?_⟩
      rcases hN₀ N hN with ⟨hs, hlt, hN2⟩
      have hden : 0 < (N : ℝ) * FN S (zNat N) := mul_pos (Nat.cast_pos.mpr (by omega)) (FN_pos S _)
      rw [Real.dist_eq, div_sub_one hden.ne', abs_div, abs_of_pos hden, div_lt_iff₀ hden]
      exact (hs S N le_rfl).trans_lt (mul_lt_mul_of_pos_right hlt hden)
    simpa using (h1.mul hFz_ratio).congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hF1 := (FN_pos S (zNat N)).ne'
      have hF2 := (FN_pos S N).ne'
      have hNp : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp)
  -- Defect (goodCount - countSys) / (N * FN S N) → 0
  have hdef_lim : Tendsto (fun N : ℕ =>
      ((goodCount S.mult N (markedUpTo S (zNat N)) : ℝ) - (countSys S N : ℝ)) /
        ((N : ℝ) * FN S N)) atTop (nhds 0) := by
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hup_fn : Tendsto (fun N : ℕ =>
        (FN S (zNat (zNat N)) / FN S N) *
          (2 * (sN S N - sN S (zNat N)) + 160 / (Real.log (Real.log (N : ℝ))) ^ 2)) atTop (nhds 0) := by
      have hsq : Tendsto (fun N : ℕ => 160 / (Real.log (Real.log (N : ℝ))) ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hll)
      simpa using hFw_ratio.mul ((hsz0.const_mul 2).add hsq)
    obtain ⟨M_c, hMc⟩ := eventually_atTop.mp (countSys_upper_2FN S)
    obtain ⟨M_s, hMs⟩ := eventually_atTop.mp goodCount_sieve_uniform
    refine squeeze_zero' ?_ ?_ hup_fn
    · filter_upwards [eventually_ge_atTop 1] with N _
      apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg N) (FN_pos S N).le)
      exact sub_nonneg.mpr (by exact_mod_cast countSys_le_goodCount S N (zNat N))
    · filter_upwards [zNat_props, hzn_top.eventually zNat_props,
        hzn_top.eventually (eventually_ge_atTop (max (max M_s M_c) 100)),
        eventually_ge_atTop 100,
        hll.eventually_ge_atTop 20] with N hzN hzzN hzM hNM hL
      set z := zNat N
      set w := zNat z
      set L := Real.log (Real.log (N : ℝ))
      have hz100 : 100 ≤ z := (le_max_right _ _).trans hzM
      have href := goodCount_sub_countSys_refined S hzzN.2.2.1 (by have := hzN.1; omega) hzN.2.2.1
      -- First sum: p ≤ N / z implies z ≤ N / p, so goodCount (N/p) w ≤ 2 * (N/p) * FN S w
      have hS1 : ∑ p ∈ (markedIoc S z N).filter (fun p => p ≤ N / z),
          (goodCount S.mult (N / p) (markedUpTo S w) : ℝ) ≤
          2 * (N : ℝ) * FN S w * (sN S N - sN S z) := by
        calc ∑ p ∈ (markedIoc S z N).filter (fun p => p ≤ N / z),
                (goodCount S.mult (N / p) (markedUpTo S w) : ℝ)
            ≤ ∑ p ∈ (markedIoc S z N).filter (fun p => p ≤ N / z),
                2 * ((N / p : ℕ) : ℝ) * FN S w := by
              apply sum_le_sum; intro p hp
              have hpp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
              have hp_le : p ≤ N / z := (mem_filter.mp hp).2
              have hz_le_Np : z ≤ N / p := (Nat.le_div_iff_mul_le hpp.pos).mpr
                (mul_comm z p ▸ (Nat.le_div_iff_mul_le (by omega : 0 < z)).mp hp_le)
              have hs := (abs_le.mp (hMs z (((le_max_left _ _).trans (le_max_left _ _)).trans hzM) S (N / p) hz_le_Np)).2
              have h2lz : 2 / Real.log (z : ℝ) ≤ 1 := by
                have : (2 : ℝ) ≤ Real.log (z : ℝ) := by
                  have he2 : Real.exp 2 ≤ (100 : ℝ) := exp_two_le_eight.trans (by norm_num)
                  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
                    _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 2)
                        (he2.trans (by exact_mod_cast (le_max_right (max M_s M_c) 100).trans hzM))
                exact div_le_one_of_le₀ this (by linarith)
              have hm := mul_le_mul_of_nonneg_right h2lz
                (mul_nonneg (Nat.cast_nonneg (N / p)) (FN_pos S w).le)
              change (goodCount S.mult (N / p) (markedUpTo S w) : ℝ) -
                ((N / p : ℕ) : ℝ) * FN S w ≤
                (2 / Real.log (z : ℝ)) * (((N / p : ℕ) : ℝ) * FN S w) at hs
              linarith
          _ ≤ ∑ p ∈ markedIoc S z N, (2 * (N : ℝ) * FN S w) * ((1 : ℝ) / (p : ℝ)) := by
              calc ∑ p ∈ (markedIoc S z N).filter (fun p => p ≤ N / z),
                      2 * ((N / p : ℕ) : ℝ) * FN S w
                  ≤ ∑ p ∈ markedIoc S z N, 2 * ((N / p : ℕ) : ℝ) * FN S w :=
                    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
                      mul_nonneg (by positivity) (FN_pos S w).le
                _ ≤ ∑ p ∈ markedIoc S z N, (2 * (N : ℝ) * FN S w) * ((1 : ℝ) / (p : ℝ)) := by
                    apply sum_le_sum; intro p _
                    have hNp : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) * (1 / (p : ℝ)) := by
                      rw [mul_one_div]; exact Nat.cast_div_le
                    calc 2 * ((N / p : ℕ) : ℝ) * FN S w
                        ≤ 2 * ((N : ℝ) * (1 / (p : ℝ))) * FN S w :=
                          mul_le_mul_of_nonneg_right (by linarith) (FN_pos S w).le
                      _ = (2 * (N : ℝ) * FN S w) * (1 / (p : ℝ)) := by ring
          _ = 2 * (N : ℝ) * FN S w * (sN S N - sN S z) := by rw [← mul_sum, sN_sub S hzN.2.2.1]
      -- Second sum: m ∈ Icc 1 z implies N / m ≥ √N, hence zNat (π(N/m)) ≥ w
      have hS2 : ∑ m ∈ Icc 1 z, (countSys S (Nat.primeCounting (N / m)) : ℝ) ≤
          160 * (N : ℝ) * FN S w / L ^ 2 := by
        have heach : ∀ m ∈ Icc 1 z, (countSys S (Nat.primeCounting (N / m)) : ℝ) ≤
            (80 * (N : ℝ) * FN S w / Real.log (N : ℝ)) * ((1 : ℝ) / (m : ℝ)) := by
          intro m hm
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          have hmz : m ≤ z := (mem_Icc.mp hm).2
          -- Note z ≤ √N since zReal N ^ 2 ≤ N, so N / m ≥ N / z ≥ z ≥ 100 and ≥ (1/2) √N
          have hz_sq : (z : ℝ) ^ 2 ≤ (N : ℝ) :=
            (pow_le_pow_left₀ (Nat.cast_nonneg z) hzN.2.1 2).trans hzN.2.2.2.1
          have hNm_ge_z : z ≤ N / m := by
            refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
            have : z * m ≤ z * z := Nat.mul_le_mul_left z hmz
            have hz2N : z * z ≤ N := by exact_mod_cast (by simpa [sq] using hz_sq : (z : ℝ) * z ≤ N)
            omega
          have hNm_ge_sq : (1 / 2) * Real.sqrt (N : ℝ) ≤ ((N / m : ℕ) : ℝ) := by
            have h1 : (N : ℝ) / (z : ℝ) - 1 ≤ ((N / m : ℕ) : ℝ) := by
              have hle : (N : ℝ) / (z : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmz)
              have hfl : (N : ℝ) / (m : ℝ) - 1 ≤ ((N / m : ℕ) : ℝ) := by
                rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
                have : N ≤ (N / m + 1) * m := by
                  have := Nat.div_add_mod N m; have := Nat.mod_lt N (by omega : 0 < m); nlinarith
                exact_mod_cast this
              linarith
            have h2 : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (z : ℝ) := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
              have hz_le_sq : (z : ℝ) ≤ Real.sqrt (N : ℝ) := by
                rw [Real.le_sqrt (Nat.cast_nonneg z) (Nat.cast_nonneg N)]; exact hz_sq
              calc Real.sqrt (N : ℝ) * (z : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
                    mul_le_mul_of_nonneg_left hz_le_sq (Real.sqrt_nonneg _)
                _ = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
            have hsq10 : (10 : ℝ) ≤ Real.sqrt (N : ℝ) := by
              rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
              exact_mod_cast hNM
            linarith
          have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
          have hlog_Nm : (1 / 4) * Real.log (N : ℝ) ≤ Real.log ((N / m : ℕ) : ℝ) := by
            have h1 := Real.log_le_log (by positivity) hNm_ge_sq
            rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne',
              Real.log_sqrt (Nat.cast_nonneg N)] at h1
            have : (-1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
              rw [one_div, Real.log_inv]
              linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
            have hlogN20 : 20 ≤ Real.log (N : ℝ) := by
              have hln : 0 < Real.log (N : ℝ) :=
                Real.log_pos (by exact_mod_cast (show 1 < N by omega))
              have hre : Real.exp L = Real.log (N : ℝ) := Real.exp_log hln
              linarith [Real.add_one_le_exp L]
            linarith
          -- Note also π(N/m) ≥ √(N/m) ≥ z for large N (since (N/m) ≥ (1/2)√N ≥ z^2 because z ≤ N^(1/5))
          have hz_le_pi : z ≤ Nat.primeCounting (N / m) := by

            have hpl := primeCounting_lower (show 4 ≤ N / m by omega)
            have hlog_Nm_hi : Real.log ((N / m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.div_le_self N m)
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
              rw [one_div, Real.log_inv] at this; linarith
            have hpi_lo : (1 / 16) * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ≤
                (Nat.primeCounting (N / m) : ℝ) := by
              calc (1 / 16) * Real.sqrt (N : ℝ) / Real.log (N : ℝ)
                  ≤ ((N / m : ℕ) : ℝ) * (Real.log 2 / 4) / Real.log (N : ℝ) :=
                    div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg (N : ℝ)])
                      (by linarith [hlog_Nm])
                _ ≤ ((N / m : ℕ) : ℝ) * (Real.log 2 / 4) / Real.log ((N / m : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) (by linarith [hlog_Nm]) hlog_Nm_hi
                _ ≤ (Nat.primeCounting (N / m) : ℝ) := hpl
            -- z ≤ zReal N = exp(log N / L^2) ≤ exp((1/4) log N) = N^(1/4),
            -- Bound (1/16) N^(1/2) / log N ≥ N^(1/4) via exp((1/4) log N) ≥ 16 log N
            have hz_le_4 : (z : ℝ) ≤ Real.exp ((1 / 4) * Real.log (N : ℝ)) :=
              hzN.2.1.trans (Real.exp_le_exp.mpr (by
                have : Real.log (N : ℝ) / L ^ 2 ≤ (1 / 4) * Real.log (N : ℝ) := by
                  rw [div_le_iff₀ (show (0 : ℝ) < L ^ 2 by positivity)]
                  have h4L : (4 : ℝ) ≤ L ^ 2 := by nlinarith
                  nlinarith [mul_le_mul_of_nonneg_left h4L hlogN_pos.le]
                exact this))
            have h4_le : 16 * Real.log (N : ℝ) ≤ Real.exp ((1 / 4) * Real.log (N : ℝ)) := by
              have hln : 0 < Real.log (N : ℝ) := by linarith
              have hc := exp_ge_cube (show 0 ≤ (1 / 4) * Real.log (N : ℝ) by positivity)
              have hcL : L ^ 3 / 6 ≤ Real.log (N : ℝ) := by
                rw [← Real.exp_log hln]; exact exp_ge_cube (by linarith)
              have hL3 : (8000 : ℝ) ≤ L ^ 3 := by
                have : (20 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
                linarith
              have hln100 : 1000 ≤ Real.log (N : ℝ) := by linarith
              have hsq : 16 * 384 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_right hsq hln.le]
            have hsq_eq : Real.sqrt (N : ℝ) =
                Real.exp ((1 / 4) * Real.log (N : ℝ)) * Real.exp ((1 / 4) * Real.log (N : ℝ)) := by
              rw [← Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
              congr 1; ring
            have hz_le_r : (z : ℝ) ≤ (1 / 16) * Real.sqrt (N : ℝ) / Real.log (N : ℝ) := by
              rw [le_div_iff₀ (by linarith), hsq_eq]
              calc (z : ℝ) * Real.log (N : ℝ)
                  ≤ Real.exp ((1 / 4) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
                    mul_le_mul_of_nonneg_right hz_le_4 (by linarith)
                _ ≤ Real.exp ((1 / 4) * Real.log (N : ℝ)) *
                      ((1 / 16) * Real.exp ((1 / 4) * Real.log (N : ℝ))) :=
                    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
                _ = (1 / 16) * (Real.exp ((1 / 4) * Real.log (N : ℝ)) *
                      Real.exp ((1 / 4) * Real.log (N : ℝ))) := by ring
            exact_mod_cast hz_le_r.trans hpi_lo
          have hw_le_zpi : w ≤ zNat (Nat.primeCounting (N / m)) := by
            apply Nat.floor_mono; apply Real.exp_le_exp.mpr
            apply div_log_sq_mono
            · have : 10 ≤ Real.log (z : ℝ) := by
                have hllz : 3 ≤ Real.log (Real.log (z : ℝ)) := by
                  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 6 by linarith)
                  rw [Real.log_div (by linarith) (by norm_num)] at h1
                  have : Real.log (6 : ℝ) ≤ 2 := by
                    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
                      have he1 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                      have hp2 : (2.5 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
                      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
                      linarith
                    exact (Real.log_le_log (by norm_num) h6).trans_eq (Real.log_exp 2)
                  linarith [hzN.2.2.2.2.1]
                have hlz : 0 < Real.log (z : ℝ) :=
                  Real.log_pos (by exact_mod_cast (show 1 < z by omega))
                have := exp_three_ge_twenty.trans (Real.exp_le_exp.mpr hllz)
                rw [Real.exp_log hlz] at this; linarith
              have he2 : Real.exp 2 ≤ 10 := exp_two_le_eight.trans (by norm_num)
              exact he2.trans this
            · exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hz_le_pi)
          have hc_le : (countSys S (Nat.primeCounting (N / m)) : ℝ) ≤
              2 * (Nat.primeCounting (N / m) : ℝ) * FN S w :=
            (hMc _ ((((le_max_right _ _).trans (le_max_left _ _)).trans hzM).trans hz_le_pi)).trans
              (mul_le_mul_of_nonneg_left (FN_GN_tele S hw_le_zpi).1 (by positivity))
          have hpu := primeCounting_upper (show 2 ≤ N / m by omega)
          have hNp_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
          calc (countSys S (Nat.primeCounting (N / m)) : ℝ)
              ≤ 2 * (10 * ((N / m : ℕ) : ℝ) / Real.log ((N / m : ℕ) : ℝ)) * FN S w :=
                hc_le.trans (mul_le_mul_of_nonneg_right (by linarith) (FN_pos S w).le)
            _ ≤ 2 * (10 * ((N : ℝ) / (m : ℝ)) / ((1 / 4) * Real.log (N : ℝ))) * FN S w := by
                apply mul_le_mul_of_nonneg_right _ (FN_pos S w).le
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                calc 10 * ((N / m : ℕ) : ℝ) / Real.log ((N / m : ℕ) : ℝ)
                    ≤ 10 * ((N : ℝ) / (m : ℝ)) / Real.log ((N / m : ℕ) : ℝ) :=
                      div_le_div_of_nonneg_right (by linarith) (by linarith)
                  _ ≤ 10 * ((N : ℝ) / (m : ℝ)) / ((1 / 4) * Real.log (N : ℝ)) :=
                      div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_Nm
            _ = (80 * (N : ℝ) * FN S w / Real.log (N : ℝ)) * (1 / (m : ℝ)) := by field_simp; ring
        have hharm := harmonic_le_log z (by omega)
        have h1logz : 1 + Real.log (z : ℝ) ≤ 2 * (Real.log (N : ℝ) / L ^ 2) := by
          have : 1 ≤ Real.log (N : ℝ) / L ^ 2 := by
            have hln : 0 < Real.log (N : ℝ) :=
              Real.log_pos (by exact_mod_cast (show 1 < N by omega))
            have hc : L ^ 3 / 6 ≤ Real.log (N : ℝ) := by
              rw [← Real.exp_log hln]; exact exp_ge_cube (by linarith)
            rw [one_le_div (by positivity)]; nlinarith
          linarith [hzN.2.2.2.2.2.2]
        calc ∑ m ∈ Icc 1 z, (countSys S (Nat.primeCounting (N / m)) : ℝ)
            ≤ (80 * (N : ℝ) * FN S w / Real.log (N : ℝ)) * ∑ m ∈ Icc 1 z, (1 : ℝ) / (m : ℝ) := by
              rw [mul_sum]; exact sum_le_sum heach
          _ ≤ (80 * (N : ℝ) * FN S w / Real.log (N : ℝ)) * (2 * (Real.log (N : ℝ) / L ^ 2)) :=
              mul_le_mul_of_nonneg_left (hharm.trans h1logz) (div_nonneg (mul_nonneg (by positivity) (FN_pos S w).le) (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))))
          _ = 160 * (N : ℝ) * FN S w / L ^ 2 := by
              have hln : Real.log (N : ℝ) ≠ 0 :=
                (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
              field_simp; ring
      rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) (FN_pos S N))]
      have htot : (goodCount S.mult N (markedUpTo S z) : ℝ) - (countSys S N : ℝ) ≤
          (N : ℝ) * FN S w * (2 * (sN S N - sN S z) + 160 / L ^ 2) := by
        linarith [show 2 * (N : ℝ) * FN S w * (sN S N - sN S z) +
          160 * (N : ℝ) * FN S w / L ^ 2 =
          (N : ℝ) * FN S w * (2 * (sN S N - sN S z) + 160 / L ^ 2) by ring]
      calc (goodCount S.mult N (markedUpTo S z) : ℝ) - (countSys S N : ℝ)
          ≤ (N : ℝ) * FN S w * (2 * (sN S N - sN S z) + 160 / L ^ 2) := htot
        _ = (FN S w / FN S N) * (2 * (sN S N - sN S z) + 160 / L ^ 2) * ((N : ℝ) * FN S N) := by
            have := (FN_pos S N).ne'; field_simp
  simpa [sub_div] using hgc_lim.sub hdef_lim

/-! #### Exact asymptotic `GN S N / log log N → 1` -/

private lemma uExp_le_primeCounting {M₃ : ℕ}
    (hM₃ : ∀ k : ℕ, M₃ ≤ k → Real.sqrt (k : ℝ) ≤ (Nat.primeCounting k : ℝ))
    {t : ℝ} (ht : 10 ≤ t) {k : ℕ} (hM : M₃ ≤ uExp t) (hkt : uExp t ≤ k) :
    uExp (t - 1) ≤ Nat.primeCounting k := by
  have hpk_sq : Real.sqrt (k : ℝ) ≤ (Nat.primeCounting k : ℝ) := hM₃ k (hM.trans hkt)
  have hu3 : 3 ≤ uExp t := (exp_exp_floor_loglog (by linarith)).1
  have hu_lo : Real.exp (Real.exp t) / 2 ≤ (uExp t : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp (Real.exp t))
    have hE2 : (2 : ℝ) ≤ Real.exp (Real.exp t) := by
      linarith [Real.add_one_le_exp (Real.exp t), Real.add_one_le_exp t]
    unfold uExp; linarith
  have hl := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hu_lo
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hEt : Real.exp t = Real.exp 1 * Real.exp (t - 1) := by rw [← Real.exp_add]; congr 1; ring
  have hE1 : 10 ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have h1 : Real.exp (Real.exp (t - 1)) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (Real.exp_nonneg _) (Nat.cast_nonneg k), ← Real.exp_nat_mul]
    calc Real.exp (((2 : ℕ) : ℝ) * Real.exp (t - 1))
        ≤ Real.exp (Real.log (uExp t : ℝ)) := Real.exp_le_exp.mpr (by push_cast; nlinarith)
      _ = (uExp t : ℝ) := Real.exp_log (Nat.cast_pos.mpr (by omega))
      _ ≤ (k : ℝ) := Nat.cast_le.mpr hkt
  exact Nat.floor_le_of_le (h1.trans hpk_sq)

private lemma uExp_loglog_sharp {t ε : ℝ} (ht : 4 ≤ t) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hEt : 4 / ε ≤ Real.exp t) :
    t - ε / 2 ≤ Real.log (Real.log (uExp t : ℝ)) := by
  have hu_lo : Real.exp (Real.exp t) / 2 ≤ (uExp t : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp (Real.exp t))
    have hE2 : (2 : ℝ) ≤ Real.exp (Real.exp t) := by
      linarith [Real.add_one_le_exp (Real.exp t), Real.add_one_le_exp t]
    unfold uExp; linarith
  have hl := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hu_lo
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hm : Real.exp (-ε / 2) * (1 + ε / 2) ≤ 1 := by
    calc Real.exp (-ε / 2) * (1 + ε / 2) ≤ Real.exp (-ε / 2) * Real.exp (ε / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε / 2)]) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h1 : Real.exp (-ε / 2) * Real.exp t ≤ Real.log (uExp t : ℝ) := by
    have hle : Real.exp (-ε / 2) ≤ 1 - ε / 4 := by nlinarith [Real.exp_nonneg (-ε / 2)]
    have h2 := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg t)
    rw [div_le_iff₀ hε] at hEt
    nlinarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h2
  linarith

private noncomputable def gExp (S : PrimeIndexSys) (t : ℝ) : ℝ := GN S (uExp t)

private lemma gExp_mono (S : PrimeIndexSys) : Monotone (gExp S) :=
  fun _ _ h => (FN_GN_tele S (uExp_mono h)).2.1

private lemma gExp_ge_one (S : PrimeIndexSys) (t : ℝ) : 1 ≤ gExp S t := GN_ge_one S (uExp t)

private lemma gExp_pos (S : PrimeIndexSys) (t : ℝ) : 0 < gExp S t :=
  lt_of_lt_of_le zero_lt_one (gExp_ge_one S t)

private lemma gExp_ratio_le_exp (S : PrimeIndexSys) {a b : ℝ} (hab : a ≤ b) :
    gExp S b ≤ gExp S a * Real.exp (2 * (sN S (uExp b) - sN S (uExp a))) := by
  have hexp := (FN_GN_tele S (uExp_mono hab)).2.2.2.1
  change 1 / FN S (uExp b) ≤ (1 / FN S (uExp a)) * _
  rw [one_div_mul_eq_div, div_le_div_iff₀ (FN_pos S (uExp b)) (FN_pos S (uExp a)), one_mul]
  set δ := sN S (uExp b) - sN S (uExp a)
  have hm := mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (2 * δ))
  rw [mul_assoc, ← Real.exp_add, show -2 * δ + 2 * δ = 0 by ring, Real.exp_zero, mul_one] at hm
  rwa [mul_comm]

private lemma exp_half_le_one_add {ε : ℝ} (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) :
    Real.exp (ε / 2) ≤ 1 + ε := by
  have h4 := Real.add_one_le_exp (-(ε / 2))
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg (ε / 2))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
  have h3 : Real.exp (ε / 2) ≤ 1 / (1 - ε / 2) := by rw [le_div_iff₀ (by linarith)]; linarith
  exact h3.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)

private lemma countSys_pk_upper_step (S : PrimeIndexSys) {M₁ M₃ : ℕ} {ε c t : ℝ}
    (hM₁ : ∀ b : ℕ, M₁ ≤ b → dist ((countSys S b : ℝ) / ((b : ℝ) * FN S b)) 1 < ε)
    (hM₃ : ∀ k : ℕ, M₃ ≤ k → Real.sqrt (k : ℝ) ≤ (Nat.primeCounting k : ℝ))
    (hc : 1 + ε ≤ c) (hc0 : 0 ≤ c) (ht : 10 ≤ t)
    (h1 : M₁ ≤ uExp (t - 1)) (h0 : 1 ≤ uExp (t - 1)) (h3 : M₃ ≤ uExp t) :
    ∀ k ∈ Icc (uExp t) (uExp (t + 1)),
      (countSys S (Nat.primeCounting k) : ℝ) ≤
        (c / gExp S (t - 1)) * (Nat.primeCounting k : ℝ) := by
  intro k hk
  have hkt : uExp t ≤ k := (mem_Icc.mp hk).1
  have hum1 : uExp (t - 1) ≤ Nat.primeCounting k := uExp_le_primeCounting hM₃ ht h3 hkt
  have hd := hM₁ (Nat.primeCounting k) (h1.trans hum1)
  rw [Real.dist_eq] at hd
  have hden : 0 < (Nat.primeCounting k : ℝ) * FN S (Nat.primeCounting k) :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (h0.trans hum1))) (FN_pos S _)
  have hlt := (abs_lt.mp hd).2
  rw [div_sub_one hden.ne', div_lt_iff₀ hden] at hlt
  have hup : (countSys S (Nat.primeCounting k) : ℝ) ≤
      c * ((Nat.primeCounting k : ℝ) * FN S (Nat.primeCounting k)) := by
    have := mul_le_mul_of_nonneg_right hc hden.le; linarith
  have hF : FN S (Nat.primeCounting k) ≤ 1 / gExp S (t - 1) := by
    change FN S (Nat.primeCounting k) ≤ 1 / (1 / FN S (uExp (t - 1)))
    rw [one_div_one_div]; exact (FN_GN_tele S hum1).1
  calc (countSys S (Nat.primeCounting k) : ℝ)
      ≤ c * ((Nat.primeCounting k : ℝ) * (1 / gExp S (t - 1))) :=
        hup.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)) hc0)
    _ = (c / gExp S (t - 1)) * (Nat.primeCounting k : ℝ) := by ring

private lemma self_heal_limsup (S : PrimeIndexSys) {ε T₀ : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hT₀ : 20 ≤ T₀)
    (hg_big : ∀ t : ℝ, T₀ ≤ t → 1000 / ε ≤ gExp S t)
    (hstep : ∀ t : ℝ, T₀ ≤ t → gExp S (t + 1) - gExp S t ≤ (gExp S t / gExp S (t - 1)) * (1 + 5 * ε))
    (hbase : gExp S T₀ / gExp S (T₀ - 1) ≤ 100) :
    ∀ᶠ N : ℕ in atTop, GN S N ≤ (1 + 7 * ε) * Real.log (Real.log (N : ℝ)) := by
  have h200 : (ε / 5) * (1000 / ε) = 200 := by
    rw [div_mul_div_comm, mul_comm ε, div_eq_iff (mul_ne_zero (by norm_num) hε.ne')]; ring
  have hbase1 : gExp S (T₀ + 1) - gExp S T₀ ≤ 200 :=
    (hstep T₀ le_rfl).trans ((mul_le_mul hbase (show 1 + 5 * ε ≤ 2 by linarith) (by linarith) (by norm_num)).trans_eq
      (by norm_num))
  have hind : ∀ m : ℕ,
      gExp S (T₀ + 1 + ((m + 1 : ℕ) : ℝ)) - gExp S (T₀ + 1 + (m : ℝ)) ≤ 1 + 6 * ε := by
    intro m; induction m with
    | zero =>
      rw [Nat.cast_zero, add_zero, Nat.cast_one]
      have hs := hstep (T₀ + 1) (by linarith)
      rw [show T₀ + 1 - 1 = T₀ by ring] at hs
      have hg0 := hg_big T₀ le_rfl
      have hg0p := gExp_pos S T₀
      have hrat : gExp S (T₀ + 1) / gExp S T₀ ≤ 1 + ε / 5 := by
        rw [div_le_iff₀ hg0p]
        have := mul_le_mul_of_nonneg_left hg0 (show 0 ≤ ε / 5 by positivity)
        linarith
      exact hs.trans ((mul_le_mul_of_nonneg_right hrat (by linarith)).trans (by nlinarith))
    | succ k ih =>
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hs := hstep (T₀ + 1 + ((k + 1 : ℕ) : ℝ)) (by push_cast; linarith)
      rw [show T₀ + 1 + ((k + 1 : ℕ) : ℝ) - 1 = T₀ + 1 + (k : ℝ) by push_cast; ring,
        show T₀ + 1 + ((k + 1 : ℕ) : ℝ) + 1 = T₀ + 1 + ((k + 2 : ℕ) : ℝ) by push_cast; ring] at hs
      have hgk := hg_big (T₀ + 1 + (k : ℝ)) (by linarith)
      have hrat : gExp S (T₀ + 1 + ((k + 1 : ℕ) : ℝ)) / gExp S (T₀ + 1 + (k : ℝ)) ≤ 1 + ε / 5 := by
        rw [div_le_iff₀ (gExp_pos S _)]
        have := mul_le_mul_of_nonneg_left hgk (show 0 ≤ ε / 5 by positivity)
        linarith
      exact hs.trans ((mul_le_mul_of_nonneg_right hrat (by linarith)).trans (by nlinarith))
  have htele : ∀ M : ℕ, gExp S (T₀ + 1 + (M : ℝ)) ≤ gExp S (T₀ + 1) + (1 + 6 * ε) * (M : ℝ) := by
    intro M; induction M with
    | zero => simp
    | succ k ih => have := hind k; push_cast at this ⊢; linarith
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll.eventually_ge_atTop (max (T₀ + 2) ((gExp S (T₀ + 1) + 4) / ε)),
    eventually_ge_atTop 10] with N hL hN
  set L := Real.log (Real.log (N : ℝ))
  have hLT₀ : T₀ + 2 ≤ L := (le_max_left _ _).trans hL
  have hLbig : (gExp S (T₀ + 1) + 4) / ε ≤ L := (le_max_right _ _).trans hL
  set M : ℕ := ⌈L - (T₀ + 1)⌉₊ + 1
  have hNu : N ≤ uExp (T₀ + 1 + (M : ℝ)) := by
    have hLM : L + 1 ≤ T₀ + 1 + (M : ℝ) := by
      have := Nat.le_ceil (L - (T₀ + 1)); push_cast [M]; linarith
    have heq : (N : ℝ) = Real.exp (Real.exp L) := by
      simp only [L]
      rw [Real.exp_log (Real.log_pos (Nat.one_lt_cast.mpr (by omega))),
        Real.exp_log (Nat.cast_pos.mpr (by omega))]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : Real.exp L + 1 ≤ Real.exp (L + 1) := by
      rw [Real.exp_add]; nlinarith [Real.one_le_exp (show 0 ≤ L by linarith)]
    have h2 : (N : ℝ) + 1 ≤ Real.exp (Real.exp L + 1) := by
      rw [Real.exp_add, ← heq]; nlinarith [show (1 : ℝ) ≤ (N : ℝ) from Nat.one_le_cast.mpr (by omega)]
    exact Nat.le_floor ((show (N : ℝ) ≤ (N : ℝ) + 1 by linarith).trans
      (h2.trans (Real.exp_le_exp.mpr (h1.trans (Real.exp_le_exp.mpr hLM)))))
  have hM_le : (M : ℝ) ≤ L + 2 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ L - (T₀ + 1) by linarith)).le
    push_cast [M]; linarith
  have hεL : gExp S (T₀ + 1) + 4 ≤ ε * L := by rw [div_le_iff₀ hε] at hLbig; linarith
  calc GN S N ≤ gExp S (T₀ + 1 + (M : ℝ)) := (FN_GN_tele S hNu).2.1
    _ ≤ gExp S (T₀ + 1) + (1 + 6 * ε) * (L + 2) :=
        (htele M).trans (add_le_add_right (mul_le_mul_of_nonneg_left hM_le (by linarith)) _)
    _ ≤ (1 + 7 * ε) * L := by nlinarith

private lemma GN_limsup_le_one (S : PrimeIndexSys) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
      ∀ᶠ N : ℕ in atTop, GN S N ≤ (1 + 7 * ε) * Real.log (Real.log (N : ℝ)) := by
  intro ε hε hε8
  obtain ⟨C₃, hC₃, hab⟩ := sN_abel_bounds
  obtain ⟨C₂, hC₂, hm2⟩ := mertens_second_nat
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    ((countSys_equiv_FN S).eventually (Metric.ball_mem_nhds 1 hε))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (FN_decay S)
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp primeCounting_ge_sqrt
  let u := uExp
  let g := gExp S
  have hu_mono : Monotone u := uExp_mono
    -- Pick large T₀
  set M_all : ℕ := max (max M₁ M₂) (max M₃ 20)
  set T₀ : ℝ := max (max 20 (Real.log (2 * (M_all : ℝ) + 20) + 2))
    (max ((1000 / ε) ^ 2 + 2) (Real.log (4 * (C₃ + C₂) / ε + 20) + 2))
  have hT₀20 : 20 ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hu_big : ∀ t : ℝ, T₀ - 1 ≤ t → M_all ≤ u t ∧ 1 / ((u t : ℝ) - 1) ≤ ε ∧
      (C₃ + C₂) / Real.log (u t : ℝ) ≤ ε / 2 ∧ 1000 / ε ≤ g t := by
    intro t ht
    have hpr := exp_exp_floor_loglog (by linarith : 4 ≤ t)
    have _ : 3 ≤ u t := hpr.1
    have hEt : max (2 * (M_all : ℝ) + 20) (4 * (C₃ + C₂) / ε + 20) ≤ Real.exp t := by
      have ht1 : Real.log (2 * (M_all : ℝ) + 20) ≤ t := by
        have := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans_eq (rfl : T₀ = T₀); linarith
      have ht2 : Real.log (4 * (C₃ + C₂) / ε + 20) ≤ t := by
        have := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans_eq (rfl : T₀ = T₀); linarith
      exact max_le ((Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr ht1))
        ((Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr ht2))
    have hlog_ge : (1 / 2) * Real.exp t ≤ Real.log (u t : ℝ) := hpr.2.2.2
    have hut_ge : (M_all : ℝ) + 10 ≤ (u t : ℝ) := by
      have : (M_all : ℝ) + 10 ≤ Real.log (u t : ℝ) := by linarith [le_max_left (2 * (M_all : ℝ) + 20) (4 * (C₃ + C₂) / ε + 20)]
      have h1 : Real.log (u t : ℝ) ≤ (u t : ℝ) :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))).trans (by linarith)
      linarith
    have hM : M_all ≤ u t := by exact_mod_cast (show (M_all : ℝ) ≤ (u t : ℝ) by linarith)
    have hinv : 1 / ((u t : ℝ) - 1) ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      have h2ε : 2 / ε ≤ Real.log (u t : ℝ) := by
        have ha : 4 * (C₃ + C₂) / ε + 20 ≤ Real.exp t := (le_max_right _ _).trans hEt
        have hb : 4 / ε ≤ 4 * (C₃ + C₂) / ε :=
          div_le_div_of_nonneg_right (by linarith) hε.le
        have : 2 / ε = (1 / 2) * (4 / ε) := by ring
        linarith
      have h1 : Real.log (u t : ℝ) ≤ (u t : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))
      have h1ε : 1 / ε ≤ (u t : ℝ) - 1 := by
        have : 0 < 1 / ε := one_div_pos.mpr hε
        have : 2 / ε = 1 / ε + 1 / ε := by ring
        linarith
      rw [div_le_iff₀ hε] at h1ε; linarith
    have hC3 : (C₃ + C₂) / Real.log (u t : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith [show 0 < Real.exp t from Real.exp_pos t])]
      have : 4 * (C₃ + C₂) / ε ≤ Real.exp t := by
        linarith [(le_max_right (2 * (M_all : ℝ) + 20) (4 * (C₃ + C₂) / ε + 20)).trans hEt]
      rw [div_le_iff₀ hε] at this
      nlinarith
    have hg_ge : 1000 / ε ≤ g t := by
      have hd := hM₂ (u t) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
      have hll : (1000 / ε) ^ 2 ≤ Real.log (Real.log (u t : ℝ)) := by
        have := le_trans (le_max_left _ _) (le_max_right _ _) |>.trans_eq (rfl : T₀ = T₀)
        linarith [hpr.2.1]
      have hsq : 1000 / ε ≤ Real.sqrt (Real.log (Real.log (u t : ℝ))) := by
        rw [Real.le_sqrt (by positivity) (by linarith [sq_nonneg (1000 / ε), sq_nonneg (16 / ε)])]; exact hll
      calc 1000 / ε ≤ Real.sqrt (Real.log (Real.log (u t : ℝ))) := hsq
        _ = 1 / (1 / Real.sqrt (Real.log (Real.log (u t : ℝ)))) := by rw [one_div_one_div]
        _ ≤ 1 / FN S (u t) := one_div_le_one_div_of_le (FN_pos S _) hd
        _ = g t := rfl
    exact ⟨hM, hinv, hC3, hg_ge⟩
  -- One-step recurrence: for t ≥ T₀, g (t + 1) - g t ≤ (g t / g (t - 1)) * (1 + 5 * ε)
  have hstep : ∀ t : ℝ, T₀ ≤ t →
      g (t + 1) - g t ≤ (g t / g (t - 1)) * (1 + 5 * ε) := by
    intro t ht
    obtain ⟨hM_m1, _, _, hg_m1⟩ := hu_big (t - 1) (by linarith)
    obtain ⟨hM_t, hinv_t, hC3_t, _⟩ := hu_big t (by linarith)
    have hpr_t := exp_exp_floor_loglog (by linarith : 4 ≤ t)
    have _ : 3 ≤ u t := hpr_t.1
    have hpr_t1 := exp_exp_floor_loglog (by linarith : 4 ≤ t + 1)
    have hup_k : ∀ k ∈ Icc (u t) (u (t + 1)),
        (countSys S (Nat.primeCounting k) : ℝ) ≤
          ((1 + ε) / g (t - 1)) * (Nat.primeCounting k : ℝ) :=
      countSys_pk_upper_step S hM₁ hM₃ le_rfl (by linarith) (by linarith)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_m1)
        (by have := (exp_exp_floor_loglog (by linarith : 4 ≤ t - 1)).1; omega)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_t)
    have hgm1_pos : 0 < g (t - 1) := lt_of_lt_of_le (by positivity) hg_m1
    have hab_up := (hab S (u t) (u (t + 1)) ((1 + ε) / g (t - 1)) hpr_t.1
      (hu_mono (by linarith)) (by positivity) hup_k).1
    -- Sharp lower bound log log u(t) ≥ t - ε / 2
    have hll_t_sharp : t - ε / 2 ≤ Real.log (Real.log (u t : ℝ)) := by
      apply uExp_loglog_sharp (by linarith) hε hε8
      have ht2 : Real.log (4 * (C₃ + C₂) / ε + 20) ≤ t := by
        have : Real.log (4 * (C₃ + C₂) / ε + 20) + 2 ≤ T₀ :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      have ha : 4 * (C₃ + C₂) / ε + 20 ≤ Real.exp t :=
        (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr ht2)
      have hb : 4 / ε ≤ 4 * (C₃ + C₂) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      linarith
    have hs_diff : sN S (u (t + 1)) - sN S (u t) ≤ (1 + ε) * (1 + ε) / g (t - 1) := by
      have hC3' : C₃ / Real.log (u t : ℝ) ≤ ε / 2 :=
        (div_le_div_of_nonneg_right (by linarith) (by linarith [hpr_t.2.2.2, Real.exp_pos t])).trans hC3_t
      have hbr : Real.log (Real.log (u (t + 1) : ℝ)) - Real.log (Real.log (u t : ℝ)) +
        C₃ / Real.log (u t : ℝ) ≤ 1 + ε := by linarith [hpr_t1.2.2.1]
      calc sN S (u (t + 1)) - sN S (u t)
        ≤ ((1 + ε) / g (t - 1)) * (1 + ε) :=
          hab_up.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
      _ = (1 + ε) * (1 + ε) / g (t - 1) := by ring
    have hq_sum : ∑ q ∈ markedIoc S (u t) (u (t + 1)), (1 : ℝ) / ((q : ℝ) - 1) ≤
      (1 + 4 * ε) / g (t - 1) := by
      have h1 : ∑ q ∈ markedIoc S (u t) (u (t + 1)), (1 : ℝ) / ((q : ℝ) - 1) ≤
        (1 + ε) * (sN S (u (t + 1)) - sN S (u t)) := by
        rw [sN_sub S (hu_mono (by linarith)), mul_sum]
        apply sum_le_sum; intro q hq
        have hqgt : u t < q := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        have hq_ge : (u t : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqgt.le
        have hut3 : (3 : ℝ) ≤ (u t : ℝ) := Nat.ofNat_le_cast.mpr hpr_t.1
        have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
        have hqinv : 1 ≤ ε * ((q : ℝ) - 1) := by
          have hle : 1 / ((q : ℝ) - 1) ≤ ε :=
            (one_div_le_one_div_of_le (by linarith) (by linarith)).trans hinv_t
          rwa [div_le_iff₀ hqm1] at hle
        rw [mul_one_div, div_le_div_iff₀ hqm1 hqpos]
        linarith
      calc ∑ q ∈ markedIoc S (u t) (u (t + 1)), (1 : ℝ) / ((q : ℝ) - 1)
          ≤ (1 + ε) * ((1 + ε) * (1 + ε) / g (t - 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left hs_diff (by linarith))
        _ ≤ (1 + 4 * ε) / g (t - 1) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) hgm1_pos.le
    have htele := (FN_GN_tele S (hu_mono (by linarith : t ≤ t + 1))).2.2.2.2.1
    have hG_ineq : g (t + 1) - g t ≤ g (t + 1) * ((1 + 4 * ε) / g (t - 1)) :=
      htele.trans (mul_le_mul_of_nonneg_left hq_sum (gExp_pos S (t + 1)).le)
    set α := (1 + 4 * ε) / g (t - 1)
    have hα_le : α ≤ ε / 500 := by
      simp only [α]
      rw [div_le_iff₀ hgm1_pos]
      have : (1 + 4 * ε) ≤ 2 := by linarith
      have : (ε / 500) * (1000 / ε) = 2 := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hg_m1 (show 0 ≤ ε / 500 by positivity)]
    have hgt1_le : g (t + 1) ≤ g t / (1 - α) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    calc g (t + 1) - g t ≤ (g t / (1 - α)) * α :=
        hG_ineq.trans (mul_le_mul_of_nonneg_right hgt1_le (by positivity))
      _ = (g t / g (t - 1)) * ((1 + 4 * ε) / (1 - α)) := by simp only [α]; ring
      _ ≤ (g t / g (t - 1)) * (1 + 5 * ε) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (gExp_pos S t).le hgm1_pos.le)
        rw [div_le_iff₀ (by linarith)]; nlinarith
  -- Self-healing base step: g T₀ ≤ 100 * g (T₀ - 1), so g (T₀ + 1) - g T₀ ≤ 200,
  -- and by induction for all m ≥ 1: g (T₀ + m + 1) - g (T₀ + m) ≤ 1 + 6 * ε.
  have hbase_ratio : g T₀ / g (T₀ - 1) ≤ 100 := by
    have h1 := (FN_GN_tele S (hu_mono (by linarith : T₀ - 1 ≤ T₀))).2.2.2.1
    have hs_le : sN S (u T₀) - sN S (u (T₀ - 1)) ≤ 2 := by
      have hm := (abs_le.mp (hm2 (u (T₀ - 1)) (u T₀)
        (exp_exp_floor_loglog (by linarith)).1 (hu_mono (by linarith)))).2
      have hpr0 := exp_exp_floor_loglog (by linarith : 4 ≤ T₀ - 1)
      have hpr1 := exp_exp_floor_loglog (by linarith : 4 ≤ T₀)
      have hsub : sN S (u T₀) - sN S (u (T₀ - 1)) ≤
          ∑ p ∈ primesIoc (u (T₀ - 1)) (u T₀), (1 : ℝ) / (p : ℝ) := by
        rw [sN_sub S (hu_mono (by linarith)), markedIoc]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun q _ _ => one_div_nonneg.mpr (Nat.cast_nonneg q)
      have hC2 : C₂ / Real.log (u (T₀ - 1) : ℝ) ≤ 1 / 2 := by
        have := (hu_big (T₀ - 1) le_rfl).2.2.1
        have hle : C₂ / Real.log (u (T₀ - 1) : ℝ) ≤ (C₃ + C₂) / Real.log (u (T₀ - 1) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith [hpr0.2.2.2, Real.exp_pos (T₀ - 1)])
        linarith
      linarith [hpr0.2.1, hpr1.2.2.1]
    have _ := h1
    have hrat : g T₀ / g (T₀ - 1) ≤ Real.exp (2 * (sN S (u T₀) - sN S (u (T₀ - 1)))) :=
      (div_le_iff₀ (gExp_pos S (T₀ - 1))).mpr (by
        rw [mul_comm]; exact gExp_ratio_le_exp S (by linarith))
    have he4 : Real.exp 4 ≤ 100 := exp_four_le_sixty.trans (by norm_num)
    exact hrat.trans ((Real.exp_le_exp.mpr (by linarith)).trans he4)
  exact self_heal_limsup S hε hε8 hT₀20 (fun t ht => (hu_big t (by linarith)).2.2.2) hstep hbase_ratio

private lemma sigN_tendsto_atTop (S : PrimeIndexSys) :
    Tendsto (sigN S) atTop atTop := by
  rw [tendsto_atTop]; intro B
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [FN_decay S, hll.eventually_ge_atTop (Real.exp (4 * max B 1) + 1)] with N hd hL
  have hpr := markedUpTo_prime S N
  have hF_lo : Real.exp (-2 * sigN S N) ≤ FN S N := by
    calc Real.exp (-2 * sigN S N) ≤ Real.exp (-2 * sN S N) :=
        Real.exp_le_exp.mpr (by have hle : sN S N ≤ sigN S N := sumR_le_sigR S.mult hpr; linarith)
      _ ≤ prodR (markedUpTo S N) := (prodR_exp_bounds hpr).1
      _ ≤ FN S N := le_mul_of_one_le_right (prodR_pos hpr).le (by linarith [sigR_nonneg S.mult hpr])
  have hsq : Real.exp (2 * max B 1) < Real.sqrt (Real.log (Real.log (N : ℝ))) := by
    rw [Real.lt_sqrt (Real.exp_nonneg _), ← Real.exp_nat_mul]
    exact lt_of_lt_of_le (by push_cast; rw [show 2 * (2 * max B 1) = 4 * max B 1 by ring]; linarith) hL
  have hlt : Real.exp (-2 * sigN S N) < Real.exp (-2 * max B 1) := by
    calc Real.exp (-2 * sigN S N) ≤ 1 / Real.sqrt (Real.log (Real.log (N : ℝ))) := hF_lo.trans hd
      _ < 1 / Real.exp (2 * max B 1) := one_div_lt_one_div_of_lt (Real.exp_pos _) hsq
      _ = Real.exp (-2 * max B 1) := by rw [one_div, ← Real.exp_neg, neg_mul]
  have := Real.exp_lt_exp.mp hlt
  linarith [le_max_left B 1]

private lemma countSys_pk_lower_step (S : PrimeIndexSys) {M₁ M₃ : ℕ} {ε t : ℝ}
    (hM₁ : ∀ b : ℕ, M₁ ≤ b → dist ((countSys S b : ℝ) / ((b : ℝ) * FN S b)) 1 < ε)
    (hM₃ : ∀ k : ℕ, M₃ ≤ k → Real.sqrt (k : ℝ) ≤ (Nat.primeCounting k : ℝ))
    (hε1 : ε ≤ 1) (ht : 10 ≤ t)
    (h1 : M₁ ≤ uExp (t - 1)) (h0 : 1 ≤ uExp (t - 1)) (h3 : M₃ ≤ uExp t) :
    ∀ k ∈ Icc (uExp t) (uExp (t + 1)),
      ((1 - ε) / gExp S (t + 1)) * (Nat.primeCounting k : ℝ) ≤
      (countSys S (Nat.primeCounting k) : ℝ) := by
  intro k hk
  have hum1 : uExp (t - 1) ≤ Nat.primeCounting k :=
    uExp_le_primeCounting hM₃ ht h3 (mem_Icc.mp hk).1
  have hd := hM₁ (Nat.primeCounting k) (h1.trans hum1)
  rw [Real.dist_eq] at hd
  have hden : 0 < (Nat.primeCounting k : ℝ) * FN S (Nat.primeCounting k) :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (h0.trans hum1))) (FN_pos S _)
  have hgt := (abs_lt.mp hd).1
  rw [div_sub_one hden.ne', lt_div_iff₀ hden] at hgt
  have hpk_le : Nat.primeCounting k ≤ uExp (t + 1) :=
    (primeCounting_le_self k).trans (mem_Icc.mp hk).2
  have hF : 1 / gExp S (t + 1) ≤ FN S (Nat.primeCounting k) := by
    change 1 / (1 / FN S (uExp (t + 1))) ≤ FN S (Nat.primeCounting k)
    rw [one_div_one_div]; exact (FN_GN_tele S hpk_le).1
  calc ((1 - ε) / gExp S (t + 1)) * (Nat.primeCounting k : ℝ)
      = (1 - ε) * ((Nat.primeCounting k : ℝ) * (1 / gExp S (t + 1))) := by ring
    _ ≤ (1 - ε) * ((Nat.primeCounting k : ℝ) * FN S (Nat.primeCounting k)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)) (by linarith)
    _ ≤ (countSys S (Nat.primeCounting k) : ℝ) := by linarith

private lemma tail_liminf (S : PrimeIndexSys) {ε T₀ : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hT₀ : 40 ≤ T₀)
    (hstep_lo : ∀ t : ℝ, T₀ ≤ t → 1 - 6 * ε ≤ gExp S (t + 1) - gExp S t) :
    ∀ᶠ N : ℕ in atTop, (1 - 7 * ε) * Real.log (Real.log (N : ℝ)) ≤ GN S N := by
  have htele_lo : ∀ M : ℕ, (1 - 6 * ε) * (M : ℝ) ≤ gExp S (T₀ + (M : ℝ)) := by
    intro M; induction M with
    | zero => simp; linarith [gExp_ge_one S T₀]
    | succ k ih =>
      have hst := hstep_lo (T₀ + (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have harg : T₀ + (k : ℝ) + 1 = T₀ + ((k + 1 : ℕ) : ℝ) := by rw [Nat.cast_succ]; ring
      rw [harg] at hst
      have hl : (1 - 6 * ε) * ((k + 1 : ℕ) : ℝ) = (1 - 6 * ε) * (k : ℝ) + (1 - 6 * ε) := by
        rw [Nat.cast_succ]; ring
      linarith
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll.eventually_ge_atTop (max (T₀ + 2) ((T₀ + 2) / ε)),
    eventually_ge_atTop 10] with N hL hN
  set L := Real.log (Real.log (N : ℝ))
  have hLT₀ : T₀ + 2 ≤ L := (le_max_left _ _).trans hL
  have hLbig : (T₀ + 2) / ε ≤ L := (le_max_right _ _).trans hL
  set M : ℕ := ⌊L - T₀⌋₊
  have huN : uExp (T₀ + (M : ℝ)) ≤ N := by
    have hML : T₀ + (M : ℝ) ≤ L := by linarith [Nat.floor_le (show 0 ≤ L - T₀ by linarith)]
    have heq : Real.exp (Real.exp L) = (N : ℝ) := by
      simp only [L]
      rw [Real.exp_log (Real.log_pos (Nat.one_lt_cast.mpr (by omega))),
        Real.exp_log (Nat.cast_pos.mpr (by omega))]
    exact Nat.floor_le_of_le (heq ▸ Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hML))
  have hM_ge : L - T₀ - 1 ≤ (M : ℝ) := by linarith [(Nat.lt_floor_add_one (L - T₀)).le]
  have hεL : T₀ + 2 ≤ ε * L := by rw [div_le_iff₀ hε] at hLbig; linarith
  calc (1 - 7 * ε) * L ≤ (1 - 6 * ε) * (L - T₀ - 1) := by nlinarith
    _ ≤ (1 - 6 * ε) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge (by linarith)
    _ ≤ gExp S (T₀ + (M : ℝ)) := htele_lo M
    _ ≤ GN S N := (FN_GN_tele S huN).2.1

private lemma liminf_rat_finish (S : PrimeIndexSys) {ε t : ℝ}
    (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (ht : uExp t ≤ uExp (t + 1))
    (hsig : 1 - ε ≤ sigN S (uExp t) / (1 + sigN S (uExp t)))
    (hs_lo : (1 - 3 * ε) / gExp S (t + 1) ≤ sN S (uExp (t + 1)) - sN S (uExp t))
    (hs_u : sN S (uExp (t + 1)) - sN S (uExp t) ≤ ε / 4) :
    1 - 6 * ε ≤ gExp S (t + 1) - gExp S t := by
  have hgt_pos := gExp_pos S t
  have hgt1_pos := gExp_pos S (t + 1)
  have hrat_ub : gExp S (t + 1) ≤ (1 + ε) * gExp S t := by
    have h1 := gExp_ratio_le_exp S (show t ≤ t + 1 by linarith)
    have h2 : Real.exp (2 * (sN S (uExp (t + 1)) - sN S (uExp t))) ≤ 1 + ε :=
      (Real.exp_le_exp.mpr (by linarith)).trans (exp_half_le_one_add hε0 hε8)
    linarith [mul_le_mul_of_nonneg_left h2 hgt_pos.le]
  have htele_lo := (FN_GN_tele S ht).2.2.2.2.2
  have hσ0 : 0 ≤ sigN S (uExp t) := sigR_nonneg S.mult (markedUpTo_prime S (uExp t))
  have hprod : gExp S t * (1 - ε) * ((1 - 3 * ε) / gExp S (t + 1)) ≤ gExp S (t + 1) - gExp S t :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hsig hgt_pos.le) hs_lo
      (div_nonneg (by linarith) hgt1_pos.le)
      (mul_nonneg hgt_pos.le (div_nonneg hσ0 (by linarith)))).trans htele_lo
  have hrat : 1 - 6 * ε ≤ gExp S t * (1 - ε) * ((1 - 3 * ε) / gExp S (t + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ hgt1_pos]
    have hpoly : (1 - 6 * ε) * (1 + ε) ≤ (1 - ε) * (1 - 3 * ε) := by nlinarith
    calc (1 - 6 * ε) * gExp S (t + 1) ≤ (1 - 6 * ε) * ((1 + ε) * gExp S t) :=
        mul_le_mul_of_nonneg_left hrat_ub (by linarith)
      _ = ((1 - 6 * ε) * (1 + ε)) * gExp S t := by ring
      _ ≤ ((1 - ε) * (1 - 3 * ε)) * gExp S t := mul_le_mul_of_nonneg_right hpoly hgt_pos.le
      _ = gExp S t * (1 - ε) * (1 - 3 * ε) := by ring
  exact hrat.trans hprod

private lemma GN_liminf_ge_one (S : PrimeIndexSys) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
      ∀ᶠ N : ℕ in atTop, (1 - 7 * ε) * Real.log (Real.log (N : ℝ)) ≤ GN S N := by
  intro ε hε hε8
  obtain ⟨C₃, hC₃, hab⟩ := sN_abel_bounds
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    ((countSys_equiv_FN S).eventually (Metric.ball_mem_nhds 1 hε))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (GN_limsup_le_one S (1 / 8) (by norm_num) le_rfl)
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp (primeCounting_ge_sqrt)
  obtain ⟨M₄, hM₄⟩ := eventually_atTop.mp
    ((sigN_tendsto_atTop S).eventually_ge_atTop (1 / ε))
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.mp (FN_decay S)
  let u := uExp
  let g := gExp S
  have hu_mono : Monotone u := uExp_mono
  set M_all : ℕ := max (max (max M₁ M₂) (max M₃ M₄)) (max M₅ 20)
  set T₀ : ℝ := max (max 40 (Real.log (2 * (M_all : ℝ) + 20) + 2))
    (max ((16 / ε) ^ 2 + 2) (20 * C₃ / ε + 20))
  have hstep_lo : ∀ t : ℝ, T₀ ≤ t → 1 - 6 * ε ≤ g (t + 1) - g t := by
    intro t ht
    have ht40 : 40 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have hpr_t := exp_exp_floor_loglog (by linarith : 4 ≤ t)
    have _ : 3 ≤ u t := hpr_t.1
    have hpr_t1 := exp_exp_floor_loglog (by linarith : 4 ≤ t + 1)
    have hpr_tm1 := exp_exp_floor_loglog (by linarith : 4 ≤ t - 1)
    have hT₀40 : 40 ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hu_M : ∀ s : ℝ, T₀ - 1 ≤ s → M_all ≤ u s := fun s hs => by
      have hpr := exp_exp_floor_loglog (by linarith : 4 ≤ s)
      have _ : 3 ≤ u s := hpr.1
      have hs1 : Real.log (2 * (M_all : ℝ) + 20) ≤ s := by
        have : Real.log (2 * (M_all : ℝ) + 20) + 2 ≤ T₀ :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      have hEs : 2 * (M_all : ℝ) + 20 ≤ Real.exp s :=
        (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hs1)
      have h1 : Real.log (u s : ℝ) ≤ (u s : ℝ) :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))).trans (by linarith)
      exact_mod_cast (show (M_all : ℝ) ≤ (u s : ℝ) by linarith [hpr.2.2.2])
    have hMt := hu_M t (by linarith)
    have hMtm1 := hu_M (t - 1) (by linarith)
    have hMt1 := hu_M (t + 1) (by linarith)
    have hsig_frac : 1 - ε ≤ sigN S (u t) / (1 + sigN S (u t)) := by
      have hs : 1 / ε ≤ sigN S (u t) := hM₄ (u t)
        ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hMt)
      have hs0 : 0 < 1 + sigN S (u t) := by linarith [show 0 < 1 / ε by positivity]
      rw [le_div_iff₀ hs0]
      have : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
      nlinarith [mul_le_mul_of_nonneg_left hs hε.le]
    have hgt1_ub : g (t + 1) ≤ 2 * (t + 1) := by
      have hm := hM₂ (u (t + 1))
        ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hMt1)
      have : (1 + 7 * (1 / 8 : ℝ)) ≤ 2 := by norm_num
      exact hm.trans (by nlinarith [hpr_t1.2.2.1])
    have hgt1_pos : 0 < g (t + 1) := lt_of_lt_of_le one_pos (GN_ge_one S _)
    have hlo_k : ∀ k ∈ Icc (u t) (u (t + 1)),
        ((1 - ε) / g (t + 1)) * (Nat.primeCounting k : ℝ) ≤ (countSys S (Nat.primeCounting k) : ℝ) :=
      countSys_pk_lower_step S hM₁ hM₃ (by linarith) (by linarith)
        ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hMtm1)
        (by have := hpr_tm1.1; omega)
        ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hMt)
    -- Bound C₃ / log (u t) ≤ ε / (8 * (t + 1))
    have hC3_tiny : C₃ / Real.log (u t : ℝ) ≤ ε / (8 * (t + 1)) := by
      rw [div_le_iff₀ (by linarith [hpr_t.2.2.2, Real.exp_pos t])]
      have hc := exp_ge_cube (show 0 ≤ t by linarith)
      have ht_c : 20 * C₃ / ε ≤ t := by
        have : 20 * C₃ / ε + 20 ≤ T₀ := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      rw [div_le_iff₀ hε] at ht_c
      have h1 : 16 * C₃ * (t + 1) ≤ ε * Real.exp t := by
        have : 16 * C₃ * (t + 1) ≤ (20 * C₃) * t := by nlinarith
        have : (20 * C₃) * t ≤ (t * ε) * t := mul_le_mul_of_nonneg_right ht_c (by linarith)
        have : t ^ 2 ≤ Real.exp t := by nlinarith [sq_nonneg t]
        nlinarith
      have h2 : C₃ ≤ (ε / (8 * (t + 1))) * ((1 / 2) * Real.exp t) := by
        have htp : 0 < 16 * (t + 1) := by linarith
        have heq : (ε / (8 * (t + 1))) * ((1 / 2) * Real.exp t) =
            (ε * Real.exp t) / (16 * (t + 1)) := by
          rw [one_div_mul_eq_div, div_mul_div_comm, show 8 * (t + 1) * 2 = 16 * (t + 1) by ring]
        rw [heq, le_div_iff₀ htp]
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left hpr_t.2.2.2 (by positivity))
    -- Sharp log log u(t+1) ≥ t + 1 - ε / 2
    have hll_t1 : t + 1 - ε / 2 ≤ Real.log (Real.log (u (t + 1) : ℝ)) := by
      apply uExp_loglog_sharp (by linarith) hε hε8
      have h1 : 20 * C₃ / ε ≤ t := by
        have : 20 * C₃ / ε + 20 ≤ T₀ := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      have h2 : 4 / ε ≤ 20 * C₃ / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      linarith [Real.add_one_le_exp (t + 1)]
    have hab_lo := (hab S (u t) (u (t + 1)) 1 hpr_t.1 (hu_mono (by linarith)) zero_le_one
      (fun k _ => by rw [one_mul]; exact Nat.cast_le.mpr (countSys_le_self S (Nat.primeCounting k)))).2
      ((1 - ε) / g (t + 1)) (div_nonneg (by linarith) hgt1_pos.le) hlo_k
    have hs_lo : (1 - 3 * ε) / g (t + 1) ≤ sN S (u (t + 1)) - sN S (u t) := by
      have herr1 : C₃ / Real.log (u t : ℝ) ≤ ε / 2 :=
        hC3_tiny.trans (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith))
      have herr2 : C₃ / Real.log (u t : ℝ) ≤ ε / g (t + 1) :=
        hC3_tiny.trans (div_le_div_of_nonneg_left hε.le hgt1_pos (by linarith))
      have _ := herr1; have _ := herr2
      have hbr : 1 - ε ≤ Real.log (Real.log (u (t + 1) : ℝ)) - Real.log (Real.log (u t : ℝ)) -
        C₃ / Real.log (u t : ℝ) := by linarith [hpr_t.2.2.1]
      have h1 : ((1 - ε) / g (t + 1)) * (1 - ε) - ε / g (t + 1) ≤ sN S (u (t + 1)) - sN S (u t) := by
        have hpos_c : 0 ≤ (1 - ε) / g (t + 1) := div_nonneg (by linarith) hgt1_pos.le
        have hmul := mul_le_mul_of_nonneg_left hbr hpos_c
        linarith
      have h2 : (1 - 3 * ε) / g (t + 1) ≤ ((1 - ε) / g (t + 1)) * (1 - ε) - ε / g (t + 1) := by
        have : ((1 - ε) / g (t + 1)) * (1 - ε) - ε / g (t + 1) =
            ((1 - ε) * (1 - ε) - ε) / g (t + 1) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith) hgt1_pos.le
      exact h2.trans h1
    -- Bound g(t+1) - g(t) ≤ 4 from crude upper bound:
    -- Bound g(t+1) / g(t) ≤ 1 + ε via FN_GN_tele upper bound on (u t, u(t+1)]:
    have hs_u : sN S (u (t + 1)) - sN S (u t) ≤ ε / 4 := by
      have hup_k : ∀ k ∈ Icc (u t) (u (t + 1)),
        (countSys S (Nat.primeCounting k) : ℝ) ≤
          (2 / g (t - 1)) * (Nat.primeCounting k : ℝ) :=
        countSys_pk_upper_step S hM₁ hM₃ (by linarith) (by norm_num) (by linarith)
          ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hMtm1)
          (by have := hpr_tm1.1; omega)
          ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hMt)
      have hgm1_ge : 16 / ε ≤ g (t - 1) := by
        have hd := hM₅ (u (t - 1)) (((le_max_left _ _).trans (le_max_right _ _)).trans hMtm1)
        have hll : (16 / ε) ^ 2 ≤ Real.log (Real.log (u (t - 1) : ℝ)) := by
          have : (16 / ε) ^ 2 + 2 ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
          linarith [hpr_tm1.2.1]
        have hsq : 16 / ε ≤ Real.sqrt (Real.log (Real.log (u (t - 1) : ℝ))) := by
          rw [Real.le_sqrt (by positivity) (by linarith [sq_nonneg (1000 / ε), sq_nonneg (16 / ε)])]; exact hll
        exact hsq.trans ((by rw [one_div_one_div] :
          Real.sqrt (Real.log (Real.log (u (t - 1) : ℝ))) =
            1 / (1 / Real.sqrt (Real.log (Real.log (u (t - 1) : ℝ))))).trans_le
          (one_div_le_one_div_of_le (FN_pos S _) hd))
      have hgm1_pos : 0 < g (t - 1) := lt_of_lt_of_le (by positivity) hgm1_ge
      have hab_u := (hab S (u t) (u (t + 1)) (2 / g (t - 1)) hpr_t.1 (hu_mono (by linarith))
        (div_nonneg (by norm_num) hgm1_pos.le) hup_k).1
      have hbr : Real.log (Real.log (u (t + 1) : ℝ)) - Real.log (Real.log (u t : ℝ)) +
          C₃ / Real.log (u t : ℝ) ≤ 2 := by
        have hεt : ε / (8 * (t + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith [hpr_t.2.1, hpr_t1.2.2.1, hC3_tiny]
      calc sN S (u (t + 1)) - sN S (u t) ≤ (2 / g (t - 1)) * 2 :=
            hab_u.trans (mul_le_mul_of_nonneg_left hbr (div_nonneg (by norm_num) hgm1_pos.le))
        _ = 4 / g (t - 1) := by ring
        _ ≤ 4 / (16 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hgm1_ge
        _ = ε / 4 := by rw [div_div_eq_mul_div]; ring
    exact liminf_rat_finish S hε.le hε8 (hu_mono (by linarith)) hsig_frac hs_lo hs_u
  exact tail_liminf S hε hε8 (le_trans (le_max_left _ _) (le_max_left _ _)) hstep_lo

private lemma countSys_asymptotic (S : PrimeIndexSys) :
    Tendsto (fun N : ℕ =>
      (countSys S N : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ)) atTop (nhds 1) := by
  have hG : Tendsto (fun N : ℕ => GN S N / Real.log (Real.log (N : ℝ))) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    set ε := min (δ / 8) (1 / 8)
    have hε : 0 < ε := by positivity
    have hε8 : ε ≤ 1 / 8 := min_le_right _ _
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((GN_limsup_le_one S ε hε hε8).and
        ((GN_liminf_ge_one S ε hε hε8).and (hll.eventually_ge_atTop 1)))
    refine ⟨N₀, fun N hN => ?_⟩
    rcases hN₀ N hN with ⟨hup, hlo, hL1⟩
    rw [Real.dist_eq, abs_lt]
    have hδ' : 7 * ε < δ := by have : ε ≤ δ / 8 := min_le_left _ _; linarith
    refine ⟨?_, ?_⟩
    · have : 1 - 7 * ε ≤ GN S N / Real.log (Real.log (N : ℝ)) :=
        (le_div_iff₀ (by linarith)).mpr hlo
      linarith
    · have : GN S N / Real.log (Real.log (N : ℝ)) ≤ 1 + 7 * ε :=
        (div_le_iff₀ (by linarith)).mpr hup
      linarith
  have hF : Tendsto (fun N : ℕ => FN S N * Real.log (Real.log (N : ℝ))) atTop (nhds 1) := by
    have hinv := hG.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards with N
    change (1 / FN S N / Real.log (Real.log (N : ℝ)))⁻¹ = FN S N * Real.log (Real.log (N : ℝ))
    have := (FN_pos S N).ne'; field_simp
  have hprod := (countSys_equiv_FN S).mul hF
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hF0 := (FN_pos S N).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-! ### Part 5: Inverting `countSys S (u n) = n` to obtain `u n ~ n log log n` and `a n / b n → 1` -/

private lemma seq_asymptotic (S : PrimeIndexSys) (u : ℕ → ℕ)
    (hu : ∀ n : ℕ, 1 ≤ n → countSys S (u n) = n ∧ n ≤ u n) :
    Tendsto (fun n : ℕ =>
      (u n : ℝ) / ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop (nhds 1) := by
  have hu_top : Tendsto u atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    exact ⟨max b 1, fun n hn => ((le_max_left b 1).trans hn).trans (hu n ((le_max_right b 1).trans hn)).2⟩
  have hcomp := (countSys_asymptotic S).comp hu_top
  have h1 : Tendsto (fun n : ℕ =>
      (n : ℝ) * Real.log (Real.log (u n : ℝ)) / (u n : ℝ)) atTop (nhds 1) := by
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply]
    rw [(hu n hn).1]
  have h1_inv : Tendsto (fun n : ℕ =>
      (u n : ℝ) / ((n : ℝ) * Real.log (Real.log (u n : ℝ)))) atTop (nhds 1) := by
    simpa using h1.inv₀ one_ne_zero
  -- Show log log (u n) / log log n → 1
  have hll_ratio : Tendsto (fun n : ℕ =>
      Real.log (Real.log (u n : ℝ)) / Real.log (Real.log (n : ℝ))) atTop (nhds 1) := by
    have hll : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hup_fn : Tendsto (fun n : ℕ =>
        1 + Real.log 4 / Real.log (Real.log (n : ℝ))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hll)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_fn ?_ ?_
    · filter_upwards [hll.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hL hn
      rw [one_le_div (by linarith)]
      exact Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (hu n (by omega)).2))
    · filter_upwards [h1_inv.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
        hll.eventually_ge_atTop 4, eventually_ge_atTop 10] with n hub hL hn
      have hun : n ≤ u n := (hu n (by omega)).2
      have hlog_un : 0 < Real.log (u n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < u n by omega))
      have hll_un : 4 ≤ Real.log (Real.log (u n : ℝ)) :=
        hL.trans (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hun)))
      have hun_le : (u n : ℝ) ≤ 2 * ((n : ℝ) * Real.log (Real.log (u n : ℝ))) :=
        (div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith))).mp hub |>.le
      have hlog_le : Real.log (u n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
        have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hun_le
        rw [Real.log_mul (by norm_num) (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)).ne',
          Real.log_mul (Nat.cast_pos.mpr (by omega)).ne' (by linarith)] at hl
        have hlogn : 2 ≤ Real.log (n : ℝ) := by
          have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
          linarith [Real.add_one_le_exp (Real.log (Real.log (n : ℝ))), Real.exp_log this]
        have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
        have hlll : Real.log (Real.log (Real.log (u n : ℝ))) ≤ (1 / 2) * Real.log (u n : ℝ) := by
          have h1 : Real.log (Real.log (Real.log (u n : ℝ))) ≤ Real.log (Real.log (u n : ℝ)) :=
            (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          have h2 : 2 * Real.log (Real.log (u n : ℝ)) ≤ Real.log (u n : ℝ) := by
            have hs := exp_ge_sq_half (show 0 ≤ Real.log (Real.log (u n : ℝ)) by linarith)
            rw [Real.exp_log hlog_un] at hs
            nlinarith
          linarith
        linarith
      have hll_le : Real.log (Real.log (u n : ℝ)) ≤ Real.log 4 + Real.log (Real.log (n : ℝ)) := by
        have := Real.log_le_log hlog_un hlog_le
        rwa [Real.log_mul (by norm_num)
          (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'] at this
      rw [div_le_iff₀ (by linarith)]
      have : (1 + Real.log 4 / Real.log (Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ)) =
          Real.log (Real.log (n : ℝ)) + Real.log 4 := by
        field_simp
      linarith
  have hprod := h1_inv.mul hll_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hL hn
  have hll_un : 0 < Real.log (Real.log (u n : ℝ)) := lt_of_lt_of_le zero_lt_one
    (hL.trans (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (hu n (by omega)).2))))
  have hll_n : Real.log (Real.log (n : ℝ)) ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hllu0 : Real.log (Real.log (u n : ℝ)) ≠ 0 := hll_un.ne'
  field_simp

private theorem main_proof :
    Tendsto (fun n : ℕ => (genDistinct n : ℝ) / (genMult n : ℝ))
      atTop (nhds 1) := by
  have ha := seq_asymptotic sysA genDistinct fun _ hn => countSys_a hn
  have hb := seq_asymptotic sysB genMult fun _ hn => countSys_b hn
  have hdiv := ha.div hb one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hL hn
  have hd : (n : ℝ) * Real.log (Real.log (n : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by linarith)
  exact div_div_div_cancel_right₀ hd _ _

private theorem target_proof :
    Tendsto (fun n : ℕ => (b n : ℝ) / (a n : ℝ)) atTop (nhds 1) := by
  refine main_proof.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [a_eq_genMult hn, b_eq_genDistinct hn]

/-! ### Steps oeis-a331784.R1.H1 and R1.H2 (added by proverK1q; everything above is the merged
root proof verbatim). A predicate satisfying the recursive characterization of either hypothesis
agrees with `sysB.mem` (multiplicity) or `sysA.mem` (distinct), by strong induction since
`π p < n` for `p ∣ n`; then `countSys_asymptotic` gives the asymptotic equivalence. -/

theorem K1q_len_eq_sum (k : ℕ) (R : ℕ → Prop) [DecidablePred R] :
    (k.primeFactorsList.filter (fun p => decide (R (Nat.primeCounting p)))).length =
      ∑ p ∈ k.primeFactors.filter (fun p => R (Nat.primeCounting p)), k.factorization p := by
  let l := k.primeFactorsList.filter (fun p => decide (R (Nat.primeCounting p)))
  have hset : (l : Multiset ℕ).toFinset = k.primeFactors.filter (fun p => R (Nat.primeCounting p)) := by
    ext p
    change p ∈ l.toFinset ↔ _
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter,
      Nat.mem_primeFactors_iff_mem_primeFactorsList]
  change l.length = _
  calc
    _ = ∑ p ∈ (l : Multiset ℕ).toFinset, (l : Multiset ℕ).count p :=
      (Multiset.toFinset_sum_count_eq _).symm
    _ = _ := by
      rw [hset]
      apply sum_congr rfl
      intro p hp
      rw [Multiset.coe_count, ← Nat.primeFactorsList_count_eq]
      exact List.count_filter (by simpa only [decide_eq_true_eq] using (mem_filter.mp hp).2)

open scoped Classical in
theorem K1q_R1H1_mem {P : ℕ → Prop}
    (hP : ∀ n : ℕ, P n ↔ 0 < n ∧
      (n.primeFactorsList.filter (fun p => P p.primeCounting)).length ≤ 1) :
    ∀ m, P m ↔ sysB.mem m = true := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih
  · rw [hP m]
    by_cases hm : 0 < m
    · rw [sysB.spec_true rfl m hm, K1q_len_eq_sum m P]
      have hcongr : m.primeFactors.filter (fun p => P (Nat.primeCounting p)) =
          m.primeFactors.filter (fun p => sysB.mem (Nat.primeCounting p) = true) :=
        filter_congr (fun p hp => ih _ (primeCounting_lt_of_mem_primeFactors hp))
      rw [hcongr]
      exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [sysB.mem_zero]

open scoped Classical in
theorem K1q_R1H2_mem {P : ℕ → Prop}
    (hP : ∀ n : ℕ, P n ↔ 0 < n ∧
      (n.primeFactors.filter (fun p => P p.primeCounting)).card ≤ 1) :
    ∀ m, P m ↔ sysA.mem m = true := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih
  · rw [hP m]
    by_cases hm : 0 < m
    · rw [sysA.spec_false rfl m hm]
      have hcongr : m.primeFactors.filter (fun p => P (Nat.primeCounting p)) =
          m.primeFactors.filter (fun p => sysA.mem (Nat.primeCounting p) = true) :=
        filter_congr (fun p hp => ih _ (primeCounting_lt_of_mem_primeFactors hp))
      rw [hcongr]
      exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [sysA.mem_zero]

open scoped Classical in
theorem K1q_count_sys {S : PrimeIndexSys} {P : ℕ → Prop} (hPS : ∀ m, P m ↔ S.mem m = true)
    (x : ℕ) : Nat.count P (x + 1) = countSys S x := by
  rw [Nat.count_eq_card_filter_range, countSys]
  congr 1
  ext m
  simp only [mem_filter, mem_range, mem_Icc, hPS]
  constructor
  · rintro ⟨hm, hmS⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp [S.mem_zero] at hmS
    exact ⟨⟨by omega, by omega⟩, hmS⟩
  · rintro ⟨⟨_, hm⟩, hmS⟩
    exact ⟨by omega, hmS⟩

open scoped Classical in
theorem K1q_R1H1 : OMA.R_oeis_a331784_R1.H1 := by
  intro P hP
  have hPB := K1q_R1H1_mem hP
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine (countSys_asymptotic sysB).congr' (Filter.Eventually.of_forall fun x => ?_)
  show (countSys sysB x : ℝ) * Real.log (Real.log (x : ℝ)) / (x : ℝ) =
    (Nat.count P (x + 1) : ℝ) / ((x : ℝ) / Real.log (Real.log (x : ℝ)))
  rw [K1q_count_sys hPB x, div_div_eq_mul_div]

open scoped Classical in
theorem K1q_R1H2 : OMA.R_oeis_a331784_R1.H2 := by
  intro P hP
  have hPA := K1q_R1H2_mem hP
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine (countSys_asymptotic sysA).congr' (Filter.Eventually.of_forall fun x => ?_)
  show (countSys sysA x : ℝ) * Real.log (Real.log (x : ℝ)) / (x : ℝ) =
    (Nat.count P (x + 1) : ℝ) / ((x : ℝ) / Real.log (Real.log (x : ℝ)))
  rw [K1q_count_sys hPA x, div_div_eq_mul_div]

end OMA.S_oeis_a331784

theorem OMA.solution : OMA.R_oeis_a331784_R1.H1 :=
  OMA.S_oeis_a331784.K1q_R1H1
