import OMAStatements.S_oeis_a397903

/-!
# Exactly which primes have recursive decompositions?

Yves Debeuret reported that 11, 13 and 23 were the only zero cases for
A397903 among the first 10,000 primes. They are exactly the three exceptional
primes. Among all natural numbers, 35 is the largest which cannot be written
as the sum of at least two distinct recursive primes. Every representation
by two summands is characterized below, and 17 has a unique decomposition.

A finite set of nine recursive primes realizes the interval [36,110] in at
most six summands. Suppose [36,36+R] is covered with summands at most M,
where 2M ≤ R. Bertrand supplies a fresh prime p with R/2 < p ≤ R. The old
interval itself supplies a decomposition for p, so p is recursive.
The old interval and its translate by p together cover [36,36+R+p].
Two extensions at least double R, using at most two extra summands.
This adapts the subset-sum interval method of H.-E. Richert,
“Über Zerfällungen in ungleiche Primzahlen” (1950),
https://doi.org/10.1007/BF02230699 . The project desk suggestion by
@perturbedmuffin identified the Richert–Bertrand route for this target.

The registered claim also requires every prime beyond 23 to use at most
three summands. Its remaining cases involve only ordinary odd primes outside
the three explicit exceptions.
-/

namespace ParallelA397903

open OMA.S_oeis_a397903 Finset

set_option maxHeartbeats 1000000 in
theorem decomposition_facts :
    (∀ q : ℕ, RecursivePrime q ↔ q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧
    (∀ n : ℕ, (∃ s : Finset ℕ, 2 ≤ s.card ∧ s.sum id = n ∧ ∀ q ∈ s, RecursivePrime q) ↔ n ∉ ({0,1,2,3,4,6,11,13,16,18,23,30,35} : Finset ℕ)) ∧
    (∀ k n : ℕ, 36 ≤ n → n ≤ 36+74*2^k →
        ∃ s : Finset ℕ, 2 ≤ s.card ∧ s.card ≤ 6+2*k ∧ s.sum id=n ∧ ∀ q ∈ s, RecursivePrime q) ∧
    (∀ p : ℕ, p.Prime → ((∃ s : Finset ℕ, s.card=2 ∧ s.sum id=p ∧ ∀ q ∈ s, RecursivePrime q) ↔ (p-2).Prime ∧ p ≠ 13)) ∧
    ((∃ s : Finset ℕ, s.card=4 ∧ s.sum id=17 ∧ ∀ q ∈ s, RecursivePrime q) ∧
        (∀ s : Finset ℕ, 2 ≤ s.card → s.sum id=17 → (∀ q ∈ s, RecursivePrime q) → s={2,3,5,7})) ∧
    (∀ p : ℕ, p.Prime → 23 < p → ((∃ s : Finset ℕ, (s.card=2 ∨ s.card=3) ∧ s.sum id=p ∧ ∀ q ∈ s, RecursivePrime q) ↔ (p-2).Prime ∨ ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
        ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q)) ∧
    ((type_of% @OMA.S_oeis_a397903.main) ↔ (∀ p : ℕ, p.Prime → 23 < p → p % 3 = 1 → ¬(p-2).Prime → ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
        ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q) ∧ (∀ p : ℕ, p.Prime → 23 < p → p % 3 = 2 → ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
        ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q)) := by
  let small : Finset ℕ := {2,3,5,7,17,19}

  let seeds : Finset ℕ := {2,3,5,7,17,19,29,31,37}

  let holes : Finset ℕ := {0,1,2,3,4,6,11,13,16,18,23,30,35}

  let allowed (p : ℕ) : Prop := p.Prime ∧ p ≠ 11 ∧ p ≠ 13 ∧ p ≠ 23

  let seed (n : ℕ) : Finset ℕ :=
    ([∅, ∅, ∅, ∅, ∅, {2,3}, ∅, {2,5}, 
      {3,5}, {2,7}, {3,7}, ∅, {5,7}, ∅, {2,5,7}, {3,5,7}, 
      ∅, {2,3,5,7}, ∅, {2,17}, {3,17}, {2,19}, {3,19}, ∅, 
      {5,19}, {3,5,17}, {7,19}, {3,5,19}, {2,7,19}, {3,7,19}, ∅, {2,29}, 
      {3,29}, {2,31}, {3,31}, ∅, {5,31}, {3,5,29}, {7,31}, {2,37}, 
      {3,37}, {3,7,31}, {5,37}, {5,7,31}, {7,37}, {3,5,37}, {17,29}, {3,7,37}, 
      {17,31}, {3,17,29}, {19,31}, {3,17,31}, {2,19,31}, {3,19,31}, {17,37}, {5,19,31}, 
      {19,37}, {3,17,37}, {2,19,37}, {3,19,37}, {29,31}, {5,19,37}, {2,29,31}, {3,29,31}, 
      {3,5,19,37}, {5,29,31}, {29,37}, {7,29,31}, {31,37}, {3,29,37}, {2,31,37}, {3,31,37}, 
      {5,7,29,31}, {5,31,37}, {3,5,29,37}, {7,31,37}, {3,5,31,37}, {17,29,31}, {3,7,31,37}, {19,29,31}, 
      {3,17,29,31}, {2,19,29,31}, {3,19,29,31}, {17,29,37}, {5,19,29,31}, {17,31,37}, {3,17,29,37}, {19,31,37}, 
      {3,17,31,37}, {2,19,31,37}, {3,19,31,37}, {3,5,17,29,37}, {5,19,31,37}, {3,5,17,31,37}, {7,19,31,37}, {3,5,19,31,37}, 
      {17,19,29,31}, {29,31,37}, {2,17,19,29,31}, {2,29,31,37}, {3,29,31,37}, {5,17,19,29,31}, {5,29,31,37}, {7,17,19,29,31}, 
      {7,29,31,37}, {3,5,29,31,37}, {2,7,29,31,37}, {3,7,29,31,37}, {5,7,17,19,29,31}, {5,7,29,31,37}, {3,5,17,19,29,37}] : List (Finset ℕ))[n]?.getD ∅

  have seeds_good : ∀ p ∈ seeds, RecursivePrime p := by
    have h2 := RecursivePrime.two
    have h3 := RecursivePrime.three
    have h5 : RecursivePrime 5 := by
      refine RecursivePrime.ofSum ({2,3} : Finset ℕ) (by decide) (by decide) (by decide) ?_
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have h7 : RecursivePrime 7 := by
      refine RecursivePrime.ofSum ({2,5} : Finset ℕ) (by decide) (by decide) (by decide) ?_
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have h17 : RecursivePrime 17 := by
      refine RecursivePrime.ofSum ({2,3,5,7} : Finset ℕ) (by decide) (by decide) (by decide) ?_
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    have h19 : RecursivePrime 19 := by
      refine RecursivePrime.ofSum ({2,17} : Finset ℕ) (by decide) (by decide) (by decide) ?_
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have h29 : RecursivePrime 29 := by
      refine RecursivePrime.ofSum ({3,7,19} : Finset ℕ) (by decide) (by decide) (by decide) ?_
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have h31 : RecursivePrime 31 := by
      refine RecursivePrime.ofSum ({2,29} : Finset ℕ) (by decide) (by decide) (by decide) ?_
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have h37 : RecursivePrime 37 := by
      refine RecursivePrime.ofSum ({3,5,29} : Finset ℕ) (by decide) (by decide) (by decide) ?_
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption

    intro p hp
    simp only [seeds, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

  have seed_spec : ∀ i : Fin 111, i.val ∉ holes →
      2 ≤ (seed i).card ∧ (seed i).card ≤ 6 ∧ (seed i).sum id = i.val ∧ seed i ⊆ seeds := by
    dsimp only [allowed,small,seeds,holes,seed]; decide +kernel

  have recursive_allowed {p : ℕ} (h : RecursivePrime p) : allowed p := by
    induction h with
    | two => dsimp only [allowed]; decide
    | three => dsimp only [allowed]; decide
    | @ofSum p s hp hc he hpart ih =>
      refine ⟨hp,?_⟩
      have noBad : ∀ t ∈ small.powerset, 2 ≤ t.card →
          t.sum id ≠ 11 ∧ t.sum id ≠ 13 ∧ t.sum id ≠ 23 := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
      by_cases hlarge : 23 < p
      · omega
      have sub : s ⊆ small := by
        intro q hq
        have hle : q ≤ s.sum id := Finset.single_le_sum (fun x _ => Nat.zero_le (id x)) hq
        have table : ∀ j : Fin 24, allowed j → j.val ∈ small := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
        exact table ⟨q,by omega⟩ (ih q hq)
      exact he ▸ noBad s (mem_powerset.mpr sub) hc

  let cover (M R k : ℕ) : Prop := ∀ n : ℕ, 36 ≤ n → n ≤ 36+R →
      ∃ s : Finset ℕ, 2 ≤ s.card ∧ s.card ≤ k ∧ s.sum id = n ∧
        ∀ q ∈ s, RecursivePrime q ∧ q ≤ M

  have seed_cover : cover 37 74 6 := by
    intro n lo hi
    have fresh : n ∉ holes := by
      simp only [holes, mem_insert, mem_singleton]
      omega
    obtain ⟨hc,hk,hs,hsub⟩ := seed_spec ⟨n,by omega⟩ fresh
    refine ⟨_,hc,hk,hs,fun q hq => ⟨seeds_good _ (hsub hq),?_⟩⟩
    have hq' := hsub hq
    simp only [seeds, mem_insert, mem_singleton] at hq'
    omega

  have extend {M R k : ℕ} (hM : 37 ≤ M) (hR : 2*M ≤ R) (h : cover M R k) :
      ∃ m r : ℕ, 37 ≤ m ∧ 2*m ≤ r ∧ 3*R ≤ 2*r ∧ cover m r (k+1) := by
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (R/2) (by omega)
    have hpM : M < p := by omega
    have hpR : p ≤ R := by omega
    obtain ⟨parts,hc,_,he,hq⟩ := h p (by omega) (by omega)
    have good := RecursivePrime.ofSum parts hp hc he fun q hmem => (hq q hmem).1
    refine ⟨p,R+p,by omega,by omega,by omega,?_⟩
    intro n lo hi
    by_cases first : n ≤ 36+R
    · obtain ⟨s,hc,hk,he,hq⟩ := h n lo first
      exact ⟨s,hc,by omega,he,fun q hmem => ⟨(hq q hmem).1,le_trans (hq q hmem).2 hpM.le⟩⟩
    · obtain ⟨s,hc,hk,he,hq⟩ := h (n-p) (by omega) (by omega)
      have absent : p ∉ s := fun hp' => (Nat.not_le_of_gt hpM) (hq p hp').2
      refine ⟨insert p s,?_,?_,?_,?_⟩
      · rw [card_insert_of_notMem absent]; omega
      · rw [card_insert_of_notMem absent]; omega
      · rw [sum_insert absent,he]; simp only [id_eq]; omega
      · intro q hmem
        rcases mem_insert.mp hmem with rfl | hmem
        · exact ⟨good,le_rfl⟩
        · exact ⟨(hq q hmem).1,le_trans (hq q hmem).2 hpM.le⟩

  have tower (k : ℕ) : ∃ M R : ℕ,
      37 ≤ M ∧ 2*M ≤ R ∧ 74*2^k ≤ R ∧ cover M R (6+2*k) := by
    induction k with
    | zero => exact ⟨37,74,by decide,by decide,by decide,seed_cover⟩
    | succ k ih =>
      obtain ⟨M,R,hM,hR,hk,h⟩ := ih
      obtain ⟨M',R',hM',hR',h1,h'⟩ := extend hM hR h
      obtain ⟨M'',R'',hM'',hR'',h2,h''⟩ := extend hM' hR' h'
      refine ⟨M'',R'',hM'',hR'',?_,?_⟩
      · rw [pow_succ]; omega
      · convert h'' using 1; omega

  have logarithmic (k n : ℕ) (hn : 36 ≤ n) (hc : n ≤ 36+74*2^k) :
      ∃ s : Finset ℕ, 2 ≤ s.card ∧ s.card ≤ 6+2*k ∧ s.sum id = n ∧
        ∀ q ∈ s, RecursivePrime q := by
    obtain ⟨M,R,_,_,hR,h⟩ := tower k
    obtain ⟨s,hc',hk,he,hq⟩ := h n hn (by omega)
    exact ⟨s,hc',hk,he,fun q hmem => (hq q hmem).1⟩

  have integer_sums (n : ℕ) : (∃ s : Finset ℕ, 2 ≤ s.card ∧
      s.sum id = n ∧ ∀ q ∈ s, RecursivePrime q) ↔ n ∉ holes := by
    constructor
    · rintro ⟨s,hc,he,hq⟩ bad
      have le35 : n ≤ 35 := by
        simp only [holes,mem_insert,mem_singleton] at bad
        omega
      have table : ∀ i : Fin 36, allowed i → i.val ∈ seeds := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
      have sub : s ⊆ seeds := by
        intro q hmem
        have hle : q ≤ s.sum id := Finset.single_le_sum (fun x _ => Nat.zero_le (id x)) hmem
        exact table ⟨q,by omega⟩ (recursive_allowed (hq q hmem))
      have cert : ∀ t ∈ seeds.powerset, 2 ≤ t.card → t.sum id ∉ holes := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
      exact cert s (mem_powerset.mpr sub) hc (he ▸ bad)
    · intro h
      by_cases lo : 36 ≤ n
      · have growth : n < 2^n := Nat.lt_two_pow_self
        obtain ⟨s,hc,_,he,hq⟩ := logarithmic n n lo (by omega)
        exact ⟨s,hc,he,hq⟩
      · obtain ⟨hc,_,he,hsub⟩ := seed_spec ⟨n,by omega⟩ h
        exact ⟨_,hc,he,fun q hmem => seeds_good _ (hsub hmem)⟩

  have exact_primes (p : ℕ) : RecursivePrime p ↔ allowed p := by
    refine ⟨recursive_allowed,fun h => ?_⟩
    by_cases hbase : p ≤ 3
    · have hp := h.1
      interval_cases p <;> first | exact RecursivePrime.two | exact RecursivePrime.three | norm_num at hp
    have safe : p ∉ holes := by
      by_cases hsmall : p < 36
      · have tab : ∀ i : Fin 36, 3 < i.val → allowed i → i.val ∉ holes := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
        exact tab ⟨p,hsmall⟩ (by change 3 < p; omega) h
      · simp only [holes,mem_insert,mem_singleton]; omega
    obtain ⟨s,hc,he,hq⟩ := (integer_sums p).mpr safe
    exact RecursivePrime.ofSum s h.1 hc he hq

  let targetAt (p : ℕ) : Prop := ∃ s : Finset ℕ, (s.card=2 ∨ s.card=3) ∧
      s.sum id = p ∧ ∀ q ∈ s, RecursivePrime q

  let triple (p : ℕ) : Prop := ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
      ∀ q ∈ s, allowed q ∧ 2 < q

  have prime29 {p : ℕ} (hp : p.Prime) (hl : 23 < p) : 29 ≤ p := by
    by_contra! hh
    have table : ∀ i : Fin 29, 23 < i.val → ¬i.val.Prime := by decide
    exact table ⟨p,hh⟩ hl hp

  have pair_iff {p : ℕ} (hp : p.Prime) (hl : 23 < p) :
      (∃ s : Finset ℕ, s.card=2 ∧ s.sum id=p ∧ ∀ q ∈ s, RecursivePrime q) ↔ (p-2).Prime := by
    have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
    constructor
    · rintro ⟨s,hc,he,hq⟩
      obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
      have hxp := ((exact_primes x).mp (hq x (by simp))).1
      have hyp := ((exact_primes y).mp (hq y (by simp))).1
      simp [hxy] at he
      rcases hxp.eq_two_or_odd with hx | hx
      · convert hyp using 1; omega
      rcases hyp.eq_two_or_odd with hy | hy
      · convert hxp using 1; omega
      omega
    · intro hs
      have large := prime29 hp hl
      have hd : 2 ≠ p-2 := by omega
      have hr : RecursivePrime (p-2) := (exact_primes _).mpr ⟨hs,by omega,by omega,by omega⟩
      refine ⟨{2,p-2},by simp [hd],?_,?_⟩
      · simp [hd]; omega
      · intro q h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl | rfl
        · exact RecursivePrime.two
        · exact hr

  have triple_iff {p : ℕ} (hp : p.Prime) (hl : 23 < p) :
      (∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧ ∀ q ∈ s, RecursivePrime q) ↔ triple p := by
    have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
    constructor
    · rintro ⟨s,hc,he,hq⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
      have hx := (exact_primes x).mp (hq x (by simp))
      have hy := (exact_primes y).mp (hq y (by simp))
      have hz := (exact_primes z).mp (hq z (by simp))
      have eqsum := he
      simp [hxy,hxz,hyz] at eqsum
      have hx2 := hx.1.two_le
      have hy2 := hy.1.two_le
      have hz2 := hz.1.two_le
      have hxo := hx.1.eq_two_or_odd
      have hyo := hy.1.eq_two_or_odd
      have hzo := hz.1.eq_two_or_odd
      have allodd : 2 < x ∧ 2 < y ∧ 2 < z := by omega
      refine ⟨_,hc,he,?_⟩
      intro q hmem
      simp only [mem_insert,mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ⟨hx,allodd.1⟩
      · exact ⟨hy,allodd.2.1⟩
      · exact ⟨hz,allodd.2.2⟩
    · rintro ⟨s,hc,he,hq⟩
      exact ⟨s,hc,he,fun q hmem => (exact_primes _).mpr (hq q hmem).1⟩

  have criterion {p : ℕ} (hp : p.Prime) (hl : 23 < p) :
      targetAt p ↔ (p-2).Prime ∨ triple p := by
    constructor
    · rintro ⟨s,hc,he,hq⟩
      rcases hc with h | h
      · exact Or.inl ((pair_iff hp hl).mp ⟨s,h,he,hq⟩)
      · exact Or.inr ((triple_iff hp hl).mp ⟨s,h,he,hq⟩)
    · intro h
      rcases h with h | h
      · obtain ⟨s,hc,he,hq⟩ := (pair_iff hp hl).mpr h
        exact ⟨s,Or.inl hc,he,hq⟩
      · obtain ⟨s,hc,he,hq⟩ := (triple_iff hp hl).mpr h
        exact ⟨s,Or.inr hc,he,hq⟩

  have split_residues : (type_of% @OMA.S_oeis_a397903.main) ↔
      (∀ p : ℕ, p.Prime → 23 < p → p % 3 = 1 → ¬(p-2).Prime → triple p) ∧
      (∀ p : ℕ, p.Prime → 23 < p → p % 3 = 2 → triple p) := by
    have resid : ∀ {p : ℕ}, p.Prime → 23 < p → p%3 ≠ 0 := by
      intro p hp hl hc
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hc
      rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
    constructor
    · intro h
      constructor
      · intro p hp hl _ hn
        exact ((criterion hp hl).mp (h p hp hl)).resolve_left hn
      · intro p hp hl hr
        apply ((criterion hp hl).mp (h p hp hl)).resolve_left
        intro hprime
        have := resid hprime (by have := prime29 hp hl; omega)
        omega
    · rintro ⟨h1,h2⟩ p hp hl
      apply (criterion hp hl).mpr
      by_cases twin : (p-2).Prime
      · exact Or.inl twin
      · have hne := resid hp hl
        by_cases r : p%3=1
        · exact Or.inr (h1 p hp hl r twin)
        · exact Or.inr (h2 p hp hl (by omega))

  have all_pairs {p : ℕ} (hp : p.Prime) :
      (∃ s : Finset ℕ, s.card=2 ∧ s.sum id=p ∧ ∀ q ∈ s, RecursivePrime q) ↔
      (p-2).Prime ∧ p ≠ 13 := by
    by_cases large : 23 < p
    · rw [pair_iff hp large]; exact ⟨fun h => ⟨h,by omega⟩,And.left⟩
    have tab : ∀ i : Fin 24, i.val.Prime →
        ((∃ t ∈ small.powerset, t.card=2 ∧ t.sum id=i.val) ↔
          (i.val-2).Prime ∧ i.val ≠ 13) := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
    have htab := tab ⟨p,by omega⟩ hp
    constructor
    · rintro ⟨s,hc,he,hq⟩
      apply htab.mp
      refine ⟨s,mem_powerset.mpr ?_,hc,he⟩
      intro q hmem
      have leq : q ≤ s.sum id := Finset.single_le_sum (fun x _ => Nat.zero_le (id x)) hmem
      have table : ∀ i : Fin 24, allowed i → i.val ∈ small := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
      exact table ⟨q,by omega⟩ (recursive_allowed (hq q hmem))
    · intro h
      obtain ⟨s,hs,hc,he⟩ := htab.mpr h
      have inc : small ⊆ seeds := by dsimp only [small,seeds]; decide
      exact ⟨s,hc,he,fun q hmem => seeds_good _ (inc (mem_powerset.mp hs hmem))⟩

  have seventeen :
      (∃ s : Finset ℕ, s.card=4 ∧ s.sum id=17 ∧ ∀ q ∈ s, RecursivePrime q) ∧
      (∀ s : Finset ℕ, 2 ≤ s.card → s.sum id=17 → (∀ q ∈ s, RecursivePrime q) → s={2,3,5,7}) := by
    constructor
    · refine ⟨{2,3,5,7},by decide,by decide,?_⟩
      have sub : ({2,3,5,7} : Finset ℕ) ⊆ seeds := by dsimp only [seeds]; decide
      exact fun q hq => seeds_good _ (sub hq)
    · intro s hc he hq
      have table : ∀ i : Fin 18, allowed i → i.val ∈ small := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
      have sub : s ⊆ small := by
        intro q hmem
        have leq : q ≤ s.sum id := Finset.single_le_sum (fun x _ => Nat.zero_le (id x)) hmem
        exact table ⟨q,by omega⟩ (recursive_allowed (hq q hmem))
      have cert : ∀ t ∈ small.powerset, 2 ≤ t.card → t.sum id=17 → t={2,3,5,7} := by dsimp only [allowed,small,seeds,holes,seed]; decide +kernel
      exact cert s (mem_powerset.mpr sub) hc he
  exact ⟨exact_primes,
    integer_sums,
    logarithmic,
    fun _ => all_pairs,
    seventeen,
    fun _ => criterion,
    split_residues⟩

theorem recursive_prime_iff : ∀ q : ℕ, RecursivePrime q ↔ q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23 :=
  decomposition_facts.1

theorem representable_iff : ∀ n : ℕ, (∃ s : Finset ℕ, 2 ≤ s.card ∧ s.sum id = n ∧ ∀ q ∈ s, RecursivePrime q) ↔ n ∉ ({0,1,2,3,4,6,11,13,16,18,23,30,35} : Finset ℕ) :=
  decomposition_facts.2.1

theorem logarithmic_summands : ∀ k n : ℕ, 36 ≤ n → n ≤ 36+74*2^k →
    ∃ s : Finset ℕ, 2 ≤ s.card ∧ s.card ≤ 6+2*k ∧ s.sum id=n ∧ ∀ q ∈ s, RecursivePrime q :=
  decomposition_facts.2.2.1

theorem two_summands_iff : ∀ p : ℕ, p.Prime → ((∃ s : Finset ℕ, s.card=2 ∧ s.sum id=p ∧ ∀ q ∈ s, RecursivePrime q) ↔ (p-2).Prime ∧ p ≠ 13) :=
  decomposition_facts.2.2.2.1

theorem seventeen_unique : (∃ s : Finset ℕ, s.card=4 ∧ s.sum id=17 ∧ ∀ q ∈ s, RecursivePrime q) ∧
    (∀ s : Finset ℕ, 2 ≤ s.card → s.sum id=17 → (∀ q ∈ s, RecursivePrime q) → s={2,3,5,7}) :=
  decomposition_facts.2.2.2.2.1

theorem short_sum_criterion : ∀ p : ℕ, p.Prime → 23 < p → ((∃ s : Finset ℕ, (s.card=2 ∨ s.card=3) ∧ s.sum id=p ∧ ∀ q ∈ s, RecursivePrime q) ↔ (p-2).Prime ∨ ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
    ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q) :=
  decomposition_facts.2.2.2.2.2.1

theorem residue_criterion : (type_of% @OMA.S_oeis_a397903.main) ↔ (∀ p : ℕ, p.Prime → 23 < p → p % 3 = 1 → ¬(p-2).Prime → ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
    ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q) ∧ (∀ p : ℕ, p.Prime → 23 < p → p % 3 = 2 → ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
    ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q) :=
  decomposition_facts.2.2.2.2.2.2

end ParallelA397903

namespace OMA.R_oeis_a397903_R1

open OMA.S_oeis_a397903 ParallelA397903

/-- Upper primes of twin pairs are settled. This is the remaining residue-one class. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 23 < p → p % 3 = 1 → ¬(p-2).Prime → ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q

/-- Primes congruent to two modulo three cannot use a two-term sum beyond 23. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 23 < p → p % 3 = 2 → ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q

theorem necessary (h : type_of% @OMA.S_oeis_a397903.main) : H1 ∧ H2 :=
  residue_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397903.main :=
  fun h1 h2 => residue_criterion.mpr ⟨h1,h2⟩

end OMA.R_oeis_a397903_R1
