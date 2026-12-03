import OMAStatements.S_oeis_a374404
import Mathlib

/-!
# A374404: every finite prime prefix recurs in products of three terms

This follows the program and b-file reading of the merged statement. In the
expansion branch the new radical can be any primorial subject to divisibility
by the first missing prime. The name of the source gives a narrower rule,
which disagrees with both data and the Mathematica program starting at index 63.

The greedy choice always exists while the previous two terms are positive.
All chosen values are positive and distinct. If prime factors were eventually
bounded by a minimal bound B, the largest factor B would recur arbitrarily late.
A fixed fresh number with all prime factors up to B could never occur in the
tail because the next step would introduce a larger prime. At each recurring
pair of largest prime B this number would be admissible, forcing infinitely
many distinct chosen values below a fixed bound. Thus the prime factors are
unbounded, and the primorial condition on each triple gives recurrence for
every prescribed finite prime prefix.

For surjectivity the only remaining condition concerns the least positive
integer missing from a finite prefix. It suffices that the support rule
accepts it at some later state, before testing freshness and minimization.
This condition is also necessary if the sequence is surjective. The ordering
of the prime terms is the other remaining hypothesis.
-/

namespace OMA.R_oeis_a374404_R1

open OMA.S_oeis_a374404

private def prefixPrimes (B : ℕ) : Finset ℕ :=
  (Finset.range (B + 1)).filter Nat.Prime

@[simp] private lemma mem_prefixPrimes {p B : ℕ} :
    p ∈ prefixPrimes B ↔ p.Prime ∧ p ≤ B := by
  simp [prefixPrimes, and_comm]

private lemma factors_primorial (B : ℕ) : (primorial B).primeFactors = prefixPrimes B :=
  Nat.primeFactors_prod (fun _ hp => (mem_prefixPrimes.mp hp).1)

private lemma factors_rad (x : ℕ) : (rad x).primeFactors = x.primeFactors :=
  Nat.primeFactors_prod_primeFactors x

private def maxFactor (x : ℕ) : ℕ := x.primeFactors.sup id

private lemma factors_le_iff (x B : ℕ) :
    x.primeFactors ⊆ prefixPrimes B ↔ maxFactor x ≤ B := by
  rw [maxFactor, Finset.sup_le_iff]
  exact ⟨fun h p hp => (mem_prefixPrimes.mp (h hp)).2,
    fun h p hp => mem_prefixPrimes.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h p hp⟩⟩

private lemma rad_eq_primorial_iff (x B : ℕ) :
    rad x = primorial B ↔ x.primeFactors = prefixPrimes B := by
  constructor
  · intro h
    rw [← factors_rad x, h, factors_primorial]
  · intro h
    exact congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) h

private lemma least_primorial (x : ℕ) :
    sInf {P : ℕ | IsPrimorial P ∧ rad x ∣ P} = primorial (maxFactor x) := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨⟨_, rfl⟩, ?_⟩
    exact Finset.prod_dvd_prod_of_subset _ _ id ((factors_le_iff x _).mpr le_rfl)
  · apply le_csInf
    · refine ⟨primorial (maxFactor x), ⟨_, rfl⟩, ?_⟩
      exact Finset.prod_dvd_prod_of_subset _ _ id ((factors_le_iff x _).mpr le_rfl)
    rintro P ⟨⟨B, rfl⟩, hdiv⟩
    apply primorial_mono
    apply (factors_le_iff x B).mp
    rw [← factors_rad x, ← factors_primorial]
    exact Nat.primeFactors_mono hdiv (primorial_pos _).ne'

private lemma prefix_of_primorial (x : ℕ) (h : IsPrimorial (rad x)) :
    x.primeFactors = prefixPrimes (maxFactor x) := by
  obtain ⟨B, hB⟩ := h
  have he := (rad_eq_primorial_iff x B).mp hB.symm
  have hle : maxFactor x ≤ B := (factors_le_iff x B).mp (he.subset)
  apply Finset.Subset.antisymm ((factors_le_iff x _).mpr le_rfl)
  intro p hp
  have hm := mem_prefixPrimes.mp hp
  rw [he]
  exact mem_prefixPrimes.mpr ⟨hm.1, hm.2.trans hle⟩

private noncomputable def NextPrime (B : ℕ) : ℕ := sInf {p : ℕ | B < p ∧ p.Prime}

private lemma nextPrime_spec (B : ℕ) :
    B < NextPrime B ∧ (NextPrime B).Prime := by
  change sInf {p : ℕ | B < p ∧ p.Prime} ∈ {p : ℕ | B < p ∧ p.Prime}
  apply Nat.sInf_mem
  
  obtain ⟨p, hp, hBp⟩ := Nat.exists_infinite_primes (B + 1)
  exact ⟨p, by omega, hBp⟩

private lemma prefix_step (B : ℕ) :
    prefixPrimes (NextPrime B) = insert (NextPrime B) (prefixPrimes B) := by
  ext p
  have hs := nextPrime_spec B
  simp only [mem_prefixPrimes, Finset.mem_insert]
  constructor
  · intro hp
    by_cases hpB : p ≤ B
    · exact Or.inr ⟨hp.1, hpB⟩
    · have hge : NextPrime B ≤ p := Nat.sInf_le ⟨lt_of_not_ge hpB, hp.1⟩
      exact Or.inl (le_antisymm hp.2 hge)
  · rintro (rfl | hp)
    · exact ⟨hs.2, le_rfl⟩
    · exact ⟨hp.1, hp.2.trans hs.1.le⟩

private lemma least_unused_prime {x : ℕ} (hx : x ≠ 0) (hp : IsPrimorial (rad x)) :
    sInf {q : ℕ | q.Prime ∧ ¬ q ∣ x} = NextPrime (maxFactor x) := by
  unfold NextPrime
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  by_cases h : p.Prime
  · have hm : p ∣ x ↔ p ≤ maxFactor x := by
      have he : p ∈ x.primeFactors ↔ p ∣ x := by
        rw [Nat.mem_primeFactors_of_ne_zero hx, and_iff_right h]
      rw [← he, prefix_of_primorial x hp, mem_prefixPrimes, and_iff_right h]
    simp [h, hm, not_le]
  · simp [h]

open Classical in
private def candidate (l : List ℕ) (k : ℕ) : Prop :=
  let x := l.getD 1 0 * l.getD 0 0
  0 < k ∧ k ∉ l ∧
    if IsPrimorial (rad x) then
      sInf {q : ℕ | q.Prime ∧ ¬ q ∣ x} ∣ k ∧ IsPrimorial (rad (x * k))
    else rad (x * k) = sInf {P : ℕ | IsPrimorial P ∧ rad x ∣ P}

private lemma next_eq_inf (l : List ℕ) : next l = sInf {k : ℕ | candidate l k} := by
  classical
  by_cases h : IsPrimorial (rad (l.getD 1 0 * l.getD 0 0))
  · simp only [next, candidate, h, if_true]
  · simp only [next, candidate, h, if_false]

private lemma full_support_bound (B z : ℕ) (hB : 2 ≤ B) :
    ∃ k, z < k ∧ 0 < k ∧ k.primeFactors = prefixPrimes B := by
  refine ⟨primorial B * 2 ^ (z + 1), ?_, ?_, ?_⟩
  · have hp := Nat.lt_pow_self (n := z + 1) (a := 2) (by decide)
    have hd : 2 ^ (z + 1) ≤ primorial B * 2 ^ (z + 1) :=
      Nat.le_mul_of_pos_left _ (primorial_pos B)
    omega
  · exact Nat.mul_pos (primorial_pos B) (pow_pos (by decide) _)
  · rw [Nat.primeFactors_mul (primorial_pos _).ne' (pow_ne_zero _ (by decide)),
      factors_primorial, Nat.primeFactors_prime_pow (by omega) (by decide : Nat.Prime 2)]
    exact Finset.union_eq_left.mpr (by simp [hB, Nat.prime_two])

open Classical in
private lemma candidate_full {l : List ℕ} {k : ℕ}
    (hx : 0 < l.getD 1 0 * l.getD 0 0) (hk : 0 < k) (hl : k ∉ l)
    (hf : k.primeFactors =
      prefixPrimes (if IsPrimorial (rad (l.getD 1 0 * l.getD 0 0))
        then NextPrime (maxFactor (l.getD 1 0 * l.getD 0 0))
        else maxFactor (l.getD 1 0 * l.getD 0 0))) :
    candidate l k := by
  classical
  let x := l.getD 1 0 * l.getD 0 0
  change 0 < x at hx
  change k.primeFactors = prefixPrimes (if IsPrimorial (rad x)
    then NextPrime (maxFactor x) else maxFactor x) at hf
  refine ⟨hk, hl, ?_⟩
  change if IsPrimorial (rad x) then
    sInf {q : ℕ | q.Prime ∧ ¬ q ∣ x} ∣ k ∧ IsPrimorial (rad (x*k))
    else rad (x*k) = sInf {P : ℕ | IsPrimorial P ∧ rad x ∣ P}
  have hs : x.primeFactors ⊆ prefixPrimes (maxFactor x) := (factors_le_iff _ _).mpr le_rfl
  by_cases h : IsPrimorial (rad x)
  · simp only [h, if_true] at hf ⊢
    rw [least_unused_prime hx.ne' h]
    have hnext := nextPrime_spec (maxFactor x)
    refine ⟨(Nat.mem_primeFactors.mp (show NextPrime (maxFactor x) ∈ k.primeFactors from by
      rw [hf]; exact mem_prefixPrimes.mpr ⟨hnext.2, le_rfl⟩)).2.1, ?_⟩
    refine ⟨NextPrime (maxFactor x), ((rad_eq_primorial_iff _ _).mpr ?_).symm⟩
    rw [Nat.primeFactors_mul hx.ne' hk.ne', hf, Finset.union_eq_right]
    exact hs.trans (fun p hp => mem_prefixPrimes.mpr
      ⟨(mem_prefixPrimes.mp hp).1, (mem_prefixPrimes.mp hp).2.trans hnext.1.le⟩)
  · simp only [h, if_false] at hf ⊢
    rw [least_primorial]
    apply (rad_eq_primorial_iff _ _).mpr
    rw [Nat.primeFactors_mul hx.ne' hk.ne', hf, Finset.union_eq_right]
    exact hs

private lemma exists_candidate {l : List ℕ} (hx : 0 < l.getD 1 0 * l.getD 0 0) :
    ∃ k, candidate l k := by
  classical
  let x := l.getD 1 0 * l.getD 0 0
  let B := if IsPrimorial (rad x) then NextPrime (maxFactor x) else maxFactor x
  have hB : 2 ≤ B := by
    dsimp [B]
    split
    · exact (nextPrime_spec _).2.two_le
    · rename_i h
      have hx1 : x ≠ 1 := by
        intro e
        exact h ⟨0, by simp [e, rad]⟩
      obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
      exact hp.two_le.trans (Finset.le_sup (f := id)
        (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx.ne'⟩))
  obtain ⟨k, hbig, hk, hf⟩ := full_support_bound B (l.toFinset.sup id) hB
  refine ⟨k, candidate_full hx hk (fun hmem => ?_) hf⟩
  exact ((Nat.not_le_of_gt hbig)) (Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem))

private lemma next_candidate {l : List ℕ} (hx : 0 < l.getD 1 0 * l.getD 0 0) :
    candidate l (next l) := by
  rw [next_eq_inf]
  exact Nat.sInf_mem (exists_candidate hx)

private lemma next_le_of_candidate {l : List ℕ} {k : ℕ} (h : candidate l k) :
    next l ≤ k := by
  rw [next_eq_inf]
  exact Nat.sInf_le h

private noncomputable def value (t : ℕ) : ℕ := (terms t).getD 0 0

private lemma terms_length (t : ℕ) : (terms t).length = t + 2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [terms, ih, Nat.add_assoc]

private lemma pair_pos (t : ℕ) :
    0 < (terms t).getD 1 0 ∧ 0 < value t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hprod : 0 < (terms t).getD 1 0 * (terms t).getD 0 0 :=
      Nat.mul_pos ih.1 ih.2
    exact ⟨ih.2, (next_candidate hprod).1⟩

private lemma value_succ (t : ℕ) : value (t + 1) = next (terms t) := rfl

private lemma old_value (t : ℕ) : (terms (t + 1)).getD 1 0 = value t := rfl

private lemma value_member (t : ℕ) : value t ∈ terms t := by
  cases t <;> simp [value, terms]

private lemma terms_contain_earlier {i t : ℕ} (h : i ≤ t) : value i ∈ terms t := by
  induction t with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact value_member 0
  | succ t ih =>
    by_cases e : i = t + 1
    · simpa [e] using value_member (t + 1)
    · rw [terms]
      exact List.mem_cons_of_mem _ (ih (by omega))

private lemma one_mem_terms (t : ℕ) : 1 ∈ terms t := by
  induction t with
  | zero => decide
  | succ t ih => exact List.mem_cons_of_mem _ ih

private lemma value_ne_one (t : ℕ) : value t ≠ 1 := by
  cases t with
  | zero => decide
  | succ t =>
    have hn := (next_candidate (Nat.mul_pos (pair_pos t).1 (pair_pos t).2)).2.1
    intro he
    apply hn
    rw [← value_succ, he]
    exact one_mem_terms t

private lemma value_injective : Function.Injective value := by
  have h (i t : ℕ) (hlt : i < t) : value i ≠ value t := by
    cases t with
    | zero => omega
    | succ t =>
      have hn := (next_candidate (Nat.mul_pos (pair_pos t).1 (pair_pos t).2)).2.1
      rw [← value_succ] at hn
      intro he
      exact hn (he ▸ terms_contain_earlier (show i ≤ t by omega))
  intro i j e
  rcases lt_trichotomy i j with hl | he | hg
  · exact (h i j hl e).elim
  · exact he
  · exact (h j i hg e.symm).elim

private lemma terms_reverse_append (t u : ℕ) :
    ∃ L : List ℕ, (terms (t + u)).reverse = (terms t).reverse ++ L := by
  induction u with
  | zero => exact ⟨[], by simp⟩
  | succ u ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L ++ [next (terms (t + u))], ?_⟩
    rw [← Nat.add_assoc t u 1]
    simp [terms, hL, List.append_assoc]

private lemma a_value (t : ℕ) : a (t + 2) = value t := by
  unfold a
  rw [if_neg (by omega)]
  obtain ⟨L, hL⟩ := terms_reverse_append t 2
  rw [hL, List.getD_append _ _ _ _ (by simp [terms_length])]
  rw [List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
  congr 1
  omega

private lemma a_one : a 1 = 1 := by
  unfold a
  rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
  obtain ⟨L, hL⟩ := terms_reverse_append 0 1
  rw [show (1 : ℕ) = 0 + 1 by decide, hL]
  simp [terms]

private lemma a_positive {t : ℕ} (ht : 1 ≤ t) : 0 < a t := by
  by_cases h : t = 1
  · subst t
    rw [a_one]
    decide
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    rw [Nat.add_comm, a_value]
    exact (pair_pos u).2

private lemma a_inj : Set.InjOn a {t : ℕ | 1 ≤ t} := by
  intro i hi j hj e
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  by_cases hI : i = 1
  · by_contra hn
    have hJ : 2 ≤ j := by omega
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hJ
    rw [hI, hu, Nat.add_comm 2, a_one, a_value] at e
    exact value_ne_one u e.symm
  · have hI' : 2 ≤ i := by omega
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hI'
    by_cases hJ : j = 1
    · rw [hJ, hu, Nat.add_comm 2, a_one, a_value] at e
      exact (value_ne_one u e).elim
    · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
      rw [hu, hv, Nat.add_comm 2 u, Nat.add_comm 2 v, a_value, a_value] at e
      have := value_injective e
      omega

private lemma term_mem_cases {x t : ℕ} (h : x ∈ terms t) :
    x = 1 ∨ ∃ i ≤ t, value i = x := by
  induction t with
  | zero =>
    change x ∈ [2, 1] at h
    simp at h
    rcases h with rfl | rfl
    · exact Or.inr ⟨0, le_rfl, rfl⟩
    · exact Or.inl rfl
  | succ t ih =>
    rw [terms, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr ⟨t+1, le_rfl, (value_succ t).trans h.symm⟩
    · rcases ih h with he | ⟨i, hi, hv⟩
      · exact Or.inl he
      · exact Or.inr ⟨i, hi.trans (Nat.le_succ _), hv⟩

private lemma max_factor_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    maxFactor (x*y) = max (maxFactor x) (maxFactor y) := by
  rw [maxFactor, Nat.primeFactors_mul hx hy, Finset.sup_union]
  rfl

private lemma max_factor_large (t : ℕ) : 2 ≤ maxFactor (value t) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (value_ne_one t)
  exact hp.two_le.trans (Finset.le_sup (f := id)
    (Nat.mem_primeFactors.mpr ⟨hp, hd, (pair_pos t).2.ne'⟩))

private lemma grow_of_full (t : ℕ)
    (h : IsPrimorial (rad ((terms t).getD 1 0 * (terms t).getD 0 0))) :
    maxFactor ((terms t).getD 1 0 * (terms t).getD 0 0) < maxFactor (value (t + 1)) := by
  classical
  let x := (terms t).getD 1 0 * (terms t).getD 0 0
  have hx : 0 < x := Nat.mul_pos (pair_pos t).1 (pair_pos t).2
  have hc := (next_candidate hx).2.2
  change IsPrimorial (rad x) at h
  change (if IsPrimorial (rad x) then _ else _) at hc
  rw [if_pos h, least_unused_prime hx.ne' h] at hc
  exact (nextPrime_spec (maxFactor x)).1.trans_le (Finset.le_sup (f := id)
    (Nat.mem_primeFactors.mpr ⟨(nextPrime_spec _).2, hc.1, (pair_pos (t+1)).2.ne'⟩))

private lemma pair_max {t B : ℕ} (hs : maxFactor (value (t+1)) = B)
    (hp : maxFactor (value t) ≤ B) :
    maxFactor ((terms (t+1)).getD 1 0 * (terms (t+1)).getD 0 0) = B := by
  change maxFactor (value t * value (t+1)) = B
  rw [max_factor_mul (pair_pos t).2.ne' (pair_pos (t+1)).2.ne', hs, max_eq_right hp]

private lemma has_prefix_pair {t B : ℕ}
    (h : (value (t+1)).primeFactors = prefixPrimes B)
    (hp : maxFactor (value t) ≤ B) :
    IsPrimorial (rad ((terms (t+1)).getD 1 0 * (terms (t+1)).getD 0 0)) := by
  refine ⟨B, ?_⟩
  change primorial B = rad (value t * value (t+1))
  symm
  apply (rad_eq_primorial_iff _ _).mpr
  rw [Nat.primeFactors_mul (pair_pos t).2.ne' (pair_pos (t+1)).2.ne', h,
    Finset.union_eq_right]
  exact (factors_le_iff _ _).mpr hp

private lemma max_factor_unbounded (B N : ℕ) : ∃ t ≥ N, B < maxFactor (value t) := by
  classical
  by_contra! hB
  let good := fun b : ℕ => ∃ N, ∀ t ≥ N, maxFactor (value t) ≤ b
  have hex : ∃ b, good b := ⟨B, N, hB⟩
  let b := Nat.find hex
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  have hb : 2 ≤ b := (max_factor_large s).trans (hs s le_rfl)
  have hrepeat (T : ℕ) : ∃ t ≥ max T s, maxFactor (value t) = b := by
    by_contra! hf
    have hs' : good (b - 1) := ⟨max T s, fun t ht => by
      have hu := hs t ((le_max_right _ _).trans ht)
      have hn := hf t ht
      omega⟩
    have := Nat.find_min' hex hs'
    omega
  obtain ⟨C, hbig, hC, hfC⟩ := full_support_bound b ((terms (s+1)).toFinset.sup id) hb
  have hCnever (t) : C ∉ terms t := by
    intro hc
    have early : C ∉ terms (s+1) := fun he => Nat.not_le_of_gt hbig
      (Finset.le_sup (f := id) (List.mem_toFinset.mpr he))
    rcases term_mem_cases hc with rfl | ⟨i, hi, he⟩
    · exact early (one_mem_terms _)
    by_cases hsmall : i ≤ s+1
    · exact early (he ▸ terms_contain_earlier hsmall)
    · cases i with
      | zero => omega
      | succ i =>
        have hpre := hs i (by omega)
        have heq : (value (i + 1)).primeFactors = prefixPrimes b := he ▸ hfC
        have hfull := has_prefix_pair heq hpre
        have hhi := grow_of_full (i+1) hfull
        have hmax : b ≤ maxFactor (value (i+1)) := by
          obtain ⟨j, _, hje⟩ := hrepeat s
          have hjf : (value j).primeFactors ⊆ (value (i+1)).primeFactors := by
            rw [heq]
            exact (factors_le_iff _ _).mpr (by rw [hje])
          have hh := Finset.sup_mono (f := id) hjf
          exact hje ▸ hh
        change maxFactor (value i * value (i+1)) < maxFactor (value (i+1+1)) at hhi
        rw [max_factor_mul (pair_pos i).2.ne' (pair_pos (i+1)).2.ne'] at hhi
        have hh := hs (i+1+1) (by omega)
        omega
  have hset : {t : ℕ | value t ≤ C}.Finite :=
    Set.Finite.preimage value_injective.injOn (Set.finite_le_nat C)
  obtain ⟨T, hT⟩ := hset.bddAbove
  obtain ⟨t, ht, htb⟩ := hrepeat (max (T+1) (s+1))
  cases t with
  | zero => omega
  | succ t =>
    have hts : s ≤ t := by omega
    have hm := pair_max htb (hs t hts)
    have hnot : ¬ IsPrimorial (rad ((terms (t+1)).getD 1 0 * (terms (t+1)).getD 0 0)) := by
      intro h
      have hg := grow_of_full (t+1) h
      rw [hm] at hg
      exact (Nat.not_lt_of_ge (hs _ (by omega))) hg
    have hx := Nat.mul_pos (pair_pos (t+1)).1 (pair_pos (t+1)).2
    have hc : candidate (terms (t+1)) C := candidate_full hx hC (hCnever _) (by
      rw [if_neg hnot, hm]
      exact hfC)
    have hbound : value (t+1+1) ≤ C := next_le_of_candidate hc
    have h := hT (show t+1+1 ∈ {t : ℕ | value t ≤ C} from hbound)
    omega

private lemma triple_prefix (t : ℕ) :
    ∃ B, ((terms t).getD 1 0 * (terms t).getD 0 0 * value (t+1)).primeFactors =
      prefixPrimes B := by
  classical
  let x := (terms t).getD 1 0 * (terms t).getD 0 0
  have hx : 0 < x := Nat.mul_pos (pair_pos t).1 (pair_pos t).2
  have hc := (next_candidate hx).2.2
  change (if IsPrimorial (rad x) then _ else _) at hc
  change ∃ B, (x * value (t+1)).primeFactors = prefixPrimes B
  by_cases h : IsPrimorial (rad x)
  · rw [if_pos h] at hc
    obtain ⟨B, hB⟩ := hc.2
    exact ⟨B, (rad_eq_primorial_iff _ _).mp hB.symm⟩
  · rw [if_neg h, least_primorial] at hc
    exact ⟨maxFactor x, (rad_eq_primorial_iff _ _).mp hc⟩

/-- Every fixed squarefree kernel divides products of consecutive triples arbitrarily late. -/
theorem recurring_radical_divisibility (m N : ℕ) :
    ∃ n ≥ N, 1 ≤ n ∧ rad m ∣ a n * a (n+1) * a (n+2) := by
  obtain ⟨t, ht, hf⟩ := max_factor_unbounded (maxFactor m) N
  obtain ⟨B, hB⟩ := triple_prefix (t+1)
  change (value t * value (t+1) * value (t+1+1)).primeFactors = prefixPrimes B at hB
  have hpos : 0 < value t * value (t+1) * value (t+1+1) :=
    Nat.mul_pos (Nat.mul_pos (pair_pos t).2 (pair_pos (t+1)).2) (pair_pos (t+1+1)).2
  have hle : maxFactor (value t) ≤ B := by
    apply (factors_le_iff _ _).mp
    rw [← hB]
    exact Nat.primeFactors_mono ⟨value (t+1) * value (t+1+1), by ring⟩ hpos.ne'
  refine ⟨t+2, by omega, by omega, ?_⟩
  rw [a_value, show t+2+1 = (t+1)+2 by omega, a_value,
    show t+2+2 = (t+1+1)+2 by omega, a_value]
  apply (Nat.prod_primeFactors_dvd_iff hpos.ne').mpr
  rw [hB]
  exact (factors_le_iff _ _).mpr (hf.le.trans hle)

/-- Every prime divides terms arbitrarily far along the sequence. -/

theorem recurring_prime_factors (p N : ℕ) (hp : p.Prime) :
    ∃ n ≥ N, 1 ≤ n ∧ p ∣ a n := by
  obtain ⟨t, ht, hf⟩ := max_factor_unbounded p N
  obtain ⟨B, hB⟩ := triple_prefix (t+1)
  change (value t * value (t+1) * value (t+1+1)).primeFactors = prefixPrimes B at hB
  rw [Nat.primeFactors_mul (Nat.mul_ne_zero (pair_pos t).2.ne' (pair_pos (t+1)).2.ne')
    (pair_pos (t+1+1)).2.ne', Nat.primeFactors_mul (pair_pos t).2.ne' (pair_pos (t+1)).2.ne'] at hB
  have hle : maxFactor (value t) ≤ B := by
    apply (factors_le_iff _ _).mp
    intro x hx
    rw [← hB]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hm : p ∈ (value t).primeFactors ∪ (value (t+1)).primeFactors ∪
      (value (t+1+1)).primeFactors := by
    rw [hB]
    exact mem_prefixPrimes.mpr ⟨hp, hf.le.trans hle⟩
  simp only [Finset.mem_union] at hm
  rcases hm with (hm | hm) | hm
  · exact ⟨t+2, by omega, by omega, by rw [a_value]; exact (Nat.mem_primeFactors.mp hm).2.1⟩
  · exact ⟨t+1+2, by omega, by omega, by rw [a_value]; exact (Nat.mem_primeFactors.mp hm).2.1⟩
  · exact ⟨t+1+1+2, by omega, by omega, by rw [a_value]; exact (Nat.mem_primeFactors.mp hm).2.1⟩

open Classical in
/-- Compatibility with the preceding pair, with no freshness or minimization condition. -/
private def Fits (l : List ℕ) (m : ℕ) : Prop :=
  let x := l.getD 1 0 * l.getD 0 0
  if IsPrimorial (rad x) then
    sInf {q : ℕ | q.Prime ∧ ¬ q ∣ x} ∣ m ∧ IsPrimorial (rad (x * m))
  else
    rad (x * m) = primorial (maxFactor x)

private lemma candidate_iff {l : List ℕ} {m : ℕ} :
    candidate l m ↔ 0 < m ∧ m ∉ l ∧ Fits l m := by
  classical
  simp only [candidate, Fits, least_primorial]

/-- A missing integer can be fitted to a later pair once all smaller positive integers have appeared. -/
def H1 : Prop :=
  ∀ m t : ℕ, 3 ≤ m → (∀ j, 0 < j → j < m → j ∈ terms t) →
    m ∉ terms t → ∃ u ≥ t, Fits (terms u) m

/-- The selected prime terms are in increasing order. -/
def H2 : Prop :=
  ∀ i j : ℕ, 0 < i → i < j → (a i).Prime → (a j).Prime → a i < a j

lemma terms_mono {s t : ℕ} (h : s ≤ t) : ∀ i ∈ terms s, i ∈ terms t := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨L, hL⟩ := terms_reverse_append s u
  intro i hi
  rw [← List.mem_reverse, hL]
  exact List.mem_append_left L (List.mem_reverse.mpr hi)

private lemma prefix_covered (m : ℕ) :
    (∀ j, 0 < j → j < m → ∃ t, j ∈ terms t) →
    ∃ t, ∀ j, 0 < j → j < m → j ∈ terms t := by
  induction m with
  | zero => exact fun _ => ⟨0, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    intro h
    obtain ⟨u, hu⟩ := ih (fun j hj hlt => h j hj (by omega))
    by_cases hm : 0 < m
    · obtain ⟨v, hv⟩ := h m hm (by omega)
      refine ⟨max u v, fun j hj hlt => ?_⟩
      by_cases e : j = m
      · exact e ▸ terms_mono (le_max_right _ _) _ hv
      · exact terms_mono (le_max_left _ _) _ (hu j hj (by omega))
    · exact ⟨u, fun _ hj hlt => (show False by omega).elim⟩

private lemma covers_of_fits (h : H1) (m : ℕ) (hm : 0 < m) : ∃ t, m ∈ terms t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : 3 ≤ m
    · obtain ⟨t, ht⟩ := prefix_covered m (fun j hj hlt => ih j hlt hj)
      by_cases hmem : m ∈ terms t
      · exact ⟨t, hmem⟩
      obtain ⟨u, hu, hf⟩ := h m t hs ht hmem
      by_cases huM : m ∈ terms u
      · exact ⟨u, huM⟩
      have hc : candidate (terms u) m := candidate_iff.mpr ⟨hm, huM, hf⟩
      have hle := next_le_of_candidate hc
      have hn := next_candidate (Nat.mul_pos (pair_pos u).1 (pair_pos u).2)
      have he : next (terms u) = m := by
        by_contra hne
        exact hn.2.1 (terms_mono hu _ (ht _ hn.1 (lt_of_le_of_ne hle hne)))
      exact ⟨u+1, by rw [terms, ← he]; simp⟩
    · refine ⟨0, ?_⟩
      change m ∈ [2, 1]
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> decide

lemma fits_of_surjective (h : Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) : H1 := by
  intro m t hm _ hmabsent
  obtain ⟨n, hn, he⟩ := h (show 1 ≤ m by omega)
  change 1 ≤ n at hn
  have h3 : 3 ≤ n := by
    by_contra! hnot
    have hn' : n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl
    · rw [a_one] at he
      omega
    · rw [show (2 : ℕ) = 0+2 by rfl, a_value] at he
      have h0 : value 0 = 2 := rfl
      omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h3
  have hv : value (u+1) = m := by
    rw [hu, show 3+u = u+1+2 by omega, a_value] at he
    exact he
  have htu : t ≤ u := by
    by_contra! htu
    exact hmabsent (hv ▸ terms_contain_earlier (show u+1 ≤ t by omega))
  have hc := next_candidate (Nat.mul_pos (pair_pos u).1 (pair_pos u).2)
  rw [← value_succ, hv] at hc
  exact ⟨u, htu, (candidate_iff.mp hc).2.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374404.main := by
  intro h1 h2
  refine ⟨⟨fun _ hi => a_positive hi, a_inj, ?_⟩, h2⟩
  intro m hm
  change 1 ≤ m at hm
  obtain ⟨t, ht⟩ := covers_of_fits h1 m hm
  rcases term_mem_cases ht with rfl | ⟨i, _, hi⟩
  · exact ⟨1, by decide, a_one⟩
  · exact ⟨i+2, by simp, (a_value i).trans hi⟩

end OMA.R_oeis_a374404_R1
