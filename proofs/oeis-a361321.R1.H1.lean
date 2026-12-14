import OMAReductions.R_oeis_a361321_R1
import Mathlib.Tactic

-- Step oeis-a361321.R1.H1 (proverK1q).
-- Everything below up to the final theorem is the merged parent proof proofs/oeis-a361321.lean
-- copied verbatim (credit to its authors), with its final theorem renamed from OMA.solution to
-- OMA.rootSolution_oeis_a361321. Reduction R1: reductions/oeis-a361321.R1.lean on main.

/-!
# Every nonprime squarefree number occurs in A361321

Write `r n` for the sequence. Suppose a nonprime squarefree `c` never occurs and say that a term
*shares* if it has a prime in common with `c`.

1. The first term with a prime factor above a bound `Q` is a product `l * q` of two primes, and
   every earlier term is at most `2 * Q * Q`.
2. Every prime divides infinitely many terms.
3. Late enough, a sharing term that follows a non-sharing one is divisible by `c`, since otherwise
   `c` itself would be chosen next. Hence sharing terms come in runs of length at most two, headed
   by a multiple of `c`. If `F` heads a run and `p` divides `c`, then `F / p` was admissible when
   `F` was chosen, so it occurred earlier, and it is the second term of some run. Distinct pairs
   `(F, p)` give distinct quotients, so with two primes `p` there are only boundedly many runs.
   Therefore all late terms share.
4. Then the product of two large primes never occurs either, so all late terms share with it too.
   A late term `l * q` as in step 1 cannot share with both.
-/

namespace Yellow361

open Finset

/-- The defining properties of the sequence, with the indices shifted. -/
structure Greedy (r : ℕ → ℕ) : Prop where
  zero : r 0 = 1
  one : r 1 = 6
  adm : ∀ n, Squarefree (r (n + 2)) ∧ ¬ (r (n + 2)).Prime ∧ (∀ i < n + 2, r i ≠ r (n + 2)) ∧
    ¬ Nat.Coprime (r (n + 2)) (r (n + 1)) ∧ Nat.Coprime (r (n + 2)) (r n) ∧
    ¬ r (n + 2) ∣ r (n + 1)
  least : ∀ n m, Squarefree m → ¬ m.Prime → (∀ i < n + 2, r i ≠ m) →
    ¬ Nat.Coprime m (r (n + 1)) → Nat.Coprime m (r n) → ¬ m ∣ r (n + 1) → r (n + 2) ≤ m

variable {r : ℕ → ℕ}

lemma sf (h : Greedy r) : ∀ n, Squarefree (r n)
  | 0 => by rw [h.zero]; exact squarefree_one
  | 1 => by
    rw [h.one, show (6 : ℕ) = 2 * 3 by norm_num]
    exact (Nat.squarefree_mul (by norm_num)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  | n + 2 => (h.adm n).1

lemma pos (h : Greedy r) (n : ℕ) : 0 < r n :=
  Nat.pos_of_ne_zero (sf h n).ne_zero

lemma inj (h : Greedy r) : Function.Injective r := by
  have key : ∀ i j, i < j → r i ≠ r j := by
    intro i j hij
    match j, hij with
    | 1, hij =>
      have : i = 0 := by omega
      rw [this, h.zero, h.one]
      norm_num
    | n + 2, hij => exact (h.adm n).2.2.1 i hij
  intro i j e
  rcases lt_trichotomy i j with c | c | c
  · exact absurd e (key i j c)
  · exact c
  · exact absurd e.symm (key j i c)

lemma large (h : Greedy r) (c : ℕ) : ∃ N, ∀ n ≥ N, c < r n := by
  have fin : {n | r n ≤ c}.Finite :=
    (Set.finite_Iic c).preimage (inj h).injOn
  obtain ⟨N, hN⟩ := fin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hc
  have : n ≤ N := hN (show r n ≤ c by omega)
  omega

lemma primes_unbounded (h : Greedy r) (Q : ℕ) : ∃ n p, p.Prime ∧ Q < p ∧ p ∣ r n := by
  by_contra hc
  have bound : ∀ n, r n ≤ ∏ p ∈ (range (Q + 1)).filter Nat.Prime, p := by
    intro n
    refine Nat.le_of_dvd (prod_pos fun p hp => (mem_filter.mp hp).2.pos) ?_
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (sf h n)]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hp' := Nat.mem_primeFactors.mp hp
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hp'.1⟩
    by_contra hlt
    exact hc ⟨n, p, hp'.1, by omega, hp'.2.1⟩
  obtain ⟨N, hN⟩ := large h (∏ p ∈ (range (Q + 1)).filter Nat.Prime, p)
  exact absurd (bound N) (not_le.mpr (hN N le_rfl))

/-- Each term has a prime that does not divide the term before it. -/
lemma new_prime (h : Greedy r) (n : ℕ) : ∃ l, l.Prime ∧ l ∣ r (n + 1) ∧ ¬ l ∣ r n := by
  have nd : ¬ r (n + 1) ∣ r n := by
    cases n with
    | zero => rw [h.zero, h.one]; norm_num
    | succ k => exact (h.adm k).2.2.2.2.2
  by_contra hc
  apply nd
  rw [← Nat.prod_primeFactors_of_squarefree (sf h (n + 1))]
  refine prod_primes_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime) fun p hp => ?_
  have hp' := Nat.mem_primeFactors.mp hp
  by_contra hn
  exact hc ⟨p, hp'.1, hp'.2.1, hn⟩

lemma two_sf {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    Squarefree (p * q) ∧ ¬ (p * q).Prime :=
  ⟨(Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr ne)).mpr ⟨hp.squarefree, hq.squarefree⟩,
    Nat.not_prime_mul hp.ne_one hq.ne_one⟩

/-- The first term having a prime factor above `Q` is a product of two primes. -/
lemma appear (h : Greedy r) (Q : ℕ) (hQ : 6 ≤ Q) :
    ∃ j l q, l.Prime ∧ q.Prime ∧ l ≤ Q ∧ Q < q ∧ r (j + 2) = l * q ∧ l ∣ r (j + 1) ∧
      ¬ l ∣ r j ∧ (∀ i < j + 2, r i ≤ 2 * Q * Q) := by
  classical
  have ex : ∃ n, ∃ p, p.Prime ∧ Q < p ∧ p ∣ r n := primes_unbounded h Q
  obtain ⟨n, ⟨q, hq, hQq, hqr⟩, first⟩ :
      ∃ n, (∃ p, p.Prime ∧ Q < p ∧ p ∣ r n) ∧ ∀ i < n, ¬ ∃ p, p.Prime ∧ Q < p ∧ p ∣ r i :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have small : ∀ i < n, ∀ p, p.Prime → p ∣ r i → p ≤ Q := by
    intro i hi p hp hd
    by_contra hlt
    exact first i hi ⟨p, hp, by omega, hd⟩
  have two : 2 ≤ n := by
    by_contra hlt
    have le : q ≤ r n := Nat.le_of_dvd (pos h n) hqr
    have : n = 0 ∨ n = 1 := by omega
    rcases this with e | e
    · rw [e, h.zero] at le
      omega
    · rw [e, h.one] at le
      omega
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have QQ : Q ≤ 2 * Q * Q := by nlinarith
  have bound : ∀ i < j + 2, r i ≤ 2 * Q * Q := by
    intro i hi
    match i, hi with
    | 0, _ => rw [h.zero]; omega
    | 1, _ => rw [h.one]; omega
    | k + 2, hi =>
      obtain ⟨l, hl, hl1, hl0⟩ := new_prime h k
      have lQ : l ≤ Q := small (k + 1) (by omega) l hl hl1
      obtain ⟨t, ht, htQ, ht2⟩ := Nat.exists_prime_lt_and_le_two_mul Q (by omega)
      have tn : ∀ i < j + 2, ¬ t ∣ r i := fun i hi hd => by
        have := small i hi t ht hd
        omega
      have ne : l ≠ t := by omega
      have le := h.least k (l * t) (two_sf hl ht ne).1 (two_sf hl ht ne).2
        (fun i hi' e => tn i (by omega) (e ▸ dvd_mul_left t l))
        (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, dvd_mul_right l t, hl1⟩)
        (Nat.Coprime.mul_left (hl.coprime_iff_not_dvd.mpr hl0)
          (ht.coprime_iff_not_dvd.mpr (tn k (by omega))))
        (fun d => tn (k + 1) (by omega) (dvd_trans (dvd_mul_left t l) d))
      calc r (k + 2) ≤ l * t := le
        _ ≤ Q * (2 * Q) := Nat.mul_le_mul lQ ht2
        _ = 2 * Q * Q := by ring
  have ex' : ∃ p, Q < p ∧ p.Prime := by
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (Q + 1)
    exact ⟨p, by omega, hpr⟩
  obtain ⟨t, ⟨htQ, ht⟩, tq⟩ : ∃ t, (Q < t ∧ t.Prime) ∧ t ≤ q :=
    ⟨Nat.find ex', Nat.find_spec ex', Nat.find_min' ex' ⟨hQq, hq⟩⟩
  obtain ⟨l, hl, hl2, hl1⟩ := Nat.Prime.not_coprime_iff_dvd.mp (h.adm j).2.2.2.1
  have hl0 : ¬ l ∣ r j := fun d =>
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hl2, d⟩ (h.adm j).2.2.2.2.1
  have lQ : l ≤ Q := small (j + 1) (by omega) l hl hl1
  have tn : ∀ i < j + 2, ¬ t ∣ r i := fun i hi hd => by
    have := small i hi t ht hd
    omega
  have ne : l ≠ t := by omega
  have le := h.least j (l * t) (two_sf hl ht ne).1 (two_sf hl ht ne).2
    (fun i hi e => tn i hi (e ▸ dvd_mul_left t l))
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, dvd_mul_right l t, hl1⟩)
    (Nat.Coprime.mul_left (hl.coprime_iff_not_dvd.mpr hl0)
      (ht.coprime_iff_not_dvd.mpr (tn j (by omega))))
    (fun d => tn (j + 1) (by omega) (dvd_trans (dvd_mul_left t l) d))
  have lq : l ≠ q := by omega
  have dvd : l * q ∣ r (j + 2) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hl hq).mpr lq) hl2 hqr
  have ge : l * q ≤ r (j + 2) := Nat.le_of_dvd (pos h _) dvd
  have mono : l * t ≤ l * q := Nat.mul_le_mul_left l tq
  exact ⟨j, l, q, hl, hq, lQ, hQq, by omega, hl1, hl0, bound⟩

lemma infinitely (h : Greedy r) (p : ℕ) (hp : p.Prime) (N : ℕ) : ∃ n > N, p ∣ r n := by
  by_contra hc
  have free : ∀ n > N, ¬ p ∣ r n := fun n hn d => hc ⟨n, hn, d⟩
  obtain ⟨B, leB⟩ : ∃ B, ∀ i ≤ N + 2, r i ≤ B :=
    ⟨∑ i ∈ range (N + 3), r i, fun i hi =>
      single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 65536 * p ^ 3 + B + 6 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 16 * p * X := ⟨_, rfl⟩
  have p2 : 2 ≤ p := hp.two_le
  have XQ : X ≤ Q := hQ ▸ Nat.le_mul_of_pos_left X (by omega)
  obtain ⟨j, l, q, hl, hq, lQ, hQq, e, hl1, hl0, bound⟩ := appear h Q (by omega)
  have jN : N < j := by
    by_contra hlt
    have le := leB (j + 2) (by omega)
    have : q ≤ r (j + 2) := Nat.le_of_dvd (pos h _) (e ▸ dvd_mul_left q l)
    omega
  obtain ⟨t1, p1, a1, b1⟩ := Nat.exists_prime_lt_and_le_two_mul X (by omega)
  obtain ⟨t2, p2', a2, b2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * X) (by omega)
  obtain ⟨t3, p3, a3, b3⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * X) (by omega)
  obtain ⟨t4, p4, a4, b4⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * X) (by omega)
  have pick : ∃ t, t.Prime ∧ X < t ∧ t ≤ 16 * X ∧ ¬ t ∣ r j * l := by
    by_contra hn
    have d1 : t1 ∣ r j * l := by
      by_contra d
      exact hn ⟨t1, p1, a1, by omega, d⟩
    have d2 : t2 ∣ r j * l := by
      by_contra d
      exact hn ⟨t2, p2', by omega, by omega, d⟩
    have d3 : t3 ∣ r j * l := by
      by_contra d
      exact hn ⟨t3, p3, by omega, by omega, d⟩
    have d4 : t4 ∣ r j * l := by
      by_contra d
      exact hn ⟨t4, p4, by omega, by omega, d⟩
    have c12 : Nat.Coprime t1 t2 := (Nat.coprime_primes p1 p2').mpr (by omega)
    have c13 : Nat.Coprime t1 t3 := (Nat.coprime_primes p1 p3).mpr (by omega)
    have c14 : Nat.Coprime t1 t4 := (Nat.coprime_primes p1 p4).mpr (by omega)
    have c23 : Nat.Coprime t2 t3 := (Nat.coprime_primes p2' p3).mpr (by omega)
    have c24 : Nat.Coprime t2 t4 := (Nat.coprime_primes p2' p4).mpr (by omega)
    have c34 : Nat.Coprime t3 t4 := (Nat.coprime_primes p3 p4).mpr (by omega)
    have all : t1 * (t2 * (t3 * t4)) ∣ r j * l :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.mul_right c12 (Nat.Coprime.mul_right c13 c14)) d1
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_right c23 c24) d2
          (Nat.Coprime.mul_dvd_of_dvd_of_dvd c34 d3 d4))
    have le := Nat.le_of_dvd (Nat.mul_pos (pos h j) hl.pos) all
    have low : X * (X * (X * X)) ≤ t1 * (t2 * (t3 * t4)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    have up : r j * l ≤ 2 * Q * Q * Q := Nat.mul_le_mul (bound j (by omega)) lQ
    have eq : 2 * Q * Q * Q = (8192 * p ^ 3) * X ^ 3 := by rw [hQ]; ring
    have lt : (8192 * p ^ 3) * X ^ 3 < X * X ^ 3 := by
      apply Nat.mul_lt_mul_of_pos_right
      · have : 0 < p ^ 3 := pow_pos hp.pos 3
        omega
      · exact pow_pos (by omega) 3
    have e4 : X * (X * (X * X)) = X * X ^ 3 := by ring
    omega
  obtain ⟨t, ht, tX, tle, tnd⟩ := pick
  have tj : ¬ t ∣ r j := fun d => tnd (d.mul_right l)
  have tl : l ≠ t := fun c => tnd (c ▸ dvd_mul_left l (r j))
  have pj : ¬ p ∣ r j := free j jN
  have pj1 : ¬ p ∣ r (j + 1) := free (j + 1) (by omega)
  have pl : p ≠ l := fun c => pj1 (c ▸ hl1)
  have pt : p ≠ t := by
    have : p ≤ p ^ 3 := Nat.le_self_pow (by omega) p
    omega
  have cop : Nat.Coprime (p * l) t :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp ht).mpr pt) ((Nat.coprime_primes hl ht).mpr tl)
  have msf : Squarefree (p * l * t) :=
    (Nat.squarefree_mul cop).mpr ⟨(two_sf hp hl pl).1, ht.squarefree⟩
  have mnp : ¬ (p * l * t).Prime :=
    Nat.not_prime_mul (by
      have := Nat.mul_le_mul p2 hl.two_le
      omega) ht.ne_one
  have tm : t ≤ p * l * t := Nat.le_mul_of_pos_left t (Nat.mul_pos hp.pos hl.pos)
  have pm : p ∣ p * l * t := dvd_mul_of_dvd_left (dvd_mul_right p l) t
  have lm : l ∣ p * l * t := dvd_mul_of_dvd_left (dvd_mul_left l p) t
  have le := h.least j (p * l * t) msf mnp
    (by
      intro i hi c
      have pi : p ∣ r i := c ▸ pm
      have iN : i ≤ N := by
        by_contra hlt
        exact free i (by omega) pi
      have := leB i (by omega)
      omega)
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, lm, hl1⟩)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr pj)
      (hl.coprime_iff_not_dvd.mpr hl0)) (ht.coprime_iff_not_dvd.mpr tj))
    (fun d => pj1 (dvd_trans pm d))
  have small : p * l * t ≤ l * Q := by
    calc p * l * t ≤ p * l * (16 * X) := Nat.mul_le_mul_left _ tle
      _ = l * Q := by rw [hQ]; ring
  have : l * Q < l * q := Nat.mul_lt_mul_of_pos_left hQq hl.pos
  omega

/-- A number that never occurs eventually meets every term. -/
lemma eventually_shares (h : Greedy r) (c : ℕ) (hc : Squarefree c) (hcp : ¬ c.Prime)
    (miss : ∀ n, r n ≠ c) : ∃ N, ∀ n ≥ N, ¬ Nat.Coprime (r n) c := by
  classical
  by_contra hcon
  have freq : ∀ N, ∃ n ≥ N, Nat.Coprime (r n) c := by
    intro N
    by_contra hn
    exact hcon ⟨N, fun n hn' cp => hn ⟨n, hn', cp⟩⟩
  have c1 : c ≠ 1 := fun e => miss 0 (by rw [h.zero, e])
  obtain ⟨p1, hp1, d1⟩ := Nat.exists_prime_and_dvd c1
  have other : ∀ p, p.Prime → p ∣ c → ∃ p', p'.Prime ∧ p' ∣ c ∧ p' ≠ p := by
    intro p hp hpc
    obtain ⟨k, hk⟩ := hpc
    have k1 : k ≠ 1 := fun e => hcp (by rw [hk, e, mul_one]; exact hp)
    obtain ⟨p', hp', hk'⟩ := Nat.exists_prime_and_dvd k1
    refine ⟨p', hp', hk ▸ dvd_mul_of_dvd_right hk' p, fun e => ?_⟩
    have : p * p ∣ c := hk ▸ mul_dvd_mul_left p (e ▸ hk')
    exact hp.ne_one (Nat.isUnit_iff.mp (hc p this))
  obtain ⟨p2, hp2, d2, ne⟩ := other p1 hp1 d1
  obtain ⟨N0, hN0⟩ := large h c
  obtain ⟨f, hf, cf⟩ := freq (N0 + 2)
  let share : ℕ → Prop := fun n => ¬ Nat.Coprime (r n) c
  let start : ℕ → Prop := fun i => f ≤ i ∧ ¬ share i ∧ share (i + 1)
  have nsf : ¬ share f := fun s => s cf
  have full : ∀ i, start i → c ∣ r (i + 1) := by
    rintro i ⟨hi, ni, si⟩
    by_contra nd
    have le := h.least i c hc hcp (fun k _ => miss k)
      (fun cp => si cp.symm) (Nat.Coprime.symm (not_not.mp ni)) nd
    have := hN0 (i + 2) (by omega)
    omega
  have three : ∀ s, f ≤ s → share s → share (s + 1) → share (s + 2) → False := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun a _ _ => nsf a
    | succ t ht ih =>
      intro a b d
      by_cases st : share t
      · exact ih st a b
      · have fl := full t ⟨ht, st, a⟩
        exact d (Nat.Coprime.coprime_dvd_right fl (h.adm (t + 1)).2.2.2.2.1)
  have second : ∀ j, f < j → share j → ¬ c ∣ r j → ∃ s, start s ∧ j = s + 2 := by
    intro j hj sj nd
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have si : share i := by
      by_contra ni
      exact nd (full i ⟨by omega, fun s => s ni, sj⟩)
    have fi : f ≠ i := fun e => nsf (e ▸ si)
    obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
    refine ⟨s, ⟨by omega, fun ss => ?_, si⟩, rfl⟩
    exact three s (by omega) ss si sj
  have quot : ∀ i, start i → ∀ p, p.Prime → p ∣ c → ∃ j < i + 1, r j * p = r (i + 1) := by
    intro i st p hp hpc
    have fl := full i st
    obtain ⟨hi, ni, si⟩ := st
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have ci : Nat.Coprime (r (k + 1)) c := not_not.mp ni
    obtain ⟨d, hd⟩ : p ∣ r (k + 2) := dvd_trans hpc fl
    have dF : d ∣ r (k + 2) := hd ▸ dvd_mul_left d p
    obtain ⟨g, hg, gF, gi⟩ := Nat.Prime.not_coprime_iff_dvd.mp (h.adm k).2.2.2.1
    have gc : ¬ g ∣ c := fun gc =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨g, hg, gi, gc⟩ ci
    have gd : g ∣ d := by
      rcases (hg.dvd_mul).mp (hd ▸ gF) with x | x
      · have : g = p := (Nat.prime_dvd_prime_iff_eq hg hp).mp x
        exact absurd (this ▸ hpc) gc
      · exact x
    obtain ⟨p', hp', hp'c, hne⟩ := other p hp hpc
    have p'd : p' ∣ d := by
      rcases (hp'.dvd_mul).mp (hd ▸ dvd_trans hp'c fl) with x | x
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp' hp).mp x) hne
      · exact x
    have gp : g ≠ p' := fun e => gc (e ▸ hp'c)
    have dnp : ¬ d.Prime := by
      intro dp
      have a := (Nat.prime_dvd_prime_iff_eq hg dp).mp gd
      have b := (Nat.prime_dvd_prime_iff_eq hp' dp).mp p'd
      exact gp (a.trans b.symm)
    have p'i : ¬ p' ∣ r (k + 1) := fun x =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p', hp', x, hp'c⟩ ci
    by_contra hn
    have unused : ∀ j < k + 2, r j ≠ d := fun j hj e =>
      hn ⟨j, by omega, by rw [e, mul_comm]; exact hd.symm⟩
    have le := h.least k d (Squarefree.squarefree_of_dvd dF (sf h _)) dnp unused
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨g, hg, gd, gi⟩)
      (Nat.Coprime.coprime_dvd_left dF (h.adm k).2.2.2.2.1)
      (fun x => p'i (dvd_trans p'd x))
    have d0 : 0 < d := Nat.pos_of_dvd_of_pos dF (pos h _)
    have : d < p * d := lt_mul_of_one_lt_left d0 hp.one_lt
    omega
  have few : ∀ T : Finset ℕ, (∀ i ∈ T, start i) → T.card ≤ f + 1 := by
    intro T hT
    obtain ⟨K, hK⟩ : ∃ K, ∀ i ∈ T, i < K :=
      ⟨T.sup id + 1, fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∀ i, i ∈ S ↔ i < K ∧ start i :=
      ⟨(range K).filter start, fun i => by rw [mem_filter, mem_range]⟩
    have TS : T ⊆ S := fun i hi => (hS i).mpr ⟨hK i hi, hT i hi⟩
    refine le_trans (card_le_card TS) ?_
    have Pp : ∀ p ∈ ({p1, p2} : Finset ℕ), p.Prime ∧ p ∣ c := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact ⟨hp1, d1⟩
      · rw [mem_singleton.mp hp]
        exact ⟨hp2, d2⟩
    have wit : ∀ x : ℕ × ℕ, ∃ j, x ∈ S ×ˢ ({p1, p2} : Finset ℕ) →
        j < x.1 + 1 ∧ r j * x.2 = r (x.1 + 1) := by
      intro x
      by_cases hx : x ∈ S ×ˢ ({p1, p2} : Finset ℕ)
      · obtain ⟨hi, hp⟩ := mem_product.mp hx
        obtain ⟨j, hj⟩ := quot x.1 ((hS _).mp hi).2 x.2 (Pp _ hp).1 (Pp _ hp).2
        exact ⟨j, fun _ => hj⟩
      · exact ⟨0, fun c => absurd c hx⟩
    choose J hJ using wit
    have maps : ∀ x ∈ S ×ˢ ({p1, p2} : Finset ℕ),
        J x ∈ range (f + 1) ∪ S.image (· + 2) := by
      intro x hx
      obtain ⟨hi, hp⟩ := mem_product.mp hx
      obtain ⟨lt, eq⟩ := hJ x hx
      have iK := ((hS _).mp hi).1
      have fl := full x.1 ((hS _).mp hi).2
      obtain ⟨p', hp', hp'c, hne⟩ := other x.2 (Pp _ hp).1 (Pp _ hp).2
      have p'J : p' ∣ r (J x) := by
        rcases (hp'.dvd_mul).mp (eq ▸ dvd_trans hp'c fl) with y | y
        · exact y
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp' (Pp _ hp).1).mp y) hne
      have sJ : share (J x) := Nat.Prime.not_coprime_iff_dvd.mpr ⟨p', hp', p'J, hp'c⟩
      have nfull : ¬ c ∣ r (J x) := by
        intro cd
        have pJ : x.2 ∣ r (J x) := dvd_trans (Pp _ hp).2 cd
        have : x.2 * x.2 ∣ r (x.1 + 1) := eq ▸ mul_dvd_mul_right pJ x.2
        exact (Pp _ hp).1.ne_one (Nat.isUnit_iff.mp (sf h _ x.2 this))
      rcases le_or_gt (J x) f with c' | c'
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · obtain ⟨s, st, es⟩ := second (J x) c' sJ nfull
        refine mem_union_right _ (mem_image.mpr ⟨s, (hS s).mpr ⟨?_, st⟩, es.symm⟩)
        omega
    have injJ : Set.InjOn J (S ×ˢ ({p1, p2} : Finset ℕ) : Finset (ℕ × ℕ)) := by
      intro x hx y hy e
      have hx' : x ∈ S ×ˢ ({p1, p2} : Finset ℕ) := hx
      have hy' : y ∈ S ×ˢ ({p1, p2} : Finset ℕ) := hy
      obtain ⟨hix, hpx⟩ := mem_product.mp hx'
      obtain ⟨hiy, hpy⟩ := mem_product.mp hy'
      have ex := (hJ x hx').2
      have ey := (hJ y hy').2
      rw [← e] at ey
      have pe : x.2 = y.2 := by
        by_contra hne
        have fl := full x.1 ((hS _).mp hix).2
        have yx : y.2 ∣ r (J x) := by
          rcases ((Pp _ hpy).1.dvd_mul).mp (ex.symm ▸ dvd_trans (Pp _ hpy).2 fl) with z | z
          · exact z
          · exact absurd ((Nat.prime_dvd_prime_iff_eq (Pp _ hpy).1 (Pp _ hpx).1).mp z).symm hne
        have : y.2 * y.2 ∣ r (y.1 + 1) := ey ▸ mul_dvd_mul_right yx y.2
        exact (Pp _ hpy).1.ne_one (Nat.isUnit_iff.mp (sf h _ y.2 this))
      have ie : x.1 + 1 = y.1 + 1 := inj h (by rw [← ex, ← ey, pe])
      exact Prod.ext (by omega) pe
    have count := card_le_card_of_injOn J maps injJ
    have two : ({p1, p2} : Finset ℕ).card = 2 := card_pair ne.symm
    rw [card_product, two] at count
    have u := card_union_le (range (f + 1)) (S.image (· + 2))
    have im : (S.image (· + 2)).card ≤ S.card := card_image_le
    rw [card_range] at u
    omega
  have many : {i | start i}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun K => ?_
    obtain ⟨e, he, ce⟩ := freq (max (K + 1) f)
    have ex : ∃ m, e < m ∧ share m := by
      obtain ⟨m, hm, dm⟩ := infinitely h p1 hp1 e
      exact ⟨m, hm, Nat.Prime.not_coprime_iff_dvd.mpr ⟨p1, hp1, dm, d1⟩⟩
    obtain ⟨m, ⟨em, sm⟩, least⟩ : ∃ m, (e < m ∧ share m) ∧ ∀ i < m, ¬ (e < i ∧ share i) :=
      ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
    have before : ¬ share (m - 1) := by
      intro s
      by_cases c' : m - 1 = e
      · exact s (c' ▸ ce)
      · exact least (m - 1) (by omega) ⟨by omega, s⟩
    refine ⟨m - 1, ⟨by omega, before, ?_⟩, by omega⟩
    rw [show m - 1 + 1 = m by omega]
    exact sm
  obtain ⟨T, hT, card⟩ := many.exists_subset_card_eq (f + 2)
  have := few T fun i hi => hT hi
  omega

theorem main (h : Greedy r) (m : ℕ) (hm : Squarefree m) (hmp : ¬ m.Prime) : ∃ n, r n = m := by
  by_contra hcon
  have miss : ∀ n, r n ≠ m := fun n e => hcon ⟨n, e⟩
  obtain ⟨M, hM⟩ := eventually_shares h m hm hmp miss
  obtain ⟨B, mB, leB⟩ : ∃ B, m + 6 ≤ B ∧ ∀ i < M, r i ≤ B := by
    refine ⟨m + 6 + ∑ i ∈ range M, r i, by omega, fun i hi => ?_⟩
    have := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  obtain ⟨w1, hw1, p1⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨w2, hw2, p2⟩ := Nat.exists_infinite_primes (w1 + 1)
  have ne : w1 ≠ w2 := by omega
  have big : ∀ g, g.Prime → g ∣ w1 * w2 → g = w1 ∨ g = w2 := by
    intro g hg d
    rcases (hg.dvd_mul).mp d with x | x
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hg p1).mp x)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hg p2).mp x)
  have m0 : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have miss2 : ∀ n, r n ≠ w1 * w2 := by
    intro n e
    rcases lt_or_ge n M with c | c
    · have := leB n c
      have : w1 ≤ w1 * w2 := Nat.le_mul_of_pos_right w1 p2.pos
      omega
    · obtain ⟨g, hg, a, b⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hM n c)
      rw [e] at a
      have le := Nat.le_of_dvd m0 b
      rcases big g hg a with x | x <;> omega
  obtain ⟨M', hM'⟩ := eventually_shares h (w1 * w2) (two_sf p1 p2 ne).1 (two_sf p1 p2 ne).2 miss2
  obtain ⟨Q, wQ, leQ⟩ : ∃ Q, w2 + B ≤ Q ∧ ∀ i < M + M', r i ≤ Q := by
    refine ⟨w2 + B + ∑ i ∈ range (M + M'), r i, by omega, fun i hi => ?_⟩
    have := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  obtain ⟨j, l, q, hl, hq, -, hQq, e, -, -, -⟩ := appear h Q (by omega)
  have jN : M + M' ≤ j + 2 := by
    by_contra c
    have le := leQ (j + 2) (by omega)
    have : q ≤ r (j + 2) := Nat.le_of_dvd (pos h _) (e ▸ dvd_mul_left q l)
    omega
  obtain ⟨g, hg, a, b⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hM (j + 2) (by omega))
  obtain ⟨g', hg', a', b'⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hM' (j + 2) (by omega))
  rw [e] at a a'
  have gm := Nat.le_of_dvd m0 b
  have gl : g = l := by
    rcases (hg.dvd_mul).mp a with x | x
    · exact (Nat.prime_dvd_prime_iff_eq hg hl).mp x
    · have := (Nat.prime_dvd_prime_iff_eq hg hq).mp x
      omega
  have g'w := big g' hg' b'
  have g'l : g' = l := by
    rcases (hg'.dvd_mul).mp a' with x | x
    · exact (Nat.prime_dvd_prime_iff_eq hg' hl).mp x
    · have := (Nat.prime_dvd_prime_iff_eq hg' hq).mp x
      rcases g'w with y | y <;> omega
  rcases g'w with y | y <;> omega

end Yellow361

namespace Yellow361

open OMA.S_oeis_a361321 in
/-- The list definition satisfies the defining properties. -/
lemma greedy : Greedy (fun n => OMA.S_oeis_a361321.a (n + 1)) ∧
    ∀ n, OMA.S_oeis_a361321.P (OMA.S_oeis_a361321.a (n + 1)) := by
  set r : ℕ → ℕ := fun n => a (n + 1) with hr
  have shape : ∀ n, ∃ b c l, build (n + 2) = b :: c :: l := by
    intro n
    induction n with
    | zero => exact ⟨6, 1, [], by rw [build]⟩
    | succ n ih =>
      obtain ⟨b, c, l, e⟩ := ih
      refine ⟨_, b, c :: l, by rw [build, e]⟩
  have cons : ∀ n, build (n + 1) = r n :: build n := by
    intro n
    match n with
    | 0 => simp [hr, a, build]
    | 1 => simp [hr, a, build]
    | k + 2 =>
      obtain ⟨b, c, l, e⟩ := shape k
      have h3 : build (k + 3) = sInf {m : ℕ | P m ∧ m ∉ (b :: c :: l) ∧ 1 < Nat.gcd m b ∧
          Nat.gcd m c = 1 ∧ ¬ m ∣ b} :: b :: c :: l := by
        rw [build, e]
      have head : r (k + 2) = sInf {m : ℕ | P m ∧ m ∉ (b :: c :: l) ∧ 1 < Nat.gcd m b ∧
          Nat.gcd m c = 1 ∧ ¬ m ∣ b} := by
        simp only [hr, a, h3, List.headD_cons]
      rw [head, h3, e]
  have mem : ∀ n x, x ∈ build n ↔ ∃ i < n, r i = x := by
    intro n x
    induction n with
    | zero => simp [build]
    | succ n ih =>
      rw [cons n, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨i, hi, e⟩)
        · exact ⟨n, by omega, h.symm⟩
        · exact ⟨i, by omega, e⟩
      · rintro ⟨i, hi, e⟩
        by_cases c : i = n
        · exact Or.inl (by rw [← e, c])
        · exact Or.inr ⟨i, by omega, e⟩
  have two : ∀ n, build (n + 2) = r (n + 1) :: r n :: build n := by
    intro n
    rw [cons (n + 1), cons n]
  let S : ℕ → Set ℕ := fun n => {m : ℕ | P m ∧ m ∉ build (n + 2) ∧ 1 < Nat.gcd m (r (n + 1)) ∧
    Nat.gcd m (r n) = 1 ∧ ¬ m ∣ r (n + 1)}
  have value : ∀ n, r (n + 2) = sInf (S n) := by
    intro n
    have h3 : build (n + 3) = sInf (S n) :: build (n + 2) := by
      simp only [S]
      rw [build, two n]
    have := cons (n + 2)
    rw [h3] at this
    exact (List.cons.inj this).1.symm
  have nonempty : ∀ n, Squarefree (r (n + 1)) → Squarefree (r n) → ¬ r (n + 1) ∣ r n →
      (S n).Nonempty := by
    intro n s1 s0 nd
    have l_ex : ∃ l, l.Prime ∧ l ∣ r (n + 1) ∧ ¬ l ∣ r n := by
      by_contra hc
      apply nd
      rw [← Nat.prod_primeFactors_of_squarefree s1]
      refine Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime)
        fun p hp => ?_
      have hp' := Nat.mem_primeFactors.mp hp
      by_contra hn
      exact hc ⟨p, hp'.1, hp'.2.1, hn⟩
    obtain ⟨l, hl, hl1, hl0⟩ := l_ex
    obtain ⟨B, hB⟩ : ∃ B, ∀ i < n + 2, r i ≤ B :=
      ⟨∑ i ∈ Finset.range (n + 2), r i, fun i hi => Finset.single_le_sum (f := r)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)⟩
    obtain ⟨t, ht1, ht⟩ := Nat.exists_infinite_primes (B + l + 1)
    have p0 : 0 < r n := Nat.pos_of_ne_zero s0.ne_zero
    have p1 : 0 < r (n + 1) := Nat.pos_of_ne_zero s1.ne_zero
    have le0 := hB n (by omega)
    have le1 := hB (n + 1) (by omega)
    have t0 : ¬ t ∣ r n := fun d => by
      have := Nat.le_of_dvd p0 d
      omega
    have t1 : ¬ t ∣ r (n + 1) := fun d => by
      have := Nat.le_of_dvd p1 d
      omega
    have ne : l ≠ t := by omega
    refine ⟨l * t, two_sf hl ht ne, ?_, ?_, ?_, fun d => t1 (dvd_trans (dvd_mul_left t l) d)⟩
    · intro h
      obtain ⟨i, hi, e⟩ := (mem _ _).mp h
      have : t ≤ l * t := Nat.le_mul_of_pos_left t hl.pos
      have := hB i hi
      omega
    · have d : l ∣ Nat.gcd (l * t) (r (n + 1)) := Nat.dvd_gcd (dvd_mul_right l t) hl1
      have g0 : 0 < Nat.gcd (l * t) (r (n + 1)) := Nat.gcd_pos_of_pos_right _ p1
      have := Nat.le_of_dvd g0 d
      have := hl.two_le
      omega
    · exact Nat.Coprime.mul_left (hl.coprime_iff_not_dvd.mpr hl0) (ht.coprime_iff_not_dvd.mpr t0)
  have r0 : r 0 = 1 := by simp [hr, a, build]
  have r1 : r 1 = 6 := by simp [hr, a, build]
  have s1 : Squarefree (1 : ℕ) ∧ ¬ (1 : ℕ).Prime := ⟨squarefree_one, Nat.not_prime_one⟩
  have s6 : Squarefree (6 : ℕ) ∧ ¬ (6 : ℕ).Prime := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact two_sf Nat.prime_two Nat.prime_three (by norm_num)
  have inv : ∀ n, P (r n) ∧ P (r (n + 1)) ∧ ¬ r (n + 1) ∣ r n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [r0]; exact s1, by rw [zero_add, r1]; exact s6, ?_⟩
      rw [zero_add, r0, r1]
      norm_num
    | succ n ih =>
      have m := Nat.sInf_mem (nonempty n ih.2.1.1 ih.1.1 ih.2.2)
      rw [← value n] at m
      exact ⟨ih.2.1, m.1, m.2.2.2.2⟩
  have facts : ∀ n, r (n + 2) ∈ S n := by
    intro n
    rw [value n]
    exact Nat.sInf_mem (nonempty n (inv n).2.1.1 (inv n).1.1 (inv n).2.2)
  refine ⟨⟨r0, r1, fun n => ?_, fun n m ms mp unused share cop nd => ?_⟩, fun n => (inv n).1⟩
  · obtain ⟨p, u, g, c, d⟩ := facts n
    refine ⟨p.1, p.2, fun i hi e => u ((mem _ _).mpr ⟨i, hi, e⟩), fun cp => ?_, c, d⟩
    rw [Nat.Coprime] at cp
    omega
  · rw [value n]
    refine Nat.sInf_le ⟨⟨ms, mp⟩, fun h => ?_, ?_, cop, nd⟩
    · obtain ⟨i, hi, e⟩ := (mem _ _).mp h
      exact unused i hi e
    · have g0 : 0 < Nat.gcd m (r (n + 1)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ms.ne_zero)
      have g1 : Nat.gcd m (r (n + 1)) ≠ 1 := share
      omega

end Yellow361

theorem OMA.rootSolution_oeis_a361321 : type_of% @OMA.S_oeis_a361321.main := by
  obtain ⟨G, mem⟩ := Yellow361.greedy
  have shift : ∀ n, 1 ≤ n → n - 1 + 1 = n := fun n h => by omega
  refine ⟨fun n hn => ?_, fun x hx y hy e => ?_, fun m hm => ?_⟩
  · have := mem (n - 1)
    rwa [shift n hn] at this
  · have hx1 : 1 ≤ x := hx
    have hy1 : 1 ≤ y := hy
    have : x - 1 = y - 1 := Yellow361.inj G (by
      show OMA.S_oeis_a361321.a (x - 1 + 1) = OMA.S_oeis_a361321.a (y - 1 + 1)
      rw [shift x hx1, shift y hy1]
      exact e)
    omega
  · obtain ⟨n, hn⟩ := Yellow361.main G m hm.1 hm.2
    exact ⟨n + 1, Nat.le_add_left 1 n, hn⟩

-- Step R1.H1 from the parent's surjectivity: for a large prime q the squarefree nonprime
-- p * d * q is a term, and it exceeds every term of index below N.
theorem OMA.solution : OMA.R_oeis_a361321_R1.H1 := by
  intro d p hd hp hsq _ N
  obtain ⟨-, -, hsurj⟩ := OMA.rootSolution_oeis_a361321
  let B := ∑ i ∈ Finset.range N, OMA.S_oeis_a361321.a i
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (B + p * d + 1)
  have hp2 := hp.two_le
  have hpd : 2 ≤ p * d := by nlinarith
  have hnd : ¬ q ∣ p * d := fun h => by
    have := Nat.le_of_dvd (by omega) h
    linarith
  have hcop : Nat.Coprime (p * d) q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd).symm
  have hP : p * d * q ∈ {m : ℕ | OMA.S_oeis_a361321.P m} :=
    ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hsq, hq.prime.squarefree⟩,
      Nat.not_prime_mul (ne_of_gt (lt_of_lt_of_le one_lt_two hpd)) hq.one_lt.ne'⟩
  obtain ⟨n, -, hn⟩ := hsurj hP
  refine ⟨n, ?_, q, hn⟩
  by_contra hlt
  push_neg at hlt
  have hle : OMA.S_oeis_a361321.a n ≤ B :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
  rw [hn] at hle
  have hq1 : q ≤ p * d * q := Nat.le_mul_of_pos_left q (by omega)
  linarith
