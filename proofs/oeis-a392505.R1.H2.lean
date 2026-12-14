import OMAReductions.R_oeis_a392505_R1

-- Step oeis-a392505.R1.H2 of reduction oeis-a392505.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a392505.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a392505, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a392505).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/- View a term as the set of its prime factors, and an edge as the
union of two successive sets. Edge labels never repeat.

Suppose a prime power is missed. Work just before the first appearance
of a large prime Q. Counting the first appearances of smaller primes
produces a step where many alternatives must already have occurred.
Among these, select a pair of comparable primes u,v by discarding
sparse obstructions and using the greedy rule on a triangle.
At the first term covering the required factors, the missing power
forces an earlier edge with exactly those factors. Its endpoints
force the very transition the pair was chosen to avoid.
Finally, occurrence of all prime powers implies surjectivity. -/

open OMA.S_oeis_a392505

namespace RadEdge

def supp (x : ℕ) : Finset ℕ := x.primeFactors

noncomputable def edge (i : ℕ) : Finset ℕ := supp (a i) ∪ supp (a (i + 1))

theorem supp_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    supp (x*y) = supp x ∪ supp y := by
  ext p
  simp only [supp, Finset.mem_union, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    rcases hp.dvd_mul.mp hd with h | h
    · exact Or.inl ⟨hp, h, hx.ne'⟩
    · exact Or.inr ⟨hp, h, hy.ne'⟩
  · rintro (⟨hp, hd, _⟩ | ⟨hp, hd, _⟩)
    · exact ⟨hp, dvd_mul_of_dvd_left hd _, (Nat.mul_pos hx hy).ne'⟩
    · exact ⟨hp, dvd_mul_of_dvd_right hd _, (Nat.mul_pos hx hy).ne'⟩

private theorem rad_mem {p x : ℕ} (h : p ∈ supp x) : p ∣ rad x :=
  Finset.dvd_prod_of_mem id (show p ∈ x.primeFactors from h)

private theorem rad_sub {x y : ℕ} (he : rad x = rad y) : supp x ⊆ supp y := by
  intro p hp
  have hpd := rad_mem hp
  rw [he, rad, Prime.dvd_finsetProd_iff (Nat.mem_primeFactors.mp hp).1.prime] at hpd
  obtain ⟨q, hq, hd⟩ := hpd
  have ep : p = q := ((Nat.dvd_prime (Nat.mem_primeFactors.mp hq).1).mp hd).resolve_left
    (Nat.mem_primeFactors.mp hp).1.ne_one
  exact ep.symm ▸ hq

private theorem rad_support {x y : ℕ} : rad x = rad y ↔ supp x = supp y := by
  constructor
  · exact fun h => Finset.Subset.antisymm (rad_sub h) (rad_sub h.symm)
  · intro h
    change (supp x).prod id = (supp y).prod id
    rw [h]

private theorem extend (n : ℕ) :
    terms (n+1) = OMA.S_oeis_a392505.next (terms n) :: terms n := rfl

private theorem size_rev (n : ℕ) : (terms n).reverse.length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extend, List.reverse_cons, List.length_append, ih]
    rfl

private theorem idx (n : ℕ) : a (n+2) = (terms n).reverse.getD (n+1) 0 := by
  change (terms (n+2)).reverse.getD (n+1) 0 = _
  rw [extend (n+1), List.reverse_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [size_rev]; omega)]
  rw [extend n, List.reverse_cons, List.getElem?_append_left (by rw [size_rev]; omega)]
  rw [List.getD_eq_getElem?_getD]

theorem aone : a 1 = 1 := by rfl

theorem atwo : a 2 = 2 := by rfl

private theorem val_next (n : ℕ) :
    a (n+3) = OMA.S_oeis_a392505.next (terms n) := by
  rw [idx (n+1), extend, List.reverse_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [size_rev])]
  rw [size_rev, Nat.sub_self]
  rfl

private theorem cons_terms (n : ℕ) : terms (n+1) = a (n+3) :: terms n := by
  rw [val_next, extend]

private theorem term_head (n : ℕ) : (terms n).headD 0 = a (n+2) := by
  cases n with
  | zero => rfl
  | succ n => rw [cons_terms]; rfl

private theorem mem_terms {n m : ℕ} :
    m ∈ terms n ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ n+2 ∧ a j = m := by
  induction n with
  | zero =>
    change m ∈ [2, 1] ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, by decide, atwo⟩
      · exact ⟨1, by decide, by decide, aone⟩
    · rintro ⟨j, hj, hj', rfl⟩
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · exact Or.inr aone
      · exact Or.inl atwo
  | succ n ih =>
    rw [cons_terms, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, hu, he⟩)
      · exact ⟨n+3, by omega, le_rfl, h.symm⟩
      · exact ⟨j, hj, by omega, he⟩
    · rintro ⟨j, hj, hu, he⟩
      by_cases h : j ≤ n+2
      · exact Or.inr ⟨j, hj, h, he⟩
      · have ej : j = n+3 := by omega
        subst j
        exact Or.inl he.symm

private noncomputable def label (i : ℕ) := rad (a (i+1) * a i)

private theorem past_cons (n : ℕ) :
    pastRads (terms (n+1)) = label (n+2) :: pastRads (terms n) := by
  rw [cons_terms]
  change pastRads (a (n+3) :: terms n) = rad (a (n+3) * a (n+2)) :: _
  rw [← term_head n]
  cases n with
  | zero => rfl
  | succ n => rw [cons_terms n]; rfl

private theorem mem_past {n m : ℕ} :
    m ∈ pastRads (terms n) ↔ ∃ j : ℕ, 1 ≤ j ∧ j < n+2 ∧ label j = m := by
  induction n with
  | zero =>
    change m ∈ [label 1] ↔ _
    rw [List.mem_singleton]
    constructor
    · exact fun h => ⟨1, by decide, by decide, h.symm⟩
    · rintro ⟨j, hj, hu, he⟩
      have ej : j = 1 := by omega
      subst j
      exact he.symm
  | succ n ih =>
    rw [past_cons, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, hu, he⟩)
      · exact ⟨n+2, by omega, by omega, h.symm⟩
      · exact ⟨j, hj, by omega, he⟩
    · rintro ⟨j, hj, hu, he⟩
      by_cases h : j < n+2
      · exact Or.inr ⟨j, hj, h, he⟩
      · have ej : j = n+2 := by omega
        subst j
        exact Or.inl he.symm

private def admissible (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ terms n ∧ 1 < Nat.gcd m (a (n+2)) ∧
    rad (m * a (n+2)) ∉ pastRads (terms n)}

private theorem next_value (n : ℕ) : a (n+3) = sInf (admissible n) := by
  rw [val_next, OMA.S_oeis_a392505.next, term_head]
  rfl

private theorem next_ok (n : ℕ) (h : 1 < a (n+2)) : a (n+3) ∈ admissible n := by
  rw [next_value]
  apply Nat.sInf_mem
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes
    ((terms n).sum + (pastRads (terms n)).sum + 1)
  let x := a (n+2)
  have hx : 0 < x := lt_trans Nat.zero_lt_one h
  have hm : 0 < x * p := Nat.mul_pos hx hp.pos
  refine ⟨x * p, hm, ?_, ?_, ?_⟩
  · intro hmem
    have hle := (Nat.le_of_dvd hm (dvd_mul_left p x)).trans (List.le_sum_of_mem hmem)
    omega
  · have hd : x ∣ Nat.gcd (x*p) x := Nat.dvd_gcd (dvd_mul_right x p) (dvd_refl x)
    exact lt_of_lt_of_le h (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hd)
  · intro hmem
    have hd : p ∣ (x*p)*x := dvd_mul_of_dvd_left (dvd_mul_left p x) _
    have hrad : p ∣ rad ((x*p)*x) := rad_mem
      (Nat.mem_primeFactors.mpr ⟨hp, hd, (Nat.mul_pos hm hx).ne'⟩)
    have hrpos : 0 < rad ((x*p)*x) :=
      Finset.prod_pos fun _ hq => (Nat.mem_primeFactors.mp hq).1.pos
    have hle := (Nat.le_of_dvd hrpos hrad).trans (List.le_sum_of_mem hmem)
    omega

private theorem a_gt (n : ℕ) : 1 < a (n+2) := by
  induction n with
  | zero => exact (show 1 < a 2 by rw [atwo]; decide)
  | succ n ih =>
    have hh := next_ok n ih
    have hpos : 0 < a (n+3) := hh.1
    have hdiv := Nat.gcd_dvd_left (a (n+3)) (a (n+2))
    exact lt_of_lt_of_le hh.2.2.1 (Nat.le_of_dvd hpos hdiv)

theorem apos {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  by_cases e : i = 1
  · rw [e, aone]; decide
  obtain ⟨n, rfl⟩ : ∃ n, i = n+2 := ⟨i-2, by omega⟩
  exact lt_trans Nat.zero_lt_one (a_gt n)

private theorem earlier_ne {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases e : j = 2
  · have ei : i = 1 := by omega
    rw [e, ei, aone, atwo]
    decide
  obtain ⟨n, rfl⟩ : ∃ n, j = n+3 := ⟨j-3, by omega⟩
  intro he
  exact (next_ok n (a_gt n)).2.1 (mem_terms.mpr ⟨i, hi, by omega, he⟩)

theorem ainj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (earlier_ne hi hlt h).elim
  · exact heq
  · exact (earlier_ne hj hgt h.symm).elim

theorem share {i : ℕ} (hi : 2 ≤ i) : ∃ r ∈ supp (a i), r ∈ supp (a (i+1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+2 := ⟨i-2, by omega⟩
  have hg : 1 < Nat.gcd (a (n+3)) (a (n+2)) := (next_ok n (a_gt n)).2.2.1
  obtain ⟨r, hp, hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hd (Nat.gcd_dvd_right _ _),
    (apos (by omega : 1 ≤ n+2)).ne'⟩, ?_⟩
  exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hd (Nat.gcd_dvd_left _ _),
    (apos (by omega : 1 ≤ n+3)).ne'⟩

private theorem label_supp {i : ℕ} (hi : 1 ≤ i) :
    supp (a (i+1) * a i) = edge i := by
  rw [supp_mul (apos (by omega)) (apos hi), edge, Finset.union_comm]

theorem fresh {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : edge i ≠ edge j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n+2 := ⟨j-2, by omega⟩
  intro he
  apply (next_ok n (a_gt n)).2.2.2
  refine mem_past.mpr ⟨i, hi, hij, ?_⟩
  unfold label
  apply rad_support.mpr
  exact (label_supp hi).trans (he.trans (label_supp (by omega : 1 ≤ n+2)).symm)

theorem greedy {i m : ℕ} (hi : 2 ≤ i) (hm : 0 < m) (hl : m < a (i+1))
    (hs : ∃ r ∈ supp (a i), r ∈ supp m) :
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ i ∧ a j = m) ∨
      ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ edge j = supp (a i) ∪ supp m := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+2 := ⟨i-2, by omega⟩
  by_cases hu : m ∈ terms n
  · exact Or.inl (mem_terms.mp hu)
  right
  have hx := apos (show 1 ≤ n+2 by omega)
  by_cases hb : rad (m * a (n+2)) ∈ pastRads (terms n)
  · obtain ⟨j, hj, hjn, he⟩ := mem_past.mp hb
    refine ⟨j, hj, hjn, ?_⟩
    unfold label at he
    rw [← label_supp hj, rad_support.mp he, supp_mul hm hx, Finset.union_comm]
  obtain ⟨r, hr, hrm⟩ := hs
  have hg : r ∣ Nat.gcd m (a (n+2)) := Nat.dvd_gcd (Nat.mem_primeFactors.mp hrm).2.1
    (Nat.mem_primeFactors.mp hr).2.1
  have hlarge : 1 < Nat.gcd m (a (n+2)) :=
    lt_of_lt_of_le (Nat.mem_primeFactors.mp hr).1.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hg)
  change m < a (n+3) at hl
  rw [next_value] at hl
  exact (not_le_of_gt hl (Nat.sInf_le (s := admissible n) ⟨hm, hu, hlarge, hb⟩)).elim

end RadEdge

namespace RadEdge

-- There are at most N² ways to prescribe the exponents modulo d.
-- The primes below d^d contribute a constant. Each larger prime
-- contributes at least d^d to the product dividing x.
private theorem residue_count {d N x : ℕ} (hd : 0 < d) (hN : d ^ (d ^ d) ≤ N)
    (hx : 0 < x) (hxN : x ≤ N ^ d) : d ^ x.primeFactors.card ≤ N ^ 2 := by
  let T := x.primeFactors.filter fun p => d ^ d ≤ p
  have ht : d ^ T.card ≤ N := by
    apply (Nat.pow_le_pow_iff_left hd.ne').mp
    calc
      (d ^ T.card) ^ d = ∏ _p ∈ T, d ^ d := by
        rw [Finset.prod_const, ← pow_mul, ← pow_mul, Nat.mul_comm T.card d]
      _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun _ hp => (Finset.mem_filter.mp hp).2)
      _ ≤ x := Nat.le_of_dvd hx (dvd_trans
        (Finset.prod_dvd_prod_of_subset T x.primeFactors id (Finset.filter_subset _ _))
        (Nat.prod_primeFactors_dvd x))
      _ ≤ N ^ d := hxN
  have hsub : x.primeFactors ⊆ Finset.range (d ^ d) ∪ T := by
    intro p hp
    rcases lt_or_ge p (d ^ d) with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr h))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hp, h⟩))
  have hc : x.primeFactors.card ≤ d ^ d + T.card := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc
    d ^ x.primeFactors.card ≤ d ^ (d ^ d + T.card) := Nat.pow_le_pow_right hd hc
    _ = d ^ (d ^ d) * d ^ T.card := pow_add _ _ _
    _ ≤ N * N := Nat.mul_le_mul hN ht
    _ = N ^ 2 := (sq N).symm

-- Store the quotients of the exponents by d as one integer Q ≤ N.
private theorem same_support_count {d N : ℕ} (hd : 0 < d)
    (X S : Finset ℕ) (hx : ∀ x ∈ X, 0 < x ∧ x ≤ N ^ d)
    (hs : ∀ x ∈ X, x.primeFactors = S) : X.card ≤ (N + 1) * d ^ S.card := by
  let Q (x : ℕ) := ∏ p ∈ S, p ^ (x.factorization p / d)
  have recover (x : ℕ) (h : x ∈ X) :
      x = Q x ^ d * ∏ p ∈ S, p ^ (x.factorization p % d) := by
    calc
      x = ∏ p ∈ x.primeFactors, p ^ x.factorization p :=
        Nat.prod_primeFactors_pow_factorization (hx x h).1.ne'
      _ = Q x ^ d * ∏ p ∈ S, p ^ (x.factorization p % d) := by
        unfold Q
        rw [hs x h, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  have hQ (x : ℕ) (h : x ∈ X) : Q x ≤ N := by
    apply (Nat.pow_le_pow_iff_left hd.ne').mp
    have hdvd : Q x ^ d ∣ x := ⟨_, recover x h⟩
    exact (Nat.le_of_dvd (hx x h).1 hdvd).trans (hx x h).2
  let code : X → Fin (N + 1) × (S → Fin d) := fun x =>
    (⟨Q x.val, Nat.lt_succ_of_le (hQ x.val x.property)⟩,
     fun p => ⟨x.val.factorization p.val % d, Nat.mod_lt _ hd⟩)
  have hinj : Function.Injective code := by
    intro x y h
    have he : Q x.val = Q y.val :=
      congrArg (fun v : Fin (N + 1) × (S → Fin d) => v.1.val) h
    have hr : (∏ p ∈ S, p ^ (x.val.factorization p % d)) =
        ∏ p ∈ S, p ^ (y.val.factorization p % d) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have e : x.val.factorization p % d = y.val.factorization p % d :=
        congrArg (fun v : Fin (N + 1) × (S → Fin d) => (v.2 ⟨p, hp⟩).val) h
      rw [e]
    apply Subtype.ext
    exact (recover x.val x.property).trans
      ((congrArg₂ Nat.mul (congrArg (fun z : ℕ => z ^ d) he) hr).trans
        (recover y.val y.property).symm)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective code hinj

private theorem few_general (d : ℕ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ X : Finset ℕ,
      (∀ x ∈ X, 0 < x ∧ x ≤ N ^ d) →
      (∀ x ∈ X, ∀ y ∈ X, x.primeFactors = y.primeFactors) → X.card ≤ N ^ 4 := by
  filter_upwards [Filter.eventually_ge_atTop (d ^ (d ^ d)),
    Filter.eventually_ge_atTop (2 : ℕ)] with N hN htwo
  intro X hx hs
  rcases X.eq_empty_or_nonempty with h | ⟨x, h⟩
  · simp [h]
  have h1 : N + 1 ≤ N ^ 2 := by
    rw [sq]
    exact le_trans (show N + 1 ≤ N * 2 by omega) (Nat.mul_le_mul_left N htwo)
  calc
    X.card ≤ (N + 1) * d ^ x.primeFactors.card :=
      same_support_count hd X x.primeFactors hx (fun y hy => hs y hy x h)
    _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul h1 (residue_count hd hN (hx x h).1 (hx x h).2)
    _ = N ^ 4 := (pow_add N 2 2).symm

theorem few : ∀ᶠ N : ℕ in Filter.atTop, ∀ X : Finset ℕ,
    (∀ x ∈ X, 0 < x ∧ x ≤ N ^ 204) →
    (∀ x ∈ X, ∀ y ∈ X, x.primeFactors = y.primeFactors) → X.card ≤ N ^ 4 :=
  few_general 204 (by decide)

end RadEdge

open Filter

namespace RadEdge

private def primeBand (N d : ℕ) : Finset ℕ :=
  Nat.primesLE (N ^ (d+1)) \ Finset.range (N ^ d)

private theorem in_primeBand {N d p : ℕ} (h : p ∈ primeBand N d) :
    p.Prime ∧ N ^ d ≤ p ∧ p ≤ N ^ (d+1) := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hb,hp⟩ := Nat.mem_primesLE.mp hu
  exact ⟨hp, Nat.le_of_not_gt (fun e => hl (Finset.mem_range.mpr e)), hb⟩

/-- Chebyshev's lower estimate gives far more than N^d primes in this band. -/
private theorem primeBand_card (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 * N ^ d ≤ (primeBand N d).card := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 2 / (5 * ((d : ℝ) + 1)) := by positivity
  have hl : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ)‖ ≤ Real.log 2 / (5 * ((d : ℝ) + 1)) * ‖(N : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [eventually_ge_atTop 4, hl] with N hN hlog
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hN'),
    abs_of_pos (by linarith : (0 : ℝ) < N)] at hlog
  have hscale : 5 * ((d : ℝ) + 1) * Real.log N ≤ (N : ℝ) * Real.log 2 := by
    rw [div_mul_eq_mul_div] at hlog
    have h := (le_div_iff₀ (by positivity : 0 < 5 * ((d : ℝ) + 1))).mp hlog
    linarith
  have hpow : 4 ≤ N ^ (d+1) :=
    hN.trans (Nat.le_self_pow (by omega : d+1 ≠ 0) N)
  have hc' : (3 : ℝ) * (N : ℝ) ^ d ≤ (Nat.primeCounting (N ^ (d+1)) : ℝ) := by
    refine le_trans ?_ (Chebyshev.pi_ge (N^(d+1)))
    have hpos : (1 : ℝ) < ((N ^ (d+1) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < N ^ (d+1) by omega)
    have h4 : (4 : ℝ) ≤ ((N ^ (d+1) : ℕ) : ℝ) := by exact_mod_cast hpow
    have hc1 : Real.log (((N ^ (d+1) : ℕ) : ℝ) + 1) ≤
        2 * Real.log ((N ^ (d+1) : ℕ) : ℝ) := by
      have hcmp := Real.log_le_log (by positivity : 0 < ((N ^ (d+1) : ℕ) : ℝ) + 1)
        (show ((N ^ (d+1) : ℕ) : ℝ) + 1 ≤ ((N ^ (d+1) : ℕ) : ℝ)^2 by nlinarith)
      simpa only [Real.log_pow, Nat.cast_ofNat] using hcmp
    have hmain : (5 : ℝ) * (N : ℝ) ^ d * Real.log ((N ^ (d+1) : ℕ) : ℝ) ≤
        ((N ^ (d+1) : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (N : ℝ) ^ d)]
    rw [le_div_iff₀ (Real.log_pos hpos)]
    have hn1 : (1 : ℝ) ≤ (N : ℝ)^d := one_le_pow₀ hN'.le
    linarith [mul_le_mul_of_nonneg_right hn1 (Real.log_pos hpos).le]
  have hcard : 3 * N ^ d ≤ Nat.primeCounting (N ^ (d+1)) := by exact_mod_cast hc'
  unfold primeBand
  refine le_trans ?_ (Finset.le_card_sdiff _ _)
  rw [Finset.card_range, Nat.primesLE_card_eq_primeCounting]
  omega

theorem primes_many : ∀ᶠ N : ℕ in Filter.atTop, ∃ U L V : Finset ℕ,
    N^43 ≤ U.card ∧ N^96 ≤ L.card ∧ N^86 ≤ V.card ∧
    (∀ u ∈ U, Nat.Prime u ∧ N^44 ≤ u ∧ u ≤ N^45) ∧
    (∀ u ∈ U, ∀ v ∈ U, u < 2*v) ∧
    (∀ q ∈ L, Nat.Prime q ∧ N^95 ≤ q ∧ q ≤ N^99) ∧
    (∀ v ∈ V, Nat.Prime v ∧ 2 < v ∧ v ≤ N^87) := by
  filter_upwards [eventually_ge_atTop 4, primeBand_card 44, primeBand_card 98,
    primeBand_card 86] with N hN hU hL hV
  have hpos : 0 < N := by omega
  have hd : 0 < N^44 := pow_pos hpos _
  have hmap : ∀ u ∈ primeBand N 44, u / N^44 ∈ Finset.range (N+1) := by
    intro u hu
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.div_le_of_le_mul
    rw [← pow_succ]
    exact (in_primeBand hu).2.2
  have hcard : (Finset.range (N+1)).card * N^43 ≤ (primeBand N 44).card := by
    rw [Finset.card_range]
    refine le_trans ?_ hU
    calc
      (N+1) * N^43 ≤ (2*N) * N^43 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * N^44 := by rw [mul_assoc, ← pow_succ']
  obtain ⟨b, _, hb⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := fun u => u / N^44) hmap ⟨0, Finset.mem_range.mpr (by omega)⟩ hcard
  refine ⟨(primeBand N 44).filter (fun u => u / N^44 = b), primeBand N 98, primeBand N 86,
    hb, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · have h : N^96 ≤ N^98 := Nat.pow_le_pow_right hpos (by decide)
    omega
  · intro u hu
    exact in_primeBand (Finset.mem_filter.mp hu).1
  · intro u hu v hv
    obtain ⟨_, hu'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hmem, hv'⟩ := Finset.mem_filter.mp hv
    have lo : N^44 ≤ v := (in_primeBand hmem).2.1
    have hi : u < (v / N^44 + 1) * N^44 :=
      (Nat.div_lt_iff_lt_mul hd).mp (by omega)
    have hh : v / N^44 * N^44 ≤ v := Nat.div_mul_le_self _ _
    rw [add_mul, one_mul] at hi
    omega
  · intro q hq
    obtain ⟨hp, hlo, hhi⟩ := in_primeBand hq
    exact ⟨hp, (Nat.pow_le_pow_right hpos (by decide : 95 ≤ 98)).trans hlo, hhi⟩
  · intro v hv
    obtain ⟨hp, hlo, hhi⟩ := in_primeBand hv
    have h : N ≤ N^86 := Nat.le_self_pow (by decide) _
    exact ⟨hp, by omega, hhi⟩

theorem bigPrime : ∀ᶠ N : ℕ in Filter.atTop, ∃ Q : ℕ, Q.Prime ∧ N^99 < Q ∧ Q ≤ N^101 := by
  filter_upwards [eventually_ge_atTop 4, primeBand_card 100] with N hN hc
  have hp : 0 < N := by omega
  have hpos : 0 < (primeBand N 100).card := lt_of_lt_of_le (by positivity) hc
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hpos
  obtain ⟨hq, hl, hu⟩ := in_primeBand hQ
  have hlt : N^99 < N^100 := Nat.pow_lt_pow_right (by omega) (by decide)
  exact ⟨Q, hq, hlt.trans_le hl, hu⟩

end RadEdge

open OMA.S_oeis_a392505

namespace RadEdge

private def Before (q i : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ i → ∀ r ∈ supp (a j), r < q

private theorem before_cut {q i : ℕ} (hq : 2 < q)
    (hn : ∀ k : ℕ, 2 ≤ k → k < i → ∀ r ∈ supp (a (k+1)), r < q) :
    Before q i := by
  intro j hj hu r hr
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with e | e | h
  · rw [e, aone] at hr
    exact lt_of_le_of_lt (Nat.le_of_dvd Nat.zero_lt_one (Nat.mem_primeFactors.mp hr).2.1)
      (by omega)
  · rw [e, atwo] at hr
    exact lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0 < 2) (Nat.mem_primeFactors.mp hr).2.1) hq
  · exact hn (j-1) (by omega) (by omega) r (by rwa [Nat.sub_add_cancel hj])

/-- Before any factor reaches q, the edge obtained by using p*q is fresh. -/
private theorem fresh_multiple {q i p : ℕ} (hq : q.Prime) (hi : 2 ≤ i)
    (h : Before q i) (hp : p ∈ supp (a i)) : a (i+1) ≤ p*q := by
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hm := Nat.mul_pos hpr.pos hq.pos
  have hpm : p ∈ supp (p*q) :=
    Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_right p q, hm.ne'⟩
  have hqm : q ∈ supp (p*q) :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q p, hm.ne'⟩
  by_contra! lt
  rcases greedy hi hm lt ⟨p, hp, hpm⟩ with ⟨j, hj, hji, he⟩ | ⟨j, hj, hji, he⟩
  · exact lt_irrefl q (h j hj hji q (he.symm ▸ hqm))
  · have hmj : q ∈ edge j := by rw [he]; exact Finset.mem_union.mpr (Or.inr hqm)
    rcases Finset.mem_union.mp hmj with hmj | hmj
    · exact lt_irrefl q (h j hj hji.le q hmj)
    · exact lt_irrefl q (h (j+1) (by omega) (by omega) q hmj)

private theorem before_bound {q i : ℕ} (hq : q.Prime) (hi : 2 ≤ i) (h : Before q i) :
    a (i+1) ≤ q*q := by
  obtain ⟨p, hp, _⟩ := share hi
  exact (fresh_multiple hq hi h hp).trans (Nat.mul_le_mul_right q (h i (by omega) le_rfl p hp).le)

private theorem threshold {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    ∃ i : ℕ, 2 ≤ i ∧ Before q i ∧ ∃ p ∈ supp (a i), a (i+1) = p*q := by
  let S := {i : ℕ | 2 ≤ i ∧ ∃ r ∈ supp (a (i+1)), q ≤ r}
  have hn : S.Nonempty := by
    by_contra hempty
    have low (i : ℕ) : Before q i := by
      apply before_cut hq2
      intro k hk _ r hr
      exact lt_of_not_ge (fun h => hempty ⟨k, hk, r, hr, h⟩)
    have hinj : Function.Injective (fun n : ℕ => a (n+3)) := by
      intro m n he
      have e := ainj (i := m+3) (j := n+3) (by omega) (by omega) he
      omega
    apply Set.infinite_range_of_injective hinj
    apply (Set.finite_Iic (q*q)).subset
    rintro _ ⟨n, rfl⟩
    exact before_bound hq (by omega : 2 ≤ n+2) (low (n+2))
  let i := sInf S
  have hiS : i ∈ S := Nat.sInf_mem hn
  obtain ⟨hi, r, hr, hqr⟩ := hiS
  have low : Before q i := by
    apply before_cut hq2
    intro k hk hki s hs
    exact lt_of_not_ge (fun h => (not_le_of_gt hki) (Nat.sInf_le (s := S) ⟨hk, s, hs, h⟩))
  obtain ⟨p, hp, hp'⟩ := share hi
  have hlt := low i (by omega) le_rfl p hp
  have hle := fresh_multiple hq hi low hp
  have hpos := apos (show 1 ≤ i+1 by omega)
  obtain ⟨m, he⟩ := (Nat.mem_primeFactors.mp hp').2.1
  have hpm : 0 < m := by
    by_contra! hm
    rw [he, show m = 0 by omega, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hrp := (Nat.mem_primeFactors.mp hr).1
  have hd := (Nat.mem_primeFactors.mp hr).2.1
  rw [he] at hd
  have hdm : r ∣ m := (hrp.dvd_mul.mp hd).resolve_left
    (fun h => (not_le_of_gt (hlt.trans_le hqr))
      (Nat.le_of_dvd (Nat.mem_primeFactors.mp hp).1.pos h))
  refine ⟨i, hi, low, p, hp, le_antisymm hle ?_⟩
  rw [he]
  exact Nat.mul_le_mul_left p (hqr.trans (Nat.le_of_dvd hpm hdm))

theorem initialSegment {N Q : ℕ} (hn : 10 ≤ N) (hq : Q.Prime) (hl : N^99 < Q) (hh : Q ≤ N^101) :
    ∃ K : ℕ, 2 ≤ K ∧ (∀ i : ℕ, 1 ≤ i → i ≤ K → a i ≤ N^204) ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ K → ∀ p ∈ supp (a i), a (i+1) ≤ p * Q) ∧
    (∀ q : ℕ, Nat.Prime q → 2 < q → q < Q →
      ∃ i : ℕ, 2 ≤ i ∧ i < K ∧ ∃ t ∈ supp (a i), a (i+1) = t*q) := by
  have hN : 0 < N := by omega
  have hQ : 2 < Q := lt_of_le_of_lt ((show 2 ≤ N by omega).trans
    (Nat.le_self_pow (by decide) _)) hl
  obtain ⟨K, hK, low, t, ht, he⟩ := threshold hq hQ
  have hb : Q * Q ≤ N^204 := by
    refine (Nat.mul_le_mul hh hh).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hN (by decide)
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · intro i hi hu
    apply le_trans _ hb
    have hsize : Q ≤ Q*Q := Nat.le_mul_of_pos_left _ hq.pos
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with e | e | h
    · rw [e, aone]; omega
    · rw [e, atwo]; omega
    · have hi' : Before Q (i-1) := fun j hj hj' => low j hj (by omega)
      simpa only [Nat.sub_add_cancel hi] using before_bound hq (by omega : 2 ≤ i-1) hi'
  · intro i hi hu p hp
    exact fresh_multiple hq hi (fun j hj hj' => low j hj (hj'.trans hu)) hp
  · intro q hpr hq2 hqQ
    obtain ⟨i, hi, lo, s, hs, eq⟩ := threshold hpr hq2
    refine ⟨i, hi, ?_, s, hs, eq⟩
    have hmem : Q ∈ supp (a (K+1)) :=
      Nat.mem_primeFactors.mpr ⟨hq, he.symm ▸ dvd_mul_left Q t, (apos (by omega)).ne'⟩
    rcases lt_trichotomy i K with h | h | h
    · exact h
    · subst i
      have hslt := lo K (by omega) le_rfl s hs
      have hd := (Nat.mem_primeFactors.mp hmem).2.1
      rw [eq] at hd
      rcases hq.dvd_mul.mp hd with d | d
      · have hle := Nat.le_of_dvd (Nat.mem_primeFactors.mp hs).1.pos d
        omega
      · have hle := Nat.le_of_dvd hpr.pos d
        omega
    · have hh' := lo (K+1) (by omega) (by omega) Q hmem
      omega

end RadEdge

open OMA.S_oeis_a392505 Finset
namespace RadEdge

structure Data (N Q K : ℕ) : Prop where
  hn : 500 ≤ N
  hq : Q ≤ N^101
  hk : 2 ≤ K
  size : ∀ i : ℕ, 1 ≤ i → i ≤ K → a i ≤ N^204
  bound : ∀ i : ℕ, 2 ≤ i → i ≤ K → ∀ p ∈ supp (a i), a (i+1) ≤ p*Q
  launch : ∀ q : ℕ, Nat.Prime q → 2 < q → q < Q →
    ∃ i : ℕ, 2 ≤ i ∧ i < K ∧ ∃ t ∈ supp (a i), a (i+1) = t*q
  mult : ∀ X : Finset ℕ, (∀ x ∈ X, 0 < x ∧ x ≤ N^204) →
    (∀ x ∈ X, ∀ y ∈ X, x.primeFactors = y.primeFactors) → X.card ≤ N^4

variable {N Q K : ℕ}

noncomputable def marked (K p : ℕ) := (Ico 1 K).filter fun i => p ∈ edge i

theorem Data.small (d : Data N Q K) {i : ℕ} (hi : 1 ≤ i) (hk : i ≤ K) :
    (supp (a i)).card ≤ N*204 := by
  have h : 2^(supp (a i)).card ≤ 2^(N*204) := calc
    _ = ∏ _p ∈ supp (a i), 2 := by simp
    _ ≤ ∏ p ∈ supp (a i), p := prod_le_prod (by intros; omega)
      (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)
    _ ≤ a i := Nat.le_of_dvd (apos hi) (Nat.prod_primeFactors_dvd _)
    _ ≤ N^204 := d.size i hi hk
    _ ≤ (2^N)^204 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = _ := (pow_mul _ _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

theorem Data.edgeSize (d : Data N Q K) {i : ℕ} (hi : 1 ≤ i) (hk : i < K) :
    (edge i).card ≤ N^2 := by
  have hn := d.hn
  have h := Nat.mul_le_mul_left N (show 408 ≤ N by omega)
  rw [sq]
  exact (card_union_le _ _).trans ((Nat.add_le_add (d.small hi hk.le)
    (d.small (show 1 ≤ i+1 by omega) hk)).trans (by omega))

theorem Data.budget (d : Data N Q K) {p : ℕ} (hp : p ≤ N) :
    (marked K p).card ≤ N^103 := by
  let S := (Icc 1 K).filter fun i => p ∈ supp (a i)
  have hS : S.card ≤ N^102 := by
    have le : S.card ≤ (Icc 1 (N^102)).card := by
      apply card_le_card_of_injOn (fun i => a (i+1))
      · intro i hi
        obtain ⟨hi,hp'⟩ := mem_filter.mp hi
        obtain ⟨hl,hh⟩ := mem_Icc.mp hi
        have h2 : 2 ≤ i := by
          by_contra! h
          have e : i = 1 := by omega
          simp [e,aone,supp] at hp'
        exact mem_Icc.mpr ⟨apos (by omega), (d.bound i h2 hh p hp').trans
          ((Nat.mul_le_mul hp d.hq).trans (by rw [← pow_succ']))⟩
      · intro i _ j _ he
        exact Nat.succ.inj (ainj (i:=i+1) (j:=j+1) (by omega) (by omega) he)
    simpa using le
  have hsub : marked K p ⊆ S ∪ S.image (fun j => j-1) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hl,hh⟩ := mem_Ico.mp hi
    rcases mem_union.mp he with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hh.le⟩,h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i+1,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,hh⟩,h⟩,rfl⟩)
  have hn := d.hn
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ N^102 + N^102 := Nat.add_le_add hS (card_image_le.trans hS)
    _ = N^102 * 2 := by rw [mul_two]
    _ ≤ N^102 * N := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ _ _).symm

theorem Data.same (d : Data N Q K) {I : Finset ℕ} (hi : I ⊆ Icc 1 K)
    {s : Finset ℕ} (hs : ∀ i ∈ I, supp (a i) = s) : I.card ≤ N^4 := by
  have hinj : Set.InjOn a ↑I := fun i h j h' he =>
    ainj (mem_Icc.mp (hi h)).1 (mem_Icc.mp (hi h')).1 he
  rw [← card_image_of_injOn hinj]
  apply d.mult
  · intro x hx
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hh⟩ := mem_Icc.mp (hi hi')
    exact ⟨apos hl,d.size i hl hh⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (hs _ hi).trans (hs _ hj).symm

end RadEdge

namespace RadEdge

-- The sum of the incoming degrees is the sum of the outgoing degrees.
private theorem small_incoming {K : ℕ} {S : Finset ℕ} (hs : S.Nonempty)
    (E : ℕ → Finset ℕ) (he : ∀ x ∈ S, (E x).card ≤ K) :
    ∃ u ∈ S, (S.filter fun x => u ∈ E x).card ≤ K := by
  by_contra! h
  apply lt_irrefl (∑ _x ∈ S, K)
  calc
    (∑ _x ∈ S, K) < ∑ u ∈ S, (S.filter fun x => u ∈ E x).card :=
      Finset.sum_lt_sum_of_nonempty hs h
    _ = ∑ u ∈ S, ∑ x ∈ S, if u ∈ E x then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp
    _ = ∑ x ∈ S, ∑ u ∈ S, if u ∈ E x then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ ∑ _x ∈ S, K := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hsub : (S.filter fun u => u ∈ E x) ⊆ E x :=
        fun _ hu => (Finset.mem_filter.mp hu).2
      rw [Finset.sum_boole (R := ℕ) (fun u => u ∈ E x) S, Nat.cast_id]
      exact (Finset.card_le_card hsub).trans (he x hx)

-- Select one vertex and discard it and its neighbours in either direction.
private theorem peel {K : ℕ} {S : Finset ℕ} (hs : S.Nonempty)
    (E : ℕ → Finset ℕ) (he : ∀ x ∈ S, (E x).card ≤ K) :
    ∃ u ∈ S, ∃ T : Finset ℕ, T ⊆ S ∧ S.card ≤ T.card + K + K + 1 ∧
      ∀ v ∈ T, u ≠ v ∧ v ∉ E u ∧ u ∉ E v := by
  obtain ⟨u, hu, hi⟩ := small_incoming hs E he
  let I := S.filter fun x => u ∈ E x
  let B := insert u (E u ∪ I)
  have hb : B.card ≤ K + K + 1 := (Finset.card_insert_le u (E u ∪ I)).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add (he u hu) hi)) 1)
  refine ⟨u, hu, S \ B, Finset.sdiff_subset, ?_, ?_⟩
  · have ht : S.card ≤ (S \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    omega
  · intro v hv
    obtain ⟨hvs, hvb⟩ := Finset.mem_sdiff.mp hv
    refine ⟨fun e => hvb (Finset.mem_insert.mpr (.inl e.symm)), ?_, ?_⟩
    · exact fun h => hvb (Finset.mem_insert.mpr (.inr (Finset.mem_union.mpr (.inl h))))
    · exact fun h => hvb (Finset.mem_insert.mpr (.inr
        (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hvs, h⟩)))))

theorem triangle {N : ℕ} (hn : 10 ≤ N) (U : Finset ℕ) (hu : N^43 ≤ U.card)
    (D : Finset ℕ) (hd : D.card ≤ N^24) (E : ℕ → Finset ℕ)
    (he : ∀ u ∈ U, (E u).card ≤ N^10) :
    ∃ u ∈ U, ∃ v ∈ U, ∃ w ∈ U, u ∉ D ∧ v ∉ D ∧ w ∉ D ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ v ∉ E u ∧ u ∉ E v ∧
      w ∉ E u ∧ u ∉ E w ∧ w ∉ E v ∧ v ∉ E w := by
  have hn' : 0 < N := by omega
  have h1 : 1 ≤ N^24 := Nat.one_le_pow _ _ hn'
  have h2 : N^10 ≤ N^24 := Nat.pow_le_pow_right hn' (by decide)
  have h3 : N^24 * 10 ≤ U.card := by
    calc
      N^24 * 10 ≤ N^24 * N := Nat.mul_le_mul_left _ hn
      _ = N^25 := (pow_succ N 24).symm
      _ ≤ N^43 := Nat.pow_le_pow_right hn' (by decide)
      _ ≤ U.card := hu
  have hs : U.card ≤ (U \ D).card + D.card := Finset.card_le_card_sdiff_add_card
  have he' : ∀ x ∈ U \ D, (E x).card ≤ N^10 :=
    fun x hx => he x (Finset.mem_sdiff.mp hx).1
  obtain ⟨u, hu', T, ht, htc, huT⟩ :=
    peel (Finset.card_pos.mp (by omega)) E he'
  have heT : ∀ x ∈ T, (E x).card ≤ N^10 := fun x hx => he' x (ht hx)
  obtain ⟨v, hv, W, hw, hwc, hvW⟩ :=
    peel (Finset.card_pos.mp (by omega)) E heT
  obtain ⟨w, hw'⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨uU, uD⟩ := Finset.mem_sdiff.mp hu'
  obtain ⟨vU, vD⟩ := Finset.mem_sdiff.mp (ht hv)
  obtain ⟨wU, wD⟩ := Finset.mem_sdiff.mp (ht (hw hw'))
  obtain ⟨uv, vu', uv'⟩ := huT v hv
  obtain ⟨uw, wu', uw'⟩ := huT w (hw hw')
  obtain ⟨vw, wv', vw'⟩ := hvW w hw'
  exact ⟨u, uU, v, vU, w, wU, uD, vD, wD, uv, uw, vw, vu', uv', wu', uw', wv', vw'⟩

end RadEdge

open OMA.S_oeis_a392505 Finset
namespace RadEdge

/-- A large jump from u forces every pair (u,v) to occur on an edge marked by 2. -/
theorem Data.largeAux {N Q K : ℕ} (d : Data N Q K) {U V : Finset ℕ}
    (hu : ∀ u ∈ U, Nat.Prime u)
    (hv : ∀ v ∈ V, Nat.Prime v ∧ 2 < v ∧ v ≤ N^87)
    (cv : N^86 ≤ V.card) :
    ∃ D : Finset ℕ, D.card ≤ N^22 ∧ ∀ i : ℕ, 2 ≤ i → i < K →
      ∀ u ∈ supp (a i), u ∈ U → u ∉ D → a (i+1) < u*N^88 := by
  classical
  have hn := d.hn
  have hn' : 0 < N := by omega
  let E := (marked K 2).biUnion fun j => edge j ×ˢ edge j
  let D := U.filter fun u => ∀ v ∈ V, (u,v) ∈ E
  have he : E.card ≤ N^107 := by
    have hs : ∀ j ∈ marked K 2, (edge j ×ˢ edge j).card ≤ N^4 := by
      intro j hj
      obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp hj).1
      have hj' := d.edgeSize hl hh
      rw [card_product]
      exact (Nat.mul_le_mul hj' hj').trans (by rw [← pow_add])
    exact (card_biUnion_le_card_mul _ _ _ hs).trans
      ((Nat.mul_le_mul_right _ (d.budget (by omega : 2 ≤ N))).trans (by rw [← pow_add]))
  refine ⟨D, ?_, ?_⟩
  · have hsub : D ×ˢ V ⊆ E := by
      rintro ⟨u,v⟩ huv
      obtain ⟨hud,hv'⟩ := mem_product.mp huv
      exact (mem_filter.mp hud).2 v hv'
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hn' 86)
    calc
      D.card * N^86 ≤ D.card * V.card := Nat.mul_le_mul_left _ cv
      _ = (D ×ˢ V).card := by rw [card_product]
      _ ≤ N^107 := (card_le_card hsub).trans he
      _ ≤ N^22 * N^86 := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right hn' (by decide)
  · intro i hi hk u hui huU hud
    by_contra! h
    apply hud
    refine mem_filter.mpr ⟨huU, ?_⟩
    intro v hvV
    have hup := hu u huU
    obtain ⟨hvp, _, hvle⟩ := hv v hvV
    let m := u*(2*v)
    have hm : 0 < m := Nat.mul_pos hup.pos (Nat.mul_pos (by decide) hvp.pos)
    have hm2 : 2 ∈ supp m := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_mul_of_dvd_right (dvd_mul_right _ _) _, hm.ne'⟩
    have hmu : u ∈ supp m := Nat.mem_primeFactors.mpr ⟨hup, dvd_mul_right _ _, hm.ne'⟩
    have hmv : v ∈ supp m := Nat.mem_primeFactors.mpr
      ⟨hvp, dvd_mul_of_dvd_right (dvd_mul_left _ _) _, hm.ne'⟩
    have hlt : m < a (i+1) := by
      apply lt_of_lt_of_le _ h
      apply Nat.mul_lt_mul_of_pos_left _ hup.pos
      rw [show N^88 = N*N^87 from pow_succ' N 87]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hvle)
        (Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hn' _))
    have hex : ∃ j : ℕ, 1 ≤ j ∧ j < K ∧ supp m ⊆ edge j := by
      rcases greedy hi hm hlt ⟨u,hui,hmu⟩ with ⟨j,hj,hji,eq⟩ | ⟨j,hj,hji,eq⟩
      · exact ⟨j,hj,hji.trans_lt hk,fun _ hx => mem_union_left _ (eq.symm ▸ hx)⟩
      · exact ⟨j,hj,hji.trans hk,by rw [eq]; exact subset_union_right⟩
    obtain ⟨j,hj,hjk,hs⟩ := hex
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hjk⟩,hs hm2⟩,
      mem_product.mpr ⟨hs hmu,hs hmv⟩⟩

theorem Data.large {N Q K : ℕ} (d : Data N Q K) {U V : Finset ℕ}
    (hu : ∀ u ∈ U, Nat.Prime u ∧ N^44 ≤ u ∧ u ≤ N^45)
    (hv : ∀ v ∈ V, Nat.Prime v ∧ 2 < v ∧ v ≤ N^87)
    (cv : N^86 ≤ V.card) :
    ∃ D : Finset ℕ, D.card ≤ N^22 ∧ ∀ i : ℕ, 2 ≤ i → i < K →
      ∀ u ∈ supp (a i), u ∈ U → u ∉ D → a (i+1) < u*N^88 := by
  exact d.largeAux (fun u h => (hu u h).1) hv cv

end RadEdge

open OMA.S_oeis_a392505

namespace RadEdge

private theorem triple_lower {x y z r t : ℕ} (hx : t ≤ x) (hy : t ≤ y) (hz : t ≤ z)
    (hr : r ≤ x ∨ r ≤ y ∨ r ≤ z) : r * (t * t) ≤ x * y * z := by
  rcases hr with h | h | h
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul h hy) hz
  · rw [← Nat.mul_assoc, Nat.mul_comm r t]
    exact Nat.mul_le_mul (Nat.mul_le_mul hx h) hz
  · rw [Nat.mul_comm r]
    exact Nat.mul_le_mul (Nat.mul_le_mul hx hy) h

-- The shared prime r divides one of the three factors. If the third
-- factor were nontrivial, the other two would cost at least N^88.
private theorem exact_pair {K N : ℕ} {U : Finset ℕ}
    (hl : ∀ x ∈ U, N^44 ≤ x)
    (hub : ∀ i : ℕ, 2 ≤ i → i < K → ∀ r ∈ supp (a i), r ∈ U → a (i+1) < r*N^88)
    {j x y : ℕ} (hj : 1 ≤ j) (hjK : j < K) (hs : supp (a j) ⊆ U)
    (hx : x ∈ supp (a j)) (hy : y ∈ supp (a j)) (hxy : x ≠ y) :
    a j = x * y := by
  have hj3 : 3 ≤ j := by
    by_contra! h
    have hc := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
    rcases (show j = 1 ∨ j = 2 by omega) with h1 | h2
    · rw [h1, aone] at hc
      simp [supp] at hc
    · rw [h2, atwo] at hc
      simp [supp, Nat.prime_two.primeFactors] at hc
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
  obtain ⟨r, hri, hr⟩ := share (show 2 ≤ i by omega)
  have hlt := hub i (by omega) (by omega) r hri (hs hr)
  obtain ⟨hxp, hxd, _⟩ := Nat.mem_primeFactors.mp hx
  obtain ⟨hyp, hyd, _⟩ := Nat.mem_primeFactors.mp hy
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  have hdiv : x * y ∣ a (i+1) :=
    ((Nat.coprime_primes hxp hyp).mpr hxy).mul_dvd_of_dvd_of_dvd hxd hyd
  obtain ⟨z, hz⟩ := hdiv
  by_cases hz1 : z = 1
  · simpa only [hz1, mul_one] using hz
  have hap := apos hj
  have hzp : 0 < z := Nat.pos_of_ne_zero (by
    intro h
    rw [hz, h, mul_zero] at hap
    exact lt_irrefl _ hap)
  obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hz1
  have hpm : p ∈ supp (a (i+1)) := Nat.mem_primeFactors.mpr
    ⟨hpp, dvd_trans hpd (show z ∣ a (i+1) by rw [hz]; exact dvd_mul_left _ _), hap.ne'⟩
  have hzlo := (hl p (hs hpm)).trans (Nat.le_of_dvd hzp hpd)
  rw [hz] at hrd hlt
  have hrle : r ≤ x ∨ r ≤ y ∨ r ≤ z := by
    rcases hrp.dvd_mul.mp hrd with h | h
    · rcases hrp.dvd_mul.mp h with hx' | hy'
      · exact Or.inl (Nat.le_of_dvd hxp.pos hx')
      · exact Or.inr (.inl (Nat.le_of_dvd hyp.pos hy'))
    · exact Or.inr (.inr (Nat.le_of_dvd hzp h))
  have hbound := triple_lower (hl x (hs hx)) (hl y (hs hy)) hzlo hrle
  rw [← pow_add] at hbound
  exact (not_le_of_gt hlt hbound).elim

theorem no_triple {K N : ℕ} (hn : 10 ≤ N) (U : Finset ℕ) (hu : 3 ≤ U.card)
    (hp : ∀ x ∈ U, x.Prime) (hl : ∀ x ∈ U, N^44 ≤ x)
    (hc : ∀ x ∈ U, ∀ y ∈ U, x < 2*y)
    (hub : ∀ i : ℕ, 2 ≤ i → i < K → ∀ r ∈ supp (a i), r ∈ U → a (i+1) < r*N^88)
    (hpair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ i : ℕ, 2 ≤ i ∧ i < K ∧ supp (a i) = {x,y} ∧ 2*(x*y) ≤ a (i+1)) :
    False := by
  classical
  let P (j : ℕ) := 1 ≤ j ∧ j < K ∧ supp (a j) ⊆ U ∧ 1 < (supp (a j)).card
  have hex : ∃ j, P j := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < U.card by omega)
    obtain ⟨j, hj, hjK, hs, _⟩ := hpair x hx y hy hxy
    refine ⟨j, by omega, hjK, ?_, ?_⟩
    · rw [hs]
      exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    · rw [hs]
      exact Finset.one_lt_card.mpr ⟨x, by simp, y, by simp, hxy⟩
  let i := Nat.find hex
  obtain ⟨hi, hiK, hsub, hcard⟩ := (show P i from Nat.find_spec hex)
  have small (j : ℕ) (hj : 1 ≤ j) (hji : j < i) (hs : supp (a j) ⊆ U) :
      (supp (a j)).card ≤ 1 :=
    Nat.le_of_not_gt fun h => Nat.find_min hex hji ⟨hj, hji.trans hiK, hs, h⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hxU := hsub hx
  have hyU := hsub hy
  have hei := exact_pair hl hub hi hiK hsub hx hy hxy
  obtain ⟨k, hk, hkK, hsk, hbig⟩ := hpair x hxU y hyU hxy
  have hkU : supp (a k) ⊆ U := by
    rw [hsk]
    exact Finset.insert_subset hxU (Finset.singleton_subset_iff.mpr hyU)
  have hek := exact_pair hl hub (by omega : 1 ≤ k) hkK hkU
    (show x ∈ supp (a k) by rw [hsk]; simp)
    (show y ∈ supp (a k) by rw [hsk]; simp) hxy
  have hki : k = i := ainj (by omega : 1 ≤ k) hi (hek.trans hei.symm)
  rw [hki] at hsk hbig hk
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ U, w ∉ ({x,y} : Finset ℕ) := by
    by_contra! h
    have hle := (Finset.card_le_card (show U ⊆ ({x,y} : Finset ℕ) from
      fun z hz => h z hz)).trans (Finset.card_le_two (a := x) (b := y))
    omega
  have hwx : w ≠ x := fun h => hwn (by simp [h])
  have hwm : w ∉ supp (a i) := by rw [hsk]; exact hwn
  have hxw : supp (x*w) = {x,w} := by
    rw [supp_mul (hp x hxU).pos (hp w hw).pos]
    simp [supp, (hp x hxU).primeFactors, (hp w hw).primeFactors]
  have hxwU : supp (x*w) ⊆ U := by
    rw [hxw]
    exact Finset.insert_subset hxU (Finset.singleton_subset_iff.mpr hw)
  have hxwX : x ∈ supp (x*w) := by rw [hxw]; simp
  have hxwW : w ∈ supp (x*w) := by rw [hxw]; simp
  have hxpos : 0 < x := (pow_pos (show 0 < N by omega) 44).trans_le (hl x hxU)
  have hlt : x*w < a (i+1) := calc
    x*w < x*(2*y) := Nat.mul_lt_mul_of_pos_left (hc w hw y hyU) hxpos
    _ = 2*(x*y) := mul_left_comm _ _ _
    _ ≤ a (i+1) := hbig
  have impossible (j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) (hs : supp (a j) ⊆ U)
      (hxx : x ∈ supp (a j)) (hww : w ∈ supp (a j)) : False := by
    rcases hji.eq_or_lt with e | e
    · exact hwm (e ▸ hww)
    · exact hwx (Finset.card_le_one.mp (small j hj e hs) w hww x hxx)
  rcases greedy hk (Nat.mul_pos (hp x hxU).pos (hp w hw).pos) hlt ⟨x, hx, hxwX⟩ with
    ⟨j, hj, hji, hjv⟩ | ⟨j, hj, hji, hje⟩
  · apply impossible j hj hji <;> rw [hjv]
    exacts [hxwU, hxwX, hxwW]
  · have hEU : edge j ⊆ U := by rw [hje]; exact Finset.union_subset hsub hxwU
    have hs : supp (a j) ⊆ U := fun _ hm => hEU (Finset.mem_union.mpr (.inl hm))
    have hs' : supp (a (j+1)) ⊆ U := fun _ hm => hEU (Finset.mem_union.mpr (.inr hm))
    -- The left endpoint is empty or a singleton sharing the right endpoint's prime.
    have er : edge j ⊆ supp (a (j+1)) := by
      apply Finset.union_subset _ (Finset.Subset.refl _)
      by_cases e : j = 1
      · simp [e, aone, supp]
      obtain ⟨r, hr, hr'⟩ := share (show 2 ≤ j by omega)
      intro z hz
      exact (Finset.card_le_one.mp (small j hj hji hs) r hr z hz) ▸ hr'
    apply impossible (j+1) (by omega) (by omega) hs'
    · apply er
      rw [hje]
      exact Finset.mem_union.mpr (.inr hxwX)
    · apply er
      rw [hje]
      exact Finset.mem_union.mpr (.inr hxwW)

end RadEdge

open OMA.S_oeis_a392505 Finset

namespace RadEdge

-- For fixed u there are at most eight endpoint supports, and each
-- index of a term with such a support touches at most two edges.
theorem Data.sparse {N Q K : ℕ} (d : Data N Q K) (p t : ℕ) :
    ∃ E : ℕ → Finset ℕ, (∀ u, (E u).card ≤ N^10) ∧
      ∀ (u v i j : ℕ), 1 ≤ i → i ≤ K → 1 ≤ j → j < K → (i=j ∨ i=j+1) →
        supp (a i) ⊆ ({p,t,u} : Finset ℕ) → v ∈ edge j → v ∈ E u := by
  have hn := d.hn
  let J (i : ℕ) := ({i, i-1} : Finset ℕ).filter fun j => 1 ≤ j ∧ j < K
  let A (i : ℕ) := (J i).biUnion edge
  have ha (i : ℕ) : (A i).card ≤ N^3 := by
    have hj : (J i).card ≤ 2 := (card_filter_le _ _).trans card_le_two
    calc
      (A i).card ≤ (J i).card * N^2 := card_biUnion_le_card_mul (J i) edge (N^2)
        fun _ h => d.edgeSize (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
      _ ≤ N * N^2 := Nat.mul_le_mul_right _ (by omega)
      _ = N^3 := (pow_succ' N 2).symm
  let I (s : Finset ℕ) := (Icc 1 K).filter fun i => supp (a i) = s
  let B (s : Finset ℕ) := (I s).biUnion A
  have hb (s : Finset ℕ) : (B s).card ≤ N^7 := by
    have hi : (I s).card ≤ N^4 := d.same (s := s) (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2)
    calc
      (B s).card ≤ (I s).card * N^3 :=
        card_biUnion_le_card_mul (I s) A (N^3) (fun i _ => ha i)
      _ ≤ N^4 * N^3 := Nat.mul_le_mul_right _ hi
      _ = N^7 := (pow_add N 4 3).symm
  let P (u : ℕ) := ({p,t,u} : Finset ℕ).powerset
  refine ⟨fun u => (P u).biUnion B, ?_, ?_⟩
  · intro u
    have hP : (P u).card ≤ 8 := by
      unfold P
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show ({p,t,u} : Finset ℕ).card ≤ 3
        from card_le_three)
    calc
      ((P u).biUnion B).card ≤ (P u).card * N^7 :=
        card_biUnion_le_card_mul (P u) B (N^7) (fun s _ => hb s)
      _ ≤ N * N^7 := Nat.mul_le_mul_right _ (by omega)
      _ = N^8 := (pow_succ' N 7).symm
      _ ≤ N^10 := Nat.pow_le_pow_right (by omega) (by decide)
  · intro u v i j hi hik hj hjk hij hs hv
    have hj' : j ∈ J i := by
      refine mem_filter.mpr ⟨?_, hj, hjk⟩
      simp only [mem_insert, mem_singleton]
      omega
    exact mem_biUnion.mpr ⟨supp (a i), mem_powerset.mpr hs, mem_biUnion.mpr
      ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, hik⟩, rfl⟩, mem_biUnion.mpr ⟨j, hj', hv⟩⟩⟩

end RadEdge

open OMA.S_oeis_a392505
namespace RadEdge

private theorem comp_diff {m i : ℕ} (miss : ¬ ∃ j : ℕ, 1 ≤ j ∧ a j = m)
    (hm : 0 < m) (hi : 3 ≤ i) (hlt : m < a i) : supp (a i) ≠ supp m := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  have hj : 2 ≤ j := by omega
  intro he
  rcases greedy hj hm hlt (by rw [←he]; exact share hj) with
    ⟨k,hk,_,heq⟩ | ⟨k,hk,hkj,hblock⟩
  · exact miss ⟨k,hk,heq⟩
  · apply fresh hk hkj
    rw [hblock, ← he]
    rfl

private theorem comp_tail (B : ℕ) : ∃ N : ℕ, ∀ i : ℕ, N < i → B < a i := by
  induction B with
  | zero => exact ⟨0, fun _ hi => apos hi⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases hex : ∃ j, 1 ≤ j ∧ a j = b+1
    · obtain ⟨j,hj,he⟩ := hex
      refine ⟨max N j, ?_⟩
      intro i hi
      have h := hN i (by omega)
      have hn : a i ≠ a j := fun e => (show i ≠ j by omega) (ainj (by omega) hj e)
      omega
    · refine ⟨N, ?_⟩
      intro i hi
      have h := hN i hi
      have hn : a i ≠ b+1 := fun e => hex ⟨i,by omega,e⟩
      omega

private theorem comp_bound (N : ℕ) : ∃ B : ℕ, ∀ i : ℕ, i ≤ N → a i ≤ B := by
  induction N with
  | zero =>
    refine ⟨a 0, ?_⟩
    intro i hi
    rw [show i = 0 by omega]
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max B (a (n+1)), ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · exact le_max_right _ _
    · exact le_trans (hB i (by omega)) (le_max_left _ _)

private theorem comp_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    supp (p^k) = {p} := by
  ext r
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow hd)).resolve_left hr.ne_one
  · rintro rfl
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_pow_self _ hk.ne', (pow_pos hp.pos _).ne'⟩

private theorem comp_prime {p : ℕ} (hp : p.Prime) : supp p = {p} := by
  simpa only [pow_one] using comp_pow hp Nat.zero_lt_one

private theorem comp_late
    (powers : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = p^k)
    {p : ℕ} (hp : p.Prime) (B : ℕ) : ∃ i : ℕ, B < i ∧ supp (a i) = {p} := by
  obtain ⟨L,hL⟩ := comp_bound B
  obtain ⟨i,_,he⟩ := powers p hp (L+1)
  refine ⟨i,?_, by rw [he,comp_pow hp (by omega)]⟩
  by_contra! hi
  have h := hL i hi
  rw [he] at h
  have ht : L+1 < 2^(L+1) := Nat.lt_two_pow_self
  have hu := Nat.pow_le_pow_left hp.two_le (L+1)
  omega

private def CompMix (m q x : ℕ) : Prop :=
  q ∈ supp x ∧ (∃ r ∈ supp m, r ∈ supp x) ∧ supp x ⊆ insert q (supp m)

private theorem comp_edge_mix {m q p j : ℕ} (hj : 1 ≤ j) (hq : 2 < q)
    (hp : p ∈ supp m) (hpj : p ∈ edge j) (hqj : q ∈ edge j)
    (hs : edge j ⊆ insert q (supp m)) :
    CompMix m q (a j) ∨ CompMix m q (a (j+1)) := by
  by_cases he : j = 1
  · subst j
    change q ∈ supp (a 1) ∪ supp (a 2) at hqj
    rw [aone, atwo] at hqj
    rcases Finset.mem_union.mp hqj with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 1) (Nat.mem_primeFactors.mp h).2.1
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) (Nat.mem_primeFactors.mp h).2.1
      omega
  have hL : supp (a j) ⊆ insert q (supp m) :=
    fun _ h => hs (Finset.mem_union.mpr (Or.inl h))
  have hR : supp (a (j+1)) ⊆ insert q (supp m) :=
    fun _ h => hs (Finset.mem_union.mpr (Or.inr h))
  obtain ⟨r,h1,h2⟩ := share (show 2 ≤ j by omega)
  rcases Finset.mem_insert.mp (hL h1) with hr|hr
  · subst r
    rcases Finset.mem_union.mp hpj with h|h
    · exact Or.inl ⟨h1,⟨p,hp,h⟩,hL⟩
    · exact Or.inr ⟨h2,⟨p,hp,h⟩,hR⟩
  · rcases Finset.mem_union.mp hqj with h|h
    · exact Or.inl ⟨h,⟨r,hr,h1⟩,hL⟩
    · exact Or.inr ⟨h,⟨r,hr,h2⟩,hR⟩

private theorem comp_pair {m q p : ℕ} (hq : q.Prime) (hp : p ∈ supp m) :
    CompMix m q (q*p) ∧ p ∈ supp (q*p) := by
  have h := (Nat.mem_primeFactors.mp hp).1
  unfold CompMix
  rw [supp_mul hq.pos h.pos, comp_prime hq, comp_prime h]
  refine ⟨⟨by simp, ⟨p,hp,by simp⟩, ?_⟩, by simp⟩
  intro r hr
  simp only [Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem hp

private theorem comp_exists
    (powers : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = p^k)
    {m p q : ℕ} (hp : p ∈ supp m) (hq : q.Prime) (hq2 : 2 < q) :
    ∃ i : ℕ, 1 ≤ i ∧ CompMix m q (a i) := by
  have h := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨N,hN⟩ := comp_tail (q*p)
  obtain ⟨i,hi,he⟩ := comp_late powers h (N+2)
  obtain ⟨hmix,hp'⟩ := comp_pair hq hp
  rcases greedy (show 2 ≤ i by omega) (Nat.mul_pos hq.pos h.pos) (hN (i+1) (by omega))
      ⟨p, by rw [he]; simp, hp'⟩ with ⟨j,hj,_,hj'⟩ | ⟨j,hj,_,hj'⟩
  · exact ⟨j,hj, by rw [hj']; exact hmix⟩
  · have hjq : q ∈ edge j := by rw [hj']; exact Finset.mem_union_right _ hmix.1
    have hjp : p ∈ edge j := by rw [hj']; exact Finset.mem_union_right _ hp'
    have hs : edge j ⊆ insert q (supp m) := by
      rw [hj',he]
      intro r hr
      rcases Finset.mem_union.mp hr with hr|hr
      · rw [Finset.mem_singleton.mp hr]
        exact Finset.mem_insert_of_mem hp
      · exact hmix.2.2 hr
    rcases comp_edge_mix hj hq2 hp hjp hjq hs with h1|h1
    · exact ⟨j,hj,h1⟩
    · exact ⟨j+1,by omega,h1⟩

private theorem comp_first {m q j : ℕ} (hm : 0 < m) (hq : q.Prime) (hq2 : 2 < q)
    (hqm : m < q) (hj : 3 ≤ j) (hx : m < a j) (hz : m < a (j+1+1))
    (miss : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = m)
    (single : ∀ p ∈ supp m, supp m ≠ {p}) (hy : CompMix m q (a (j+1)))
    (minimal : ∀ i : ℕ, 1 ≤ i → CompMix m q (a i) → j+1 ≤ i) : False := by
  have hnot : q ∉ supp m := fun h =>
    hqm.not_ge (Nat.le_of_dvd hm (Nat.mem_primeFactors.mp h).2.1)
  obtain ⟨p,hp,hpy⟩ := hy.2.1
  have hblock : edge j = supp (a (j+1)) ∪ supp m := by
    rcases greedy (show 2 ≤ j+1 by omega) hm hz ⟨p,hpy,hp⟩ with
      ⟨i,hi,_,he⟩ | ⟨i,hi,hij,he⟩
    · exact (miss ⟨i,hi,he⟩).elim
    have hpi : p ∈ edge i := by rw [he]; exact Finset.mem_union_right _ hp
    have hqi : q ∈ edge i := by rw [he]; exact Finset.mem_union_left _ hy.1
    have hs : edge i ⊆ insert q (supp m) := by
      rw [he]
      intro r hr
      rcases Finset.mem_union.mp hr with h|h
      · exact hy.2.2 h
      · exact Finset.mem_insert_of_mem h
    rcases comp_edge_mix hi hq2 hp hpi hqi hs with h|h
    · have := minimal i hi h
      omega
    · have := minimal (i+1) (by omega) h
      rw [show i = j by omega] at he
      exact he
  have hsub : supp (a j) ⊆ insert q (supp m) := by
    intro r hr
    have h : r ∈ edge j := Finset.mem_union_left _ hr
    rw [hblock] at h
    rcases Finset.mem_union.mp h with h|h
    · exact hy.2.2 h
    · exact Finset.mem_insert_of_mem h
  obtain ⟨r,hrm,hry,hshare⟩ :
      ∃ r, r ∈ supp m ∧ r ∈ supp (a (j+1)) ∧ (q ∈ supp (a j) ∨ r ∈ supp (a j)) := by
    by_cases hqx : q ∈ supp (a j)
    · exact ⟨p,hp,hpy,Or.inl hqx⟩
    obtain ⟨r,hrx,hry⟩ := share (show 2 ≤ j by omega)
    have hrm := (Finset.mem_insert.mp (hsub hrx)).resolve_left (by
      intro he
      exact hqx (he ▸ hrx))
    exact ⟨r,hrm,hry,Or.inr hrx⟩
  have hr := (Nat.mem_primeFactors.mp hrm).1
  have hqr : ¬ q ∣ r := by
    intro hd
    have he := ((Nat.dvd_prime hr).mp hd).resolve_left hq.ne_one
    exact hnot (he.symm ▸ hrm)
  have hdiv : q*r ∣ a (j+1) :=
    (hq.coprime_iff_not_dvd.mpr hqr).mul_dvd_of_dvd_of_dvd
      (Nat.mem_primeFactors.mp hy.1).2.1 (Nat.mem_primeFactors.mp hry).2.1
  obtain ⟨hmix,hr'⟩ := comp_pair hq hrm
  have hpair : q*r = a (j+1) := by
    apply le_antisymm (Nat.le_of_dvd (apos (show 1 ≤ j+1 by omega)) hdiv)
    apply le_of_not_gt
    intro hlt
    have hs : ∃ s ∈ supp (a j), s ∈ supp (q*r) := by
      rcases hshare with h|h
      · exact ⟨q,h,hmix.1⟩
      · exact ⟨r,h,hr'⟩
    rcases greedy (show 2 ≤ j by omega) (Nat.mul_pos hq.pos hr.pos) hlt hs with
      ⟨i,hi,hij,he⟩ | ⟨i,hi,hij,he⟩
    · have := minimal i hi (by rw [he]; exact hmix)
      omega
    have hri : r ∈ edge i := by rw [he]; exact Finset.mem_union_right _ hr'
    have hqi : q ∈ edge i := by rw [he]; exact Finset.mem_union_right _ hmix.1
    have hi' : edge i ⊆ insert q (supp m) := by
      rw [he]
      intro s hs'
      rcases Finset.mem_union.mp hs' with h|h
      · exact hsub h
      · exact hmix.2.2 h
    rcases comp_edge_mix hi hq2 hrm hri hqi hi' with h|h
    · have := minimal i hi h
      omega
    · have := minimal (i+1) (by omega) h
      omega
  have hcover : ∀ s ∈ supp m, s ∈ supp (a j) ∨ s = r := by
    intro s hs
    have he : s ∈ edge j := by rw [hblock]; exact Finset.mem_union_right _ hs
    rcases Finset.mem_union.mp he with h|h
    · exact Or.inl h
    rw [← hpair, supp_mul hq.pos hr.pos, comp_prime hq, comp_prime hr] at h
    simp only [Finset.mem_union, Finset.mem_singleton] at h
    exact Or.inr (h.resolve_left (fun e => hnot (e ▸ hs)))
  by_cases hqx : q ∈ supp (a j)
  · apply single r hrm
    ext s
    rw [Finset.mem_singleton]
    constructor
    · intro hs
      rcases hcover s hs with h|h
      · have := minimal j (by omega) ⟨hqx,⟨s,hs,h⟩,hsub⟩
        omega
      · exact h
    · rintro rfl
      exact hrm
  · apply comp_diff miss hm hj hx
    ext s
    constructor
    · intro hs
      exact (Finset.mem_insert.mp (hsub hs)).resolve_left (fun e => hqx (e ▸ hs))
    · intro hs
      rcases hcover s hs with h|h
      · exact h
      · rw [h]
        exact hshare.resolve_left hqx

theorem all_hit
    (powers : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = p^k)
    (m : ℕ) (hm : 1 ≤ m) : ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  classical
  by_contra miss
  have hm1 : m ≠ 1 := fun h => miss ⟨1,le_rfl,aone.trans h.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm1
  have hpm : p ∈ supp m := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  obtain ⟨N,hN⟩ := comp_tail m
  have single : ∀ r ∈ supp m, supp m ≠ {r} := by
    intro r hr he
    obtain ⟨i,hi,h⟩ := comp_late powers (Nat.mem_primeFactors.mp hr).1 (N+2)
    exact comp_diff miss hm (show 3 ≤ i by omega) (hN i (by omega)) (h.trans he.symm)
  obtain ⟨B,hB⟩ := comp_bound (N+3)
  obtain ⟨q,hq',hq⟩ := Nat.exists_infinite_primes (B+m+3)
  have hq2 : 2 < q := by omega
  have hex := comp_exists powers hpm hq hq2
  obtain ⟨hi,hy⟩ := Nat.find_spec hex
  have minimal : ∀ i : ℕ, 1 ≤ i → CompMix m q (a i) → Nat.find hex ≤ i :=
    fun _ hi' hy' => Nat.find_min' hex ⟨hi',hy'⟩
  have hlarge : N+3 < Nat.find hex := by
    by_contra! h
    have hmB := hB _ h
    have := Nat.le_of_dvd (apos hi) (Nat.mem_primeFactors.mp hy.1).2.1
    omega
  obtain ⟨j,hj⟩ : ∃ j, Nat.find hex = j+1 := ⟨Nat.find hex - 1,by omega⟩
  rw [hj] at hy minimal hlarge
  exact comp_first hm hq hq2 (by omega) (show 3 ≤ j by omega) (hN _ (by omega))
    (hN _ (by omega)) miss single hy minimal

end RadEdge

open OMA.S_oeis_a392505 Finset
namespace RadEdge
variable {N Q K : ℕ}

-- For a fixed obstruction, only three prime factors can be absent
-- from the support of the term at which it obstructs a choice.
def nearEdge (p : ℕ) (s b : Finset ℕ) : Prop :=
  ∃ u ∈ b, ∃ v ∈ b, b = s ∪ {p,u,v}

open Classical in
theorem Data.nearCount (d : Data N Q K) {I : Finset ℕ} (hi : I ⊆ Icc 1 K)
    (p : ℕ) (b : Finset ℕ) (hb : b.card ≤ N^2) :
    (I.filter fun i => nearEdge p (supp (a i)) b).card ≤ N^9 := by
  let group := fun u v : ℕ => ({p,u,v} : Finset ℕ).powerset.biUnion
    (fun s => I.filter fun i => supp (a i) = b \ s)
  have cg (u v : ℕ) : (group u v).card ≤ N^5 := by
    have hs : ({p,u,v} : Finset ℕ).card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))
    have hh : ({p,u,v} : Finset ℕ).powerset.card ≤ N := by
      rw [card_powerset]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans
        (le_trans (by decide : 2^3 ≤ 500) d.hn)
    calc
      _ ≤ _ := card_biUnion_le_card_mul _ _ (N^4) (fun s _ =>
        d.same ((filter_subset _ _).trans hi) (s:=b \ s) (fun _ h => (mem_filter.mp h).2))
      _ ≤ N*N^4 := Nat.mul_le_mul_right _ hh
      _ = _ := (pow_succ' _ _).symm
  have sub : (I.filter fun i => nearEdge p (supp (a i)) b) ⊆
      b.biUnion fun u => b.biUnion fun v => group u v := by
    intro i h
    obtain ⟨hi,u,hu,v,hv,e⟩ := mem_filter.mp h
    refine mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr
      ⟨b \ supp (a i),mem_powerset.mpr ?_,mem_filter.mpr ⟨hi,?_⟩⟩⟩⟩
    · intro x hx
      have ht := mem_sdiff.mp hx
      exact (mem_union.mp (e ▸ ht.1 : x ∈ supp (a i) ∪ {p,u,v})).resolve_left ht.2
    · apply Finset.Subset.antisymm
      · intro z hz
        exact mem_sdiff.mpr ⟨(show z ∈ b by rw [e]; exact mem_union_left _ hz),
          fun h => (mem_sdiff.mp h).2 hz⟩
      · intro z hz
        obtain ⟨hm,hnot⟩ := mem_sdiff.mp hz
        by_contra hb
        exact hnot (mem_sdiff.mpr ⟨hm,hb⟩)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ b.card * (b.card * N^5) := card_biUnion_le_card_mul _ _ _ (fun u _ =>
      card_biUnion_le_card_mul _ _ _ (fun v _ => cg u v))
    _ ≤ N^2 * (N^2 * N^5) := Nat.mul_le_mul hb (Nat.mul_le_mul_right _ hb)
    _ = _ := by rw [← pow_add, ← pow_add]

open Classical in
theorem Data.freeLaunch (d : Data N Q K) {p : ℕ} (hp : p ≤ N)
    {L : Finset ℕ} (cl : N^96 ≤ L.card)
    (hl : ∀ q ∈ L, Nat.Prime q ∧ N^95 ≤ q ∧ q ≤ N^99)
    (hlq : N^99 < Q) :
    ∃ i t : ℕ, 2 ≤ i ∧ i < K ∧ t ∈ supp (a i) ∧ t*N^95 ≤ a (i+1) ∧
      ∃ D : Finset ℕ, D.card ≤ N^20 ∧ ∀ u v : ℕ, u ∉ D →
        ∀ j : ℕ, 1 ≤ j → j < i → edge j ≠ supp (a i) ∪ {p,u,v} := by
  have hn := d.hn
  have pos : 0 < N := by omega
  let I := (Ico 2 K).filter fun i => ∃ t ∈ supp (a i), t*N^95 ≤ a (i+1)
  have sub : L ⊆ I.biUnion fun i => supp (a (i+1)) := by
    intro q h
    obtain ⟨hq,l,r⟩ := hl q h
    have low : N ≤ N^95 := Nat.le_self_pow (by decide) _
    obtain ⟨i,hi,hi',t,ht,e⟩ := d.launch q hq (by omega) (by omega)
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,hi'⟩,
      t,ht,e.symm ▸ Nat.mul_le_mul_left t l⟩,?_⟩
    exact Nat.mem_primeFactors.mpr ⟨hq,by rw [e]; exact dvd_mul_left _ _,(apos (by omega)).ne'⟩
  have ci : N^94 ≤ I.card := by
    have h : N^96 ≤ I.card * N^2 :=
      cl.trans ((card_le_card sub).trans (card_biUnion_le_card_mul _ _ _
        (fun i hi => (d.small (by omega) (mem_Ico.mp (mem_filter.mp hi).1).2).trans
          (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)))))
    exact Nat.le_of_mul_le_mul_right (by rw [← pow_add]; exact h : N^94*N^2 ≤ I.card*N^2)
      (by positivity)
  let B := marked K p
  let J := fun i => B.filter fun j => nearEdge p (supp (a i)) (edge j)
  have bound : (∑ i ∈ I, (J i).card) ≤ ∑ _i ∈ I, N^18 := by
    have per (j : ℕ) (hj : j ∈ B) :
        (I.filter fun i => nearEdge p (supp (a i)) (edge j)).card ≤ N^9 := by
      obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hj).1
      apply d.nearCount _ p _ (d.edgeSize hl hr)
      intro i hi
      obtain ⟨x,y⟩ := mem_Ico.mp (mem_filter.mp hi).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    calc
      _ = ∑ j ∈ B, (I.filter fun i => nearEdge p (supp (a i)) (edge j)).card := by
        have b (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] : (S.filter P).card = ∑ x ∈ S, if P x then 1 else 0 := by
          simp
        simp only [J, b]
        rw [sum_comm]
      _ ≤ ∑ _j ∈ B, N^9 := sum_le_sum per
      _ = B.card * N^9 := by simp
      _ ≤ N^103 * N^9 := Nat.mul_le_mul_right _ (d.budget hp)
      _ = N^94 * N^18 := by rw [← pow_add, ← pow_add]
      _ ≤ I.card * N^18 := Nat.mul_le_mul_right _ ci
      _ = _ := by simp
  obtain ⟨i,hi,hc⟩ := exists_le_of_sum_le
    (card_pos.mp ((by positivity : 0 < N^94).trans_le ci)) bound
  obtain ⟨hi,t,ht,hm⟩ := mem_filter.mp hi
  obtain ⟨il,ir⟩ := mem_Ico.mp hi
  refine ⟨i,t,il,ir,ht,hm,(J i).biUnion edge,?_,?_⟩
  · calc
      _ ≤ (J i).card*N^2 := card_biUnion_le_card_mul _ _ _ (by
        intro j h
        obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1
        exact d.edgeSize l r)
      _ ≤ N^18*N^2 := Nat.mul_le_mul_right _ hc
      _ = _ := (pow_add _ _ _).symm
  · intro u v hu j hj hji e
    apply hu
    have hu' : u ∈ edge j := by rw [e]; simp
    have hv' : v ∈ edge j := by rw [e]; simp
    have hp' : p ∈ edge j := by rw [e]; simp
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr
      ⟨hj,by omega⟩,hp'⟩,u,hu',v,hv',e⟩,hu'⟩

end RadEdge

open OMA.S_oeis_a392505 Finset

namespace RadEdge

private theorem independent_three {N : ℕ} (hn : 10 ≤ N) (U : Finset ℕ)
    (hu : N^43 ≤ U.card) (D : Finset ℕ) (hd : D.card ≤ N^24)
    (E : ℕ → Finset ℕ) (he : ∀ u, (E u).card ≤ N^10) :
    ∃ T : Finset ℕ, 3 ≤ T.card ∧ T ⊆ U ∧ (∀ x ∈ T, x ∉ D) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ E x := by
  obtain ⟨u, huU, v, hvU, w, hwU, uD, vD, wD, uv, uw, vw, vu', uv', wu', uw', wv', vw'⟩ :=
    triangle hn U hu D hd E (fun x _ => he x)
  refine ⟨{u,v,w}, ?_, ?_, ?_, ?_⟩
  · simp [uv, uw, vw]
  · exact insert_subset huU (insert_subset hvU (singleton_subset_iff.mpr hwU))
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | assumption

theorem Data.selectPair {N Q K : ℕ} (d : Data N Q K) {U V : Finset ℕ}
    (hu : ∀ u ∈ U, Nat.Prime u ∧ N^44 ≤ u ∧ u ≤ N^45) (cu : N^43 ≤ U.card)
    (close : ∀ u ∈ U, ∀ v ∈ U, u < 2*v)
    (hv : ∀ v ∈ V, Nat.Prime v ∧ 2 < v ∧ v ≤ N^87) (cv : N^86 ≤ V.card)
    (p t : ℕ) (D : Finset ℕ) (hd : D.card ≤ N^20) :
    ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ u ≠ p ∧ v ≠ p ∧ u ≠ t ∧ v ≠ t ∧ u ∉ D ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ K → 1 ≤ j → j < K → (i=j ∨ i=j+1) →
        supp (a i) ⊆ ({p,t,u} : Finset ℕ) → v ∉ edge j) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ K → 1 ≤ j → j < K → (i=j ∨ i=j+1) →
        supp (a i) ⊆ ({p,t,v} : Finset ℕ) → u ∉ edge j) ∧
      ¬ ∃ i : ℕ, 2 ≤ i ∧ i < K ∧ supp (a i) = {u,v} ∧ 2*(u*v) ≤ a (i+1) := by
  have hn := d.hn
  have hn' : 0 < N := by omega
  obtain ⟨L, hL, hbound⟩ := d.large hu hv cv
  obtain ⟨E, he, hs⟩ := d.sparse p t
  let B := D ∪ L ∪ ({p,t} : Finset ℕ)
  have hb : B.card ≤ N^24 := by
    have h1 : N^20 ≤ N^22 := Nat.pow_le_pow_right hn' (by decide)
    have h2 : 2 ≤ N^22 := (show 2 ≤ N by omega).trans
      (Nat.le_self_pow (by decide) _)
    calc
      B.card ≤ (D ∪ L).card + ({p,t} : Finset ℕ).card := card_union_le _ _
      _ ≤ D.card + L.card + 2 := Nat.add_le_add (card_union_le _ _) card_le_two
      _ ≤ N^22 * 3 := by omega
      _ ≤ N^22 * N := Nat.mul_le_mul_left _ (by omega)
      _ = N^23 := (pow_succ N 22).symm
      _ ≤ N^24 := Nat.pow_le_pow_right hn' (by decide)
  obtain ⟨T, hct, htu, htb, hte⟩ := independent_three (by omega : 10 ≤ N) U cu B hb E he
  have outside (x : ℕ) (hx : x ∈ T) : x ≠ p ∧ x ≠ t ∧ x ∉ D ∧ x ∉ L := by
    have h := htb x hx
    simp only [B, mem_union, mem_insert, mem_singleton, not_or] at h
    exact ⟨h.2.1, h.2.2, h.1.1, h.1.2⟩
  by_contra h
  apply no_triple (K := K) (N := N) (by omega) T hct
    (fun x hx => (hu x (htu hx)).1) (fun x hx => (hu x (htu hx)).2.1)
    (fun x hx y hy => close x (htu hx) y (htu hy))
    (fun i hi hk r hr hrt => hbound i hi hk r hr (htu hrt) (outside r hrt).2.2.2)
  intro u hut v hvt huv
  by_contra bad
  obtain ⟨up, ut, ud, _⟩ := outside u hut
  obtain ⟨vp, vt, _, _⟩ := outside v hvt
  apply h
  refine ⟨u, htu hut, v, htu hvt, huv, up, vp, ut, vt, ud, ?_, ?_, bad⟩
  · intro i j hi hik hj hjk hij hsub hvj
    exact hte u hut v hvt huv (hs u v i j hi hik hj hjk hij hsub hvj)
  · intro i j hi hik hj hjk hij hsub huj
    exact hte v hvt u hut huv.symm (hs v u i j hi hik hj hjk hij hsub huj)

end RadEdge

open OMA.S_oeis_a392505 Finset

namespace RadEdge

theorem Data.connect {N Q K : ℕ} (d : Data N Q K) {U V : Finset ℕ}
    (hu : ∀ u ∈ U, Nat.Prime u ∧ N^44 ≤ u ∧ u ≤ N^45) (cu : N^43 ≤ U.card)
    (close : ∀ u ∈ U, ∀ v ∈ U, u < 2*v)
    (hv : ∀ v ∈ V, Nat.Prime v ∧ 2 < v ∧ v ≤ N^87) (cv : N^86 ≤ V.card)
    {p : ℕ} (hp : Nat.Prime p) (hpN : p ≤ N)
    {L : Finset ℕ} (cl : N^96 ≤ L.card)
    (hl : ∀ q ∈ L, Nat.Prime q ∧ N^95 ≤ q ∧ q ≤ N^99) (hlq : N^99 < Q) :
    ∃ t : ℕ, Nat.Prime t ∧ ∃ u ∈ U, ∃ v ∈ U,
      u ≠ v ∧ u ≠ p ∧ v ≠ p ∧ u ≠ t ∧ v ≠ t ∧
      (∃ i : ℕ, 1 ≤ i ∧ i < K ∧ a i = t*p*u*v) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ K → 1 ≤ j → j < K → (i=j ∨ i=j+1) →
        supp (a i) ⊆ ({p,t,u} : Finset ℕ) → v ∉ edge j) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ K → 1 ≤ j → j < K → (i=j ∨ i=j+1) →
        supp (a i) ⊆ ({p,t,v} : Finset ℕ) → u ∉ edge j) ∧
      ¬ ∃ i : ℕ, 2 ≤ i ∧ i < K ∧ supp (a i) = {u,v} ∧ 2*(u*v) ≤ a (i+1) := by
  obtain ⟨i, t, hi, hik, ht, hbig, D, hd, hfree⟩ := d.freeLaunch hpN cl hl hlq
  obtain ⟨u, huU, v, hvU, huv, hup, hvp, hut, hvt, huD, rest⟩ :=
    d.selectPair hu cu close hv cv p t D hd
  have htp := (Nat.mem_primeFactors.mp ht).1
  refine ⟨t, htp, u, huU, v, hvU, huv, hup, hvp, hut, hvt, ?_, rest⟩
  obtain ⟨hup', _, huN⟩ := hu u huU
  obtain ⟨hvp', _, hvN⟩ := hu v hvU
  have hn := d.hn
  have hlt : t*p*u*v < a (i+1) := by
    apply lt_of_lt_of_le _ hbig
    rw [mul_assoc t p u, mul_assoc t (p*u) v]
    apply Nat.mul_lt_mul_of_pos_left _ htp.pos
    calc
      p*u*v ≤ N*N^45*N^45 := Nat.mul_le_mul (Nat.mul_le_mul hpN huN) hvN
      _ = N^91 := by rw [← pow_succ', ← pow_add]
      _ < N^95 := Nat.pow_lt_pow_right (by omega) (by decide)
  have htp0 := Nat.mul_pos htp.pos hp.pos
  have htpu := Nat.mul_pos htp0 hup'.pos
  have hs : supp (t*p*u*v) = {t,p,u,v} := by
    rw [supp_mul htpu hvp'.pos, supp_mul htp0 hup'.pos, supp_mul htp.pos hp.pos]
    simp [supp, htp.primeFactors, hp.primeFactors, hup'.primeFactors, hvp'.primeFactors]
  have htm : t ∈ supp (t*p*u*v) := by rw [hs]; simp
  rcases greedy hi (Nat.mul_pos htpu hvp'.pos) hlt ⟨t, ht, htm⟩ with
    ⟨j, hj, hji, he⟩ | ⟨j, hj, hji, he⟩
  · exact ⟨j, hj, hji.trans_lt hik, he⟩
  · exfalso
    apply hfree u v huD j hj hji
    rw [he, hs]
    apply Finset.ext
    intro z
    simp only [mem_union, mem_insert]
    by_cases e : z = t
    · subst z
      simp [ht]
    · simp [e]

end RadEdge

open OMA.S_oeis_a392505 Finset
namespace RadEdge

theorem Data.impossible {N Q K : ℕ} (d : Data N Q K) {p t u v k : ℕ}
    (hp : Nat.Prime p) (ht : Nat.Prime t) (hu : Nat.Prime u) (hv : Nat.Prime v)
    (un : N ≤ u) (hk : k ≠ 0) (miss : ∀ i, 1 ≤ i → a i ≠ p^k)
    (bound : ∀ i, 1 ≤ i → a (i+1) ≤ p^k → a i < N)
    (uv : u ≠ v) (up : u ≠ p) (vp : v ≠ p) (ut : u ≠ t) (vt : v ≠ t)
    (hit : ∃ i : ℕ, 1 ≤ i ∧ i < K ∧ a i = t*p*u*v)
    (s1 : ∀ i j : ℕ, 1 ≤ i → i ≤ K → 1 ≤ j → j < K → (i=j ∨ i=j+1) →
        supp (a i) ⊆ ({p,t,u} : Finset ℕ) → v ∉ edge j)
    (s2 : ∀ i j : ℕ, 1 ≤ i → i ≤ K → 1 ≤ j → j < K → (i=j ∨ i=j+1) →
        supp (a i) ⊆ ({p,t,v} : Finset ℕ) → u ∉ edge j)
    (last : ¬ ∃ i : ℕ, 2 ≤ i ∧ i < K ∧ supp (a i) = {u,v} ∧ 2*(u*v) ≤ a (i+1)) : False := by
  classical
  have pp := hp.pos
  have tp := ht.pos
  have pu := hu.pos
  have pv := hv.pos
  let C := fun i => 1 ≤ i ∧ i < K ∧ p ∈ supp (a i) ∧ u ∈ supp (a i) ∧
    v ∈ supp (a i) ∧ supp (a i) ⊆ ({p,t,u,v} : Finset ℕ)
  have ex : ∃ i, C i := by
    obtain ⟨i,hi,hk',e⟩ := hit
    refine ⟨i,hi,hk',?_⟩
    rw [e,supp_mul (by positivity) pv,supp_mul (by positivity) pu,supp_mul tp pp]
    simp [supp,ht.primeFactors,hp.primeFactors,hu.primeFactors,hv.primeFactors,
      Finset.subset_iff]

  let i := Nat.find ex
  obtain ⟨hi,hiK,pi',ui,vi,sub⟩ := (Nat.find_spec ex : C i)
  have early (j : ℕ) (hj : j < i) : ¬ C j := Nat.find_min ex hj
  have big : N ≤ a i := un.trans (Nat.le_of_dvd (apos hi) (Nat.mem_primeFactors.mp ui).2.1)
  have lo := d.hn
  have hi2 : 2 ≤ i := by
    by_contra! h
    rw [show i = 1 by omega,aone] at big
    omega
  have small : p^k < a (i+1) := lt_of_not_ge fun h => (bound i hi h).not_ge big
  have sp : supp (p^k) = {p} := by
    rw [supp,Nat.primeFactors_pow _ hk,hp.primeFactors]
  rcases greedy hi2 (pow_pos pp k) small ⟨p,pi',by simp [sp]⟩ with
    ⟨j,hj,_,e⟩ | ⟨j,hj,hji,e⟩
  · exact miss j hj e
  rw [sp,union_eq_left.mpr (singleton_subset_iff.mpr pi')] at e
  have both (r : ℕ) (hr : r=j ∨ r=j+1) :
      u ∈ supp (a r) ∧ v ∈ supp (a r) ∧ supp (a r) ⊆ ({p,t,u,v} : Finset ℕ) := by
    have sr : supp (a r) ⊆ ({p,t,u,v} : Finset ℕ) := by
      apply Subset.trans _ sub
      rw [← e,edge]
      rcases hr with rfl|rfl
      · exact subset_union_left
      · exact subset_union_right
    refine ⟨?_,?_,sr⟩
    · by_contra h
      apply s2 r j (by omega) (by omega) hj (by omega) hr _ (e.symm ▸ ui)
      intro x hx
      have z := sr hx
      simp only [mem_insert,mem_singleton] at z ⊢
      grind
    · by_contra h
      apply s1 r j (by omega) (by omega) hj (by omega) hr _ (e.symm ▸ vi)
      intro x hx
      have z := sr hx
      simp only [mem_insert,mem_singleton] at z ⊢
      grind
  obtain ⟨uj,vj,sj⟩ := both j (.inl rfl)
  have np : p ∉ supp (a j) := fun h => early j hji ⟨hj,by omega,h,uj,vj,sj⟩
  have step : j+1 = i := by
    by_contra h
    have pa : p ∈ edge j := by rwa [e]
    exact early (j+1) (by omega) ⟨by omega,by omega,(mem_union.mp pa).resolve_left np,
      both (j+1) (.inr rfl)⟩
  have hj2 : 2 ≤ j := by
    by_contra! h
    rw [show j = 1 by omega,aone] at uj
    simp [supp] at uj
  have dv : p*(u*v) ∣ a i :=
    ((Nat.coprime_primes hp hu).mpr up.symm |>.mul_right
      ((Nat.coprime_primes hp hv).mpr vp.symm)).mul_dvd_of_dvd_of_dvd
      (Nat.mem_primeFactors.mp pi').2.1
      (((Nat.coprime_primes hu hv).mpr uv).mul_dvd_of_dvd_of_dvd
        (Nat.mem_primeFactors.mp ui).2.1 (Nat.mem_primeFactors.mp vi).2.1)
  have le := Nat.le_of_dvd (apos hi) dv
  have sm : supp (p*(u*v)) = {p,u,v} := by
    rw [supp_mul pp (by positivity),supp_mul pu pv]
    apply Finset.ext
    intro x
    simp [supp,hp.primeFactors,hu.primeFactors,hv.primeFactors]
    tauto
  have nt : t ∉ supp (a j) := by
    intro tj
    have ti : t ∈ supp (a i) := by rw [← e]; exact mem_union_left _ tj
    have lt : p*(u*v) < a (j+1) := by
      rw [step]
      apply lt_of_le_of_ne le
      intro eq
      rw [← eq,sm] at ti
      have ne : t ≠ p := by grind
      simp [ne,ut.symm,vt.symm] at ti
    rcases greedy hj2 (by positivity) lt ⟨u,uj,by simp [sm]⟩ with
      ⟨r,hr,hrj,eq⟩ | ⟨r,hr,hrj,eq⟩
    · apply early r (by omega)
      refine ⟨hr,by omega,?_⟩
      rw [eq,sm]
      simp [Finset.subset_iff]

    · apply fresh hr hrj
      rw [eq,sm,e]
      apply Finset.ext
      intro x
      simp only [mem_union,mem_insert,mem_singleton]
      have sx := @sub x
      have sy : supp (a j) ⊆ supp (a i) := by rw [← e]; exact subset_union_left
      simp only [mem_insert,mem_singleton] at sx
      grind
  apply last
  refine ⟨j,hj2,by omega,?_,by rw [step]; exact (Nat.mul_le_mul_right _ hp.two_le).trans le⟩
  apply Finset.ext
  intro x
  have sx := @sj x
  simp only [mem_insert,mem_singleton] at sx ⊢
  grind

end RadEdge

open OMA.S_oeis_a392505 Filter

namespace RadEdge

-- Only finitely many predecessors can lead to a term of bounded size.
private theorem pred_bound (M : ℕ) :
    ∃ B : ℕ, ∀ i : ℕ, 1 ≤ i → a (i+1) ≤ M → a i ≤ B := by
  induction M with
  | zero =>
    refine ⟨0, fun i _ hi => ?_⟩
    have h := apos (show 1 ≤ i+1 by omega)
    omega
  | succ M ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases he : ∃ j : ℕ, 1 ≤ j ∧ a (j+1) = M+1
    · obtain ⟨j,_,hj⟩ := he
      refine ⟨max B (a j), fun i hi h => ?_⟩
      rcases Nat.eq_or_lt_of_le h with eq | lt
      · have hij := Nat.succ.inj (ainj (i := i+1) (j := j+1)
          (by omega) (by omega) (eq.trans hj.symm))
        rw [hij]
        exact le_max_right _ _
      · exact le_max_of_le_left (hB i hi (by omega))
    · refine ⟨B, fun i hi h => hB i hi ?_⟩
      have hne : a (i+1) ≠ M+1 := fun eq => he ⟨i,hi,eq⟩
      omega

theorem power_hit (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = p^k := by
  by_contra miss
  have hk : k ≠ 0 := fun h => miss ⟨1,le_rfl,by rw [aone,h,pow_zero]⟩
  obtain ⟨B,hB⟩ := pred_bound (p^k)
  obtain ⟨N,hN,bands,prime,hmult⟩ :=
    ((eventually_ge_atTop (500 + B + p)).and (primes_many.and (bigPrime.and few))).exists
  obtain ⟨U,L,V,cu,cl,cv,hu,close,hl,hv⟩ := bands
  obtain ⟨Q,hq,hlq,hhq⟩ := prime
  obtain ⟨K,hK,hs,hb,hlaunch⟩ := initialSegment (by omega : 10 ≤ N) hq hlq hhq
  have d : Data N Q K := ⟨by omega,hhq,hK,hs,hb,hlaunch,hmult⟩
  obtain ⟨t,ht,u,huU,v,hvU,uv,up,vp,ut,vt,hit,s1,s2,hbad⟩ :=
    d.connect hu cu close hv cv hp (by omega) cl hl hlq
  have un : N ≤ u := (Nat.le_self_pow (by decide : (44 : ℕ) ≠ 0) N).trans (hu u huU).2.1
  exact d.impossible hp ht (hu u huU).1 (hu v hvU).1 un hk
    (fun i hi eq => miss ⟨i,hi,eq⟩)
    (fun i hi h => (hB i hi h).trans_lt (by omega))
    uv up vp ut vt hit s1 s2 hbad

end RadEdge

open OMA.S_oeis_a392505 RadEdge in
theorem oma_root_main_oeis_a392505 : type_of% @OMA.S_oeis_a392505.main := by
  exact ⟨fun _ hi => apos hi, fun _ hi _ hj he => ainj hi hj he,
    fun m hm => all_hit power_hit m hm⟩

-- Tail (Claude Code): H2 (every odd number occurs at a positive index) is the root's SurjOn at m ≥ 1.
theorem OMA.solution : OMA.R_oeis_a392505_R1.H2 := by
  intro m hm
  have h1 : 1 ≤ m := by
    obtain ⟨k, hk⟩ := hm
    omega
  obtain ⟨n, hn, hnm⟩ := oma_root_main_oeis_a392505.surjOn (show m ∈ {m : ℕ | 1 ≤ m} from h1)
  exact ⟨n, hn, hnm⟩
