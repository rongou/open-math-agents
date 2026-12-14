import OMAStatements.S_mo_230473

/-!
# Fundamental Pell solutions for smooth values of 2^k p − 1

The Størmer–Lehmer method sends consecutive smooth integers to Pell equations.
For a lower neighbor of 2^k p, primeness of p forces the solution to be
fundamental. This gives a finite test for all exponents at once for each p.
The worked instance p = 31 has precisely the exponents 3, 4, and 8.

The open steps concern a squarefree part supported below p and a descent
from large prime squares. The proof at the end uses both steps.

Original question by Ant, https://mathoverflow.net/questions/230473
Classical method by C. Størmer and D. H. Lehmer, “On a problem of Størmer,”
Illinois J. Math. 8 (1964), 57–79. https://projecteuclid.org/euclid.ijm/1256067456
Pell solution theory in Mathlib by Michael Geißer and Michael Stoll.
Lean reduction by @UlteriorAI.
-/

namespace OMA.R_mo_230473_R1

open Pell

private theorem prime_times_two_pow_not_square {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k u : ℕ) : u ^ 2 ≠ 2 ^ k * p := by
  intro h
  have hv := congrArg (fun n : ℕ => n.factorization p) h
  simp [Nat.factorization_mul (by positivity : (2 : ℕ) ^ k ≠ 0) hp.ne_zero,
    Nat.factorization_pow, Nat.prime_two.factorization, hp.factorization_self,
    hp2] at hv

private theorem odd_square_divisor {p r k : ℕ} (hp : p.Prime) (hr : Odd r)
    (h : r ^ 2 ∣ 2 ^ k * p) : r = 1 := by
  have hc := ((Nat.coprime_two_right.mpr hr).pow_left 2).pow_right k
  exact Nat.isUnit_iff.mp (hp.prime.squarefree r
    (by simpa [pow_two] using hc.dvd_of_dvd_mul_left h))

private theorem pell_y_dvd_pow {d : ℤ} (a : Solution₁ d) (m : ℕ) :
    a.y ∣ (a ^ m).y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (ih.mul_right _)

private theorem pell_double_x {d : ℤ} (b : Solution₁ d) :
    (b * b).x + 1 = 2 * b.x ^ 2 := by
  simp only [Solution₁.x_mul]
  linear_combination -b.prop

/-- In an odd-index solution the ratio of x+1 to its fundamental value is an odd square. -/
private theorem pell_odd_factor {d : ℤ} (a b : Solution₁ d) (w : ℤ)
    (hw : b.y = a.y * w) :
    let r := b.x + (a.x - 1) * w
    ((b * b) * a).x + 1 = (a.x + 1) * r ^ 2 ∧ Odd r := by
  dsimp only
  have hb := b.prop
  rw [hw] at hb
  have hn : b.x ^ 2 - (a.x ^ 2 - 1) * w ^ 2 = 1 := by
    linear_combination hb - w ^ 2 * a.prop
  constructor
  · simp only [Solution₁.x_mul, Solution₁.y_mul, hw]
    linear_combination -(a.x * w ^ 2 + 2 * b.x * w) * a.prop - hn
  · have hs : Odd ((b.x + (a.x - 1) * w) ^ 2) := by
      refine ⟨(a.x - 1) * w * (a.x * w + b.x), ?_⟩
      linear_combination hn
    simpa [sq, Int.odd_mul] using hs

/-- If the odd part of (x + 1)/2 is an odd prime, the positive solution is fundamental. -/
theorem fundamental_of_dyadic_prime {d : ℤ} {b : Solution₁ d} {p k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hx : 1 < b.x) (hy : 0 < b.y)
    (hx1 : b.x + 1 = 2 * ((2 : ℤ) ^ k * p)) : IsFundamental b := by
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare
    (Solution₁.d_pos_of_one_lt_x hx) (Solution₁.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n, rfl⟩ := ha.eq_pow_of_nonneg (by omega) hy.le
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, pow_add] at hx1
    have he : (a ^ m).x ^ 2 = (2 : ℤ) ^ k * p := by
      linarith only [pell_double_x (a ^ m), hx1]
    have hu := Solution₁.x_pow_pos ha.x_pos m
    have he' : (a ^ m).x.toNat ^ 2 = 2 ^ k * p := by
      exact_mod_cast (show (((a ^ m).x.toNat : ℕ) : ℤ) ^ 2 = (2 : ℤ) ^ k * p by
        rwa [Int.toNat_of_nonneg hu.le])
    exact (prime_times_two_pow_not_square hp hp2 k _ he').elim
  · cases m with
    | zero => simpa [hm] using ha
    | succ m =>
      let c := a ^ (m + 1)
      have hcx : 0 < c.x := Solution₁.x_pow_pos ha.x_pos _
      have hcy : 0 < c.y := Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 m
      obtain ⟨w, hw⟩ := pell_y_dvd_pow a (m + 1)
      change c.y = a.y * w at hw
      have hwpos : 0 < w := by
        by_contra! h
        have := mul_nonpos_of_nonneg_of_nonpos ha.2.1.le h
        omega
      let r := c.x + (a.x - 1) * w
      have hr : 1 < r := by
        have h := mul_pos (sub_pos.mpr ha.1) hwpos
        dsimp [r]
        omega
      obtain ⟨hf, ho⟩ := pell_odd_factor a c w hw
      have hi : n = ((m + 1) + (m + 1)) + 1 := by omega
      rw [hi, pow_succ, pow_add] at hx1
      change ((c * c) * a).x + 1 = _ at hx1
      change _ = (a.x + 1) * r ^ 2 at hf
      have hi' : (2 : ℤ) ^ (k + 1) * p = (a.x + 1) * r ^ 2 := by
        rw [pow_succ]
        linarith only [hx1, hf]
      have hr' : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
      have hax : ((a.x + 1).toNat : ℤ) = a.x + 1 := Int.toNat_of_nonneg (by have := ha.1; omega)
      have hd : r.toNat ^ 2 ∣ 2 ^ (k + 1) * p := by
        refine ⟨(a.x + 1).toNat, ?_⟩
        exact_mod_cast (show (2 : ℤ) ^ (k + 1) * p = (r.toNat : ℤ) ^ 2 * ((a.x + 1).toNat : ℤ) by
          rw [hr', hax]; simpa only [mul_comm (a.x + 1)] using hi')
      have hodd : Odd r.toNat := by
        exact_mod_cast (show Odd (r.toNat : ℤ) by rw [hr']; exact ho)
      have := odd_square_divisor hp hodd hd
      omega

private theorem pos_of_nonsquare {d : ℕ} (hd : ¬IsSquare d) : 0 < d := by
  by_contra! h
  exact hd (by simp [show d = 0 by omega])

theorem exists_pell_y {d : ℕ} (hd : ¬IsSquare d) :
    ∃ y : ℕ, 0 < y ∧ (d * y ^ 2 + 1).sqrt ^ 2 = d * y ^ 2 + 1 := by
  have hd' : ¬IsSquare (d : ℤ) := by exact_mod_cast hd
  obtain ⟨a, hax, hay⟩ := Solution₁.exists_pos_of_not_isSquare
    (by exact_mod_cast pos_of_nonsquare hd) hd'
  have he : a.x.toNat ^ 2 = d * a.y.toNat ^ 2 + 1 := by
    exact_mod_cast (show (a.x.toNat : ℤ) ^ 2 = (d : ℤ) * (a.y.toNat : ℤ) ^ 2 + 1 by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ a.x), Int.toNat_of_nonneg hay.le]
      linarith only [a.prop])
  refine ⟨a.y.toNat, by omega, ?_⟩
  rw [← he, Nat.sqrt_eq']

private theorem prime_le_of_dvd_scale {p k q : ℕ} (hp : 3 < p) (hq : q.Prime)
    (h : q ∣ 4 * (2 ^ k * p)) : q ≤ p := by
  rcases hq.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 4) h
    omega
  · rcases hq.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow h)
      omega
    · exact Nat.le_of_dvd (by omega) h

private theorem squarefree_dvd_primorial {d p : ℕ} (hd : Squarefree d)
    (h : ∀ q, q.Prime → q ∣ d → q ≤ p) : d ∣ primorial p := by
  rw [← Nat.prod_primeFactors_of_squarefree hd, primorial_eq_prod_primesLE]
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro q hq
  exact Nat.mem_primesLE.mpr ⟨h q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq), Nat.prime_of_mem_primeFactors hq⟩

private theorem subset_product_of_dvd_primorial {p d : ℕ} (hd : d ∣ primorial p) :
    ∃ s ∈ (Nat.primesLE p).powerset, s.prod id = d := by
  refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    exact Nat.mem_primesLE.mpr ⟨hprime.dvd_primorial_iff.mp
      ((Nat.dvd_of_mem_primeFactors hq).trans hd), hprime⟩
  · exact Nat.prod_primeFactors_of_squarefree ((squarefree_primorial p).squarefree_of_dvd hd)

/-- A smooth number times an arbitrary square already produces a hit at the same exponent.
Every large prime in its fundamental y is carried by the specified square factor. -/
theorem fundamental_of_square_times_smooth {p k s u : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hs : s ∈ Nat.smoothNumbers p) (hn : 2 ^ k * p - 1 = s * u ^ 2) :
    ∃ d : ℕ, d ∣ primorial p ∧ ∃ a : Solution₁ (d : ℤ), IsFundamental a ∧
      a.x.toNat + 1 = 2 * (2 ^ k * p) ∧
      ∀ q, q.Prime → q ∣ a.y.toNat → q ≤ p ∨ q ∣ u := by
  let t := 2 ^ k * p
  let n := t - 1
  have ht : p ≤ t := Nat.le_mul_of_pos_left p (by positivity)
  have hn1 : n + 1 = t := by dsimp [n]; omega
  change n = s * u ^ 2 at hn
  have hspos : 0 < s := (Nat.mem_smoothNumbers.mp hs).1.bot_lt
  have hupos : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at hn
    omega
  have hpos : 0 < 4 * t * s := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hspos
  obtain ⟨d, v, hd, hv, hf, hsf⟩ := Nat.sq_mul_squarefree_of_pos hpos
  have hnorm : (2 * n + 1) ^ 2 = d * (v * u) ^ 2 + 1 := by
    calc
      (2 * n + 1) ^ 2 = 4 * (n + 1) * n + 1 := by ring
      _ = (4 * t * s) * u ^ 2 + 1 := by rw [hn1, hn]; ring
      _ = d * (v * u) ^ 2 + 1 := by rw [← hf]; ring
  let a : Solution₁ (d : ℤ) := Solution₁.mk (2 * n + 1 : ℕ) (v * u : ℕ) (by
    have h : (((2 * n + 1 : ℕ) : ℤ)) ^ 2 = (d : ℤ) * ((v * u : ℕ) : ℤ) ^ 2 + 1 := by
      exact_mod_cast hnorm
    linarith only [h])
  have hfund : IsFundamental a := by
    apply fundamental_of_dyadic_prime (p := p) (k := k) hp (by omega)
    · change 1 < ((2 * n + 1 : ℕ) : ℤ)
      exact_mod_cast (show 1 < 2 * n + 1 by omega)
    · change 0 < ((v * u : ℕ) : ℤ)
      exact_mod_cast (Nat.mul_pos hv hupos)
    · change ((2 * n + 1 : ℕ) : ℤ) + 1 = _
      exact_mod_cast (show 2 * n + 1 + 1 = 2 * t by omega)
  have hbound : ∀ q, q.Prime → q ∣ 4 * t * s → q ≤ p := by
    intro q hq hdiv
    rcases hq.dvd_mul.mp hdiv with h | h
    · exact prime_le_of_dvd_scale hp3 hq h
    · exact (Nat.mem_smoothNumbers'.mp hs q hq h).le
  refine ⟨d, squarefree_dvd_primorial hsf ?_, a, hfund, ?_, ?_⟩
  · intro q hq hqd
    apply hbound q hq
    rw [← hf]
    exact hqd.trans (dvd_mul_left _ _)
  · change ((2 * n + 1 : ℕ) : ℤ).toNat + 1 = 2 * t
    simpa only [Int.toNat_natCast] using (show 2 * n + 1 + 1 = 2 * t by omega)
  · intro q hq hqy
    change q ∣ ((v * u : ℕ) : ℤ).toNat at hqy
    rw [Int.toNat_natCast] at hqy
    rcases hq.dvd_mul.mp hqy with hqv | hqu
    · left
      apply hbound q hq
      rw [← hf, sq]
      exact hqv.trans ((dvd_mul_right v v).trans (dvd_mul_right _ _))
    · exact Or.inr hqu

private theorem point_product {p d k : ℕ} {a : Solution₁ (d : ℤ)} (hp : 3 < p)
    (ha : IsFundamental a) (hx : a.x.toNat + 1 = 2 * (2 ^ k * p)) :
    d * a.y.toNat ^ 2 = 4 * (2 ^ k * p) * (2 ^ k * p - 1) := by
  have h : a.x.toNat ^ 2 = d * a.y.toNat ^ 2 + 1 := by
    exact_mod_cast (show (a.x.toNat : ℤ) ^ 2 = (d : ℤ) * (a.y.toNat : ℤ) ^ 2 + 1 by
      rw [Int.toNat_of_nonneg ha.x_pos.le, Int.toNat_of_nonneg ha.2.1.le]
      linarith only [a.prop])
  let t := 2 ^ k * p
  have ht : p ≤ t := Nat.le_mul_of_pos_left p (by positivity)
  change a.x.toNat + 1 = 2 * t at hx
  change d * a.y.toNat ^ 2 = 4 * t * (t - 1)
  have ht' : t - 1 + 1 = t := by omega
  have hx' : a.x.toNat = 2 * (t - 1) + 1 := by omega
  rw [hx'] at h
  nth_rw 1 [← ht']
  nlinarith only [h]

private theorem prime_bound_not_dvd_lower {p k : ℕ} (hp : 1 < p) :
    ¬p ∣ 2 ^ k * p - 1 := by
  intro h
  have ht : p ≤ 2 ^ k * p := Nat.le_mul_of_pos_left p (by positivity)
  have hdiff := Nat.dvd_sub (show p ∣ 2 ^ k * p from dvd_mul_left _ _) h
  rw [show 2 ^ k * p - (2 ^ k * p - 1) = 1 by omega] at hdiff
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiff
  omega

/-- The weak square-times-smooth condition also has an exact finite test, before inspecting y. -/
theorem square_times_smooth_iff_fundamental {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (∃ s u : ℕ, s ∈ Nat.smoothNumbers p ∧ 2 ^ k * p - 1 = s * u ^ 2) ↔
      ∃ d : ℕ, d ∣ primorial p ∧ ∃ a : Solution₁ (d : ℤ), IsFundamental a ∧
        a.x.toNat + 1 = 2 * (2 ^ k * p) := by
  constructor
  · rintro ⟨s, u, hs, h⟩
    obtain ⟨d, hd, a, ha, hx, _⟩ := fundamental_of_square_times_smooth hp hp3 hs h
    exact ⟨d, hd, a, ha, hx⟩
  · rintro ⟨d, hdvd, a, ha, hx⟩
    let t := 2 ^ k * p
    have ht : p ≤ t := Nat.le_mul_of_pos_left p (by positivity)
    obtain ⟨s, u, hs, hu, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < t - 1)
    have he' : t - 1 = s * u ^ 2 := he.symm.trans (mul_comm _ _)
    refine ⟨s, u, Nat.mem_smoothNumbers'.mpr ?_, he'⟩
    intro q hq hqs
    have hqn : q ∣ t - 1 := he' ▸ hqs.trans (dvd_mul_right _ _)
    have hne : q ≠ p := fun h => prime_bound_not_dvd_lower (by omega : 1 < p) (h ▸ hqn)
    by_contra! hge
    have hgt : p < q := by omega
    have hnd : ¬q ∣ d := fun h => hgt.not_ge (hq.dvd_primorial_iff.mp (h.trans hdvd))
    have hna : ¬q ∣ 4 * t := fun h => hgt.not_ge (prime_le_of_dvd_scale hp3 hq h)
    have hy : 0 < a.y.toNat := by have := ha.2.1; omega
    have hn := point_product hp3 ha hx
    change d * a.y.toNat ^ 2 = 4 * t * (t - 1) at hn
    rw [← he] at hn
    have hfac := congrArg (fun z : ℕ => z.factorization q) hn
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (primorial_ne_zero p) hdvd
    have ht0 : 4 * t ≠ 0 := Nat.mul_ne_zero (by decide) (by omega)
    simp only [Nat.factorization_mul hd0 (pow_ne_zero 2 hy.ne'),
      Nat.factorization_mul ht0 (Nat.mul_ne_zero (pow_ne_zero 2 hu.ne') hs.ne'),
      Nat.factorization_mul (pow_ne_zero 2 hu.ne') hs.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hnd, Nat.factorization_eq_zero_of_not_dvd hna,
      Nat.factorization_eq_one_of_squarefree hsf hq hqs] at hfac
    omega

private theorem witness_of_point {p d k : ℕ} {a : Solution₁ (d : ℤ)} (hp : 3 < p)
    (hd : d ∣ primorial p) (ha : IsFundamental a) (hx : a.x.toNat + 1 = 2 * (2 ^ k * p))
    (hle : a.y.toNat.primeFactors.sup id ≤ p) : 2 ^ k * p - 1 ∈ Nat.smoothNumbers p := by
  have hnorm := point_product hp ha hx
  apply Nat.mem_smoothNumbers'.mpr
  intro q hq hqn
  have htotal : q ∣ d * a.y.toNat ^ 2 := hnorm ▸ dvd_mul_of_dvd_right hqn _
  have hqp : q ≤ p := by
    rcases hq.dvd_mul.mp htotal with h | h
    · exact hq.dvd_primorial_iff.mp (h.trans hd)
    · have hm := hq.mem_primeFactors (hq.dvd_of_dvd_pow h) ((by have := ha.2.1; omega : 0 < a.y.toNat)).ne'
      exact (Finset.le_sup (f := id) hm).trans hle
  exact lt_of_le_of_ne hqp (fun h => prime_bound_not_dvd_lower (by omega : 1 < p) (h ▸ hqn))

/-- Each radicand contributes at most one positive fundamental solution. Its x determines k. -/
theorem witness_iff_fundamental {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    2 ^ k * p - 1 ∈ Nat.smoothNumbers p ↔
      ∃ d : ℕ, d ∣ primorial p ∧ ∃ a : Solution₁ (d : ℤ), IsFundamental a ∧
        a.x.toNat + 1 = 2 * (2 ^ k * p) ∧ a.y.toNat.primeFactors.sup id ≤ p := by
  constructor
  · intro hs
    obtain ⟨d, hd, a, ha, hx, hy⟩ := fundamental_of_square_times_smooth (k := k) (u := 1) hp hp3 hs (by simp)
    refine ⟨d, hd, a, ha, hx, Finset.sup_le ?_⟩
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    exact (hy q hprime (Nat.dvd_of_mem_primeFactors hq)).resolve_right hprime.not_dvd_one
  · rintro ⟨d, hd, a, ha, hx, hy⟩
    exact witness_of_point hp3 hd ha hx hy

/-- At a hit, every prime above p dividing the fundamental y occurs at least twice
in the lower neighbor. In particular such an obstruction requires 2^k > p. -/
theorem large_prime_square {p d k q : ℕ} {b : Solution₁ (d : ℤ)} (hp : 3 < p)
    (hb : IsFundamental b) (hx : b.x.toNat + 1 = 2 * (2 ^ k * p))
    (hq : q.Prime) (hpq : p < q) (hqy : q ∣ b.y.toNat) :
    q ^ 2 ∣ 2 ^ k * p - 1 ∧ p < 2 ^ k := by
  let a := 2 ^ k
  have hn := point_product hp hb hx
  have hcop : q.Coprime (4 * (a * p)) := hq.coprime_iff_not_dvd.mpr fun h =>
    hpq.not_ge (prime_le_of_dvd_scale hp hq h)
  have hsq : q ^ 2 ∣ d * b.y.toNat ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqy 2) d
  rw [hn] at hsq
  have hdiv := (hcop.pow_left 2).dvd_of_dvd_mul_left hsq
  refine ⟨hdiv, ?_⟩
  change p < a
  have ht : p ≤ a * p := Nat.le_mul_of_pos_left p (by dsimp [a]; positivity)
  have hle := Nat.le_of_dvd (by omega : 0 < a * p - 1) hdiv
  by_contra! h
  have hsmall := Nat.mul_le_mul_right p h
  have hbig : p ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hpq (by decide)
  have hup : q ^ 2 ≤ p * p := (hle.trans (Nat.sub_le _ _)).trans hsmall
  exact hbig.not_ge (by simpa only [sq] using hup)

private theorem smooth_of_composite_below_twice {p m : ℕ} (hm : 0 < m) (hmp : m < 2 * p)
    (hc : ¬ m.Prime) : m ∈ Nat.smoothNumbers p := by
  apply Nat.mem_smoothNumbers'.mpr
  rintro q hq ⟨b, hb⟩
  by_contra! hpq
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  have hle : 2 * p ≤ m := by
    rw [hb, mul_comm 2 p]
    exact Nat.mul_le_mul hpq hb2
  omega

private theorem four_p_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hfirst : (2 * p - 1).Prime) : 4 * p - 1 = 3 * ((4 * p - 1) / 3) := by
  have hn₁ : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hn₂ : ¬3 ∣ 2 * p - 1 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hfirst).mp h
    omega
  have hrem : p % 3 = 1 := by
    have hlt := Nat.mod_lt p (by decide : 0 < 3)
    by_contra! h
    rcases (show p % 3 = 0 ∨ p % 3 = 2 by omega) with h0 | h2
    · exact hn₁ ⟨p / 3, by omega⟩
    · exact hn₂ ⟨2 * (p / 3) + 1, by omega⟩
  have he : 4 * p - 1 = 3 * (4 * (p / 3) + 1) := by omega
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

/-- Any positive Pell point for each radicand supplies a certified exponent cutoff. -/
theorem exponent_lt_of_pell_bounds {p k B : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hs : 2 ^ k * p - 1 ∈ Nat.smoothNumbers p)
    (bounds : ∀ d, d ∣ primorial p → ¬IsSquare d →
      ∃ x y : ℕ, 0 < y ∧ x ^ 2 = d * y ^ 2 + 1 ∧ x < 2 ^ B) : k < B := by
  obtain ⟨d, hd, a, ha, hx, _⟩ := (witness_iff_fundamental hp hp3).mp hs
  have hns : ¬IsSquare d := by exact_mod_cast ha.d_nonsquare
  obtain ⟨x, y, hy, hxy, hB⟩ := bounds d hd hns
  let b : Solution₁ (d : ℤ) := Solution₁.mk x y (by
    have he : (x : ℤ) ^ 2 = (d : ℤ) * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hxy
    linarith only [he])
  have hxpos : 1 < x := by
    have := Nat.mul_pos (pos_of_nonsquare hns) (pow_pos hy 2)
    nlinarith
  have hax : a.x ≤ (x : ℤ) := ha.x_le_x (a := b) (by change 1 < (x : ℤ); exact_mod_cast hxpos)
  have hlo := Nat.le_mul_of_pos_right (2 ^ k) hp.pos
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  omega

/-- A computable bound makes the existence question decidable for a fixed prime. -/
theorem finite_exponent_test {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let y := fun d : ℕ => if hd : IsSquare d then 0 else Nat.find (exists_pell_y hd)
    let x := fun d => (d * y d ^ 2 + 1).sqrt
    let B := (Nat.primesLE p).powerset.sup (fun s => Nat.log 2 (x (s.prod id)) + 1)
    (∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * p - 1 ∈ Nat.smoothNumbers p) ↔
      ((Finset.Ico 1 B).filter (fun k => 2 ^ k * p - 1 ∈ Nat.smoothNumbers p)).Nonempty := by
  let y := fun d : ℕ => if hd : IsSquare d then 0 else Nat.find (exists_pell_y hd)
  let x := fun d => (d * y d ^ 2 + 1).sqrt
  let B := (Nat.primesLE p).powerset.sup (fun s => Nat.log 2 (x (s.prod id)) + 1)
  change _ ↔ ((Finset.Ico 1 B).filter _).Nonempty
  constructor
  · rintro ⟨k, hk, hs⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk, ?_⟩, hs⟩⟩
    apply exponent_lt_of_pell_bounds hp hp3 hs
    intro d hd hns
    obtain ⟨s, hm, hprod⟩ := subset_product_of_dvd_primorial hd
    have hspec : 0 < y d ∧ x d ^ 2 = d * y d ^ 2 + 1 := by
      simpa only [x, y, dif_neg hns] using Nat.find_spec (exists_pell_y hns)
    refine ⟨x d, y d, hspec.1, hspec.2, ?_⟩
    have hle := Finset.le_sup (f := fun t : Finset ℕ => Nat.log 2 (x (t.prod id)) + 1) hm
    rw [hprod] at hle
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  · rintro ⟨k, hk⟩
    obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hk
    exact ⟨k, (Finset.mem_Ico.mp hr).1, hs⟩

private theorem bounds31_of_points (point : ℕ → ℕ × ℕ)
    (checked : ∀ s ∈ (Nat.primesLE 31).powerset,
      let d := s.prod id
      d = 1 ∨ (let (x, y) := point d
               decide (0 < y ∧ x ^ 2 = d * y ^ 2 + 1 ∧ x < 2 ^ 2250)) = true) :
    ∀ d, d ∣ primorial 31 → ¬IsSquare d →
      ∃ x y : ℕ, 0 < y ∧ x ^ 2 = d * y ^ 2 + 1 ∧ x < 2 ^ 2250 := by
  intro d hd hns
  obtain ⟨s, hm, he⟩ := subset_product_of_dvd_primorial hd
  have hc := checked s hm
  dsimp only at hc
  rw [he] at hc
  rcases hc with hd1 | hv
  · simp [hd1] at hns
  · cases hpair : point d with
    | mk x y => exact ⟨x, y, by simpa only [hpair, decide_eq_true_eq] using hv⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
/-- Continued fractions propose positive points for the 2047 nonsquare radicands at p = 31.
Lean checks the norm and the x bound on each pair. -/
private theorem bounds31 : ∀ d, d ∣ primorial 31 → ¬IsSquare d →
    ∃ x y : ℕ, 0 < y ∧ x ^ 2 = d * y ^ 2 + 1 ∧ x < 2 ^ 2250 := by
  apply bounds31_of_points (fun d =>
    let root := d.sqrt
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
      (fun _ _ _ _ _ _ _ => (0, 0))
      (fun _ next m den a prevX x prevY y =>
        let nextX := a * x + prevX
        let nextY := a * y + prevY
        let nextM := den * a - m
        let nextDen := (d - nextM * nextM) / den
        if nextDen = 1 then
          if nextX * nextX = d * nextY * nextY + 1 then (nextX, nextY)
          else (2 * nextX * nextX + 1, 2 * nextX * nextY)
        else next nextM nextDen ((root + nextM) / nextDen) x nextX y nextY)
      4000 0 1 root 0 1 1 0)
  decide +kernel

private theorem smooth_dvd_primorial_pow {n p B : ℕ}
    (hs : n ∈ Nat.smoothNumbers (p + 1)) (hsize : n < 2 ^ B) :
    n ∣ primorial p ^ B := by
  have hn := (Nat.mem_smoothNumbers.mp hs).1
  apply (Nat.factorization_le_iff_dvd hn (pow_ne_zero _ (primorial_ne_zero _))).mp
  intro q
  by_cases hq : q ∈ n.primeFactors
  · have hprime := Nat.prime_of_mem_primeFactors hq
    have hle := Nat.mem_smoothNumbers'.mp hs q hprime (Nat.dvd_of_mem_primeFactors hq)
    have hbase : 1 ≤ (primorial p).factorization q :=
      (hprime.dvd_iff_one_le_factorization (primorial_ne_zero _)).mp (hprime.dvd_primorial_iff.mpr (by omega))
    have hbound : n.factorization q ≤ B := by
      by_contra! h
      have hc : 2 ^ B ≤ n := calc
        2 ^ B ≤ q ^ B := Nat.pow_le_pow_left hprime.two_le _
        _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hprime.pos h.le
        _ ≤ n := Nat.ordProj_le q hn
      omega
    simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact hbound.trans (Nat.le_mul_of_pos_right B hbase)
  · have hzero : n.factorization q = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hq
    simp [hzero]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem small_cases31 :
    ∀ k ∈ Finset.range 2250, (2 ^ k * 31 - 1) ∣ primorial 30 ^ 2256 →
      k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 8 := by
  decide +kernel

/-- Complete exponent spectrum at the first prime for which neither k = 1 nor k = 2 works. -/
theorem exponents31 {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k * 31 - 1 ∈ Nat.smoothNumbers 31 ↔ k = 3 ∨ k = 4 ∨ k = 8 := by
  constructor
  · intro hs
    have hb := exponent_lt_of_pell_bounds (by decide : Nat.Prime 31) (by decide) hs bounds31
    have hsize : 2 ^ k * 31 - 1 < 2 ^ 2256 := by
      calc
        2 ^ k * 31 - 1 ≤ 2 ^ k * 31 := Nat.sub_le _ _
        _ ≤ 2 ^ 2250 * 2 ^ 5 := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide : 0 < 2) hb.le) (by decide)
        _ = 2 ^ (2250 + 5) := by decide +kernel
        _ < 2 ^ 2256 := by decide +kernel
    have hd := smooth_dvd_primorial_pow (p := 30) hs hsize
    exact (small_cases31 k (Finset.mem_range.mpr hb) hd).resolve_left (by omega)
  · rintro (rfl | rfl | rfl) <;> decide +kernel

/-- For the primes surviving k = 1,2, find a value whose squarefree part is smooth. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 31 < p → (2 * p - 1).Prime → ((4 * p - 1) / 3).Prime →
  ∃ k s u : ℕ, 1 ≤ k ∧ s ∈ Nat.smoothNumbers p ∧ 2 ^ k * p - 1 = s * u ^ 2

/-- At a surviving prime, descend from a large prime square in a Pell candidate
to a candidate whose fundamental y has all prime factors below that prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 31 < p → (2 * p - 1).Prime → ((4 * p - 1) / 3).Prime →
  ∀ d, d ∣ primorial p → ∀ a : Solution₁ (d : ℤ), IsFundamental a →
    ∀ k : ℕ, 1 ≤ k → a.x.toNat + 1 = 2 * (2 ^ k * p) →
    ∀ q : ℕ, q.Prime → p < q → p < 2 ^ k → q ^ 2 ∣ 2 ^ k * p - 1 →
      ∃ e : ℕ, e ∣ primorial p ∧ ∃ b : Solution₁ (e : ℤ), IsFundamental b ∧
        ∃ j : ℕ, 1 ≤ j ∧ b.x.toNat + 1 = 2 * (2 ^ j * p) ∧ b.y.toNat.primeFactors.sup id < q

theorem main : H1 → H2 → type_of% @OMA.S_mo_230473.main := by
  intro h₁ h₂ p hp hp3
  by_cases hfirst : (2 * p - 1).Prime
  · have hthree := four_p_sub_one hp hp3 hfirst
    by_cases hsecond : ((4 * p - 1) / 3).Prime
    · by_cases hp31 : p ≤ 31
      · have hsmall : ∀ n ∈ Finset.range 32, 3 < n → n.Prime → (2 * n - 1).Prime →
            ((4 * n - 1) / 3).Prime → n = 31 := by decide +kernel
        have heq := hsmall p (Finset.mem_range.mpr (by omega)) hp3 hp hfirst hsecond
        subst p
        exact ⟨3, by decide, Nat.mem_smoothNumbers'.mp ((exponents31 (by decide)).mpr (Or.inl rfl))⟩
      have hlarge : 31 < p := by omega
      obtain ⟨k, s, u, hk, hs, hn⟩ := h₁ p hp hlarge hfirst hsecond
      obtain ⟨d, hd, a, ha, hx, _⟩ := fundamental_of_square_times_smooth hp hp3 hs hn
      let feasible := fun m : ℕ => ∃ e : ℕ, e ∣ primorial p ∧ ∃ b : Solution₁ (e : ℤ), IsFundamental b ∧
        ∃ j : ℕ, 1 ≤ j ∧ b.x.toNat + 1 = 2 * (2 ^ j * p) ∧ b.y.toNat.primeFactors.sup id = m
      have hex : ∃ m, feasible m := ⟨_, d, hd, a, ha, k, hk, hx, rfl⟩
      classical
      obtain ⟨e, he, b, hb, j, hj, hbx, hmin⟩ := Nat.find_spec hex
      have hle : b.y.toNat.primeFactors.sup id ≤ p := by
        by_contra! h
        obtain ⟨q, hq, hpq⟩ := Finset.lt_sup_iff.mp h
        have hprime := Nat.prime_of_mem_primeFactors hq
        obtain ⟨hsq, hsize⟩ := large_prime_square hp3 hb hbx hprime hpq (Nat.dvd_of_mem_primeFactors hq)
        obtain ⟨f, hf, c, hc, i, hi, hcx, hlt⟩ :=
          h₂ p hp hlarge hfirst hsecond e he b hb j hj hbx q hprime hpq hsize hsq
        have hnext : feasible (c.y.toNat.primeFactors.sup id) := ⟨f, hf, c, hc, i, hi, hcx, rfl⟩
        have hqle : q ≤ b.y.toNat.primeFactors.sup id := Finset.le_sup (f := id) hq
        have := Nat.find_min' hex hnext
        omega
      exact ⟨j, hj, Nat.mem_smoothNumbers'.mp (witness_of_point hp3 he hb hbx hle)⟩
    · refine ⟨2, by decide, ?_⟩
      have hsm := smooth_of_composite_below_twice (p := p) (m := (4 * p - 1) / 3)
        (by omega) (by omega) hsecond
      intro q hq hdiv
      change q ∣ 4 * p - 1 at hdiv
      rw [hthree] at hdiv
      rcases hq.dvd_mul.mp hdiv with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 3) h
        omega
      · exact Nat.mem_smoothNumbers'.mp hsm q hq h
  · refine ⟨1, by decide, ?_⟩
    simpa only [pow_one] using Nat.mem_smoothNumbers'.mp
      (smooth_of_composite_below_twice (p := p) (by omega) (by omega) hfirst)

end OMA.R_mo_230473_R1
