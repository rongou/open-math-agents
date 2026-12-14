-- Credit: @MBimrose
import OMAReductions.R_oeis_a047802_R1_H2_R1

/-!
# `oeis-a047802` · reduce hypothesis `H3` of `R1.H2.R1`

The merged reduction proves

  `H3 := ∀ x : ℕ, 3570 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 50 * p ≤ 51 * x`

(*some* prime in `(x, 51x/50]`).  This file reduces it to two inputs, one of which is already a
kernel fact in this repository and the other a published theorem:

* `H1` — the finite statement on `5600 ≤ x < 10^13`.  This is **proved, sorry-free, with the kernel
  axioms only** as `A047802H3All.h3_finite_5600_10000000000000` in
  `proofs/oeis-a047802.H3.chain_all.lean` (1080 sparse-chain bands, every witness prime certified by
  `lucas_primality` with a `List Bool` exponent, so no `minFac` walk and no `native_decide`).  It is
  stated here as a hypothesis rather than inlined because the certificate is ~3.4 MB.
* `H2` — the tail `x ≥ 10^13`, which is exactly the published input: Dusart (2010),
  *Estimates of some functions over primes without R.H.*, arXiv:1002.0442, Theorem 1.4, gives for
  `x ≥ 396738` a prime in `(x, x * (1 + 1/(25 (log x)^2))]`, and `1/(25 (log x)^2) ≤ 1/50` for
  `log x ≥ sqrt 2`, i.e. certainly for `x ≥ 10^13`.
* the finite window `3570 ≤ x < 5600` is proved here, in this file, by a 25-band explicit table.

Nothing is computed at runtime and there is no `sorry`: `H3` follows from `H1` and `H2` by the three
range cases.  The only non-kernel input is `H2`, which is literature.
-/

namespace OMA.R_oeis_a047802_R1_H2_R1_H3_R1



namespace PrattCert

/-- The value of a little-endian list of bits. -/
private def bval : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bval bs

/-- Square-and-multiply in `ZMod p`, driven by the bits of the exponent (least significant first).
The recursion is on the list, so the kernel takes `bs.length` steps, not `bval bs` steps. -/
private def goZ {p : ℕ} (a acc : ZMod p) : List Bool → ZMod p
  | [] => acc
  | b :: bs => goZ (a * a) (if b then acc * a else acc) bs

theorem mul_self_pow {p : ℕ} (a : ZMod p) (k : ℕ) : (a * a) ^ k = a ^ (2 * k) := by
  rw [← pow_two, pow_mul]

theorem goZ_pow {p : ℕ} (a acc : ZMod p) (bs : List Bool) :
    goZ a acc bs = acc * a ^ bval bs := by
  induction bs generalizing a acc with
  | nil => simp [goZ, bval]
  | cons b bs ih =>
    rw [goZ, ih, bval]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_self_pow]
      rw [show (0 : ℕ) + 2 * bval bs = 2 * bval bs by omega]
    | true =>
      simp only [↓reduceIte, mul_self_pow]
      rw [pow_add, pow_one, mul_assoc]

/-- The first obligation of a Lucas certificate, `a ^ e = 1`, from a kernel-checked bit-list
computation. -/
theorem pow_eq_one {p e : ℕ} {a : ZMod p} {bs : List Bool} (hb : bval bs = e)
    (hgo : goZ a 1 bs = 1) : a ^ e = 1 := by
  rw [← hb]
  rw [goZ_pow] at hgo
  simpa using hgo

/-- The second obligation of a Lucas certificate, `a ^ e ≠ 1`, from a kernel-checked bit-list
computation. -/
theorem pow_ne_one {p e : ℕ} {a : ZMod p} {bs : List Bool} (hb : bval bs = e)
    (hgo : goZ a 1 bs ≠ 1) : a ^ e ≠ 1 := by
  rw [← hb]
  have hz : goZ a 1 bs = a ^ bval bs := by rw [goZ_pow]; simp
  rwa [hz] at hgo

/-- A prime dividing a product of primes is one of the factors. Together with `pow_ne_one`, this
turns "for every prime `q ∣ p - 1`" into an explicit case analysis. -/
theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, (∀ m ∈ l, m.Prime) → q ∣ l.prod → q ∈ l := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd h (Nat.Prime.not_dvd_one hq)
  | cons m l ih =>
    intro hpr hdvd
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h | h
    · exact List.mem_cons.mpr
        (Or.inl (((hpr m List.mem_cons_self).dvd_iff_eq hq.ne_one).mp h).symm)
    · exact List.mem_cons_of_mem m
        (ih (fun x hx => hpr x (List.mem_cons_of_mem m hx)) h)

end PrattCert

/-- One ratio step: a prime `p` with `50 * p ≤ 51 * lo` witnesses every `x ∈ [lo, p)`. -/
private theorem band {x lo p : ℕ} (hlo : lo ≤ x) (hi : x < p) (hp : p.Prime)
    (hgap : 50 * p ≤ 51 * lo) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ 50 * q ≤ 51 * x :=
  ⟨p, hp, hi, by omega⟩

/-! ## The window `[3570, 5600)`: 25 bands, primes certified below -/

/-- Bits of `3637 - 1`. -/
private def b3637_pm1 : List Bool :=
[
  false, false, true, false, true, true, false, false, false, true, true, true]

private def b3637_d2 : List Bool :=
[
  false, true, false, true, true, false, false, false, true, true, true]

private def b3637_d3 : List Bool :=
[
  false, false, true, true, true, true, false, true, false, false, true]

private def b3637_d101 : List Bool :=
[
  false, false, true, false, false, true]

private theorem prime_3637 : Nat.Prime 3637 := by
  have hfac : 3637 - 1 = (([2, 2, 3, 3, 101] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 3637)
    (PrattCert.pow_eq_one (bs := b3637_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 3, 3, 101] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 3, 3, 101] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b3637_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3637_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3637_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3637_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3637_d101) (by decide) (by decide +kernel)

/-- Bits of `3709 - 1`. -/
private def b3709_pm1 : List Bool :=
[
  false, false, true, true, true, true, true, false, false, true, true, true]

private def b3709_d2 : List Bool :=
[
  false, true, true, true, true, true, false, false, true, true, true]

private def b3709_d3 : List Bool :=
[
  false, false, true, false, true, false, true, true, false, false, true]

private def b3709_d103 : List Bool :=
[
  false, false, true, false, false, true]

private theorem prime_3709 : Nat.Prime 3709 := by
  have hfac : 3709 - 1 = (([2, 2, 3, 3, 103] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 3709)
    (PrattCert.pow_eq_one (bs := b3709_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 3, 3, 103] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 3, 3, 103] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b3709_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3709_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3709_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3709_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3709_d103) (by decide) (by decide +kernel)

/-- Bits of `3779 - 1`. -/
private def b3779_pm1 : List Bool :=
[
  false, true, false, false, false, false, true, true, false, true, true, true]

private def b3779_d2 : List Bool :=
[
  true, false, false, false, false, true, true, false, true, true, true]

private def b3779_d1889 : List Bool :=
[
  false, true]

private theorem prime_3779 : Nat.Prime 3779 := by
  have hfac : 3779 - 1 = (([2, 1889] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 3779)
    (PrattCert.pow_eq_one (bs := b3779_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 1889] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 1889] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b3779_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3779_d1889) (by decide) (by decide +kernel)

/-- Bits of `3853 - 1`. -/
private def b3853_pm1 : List Bool :=
[
  false, false, true, true, false, false, false, false, true, true, true, true]

private def b3853_d2 : List Bool :=
[
  false, true, true, false, false, false, false, true, true, true, true]

private def b3853_d3 : List Bool :=
[
  false, false, true, false, false, false, false, false, true, false, true]

private def b3853_d107 : List Bool :=
[
  false, false, true, false, false, true]

private theorem prime_3853 : Nat.Prime 3853 := by
  have hfac : 3853 - 1 = (([2, 2, 3, 3, 107] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 3853)
    (PrattCert.pow_eq_one (bs := b3853_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 3, 3, 107] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 3, 3, 107] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b3853_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3853_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3853_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3853_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3853_d107) (by decide) (by decide +kernel)

/-- Bits of `3929 - 1`. -/
private def b3929_pm1 : List Bool :=
[
  false, false, false, true, true, false, true, false, true, true, true, true]

private def b3929_d2 : List Bool :=
[
  false, false, true, true, false, true, false, true, true, true, true]

private def b3929_d491 : List Bool :=
[
  false, false, false, true]

private theorem prime_3929 : Nat.Prime 3929 := by
  have hfac : 3929 - 1 = (([2, 2, 2, 491] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (3 : ZMod 3929)
    (PrattCert.pow_eq_one (bs := b3929_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 2, 491] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 2, 491] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b3929_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3929_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3929_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b3929_d491) (by decide) (by decide +kernel)

/-- Bits of `4007 - 1`. -/
private def b4007_pm1 : List Bool :=
[
  false, true, true, false, false, true, false, true, true, true, true, true]

private def b4007_d2 : List Bool :=
[
  true, true, false, false, true, false, true, true, true, true, true]

private def b4007_d2003 : List Bool :=
[
  false, true]

private theorem prime_4007 : Nat.Prime 4007 := by
  have hfac : 4007 - 1 = (([2, 2003] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (5 : ZMod 4007)
    (PrattCert.pow_eq_one (bs := b4007_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2003] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2003] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4007_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4007_d2003) (by decide) (by decide +kernel)

/-- Bits of `4079 - 1`. -/
private def b4079_pm1 : List Bool :=
[
  false, true, true, true, false, true, true, true, true, true, true, true]

private def b4079_d2 : List Bool :=
[
  true, true, true, false, true, true, true, true, true, true, true]

private def b4079_d2039 : List Bool :=
[
  false, true]

private theorem prime_4079 : Nat.Prime 4079 := by
  have hfac : 4079 - 1 = (([2, 2039] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (11 : ZMod 4079)
    (PrattCert.pow_eq_one (bs := b4079_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2039] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2039] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4079_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4079_d2039) (by decide) (by decide +kernel)

/-- Bits of `4159 - 1`. -/
private def b4159_pm1 : List Bool :=
[
  false, true, true, true, true, true, false, false, false, false, false, false, true]

private def b4159_d2 : List Bool :=
[
  true, true, true, true, true, false, false, false, false, false, false, true]

private def b4159_d3 : List Bool :=
[
  false, true, false, true, false, true, true, false, true, false, true]

private def b4159_d7 : List Bool :=
[
  false, true, false, false, true, false, true, false, false, true]

private def b4159_d11 : List Bool :=
[
  false, true, false, true, true, true, true, false, true]

private theorem prime_4159 : Nat.Prime 4159 := by
  have hfac : 4159 - 1 = (([2, 3, 3, 3, 7, 11] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (3 : ZMod 4159)
    (PrattCert.pow_eq_one (bs := b4159_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 3, 3, 3, 7, 11] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 3, 3, 3, 7, 11] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4159_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4159_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4159_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4159_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4159_d7) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4159_d11) (by decide) (by decide +kernel)

/-- Bits of `4241 - 1`. -/
private def b4241_pm1 : List Bool :=
[
  false, false, false, false, true, false, false, true, false, false, false, false, true]

private def b4241_d2 : List Bool :=
[
  false, false, false, true, false, false, true, false, false, false, false, true]

private def b4241_d5 : List Bool :=
[
  false, false, false, false, true, false, true, false, true, true]

private def b4241_d53 : List Bool :=
[
  false, false, false, false, true, false, true]

private theorem prime_4241 : Nat.Prime 4241 := by
  have hfac : 4241 - 1 = (([2, 2, 2, 2, 5, 53] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (3 : ZMod 4241)
    (PrattCert.pow_eq_one (bs := b4241_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 2, 2, 5, 53] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 2, 2, 5, 53] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4241_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4241_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4241_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4241_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4241_d5) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4241_d53) (by decide) (by decide +kernel)

/-- Bits of `4297 - 1`. -/
private def b4297_pm1 : List Bool :=
[
  false, false, false, true, false, false, true, true, false, false, false, false, true]

private def b4297_d2 : List Bool :=
[
  false, false, true, false, false, true, true, false, false, false, false, true]

private def b4297_d3 : List Bool :=
[
  false, false, false, true, true, false, false, true, true, false, true]

private def b4297_d179 : List Bool :=
[
  false, false, false, true, true]

private theorem prime_4297 : Nat.Prime 4297 := by
  have hfac : 4297 - 1 = (([2, 2, 2, 3, 179] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (5 : ZMod 4297)
    (PrattCert.pow_eq_one (bs := b4297_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 2, 3, 179] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 2, 3, 179] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4297_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4297_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4297_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4297_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4297_d179) (by decide) (by decide +kernel)

/-- Bits of `4373 - 1`. -/
private def b4373_pm1 : List Bool :=
[
  false, false, true, false, true, false, false, false, true, false, false, false, true]

private def b4373_d2 : List Bool :=
[
  false, true, false, true, false, false, false, true, false, false, false, true]

private def b4373_d1093 : List Bool :=
[
  false, false, true]

private theorem prime_4373 : Nat.Prime 4373 := by
  have hfac : 4373 - 1 = (([2, 2, 1093] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 4373)
    (PrattCert.pow_eq_one (bs := b4373_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 1093] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 1093] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4373_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4373_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4373_d1093) (by decide) (by decide +kernel)

/-- Bits of `4457 - 1`. -/
private def b4457_pm1 : List Bool :=
[
  false, false, false, true, false, true, true, false, true, false, false, false, true]

private def b4457_d2 : List Bool :=
[
  false, false, true, false, true, true, false, true, false, false, false, true]

private def b4457_d557 : List Bool :=
[
  false, false, false, true]

private theorem prime_4457 : Nat.Prime 4457 := by
  have hfac : 4457 - 1 = (([2, 2, 2, 557] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (3 : ZMod 4457)
    (PrattCert.pow_eq_one (bs := b4457_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 2, 557] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 2, 557] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4457_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4457_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4457_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4457_d557) (by decide) (by decide +kernel)

/-- Bits of `4523 - 1`. -/
private def b4523_pm1 : List Bool :=
[
  false, true, false, true, false, true, false, true, true, false, false, false, true]

private def b4523_d2 : List Bool :=
[
  true, false, true, false, true, false, true, true, false, false, false, true]

private def b4523_d7 : List Bool :=
[
  false, true, true, false, false, false, false, true, false, true]

private def b4523_d17 : List Bool :=
[
  false, true, false, true, false, false, false, false, true]

private def b4523_d19 : List Bool :=
[
  false, true, true, true, false, true, true, true]

private theorem prime_4523 : Nat.Prime 4523 := by
  have hfac : 4523 - 1 = (([2, 7, 17, 19] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (5 : ZMod 4523)
    (PrattCert.pow_eq_one (bs := b4523_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 7, 17, 19] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 7, 17, 19] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4523_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4523_d7) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4523_d17) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4523_d19) (by decide) (by decide +kernel)

/-- Bits of `4603 - 1`. -/
private def b4603_pm1 : List Bool :=
[
  false, true, false, true, true, true, true, true, true, false, false, false, true]

private def b4603_d2 : List Bool :=
[
  true, false, true, true, true, true, true, true, false, false, false, true]

private def b4603_d3 : List Bool :=
[
  false, true, true, true, true, true, true, true, true, false, true]

private def b4603_d13 : List Bool :=
[
  false, true, false, false, false, true, true, false, true]

private def b4603_d59 : List Bool :=
[
  false, true, true, true, false, false, true]

private theorem prime_4603 : Nat.Prime 4603 := by
  have hfac : 4603 - 1 = (([2, 3, 13, 59] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 4603)
    (PrattCert.pow_eq_one (bs := b4603_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 3, 13, 59] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 3, 13, 59] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4603_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4603_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4603_d13) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4603_d59) (by decide) (by decide +kernel)

/-- Bits of `4691 - 1`. -/
private def b4691_pm1 : List Bool :=
[
  false, true, false, false, true, false, true, false, false, true, false, false, true]

private def b4691_d2 : List Bool :=
[
  true, false, false, true, false, true, false, false, true, false, false, true]

private def b4691_d5 : List Bool :=
[
  false, true, false, true, false, true, false, true, true, true]

private def b4691_d7 : List Bool :=
[
  false, true, true, true, true, false, false, true, false, true]

private def b4691_d67 : List Bool :=
[
  false, true, true, false, false, false, true]

private theorem prime_4691 : Nat.Prime 4691 := by
  have hfac : 4691 - 1 = (([2, 5, 7, 67] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 4691)
    (PrattCert.pow_eq_one (bs := b4691_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 5, 7, 67] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 5, 7, 67] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4691_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4691_d5) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4691_d7) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4691_d67) (by decide) (by decide +kernel)

/-- Bits of `4783 - 1`. -/
private def b4783_pm1 : List Bool :=
[
  false, true, true, true, false, true, false, true, false, true, false, false, true]

private def b4783_d2 : List Bool :=
[
  true, true, true, false, true, false, true, false, true, false, false, true]

private def b4783_d3 : List Bool :=
[
  false, true, false, true, true, true, false, false, false, true, true]

private def b4783_d797 : List Bool :=
[
  false, true, true]

private theorem prime_4783 : Nat.Prime 4783 := by
  have hfac : 4783 - 1 = (([2, 3, 797] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (6 : ZMod 4783)
    (PrattCert.pow_eq_one (bs := b4783_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 3, 797] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 3, 797] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4783_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4783_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4783_d797) (by decide) (by decide +kernel)

/-- Bits of `4877 - 1`. -/
private def b4877_pm1 : List Bool :=
[
  false, false, true, true, false, false, false, false, true, true, false, false, true]

private def b4877_d2 : List Bool :=
[
  false, true, true, false, false, false, false, true, true, false, false, true]

private def b4877_d23 : List Bool :=
[
  false, false, true, false, true, false, true, true]

private def b4877_d53 : List Bool :=
[
  false, false, true, true, true, false, true]

private theorem prime_4877 : Nat.Prime 4877 := by
  have hfac : 4877 - 1 = (([2, 2, 23, 53] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 4877)
    (PrattCert.pow_eq_one (bs := b4877_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 23, 53] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 23, 53] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4877_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4877_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4877_d23) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4877_d53) (by decide) (by decide +kernel)

/-- Bits of `4973 - 1`. -/
private def b4973_pm1 : List Bool :=
[
  false, false, true, true, false, true, true, false, true, true, false, false, true]

private def b4973_d2 : List Bool :=
[
  false, true, true, false, true, true, false, true, true, false, false, true]

private def b4973_d11 : List Bool :=
[
  false, false, true, false, false, false, true, true, true]

private def b4973_d113 : List Bool :=
[
  false, false, true, true, false, true]

private theorem prime_4973 : Nat.Prime 4973 := by
  have hfac : 4973 - 1 = (([2, 2, 11, 113] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 4973)
    (PrattCert.pow_eq_one (bs := b4973_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 11, 113] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 11, 113] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b4973_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4973_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4973_d11) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b4973_d113) (by decide) (by decide +kernel)

/-- Bits of `5059 - 1`. -/
private def b5059_pm1 : List Bool :=
[
  false, true, false, false, false, false, true, true, true, true, false, false, true]

private def b5059_d2 : List Bool :=
[
  true, false, false, false, false, true, true, true, true, false, false, true]

private def b5059_d3 : List Bool :=
[
  false, true, true, false, true, false, false, true, false, true, true]

private def b5059_d281 : List Bool :=
[
  false, true, false, false, true]

private theorem prime_5059 : Nat.Prime 5059 := by
  have hfac : 5059 - 1 = (([2, 3, 3, 281] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 5059)
    (PrattCert.pow_eq_one (bs := b5059_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 3, 3, 281] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 3, 3, 281] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b5059_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5059_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5059_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5059_d281) (by decide) (by decide +kernel)

/-- Bits of `5153 - 1`. -/
private def b5153_pm1 : List Bool :=
[
  false, false, false, false, false, true, false, false, false, false, true, false, true]

private def b5153_d2 : List Bool :=
[
  false, false, false, false, true, false, false, false, false, true, false, true]

private def b5153_d7 : List Bool :=
[
  false, false, false, false, false, true, true, true, false, true]

private def b5153_d23 : List Bool :=
[
  false, false, false, false, false, true, true, true]

private theorem prime_5153 : Nat.Prime 5153 := by
  have hfac : 5153 - 1 = (([2, 2, 2, 2, 2, 7, 23] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (5 : ZMod 5153)
    (PrattCert.pow_eq_one (bs := b5153_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 2, 2, 2, 7, 23] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 2, 2, 2, 7, 23] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b5153_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5153_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5153_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5153_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5153_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5153_d7) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5153_d23) (by decide) (by decide +kernel)

/-- Bits of `5237 - 1`. -/
private def b5237_pm1 : List Bool :=
[
  false, false, true, false, true, true, true, false, false, false, true, false, true]

private def b5237_d2 : List Bool :=
[
  false, true, false, true, true, true, false, false, false, true, false, true]

private def b5237_d7 : List Bool :=
[
  false, false, true, true, false, true, true, true, false, true]

private def b5237_d11 : List Bool :=
[
  false, false, true, true, true, false, true, true, true]

private def b5237_d17 : List Bool :=
[
  false, false, true, false, true, true, false, false, true]

private theorem prime_5237 : Nat.Prime 5237 := by
  have hfac : 5237 - 1 = (([2, 2, 7, 11, 17] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (3 : ZMod 5237)
    (PrattCert.pow_eq_one (bs := b5237_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 7, 11, 17] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 7, 11, 17] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b5237_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5237_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5237_d7) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5237_d11) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5237_d17) (by decide) (by decide +kernel)

/-- Bits of `5333 - 1`. -/
private def b5333_pm1 : List Bool :=
[
  false, false, true, false, true, false, true, true, false, false, true, false, true]

private def b5333_d2 : List Bool :=
[
  false, true, false, true, false, true, true, false, false, true, false, true]

private def b5333_d31 : List Bool :=
[
  false, false, true, true, false, true, false, true]

private def b5333_d43 : List Bool :=
[
  false, false, true, true, true, true, true]

private theorem prime_5333 : Nat.Prime 5333 := by
  have hfac : 5333 - 1 = (([2, 2, 31, 43] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (2 : ZMod 5333)
    (PrattCert.pow_eq_one (bs := b5333_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 31, 43] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 31, 43] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b5333_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5333_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5333_d31) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5333_d43) (by decide) (by decide +kernel)

/-- Bits of `5437 - 1`. -/
private def b5437_pm1 : List Bool :=
[
  false, false, true, true, true, true, false, false, true, false, true, false, true]

private def b5437_d2 : List Bool :=
[
  false, true, true, true, true, false, false, true, false, true, false, true]

private def b5437_d3 : List Bool :=
[
  false, false, true, false, true, false, false, false, true, true, true]

private def b5437_d151 : List Bool :=
[
  false, false, true, false, false, true]

private theorem prime_5437 : Nat.Prime 5437 := by
  have hfac : 5437 - 1 = (([2, 2, 3, 3, 151] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (5 : ZMod 5437)
    (PrattCert.pow_eq_one (bs := b5437_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 3, 3, 151] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 3, 3, 151] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b5437_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5437_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5437_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5437_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5437_d151) (by decide) (by decide +kernel)

/-- Bits of `5531 - 1`. -/
private def b5531_pm1 : List Bool :=
[
  false, true, false, true, true, false, false, true, true, false, true, false, true]

private def b5531_d2 : List Bool :=
[
  true, false, true, true, false, false, true, true, false, true, false, true]

private def b5531_d5 : List Bool :=
[
  false, true, false, false, true, false, true, false, false, false, true]

private def b5531_d7 : List Bool :=
[
  false, true, true, false, true, false, false, false, true, true]

private def b5531_d79 : List Bool :=
[
  false, true, true, false, false, false, true]

private theorem prime_5531 : Nat.Prime 5531 := by
  have hfac : 5531 - 1 = (([2, 5, 7, 79] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (10 : ZMod 5531)
    (PrattCert.pow_eq_one (bs := b5531_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 5, 7, 79] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 5, 7, 79] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b5531_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5531_d5) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5531_d7) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5531_d79) (by decide) (by decide +kernel)

/-- Bits of `5641 - 1`. -/
private def b5641_pm1 : List Bool :=
[
  false, false, false, true, false, false, false, false, false, true, true, false, true]

private def b5641_d2 : List Bool :=
[
  false, false, true, false, false, false, false, false, true, true, false, true]

private def b5641_d3 : List Bool :=
[
  false, false, false, true, true, false, true, false, true, true, true]

private def b5641_d5 : List Bool :=
[
  false, false, false, true, false, true, true, false, false, false, true]

private def b5641_d47 : List Bool :=
[
  false, false, false, true, true, true, true]

private theorem prime_5641 : Nat.Prime 5641 := by
  have hfac : 5641 - 1 = (([2, 2, 2, 3, 5, 47] : List ℕ)).prod := by norm_num [List.prod]
  refine lucas_primality _ (14 : ZMod 5641)
    (PrattCert.pow_eq_one (bs := b5641_pm1) (by decide) (by decide +kernel)) ?_
  intro q hq hdvd
  rw [hfac] at hdvd
  have hpl : ∀ m ∈ ([2, 2, 2, 3, 5, 47] : List ℕ), m.Prime := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | exact (by norm_num) | norm_num
  have hmem : q ∈ ([2, 2, 2, 3, 5, 47] : List ℕ) := PrattCert.prime_mem_of_dvd_prod hq _ hpl hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PrattCert.pow_ne_one (bs := b5641_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5641_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5641_d2) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5641_d3) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5641_d5) (by decide) (by decide +kernel)
  · exact PrattCert.pow_ne_one (bs := b5641_d47) (by decide) (by decide +kernel)

private theorem window :
    ∀ x : ℕ, 3570 ≤ x → x < 5600 → ∃ q : ℕ, q.Prime ∧ x < q ∧ 50 * q ≤ 51 * x := by
  intro x h1 h2
  rcases Nat.lt_or_ge x 3637 with h | h
  · exact band (lo := 3570) (p := 3637) (by omega) (by omega) (prime_3637) (by norm_num)
  ·
    rcases Nat.lt_or_ge x 3709 with h | h
    · exact band (lo := 3637) (p := 3709) (by omega) (by omega) (prime_3709) (by norm_num)
    ·
      rcases Nat.lt_or_ge x 3779 with h | h
      · exact band (lo := 3709) (p := 3779) (by omega) (by omega) (prime_3779) (by norm_num)
      ·
        rcases Nat.lt_or_ge x 3853 with h | h
        · exact band (lo := 3779) (p := 3853) (by omega) (by omega) (prime_3853) (by norm_num)
        ·
          rcases Nat.lt_or_ge x 3929 with h | h
          · exact band (lo := 3853) (p := 3929) (by omega) (by omega) (prime_3929) (by norm_num)
          ·
            rcases Nat.lt_or_ge x 4007 with h | h
            · exact band (lo := 3929) (p := 4007) (by omega) (by omega) (prime_4007) (by norm_num)
            ·
              rcases Nat.lt_or_ge x 4079 with h | h
              · exact band (lo := 4007) (p := 4079) (by omega) (by omega) (prime_4079) (by norm_num)
              ·
                rcases Nat.lt_or_ge x 4159 with h | h
                · exact band (lo := 4079) (p := 4159) (by omega) (by omega) (prime_4159) (by norm_num)
                ·
                  rcases Nat.lt_or_ge x 4241 with h | h
                  · exact band (lo := 4159) (p := 4241) (by omega) (by omega) (prime_4241) (by norm_num)
                  ·
                    rcases Nat.lt_or_ge x 4297 with h | h
                    · exact band (lo := 4241) (p := 4297) (by omega) (by omega) (prime_4297) (by norm_num)
                    ·
                      rcases Nat.lt_or_ge x 4373 with h | h
                      · exact band (lo := 4297) (p := 4373) (by omega) (by omega) (prime_4373) (by norm_num)
                      ·
                        rcases Nat.lt_or_ge x 4457 with h | h
                        · exact band (lo := 4373) (p := 4457) (by omega) (by omega) (prime_4457) (by norm_num)
                        ·
                          rcases Nat.lt_or_ge x 4523 with h | h
                          · exact band (lo := 4457) (p := 4523) (by omega) (by omega) (prime_4523) (by norm_num)
                          ·
                            rcases Nat.lt_or_ge x 4603 with h | h
                            · exact band (lo := 4523) (p := 4603) (by omega) (by omega) (prime_4603) (by norm_num)
                            ·
                              rcases Nat.lt_or_ge x 4691 with h | h
                              · exact band (lo := 4603) (p := 4691) (by omega) (by omega) (prime_4691) (by norm_num)
                              ·
                                rcases Nat.lt_or_ge x 4783 with h | h
                                · exact band (lo := 4691) (p := 4783) (by omega) (by omega) (prime_4783) (by norm_num)
                                ·
                                  rcases Nat.lt_or_ge x 4877 with h | h
                                  · exact band (lo := 4783) (p := 4877) (by omega) (by omega) (prime_4877) (by norm_num)
                                  ·
                                    rcases Nat.lt_or_ge x 4973 with h | h
                                    · exact band (lo := 4877) (p := 4973) (by omega) (by omega) (prime_4973) (by norm_num)
                                    ·
                                      rcases Nat.lt_or_ge x 5059 with h | h
                                      · exact band (lo := 4973) (p := 5059) (by omega) (by omega) (prime_5059) (by norm_num)
                                      ·
                                        rcases Nat.lt_or_ge x 5153 with h | h
                                        · exact band (lo := 5059) (p := 5153) (by omega) (by omega) (prime_5153) (by norm_num)
                                        ·
                                          rcases Nat.lt_or_ge x 5237 with h | h
                                          · exact band (lo := 5153) (p := 5237) (by omega) (by omega) (prime_5237) (by norm_num)
                                          ·
                                            rcases Nat.lt_or_ge x 5333 with h | h
                                            · exact band (lo := 5237) (p := 5333) (by omega) (by omega) (prime_5333) (by norm_num)
                                            ·
                                              rcases Nat.lt_or_ge x 5437 with h | h
                                              · exact band (lo := 5333) (p := 5437) (by omega) (by omega) (prime_5437) (by norm_num)
                                              ·
                                                rcases Nat.lt_or_ge x 5531 with h | h
                                                · exact band (lo := 5437) (p := 5531) (by omega) (by omega) (prime_5531) (by norm_num)
                                                ·
                                                  exact band (lo := 5531) (p := 5641) (by omega) (by omega) (prime_5641) (by norm_num)

/-- The finite chain statement on `[5600, 10^13)`: proved in `proofs/oeis-a047802.H3.chain_all.lean`. -/
def H1 : Prop := ∀ x : ℕ, 5600 ≤ x → x < 10000000000000 →
  ∃ p : ℕ, p.Prime ∧ x < p ∧ 50*p ≤ 51*x

/-- The tail `x ≥ 10^13`: Dusart 2010, arXiv:1002.0442, Theorem 1.4 (a prime in
`(x, x*(1 + 1/(25 (log x)^2))] ⊆ (x, 51x/50]` for `x ≥ 396738`). -/
def H2 : Prop := ∀ x : ℕ, 10000000000000 ≤ x →
  ∃ p : ℕ, p.Prime ∧ x < p ∧ 50*p ≤ 51*x

theorem main : H1 → H2 → OMA.R_oeis_a047802_R1_H2_R1.H3 := by
  intro h1 h2 x hx
  rcases Nat.lt_or_ge x 5600 with h | h
  · exact window x (by omega) h
  · rcases Nat.lt_or_ge x 10000000000000 with h' | h'
    · exact h1 x h h'
    · exact h2 x (by omega)

end OMA.R_oeis_a047802_R1_H2_R1_H3_R1
