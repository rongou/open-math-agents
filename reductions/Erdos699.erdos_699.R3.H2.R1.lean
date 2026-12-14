import OMAReductions.R_Erdos699_erdos_699_R3

-- Reduction Erdos699.erdos_699.R3.H2.R1 of step Erdos699.erdos_699.R3.H2
-- Credit: @goldjoshua81-dev

/-!
# Erdős 699: the band `j ≤ i · max(6, log² i)`, conditional on Dusart 2010

The step R3.H2 asks, for `1 ≤ i` and `4 i < j ≤ n / 2`, for a prime `p ≥ i` dividing
`gcd(C(n, i), C(n, j))`. We prove it whenever `j ≤ i · max(6, log² i)`,
from two published results of P. Dusart, *Estimates of some functions over primes without
R.H.* (2010), arXiv:1002.0442, which are not in Mathlib and so stay explicit hypotheses:
* `H1`: Proposition 6.8: for real `x ≥ 396738` there is a prime in `(x, x (1 + 1/(25 log² x))]`;
* `H2`: Theorem 6.9, bound (6.5): `π(x) ≤ x / log x · (1 + 1.2762 / log x)` for `x > 1`.
`H3` is finite and decidable: a prime in every window `(x, x + 112]` with `2 ≤ x < 396738`,
and the band itself for `i ≤ 111` (a sieve certificate, `n ≤ 41093`). `H4` is what remains:
`j > i · max(6, log² i)`.

For `i ≥ 112` suppose no prime `p ≥ i` divides `g = gcd(C(n, i), C(n, j))`. The counting lemma
(after R1.H2.R1, credit @rickmanelius) gives `n ^ (i - π'(i)) ≤ j ^ i`, and `H2` turns this into
`n - i < 25 i log² i`. So the window `(n - i, n]` has length at least `(n - i) / (25 log²(n - i))`
and contains a prime, by `H1` above 396738 or by the 112-gap chain below. A prime `p` in
`(n - i, n]` with `p ≥ i` divides both binomials (`no_prime_window`), a contradiction.

Core helper lemmas adapted from the Erdős 699 R1 reduction (credit @marcusbuffett; ported from
Paul Lee's Paulee314/erdos699-lean, Apache-2.0).
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1

/-- Dusart 2010, Proposition 6.8 (arXiv:1002.0442). -/
def H1 : Prop := ∀ x : ℝ, 396738 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))

/-- Dusart 2010, Theorem 6.9, bound (6.5) (arXiv:1002.0442). -/
def H2 : Prop := ∀ x : ℝ, 1 < x →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / Real.log x * (1 + 1.2762 / Real.log x)

/-- Finite: 112-gap prime chain below 396738, and the band for `i ≤ 111`. -/
def H3 : Prop := (∀ x : ℕ, 2 ≤ x → x < 396738 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 112) ∧
    ∀ n i j : ℕ, 1 ≤ i → i ≤ 111 → i < j → j ≤ n / 2 → (j : ℝ) ≤ i * max 6 (Real.log i ^ 2) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- What is left of the step: `j > i · max(6, log² i)`. -/
def H4 : Prop := ∀ n i j : ℕ, 1 ≤ i → 4 * i < j → j ≤ n / 2 →
    (i : ℝ) * max 6 (Real.log i ^ 2) < j →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

open Real Finset

private theorem descFactorial_mul_pow_le {j n : ℕ} (hjn : j ≤ n) :
    ∀ i : ℕ, j.descFactorial i * n ^ i ≤ n.descFactorial i * j ^ i
  | 0 => by simp
  | i + 1 => by
    have ih := descFactorial_mul_pow_le hjn i
    have key : (j - i) * n ≤ (n - i) * j := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n j]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hjn) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (j - i) * j.descFactorial i * (n ^ i * n)
        = ((j - i) * n) * (j.descFactorial i * n ^ i) := by ring
      _ ≤ ((n - i) * j) * (n.descFactorial i * j ^ i) := Nat.mul_le_mul key ih
      _ = (n - i) * n.descFactorial i * (j ^ i * j) := by ring

private theorem choose_mul_pow_le {i j n : ℕ} (hjn : j ≤ n) :
    j.choose i * n ^ i ≤ n.choose i * j ^ i := by
  have h := descFactorial_mul_pow_le hjn i
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_assoc, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos i)

private theorem choose_dvd_gcd_mul {n i j : ℕ} (hij : i ≤ j) :
    n.choose i ∣ Nat.gcd (n.choose i) (n.choose j) * j.choose i := by
  rw [← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (Nat.dvd_mul_right _ _) ?_
  rw [Nat.choose_mul (n := n) hij]
  exact Nat.dvd_mul_right _ _

private theorem le_pow_card_of_dvd_choose {g n i : ℕ} (hn : n ≠ 0) (hg : g ≠ 0) (hin : i ≤ n)
    (hdvd : g ∣ n.choose i) : g ≤ n ^ g.primeFactors.card := by
  have hc : n.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  calc g = g.factorization.prod (fun p k => p ^ k) := (Nat.prod_factorization_pow_eq_self hg).symm
    _ = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ ≤ ∏ _p ∈ g.primeFactors, n := by
        refine Finset.prod_le_prod (by intros; exact Nat.zero_le _) (fun p hp => ?_)
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        calc p ^ g.factorization p ≤ p ^ (n.choose i).factorization p :=
              Nat.pow_le_pow_right hp'.pos ((Nat.factorization_le_iff_dvd hg hc).2 hdvd p)
          _ ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp'.pos Nat.factorization_choose_le_log
          _ ≤ n := Nat.pow_log_le_self p hn
    _ = n ^ g.primeFactors.card := Finset.prod_const n

/-- Counting lemma (MaxDKaos): in a counterexample, `n^i ≤ n^π'(i) · j^i`. -/
theorem counting {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hbad : ¬ (∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j))) :
    n ^ i ≤ n ^ Nat.primeCounting' i * j ^ i := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := le_trans hij.le hjn'
  have hn0 : n ≠ 0 := by omega
  set g := Nat.gcd (n.choose i) (n.choose j) with hgdef
  have hci : 0 < n.choose i := Nat.choose_pos hin
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hci).ne'
  have hgd : g ∣ n.choose i := Nat.gcd_dvd_left _ _
  have hcard : g.primeFactors.card ≤ Nat.primeCounting' i := by
    rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ g := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_filter, mem_range]
    refine ⟨?_, hpp⟩
    by_contra hge
    exact hbad ⟨p, hpp, by omega, hpd⟩
  have hg_le : g ≤ n ^ Nat.primeCounting' i :=
    le_trans (le_pow_card_of_dvd_choose hn0 hg0 hin hgd)
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn0) hcard)
  have h1 : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hg0) (Nat.choose_pos hij.le))
      (choose_dvd_gcd_mul hij.le)
  have h2 := choose_mul_pow_le (i := i) hjn'
  have hcj : 0 < j.choose i := Nat.choose_pos hij.le
  have h3 : j.choose i * n ^ i ≤ j.choose i * (n ^ Nat.primeCounting' i * j ^ i) := by
    calc j.choose i * n ^ i ≤ n.choose i * j ^ i := h2
      _ ≤ (g * j.choose i) * j ^ i := Nat.mul_le_mul_right _ h1
      _ ≤ (n ^ Nat.primeCounting' i * j.choose i) * j ^ i :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg_le)
      _ = j.choose i * (n ^ Nat.primeCounting' i * j ^ i) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hcj

/-- Prime-free window: in a counterexample, no prime lies in `(n − i, n]`. -/
theorem no_prime_window {n i j : ℕ} (hij : i < j) (hjn : j ≤ n / 2) (hbad : ¬ (∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)))
    {p : ℕ} (hp : p.Prime) (hlo : n - i < p) (hhi : p ≤ n) : False := by
  have h2j : 2 * j ≤ n := by omega
  have hjp : j < p := by omega
  have hdi : p ∣ n.choose i := hp.dvd_choose (by omega) (by omega) hhi
  have hdj : p ∣ n.choose j := hp.dvd_choose hjp (by omega) hhi
  exact hbad ⟨p, hp, by omega, Nat.dvd_gcd hdi hdj⟩

theorem primeCounting'_le (i : ℕ) : Nat.primeCounting' i ≤ i := by
  rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
  exact le_trans (Finset.card_filter_le _ _) (by simp)


/-! ## Analytic part (i ≥ 112), from Dusart Thm 6.9 (6.5) and Prop 6.8. -/


theorem log_112 : (4.7134 : ℝ) ≤ Real.log 112 := by
  have hn : (2:ℕ) ^ 34 ≤ 112 ^ 5 := by norm_num
  have h := Real.log_le_log (by norm_num) (show (2:ℝ) ^ 34 ≤ 112 ^ 5 by exact_mod_cast hn)
  rw [Real.log_pow, Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h; linarith

theorem log_25 : (3.1884 : ℝ) ≤ Real.log 25 ∧ Real.log 25 ≤ 3.2232 := by
  have hn1 : (2:ℕ) ^ 46 ≤ 25 ^ 10 := by norm_num
  have hn2 : (25:ℕ) ^ 20 ≤ 2 ^ 93 := by norm_num
  have h1 := Real.log_le_log (by norm_num) (show (2:ℝ) ^ 46 ≤ 25 ^ 10 by exact_mod_cast hn1)
  have h2 := Real.log_le_log (by norm_num) (show (25:ℝ) ^ 20 ≤ 2 ^ 93 by exact_mod_cast hn2)
  rw [Real.log_pow, Real.log_pow] at h1 h2
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  push_cast at h1 h2
  constructor <;> linarith

theorem two_log_le {L : ℝ} (hL : 0 < L) : 2 * Real.log L ≤ 0.7358 * L := by
  have he := Real.exp_one_gt_d9
  have hep : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (show 0 < L / Real.exp 1 by positivity)
  rw [Real.log_div hL.ne' hep.ne', Real.log_exp] at h
  have : L / Real.exp 1 ≤ 0.3679 * L := by
    rw [div_le_iff₀ hep]; nlinarith
  linarith

/-- The cap claim: `π'(i) · ln(25 i ln²i) < i · ln 25` for `i ≥ 112`. -/
theorem claim (hP : H2) {i : ℕ} (hi : 112 ≤ i) :
    (Nat.primeCounting' i : ℝ) * Real.log (25 * i * Real.log i ^ 2) < i * Real.log 25 := by
  have hI : (112 : ℝ) ≤ i := by exact_mod_cast hi
  have hI0 : (0 : ℝ) < i := by linarith
  set L := Real.log i with hLdef
  have hL : 4.7134 ≤ L := le_trans log_112 (Real.log_le_log (by norm_num) hI)
  have hL0 : 0 < L := by linarith
  obtain ⟨h25a, h25b⟩ := log_25
  have hX : Real.log (25 * i * L ^ 2) = Real.log 25 + L + 2 * Real.log L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hI0.ne',
      Real.log_pow]; push_cast; ring
  have hlogL := two_log_le hL0
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hXpos : 0 < Real.log 25 + L + 2 * Real.log L := by linarith
  -- π'(i) ≤ π(i) ≤ M(i)
  have hq1 : (Nat.primeCounting' i : ℝ) ≤ Nat.primeCounting i := by
    exact_mod_cast Nat.monotone_primeCounting' (Nat.le_succ i)
  have hq2 : (Nat.primeCounting i : ℝ) ≤ i / L * (1 + 1.2762 / L) := by
    have := hP (i : ℝ) (by linarith)
    rwa [Nat.floor_natCast] at this
  have hF : 1.2762 / L ≤ 0.27077 := by rw [div_le_iff₀ hL0]; nlinarith
  have hG : Real.log 25 / L ≤ 0.68384 := by rw [div_le_iff₀ hL0]; nlinarith
  have hG2 : 2 * Real.log L / L ≤ 0.7358 := by rw [div_le_iff₀ hL0]; linarith
  have hF0 : 0 ≤ 1.2762 / L := by positivity
  have hprod : (1 + 1.2762 / L) * ((Real.log 25 + L + 2 * Real.log L) / L) ≤ 3.075 := by
    have e : (Real.log 25 + L + 2 * Real.log L) / L = Real.log 25 / L + 1 + 2 * Real.log L / L := by
      field_simp
    rw [e]
    have g0 : 0 ≤ Real.log 25 / L + 1 + 2 * Real.log L / L := by positivity
    nlinarith
  rw [hX]
  calc (Nat.primeCounting' i : ℝ) * (Real.log 25 + L + 2 * Real.log L)
      ≤ (i / L * (1 + 1.2762 / L)) * (Real.log 25 + L + 2 * Real.log L) :=
        mul_le_mul_of_nonneg_right (hq1.trans hq2) hXpos.le
    _ = i * ((1 + 1.2762 / L) * ((Real.log 25 + L + 2 * Real.log L) / L)) := by field_simp
    _ ≤ i * 3.075 := mul_le_mul_of_nonneg_left hprod hI0.le
    _ < i * Real.log 25 := by nlinarith

/-- Cap: a counterexample with `i ≥ 112`, `j ≤ i ln² i` has `n < 25 i ln² i`. -/
theorem capL (hP : H2) {n i j : ℕ} (hi : 112 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hj : (j : ℝ) ≤ i * Real.log i ^ 2) (hbad : ¬ (∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j))) :
    (n : ℝ) < 25 * i * Real.log i ^ 2 := by
  by_contra hge
  push Not at hge
  set q := Nat.primeCounting' i
  have hq : q ≤ i := primeCounting'_le i
  have hc := counting (by omega) hij hjn hbad
  have hn0 : 0 < n := by omega
  have hI0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  set L := Real.log i
  have hL : 4.7134 ≤ L := le_trans log_112 (Real.log_le_log (by norm_num) (by exact_mod_cast hi))
  set X : ℝ := 25 * i * L ^ 2 with hXdef
  have hX0 : 0 < X := by positivity
  -- real form: n^(i-q) ≤ j^i
  have h1 : n ^ q * n ^ (i - q) ≤ n ^ q * j ^ i := by
    rw [← pow_add, Nat.add_sub_cancel' hq]; exact hc
  have h2 : n ^ (i - q) ≤ j ^ i := Nat.le_of_mul_le_mul_left h1 (pow_pos hn0 q)
  have h2r : (n : ℝ) ^ (i - q) ≤ (j : ℝ) ^ i := by exact_mod_cast h2
  have h3 : X ^ (i - q) ≤ (n : ℝ) ^ (i - q) := pow_le_pow_left₀ hX0.le hge _
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have h4 : (j : ℝ) ^ i ≤ (i * L ^ 2) ^ i := pow_le_pow_left₀ hj0 hj _
  have h5 : X ^ (i - q) ≤ (i * L ^ 2) ^ i := h3.trans (h2r.trans h4)
  have hiL : (0 : ℝ) < i * L ^ 2 := by positivity
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at h6
  have hXlog : Real.log X = Real.log 25 + Real.log (i * L ^ 2) := by
    rw [hXdef, mul_assoc, Real.log_mul (by norm_num) hiL.ne']
  have hcast : ((i - q : ℕ) : ℝ) = (i : ℝ) - q := by push_cast [hq]; ring
  rw [hcast, hXlog] at h6
  have hcl := claim hP hi
  rw [show (25 : ℝ) * i * Real.log i ^ 2 = X by rfl, hXlog] at hcl
  have hq0 : (0 : ℝ) ≤ q := by positivity
  nlinarith

theorem div_logsq_mono {x y : ℝ} (hx : Real.exp 2 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ^ 2 ≤ y / Real.log y ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hy0 : 0 < y := by linarith
  have hlx : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hly : 2 ≤ Real.log y := le_trans hlx (Real.log_le_log hx0 hxy)
  have A2 : Real.log y / √y ≤ Real.log x / √x :=
    Real.log_div_sqrt_antitoneOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (hx.trans hxy)) hxy
  have p : 0 ≤ Real.log y / √y := by positivity
  have sq := pow_le_pow_left₀ p A2 2
  rw [div_pow, div_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le] at sq
  have p2 : 0 < Real.log y ^ 2 / y := by positivity
  have := one_div_le_one_div_of_le p2 sq
  simpa [one_div_div] using this

theorem large_caseL (hD : H1) (hP : H2)
    (hC : ∀ x : ℕ, 2 ≤ x → x < 396738 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 112)
    {n i j : ℕ} (hi : 112 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hj : (j : ℝ) ≤ i * Real.log i ^ 2) : (∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) := by
  by_contra hbad
  have hcap := capL hP hi hij hjn hj hbad
  set x := n - i with hx
  have hx2 : 2 ≤ x := by omega
  have hxn : x + i = n := by omega
  rcases lt_or_ge x 396738 with hsmall | hbig
  · obtain ⟨p, hp, hxp, hpx⟩ := hC x hx2 hsmall
    exact no_prime_window hij hjn hbad hp hxp (by omega)
  · obtain ⟨p, hp, hxp, hpx⟩ := hD (x : ℝ) (by exact_mod_cast hbig)
    have hxr : (396738 : ℝ) ≤ x := by exact_mod_cast hbig
    have hI0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    set L := Real.log i
    have hL : 4.7134 ≤ L := le_trans log_112 (Real.log_le_log (by norm_num) (by exact_mod_cast hi))
    set X : ℝ := 25 * i * L ^ 2 with hXdef
    have hxnr : (x : ℝ) + i = n := by exact_mod_cast hxn
    have hxX : (x : ℝ) ≤ X := by linarith
    have he2 : Real.exp 2 ≤ (x : ℝ) := by
      have : Real.exp 2 < 8 := by
        have h1 := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      linarith
    have hmono := div_logsq_mono he2 hxX
    -- log X > L
    have hlX : L < Real.log X := by
      apply Real.log_lt_log (by positivity)
      have : (1 : ℝ) < 25 * L ^ 2 := by nlinarith
      calc (i : ℝ) = i * 1 := by ring
        _ < i * (25 * L ^ 2) := mul_lt_mul_of_pos_left this hI0
        _ = X := by rw [hXdef]; ring
    have hL0 : 0 < L := by linarith
    have hlXp : 0 < Real.log X := by linarith
    have hX25 : X / Real.log X ^ 2 < 25 * i := by
      rw [div_lt_iff₀ (pow_pos hlXp 2)]
      have : L ^ 2 < Real.log X ^ 2 := by nlinarith
      rw [hXdef]; nlinarith
    have hlx0 : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hb : (x : ℝ) * (1 / (25 * Real.log x ^ 2)) < i := by
      have : (x : ℝ) / Real.log x ^ 2 < 25 * i := lt_of_le_of_lt hmono hX25
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at this
      nlinarith
    have hpn : (p : ℝ) < n := by nlinarith
    have hpn' : p ≤ n := by exact_mod_cast hpn.le
    exact no_prime_window hij hjn hbad hp (by exact_mod_cast hxp) hpn'

/-- The band `j ≤ i · max(6, log² i)` in gcd form, from `H1`, `H2`, `H3`. -/
theorem band (hD : H1) (hP : H2) (hS : H3) :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → (j : ℝ) ≤ i * max 6 (Real.log i ^ 2) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  intro n i j hi hij hjn hj
  rcases lt_or_ge i 112 with h | h
  · exact hS.2 n i j hi (by omega) hij hjn hj
  · have hL : 4.7134 ≤ Real.log i :=
      le_trans log_112 (Real.log_le_log (by norm_num) (by exact_mod_cast h))
    have h6 : (6 : ℝ) ≤ Real.log i ^ 2 := by nlinarith
    rw [max_eq_right h6] at hj
    exact large_caseL hD hP hS.1 h hij hjn hj

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos699_erdos_699_R3.H2 := by
  intro h1 h2 h3 h4 n i j hi hij hjn
  by_cases hb : (j : ℝ) ≤ i * max 6 (Real.log i ^ 2)
  · exact band h1 h2 h3 n i j hi (by omega) hjn hb
  · exact h4 n i j hi hij hjn (not_le.mp hb)

end OMA.R_Erdos699_erdos_699_R3_H2_R1
