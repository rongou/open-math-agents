import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1

-- Reduction Erdos393.erdos_393.variants.infinitely_often_one.R1.H2.R2 of step Erdos393.erdos_393.variants.infinitely_often_one.R1.H2
-- Credit: @Eloitor

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2

/-
For a prime p = n + d + 1, use Wilson reflection to express the square
test for 4 n! + 1 in terms of d alone, apart from the modulus p.

The first question concerns survival through a finite sieve. The second
is a uniform bound on the first negative value of a Jacobi character.
The latter involves no factorials. We prove unconditionally that the
sieve is exact through (4 n! + 1) / (2 n + 1).
-/

/-- Arbitrarily large indices survive the prime tests through the cubic cutoff. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∀ d : ℕ, (n + d + 1).Prime → n + d + 1 ≤ n ^ 3 →
    jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) ≠ -1

/-- A short negative value for characters having one in the indicated range. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m % 8 = 1 → m ≤ n ^ (n + 1) →
    (∃ t : ℕ, (2 * n + 1) * t ≤ m ∧ jacobiSym t m = -1) →
    ∃ a : ℕ, a ≤ n ^ 3 ∧ jacobiSym a m = -1

-- Wilson reflection adapted to the coefficient four.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a005563.R2.lean#L45-L73 (via LTS Wiki)
theorem wilson_square_iff {k p d : ℕ} (hp : p.Prime)
    (hoff : k + d + 1 = p) :
    IsSquare (4 * (k.factorial : ZMod p) + 1) ↔
      IsSquare ((d.factorial : ZMod p) * (d.factorial + 4 * (-1) ^ (d + 1))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hf := Nat.factorial_mul_descFactorial (n := p - 1) (k := d) (by omega)
  rw [show p - 1 - d = k by omega] at hf
  have hw : (k.factorial : ZMod p) * ((-1) ^ d * d.factorial) = -1 := by
    simpa [Nat.cast_mul, ZMod.cast_descFactorial (show d ≤ p by omega), ZMod.wilsons_lemma p]
      using congrArg (fun a : ℕ => (a : ZMod p)) hf
  have hsign : ((-1 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hkd : (k.factorial : ZMod p) * d.factorial = (-1) ^ (d + 1) := calc
    _ = k.factorial * d.factorial * ((-1 : ZMod p) ^ d) ^ 2 := by rw [hsign, mul_one]
    _ = k.factorial * ((-1) ^ d * d.factorial) * (-1) ^ d := by ring
    _ = _ := by rw [hw, pow_succ]; ring
  have hdn : (d.factorial : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at hw
  rw [show (d.factorial : ZMod p) * (d.factorial + 4 * (-1) ^ (d + 1)) =
    (d.factorial : ZMod p) ^ 2 * (4 * k.factorial + 1) by rw [← hkd]; ring]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(d.factorial : ZMod p) * y, by rw [hy]; ring⟩
  · rintro ⟨y, hy⟩
    refine ⟨y / d.factorial, ?_⟩
    field_simp
    linear_combination hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a151819.R1.H1.R1.lean#L234-L236 (via LTS Wiki)
private theorem jacobi_congr_nat {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym (a : ℤ) n = jacobiSym (b : ℤ) n :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a151819.R1.H1.R1.lean#L238-L283 (via LTS Wiki)
theorem odd_character_witness {m : ℕ} (hm : Odd m) (hs : ¬ IsSquare m) :
    ∃ q : ℕ, Odd q ∧ q < 2*m ∧ jacobiSym (q:ℤ) m = -1 := by
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have hex : ∃ p ∈ m.primeFactors, Odd (m.factorization p) := by
    by_contra! hf
    apply hs
    have hh := Nat.prod_factorization_pow_eq_self hm0
    rw [← hh]
    apply Finset.isSquare_prod
    intro p hp
    have he : Even (m.factorization p) := by
      exact Nat.not_odd_iff_even.mp (hf p hp)
    obtain ⟨k, hk⟩ := he
    exact ⟨p ^ k, by simp only [hk, pow_add]⟩
  obtain ⟨p, hpf, he⟩ := hex
  have hp := Nat.prime_of_mem_primeFactors hpf
  have hp2 : p ≠ 2 := by
    intro h
    have hd := Nat.dvd_of_mem_primeFactors hpf
    rw [h] at hd
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  let u := m / p ^ m.factorization p
  have hu : u ≠ 0 := (Nat.ordCompl_pos p hm0).ne'
  have hcop : p.Coprime u := Nat.coprime_ordCompl hp hm0
  obtain ⟨z, hz, hz1⟩ := Nat.chineseRemainder hcop a.val 1
  have hza : jacobiSym (z : ℤ) p = -1 := by
    rw [jacobi_congr_nat hz]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using ha
  have hzu : jacobiSym (z : ℤ) u = 1 := by
    rw [jacobi_congr_nat hz1]
    simp [jacobiSym.one_left]
  have hzm : jacobiSym (z : ℤ) m = -1 := by
    have heq : p ^ m.factorization p * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
    conv_lhs => arg 2; rw [← heq]
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hu,
      jacobiSym.pow_right, hza, hzu, he.neg_one_pow, mul_one]
  let r := z % m
  have hr : r < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  have hzr : jacobiSym (r : ℤ) m = -1 := (jacobi_congr_nat (Nat.mod_modEq z m)).trans hzm
  by_cases ho : Odd r
  · exact ⟨r, ho, by omega, hzr⟩
  · exact ⟨r + m, (Nat.not_odd_iff_even.mp ho).add_odd hm, by omega,
      (jacobi_congr_nat Nat.add_modEq_right).trans hzr⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a151819.R1.H1.R1.lean#L290-L318 (via LTS Wiki)
theorem least_character_witness {m : ℕ} (hm : m % 8 = 1) (hm1 : 1 < m)
    (hw : ∃ t : ℕ, jacobiSym (t:ℤ) m = -1) :
    ∃ x : ℕ, x < m ∧ Odd x ∧ jacobiSym (x:ℤ) m = -1 ∧
      ∀ a : ℕ, a < x → jacobiSym (a:ℤ) m ≠ -1 := by
  classical
  let x := Nat.find hw
  have hx : jacobiSym (x:ℤ) m = -1 := Nat.find_spec hw
  have hmin (a : ℕ) (ha : a < x) : jacobiSym (a:ℤ) m ≠ -1 := Nat.find_min hw ha
  have hxpos : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega, Nat.cast_zero, jacobiSym.zero_left hm1] at hx
    norm_num at hx
  have hsmall : x < m := by
    by_contra! h
    apply hmin (x%m) ((Nat.mod_lt _ (show 0 < m by omega)).trans_le h)
    rw [Int.natCast_mod, ← jacobiSym.mod_left, hx]
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have htwo : jacobiSym 2 m = 1 := by
    rw [jacobiSym.at_two hmodd, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hm, show m % 2 = 1 by omega]
  have hxodd : Odd x := by
    rw [Nat.odd_iff]
    by_contra! h
    have hx2 : x=2*(x/2) := by omega
    have he : jacobiSym ((x/2:ℕ):ℤ) m = -1 := by
      conv at hx => lhs; rw [hx2, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, htwo, one_mul]
      exact hx
    exact hmin _ (by omega : x/2<x) he
  exact ⟨x,hsmall,hxodd,hx,hmin⟩

theorem offset_mod_eight {n : ℕ} (hn : 2 ≤ n) : (4 * n.factorial + 1) % 8 = 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by decide : 0 < 2) hn
  omega

/-- All moduli up to the factorial index give residue one. -/
theorem small_symbol {a n : ℕ} (ha : 0 < a) (han : a ≤ n) :
    jacobiSym ((4 * n.factorial + 1 : ℕ) : ℤ) a = 1 := by
  have hd : a ∣ 4 * n.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial ha han) 4
  have h : 4 * n.factorial + 1 ≡ 1 [MOD a] := by
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
  simpa using jacobi_congr_nat h

/-- Round m / x to the nearest even integer, so its half lies within
the factorial index. A tie is impossible since x does not divide m.
This doubles the range of multipliers available in the remainder argument. -/
theorem even_multiplier_bound {n x : ℕ} (hn : 2 ≤ n)
    (hxlt : x < 4 * n.factorial + 1) (hodd : Odd x)
    (hx : jacobiSym x (4 * n.factorial + 1) = -1)
    (hmin : ∀ a : ℕ, a < x → jacobiSym a (4 * n.factorial + 1) ≠ -1) :
    (2 * n + 1) * x ≤ 4 * n.factorial + 1 := by
  let m := 4 * n.factorial + 1
  have hm8 : m % 8 = 1 := offset_mod_eight hn
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  have hrev : jacobiSym (m : ℤ) x = -1 :=
    (jacobiSym.quadratic_reciprocity_one_mod_four (show m % 4 = 1 by omega) hodd).trans hx
  have hp := hodd.pos
  have hnx : n < x := by
    by_contra! h
    rw [show jacobiSym (m : ℤ) x = 1 from small_symbol hp h] at hrev
    contradiction
  have hr : 0 < m % x := by
    by_contra! h
    rw [jacobiSym.mod_left, ← Int.natCast_mod, show m % x = 0 by omega,
      Nat.cast_zero, jacobiSym.zero_left (by omega)] at hrev
    contradiction
  change x < m at hxlt
  change (2 * n + 1) * x ≤ m
  by_contra! h
  let q := m / x
  let t := (q + 1) / 2
  have hq : q < 2 * n + 1 := (Nat.div_lt_iff_lt_mul hp).mpr h
  have hqpos : 0 < q := Nat.div_pos hxlt.le hp
  have ht : 0 < t ∧ t ≤ n := by dsimp [t]; omega
  have hcop : t.Coprime m :=
    Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial ht.1 ht.2) 4)
      (Nat.coprime_self_add_right.mpr (by simp))
  have htone : jacobiSym (t : ℤ) m = 1 :=
    (jacobiSym.eq_one_or_neg_one (show (t : ℤ).gcd (m : ℤ) = 1 from hcop)).resolve_right
      (hmin t (by omega))
  have htwo : jacobiSym 2 m = 1 := by
    rw [jacobiSym.at_two hm, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hm8, show m % 2 = 1 by omega]
  let r : ℤ := ↑(2 * t * x : ℕ) - ↑m
  have hsmall : r.natAbs < x := by
    have hdiv : m % x + x * q = m := Nat.mod_add_div m x
    have hmod := Nat.mod_lt m hp
    have hc : 2 * t = q ∨ 2 * t = q + 1 := by dsimp [t]; omega
    dsimp only [r]
    rcases hc with he | he <;> rw [he, mul_comm _ x]
    · omega
    · rw [mul_add, mul_one]
      omega
  have hneg : jacobiSym r m = -1 := by
    dsimp only [r]
    rw [jacobiSym.mod_left, Int.sub_emod_right, ← jacobiSym.mod_left,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
      jacobiSym.mul_left, htwo, htone, one_mul, one_mul]
    exact hx
  apply hmin _ hsmall
  rw [Int.natCast_natAbs]
  rcases le_total 0 r with h0 | h0
  · rwa [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, jacobiSym.neg _ hm, ZMod.χ₄_nat_one_mod_four (by omega),
      one_mul, hneg]

/-- For any cutoff, a negative character value produces a failing prime
test at or below the cutoff. -/
theorem failed_test {n a : ℕ} (hn : 2 ≤ n)
    (ha : jacobiSym a (4 * n.factorial + 1) = -1) :
    ∃ d : ℕ, (n + d + 1).Prime ∧ n + d + 1 ≤ a ∧
      jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) = -1 := by
  let m := 4 * n.factorial + 1
  have hm8 : m % 8 = 1 := offset_mod_eight hn
  have hm1 : 1 < m := by dsimp [m]; have := n.factorial_pos; omega
  obtain ⟨x, _, ho, hx, hmin⟩ := least_character_witness hm8 hm1 ⟨a, ha⟩
  have hxa : x ≤ a := le_of_not_gt (fun h => hmin a h ha)
  have hrev : jacobiSym (m : ℤ) x = -1 :=
    (jacobiSym.quadratic_reciprocity_one_mod_four (show m % 4 = 1 by omega) ho).trans hx
  obtain ⟨p, hp, hd, hneg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hrev
  have hnp : n < p := by
    by_contra! h
    rw [show jacobiSym (m : ℤ) p = 1 from small_symbol hp.pos h] at hneg
    contradiction
  let d := p - n - 1
  have he : n + d + 1 = p := by dsimp [d]; omega
  refine ⟨d, ?_⟩
  rw [he]
  refine ⟨hp, (Nat.le_of_dvd ho.pos hd).trans hxa, ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
  push_cast
  rw [← wilson_square_iff hp he]
  simpa [m] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg

/-- A natural square passes every reflected test, including primes dividing it. -/
theorem passes {n d : ℕ} (hs : IsSquare (4 * n.factorial + 1)) (hp : (n + d + 1).Prime) :
    jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) ≠ -1 := by
  intro hneg
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg
  push_cast
  apply (wilson_square_iff hp (show n + d + 1 = n + d + 1 from rfl)).mp
  obtain ⟨y, hy⟩ := hs
  exact ⟨y, by simpa using congrArg (fun z : ℕ => (z : ZMod (n + d + 1))) hy⟩

theorem bounded_negative {n : ℕ} (hn : 2 ≤ n) (hs : ¬ IsSquare (4 * n.factorial + 1)) :
    ∃ t : ℕ, (2 * n + 1) * t ≤ 4 * n.factorial + 1 ∧
      jacobiSym t (4 * n.factorial + 1) = -1 := by
  have hm8 := offset_mod_eight hn
  have hm1 : 1 < 4 * n.factorial + 1 := by have := n.factorial_pos; omega
  obtain ⟨a, _, _, ha⟩ := odd_character_witness (Nat.odd_iff.mpr (by omega)) hs
  obtain ⟨x, hlt, ho, hx, hmin⟩ := least_character_witness hm8 hm1 ⟨a, ha⟩
  exact ⟨x, even_multiplier_bound hn hlt ho hx hmin, hx⟩

theorem exact_sieve {n : ℕ} (hn : 2 ≤ n) :
    IsSquare (4 * n.factorial + 1) ↔
      ∀ d : ℕ, (n + d + 1).Prime → (2 * n + 1) * (n + d + 1) ≤ 4 * n.factorial + 1 →
        jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) ≠ -1 := by
  refine ⟨fun hs _ hp _ => passes hs hp, ?_⟩
  intro h
  by_contra hs
  obtain ⟨t, ht, hneg⟩ := bounded_negative hn hs
  obtain ⟨d, hp, hle, hfail⟩ := failed_test hn hneg
  exact h d hp ((Nat.mul_le_mul_left _ hle).trans ht) hfail

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1.H2 := by
  rintro h1 ⟨B, h2⟩ N
  obtain ⟨n, hn, htest⟩ := h1 (max 5 (max N B))
  have hn5 : 5 ≤ n := by omega
  have hm : 4 * n.factorial + 1 ≤ n ^ (n + 1) := by
    rw [pow_succ]
    have := n.factorial_pos
    have := Nat.mul_le_mul (Nat.factorial_le_pow n) hn5
    omega
  have hs : IsSquare (4 * n.factorial + 1) := by
    by_contra hns
    have hn2 : 2 ≤ n := by omega
    obtain ⟨a, ha, hneg⟩ := h2 n (by omega) _ (offset_mod_eight hn2) hm
      (bounded_negative hn2 hns)
    obtain ⟨d, hp, hle, hfail⟩ := failed_test hn2 hneg
    exact htest d hp (hle.trans ha) hfail
  obtain ⟨y, hy⟩ := hs
  exact ⟨n, by omega, y, by rw [pow_two, ← hy]⟩

/-- Sieve survival is also necessary, without any character bound. -/
theorem necessary (h : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1.H2) : H1 := by
  intro N
  obtain ⟨n, hn, y, hy⟩ := h N
  have hs : IsSquare (4 * n.factorial + 1) := ⟨y, by rw [← hy, pow_two]⟩
  exact ⟨n, hn, fun _ hp _ => passes hs hp⟩

/-- A standard log-squared estimate for nontrivial Jacobi characters
suffices for the uniform input. For context see Lamzouri, Li and
Soundararajan, arXiv:1309.3595, Theorem 1.1, conditional on GRH, applied
to the kernel of the character on units. We assume only the estimate
in this lemma and make no use of GRH in the reduction. -/
theorem of_log_squared {C : ℝ} (hC : 0 < C)
    (bound : ∀ m : ℕ, m % 8 = 1 → (∃ t : ℕ, jacobiSym t m = -1) →
      ∃ a : ℕ, (a : ℝ) ≤ C * (Real.log m) ^ 2 ∧ jacobiSym a m = -1) : H2 := by
  have he : ∀ᶠ n : ℕ in Filter.atTop, (Real.log n) ^ 2 ≤ (1 / (4 * C)) * n := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
      (show 0 < 1 / (4 * C) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ)))] using hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 he
  refine ⟨max N 2, ?_⟩
  rintro n hn m hm hmn ⟨t, _, ht⟩
  obtain ⟨a, ha, hchar⟩ := bound m hm ⟨t, ht⟩
  refine ⟨a, ?_, hchar⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hlog : Real.log m ≤ (2 * n) * Real.log n := by
    have hpow : (m : ℝ) ≤ (n : ℝ) ^ (n + 1) := by exact_mod_cast hmn
    apply (Real.log_le_log (by linarith) hpow).trans
    rw [Real.log_pow]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hn1)
    push_cast
    linarith
  have hh : (a : ℝ) ≤ (n : ℝ) ^ 3 := calc
    _ ≤ C * (Real.log m) ^ 2 := ha
    _ ≤ C * ((2 * n) * Real.log n) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hm1) hlog 2) hC.le
    _ = C * (2 * n) ^ 2 * (Real.log n) ^ 2 := by ring
    _ ≤ C * (2 * n) ^ 2 * (1 / (4 * C) * n) :=
      mul_le_mul_of_nonneg_left (hN n (by omega)) (by positivity)
    _ = _ := by field_simp; ring
  exact_mod_cast hh

-- Progression argument generalized from the following wiki proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a151819.R1.H1.R1.lean#L169-L194 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a151819.R1.H1.R1.lean#L208-L216 (via LTS Wiki)
/-- A single odd modulus witnessing simultaneous failures yields
unboundedly many prime moduli with the same failures. -/
theorem repeat_obstructions {b L : ℕ} (hb : 1 < b) (ho : Odd b)
    (f : ℕ → ℤ) (hf : ∀ d < L, jacobiSym (f d) b = -1) (N : ℕ) :
    ∃ p > N, p.Prime ∧ ∀ d < L, jacobiSym (f d) p = -1 := by
  let M := ∏ d ∈ Finset.range L, 4 * (f d).natAbs
  have hc : b.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro d hd
    have hne : jacobiSym (f d) b ≠ 0 := by rw [hf d (Finset.mem_range.mp hd)]; decide
    have hg : (f d).gcd (b : ℤ) = 1 := by
      by_contra h
      exact hne (jacobiSym.eq_zero_iff.mpr ⟨by omega, h⟩)
    have h4 : b.Coprime 4 := ho.coprime_two_right.mul_right ho.coprime_two_right
    exact h4.mul_right (show (f d).natAbs.Coprime b from hg).symm
  have hM : M ≠ 0 := by
    intro he
    rw [he, Nat.coprime_zero_right] at hc
    omega
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 2) hM hc
  have hpodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  refine ⟨p, by omega, hp, ?_⟩
  intro d hd
  have hdiv : 4 * (f d).natAbs ∣ M :=
    Finset.dvd_prod_of_mem (fun i => 4 * (f i).natAbs) (Finset.mem_range.mpr hd)
  rw [jacobiSym.mod_right _ hpodd, show p % (4 * (f d).natAbs) = b % (4 * (f d).natAbs)
    from hmod.of_dvd hdiv, ← jacobiSym.mod_right _ ho, hf d hd]

set_option maxHeartbeats 2000000 in
theorem reference_twenty (d : ℕ) (hd : d < 20) :
    jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) 519287 = -1 := by
  interval_cases d <;> norm_num [Nat.factorial]

/-- Infinitely far out there are blocks of twenty consecutive factorial
indices excluded by a single prime, the immediate successor of the block. -/
theorem twenty_consecutive_exclusions (N : ℕ) :
    ∃ p > N + 20, p.Prime ∧ ∀ n : ℕ, p - 20 ≤ n → n < p →
      ¬ IsSquare (4 * n.factorial + 1) := by
  obtain ⟨p, hlarge, hp, hf⟩ := repeat_obstructions (b := 519287) (L := 20)
    (by decide) (by decide) (fun d => (d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1)))
    reference_twenty (N + 20)
  refine ⟨p, hlarge, hp, ?_⟩
  intro n hlo hhi hs
  let d := p - n - 1
  have he : n + d + 1 = p := by dsimp [d]; omega
  have h := passes (d := d) hs (he.symm ▸ hp)
  rw [he] at h
  exact h (hf d (by dsimp [d]; omega))

/-- Isolate a prime p congruent to one modulo M in a prescribed
window. Small divisors of p - 1 take care of all positions except
p - 2, which we arrange to be divisible by the odd number M + 1. -/
theorem isolated_prime {L M : ℕ} (hM : 0 < M) (hdiv : (L + 2).factorial ∣ M)
    (N : ℕ) : ∃ p > N + L, p.Prime ∧ p ≡ 1 [MOD M] ∧
      ∀ q : ℕ, q.Prime → p - L ≤ q → q ≤ p + L → q = p := by
  have two : 2 ∣ M := (Nat.dvd_factorial (by decide : 0 < 2) (by omega)).trans hdiv
  have hc : M.Coprime (M + 1) := Nat.coprime_self_add_right.mpr (by simp)
  obtain ⟨a, ha, ha'⟩ := Nat.chineseRemainder hc 1 2
  have hca : a.Coprime M := by rw [Nat.coprime_iff_gcd_eq_one, ha.gcd_eq]; simp
  have hca' : a.Coprime (M + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, ha'.gcd_eq, ← Nat.coprime_iff_gcd_eq_one,
      Nat.coprime_two_left, Nat.odd_iff]
    omega
  obtain ⟨p, hpN, hp, hap⟩ := Nat.forall_exists_prime_gt_and_modEq
    (N + 2 * L + M + 5) (show M * (M + 1) ≠ 0 by positivity) (hca.mul_right hca')
  have hp1 := (hap.of_dvd (dvd_mul_right M (M + 1))).trans ha
  have hp2 := (hap.of_dvd (dvd_mul_left (M + 1) M)).trans ha'
  have hm : M ∣ p - 1 := hp1.symm.dvd'
  refine ⟨p, by omega, hp, hp1, ?_⟩
  intro q hq hlo hhi
  have exclude (d : ℕ) (hd : 1 < d) (hdq : d < q) (h : d ∣ q) : False := by
    rcases hq.eq_one_or_self_of_dvd d h with h | h <;> omega
  have divides (d : ℕ) (hd : 0 < d) (hdL : d ≤ L + 2) : d ∣ p - 1 :=
    (Nat.dvd_factorial hd hdL).trans (hdiv.trans hm)
  by_cases h : q + 2 = p
  · exact (exclude (M + 1) (by omega) (by omega)
      (by rw [show q = p - 2 by omega]; exact hp2.symm.dvd')).elim
  by_cases h' : q + 1 = p
  · exact (exclude 2 (by decide) (by omega)
      (by rw [show q = p - 1 by omega]; exact two.trans hm)).elim
  by_cases h'' : q < p
  · let d := p - 1 - q
    have hd : 1 < d := by dsimp [d]; omega
    have hd' := divides d (by omega) (by dsimp [d]; omega)
    apply False.elim
    apply exclude d hd (by dsimp [d]; omega)
    rw [show q = p - 1 - d by dsimp [d]; omega]
    exact Nat.dvd_sub hd' (dvd_refl _)
  by_contra hne
  let d := q - (p - 1)
  have hd : 1 < d := by dsimp [d]; omega
  have hd' := divides d (by omega) (by dsimp [d]; omega)
  apply exclude d hd (by dsimp [d]; omega)
  rw [show q = p - 1 + d by dsimp [d]; omega]
  exact dvd_add hd' (dvd_refl _)

/-- Fixed windows cannot settle the sieve question. Arbitrarily far
out, every index in a block of length L passes all tests up to L
positions past its end, with a genuine common testing prime p. -/
theorem fixed_window_survival (L N : ℕ) :
    ∃ p > N + L, p.Prime ∧ ∀ n : ℕ, p - L ≤ n → n < p →
      ∀ d : ℕ, (n + d + 1).Prime → n + d + 1 ≤ p + L →
        jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) = 1 := by
  let f : ℕ → ℤ := fun d => (d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))
  have hf (d : ℕ) : f d ≠ 0 := by
    rcases lt_or_ge d 3 with h | h
    · interval_cases d <;> decide
    have hl : (6 : ℤ) ≤ d.factorial := by
      exact_mod_cast (show 6 ≤ d.factorial from Nat.factorial_le h)
    dsimp only [f]
    apply mul_ne_zero (by omega)
    rcases Nat.even_or_odd (d + 1) with he | ho
    · rw [he.neg_one_pow]; omega
    · rw [ho.neg_one_pow]; omega
  let m := ∏ d ∈ Finset.range L, 4 * (f d).natAbs
  have hm : 0 < m := Finset.prod_pos fun d _ => Nat.mul_pos (by decide)
    (Int.natAbs_pos.mpr (hf d))
  obtain ⟨p, hpN, hp, hmod, hiso⟩ := isolated_prime
    (Nat.mul_pos (L + 2).factorial_pos hm) (dvd_mul_right _ _) (N + 2)
  have ho : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  refine ⟨p, by omega, hp, ?_⟩
  intro n hlo hhi d hprime hle
  have he := hiso _ hprime (by omega) hle
  have hd : d < L := by omega
  have hdm : 4 * (f d).natAbs ∣ m :=
    Finset.dvd_prod_of_mem (fun i => 4 * (f i).natAbs) (Finset.mem_range.mpr hd)
  have hr := hmod.of_dvd (dvd_mul_of_dvd_right hdm (L + 2).factorial)
  change jacobiSym (f d) (n + d + 1) = 1
  rw [he, jacobiSym.mod_right _ ho, show p % (4 * (f d).natAbs) = 1 % (4 * (f d).natAbs)
    from hr, ← jacobiSym.mod_right _ (by decide : Odd (1 : ℕ)), jacobiSym.one_right]

/- A nine-prime certificate that the cubic sieve already rejects every
index from 4 through 1024. The exponentiation uses reduced bases. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem finite_sieve {n : ℕ} (hlo : 4 ≤ n) (hhi : n ≤ 1024) :
    ∃ d : ℕ, (n + d + 1).Prime ∧ n + d + 1 ≤ n ^ 3 ∧
      jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))) (n + d + 1) = -1 := by
  let primes : List ℕ := [1129, 1063, 1201, 1163, 1231, 1279, 41, 1039, 47]
  have hprime : ∀ p ∈ primes, Nat.Prime p := by
    intro p hp
    simp [primes] at hp
    rcases hp with h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num
  have check : ((List.range 1025).all fun k =>
      decide (k < 4) || primes.any fun p =>
        let r := (4 * k.factorial + 1) % p
        decide (k < p ∧ p ≤ k ^ 3 ∧ r ≠ 0 ∧ r ^ (p / 2) % p ≠ 1)) = true := by
    dsimp only [primes]
    decide +kernel
  have hn := List.all_eq_true.mp check n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hn
  obtain ⟨p, hp, hnp, hpn, hr, hpow⟩ := hn.resolve_left (by omega)
  have hpr := hprime p hp
  let _ : Fact p.Prime := ⟨hpr⟩
  let r := (4 * n.factorial + 1) % p
  have hrlt : r < p := Nat.mod_lt _ hpr.pos
  have hne : (r : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hrlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hr)
      ((ZMod.natCast_eq_zero_iff ..).mp hz))
  have hns : ¬ IsSquare (r : ZMod p) := by
    intro hs
    have hz := (ZMod.euler_criterion p hne).mp hs
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p)] at hz
    have hm := (ZMod.natCast_eq_natCast_iff ..).mp hz
    change r ^ (p / 2) % p = 1 % p at hm
    exact hpow (hm.trans (Nat.mod_eq_of_lt hpr.one_lt))
  have he : n + (p - n - 1) + 1 = p := by omega
  refine ⟨p - n - 1, ?_⟩
  rw [he]
  refine ⟨hpr, hpn, ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
  push_cast
  rw [← wilson_square_iff hpr he]
  simpa [r, ZMod.natCast_mod] using hns

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R2
