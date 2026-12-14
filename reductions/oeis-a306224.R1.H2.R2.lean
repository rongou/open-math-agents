import OMAReductions.R_oeis_a306224_R1

/-!
# OEIS A306224 under GRH: the integer core `R1.H2`

`R1.H2` says: for every `k ≥ 1`, eventually `a(n)^k ≤ n`, where `a(n)` is the least prime `p`
with `−n` a non-square mod `p`. This follows from GRH by the argument of Ankeny (1952) and Bach
(1990, Math. Comp. 55, 355–380): under GRH the least prime at which a non-principal character
mod `m` takes a value other than `0` and `1` is `O(log² m)`.

* `H1`: GRH for Dirichlet L-functions (the text of `Idoneal.idoneal_numbers_completeness.R1.H1`).
* `H2`: under GRH, an explicit bound for the Riesz-weighted sum `Σ_{m<x} Λ(m) χ(m) (1 − m/x)` of a
  primitive non-principal character mod `N` (Bach 1997, Lemma 2.1; McGown, Trevino and Trudgian
  2016, Lemma 1). The text of `Idoneal.idoneal_numbers_completeness.R1.H3`, whose proof is merged.
* `H3`: under GRH, `|Σ_{m<x} Λ(m)(1 − m/x) − x/2| ≤ √x/20 + 3`. The text of
  `Idoneal.idoneal_numbers_completeness.R1.H4`, whose proof is merged.

`main` (unconditional glue, mirroring Idoneal's `exists_split_prime` with the sign flipped).
Let `χ` be the Kronecker character `J(−n | ·)` mod `4n` and `ψ` its primitive character. `ψ ≠ 1`
unconditionally: for `b = 4n − 1`, `J(4n | b) = J(1 | b) = 1` and `J(4 | b) = 1`, so
`J(n | b) = 1`, while `J(−1 | b) = χ₄(b) = −1`; so `χ(b) = −1`. Suppose `−n` were a square mod
every prime `p < x`. Then `ψ(p) = 1` at every prime `p < x` with `p ∤ 2n`, and the sieve gives
`Σ Λ(m)(1 − m/x)(1 − Re ψ(m)) ≤ 2 #P log x`, where `P` holds the primes `p < x` with `p² < x` or
`p ∣ 2n`. By `H3` and `H2` the left side is at least `x/2 − √x/20 − 3 − O(√x log(4n))`. Take
`x = y⁴` with `y` the largest integer with `y^(4k) ≤ n`. Then `log(4n) ≤ 2 + 4ky`, and for
`y ≥ 70(k+1)` the two bounds contradict. So some prime `p < x` has `−n` a non-square, and
`a(n)^k < x^k ≤ n`.
-/

namespace OMA.R_oeis_a306224_R1_H2_R2

open ArithmeticFunction Finset

/-- GRH for Dirichlet L-functions. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Under GRH, the explicit bound for `Σ_{m<x} Λ(m) χ(m) (1 - m/x)` for a primitive
non-trivial character `χ` mod `N`. -/
def H2 : Prop :=
  (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
      ∀ x : ℕ, 1 ≤ x →
        ‖∑ m ∈ Finset.range x, (ArithmeticFunction.vonMangoldt m : ℂ) * χ m * (1 - (m : ℂ) / x)‖
          ≤ (Real.sqrt x + 2 + 3 / x) * ((2 / 3) * (Real.log N + 5 / 3))
            + (Real.log x + 1) + 0.6

/-- Under GRH, `|Σ_{m<x} Λ(m) (1 - m/x) - x/2| ≤ √x/20 + 3`. -/
def H3 : Prop :=
  (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ x : ℕ, 1 ≤ x →
      |∑ m ∈ Finset.range x, (ArithmeticFunction.vonMangoldt m : ℝ) * (1 - (m : ℝ) / x)
          - (x : ℝ) / 2| ≤ Real.sqrt x / 20 + 3

/-! ### The Kronecker character of `ℚ(√−n)` as a Dirichlet character mod `4n` -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7905735cdcf4af03a819cf96708e28923588e135/reductions/Idoneal.idoneal_numbers_completeness.R1.lean
-- (by @senamakel; these four lemmas are copied verbatim)
lemma odd_of_coprime_four_mul (n : ℕ) {b : ℕ} (h : Nat.Coprime b (4 * n)) : Odd b := by
  rw [Nat.odd_iff]
  by_contra h2
  have : 2 ∣ Nat.gcd b (4 * n) := Nat.dvd_gcd (by omega) (Dvd.intro (2 * n) (by ring))
  rw [h] at this
  omega

lemma gcd_neg_eq_one_of_coprime (n : ℕ) {b : ℕ} (h : Nat.Coprime b (4 * n)) :
    (-(n : ℤ)).gcd b = 1 := by
  rw [Int.neg_gcd, Int.gcd_natCast_natCast]
  exact (Nat.Coprime.coprime_dvd_right (Dvd.intro_left 4 rfl) h).symm

lemma jacobi_isUnit (n : ℕ) (u : (ZMod (4 * n))ˣ) :
    IsUnit (jacobiSym (-(n : ℤ)) (u : ZMod (4 * n)).val) :=
  Int.isUnit_iff.mpr (jacobiSym.eq_one_or_neg_one
    (gcd_neg_eq_one_of_coprime n (ZMod.val_coe_unit_coprime u)))

/-- `u ↦ J(−n | u)` is a homomorphism on units mod `4n`. -/
lemma exists_jacobiHom (n : ℕ) [NeZero n] :
    ∃ f : (ZMod (4 * n))ˣ →* ℤˣ, ∀ u, (f u : ℤ) = jacobiSym (-(n : ℤ)) (u : ZMod (4 * n)).val := by
  refine ⟨{ toFun := fun u => (jacobi_isUnit n u).unit, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · ext
    have h1 : (1 : ZMod (4 * n)).val = 1 := ZMod.val_one'' (by have := NeZero.ne n; omega)
    simp [h1, jacobiSym.one_right]
  · intro u v
    ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    have hu := ZMod.val_coe_unit_coprime u
    have hv := ZMod.val_coe_unit_coprime v
    have hou := odd_of_coprime_four_mul n hu
    have hov := odd_of_coprime_four_mul n hv
    rw [ZMod.val_mul]
    have hmod := jacobiSym.mod_right (-(n : ℤ)) (hou.mul hov)
    rw [show (-(n : ℤ)).natAbs = n by simp] at hmod
    rw [← hmod, jacobiSym.mul_right' _ hou.pos.ne' hov.pos.ne']
  · intro u
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7905735cdcf4af03a819cf96708e28923588e135/reductions/Idoneal.idoneal_numbers_completeness.R1.lean
-- (by @senamakel; `exists_kroneckerChar`, with the value given at every `b` coprime to `4n`)
/-- The Dirichlet character `χ_{−4n}` mod `4n`: at `b` coprime to `4n` it is `J(−n | b)`. -/
lemma exists_kroneckerChar' (n : ℕ) [NeZero n] :
    ∃ χ : DirichletCharacter ℂ (4 * n), ∀ b : ℕ, Nat.Coprime b (4 * n) →
      χ b = (jacobiSym (-(n : ℤ)) b : ℂ) := by
  obtain ⟨f, hf⟩ := exists_jacobiHom n
  refine ⟨MulChar.ofUnitHom ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp f), ?_⟩
  intro b hcop
  set u := ZMod.unitOfCoprime b hcop
  have hu : (u : ZMod (4 * n)) = (b : ZMod (4 * n)) := rfl
  rw [← hu, MulChar.ofUnitHom_coe]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coe_map]
  have hfu := hf u
  simp only [MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
  rw [show ((Int.castRingHom ℂ) (f u : ℤ)) = ((f u : ℤ) : ℂ) from rfl, hfu, hu,
    ZMod.val_natCast]
  have hodd : Odd b := odd_of_coprime_four_mul n hcop
  have hmod := jacobiSym.mod_right (-(n : ℤ)) hodd
  rw [show (-(n : ℤ)).natAbs = n by simp] at hmod
  rw [← hmod]

/-- `J(−n | 4n − 1) = −1` for `n ≥ 1`: the Kronecker character mod `4n` is not principal. -/
lemma jacobiSym_neg_four_mul_sub_one {n : ℕ} (hn : 0 < n) :
    jacobiSym (-(n : ℤ)) (4 * n - 1) = -1 := by
  have hbz : ((4 * n - 1 : ℕ) : ℤ) = 4 * (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hodd : Odd (4 * n - 1) := ⟨2 * n - 1, by omega⟩
  have h4n : jacobiSym (4 * (n : ℤ)) (4 * n - 1) = 1 := by
    rw [jacobiSym.mod_left]
    have : (4 * (n : ℤ)) % ((4 * n - 1 : ℕ) : ℤ) = 1 := by
      rw [show 4 * (n : ℤ) = ((4 * n - 1 : ℕ) : ℤ) * 1 + 1 by rw [hbz]; ring,
        Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by norm_num) (by rw [hbz]; omega)
    rw [this, jacobiSym.one_left]
  have h4 : jacobiSym 4 (4 * n - 1) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    refine jacobiSym.sq_one' ?_
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
    exact Nat.coprime_two_left.mpr hodd
  have hn1 : jacobiSym (n : ℤ) (4 * n - 1) = 1 := by
    rw [jacobiSym.mul_left, h4, one_mul] at h4n
    exact h4n
  rw [show -(n : ℤ) = -1 * (n : ℤ) by ring, jacobiSym.mul_left, hn1, mul_one,
    jacobiSym.at_neg_one hodd]
  exact ZMod.χ₄_nat_three_mod_four (by omega)

/-! ### The prime-sum upper bound -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7905735cdcf4af03a819cf96708e28923588e135/reductions/Idoneal.idoneal_numbers_completeness.R1.lean
-- (by @senamakel; copied verbatim)
/-- The powers of a prime `p` below `x` carry total von Mangoldt weight at most `log x`. -/
theorem sum_vonMangoldt_dvd_le {p : ℕ} (hp : p.Prime) {x : ℕ} (hx : 1 ≤ x) :
    ∑ m ∈ range x, (if p ∣ m then (Λ m : ℝ) else 0) ≤ Real.log x := by
  set K := Nat.log p x
  rw [← Finset.sum_filter]
  have hsub : ((range x).filter (fun m => p ∣ m)).filter (fun m => (Λ m : ℝ) ≠ 0)
      ⊆ (p ^ K).divisors := by
    intro m hm
    simp only [mem_filter, mem_range] at hm
    obtain ⟨⟨hmx, hpm⟩, hΛ⟩ := hm
    have hpp : IsPrimePow m := by
      by_contra h
      exact hΛ (by simp [vonMangoldt_apply, h])
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hq' := hq.nat_prime
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').1 (hp.dvd_of_dvd_pow hpm)
    subst hpq
    rw [Nat.mem_divisors]
    refine ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hmx.le), pow_ne_zero _ hp.ne_zero⟩
  calc ∑ m ∈ (range x).filter (fun m => p ∣ m), (Λ m : ℝ)
      = ∑ m ∈ ((range x).filter (fun m => p ∣ m)).filter (fun m => (Λ m : ℝ) ≠ 0), (Λ m : ℝ) :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ m ∈ (p ^ K).divisors, (Λ m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log (p ^ K : ℕ) := by
        rw [vonMangoldt_sum]
    _ ≤ Real.log x := by
        apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos K)
        exact_mod_cast Nat.pow_log_le_self p (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7905735cdcf4af03a819cf96708e28923588e135/reductions/Idoneal.idoneal_numbers_completeness.R1.lean
-- (by @senamakel; `splitSum_le` with `1 + Re ψ` replaced by `1 − Re ψ` and `ψ p = −1` by `ψ p = 1`)
/-- The sieve bound for `Σ_{m<x} Λ(m)(1 − m/x)(1 − Re ψ(m))`. `P` must contain every prime
`p < x` with `p * p < x`, and `ψ` must be `1` at every prime `p < x` not in `P`. -/
theorem splitSum_sub_le {N : ℕ} (ψ : DirichletCharacter ℂ N) {x : ℕ} (hx : 1 ≤ x) (P : Finset ℕ)
    (hPp : ∀ p ∈ P, p.Prime)
    (hsq : ∀ p, p.Prime → p < x → p * p < x → p ∈ P)
    (hval : ∀ p, p.Prime → p < x → p ∉ P → ψ p = 1) :
    ∑ m ∈ range x, (Λ m : ℝ) * (1 - (m : ℝ) / x) * (1 - (ψ m).re)
      ≤ 2 * P.card * Real.log x := by
  have hpt : ∀ m ∈ range x, (Λ m : ℝ) * (1 - (m : ℝ) / x) * (1 - (ψ m).re)
      ≤ 2 * ∑ p ∈ P, (if p ∣ m then (Λ m : ℝ) else 0) := by
    intro m hm
    rw [mem_range] at hm
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    have hw0 : 0 ≤ 1 - (m : ℝ) / x := by
      rw [sub_nonneg, div_le_one hxR]; exact_mod_cast hm.le
    have hw1 : 1 - (m : ℝ) / x ≤ 1 := by
      have : 0 ≤ (m : ℝ) / x := by positivity
      linarith
    have hre : (ψ m).re ≤ 1 := by
      have h1 := Complex.re_le_norm (ψ m)
      have h2 : ‖ψ m‖ ≤ 1 := DirichletCharacter.norm_le_one ψ m
      linarith
    have hre' : -1 ≤ (ψ m).re := by
      have h1 := Complex.abs_re_le_norm (ψ m)
      have h2 : ‖ψ m‖ ≤ 1 := DirichletCharacter.norm_le_one ψ m
      have := neg_abs_le (ψ m).re
      linarith
    have hΛ0 : (0 : ℝ) ≤ Λ m := vonMangoldt_nonneg
    have hRHS0 : 0 ≤ ∑ p ∈ P, (if p ∣ m then (Λ m : ℝ) else 0) :=
      Finset.sum_nonneg fun p _ => by split_ifs <;> simp [hΛ0]
    by_cases hpp : IsPrimePow m
    · set p := m.minFac
      have hm1 : m ≠ 1 := hpp.ne_one
      have hpr : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      by_cases hP : p ∈ P
      · have : (Λ m : ℝ) ≤ ∑ p ∈ P, (if p ∣ m then (Λ m : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun q => if q ∣ m then (Λ m : ℝ) else 0)
            (fun q _ => by split_ifs <;> simp [hΛ0]) hP
          simpa [hpm] using this
        have h2 : (Λ m : ℝ) * (1 - (m : ℝ) / x) * (1 - (ψ m).re) ≤ (Λ m : ℝ) * 1 * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hw1 hΛ0) (by linarith) (by linarith)
          positivity
        linarith
      · have hmpos : 0 < m := hpp.pos
        have hpx : p < x := lt_of_le_of_lt (Nat.minFac_le hmpos) hm
        have hmp : m = p := by
          have he := hpp.minFac_pow_factorization_eq
          set e := m.factorization p
          have he0 : e ≠ 0 := by
            intro h0; rw [h0, pow_zero] at he; exact hm1 he.symm
          by_contra hne
          have he2 : 2 ≤ e := by
            rcases Nat.lt_or_ge e 2 with h | h
            · exfalso; have : e = 1 := by omega
              rw [this, pow_one] at he; exact hne he.symm
            · exact h
          have : p * p ∣ m := by
            rw [← he, ← pow_two]; exact pow_dvd_pow p he2
          have hle := Nat.le_of_dvd hmpos this
          exact hP (hsq p hpr hpx (by omega))
        have hψ := hval p hpr hpx hP
        have h0 : (Λ m : ℝ) * (1 - (m : ℝ) / x) * (1 - (ψ m).re) = 0 := by
          rw [hmp, hψ]
          simp only [Complex.one_re, sub_self, mul_zero]
        rw [h0]; linarith
    · have : (Λ m : ℝ) = 0 := by simp [vonMangoldt_apply, hpp]
      have h0 : (Λ m : ℝ) * (1 - (m : ℝ) / x) * (1 - (ψ m).re) = 0 := by
        rw [this]; simp only [zero_mul]
      rw [h0]; linarith
  calc ∑ m ∈ range x, (Λ m : ℝ) * (1 - (m : ℝ) / x) * (1 - (ψ m).re)
        ≤ ∑ m ∈ range x, 2 * ∑ p ∈ P, (if p ∣ m then (Λ m : ℝ) else 0) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, ∑ m ∈ range x, (if p ∣ m then (Λ m : ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ p ∈ P, Real.log x := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun p hp => sum_vonMangoldt_dvd_le (hPp p hp) hx
    _ = 2 * P.card * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7905735cdcf4af03a819cf96708e28923588e135/reductions/Idoneal.idoneal_numbers_completeness.R1.lean
-- (by @senamakel; copied verbatim)
/-- `2 ^ ω(m) ≤ m`. -/
theorem two_pow_card_primeFactors_le {m : ℕ} (hm : m ≠ 0) : 2 ^ m.primeFactors.card ≤ m := by
  calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-- The split sum is the principal sum minus the real part of the character sum. -/
theorem splitSum_sub_eq {N : ℕ} (ψ : DirichletCharacter ℂ N) (x : ℕ) :
    ∑ m ∈ range x, (Λ m : ℝ) * (1 - (m : ℝ) / x) * (1 - (ψ m).re)
      = ∑ m ∈ range x, (Λ m : ℝ) * (1 - (m : ℝ) / x)
        - (∑ m ∈ range x, (Λ m : ℂ) * ψ m * (1 - (m : ℂ) / x)).re := by
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : (Λ m : ℂ) * ψ m * (1 - (m : ℂ) / x) =
      (((Λ m : ℝ) * (1 - (m : ℝ) / x) : ℝ) : ℂ) * ψ m := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  ring

/-! ### The numerical contradiction for `x = y⁴`, `y ≥ 70(k + 1)` -/

theorem numerics' {y k N ω : ℝ} (hk : 0 ≤ k) (hy : 70 * (k + 1) ≤ y) (hN1 : 1 ≤ N)
    (hlogN : Real.log N ≤ 2 + 4 * k * y) (hω0 : 0 ≤ ω) (hω : ω * Real.log 2 ≤ 2 + 4 * k * y) :
    2 * (Real.sqrt (y ^ 4) + 1 + ω) * Real.log (y ^ 4)
      < y ^ 4 / 2 - Real.sqrt (y ^ 4) / 20 - 3
        - ((Real.sqrt (y ^ 4) + 2 + 3 / y ^ 4) * ((2 / 3) * (Real.log N + 5 / 3))
          + (Real.log (y ^ 4) + 1) + 0.6) := by
  have hy70 : 70 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hs : Real.sqrt (y ^ 4) = y ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hL : Real.log (y ^ 4) = 4 * Real.log y := by
    rw [Real.log_pow]; norm_num
  have hA0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hA : Real.log y ≤ y := by
    have := Real.log_le_sub_one_of_pos hy0; linarith
  have hky : k * y ≤ y ^ 2 / 70 := by
    have : k ≤ y / 70 := by linarith
    calc k * y ≤ (y / 70) * y := by gcongr
      _ = y ^ 2 / 70 := by ring
  have hl2 := Real.log_two_gt_d9
  have hω' : ω ≤ 3 + 6 * k * y := by
    have : ω * 0.69 ≤ ω * Real.log 2 := by
      apply mul_le_mul_of_nonneg_left _ hω0; linarith
    nlinarith
  have hy2 : 4900 ≤ y ^ 2 := by nlinarith
  have h3x : 3 / y ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h3x0 : 0 ≤ 3 / y ^ 4 := by positivity
  rw [hs, hL]
  -- the first term
  have hT : y ^ 2 + 1 + ω ≤ 2 * y ^ 2 := by nlinarith
  have hT0 : 0 ≤ y ^ 2 + 1 + ω := by positivity
  have h1 : 2 * (y ^ 2 + 1 + ω) * (4 * Real.log y) ≤ 16 * y ^ 3 := by
    calc 2 * (y ^ 2 + 1 + ω) * (4 * Real.log y) ≤ 2 * (2 * y ^ 2) * (4 * y) := by
          gcongr
      _ = 16 * y ^ 3 := by ring
  -- the character-sum bound
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hN' : Real.log N + 5 / 3 ≤ y ^ 2 / 10 := by nlinarith
  have h2 : (y ^ 2 + 2 + 3 / y ^ 4) * ((2 / 3) * (Real.log N + 5 / 3))
      ≤ (2 * y ^ 2) * ((2 / 3) * (y ^ 2 / 10)) := by
    apply mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
  have h4 : y ^ 2 / 20 + 3 + (4 * Real.log y + 1) + 0.6 ≤ y ^ 3 := by nlinarith
  have hy3 : 18 * y ^ 3 < (11 / 30) * y ^ 4 := by
    have : 0 < y ^ 3 := by positivity
    nlinarith
  nlinarith

/-! ### Under GRH, a small prime at which `−n` is a non-square -/

/-- Given `H1`–`H3` and the numerical inequality at `x`, some prime `p < x` has `−n` a non-square
mod `p`. -/
theorem exists_nonsquare_prime (h1 : H1) (h2 : H2) (h3 : H3) {n x : ℕ} (hn : 0 < n)
    (hx1 : 1 ≤ x)
    (hnum : ∀ N ω : ℝ, 1 ≤ N → N ≤ 4 * n → 0 ≤ ω → ω * Real.log 2 ≤ Real.log (2 * n) →
      2 * (Real.sqrt x + 1 + ω) * Real.log x
        < x / 2 - Real.sqrt x / 20 - 3
          - ((Real.sqrt x + 2 + 3 / x) * ((2 / 3) * (Real.log N + 5 / 3))
            + (Real.log x + 1) + 0.6)) :
    ∃ p, p.Prime ∧ p < x ∧ ¬ IsSquare (((-(n : ℤ)) : ℤ) : ZMod p) := by
  by_contra hcon
  have hsq' : ∀ p, p.Prime → p < x → IsSquare (((-(n : ℤ)) : ℤ) : ZMod p) := by
    intro p hp hpx
    by_contra h
    exact hcon ⟨p, hp, hpx, h⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨χ, hχ⟩ := exists_kroneckerChar' n
  set ψ := χ.primitiveCharacter
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hψχ : ∀ b : ℕ, Nat.Coprime b (4 * n) → ψ b = χ b := by
    intro b hb
    have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (a := (b : ℤ))
      (by exact_mod_cast Nat.isCoprime_iff_coprime.2 hb)
    simpa using this
  -- the primitive character is not principal
  have hψ1 : ψ ≠ 1 := by
    intro h1'
    have hcop : Nat.Coprime (4 * n - 1) (4 * n) := by
      have hb4 : 4 * n = (4 * n - 1) + 1 := by omega
      conv => rhs; rw [hb4]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hval := hψχ _ hcop
    rw [hχ _ hcop, jacobiSym_neg_four_mul_sub_one hn] at hval
    have hunit : IsUnit ((4 * n - 1 : ℕ) : ZMod χ.conductor) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.coprime_dvd_right χ.conductor_dvd_level hcop
    rw [h1', MulChar.one_apply hunit] at hval
    norm_num at hval
  set P : Finset ℕ := (range x).filter (fun p => p.Prime ∧ (p * p < x ∨ p ∣ 2 * n)) with hP_def
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2.1
  have hsq : ∀ p, p.Prime → p < x → p * p < x → p ∈ P := fun p hp hpx hpp =>
    mem_filter.2 ⟨mem_range.2 hpx, hp, Or.inl hpp⟩
  have hgood : ∀ p, p.Prime → p < x → p ∉ P → ψ p = 1 := by
    intro p hp hpx hpP
    have hn2 : ¬ p ∣ 2 * n := fun h => hpP (mem_filter.2 ⟨mem_range.2 hpx, hp, Or.inr h⟩)
    have hp2 : p ≠ 2 := by rintro rfl; exact hn2 (dvd_mul_right 2 n)
    have hpn : ¬ p ∣ n := fun h => hn2 (Dvd.dvd.mul_left h 2)
    haveI := Fact.mk hp
    have hcop : Nat.Coprime p (4 * n) := by
      refine Nat.Coprime.mul_right ?_ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
    have hne : (((-(n : ℤ)) : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      apply hpn
      have : (p : ℤ) ∣ (n : ℤ) := (dvd_neg).mp h0
      exact_mod_cast this
    have hleg : legendreSym p (-(n : ℤ)) = 1 := by
      rcases legendreSym.eq_one_or_neg_one p hne with h | h
      · exact h
      · exact absurd (hsq' p hp hpx) ((legendreSym.eq_neg_one_iff p).1 h)
    rw [hψχ p hcop, hχ p hcop, ← jacobiSym.legendreSym.to_jacobiSym, hleg]
    simp
  set ω := (2 * n).primeFactors.card
  have hPcard : (P.card : ℝ) ≤ Real.sqrt (x : ℝ) + 1 + ω := by
    have hsub : P ⊆ range (Nat.sqrt x + 1) ∪ (2 * n).primeFactors := by
      intro p hp
      obtain ⟨-, hpr, h⟩ := mem_filter.1 hp
      rcases h with h | h
      · exact mem_union_left _ (mem_range.2 (Nat.lt_succ_of_le (Nat.le_sqrt.2 h.le)))
      · exact mem_union_right _ (Nat.mem_primeFactors.2 ⟨hpr, h, by omega⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at h1
    have h2 : (P.card : ℝ) ≤ (Nat.sqrt x : ℝ) + 1 + ω := by exact_mod_cast h1
    have h3 := Real.nat_sqrt_le_real_sqrt (a := x)
    linarith
  have hω : (ω : ℝ) * Real.log 2 ≤ Real.log (2 * n) := by
    have h := two_pow_card_primeFactors_le (m := 2 * n) (by omega)
    have : Real.log ((2 : ℝ) ^ ω) ≤ Real.log (2 * n) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    rwa [Real.log_pow] at this
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  have hprin := h3 h1 x hx1
  set S₀ := ∑ m ∈ range x, (Λ m : ℝ) * (1 - (m : ℝ) / x)
  have hS₀ : (x : ℝ) / 2 - Real.sqrt (x : ℝ) / 20 - 3 ≤ S₀ := by
    have := (abs_le.mp hprin).1; linarith
  have hN1 : (1 : ℝ) ≤ χ.conductor := by
    have := Nat.pos_of_ne_zero χ.conductor_ne_zero; exact_mod_cast this
  have hN : (χ.conductor : ℝ) ≤ 4 * n := by
    have := Nat.le_of_dvd (by omega) χ.conductor_dvd_level; exact_mod_cast this
  have hnum' := hnum χ.conductor ω hN1 hN (by positivity) hω
  have hbach := h2 h1 χ.conductor ψ (χ.primitiveCharacter_isPrimitive) hψ1 x hx1
  have hsplit := splitSum_sub_le ψ hx1 P hPp hsq hgood
  rw [splitSum_sub_eq] at hsplit
  set B := ∑ m ∈ range x, (Λ m : ℂ) * ψ m * (1 - (m : ℂ) / x)
  have hre : B.re ≤ ‖B‖ := Complex.re_le_norm B
  have : 2 * (P.card : ℝ) * Real.log x ≤ 2 * (Real.sqrt (x : ℝ) + 1 + ω) * Real.log x := by
    have := mul_le_mul_of_nonneg_right hPcard hlogx; nlinarith
  linarith

/-! ### The integer core -/

/-- GRH and the two explicit bounds give `R1.H2`: for every `k ≥ 1`, eventually `a(n)^k ≤ n`. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a306224_R1.H2 := by
  intro h1 h2 h3 k hk
  rw [Filter.eventually_atTop]
  set Y := 70 * (k + 1) with hYdef
  refine ⟨Y ^ (4 * k), fun n hn => ?_⟩
  have h4k : 4 * k ≠ 0 := by omega
  have hYn : Y ≤ n := le_trans (Nat.le_self_pow h4k Y) hn
  have hn0 : 0 < n := by omega
  set y := Nat.findGreatest (fun y => y ^ (4 * k) ≤ n) n with hydef
  have hyle : y ^ (4 * k) ≤ n := Nat.findGreatest_spec (P := fun y => y ^ (4 * k) ≤ n) hYn hn
  have hYy : Y ≤ y := Nat.le_findGreatest hYn hn
  have hlt : n < (y + 1) ^ (4 * k) := by
    by_contra h
    rw [not_lt] at h
    have hy1 : y + 1 ≤ n := le_trans (Nat.le_self_pow h4k (y + 1)) h
    have := Nat.le_findGreatest (P := fun y => y ^ (4 * k) ≤ n) hy1 h
    omega
  have hx1 : 1 ≤ y ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hyR : (70 : ℝ) * ((k : ℝ) + 1) ≤ (y : ℝ) := by
    have : (Y : ℝ) ≤ y := by exact_mod_cast hYy
    rw [hYdef] at this; push_cast at this; linarith
  have hy0 : (0 : ℝ) < y := by
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  -- `log (4n) ≤ 2 + 4 k y`
  have hlog4n : Real.log (4 * (n : ℝ)) ≤ 2 + 4 * (k : ℝ) * y := by
    have hnR : (n : ℝ) ≤ ((y : ℝ) + 1) ^ (4 * k) := by exact_mod_cast hlt.le
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hl1 : Real.log n ≤ (4 * k : ℕ) * Real.log ((y : ℝ) + 1) := by
      rw [← Real.log_pow]; exact Real.log_le_log hnpos hnR
    have hl2 : Real.log ((y : ℝ) + 1) ≤ y := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < y + 1 by linarith); linarith
    have hl4 : Real.log 4 < 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [Real.log_mul (by norm_num) hnpos.ne']
    push_cast at hl1
    have : (4 * (k : ℝ)) * Real.log ((y : ℝ) + 1) ≤ (4 * (k : ℝ)) * y := by
      apply mul_le_mul_of_nonneg_left hl2; positivity
    linarith
  obtain ⟨p, hp, hpx, hns⟩ := exists_nonsquare_prime h1 h2 h3 hn0 hx1 (by
    intro N ω hN1 hN hω0 hω
    have hNpos : (0 : ℝ) < N := by linarith
    have hlogN : Real.log N ≤ 2 + 4 * (k : ℝ) * y :=
      le_trans (Real.log_le_log hNpos hN) hlog4n
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ Real.log (4 * (n : ℝ)) := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      exact Real.log_le_log (by positivity) (by linarith)
    have := numerics' (k := (k : ℝ)) (by positivity) hyR hN1 hlogN hω0
      (by linarith)
    push_cast
    exact this)
  have ha : OMA.S_oeis_a306224.a n ≤ p := Nat.sInf_le ⟨hp, hns⟩
  calc OMA.S_oeis_a306224.a n ^ k ≤ p ^ k := Nat.pow_le_pow_left ha k
    _ ≤ (y ^ 4) ^ k := Nat.pow_le_pow_left hpx.le k
    _ = y ^ (4 * k) := by rw [← pow_mul]
    _ ≤ n := hyle

end OMA.R_oeis_a306224_R1_H2_R2
