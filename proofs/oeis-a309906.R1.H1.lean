import OMAReductions.R_oeis_a309906_R1
import Mathlib

/-!
For each prime at most `n+1`, prescribe a unit residue minimizing its valuation
in `x^n-1`. CRT preserves those valuations along one progression. The gcd
contribution can then be distributed among the individual cyclotomic factors
at the initial value and divided out integrally after the linear substitution.
At every remaining prime an element of full multiplicative order avoids all
factors, and the primitive-root criterion separates distinct indices.

Credit: @Aranduil.
-/

namespace OMA.CyclotomicProgression

open Finset Polynomial OMA.S_oeis_a309906

/-- Distribute a divisor of a finite product among its factors. -/
private theorem split_product (s : Finset ℕ) (f : ℕ → ℕ) {c : ℕ}
    (hc : c ∣ ∏ d ∈ s, f d) :
    ∃ k : ℕ → ℕ, (∀ d ∈ s, k d ∣ f d) ∧ (∏ d ∈ s, k d) = c := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    have : c = 1 := Nat.dvd_one.mp (by simpa using hc)
    exact ⟨fun _ => 1, by simp, by simp [this]⟩
  | insert d s hd ih =>
    rw [prod_insert hd] at hc
    obtain ⟨u, v, hu, hv, h⟩ := exists_dvd_and_dvd_of_dvd_mul hc
    obtain ⟨k, hk, hkv⟩ := ih hv
    refine ⟨Function.update k d u, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · simpa using hu
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem he hd)] using hk e he
    · rw [prod_insert hd, Function.update_self]
      have h' : (∏ e ∈ s, Function.update k d u e) = ∏ e ∈ s, k e := by
        apply prod_congr rfl
        intro e he
        exact Function.update_of_ne (ne_of_mem_of_not_mem he hd) _ _
      rw [h', hkv, h]

private noncomputable def phiVal (d x : ℕ) : ℕ := ((cyclotomic d ℤ).eval (x : ℤ)).toNat

private theorem cast_phiVal {d x : ℕ} (hx : 1 < x) :
    (phiVal d x : ℤ) = (cyclotomic d ℤ).eval (x : ℤ) := by
  exact Int.toNat_of_nonneg (cyclotomic_pos' d (by exact_mod_cast hx)).le

private theorem phi_product {n x : ℕ} (hn : 0 < n) (hx : 1 < x) :
    (∏ d ∈ n.divisors, phiVal d x) = x ^ n - 1 := by
  have hp := congrArg (eval (x : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  have hpow : 1 ≤ x ^ n := Nat.one_le_pow _ _ (by omega)
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hpow]
  simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, cast_phiVal hx] using hp

/-- Nonconstant coefficients after substitution are multiples of the step. -/
private theorem normalize_linear (p : ℤ[X]) {a M c : ℤ} (hc : c ∣ p.eval a)
    (hM : c ∣ M) :
    ∃ F : ℤ[X], C c * F = p.comp (C M * X + C a) := by
  obtain ⟨z, hz⟩ := hc
  obtain ⟨m, hm⟩ := hM
  obtain ⟨R, hR⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  have he : p = C (p.eval a) + (X - C a) * R := by rw [← hR]; ring
  let L : ℤ[X] := C M * X + C a
  refine ⟨C z + C m * X * R.comp L, ?_⟩
  change _ = p.comp L
  conv_rhs => rw [he, add_comp, mul_comp, sub_comp, X_comp, C_comp, C_comp]
  rw [hz, C_mul]
  have hL : L - C a = C c * C m * X := by simp [L, hm]
  rw [hL]
  ring

private theorem normalized_irreducible {F : ℤ[X]} {a M c d : ℕ} (hM : 0 < M) (hc : 0 < c)
    (hd : 0 < d) (he : C (c : ℤ) * F =
      (cyclotomic d ℤ).comp (C (M : ℤ) * X + C (a : ℤ))) :
    Irreducible (F.map (Int.castRingHom ℚ)) ∧ 0 < F.leadingCoeff := by
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hcz : (0 : ℤ) < c := by exact_mod_cast hc
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hmap : C (c : ℚ) * F.map (Int.castRingHom ℚ) =
      (cyclotomic d ℚ).comp (C (M : ℚ) * X + C (a : ℚ)) := by
    simpa [map_comp] using congrArg (Polynomial.map (Int.castRingHom ℚ)) he
  let _ : Invertible (M : ℚ) := invertibleOfNonzero hMq
  have hirr := (MulEquiv.irreducible_iff (algEquivCMulXAddC (M : ℚ) (a : ℚ))).2
    (cyclotomic.irreducible_rat hd)
  change Irreducible ((cyclotomic d ℚ).comp (C (M : ℚ) * X + C (a : ℚ))) at hirr
  rw [← hmap] at hirr
  have hu : IsUnit (C (c : ℚ) : ℚ[X]) := (isUnit_iff_ne_zero.mpr hcq).map C
  refine ⟨(associated_unit_mul_left _ _ hu).irreducible_iff.mp hirr, ?_⟩
  have hl := congrArg leadingCoeff he
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [natDegree_linear hMz]; decide),
    leadingCoeff_linear hMz, (cyclotomic.monic d ℤ).leadingCoeff, one_mul] at hl
  have hp : (0 : ℤ) < (M : ℤ) ^ (cyclotomic d ℤ).natDegree := by positivity
  exact pos_of_mul_pos_right (hl ▸ hp) hcz.le

private theorem generator_residue {q n : ℕ} (hq : q.Prime) (hn : ¬ (q - 1) ∣ n) :
    ∃ z : ZMod q, z ≠ 0 ∧ z ^ n ≠ 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod q)ˣ)
  have hu' : orderOf u = q - 1 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq] using hu
  refine ⟨u, u.ne_zero, fun h => hn ?_⟩
  rw [← hu']
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  exact h

private theorem root_of_dvd_phiVal {q d x : ℕ} (hx : 1 < x) (h : q ∣ phiVal d x) :
    IsRoot (cyclotomic d (ZMod q)) (x : ZMod q) := by
  have he := cyclotomic.eval_apply (x : ℤ) d (Int.castRingHom (ZMod q))
  change eval _ _ = 0
  have hv := (ZMod.natCast_eq_zero_iff _ _).mpr h
  calc
    _ = (Int.castRingHom (ZMod q)) ((cyclotomic d ℤ).eval (x : ℤ)) := by simpa using he
    _ = 0 := by rw [← cast_phiVal hx]; simpa using hv

/-- Outside the primes dividing the indices, a cyclotomic root determines its index. -/
private theorem separate_large {n q d e x : ℕ} (hq : q.Prime) (hqgt : n < q) (hx : 1 < x)
    (hd : d ∈ n.divisors) (he : e ∈ n.divisors)
    (hqd : q ∣ phiVal d x) (hqe : q ∣ phiVal e x) : d = e := by
  let _ : Fact q.Prime := ⟨hq⟩
  have nonzero (j : ℕ) (hj : j ∈ n.divisors) : NeZero (j : ZMod q) := by
    constructor
    apply mt (ZMod.natCast_eq_zero_iff _ _).mp
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mem_divisors hj)
      (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hj).2) (Nat.mem_divisors.mp hj).1) hqgt)
  have := nonzero d hd
  have := nonzero e he
  exact (isRoot_cyclotomic_iff.mp (root_of_dvd_phiVal hx hqd)).unique
    (isRoot_cyclotomic_iff.mp (root_of_dvd_phiVal hx hqe))

private theorem avoid_large {a M n q : ℕ} (hn : 0 < n) (ha : 1 < a) (hq : q.Prime)
    (hqgt : n + 1 < q) (hM : ¬ q ∣ M) :
    ∃ t : ℕ, ¬ q ∣ a + M*t ∧ ∀ d ∈ n.divisors, ¬ q ∣ phiVal d (a + M*t) := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨z, hz, hzpow⟩ := generator_residue hq (Nat.not_dvd_of_pos_of_lt hn (by omega))
  let t : ZMod q := (z - a) / M
  have hMq : (M : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hM
  have ht : ((a + M*t.val : ℕ) : ZMod q) = z := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [t]
    field_simp
    ring
  refine ⟨t.val, fun hd => hz (ht ▸ (ZMod.natCast_eq_zero_iff _ _).mpr hd), ?_⟩
  intro d hd hdiv
  have hx : 1 < a + M * t.val := by omega
  have hv := dvd_trans hdiv (Finset.dvd_prod_of_mem (fun j => phiVal j (a + M*t.val)) hd)
  rw [phi_product hn hx] at hv
  have hp := (ZMod.natCast_eq_zero_iff _ _).mpr hv
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, ht, Nat.cast_one,
    sub_eq_zero] at hp
  exact hzpow hp

/-- Recover all polynomial conclusions from the arithmetic progression criterion. -/
private theorem normalize_all {n c a M : ℕ} (hn : 0 < n) (ha : 1 < a) (hM : 0 < M)
    (hc : 0 < c) (hcM : c ∣ M)
    (hsmall : ∀ q : ℕ, q.Prime → q ≤ n + 1 → q ∣ M)
    (hmin : ∀ t : ℕ, let x := a + M*t
      c ∣ x ^ n - 1 ∧ M.Coprime ((x ^ n - 1) / c) ∧ M.Coprime x) :
    ∃ F : ℕ → ℤ[X],
      (∀ d ∈ n.divisors, Irreducible ((F d).map (Int.castRingHom ℚ)) ∧
        0 < (F d).leadingCoeff) ∧
      (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ a + M*t ∧
        ∀ d ∈ n.divisors, ¬ (q : ℤ) ∣ (F d).eval (t : ℤ)) ∧
      ∀ t : ℕ, let v := fun d => ((F d).eval (t : ℤ)).toNat
        (a + M*t) ^ n - 1 = c * ∏ d ∈ n.divisors, v d ∧
        (∀ d ∈ n.divisors, c.Coprime (v d)) ∧
        (∀ d ∈ n.divisors, ∀ e ∈ n.divisors, d ≠ e → (v d).Coprime (v e)) := by
  classical
  have hcprod : c ∣ ∏ d ∈ n.divisors, phiVal d a := by
    rw [phi_product hn ha]
    simpa using (hmin 0).1
  obtain ⟨k, hk, hkc⟩ := split_product _ _ hcprod
  have hkd {d : ℕ} (hd : d ∈ n.divisors) : k d ∣ c :=
    hkc ▸ dvd_prod_of_mem k hd
  have hkp {d : ℕ} (hd : d ∈ n.divisors) : 0 < k d :=
    Nat.pos_of_dvd_of_pos (hkd hd) hc
  have hex (d : ℕ) (hd : d ∈ n.divisors) : ∃ F : ℤ[X], C (k d : ℤ) * F =
      (cyclotomic d ℤ).comp (C (M : ℤ) * X + C (a : ℤ)) := by
    apply normalize_linear
    · rw [← cast_phiVal ha]
      exact_mod_cast hk d hd
    · exact_mod_cast dvd_trans (hkd hd) hcM
  let F (d : ℕ) : ℤ[X] := if hd : d ∈ n.divisors then (hex d hd).choose else 0
  have hF {d : ℕ} (hd : d ∈ n.divisors) : C (k d : ℤ) * F d =
      (cyclotomic d ℤ).comp (C (M : ℤ) * X + C (a : ℤ)) := by
    dsimp only [F]
    rw [dif_pos hd]
    exact (hex d hd).choose_spec
  let v (t d : ℕ) := ((F d).eval (t : ℤ)).toNat
  have hpos (t : ℕ) {d : ℕ} (hd : d ∈ n.divisors) : 0 < (F d).eval (t : ℤ) := by
    have H := congrArg (eval (t : ℤ)) (hF hd)
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X] at H
    have hx : (1 : ℤ) < (M : ℤ) * t + a := by
      have : (1 : ℤ) < a := by exact_mod_cast ha
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) M) (Nat.cast_nonneg (α := ℤ) t)]
    exact pos_of_mul_pos_right (H ▸ cyclotomic_pos' d hx) (Nat.cast_nonneg _)
  have heval (t : ℕ) {d : ℕ} (hd : d ∈ n.divisors) :
      k d * v t d = phiVal d (a + M*t) := by
    have hx : 1 < a + M*t := by omega
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul, cast_phiVal hx]
    change (k d : ℤ) * (↑((F d).eval (t : ℤ)).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (hpos t hd).le]
    have H := congrArg (eval (t : ℤ)) (hF hd)
    simpa [add_comm, eval_comp] using H
  have prodEq (t : ℕ) : (a + M*t)^n - 1 = c * ∏ d ∈ n.divisors, v t d := by
    rw [← phi_product hn (by omega), ← hkc, ← prod_mul_distrib]
    exact prod_congr rfl fun d hd => (heval t hd).symm
  have hcop (t : ℕ) {d : ℕ} (hd : d ∈ n.divisors) : M.Coprime (v t d) := by
    have H := (hmin t).2.1
    rw [prodEq t, Nat.mul_div_cancel_left _ hc] at H
    exact Nat.Coprime.coprime_dvd_right (dvd_prod_of_mem _ hd) H
  have hdvd (t : ℕ) {d : ℕ} (hd : d ∈ n.divisors) : v t d ∣ phiVal d (a + M*t) := by
    rw [← heval t hd]
    exact dvd_mul_left _ _
  refine ⟨F, fun d hd => normalized_irreducible hM (hkp hd) (Nat.pos_of_mem_divisors hd) (hF hd), ?_, ?_⟩
  · intro q hq
    have convertDvd (t : ℕ) {d : ℕ} (hd : d ∈ n.divisors) :
        (q : ℤ) ∣ (F d).eval (t : ℤ) → q ∣ v t d := by
      intro h
      apply Int.natCast_dvd_natCast.mp
      simpa only [v, Int.toNat_of_nonneg (hpos t hd).le] using h
    by_cases hqM : q ∣ M
    · refine ⟨0, ?_, fun d hd h => ?_⟩
      · exact fun h => hq.not_dvd_one ((Nat.Coprime.coprime_dvd_left hqM (hmin 0).2.2).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) h)
      · exact hq.not_dvd_one ((hcop 0 hd).gcd_eq_one ▸ Nat.dvd_gcd hqM (convertDvd 0 hd h))
    · obtain ⟨t, ht, ht'⟩ := avoid_large hn ha hq (by by_contra! h; exact hqM (hsmall q hq h)) hqM
      exact ⟨t, ht, fun d hd h => ht' d hd (dvd_trans (convertDvd t hd h) (hdvd t hd))⟩
  · intro t
    refine ⟨prodEq t, fun d hd => Nat.Coprime.coprime_dvd_left hcM (hcop t hd), ?_⟩
    intro d hd e he hne
    apply Nat.coprime_of_dvd
    intro q hq hqd hqe
    by_cases hqM : q ∣ M
    · exact hq.not_dvd_one ((hcop t hd).gcd_eq_one ▸ Nat.dvd_gcd hqM hqd)
    · apply hne
      exact separate_large hq (by by_contra! h; exact hqM (hsmall q hq (by omega))) (by omega)
        hd he (dvd_trans hqd (hdvd t hd)) (dvd_trans hqe (hdvd t he))

private def oddPrimes (n : ℕ) : Finset ℕ := (Icc 3 (n+1)).filter Nat.Prime

private def smallPrimes (n : ℕ) : Finset ℕ := insert 2 (oddPrimes n)

private noncomputable def exponent (n q : ℕ) : ℕ :=
  if q = 2 then (if n % 2 = 1 then 1 else n.factorization 2 + 2)
  else if n % 2 = 1 then 0 else if (q-1) ∣ n then n.factorization q + 1 else 0

private theorem fixed_product (n : ℕ) :
    fixedPart n = ∏ q ∈ smallPrimes n, q ^ exponent n q := by
  classical
  have h2 : 2 ∉ oddPrimes n := by simp [oddPrimes]
  have hne (q : ℕ) (hq : q ∈ oddPrimes n) : q ≠ 2 := by rintro rfl; exact h2 hq
  rw [smallPrimes, prod_insert h2]
  by_cases hn : n % 2 = 1
  · rw [show (∏ q ∈ oddPrimes n, q ^ exponent n q) = 1 by
          exact prod_eq_one fun q hq => by simp [exponent, hne q hq, hn]]
    simp [fixedPart, exponent, hn]
  · simp only [fixedPart, exponent, hn, if_false, if_true]
    congr 1
    have hh : (Icc 3 (n+1)).filter (fun q => q.Prime ∧ (q-1) ∣ n) =
        (oddPrimes n).filter (fun q => (q-1) ∣ n) := by
      ext q
      simp [oddPrimes, and_assoc]
    rw [hh, prod_filter]
    refine prod_congr rfl fun q hq => ?_
    by_cases h : q-1 ∣ n <;> simp [h, hne q hq]

private theorem mem_small {n q : ℕ} (hn : 0 < n) :
    q ∈ smallPrimes n ↔ q.Prime ∧ q ≤ n + 1 := by
  simp only [smallPrimes, mem_insert, oddPrimes, mem_filter, mem_Icc]
  constructor
  · rintro (rfl | ⟨⟨_, h⟩, hp⟩)
    · exact ⟨Nat.prime_two, by omega⟩
    · exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩
    have := hp.two_le
    by_cases h2 : q = 2
    · exact Or.inl h2
    · exact Or.inr ⟨⟨by omega, h⟩, hp⟩

private theorem pow_sub_one_pos {x n : ℕ} (hx : 1 < x) (hn : 0 < n) : 0 < x^n-1 := by
  have h := Nat.pow_lt_pow_left hx hn.ne'
  simp only [one_pow] at h
  omega

/-- The residue 3 at 2, the residue 1+q at obligatory odd primes, and generators elsewhere. -/
private theorem local_residue {n q : ℕ} (hn : 0 < n) (hq : q.Prime) :
    ∃ y : ℕ, 1 < y ∧ ¬ q ∣ y ∧ (y^n-1).factorization q = exponent n q := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases h2 : q = 2
  · subst q
    refine ⟨3, by decide, by decide, ?_⟩
    have hp := pow_sub_one_pos (x := 3) (by decide) hn
    by_cases hodd : n % 2 = 1
    · have hmod : 3^n - 1 ≡ 2 [MOD 4] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        rw [Nat.cast_sub (by omega : 1 ≤ 3^n), Nat.cast_pow, Nat.cast_one]
        change (3 : ZMod 4)^n - 1 = 2
        rw [show (3 : ZMod 4) = -1 by decide, (Nat.odd_iff.mpr hodd).neg_one_pow]
        decide
      have hlow : 1 ≤ (3^n-1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mp
          (by simpa using (hmod.dvd_iff (by decide : 2 ∣ 4)).mpr (by decide))
      have hhigh : ¬2 ≤ (3^n-1).factorization 2 := by
        intro h
        have h4 : 4 ∣ 3^n-1 := (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mpr h
        exact (by decide : ¬4 ∣ 2) ((hmod.dvd_iff (dvd_refl _)).mp h4)
      simp [exponent, hodd]
      omega
    · have heven : Even n := Nat.even_iff.mpr (by omega)
      have h := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) hn.ne' heven
      have ha : padicValNat 2 (3 + 1) = 2 := padicValNat.prime_pow (p := 2) 2
      have hb : padicValNat 2 (3 - 1) = 1 := padicValNat.self (by decide : 1 < 2)
      rw [ha, hb] at h
      rw [Nat.factorization_def _ Nat.prime_two]
      simp only [exponent, if_true, hodd, if_false, Nat.factorization_def _ Nat.prime_two]
      omega
  · have hoddq := hq.odd_of_ne_two h2
    by_cases hd : (q-1) ∣ n
    · have hne : ¬ n % 2 = 1 := by
        have hev : 2 ∣ q-1 := by obtain ⟨u, hu⟩ := hoddq; omega
        exact fun h => (Nat.odd_iff.mpr h).not_two_dvd_nat (dvd_trans hev hd)
      have hunit : ¬ q ∣ q+1 := by
        intro h
        exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp h)
      refine ⟨q+1, by have := hq.pos; omega, hunit, ?_⟩
      have h := padicValNat.pow_sub_pow (x := q+1) (y := 1) hoddq (by have := hq.pos; omega)
        (by simp) hunit hn.ne'
      simpa [exponent, h2, hne, hd, Nat.factorization_def _ hq, padicValNat.self hq.one_lt,
        add_comm] using h
    · obtain ⟨z, hz, hzpow⟩ := generator_residue hq hd
      let y : ℕ := z.val + 2*q
      have hy : 1 < y := by dsimp [y]; have := hq.two_le; omega
      have hzy : (y : ZMod q) = z := by simp [y]
      refine ⟨y, hy, fun h => hz (hzy ▸ (ZMod.natCast_eq_zero_iff _ _).mpr h), ?_⟩
      have hnd : ¬ q ∣ y^n-1 := by
        intro h
        have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
          hzy, sub_eq_zero] at hzero
        exact hzpow hzero
      simp [Nat.factorization_eq_zero_of_not_dvd hnd, exponent, h2, hd]

private theorem prime_product_factors (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (e : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  classical
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (hS q hq).ne_zero),
    Finsupp.finsetSum_apply]
  calc
    _ = ∑ q ∈ S, if q = p then e q else 0 := by
      exact sum_congr rfl fun q hq => by rw [(hS q hq).factorization_pow, Finsupp.single_apply]
    _ = _ := by simp

private theorem residue_stable {q n x y k : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hx : 1 < x) (hy : 1 < y) (hxy : x ≡ y [MOD q^(k+1)])
    (hyval : (y^n-1).factorization q = k) : (x^n-1).factorization q = k := by
  have hxpos := pow_sub_one_pos hx hn
  have hypos := pow_sub_one_pos hy hn
  have h := (hxy.pow n).sub (by omega : 1 ≤ x^n) (by omega : 1 ≤ y^n) (Nat.ModEq.refl 1)
  have hlo : k ≤ (x^n-1).factorization q := by
    apply (hq.pow_dvd_iff_le_factorization hxpos.ne').mp
    apply (h.dvd_iff (pow_dvd_pow q (show k ≤ k+1 by omega))).mpr
    exact (hq.pow_dvd_iff_le_factorization hypos.ne').mpr hyval.ge
  by_contra! hne
  have hh : k+1 ≤ (x^n-1).factorization q := by omega
  have := (hq.pow_dvd_iff_le_factorization hypos.ne').mp
    ((h.dvd_iff (dvd_refl _)).mp ((hq.pow_dvd_iff_le_factorization hxpos.ne').mpr hh))
  omega

/-- Combine the local choices modulo one more prime power than the valuation to be fixed. -/
private theorem progression (n : ℕ) (hn : 0 < n) :
    ∃ a M : ℕ, 1 < a ∧ 0 < M ∧ 0 < fixedPart n ∧ fixedPart n ∣ M ∧
      (∀ q : ℕ, q.Prime → q ≤ n + 1 → q ∣ M) ∧
      ∀ t : ℕ, let x := a + M*t
        fixedPart n ∣ x ^ n - 1 ∧ M.Coprime ((x ^ n - 1) / fixedPart n) ∧ M.Coprime x := by
  classical
  let S := smallPrimes n
  let e := exponent n
  let m (q : ℕ) := q ^ (e q + 1)
  let c := ∏ q ∈ S, q ^ e q
  let M := ∏ q ∈ S, m q
  have hfix : fixedPart n = c := fixed_product n
  rw [hfix]
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime := ((mem_small hn).mp hq).1
  have hm (q : ℕ) (hq : q ∈ S) : 0 < m q := pow_pos (hS q hq).pos _
  have hM : 0 < M := prod_pos hm
  have hc : 0 < c := prod_pos fun q hq => pow_pos (hS q hq).pos _
  have hcM : c ∣ M := prod_dvd_prod_of_dvd _ _ fun q _ => pow_dvd_pow q (by omega)
  have hmM {q : ℕ} (hq : q ∈ S) : m q ∣ M := dvd_prod_of_mem m hq
  have hqm (q : ℕ) : q ∣ m q := by dsimp [m]; rw [pow_succ]; exact dvd_mul_left _ _
  have hmem {q : ℕ} (hq : q.Prime) (h : q ∣ M) : q ∈ S := by
    obtain ⟨r, hr, hdiv⟩ := (hq.prime.dvd_finsetProd_iff m).mp h
    have hrq := (Nat.prime_dvd_prime_iff_eq hq (hS r hr)).mp (hq.dvd_of_dvd_pow hdiv)
    rwa [hrq]
  let y (q : ℕ) := if hp : q.Prime then (local_residue hn hp).choose else 0
  have hy {q : ℕ} (hq : q ∈ S) :
      1 < y q ∧ ¬ q ∣ y q ∧ ((y q)^n-1).factorization q = e q := by
    dsimp only [y]
    rw [dif_pos (hS q hq)]
    exact (local_residue hn (hS q hq)).choose_spec
  have hpairs : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime m) := by
    intro q hq r hr hne
    exact ((Nat.coprime_primes (hS q hq) (hS r hr)).mpr hne).pow _ _
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset y m S (fun q hq => (hm q hq).ne') hpairs
  let a := b + 2*M
  have ha : 1 < a := by dsimp [a]; omega
  refine ⟨a, M, ha, hM, hc, hcM, fun q hq hqn =>
    dvd_trans (hqm q) (hmM ((mem_small hn).mpr ⟨hq, hqn⟩)), ?_⟩
  intro t
  let x := a + M*t
  let Y := x^n-1
  change c ∣ Y ∧ M.Coprime (Y/c) ∧ M.Coprime x
  have hx : 1 < x := by dsimp [x]; omega
  have hY : 0 < Y := pow_sub_one_pos hx hn
  have hmod {q : ℕ} (hq : q ∈ S) : x ≡ y q [MOD m q] := by
    have H : x ≡ b [MOD M] := by simp [x, a]
    exact (H.of_dvd (hmM hq)).trans (hb q hq)
  have hval {q : ℕ} (hq : q ∈ S) : Y.factorization q = e q :=
    residue_stable (hS q hq) hn hx (hy hq).1 (hmod hq) (hy hq).2.2
  have hcf (p : ℕ) : c.factorization p = if p ∈ S then e p else 0 :=
    prime_product_factors S hS e p
  have hdiv : c ∣ Y := by
    apply (Nat.factorization_le_iff_dvd hc.ne' hY.ne').mp
    intro p
    rw [hcf]
    split_ifs with h
    · exact (hval h).ge
    · exact Nat.zero_le _
  refine ⟨hdiv, Nat.coprime_of_dvd (fun q hq hqM hqD => ?_),
    Nat.coprime_of_dvd (fun q hq hqM hqx => ?_)⟩
  · have hqS := hmem hq hqM
    have hD : 0 < Y/c := Nat.div_pos (Nat.le_of_dvd hY hdiv) hc
    have hpos := hq.factorization_pos_of_dvd hD.ne' hqD
    have heq : (Y/c) * c = Y := Nat.div_mul_cancel hdiv
    have hf := congrArg (fun z : ℕ => z.factorization q) heq
    simp only [Nat.factorization_mul hD.ne' hc.ne', Finsupp.add_apply, hcf, if_pos hqS, hval hqS] at hf
    omega
  · have hqS := hmem hq hqM
    exact (hy hqS).2.1 (((hmod hqS).dvd_iff (hqm q)).mp hqx)

end OMA.CyclotomicProgression

open OMA.CyclotomicProgression in
theorem OMA.solution : OMA.R_oeis_a309906_R1.H1 := by
  intro n hn
  obtain ⟨a, M, ha, hM, hc, hcM, hsmall, hmin⟩ := progression n hn
  obtain ⟨F, hF⟩ := normalize_all hn ha hM hc hcM hsmall hmin
  exact ⟨a, M, F, hM, hF⟩
