import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2
-- Credit: @SeokhunEom

/-!
Every divisor coprime to its cofactor must be a square residue modulo twelve.
Applying this also to the next term eliminates all but one odd
exponent. Its prime is 1 modulo 12 and the exponent is 1 or 9 modulo 12.

We isolate entries into odd squares from these nonsquares. Each such
entry has a distinguished prime 1 modulo 24. If these entries stop,
after a bounded delay only odd nonsquares remain. We can then discard
the orbit and the unitary-divisor condition entirely and work with
a system of equations on coprime prime powers and odd squares.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

/-- Eventually the constrained increasing sequence never moves from
a nonsquare with distinguished prime 1 modulo 24 into an odd square. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1) + 1 = σ 1 (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∃ N : ℕ, ∀ i ≥ N, ∀ p : ℕ, p.Prime → p % 24 = 1 →
      Odd ((x i).factorization p) → Odd (x (i+1)) → ¬ IsSquare (x (i+1))

/-- There is no infinite chain of composite odd nonsquares in this
prime-power normal form. The equations use only geometric sums and
the divisor sum of the square part. -/
def H2 : Prop :=
  ¬ ∃ p e u : ℕ → ℕ, ∀ i,
    (p i).Prime ∧ p i % 12 = 1 ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧
    Odd (u i) ∧ (p i).Coprime (u i) ∧ (1 < e i ∨ 1 < u i) ∧
    p (i+1) ^ e (i+1) * u (i+1)^2 + 1 =
      (∑ j ∈ Finset.range (e i+1), p i^j) * σ 1 (u i^2)

theorem odd_pow_same {m a e : ℕ} (h : a ^ 2 ≡ 1 [MOD m]) (he : Odd e) :
    a ^ e ≡ a [MOD m] := by
  obtain ⟨t, rfl⟩ := he
  rw [pow_succ, pow_mul]
  simpa using (h.pow t).mul_right a

theorem prime_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hp : p.Prime) (he : Odd (n.factorization p)) : p % 12 = 1 := by
  have hf := ha _ _ (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p))
  change p ^ (n.factorization p) % 12 ∈ ({0, 1, 4, 9} : Finset ℕ) at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have ht : p % 3 ≠ 2 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 3] := by
      change p ^ 2 % 3 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 3 = p % 3 at hpow
    omega
  have hq : p % 4 ≠ 3 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 4 = p % 4 at hpow
    omega
  have hodd := hp.eq_two_or_odd
  by_cases h3 : 3 ∣ p
  · have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  · omega

private theorem sigma_pow_mod {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) ≡ e + 1 [MOD 4] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, h]; rfl
  simp [hcast]

private theorem sigma_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 (ordCompl[p] n) := by
  have hc := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  exact (congrArg (fun x => σ 1 x) (Nat.ordProj_mul_ordCompl_eq_self n p).symm).trans
    (isMultiplicative_sigma.map_mul_of_coprime hc)

private theorem four_not_dvd {n : ℕ} (hn : n ≠ 0)
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) :
    ¬ 4 ∣ σ 1 n := by
  have h := hnxt (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem exponent_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (he : Odd (n.factorization p)) :
    n.factorization p % 4 = 1 := by
  have h := prime_residue hn ha hp he
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  have hnd : ¬ 4 ∣ σ 1 (p ^ n.factorization p) := by
    intro h4
    apply four_not_dvd hn hnxt
    rw [sigma_split hn hp]
    exact dvd_mul_of_dvd_left h4 _
  obtain ⟨t, ht⟩ := he
  omega

private theorem even_sigma_power {n p : ℕ} (hp : p.Prime) (h : p % 12 = 1)
    (he : Odd (n.factorization p)) : 2 ∣ σ 1 (p ^ n.factorization p) := by
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  rcases he with ⟨t, ht⟩
  omega

theorem unique_odd_exponent {n p q : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (hq : q.Prime)
    (hep : Odd (n.factorization p)) (heq : Odd (n.factorization q)) : p = q := by
  by_contra hpq
  have ep := even_sigma_power hp (prime_residue hn ha hp hep) hep
  have hfac : (ordCompl[p] n).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hpq)]
  have eq := even_sigma_power (n := ordCompl[p] n) hq (prime_residue hn ha hq heq) (hfac ▸ heq)
  have ec : 2 ∣ σ 1 (ordCompl[p] n) := by
    rw [sigma_split (Nat.ordCompl_pos p hn).ne' hq]
    exact dvd_mul_of_dvd_left eq _
  apply four_not_dvd hn hnxt
  rw [sigma_split hn hp]
  exact Nat.mul_dvd_mul ep ec

private theorem square_of_even_factors {m : ℕ} (hm : m ≠ 0)
    (he : ∀ q ∈ m.primeFactors, Even (m.factorization q)) : IsSquare m := by
  use ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
  rw [← pow_two, ← Finset.prod_pow]
  have prod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  refine prod.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  rw [← pow_mul]
  obtain ⟨j, hj⟩ := he q hq
  congr 1
  omega

theorem odd_sigma_of_two_power (e : ℕ) : σ 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (e+1)]
    omega

theorem even_step_not_square {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    ¬ IsSquare (σ 1 n - 1) := by
  let k := n.factorization 2
  let M := σ 1 (2 ^ k)
  have hk : 1 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using he)
  have hm : M + 1 = 2 ^ (k+1) := odd_sigma_of_two_power k
  have h4 : 4 ∣ 2 ^ (k+1) := by
    exact (pow_dvd_pow 2 (by omega : 2 ≤ k+1))
  have hr : M % 4 = 3 := by omega
  have hodd : Odd M := Nat.odd_iff.mpr (by omega)
  have hj := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := -1) (b := M)
    (by rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four hr])
  have hd : M ∣ σ 1 n := by rw [sigma_split hn.ne' Nat.prime_two]; exact dvd_mul_right _ _
  have hpos := sigma_pos 1 n hn.ne'
  rintro ⟨u, hu⟩
  have heq : u * u + 1 = σ 1 n := by omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [← heq, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hz
  apply hj
  refine ⟨(u : ZMod M), ?_⟩
  push_cast
  linear_combination -hz

private theorem even_step_square {t : ℕ} (ht : 0 < t) : Even (σ 1 (t^2) - 1) := by
  have hn := (pow_pos ht 2).ne'
  have hs : ((σ 1 (t^2) : ℕ) : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      simp only [mul_one, ← sigma_one_apply_prime_pow Nat.prime_two]
      rw [← ZMod.natCast_mod _ 2]
      have h := odd_sigma_of_two_power ((t^2).factorization 2)
      have he : 2 ∣ 2 ^ ((t^2).factorization 2+1) := dvd_pow_self 2 (by omega)
      rw [show σ 1 (2^((t^2).factorization 2)) % 2 = 1 by omega]
      rfl
    · have hodd := hpr.eq_two_or_odd.resolve_left h2
      have hc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      simp [hc, Nat.factorization_pow, show (2 : ZMod 2) = 0 by decide]
  have hmod : σ 1 (t^2) % 2 = 1 := (ZMod.natCast_eq_natCast_iff (σ 1 (t^2)) 1 2).mp hs
  exact ⟨(σ 1 (t^2)) / 2, by omega⟩


theorem no_three {n : ℕ} (hn : n ≠ 0)
    (next : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) : ¬ 3 ∣ σ 1 n := by
  have h := next (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem normal_form {n : ℕ} (hn : n ≠ 0)
    (a : ∀ c d : ℕ, n = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (b : ∀ c d : ℕ, σ 1 n - 1 = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (ns : ¬ IsSquare n) :
    ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧ (e % 12 = 1 ∨ e % 12 = 9) ∧
      p.Coprime u ∧ n = p^e * u^2 ∧ n.factorization p = e ∧ Odd e := by
  obtain ⟨p, hp, he⟩ : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra! h
    exact ns (square_of_even_factors hn fun p hp => Nat.not_odd_iff_even.mp (h p hp))
  have pr := Nat.prime_of_mem_primeFactors hp
  have res := prime_residue hn a pr he
  have four := exponent_residue hn a b pr he
  have three : n.factorization p % 3 ≠ 2 := by
    intro bad
    have z : (σ 1 (p^n.factorization p) : ZMod 3) = 0 := by
      have one : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
        rfl
      have div : 3 ∣ n.factorization p + 1 := by omega
      rw [sigma_one_apply_prime_pow pr, Nat.cast_sum]
      simpa [one] using (ZMod.natCast_eq_zero_iff ..).mpr div
    apply no_three hn b
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff ..).mp z) _
  have sq : IsSquare (ordCompl[p] n) := by
    apply square_of_even_factors (Nat.ordCompl_pos p hn).ne'
    intro q hq
    have ne : q ≠ p := by
      rintro rfl
      exact pr.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl pr hn)
        (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne ne]
    exact Nat.not_odd_iff_even.mp fun h =>
      ne (unique_odd_exponent hn a b (Nat.prime_of_mem_primeFactors hq) pr h he)
  obtain ⟨u, hu⟩ := sq
  have cop := Nat.coprime_ordCompl pr hn
  rw [hu] at cop
  refine ⟨p, n.factorization p, u, pr, res, by omega, Nat.Coprime.of_dvd_right (dvd_mul_right u u) cop, ?_, rfl, he⟩
  rw [pow_two, ← hu]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

theorem successor_odd {n p : ℕ} (hn : n ≠ 0) (pr : p.Prime) (res : p % 12 = 1)
    (odd : Odd (n.factorization p)) : Odd (σ 1 n - 1) := by
  have div : 2 ∣ σ 1 n := by
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left (even_sigma_power pr res odd) _
  have := sigma_pos 1 _ hn
  exact Nat.odd_iff.mpr (by omega)

theorem successor_square_prime {n p : ℕ} (hn : n ≠ 0) (pr : p.Prime) (res : p % 12 = 1)
    (odd : Odd (n.factorization p)) (sq : IsSquare (σ 1 n - 1)) : p % 24 = 1 := by
  have block (k : ℕ) : p+1 ∣ ∑ j ∈ Finset.range (2*k+2), p^j := by
    induction k with
    | zero => simp [Finset.sum_range_succ, Nat.add_comm]
    | succ k ih =>
      rw [show 2*(k+1)+2 = 2*k+2+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc, pow_succ p (2*k+2)]
      apply dvd_add ih
      exact ⟨p^(2*k+2), by ring⟩
  have hd : p+1 ∣ σ 1 n := by
    obtain ⟨k, hk⟩ := odd
    rw [sigma_split hn pr, sigma_one_apply_prime_pow pr, hk]
    exact dvd_mul_of_dvd_left (block k) _
  by_contra h
  let d := (p+1)/2
  have r : d%4 = 3 := by dsimp [d]; omega
  have div : d ∣ p+1 := ⟨2, by dsimp [d]; omega⟩
  have no := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := -1) (b := d)
    (by rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four r])
  obtain ⟨u, hu⟩ := sq
  have := sigma_pos 1 n hn
  have eq : u*u+1=σ 1 n := by omega
  have hz := (ZMod.natCast_eq_zero_iff _ d).mpr (div.trans hd)
  rw [← eq, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hz
  exact no ⟨(u : ZMod d), by push_cast; linear_combination -hz⟩

theorem strict_step {n : ℕ} (hn : 1 < n) (comp : ¬ n.Prime) : n < σ 1 n - 1 := by
  obtain ⟨d, hd, h1, h2⟩ := Nat.exists_dvd_of_not_prime2 hn comp
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n ≠ 0 by omega]
  have gain := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1 ≠ d by omega, show 1 ≠ n by omega, h2.ne, ← sigma_one_apply] at gain
  omega


theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.H2 := by
  intro entries chain n hn allowed
  let x : ℕ → ℕ := fun i => (fun m : ℕ => σ 1 m - 1)^[i] n
  change ∃ i, Squarefree (x i)
  by_contra! no
  have notprime (i : ℕ) : ¬ (x i).Prime := fun h => no i h.squarefree
  have step (i : ℕ) : x (i+1) = σ 1 (x i) - 1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (notprime i))
  have nz (i : ℕ) : x i ≠ 0 := (Nat.zero_lt_of_lt (gt i)).ne'
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (gt i) (notprime i)
  have edge (i : ℕ) : x (i+1) + 1 = σ 1 (x i) := by
    rw [step, Nat.sub_add_cancel (sigma_pos 1 _ (nz i))]
  have rows (i : ℕ) (ns : ¬ IsSquare (x i)) :=
    normal_form (nz i) (allowed i) ((step i) ▸
      (show ∀ a b : ℕ, x (i+1) = a*b → a.Coprime b →
        a % 12 ∈ ({0,1,4,9} : Finset ℕ) from allowed (i+1))) ns
  obtain ⟨N, stop⟩ := entries x inc gt edge (by
    intro i
    by_cases sq : IsSquare (x i)
    · exact Or.inl sq
    obtain ⟨p, e, u, pr, res, exp, cop, h, _⟩ := rows i sq
    exact Or.inr ⟨p, e, u, pr, res, exp, cop, h⟩)
  have persist (i : ℕ) (hi : N ≤ i) (ns : ¬ IsSquare (x i)) :
      Odd (x (i+1)) ∧ ¬ IsSquare (x (i+1)) := by
    obtain ⟨p, e, u, pr, res, _, _, _, et, od⟩ := rows i ns
    have odd : Odd ((x i).factorization p) := et.symm ▸ od
    have succ : Odd (x (i+1)) := by rw [step]; exact successor_odd (nz i) pr res odd
    refine ⟨succ, fun sq => stop i hi p pr ?_ odd succ sq⟩
    rw [step] at sq
    exact successor_square_prime (nz i) pr res odd sq
  obtain ⟨j, hj, first⟩ : ∃ j ≥ N, ¬ IsSquare (x j) := by
    by_cases sq : IsSquare (x N)
    · obtain ⟨t, ht⟩ := sq
      have tp : 0 < t := by
        by_contra! h
        exact nz N (by simp [ht, show t = 0 by omega])
      have even : Even (x (N+1)) := by rw [step, ht, ← pow_two]; exact even_step_square tp
      refine ⟨N+2, by omega, ?_⟩
      rw [step (N+1)]
      exact even_step_not_square (Nat.zero_lt_of_lt (gt _)) even.two_dvd
    · exact ⟨N, le_rfl, sq⟩
  have tail (i : ℕ) : Odd (x (j+1+i)) ∧ ¬ IsSquare (x (j+1+i)) := by
    induction i with
    | zero => exact persist j hj first
    | succ i ih => exact persist (j+1+i) (by omega) ih.2
  choose p e u data using fun i : ℕ => rows (j+1+i) (tail i).2
  apply chain
  refine ⟨p, e, u, fun i => ?_⟩
  obtain ⟨pr, res, exp, cop, val, _⟩ := data i
  have ou : Odd (u i) := by
    have h := (tail i).1
    rw [val, pow_two, Nat.odd_mul, Nat.odd_mul] at h
    exact h.2.1
  have comp : 1 < e i ∨ 1 < u i := by
    by_contra! small
    have up := ou.pos
    have v : x (j+1+i) = p i := by
      simp [val, show e i = 1 by omega, show u i = 1 by omega]
    exact notprime (j+1+i) (v.symm ▸ pr)
  refine ⟨pr, res, exp, ou, cop, comp, ?_⟩
  have next := (data (i+1)).2.2.2.2.1
  rw [← next, ← Nat.add_assoc, edge, val,
      isMultiplicative_sigma.map_mul_of_coprime ((cop.pow_left _).pow_right _),
      sigma_one_apply_prime_pow pr]

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1
